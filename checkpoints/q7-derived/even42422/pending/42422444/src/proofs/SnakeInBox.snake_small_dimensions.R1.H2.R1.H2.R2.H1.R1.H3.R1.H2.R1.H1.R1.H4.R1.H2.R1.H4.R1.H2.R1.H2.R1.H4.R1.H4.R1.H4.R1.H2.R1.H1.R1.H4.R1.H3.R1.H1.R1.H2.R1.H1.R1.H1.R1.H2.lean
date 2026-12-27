import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s30738 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3457325) (lf 2113540) (lf 2113540)) (node (lf 8191075032088930599054) (lf 7895918118056491204636) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 118210990497927) (lf 1157532865501102088) (lf 118210990497927) (lf 118210990497927)) (node (lf 761937) (lf 891789696731267084) (lf 761937) (lf 761937))) (node (node (lf 9887797121271134789636) (lf 3244397) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11879686285) (lf 8043555122140730982430) (lf 11879686285) (lf 11879686285)) (node (lf 114912724082885) (lf 81367216168980) (lf 114912724082885) (lf 114912724082885)) (node (lf 1639371844329504812) (lf 82473304375316) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 1220629) (lf 7527055287578597376016) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 7822320299542938452008) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027432137) (lf 2105386) (lf 14027432137) (lf 14027432137)) (node (lf 138555109834932) (lf 108861718052886) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 32437673631771) (lf 8855220865286147522584) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309039) (lf 8855364996966898057270) (lf 4228309039) (lf 4228309039)) (node (lf 14564368585) (lf 693629112761401352) (lf 14564368585) (lf 14564368585)) (node (lf 3482023) (lf 909834881834975274) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 11208351879) (lf 11208351879)) (node (lf 1474728) (lf 7379472334386467536924) (lf 1474728) (lf 1474728)) (node (lf 119310502125765) (lf 693631317086257164) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777873) (lf 7231790287708884205582) (lf 1777873) (lf 1777873))) (node (node (lf 43432789811215) (lf 3375481) (lf 43432789811215) (lf 43432789811215)) (node (lf 91277957943850287122137102) (lf 7600896314765679738910) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8117504253868195217548) (lf 1044917585579933718) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574767) (lf 91269397528596) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136283283) (lf 6862891440528599253016) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120639529) (lf 8043618180232095678508) (lf 8120639529) (lf 8120639529)) (node (lf 51132995510293) (lf 17248583748) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693423836756377656) (lf 1062934181702942746) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 120409073885339) (lf 7896026202248525037592) (lf 120409073885339) (lf 120409073885339)) (node (lf 9371806279240076607646) (lf 8043735281518988918842) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14698504347) (lf 891787497708077064) (lf 14698504347) (lf 14698504347)) (node (lf 3408145) (lf 891820483057057842) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9740205152083657170948) (lf 3195211) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1035923583082487942) (lf 7379535384781250838556) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8560262142083443769480) (lf 1157554856002420748) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892519) (lf 891790796242894862) (lf 1892519) (lf 1892519))) (node (node (lf 113811198697607) (lf 3359103) (lf 113811198697607) (lf 113811198697607)) (node (lf 3288702993) (lf 9371864810638310735902) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300615) (lf 1157552657918656538) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773452463) (lf 7305793440084505690132) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1252047977422454807) (lf 8043492068447412797464) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 11584834534455804051482) (lf 9297996778346138517550) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 121510330671253) (lf 17248632906) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720445434923434046) (lf 882796790993469478) (lf 1720445434923434046) (lf 1720445434923434046))) (node (node (lf 85837127537679366701088780) (lf 7822320290746845429784) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548465) (lf 8855365009061525962828) (lf 1548465) (lf 1548465)) (node (lf 14832853149) (lf 111059801817096) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 15570108466) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9597722763) (lf 3359067) (lf 9597722763) (lf 9597722763)) (node (lf 12416524425) (lf 9298140883638609985564) (lf 12416524425) (lf 12416524425)) (node (lf 981897982156300426) (lf 909815644944941070) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1117024664621465800) (lf 8560181040999756775438) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 82209907429036952849072136) (lf 9371648630159615164432) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3959857203) (lf 6715425583125804515368) (lf 3959857203) (lf 3959857203)) (node (lf 8781587041621250719886) (lf 1157555957258895398) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192074417) (lf 130851816718356) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7896026205551489900678) (lf 8855193843688383250456) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389107757) (lf 9372062977818008420398) (lf 8389107757) (lf 8389107757)) (node (lf 1761431) (lf 639585917232857096) (lf 1761431) (lf 1761431)) (node (lf 2105593) (lf 107763280150566) (lf 2105593) (lf 2105593))) (node (node (lf 52228882915351) (lf 7896161310237346398232) (lf 52228882915351) (lf 52228882915351)) (node (lf 117111747322053) (lf 88520216551438) (lf 117111747322053) (lf 117111747322053)) (node (lf 6375989279) (lf 6124994649384040972300) (lf 6375989279) (lf 6375989279)) (node (lf 3227943) (lf 111063962566726) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 9799024774) (lf 3506479) (lf 9799024774) (lf 9799024774)) (node (lf 1318945) (lf 9297870667660967264284) (lf 1318945) (lf 1318945)) (node (lf 963883583378350214) (lf 1044923633363648520) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 729121) (lf 909804095509250060) (lf 729121) (lf 729121))) (node (node (lf 112710479093899) (lf 3244399) (lf 112710479093899) (lf 112710479093899)) (node (lf 15906218125) (lf 7600842271570151194654) (lf 15906218125) (lf 15906218125)) (node (lf 130305886871749) (lf 882794047583322132) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 7231817312605183361044) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29138736029701) (lf 9371765723749927010320) (lf 29138736029701) (lf 29138736029701)) (node (lf 12416639143) (lf 9371846801737359360040) (lf 12416639143) (lf 12416639143)) (node (lf 14027399313) (lf 130852689133618) (lf 14027399313) (lf 14027399313)) (node (lf 16711999703) (lf 129752439291926) (lf 16711999703) (lf 16711999703))) (node (node (lf 1270046982769180699) (lf 6715425574329711493144) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8523341871) (lf 9371927874227233570870) (lf 8523341871) (lf 8523341871)) (node (lf 14564270233) (lf 84671522357256) (lf 14564270233) (lf 14564270233)) (node (lf 3178761) (lf 909835981346619434) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 13356032135) (lf 13356032135)) (node (lf 161631296618535) (lf 6862972507520915324956) (lf 161631296618535) (lf 161631296618535)) (node (lf 128107668906183) (lf 88520081621004) (lf 128107668906183) (lf 128107668906183)) (node (lf 1712289) (lf 8781316789903305113614) (lf 1712289) (lf 1712289))) (node (node (lf 1216014783430656015) (lf 3473785) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 131404458746023) (lf 8855274911780210950174) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523139655) (lf 1157555956185153558) (lf 44535523139655) (lf 44535523139655)) (node (lf 1648386740299874350) (lf 909808493555695636) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 117110136348821) (lf 8043483061248158040088) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639129) (lf 9371864818334892130348) (lf 12416639129) (lf 12416639129)) (node (lf 1531274456545656852) (lf 1157552660871446598) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 2040025) (lf 8560181047596826542106) (lf 2040025) (lf 2040025))) (node (node (lf 8043618172539944263826) (lf 9297978751853001097240) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 499769) (lf 9371927876426256826426) (lf 499769) (lf 499769)) (node (lf 6241869901) (lf 1071931485487251464) (lf 6241869901) (lf 6241869901)) (node (lf 3522833) (lf 1071964470836232242) (lf 3522833) (lf 3522833)))) (node (node (node (lf 92919001325703) (lf 3342667) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833174537) (lf 8855274910680699322396) (lf 31338833174537) (lf 31338833174537)) (node (lf 1486237360290627659) (lf 17248124940) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 66528037642281) (lf 882783596854001678) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600842271574581174410) (lf 3506559) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 7583703057) (lf 8043735266125826129950) (lf 7583703057) (lf 7583703057)) (node (lf 114912858267791) (lf 17248239642) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372026984762366017710) (lf 8781532965983954173972) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615582834835) (lf 9371657641756916432920) (lf 100615582834835) (lf 100615582834835)) (node (lf 104466222637210) (lf 9150485876150976970798) (lf 104466222637210) (lf 104466222637210)) (node (lf 52232641372183) (lf 17248878696) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114718431) (lf 11140415526) (lf 17114718431) (lf 17114718431))) (node (node (lf 86322065875085) (lf 9150485864056349065240) (lf 86322065875085) (lf 86322065875085)) (node (lf 1515681) (lf 9372026965513663807564) (lf 1515681) (lf 1515681)) (node (lf 16980353229) (lf 639588116256112652) (lf 16980353229) (lf 16980353229)) (node (lf 3293467) (lf 8781541999571487998020) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13624270987) (lf 3375457) (lf 13624270987) (lf 13624270987)) (node (lf 32438747504683) (lf 6641584558137745408030) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 1062938032275816462) (lf 1679437) (lf 1679437)) (node (lf 1117024664621220008) (lf 111060204470286) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 114908697059469) (lf 6862900443329807499280) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638579221) (lf 7896017203845363302440) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436465229) (lf 8657453098) (lf 5436465229) (lf 5436465229)) (node (lf 9445818464106941382832) (lf 91269531746326) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 48929945346069) (lf 6420241640352802766872) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685107357) (lf 7822320306140008218676) (lf 12685107357) (lf 12685107357)) (node (lf 5973401685) (lf 78074452492296) (lf 5973401685) (lf 5973401685)) (node (lf 3195139) (lf 127554489745446) (lf 3195139) (lf 3195139))) (node (node (lf 34636696838159) (lf 9372026936926361485336) (lf 34636696838159) (lf 34636696838159)) (node (lf 14228717765) (lf 1319041) (lf 14228717765) (lf 14228717765)) (node (lf 17114587355) (lf 693631311784656908) (lf 17114587355) (lf 17114587355)) (node (lf 3408169) (lf 129755660517446) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1409392645) (lf 3391797) (lf 1409392645) (lf 1409392645)) (node (lf 270353) (lf 6862945485923151052828) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 10805641224) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 9395650572) (lf 1827033) (lf 1827033))) (node (node (lf 112711552966797) (lf 3408241) (lf 112711552966797) (lf 112711552966797)) (node (lf 34637770743847) (lf 7379508364282998194206) (lf 34637770743847) (lf 34637770743847)) (node (lf 130305886871693) (lf 1157552657516003348) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 8707556838504631844884) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10182836931263069331460) (lf 7600977371862391160848) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 855785096552431766) (lf 6862972516317008347180) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14698586259) (lf 1157533969039278148) (lf 14698586259) (lf 14698586259)) (node (lf 15503909047) (lf 91269800181786) (lf 15503909047) (lf 15503909047))) (node (node (lf 87421711769747) (lf 7896017195049270280216) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325087) (lf 7822320309438543102010) (lf 12819325087) (lf 12819325087)) (node (lf 1558297154291458122) (lf 91268592222216) (lf 1558297154291458122) (lf 1558297154291458122)) (node (lf 3178765) (lf 13288128554) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541129293829) (lf 3342661) (lf 22541129293829) (lf 22541129293829)) (node (lf 96218610196615) (lf 8855220867485170778140) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912455598217) (lf 141296639819788) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 8559982882616152113166) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387271) (lf 3219847) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176731410598) (lf 7527172388865490616350) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 43435743043599) (lf 17248206870) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192058031) (lf 9932455956) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954862087519248530) (lf 6641539518842936737816) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16711622837) (lf 9372080991117006307372) (lf 16711622837) (lf 16711622837)) (node (lf 14832804037) (lf 17248600134) (lf 14832804037) (lf 14832804037)) (node (lf 1711438235534458972) (lf 8560199061995336056858) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 1286173) (lf 7600896311467144855576) (lf 1286173) (lf 1286173)) (node (lf 1056825) (lf 9298077857433082495048) (lf 1056825) (lf 1056825)) (node (lf 8389369941) (lf 8560172030501967134728) (lf 8389369941) (lf 8389369941)) (node (lf 3211543) (lf 1071965570347876402) (lf 3211543) (lf 3211543)))) (node (node (node (lf 110511187435657) (lf 3490125) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416524455) (lf 8043681221830785957916) (lf 12416524455) (lf 12416524455)) (node (lf 120410416455883) (lf 725164211931660302) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621357445551554600) (lf 1062927584633176078) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 9346855575561) (lf 7600743184681767469072) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686383) (lf 9298140884738121613342) (lf 16174686383) (lf 16174686383)) (node (lf 122609439694991) (lf 882796795087323174) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974385) (lf 8781541973183208931348) (lf 1974385) (lf 1974385))) (node (node (lf 118208171548823) (lf 6715371531134182948888) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124085) (lf 8855364992568851546158) (lf 4094124085) (lf 4094124085)) (node (lf 14564384967) (lf 15973228654) (lf 14564384967) (lf 14564384967)) (node (lf 1153061708313116862) (lf 1044926379994791974) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 121506572230797) (lf 9371864807339775852568) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105505) (lf 9372026966613175435342) (lf 2105505) (lf 2105505)) (node (lf 6376087639) (lf 6124985642184786214924) (lf 6376087639) (lf 6376087639)) (node (lf 3473693) (lf 111063828348996) (lf 3473693) (lf 3473693)))) (node (node (node (lf 42332338626565) (lf 3490145) (lf 42332338626565) (lf 42332338626565)) (node (lf 1417261) (lf 7527028273677414498334) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 10805690382) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857723322570) (lf 129751902421006) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 7674638256168252850312) (lf 8043492064049366286352) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622741) (lf 7822239234749645635624) (lf 12416622741) (lf 12416622741)) (node (lf 5436448785) (lf 141300532297770) (lf 5436448785) (lf 5436448785)) (node (lf 16980582581) (lf 891795194289471510) (lf 16980582581) (lf 16980582581))) (node (node (lf 84628054252200188107194376) (lf 6715398552731947221016) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12684992669) (lf 9372026952319524274228) (lf 12684992669) (lf 12684992669)) (node (lf 5973385241) (lf 666607514460258312) (lf 5973385241) (lf 5973385241)) (node (lf 3260675) (lf 107756703334442) (lf 3260675) (lf 3260675))) (node (node (lf 86440483642843358226989070) (lf 6420178592157042720796) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1468220762757857351) (lf 1157503178686709768) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038111) (lf 747674506776330252) (lf 14967038111) (lf 14967038111)) (node (lf 3195179) (lf 129755928952906) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 10134560903) (lf 3506491) (lf 10134560903) (lf 10134560903)) (node (lf 1319057) (lf 8043537106642709839900) (lf 1319057) (lf 1319057)) (node (lf 57729259986953) (lf 1157506477490077708) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810649) (lf 127552744914956) (lf 1810649) (lf 1810649))) (node (node (lf 918828892453707914) (lf 3506545) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 61026049810447) (lf 8043600158137004769310) (lf 61026049810447) (lf 61026049810447)) (node (lf 121509793800333) (lf 17248190484) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413930401964) (lf 747678905359712276) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99516071190675) (lf 6198808653873847435288) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639543) (lf 8855220876281263800364) (lf 8120639543) (lf 8120639543)) (node (lf 14631469202) (lf 1157555959272161348) (lf 14631469202) (lf 14631469202)) (node (lf 136354878636214) (lf 10335109146) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 102814874558611) (lf 7379517368183718068248) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325175) (lf 8043699252721969889338) (lf 17114325175) (lf 17114325175)) (node (lf 121510733373595) (lf 909801896485928968) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 1071984262045827114) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40134926082057) (lf 3260743) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059360903) (lf 6863008536317934354460) (lf 100617059360903) (lf 100617059360903)) (node (lf 8560262142083443769540) (lf 909815644810723340) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958119) (lf 8781397854696597929998) (lf 1958119) (lf 1958119))) (node (node (lf 96217938911371) (lf 3441021) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664227982) (lf 9150485867354883948574) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61029271330887) (lf 882794047985975322) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203773485263) (lf 1044916484390141972) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 47830836387863) (lf 7526983234382605828120) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 7896044228741662457902) (lf 1531963) (lf 1531963)) (node (lf 1745045) (lf 1157555959674814538) (lf 1745045) (lf 1745045)) (node (lf 14020102025498287898684) (lf 127553684439066) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 33537051025421) (lf 9297996766251510611992) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564849) (lf 9150539933640156676168) (lf 1564849) (lf 1564849)) (node (lf 8389369885) (lf 8781541966586139164680) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 1071967769371164722) (lf 3408153) (lf 3408153)))) (node (node (node (lf 900803498022609030) (lf 3539285) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 128104984289447) (lf 8043735265026314502172) (lf 128104984289447) (lf 128104984289447)) (node (lf 120410282221707) (lf 141296773971982) (lf 120410282221707) (lf 120410282221707)) (node (lf 136905372803273) (lf 8560172033800502018062) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 44531361898505) (lf 6862891436130552741904) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879653521) (lf 6715398561528040243240) (lf 11879653521) (lf 11879653521)) (node (lf 131405532684431) (lf 909818394999078950) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991998988336) (lf 111060607123476) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 6715326495144419672198) (lf 7600815246673852039192) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094074925) (lf 9371927869829187059758) (lf 4094074925) (lf 4094074925)) (node (lf 14967038151) (lf 630578717978099720) (lf 14967038151) (lf 14967038151)) (node (lf 1056889) (lf 7453367402570055188518) (lf 1056889) (lf 1056889))) (node (node (lf 8117414157133615890572) (lf 8855364980474223640600) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11953868503918762827780) (lf 9372063014101892137072) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6376054863) (lf 7305577262904345001996) (lf 6376054863) (lf 6376054863)) (node (lf 3490079) (lf 130855037943876) (lf 3490079) (lf 3490079)))) (node (node (node (lf 42333143932933) (lf 3211625) (lf 42333143932933) (lf 42333143932933)) (node (lf 59926403964941) (lf 6420241643651337650206) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 1157509776561881108) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 7231799298206673846292) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1220755) (lf 9371720687753653223440) (lf 1220755) (lf 1220755)) (node (lf 1482901) (lf 7379535391378320605224) (lf 1482901) (lf 1482901)) (node (lf 14027448525) (lf 141303082745898) (lf 14027448525) (lf 14027448525)) (node (lf 16913465524) (lf 1071939182068645910) (lf 16913465524) (lf 16913465524))) (node (node (lf 7969822190145161576596) (lf 7600842268271616311320) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341815) (lf 7896107283534492270646) (lf 4228341815) (lf 4228341815)) (node (lf 14564384981) (lf 8781316786604770230280) (lf 14564384981) (lf 14564384981)) (node (lf 3326211) (lf 129749620244522) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614550765582) (lf 7379409283991684235292) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 118211393167559) (lf 725164211529007112) (lf 118211393167559) (lf 118211393167559)) (node (lf 778333) (lf 8707610877302113878028) (lf 778333) (lf 778333)) (node (lf 3326251) (lf 130857722298476) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 1138823) (lf 3506477) (lf 1138823) (lf 1138823)) (node (lf 8191210140627843104918) (lf 8043492070646436053020) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127007083520135) (lf 891801246032773128) (lf 127007083520135) (lf 127007083520135)) (node (lf 1056861) (lf 9395585036) (lf 1056861) (lf 1056861))) (node (node (lf 95117487743115) (lf 3309933) (lf 95117487743115) (lf 95117487743115)) (node (lf 15906250925) (lf 6715398556030482104350) (lf 15906250925) (lf 15906250925)) (node (lf 130306155323595) (lf 88520618557460) (lf 130306155323595) (lf 130306155323595)) (node (lf 1639378441399271468) (lf 6125012668180596998164) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 15944596496389) (lf 7600842263873569800208) (lf 15944596496389) (lf 15944596496389)) (node (lf 34638307680279) (lf 8855337967672552390696) (lf 34638307680279) (lf 34638307680279)) (node (lf 16174948557) (lf 108862456250418) (lf 16174948557) (lf 16174948557)) (node (lf 17114800359) (lf 8781559988681230073878) (lf 17114800359) (lf 17114800359))) (node (node (lf 50029859676187) (lf 9150368770466037219352) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309023) (lf 9371873831031705026614) (lf 4228309023) (lf 4228309023)) (node (lf 16711885013) (lf 7231817306008113594376) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 1044942872669356074) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 13355835527) (lf 13355835527)) (node (lf 1474732) (lf 8043555121041219354652) (lf 1474732) (lf 1474732)) (node (lf 128106595147973) (lf 1157509776025010188) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105561) (lf 7305577264003856629774) (lf 2105561) (lf 2105561))) (node (node (lf 43433863553039) (lf 3408249) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524477583) (lf 7822257243650597011486) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 1157552657650221078) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856700463) (lf 81367216242708) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516339658901) (lf 7379400274593406222360) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639513) (lf 7527172396562072010796) (lf 8120639513) (lf 8120639513)) (node (lf 1531274456747122756) (lf 909835987185123398) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 13872528070709319761976) (lf 7305793443383040573466) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 120407194820747) (lf 8043600154838469885976) (lf 120407194820747) (lf 120407194820747)) (node (lf 516157) (lf 8855419042361449857082) (lf 516157) (lf 516157)) (node (lf 999920078253801626) (lf 909801896485994504) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3440913) (lf 909834881834975282) (lf 3440913) (lf 3440913)))) (node (node (node (lf 84122371432583) (lf 3244363) (lf 84122371432583) (lf 84122371432583)) (node (lf 1035927981128999046) (lf 7527109337371195686940) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8560262142083443753096) (lf 1071945231396356108) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 909805195020812302) (lf 15503777959) (lf 15503777959))) (node (node (lf 6420178585566483398790) (lf 3383707) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583703085) (lf 8043708244528061857822) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967755) (lf 1157554856941944858) (lf 131405666967755) (lf 131405666967755)) (node (lf 131407143362735) (lf 7453367392674450538516) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1252047979033067543) (lf 8855148807692109463576) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 104466222637210) (lf 9371783754641110941742) (lf 104466222637210) (lf 104466222637210)) (node (lf 14295802005) (lf 1157554862176436328) (lf 14295802005) (lf 14295802005)) (node (lf 1720445434923302974) (lf 891803990382428198) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 85837127663781805736280084) (lf 7896107267041817853976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548449) (lf 9298086866831360507980) (lf 1548449) (lf 1548449)) (node (lf 14832804045) (lf 127552476479496) (lf 14832804045) (lf 14832804045)) (node (lf 3195163) (lf 1071986461069115442) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10403029131) (lf 3391835) (lf 10403029131) (lf 10403029131)) (node (lf 15637881001) (lf 9371927859933582409756) (lf 15637881001) (lf 15637881001)) (node (lf 1053955576194228362) (lf 1157536164438687758) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1117024664621465768) (lf 108861181181966) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 82209907429036952849055752) (lf 6198817656675055681552) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3959873587) (lf 7379508369780556333096) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125297806) (lf 11141390374) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464107210014928) (lf 84672461881366) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7896026205551422750854) (lf 9150341748868272947224) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107741) (lf 9372080992216517935150) (lf 8389107741) (lf 8389107741)) (node (lf 14967038151) (lf 7231763262812585050120) (lf 14967038151) (lf 14967038151)) (node (lf 2105585) (lf 108862791794726) (lf 2105585) (lf 2105585))) (node (node (lf 34636696870927) (lf 8043744270026546003992) (lf 34636696870927) (lf 34636696870927)) (node (lf 116561924391109) (lf 108862456733766) (lf 116561924391109) (lf 116561924391109)) (node (lf 8523603999) (lf 7453160222693544607756) (lf 8523603999) (lf 8523603999)) (node (lf 3260711) (lf 8781695123058330501190) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 872488965) (lf 3195187) (lf 872488965) (lf 872488965)) (node (lf 270367) (lf 9371657643955939688476) (lf 270367) (lf 270367)) (node (lf 1035941177416278150) (lf 1157552656710696968) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1056849) (lf 1044912086343630860) (lf 1056849) (lf 1056849))) (node (node (lf 112711552835723) (lf 3285391) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062952877965025420) (lf 8043564129339985739806) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 112713566560397) (lf 1157532866306408468) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 7305604288900155785236) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46732801155093) (lf 8043618164838932889616) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292327) (lf 9371864816135868874792) (lf 12819292327) (lf 12819292327)) (node (lf 16174948497) (lf 1318962) (lf 16174948497) (lf 16174948497)) (node (lf 16711999671) (lf 130851950936086) (lf 16711999671) (lf 16711999671))) (node (node (lf 1270064574955225115) (lf 7379508360984463310872) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8523341855) (lf 9372026953419035902006) (lf 8523341855) (lf 8523341855)) (node (lf 16711884953) (lf 747672308289945608) (lf 16711884953) (lf 16711884953)) (node (lf 3211529) (lf 1044943972181000234) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 161631833489447) (lf 7527055294175667142684) (lf 161631833489447) (lf 161631833489447)) (node (lf 119310502125705) (lf 141296639754252) (lf 119310502125705) (lf 119310502125705)) (node (lf 9445732885817342951584) (lf 81373390077966) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1216014783430770703) (lf 3506553) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 131403384938639) (lf 9150422816960100646942) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523139599) (lf 10066599958) (lf 44535523139599) (lf 44535523139599)) (node (lf 140203907735787) (lf 1044916484390076436) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 810733705035423890) (lf 6198817661073102192664) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16711622839) (lf 8855364991469339918380) (lf 16711622839) (lf 16711622839)) (node (lf 12544200349672429617172) (lf 1071965573770756166) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2039993) (lf 8707755000186771390490) (lf 2039993) (lf 2039993))) (node (node (lf 8043618172539944263818) (lf 9371765728147973521432) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 499761) (lf 9372026955618059157562) (lf 499761) (lf 499761)) (node (lf 8389369947) (lf 9127215112) (lf 8389369947) (lf 8389369947)) (node (lf 3178773) (lf 13153894450) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110511187370119) (lf 3375437) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112241161) (lf 9150422815860589019164) (lf 57727112241161) (lf 57727112241161)) (node (lf 181424653697099) (lf 725160913396727822) (lf 181424653697099) (lf 181424653697099)) (node (lf 62129453998121) (lf 891790796242960398) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7600842271574581174406) (lf 3539327) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879702701) (lf 8043744273325080887326) (lf 11879702701) (lf 11879702701)) (node (lf 122609439695047) (lf 91270269976614) (lf 122609439695047) (lf 122609439695047)) (node (lf 8855513644349823500462) (lf 107762072190996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118207768879251) (lf 6346436649659320827928) (lf 118207768879251) (lf 118207768879251)) (node (lf 12617998490) (lf 9371846805035894243374) (lf 12617998490) (lf 12617998490)) (node (lf 1540282755513507910) (lf 1157555961956515948) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 17114718399) (lf 882796790993535014) (lf 17114718399) (lf 17114718399))) (node (node (lf 103914386186389) (lf 9298059816646293913624) (lf 103914386186389) (lf 103914386186389)) (node (lf 2105529) (lf 9372062994310682837068) (lf 2105529) (lf 2105529)) (node (lf 14832738461) (lf 7453124193896525578252) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 108864805060676) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13624369291) (lf 3408225) (lf 13624369291) (lf 13624369291)) (node (lf 163830319906859) (lf 6715371534432717832222) (lf 163830319906859) (lf 163830319906859)) (node (lf 44535388921925) (lf 1157554856136638478) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960235) (lf 8707908115977032499214) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316510998665) (lf 7379409277394614468624) (lf 97316510998665) (lf 97316510998665)) (node (lf 33538661834773) (lf 8043591156435308150824) (lf 33538661834773) (lf 33538661834773)) (node (lf 7583965263) (lf 17247387690) (lf 7583965263) (lf 7583965263)) (node (lf 9445818463007429755056) (lf 82466727870486) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 84626873552489231146975240) (lf 7379472332187444281368) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12685058221) (lf 7896107282434980642868) (lf 12685058221) (lf 12685058221)) (node (lf 8120901719) (lf 5534689829625983565832) (lf 8120901719) (lf 8120901719)) (node (lf 3219847) (lf 8781713119864653971494) (lf 3219847) (lf 3219847))) (node (node (lf 52228882882575) (lf 9372062965723380514840) (lf 52228882882575) (lf 52228882882575)) (node (lf 14228750533) (lf 725156514947497992) (lf 14228750533) (lf 14228750533)) (node (lf 14967070879) (lf 7231817308207136849932) (lf 14967070879) (lf 14967070879)) (node (lf 3424553) (lf 130855172161606) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 4630618117) (lf 3424565) (lf 4630618117) (lf 4630618117)) (node (lf 1319071) (lf 7379454319987958022172) (lf 1319071) (lf 1319071)) (node (lf 57729259987013) (lf 725157614727577612) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827025) (lf 107761535320076) (lf 1827025) (lf 1827025))) (node (node (lf 774704907479523466) (lf 3441009) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 25841409253391) (lf 8043591150937750011934) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724033677) (lf 1157554856539291668) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135039063399416012) (lf 8781343814799604269076) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10182981046451145187332) (lf 9371864802941729341456) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1515577) (lf 7527055302971760164908) (lf 1515577) (lf 1515577)) (node (lf 14631485652) (lf 1044942876494856260) (lf 14631485652) (lf 14631485652)) (node (lf 139654621610198) (lf 84665751126042) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 87421711769739) (lf 8043591147639215128600) (lf 87421711769739) (lf 87421711769739)) (node (lf 17114325179) (lf 7896107285733515526202) (lf 17114325179) (lf 17114325179)) (node (lf 1558297154291458074) (lf 74770146476040) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3244301) (lf 1044946171204288554) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133315338245) (lf 3162439) (lf 40133315338245) (lf 40133315338245)) (node (lf 127005338443943) (lf 9371729701549977747484) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107668906181) (lf 882794047046451212) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908967) (lf 84671925010446) (lf 1908967) (lf 1908967))) (node (node (lf 113809185431687) (lf 3375485) (lf 113809185431687) (lf 113809185431687)) (node (lf 1071953480082833550) (lf 7600959365160463040542) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 61029271330891) (lf 747686059164614682) (lf 61029271330891) (lf 61029271330891)) (node (lf 140203907735759) (lf 882786895388885012) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 954862087519273109) (lf 6715326495137909162008) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416524441) (lf 7600878309163263246382) (lf 12416524441) (lf 12416524441)) (node (lf 1810645) (lf 1157552661139882058) (lf 1810645) (lf 1810645)) (node (lf 1711438235534458940) (lf 8781559990880253329434) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 15944730714125) (lf 7896044216647034552344) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788214909369626001440) (lf 9371864833728054919240) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820701) (lf 8707745983091911983112) (lf 6241820701) (lf 6241820701)) (node (lf 3227927) (lf 13288128562) (lf 3227927) (lf 3227927)))) (node (node (node (lf 110512261177481) (lf 3457359) (lf 110512261177481) (lf 110512261177481)) (node (lf 11342766217) (lf 8043699236229295472668) (lf 11342766217) (lf 11342766217)) (node (lf 129206509478091) (lf 747686058359308302) (lf 129206509478091) (lf 129206509478091)) (node (lf 1621361843598065704) (lf 1071934784022134798) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 26939175854093) (lf 7895891089861657165840) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879686313) (lf 9371927861033094037534) (lf 11879686313) (lf 11879686313)) (node (lf 131405532717199) (lf 1157532867514368038) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 108861583835156) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615582834823) (lf 6862945483724127797272) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094124077) (lf 9150512897748741242926) (lf 4094124077) (lf 4094124077)) (node (lf 1777879) (lf 17248927854) (lf 1777879) (lf 1777879)) (node (lf 2105473) (lf 1062940778772709414) (lf 2105473) (lf 2105473))) (node (node (lf 121506572181645) (lf 7822347312344609701912) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445588753034933305504) (lf 9372026969911710318676) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 666609713483513868) (lf 6376087631) (lf 6376087631)) (node (lf 3490077) (lf 127556503011396) (lf 3490077) (lf 3490077)))) (node (node (node (lf 24740957921293) (lf 3514795) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131661) (lf 7822176178857304195102) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551710733) (lf 17248141326) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 130851414065166) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252833928) (lf 6420241635954756255760) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1515701) (lf 7896026211044618059816) (lf 1515701) (lf 1515701)) (node (lf 7583965257) (lf 111061479538730) (lf 7583965257) (lf 7583965257)) (node (lf 16711852213) (lf 909809593067388950) (lf 16711852213) (lf 16711852213))) (node (node (lf 84122774184073) (lf 6862972505321892069400) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091053) (lf 8043618185729653817398) (lf 16980091053) (lf 16980091053)) (node (lf 8120901705) (lf 666607514997129224) (lf 8120901705) (lf 8120901705)) (node (lf 3285391) (lf 108856349179946) (lf 3285391) (lf 3285391))) (node (node (lf 86441664234464075638292494) (lf 6641539521041959993372) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 179225630408775) (lf 725160912994074632) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587343) (lf 747674507313201164) (lf 17114587343) (lf 17114587343)) (node (lf 3244331) (lf 130855440597066) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 12148121769) (lf 9150341751067296202780) (lf 12148121769) (lf 12148121769)) (node (lf 57730333745221) (lf 725162012774154252) (lf 57730333745221) (lf 57730333745221)) (node (lf 1810641) (lf 129751768203276) (lf 1810641) (lf 1810641))) (node (node (lf 918828892453732493) (lf 3359091) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 61026049777679) (lf 9371765731446508404766) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 1157516373765963798) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399170220) (lf 7231871355800711905300) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 117108257235091) (lf 6420169582758764707864) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825639449) (lf 9297942734051098345516) (lf 3825639449) (lf 3825639449)) (node (lf 14631485586) (lf 13153894433) (lf 14631485586) (lf 14631485586)) (node (lf 1144050660230742198) (lf 882790193923768346) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 120407060603027) (lf 7527091320773662916632) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819226783) (lf 9371864826031473524794) (lf 12819226783) (lf 12819226783)) (node (lf 14967070923) (lf 1044909887320309768) (lf 14967070923) (lf 14967070923)) (node (lf 3293455) (lf 15570108458) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740061028098951421956) (lf 3293511) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 127005875364007) (lf 7896026204447548293148) (lf 127005875364007) (lf 127005875364007)) (node (lf 7969930299079227113608) (lf 1157536164304470028) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 91268994875406) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124955787) (lf 3473789) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288719405) (lf 9298059819944828796958) (lf 3288719405) (lf 3288719405)) (node (lf 61028197523471) (lf 882790198017556506) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773485231) (lf 1062930883168059412) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47832447000599) (lf 7600770210677578252312) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638576115755) (lf 8043618181331607306286) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368581) (lf 13556596769) (lf 14564368581) (lf 14564368581)) (node (lf 16980484317) (lf 129752707727386) (lf 16980484317) (lf 16980484317))) (node (node (lf 51129237069837) (lf 9371783742546483036184) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564833) (lf 9372026963314640552008) (lf 1564833) (lf 1564833)) (node (lf 14832853205) (lf 108860778528776) (lf 14832853205) (lf 14832853205)) (node (lf 3424537) (lf 13556596786) (lf 3424537) (lf 3424537)))) (node (node (node (lf 900812294115631238) (lf 3359063) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 128105521160359) (lf 8043744272225569259548) (lf 128105521160359) (lf 128105521160359)) (node (lf 129207314800843) (lf 88520215904270) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803241) (lf 8781532962685419290638) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 26939175837705) (lf 7379400270195359711248) (lf 26939175837705) (lf 26939175837705)) (node (lf 16174686377) (lf 7379481348182792060968) (lf 16174686377) (lf 16174686377)) (node (lf 131406606491791) (lf 1157552658723962918) (lf 131406606491791) (lf 131406606491791)) (node (lf 111225898279995991730552880) (lf 8781695095570539806740) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7895918115861830975622) (lf 7822176175558769311768) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074909) (lf 9150666020136072118318) (lf 4094074909) (lf 4094074909)) (node (lf 1827031) (lf 7231754255613330292744) (lf 1827031) (lf 1827031)) (node (lf 1056881) (lf 8560172046994641551398) (lf 1056881) (lf 1056881))) (node (node (lf 1302559) (lf 9150512885654113337368) (lf 1302559) (lf 1302559)) (node (lf 1459208065542299652) (lf 9372081028500401651824) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8523604055) (lf 7453151215494289850380) (lf 8523604055) (lf 8523604055)) (node (lf 3522847) (lf 8560199086184591867974) (lf 3522847) (lf 3522847)))) (node (node (node (lf 42334217805837) (lf 3309929) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068316686594672508940) (lf 6862963501421172195358) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 100344237589254090412032012) (lf 747686058761961492) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 7305586274501646270484) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10403111059) (lf 6715398548333900709904) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 7822257249148155150376) (lf 1499191) (lf 1499191)) (node (lf 14027448521) (lf 130852689133610) (lf 14027448521) (lf 14027448521)) (node (lf 138555109834932) (lf 10066739222) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 7969822190145161576584) (lf 7822203197156533583896) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341807) (lf 8043681236124437119030) (lf 4228341807) (lf 4228341807)) (node (lf 14564384969) (lf 81372987424776) (lf 14564384969) (lf 14564384969)) (node (lf 3350935) (lf 130849266090026) (lf 3350935) (lf 3350935))) (node (node (lf 87421577519247) (lf 7526983236581629083676) (lf 87421577519247) (lf 87421577519247)) (node (lf 127007486189767) (lf 74770146402312) (lf 127007486189767) (lf 127007486189767)) (node (lf 778329) (lf 8781397853597086302220) (lf 778329) (lf 778329)) (lf 3375405))))) (node (node (node (node (node (lf 1204359) (lf 3359023) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843104910) (lf 8855148809891132719132) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 118211393151111) (lf 1157533965012746248) (lf 118211393151111) (lf 118211393151111)) (node (lf 729169) (lf 882782497342373900) (lf 729169) (lf 729169))) (node (node (lf 112709673787531) (lf 3342701) (lf 112709673787531) (lf 112709673787531)) (node (lf 12684992653) (lf 6862972508620426952734) (lf 12684992653) (lf 12684992653)) (node (lf 114912724082829) (lf 81372517908500) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057873101) (lf 693635709294297108) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 29139004497941) (lf 8855220860888101011472) (lf 29139004497941) (lf 29139004497941)) (node (lf 30239992635415) (lf 9150485872852442087464) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027432081) (lf 111061479538738) (lf 14027432081) (lf 14027432081)) (node (lf 17114800343) (lf 111060741341206) (lf 17114800343) (lf 17114800343))) (node (node (lf 50031738724379) (lf 9297942723055982067736) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341879) (lf 9371900852629469298742) (lf 8523341879) (lf 8523341879)) (node (lf 14564368537) (lf 7305604282303086018568) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 1071964470836232234) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 11208417415) (lf 11208417415)) (node (lf 1368103) (lf 9297933718055750565916) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 747686058225090572) (lf 110514274869385) (lf 110514274869385)) (node (lf 1777825) (lf 7453151216593801478158) (lf 1777825) (lf 1777825))) (node (node (lf 43433863667727) (lf 3424633) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403519221927) (lf 7896044219945569435678) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898083468) (lf 1157554856673509398) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438094895) (lf 882786895388819476) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117108525703317) (lf 7600761203478323494936) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416639157) (lf 7600977387255553949740) (lf 12416639157) (lf 12416639157)) (node (lf 12544200349672429617172) (lf 1157536168196784198) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 13872528070709319761976) (lf 107762474844186) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 6862900449933387776138) (lf 8855256894083166552088) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 516153) (lf 9150566947541339553850) (lf 516153) (lf 516153)) (node (lf 1810525) (lf 1044909887320375304) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 1044942872669356082) (lf 3457297) (lf 3457297)))) (node (node (node (lf 92918464454791) (lf 3260747) (lf 92918464454791) (lf 92918464454791)) (node (lf 1035927981531652230) (lf 7822257242551085383708) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 1157555955514064908) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1044913185855193102) (lf 1908841) (lf 1908841))) (node (node (lf 7600770206283894702214) (lf 3408255) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288670225) (lf 8855364983772758523934) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300559) (lf 1071945232335880218) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773255855) (lf 8560172037099036901396) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1252047979033116695) (lf 9150296712871999160344) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12752224443) (lf 7600959373956556062766) (lf 12752224443) (lf 12752224443)) (node (lf 1761367) (lf 1157555961688080488) (lf 1761367) (lf 1761367)) (node (lf 14093889002892771967038) (lf 909818389160345638) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 85837127663781805736280076) (lf 8043681219631762702360) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105533) (lf 8855419052257054507084) (lf 2105533) (lf 2105533)) (node (lf 16980353237) (lf 129751499767816) (lf 16980353237) (lf 16980353237)) (node (lf 3244315) (lf 15838576690) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13624254603) (lf 3490139) (lf 13624254603) (lf 13624254603)) (node (lf 15637749897) (lf 9372026939125384740892) (lf 15637749897) (lf 15637749897)) (node (lf 1053962173263995018) (lf 1044923633766301710) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1080992019110232232) (lf 8560199055398266290190) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 79724190736521) (lf 6346391609265000529936) (lf 79724190736521) (lf 79724190736521)) (node (lf 1378133375436881971) (lf 7600869298665473605672) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8781650092566125265038) (lf 17248337958) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464107210014896) (lf 7231871356900223533078) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 13745439023113) (lf 9297915701458217795608) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107381) (lf 9371765743541136310324) (lf 12685107381) (lf 12685107381)) (node (lf 14430036119) (lf 7305550239107557474312) (lf 14430036119) (lf 14430036119)) (node (lf 3162371) (lf 111061815083046) (lf 3162371) (lf 3162371))) (node (node (lf 52228882915343) (lf 9150548914451132366872) (lf 52228882915343) (lf 52228882915343)) (node (lf 116561924391109) (lf 141302814277665) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967070935) (lf 82472767504396) (lf 14967070935) (lf 14967070935)) (node (lf 3309863) (lf 127556637229126) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1409359877) (lf 3277107) (lf 1409359877) (lf 1409359877)) (node (lf 270365) (lf 6420223628153316507676) (lf 270365) (lf 270365)) (node (lf 1035945575462789254) (lf 1157554855733985288) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 106390194915959185433296928) (lf 1062926485121548300) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 95118293082253) (lf 3309935) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 8855220868584682405918) (lf 1433647) (lf 1433647)) (node (lf 130306960629963) (lf 891801246838079508) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104396091565) (lf 7453178241490100633620) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 29139004465157) (lf 7527172381168909221904) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819292311) (lf 9372026945722454507560) (lf 12819292311) (lf 12819292311)) (node (lf 14698602709) (lf 2105394) (lf 14698602709) (lf 14698602709)) (node (lf 16711868599) (lf 747682203894595610) (lf 16711868599) (lf 16711868599))) (node (node (lf 1270064576834273307) (lf 7527082313574408159256) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819325111) (lf 9372062982216054931510) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 7231871349203642138632) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 1062958370958917674) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (node (lf 161631833538599) (lf 7600842270470639566876) (lf 161631833538599) (lf 161631833538599)) (node (lf 128106595147913) (lf 88520081686540) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925351) (lf 82472901722126) (lf 1925351) (lf 1925351))) (node (node (lf 113809185431691) (lf 3539321) (lf 113809185431691) (lf 113809185431691)) (node (lf 131404458745999) (lf 9297996769550045495326) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232104534087) (lf 10805755926) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507192090831) (lf 1062930883167993876) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 954848893111279762) (lf 6346391613663047041048) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12416622761) (lf 9371873825534146887724) (lf 12416622761) (lf 12416622761)) (node (lf 14564368581) (lf 1157555959406379078) (lf 14564368581) (lf 14564368581)) (node (lf 16712016089) (lf 8781541976481743814682) (lf 16712016089) (lf 16712016089))) (node (node (lf 8043618171440365453450) (lf 7379535382582227583000) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1056829) (lf 7600977402648716738632) (lf 1056829) (lf 1056829)) (node (lf 6241869853) (lf 7305793433487435923464) (lf 6241869853) (lf 6241869853)) (node (lf 3277077) (lf 909835981346619442) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110512261111943) (lf 3391821) (lf 110512261111943) (lf 110512261111943)) (node (lf 10920940896786848227336) (lf 9297996768450533867548) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 181425459003467) (lf 725162012908371982) (lf 181425459003467) (lf 181425459003467)) (node (lf 66527500509225) (lf 909805195020877838) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600842271574514024582) (lf 5829855753602429288464) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879702697) (lf 8855419026968287068190) (lf 11879702697) (lf 11879702697)) (node (lf 131405532717255) (lf 141298384584742) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372026984762365821102) (lf 8560181044298291658772) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 87421443301511) (lf 6420223625954293252120) (lf 87421443301511) (lf 87421443301511)) (node (lf 12752216218) (lf 9371864819434403758126) (lf 12752216218) (lf 12752216218)) (node (lf 1540282755513507862) (lf 15839010924) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 17114587327) (lf 891803990382493734) (lf 17114587327) (lf 17114587327))) (node (node (lf 121506572230805) (lf 9371846792941266337816) (lf 121506572230805) (lf 121506572230805)) (node (lf 1450145) (lf 9372081008709192351820) (lf 1450145) (lf 1450145)) (node (lf 16980353181) (lf 78074720927756) (lf 16980353181) (lf 16980353181)) (node (lf 3391773) (lf 8560199085085080240196) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (node (lf 163831125213227) (lf 6862945487022662680606) (lf 163831125213227) (lf 163831125213227)) (node (lf 51132458688581) (lf 1071945231530573838) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726091) (lf 8781695092272004923406) (lf 15906726091) (lf 15906726091))) (node (node (lf 6493974569610265067656) (lf 7526983229984559317008) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11363464596172608782356) (lf 9150395800859894513704) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5436465169) (lf 141300398063658) (lf 5436465169) (lf 5436465169)) (node (lf 3031090) (lf 909809593067323414) (lf 3031090) (lf 3031090))) (node (node (lf 84628054252200188107210772) (lf 7600833261072361553944) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058205) (lf 8043681235024925491252) (lf 12685058205) (lf 12685058205)) (node (lf 5973401625) (lf 5682263782215928414216) (lf 5973401625) (lf 5973401625)) (node (lf 3227907) (lf 129753513033766) (lf 3227907) (lf 3227907))) (node (node (lf 52231030431767) (lf 6198817663272125448220) (lf 52231030431767) (lf 52231030431767)) (node (lf 1630279) (lf 1157502079175065608) (lf 1630279) (lf 1630279)) (node (lf 14967038159) (lf 7305604284502109274124) (lf 14967038159) (lf 14967038159)) (node (lf 3457321) (lf 8781695125257353756746) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 4630683653) (lf 3359035) (lf 4630683653) (lf 4630683653)) (node (lf 1319069) (lf 7600815248872875294748) (lf 1319069) (lf 1319069)) (node (lf 40136939708425) (lf 725160913262510092) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105567) (lf 108861046964236) (lf 2105567) (lf 2105567))) (node (node (lf 918820095555379338) (lf 3457393) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 61026049810471) (lf 6863008537417445982238) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323533) (lf 1071945231933227028) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135039063399415980) (lf 84672327663636) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10182981059645284720644) (lf 9372026932528314974224) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825655861) (lf 7600842279266732589100) (lf 3825655861) (lf 3825655861)) (node (lf 119861130461330) (lf 1157552660737228868) (lf 119861130461330) (lf 119861130461330)) (node (lf 139654621610166) (lf 891797393312661530) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 102815008792731) (lf 9150395792063801491480) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292335) (lf 8043681238323460374586) (lf 12819292335) (lf 12819292335)) (node (lf 14832853195) (lf 882780298319052808) (lf 14832853195) (lf 14832853195)) (node (lf 3293453) (lf 13556596778) (lf 3293453) (lf 3293453)))) (node (node (node (lf 22541666230281) (lf 3211591) (lf 22541666230281) (lf 22541666230281)) (node (lf 100616656707719) (lf 6862999529118679597084) (lf 100616656707719) (lf 100616656707719)) (node (lf 119310502109321) (lf 1157532865769537548) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 7231871352502177021966) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938927759) (lf 3391869) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071961176731410574) (lf 7822320294045380313118) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 52232104534031) (lf 88521021145114) (lf 52232104534031) (lf 52232104534031)) (node (lf 140203907735727) (lf 891794094777843732) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1237015) (lf 6862900447727854010392) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 8855256906177794457646) (lf 16711622825) (lf 16711622825)) (node (lf 1745093) (lf 1157554860163170378) (lf 1745093) (lf 1745093)) (node (lf 1711438235534327868) (lf 111061009776666) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 33537051025429) (lf 8043618169236979400728) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564861) (lf 8855365006862502707272) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 8781532959386884407304) (lf 8389369933) (lf 8389369933)) (node (lf 3277079) (lf 1044946171204288562) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110512261243017) (lf 3391829) (lf 110512261243017) (lf 110512261243017)) (node (lf 15637749927) (lf 9371864809538799108124) (lf 15637749927) (lf 15637749927)) (node (lf 113813212455051) (lf 1157516373229092878) (lf 113813212455051) (lf 113813212455051)) (node (lf 136904835915977) (lf 9529868302) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 44531361898509) (lf 5829873768000938803216) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879686289) (lf 9372026940224896368670) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491847) (lf 891803996489564198) (lf 131406606491847) (lf 131406606491847)) (node (lf 62129722695729) (lf 8560199058696801173524) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118207768879239) (lf 7379454317788934766616) (lf 118207768879239) (lf 118207768879239)) (node (lf 4094124061) (lf 9298086850338686091310) (lf 4094124061) (lf 4094124061)) (node (lf 14564384967) (lf 5460866824533992112136) (lf 14564384967) (lf 14564384967)) (node (lf 1056895) (lf 1071947978161668134) (lf 1056895) (lf 1056895))) (node (node (lf 8117414157133615939732) (lf 7896134288639582126104) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613893) (lf 9372026971011221946454) (lf 1613893) (lf 1613893)) (node (lf 8523604059) (lf 666609714020384780) (lf 8523604059) (lf 8523604059)) (node (lf 3359007) (lf 8781713136357328388164) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42333143965709) (lf 3539297) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538124898317) (lf 8043537107742221467678) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388872717) (lf 725164212334313492) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 6124994653782087483412) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10134659219) (lf 7379472327789397770256) (lf 10134659219) (lf 10134659219)) (node (lf 12685058197) (lf 8043600163634562908200) (lf 12685058197) (lf 12685058197)) (node (lf 5436416017) (lf 141300800765994) (lf 5436416017) (lf 5436416017)) (node (lf 16980287669) (lf 1044917583901769750) (lf 16980287669) (lf 16980287669))) (node (node (lf 6789122479188201341064) (lf 7379481339386699038744) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980091037) (lf 7600959378354602573878) (lf 16980091037) (lf 16980091037)) (node (lf 5973286937) (lf 7231790284410349322248) (lf 5973286937) (lf 5973286937)) (node (lf 3293443) (lf 111055640870954) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614550798358) (lf 6715326497336932417564) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 179226167279687) (lf 1157506477221642248) (lf 179226167279687) (lf 179226167279687)) (node (lf 14966972575) (lf 7231871351402665394188) (lf 14966972575) (lf 14966972575)) (node (lf 3260715) (lf 129757942218856) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 13355786375) (lf 3375425) (lf 13355786375) (lf 13355786375)) (node (lf 12081004712) (lf 9371702679952213475356) (lf 12081004712) (lf 12081004712)) (node (lf 57729259970569) (lf 1157507577001721868) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105565) (lf 130851279847436) (lf 2105565) (lf 2105565))) (node (node (lf 1171471) (lf 3424627) (lf 1171471) (lf 1171471)) (node (lf 61027123585039) (lf 7379535385880762466334) (lf 61027123585039) (lf 61027123585039)) (node (lf 130306960629901) (lf 88520752709654) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 7453232284685629177876) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 6641530511643681980440) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639541) (lf 9371765739143089799212) (lf 8120639541) (lf 8120639541)) (node (lf 1744981) (lf 13154656324) (lf 1744981) (lf 1744981)) (node (lf 139653413519542) (lf 909811792090644506) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 102814874558603) (lf 7600878297068635340824) (lf 102814874558603) (lf 102814874558603)) (node (lf 17114325167) (lf 8043708259921224646714) (lf 17114325167) (lf 17114325167)) (node (lf 14967070875) (lf 9127149576) (lf 14967070875) (lf 14967070875)) (node (lf 3326223) (lf 15838576682) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9740205143287027277828) (lf 3342663) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 819750800968704134) (lf 8043600157037493141532) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8560226109437932765320) (lf 1044923633632083980) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 78068681359374) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911367) (lf 3506557) (lf 96217938911367) (lf 96217938911367)) (node (lf 3288719377) (lf 7600977379558972555294) (lf 3288719377) (lf 3288719377)) (node (lf 61029271330831) (lf 1157532866709061658) (lf 61029271330831) (lf 61029271330831)) (node (lf 131407411798191) (lf 1071938082557018132) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 47832447049751) (lf 7822131139562495524888) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576050203) (lf 8855274920576303972398) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564368533) (lf 13557309514) (lf 14564368533) (lf 14564368533)) (node (lf 1153060608667254972) (lf 130852219371546) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 51131384569883) (lf 7527172385566955733016) (lf 51131384569883) (lf 51131384569883)) (node (lf 2105535) (lf 9372062992111659581512) (lf 2105535) (lf 2105535)) (node (lf 14832853197) (lf 8560199052099731406856) (lf 14832853197) (lf 14832853197)) (node (lf 3473689) (lf 1062977062656868402) (lf 3473689) (lf 3473689)))) (node (node (node (lf 900812294652502150) (lf 3424599) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879653513) (lf 8855419025868775440412) (lf 11879653513) (lf 11879653513)) (node (lf 120410416439435) (lf 891801246435426318) (lf 120410416439435) (lf 120410416439435)) (node (lf 132506789159081) (lf 107761669537806) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 82208726765350394861289480) (lf 7600761199080276983824) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16174686353) (lf 8855220874082240544808) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125297862) (lf 1157554857747251238) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279994892218925104) (lf 127553281785876) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7896026205551489900690) (lf 7895963151853741735960) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8389107765) (lf 9298239972726016966702) (lf 8389107765) (lf 8389107765)) (node (lf 1761479) (lf 76974940848136) (lf 1761479) (lf 1761479)) (node (lf 2105599) (lf 8707745999584586399782) (lf 2105599) (lf 2105599))) (node (node (lf 17044242358287) (lf 9298086838244058185752) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459212463588810756) (lf 88519813898248) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6376054815) (lf 8781316788803793485836) (lf 6376054815) (lf 6376054815)) (node (lf 3162407) (lf 8707773038774536716358) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9887652997286160605188) (lf 3342697) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 90673421238059478307651596) (lf 7379472335485979164702) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 88520618491924) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1639378441600868428) (lf 7453160227091591118868) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 1237139) (lf 6862972500923845558288) (lf 1237139) (lf 1237139)) (node (lf 31339772796967) (lf 7896044225443127574568) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948559) (lf 141303216980010) (lf 16174948559) (lf 16174948559)) (node (lf 16644735156) (lf 7305793441184017317910) (lf 16644735156) (lf 16644735156))) (node (node (lf 7969822190145161560200) (lf 7895990173451506008088) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228341791) (lf 9371846809433940754486) (lf 4228341791) (lf 4228341791)) (node (lf 16711885015) (lf 7231799291609604079624) (lf 16711885015) (lf 16711885015)) (node (lf 3416479) (lf 409642) (lf 3416479) (lf 3416479))) (node (node (lf 105014032031887) (lf 7600770212876601507868) (lf 105014032031887) (lf 105014032031887)) (node (lf 113812943986823) (lf 74775448141832) (lf 113812943986823) (lf 113812943986823)) (node (lf 778321) (lf 91268860657676) (lf 778321) (lf 778321)) (lf 3391789))))) (node (node (node (node (node (lf 1204363) (lf 3408175) (lf 1204363) (lf 1204363)) (node (lf 8191210140627843072142) (lf 9150296715071022415900) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1035945575865450695) (lf 909815644542287880) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1056857) (lf 891789696731332620) (lf 1056857) (lf 1056857))) (node (node (lf 95118293049483) (lf 3211631) (lf 95118293049483) (lf 95118293049483)) (node (lf 15906349229) (lf 7379481342685233922078) (lf 15906349229) (lf 15906349229)) (node (lf 121509793849541) (lf 141297176690708) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057873069) (lf 693635709831168020) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46731190542357) (lf 7896026197850478526480) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307581975) (lf 9298059825442386935848) (lf 34638307581975) (lf 34638307581975)) (node (lf 16174948553) (lf 141300800766002) (lf 16174948553) (lf 16174948553)) (node (lf 17114800311) (lf 127553416003606) (lf 17114800311) (lf 17114800311))) (node (node (lf 50031738740763) (lf 9371729699350954491928) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228243487) (lf 9371909859828724056118) (lf 4228243487) (lf 4228243487)) (node (lf 16711885001) (lf 8559982879317617229832) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 13153894442) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 13355901063) (lf 13355901063)) (node (lf 1324087980348211239) (lf 9371720694350722990108) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107132035271) (lf 1157516373094875148) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105553) (lf 8559955861018387841038) (lf 2105553) (lf 2105553))) (node (node (lf 1216014782356914191) (lf 3449251) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 105015105872015) (lf 8043618172535514284062) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 1071945232067444758) (lf 1695823) (lf 1695823)) (node (lf 1648379043718479918) (lf 891794094777778196) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 117110136316053) (lf 7895909108658213191704) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639145) (lf 8043699245025388494892) (lf 12416639145) (lf 12416639145)) (node (lf 1531274456747122708) (lf 1044943976006484038) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 2040041) (lf 7453376403172240179226) (lf 2040041) (lf 2040041))) (node (node (lf 8043492070650799079562) (lf 9150404799263056248856) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 516145) (lf 9298140900131284402234) (lf 516145) (lf 516145)) (node (lf 6241869909) (lf 1062924286098292744) (lf 6241869909) (lf 6241869909)) (node (lf 3490065) (lf 1062957271447273522) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110510650499207) (lf 3293515) (lf 110510650499207) (lf 110510650499207)) (node (lf 1384489) (lf 8043618171436002656284) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 10805673996) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642313) (lf 9529802766) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583703081) (lf 9371873817837565493278) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967751) (lf 10805788698) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372026984762366017742) (lf 8707745989688981749780) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 87421443301523) (lf 9297870665461944008728) (lf 87421443301523) (lf 87421443301523)) (node (lf 104466222637210) (lf 8855337970971087274030) (lf 104466222637210) (lf 104466222637210)) (node (lf 48934106488855) (lf 15570575464) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093889002892771967038) (lf 1044926379994726438) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 85837127663781805736230924) (lf 8855337958876459368472) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515697) (lf 9371927886321861476428) (lf 1515697) (lf 1515697)) (node (lf 14832803997) (lf 130851011411976) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 15972810802) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10403045515) (lf 3318163) (lf 10403045515) (lf 10403045515)) (node (lf 8560118009301034123400) (lf 6346436652957855711262) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1053962173398212746) (lf 1157552657113350158) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1117020816129196200) (lf 8707773007988211138574) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 97316511015053) (lf 6715326490739862650896) (lf 97316511015053) (lf 97316511015053)) (node (lf 1482805) (lf 7822230227550390878248) (lf 1482805) (lf 1482805)) (node (lf 8781650092016033906830) (lf 10804936746) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464107209818288) (lf 8781397859094644441110) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 31337759301653) (lf 9371702677753190219800) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685107373) (lf 8043618184630142189620) (lf 12685107373) (lf 12685107373)) (node (lf 1777753) (lf 8559928836122088685576) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 8707908129171172032550) (lf 3187075) (lf 3187075))) (node (node (lf 52231030431771) (lf 9371909843336049639448) (lf 52231030431771) (lf 52231030431771)) (node (lf 13691846853) (lf 141303082745889) (lf 13691846853) (lf 13691846853)) (node (lf 14967070927) (lf 6125012663782550487052) (lf 14967070927) (lf 14967070927)) (node (lf 3326247) (lf 8781713137456840015942) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 4630585349) (lf 3309875) (lf 4630585349) (lf 4630585349)) (node (lf 270361) (lf 6641584557038233780252) (lf 270361) (lf 270361)) (node (lf 1035945575865442438) (lf 1157555955245629448) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1827037) (lf 1071933684510507020) (lf 1827037) (lf 1827037))) (node (node (lf 112711552868493) (lf 3342703) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189349415) (lf 6862999530218191224862) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793849485) (lf 909815645347594260) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057627309) (lf 8559982885914686996500) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46731190509573) (lf 7600959357463881646096) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282290327) (lf 9372062974519473537064) (lf 12282290327) (lf 12282290327)) (node (lf 14430150803) (lf 891820489163980868) (lf 14430150803) (lf 14430150803)) (node (lf 17114521783) (lf 7231871359099246788634) (lf 17114521783) (lf 17114521783))) (node (node (lf 1270064576834289691) (lf 7600869289869380583448) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819325103) (lf 9372080996614564446262) (lf 12819325103) (lf 12819325103)) (node (lf 51133398212635) (lf 8707610875103090622472) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326217) (lf 1071965570347876394) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13745036271621) (lf 3227973) (lf 13745036271621) (lf 13745036271621)) (node (lf 100617059377319) (lf 8043564128240474112028) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035269) (lf 76974471397388) (lf 128107132035269) (lf 128107132035269)) (node (lf 1917158) (lf 7231817309306648477710) (lf 1917158) (lf 1917158))) (node (node (lf 87420906365063) (lf 3187075) (lf 87420906365063) (lf 87420906365063)) (node (lf 855780697969049742) (lf 9371783745845017919518) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197556295) (lf 10067386390) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192058063) (lf 1071938082556952596) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 954862087250813074) (lf 6420178589958019465240) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416622745) (lf 9372026947921477763116) (lf 12416622745) (lf 12416622745)) (node (lf 1777877) (lf 13288874054) (lf 1777877) (lf 1777877)) (node (lf 2072701) (lf 108861986488346) (lf 2072701) (lf 2072701))) (node (node (lf 8043618172539877081226) (lf 7527109335172172431384) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 466993) (lf 8855355999663247949896) (lf 466993) (lf 466993)) (node (lf 6241820749) (lf 7453367386077380771848) (lf 6241820749) (lf 6241820749)) (node (lf 3162391) (lf 1044943972181000242) (lf 3162391) (lf 3162391)))) (node (node (node (lf 92919001391241) (lf 3457357) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879653543) (lf 9371783744745506291740) (lf 11879653543) (lf 11879653543)) (node (lf 181425459019851) (lf 1157507577135939598) (lf 181425459019851) (lf 181425459019851)) (node (lf 1621361844068098120) (lf 1044913185855258638) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1187857) (lf 6420151563962208682000) (lf 1187857) (lf 1187857)) (node (lf 11879702673) (lf 9150566932148176764958) (lf 11879702673) (lf 11879702673)) (node (lf 113813078204559) (lf 882796790993436705) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762097385646) (lf 8707754996888236507156) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 100615985504407) (lf 6641584554839210524696) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548349) (lf 8043708253324154880046) (lf 1548349) (lf 1548349)) (node (lf 1540282755446259734) (lf 17248911468) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 140203773386943) (lf 909818389160411174) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 103914386186381) (lf 7600977376260437671960) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105521) (lf 9298239990318203011150) (lf 2105521) (lf 2105521)) (node (lf 1826911) (lf 5682263784414951669772) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 8781560013969997512772) (lf 3440925) (lf 3440925)))) (node (node (node (lf 15944059559941) (lf 3473761) (lf 15944059559941) (lf 15944059559941)) (node (lf 163831125229611) (lf 7379454321087469649950) (lf 163831125229611) (lf 163831125229611)) (node (lf 59928551710789) (lf 1157555955648282638) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 127552879132686) (lf 16040943819) (lf 16040943819))) (node (node (lf 7674638256168252850316) (lf 7895918111459421437968) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1387141674337476628) (lf 9371756729744811786280) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 7583965261) (lf 108862456250410) (lf 7583965261) (lf 7583965261)) (node (lf 16980582613) (lf 10066673686) (lf 16980582613) (lf 16980582613))) (node (node (lf 84628054252200188107210760) (lf 6641611576436974796824) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 9371864822732938641460) (lf 16980091061) (lf 16980091061)) (node (lf 8120901717) (lf 6124985639985762959368) (lf 8120901717) (lf 8120901717)) (node (lf 3252619) (lf 130853024677926) (lf 3252619) (lf 3252619))) (node (node (lf 52231030431759) (lf 6346391615862070296604) (lf 52231030431759) (lf 52231030431759)) (node (lf 47834058006599) (lf 725157614459142152) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587351) (lf 84671790792716) (lf 17114587351) (lf 17114587351)) (node (lf 3162411) (lf 127556905664586) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 9597689991) (lf 3391803) (lf 9597689991) (lf 9597689991)) (node (lf 1319065) (lf 7895963154052764991516) (lf 1319065) (lf 1319065)) (node (lf 48933166964745) (lf 666609719321985036) (lf 48933166964745) (lf 48933166964745)) (node (lf 1826977) (lf 111060070252556) (lf 1826977) (lf 1826977))) (node (node (lf 918828891648401546) (lf 3482023) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34637770743823) (lf 7822239229252087496734) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306960629957) (lf 10805739540) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218401956012) (lf 747678904822841364) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 86321931657363) (lf 5829873772398985314328) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825655833) (lf 8043564137036567134252) (lf 3825655833) (lf 3825655833)) (node (lf 14363033746) (lf 1157554859760517188) (lf 14363033746) (lf 14363033746)) (node (lf 139654621479094) (lf 1071941381091835930) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 120407194837147) (lf 6863008534118911098904) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292319) (lf 9150485882748046737466) (lf 12819292319) (lf 12819292319)) (node (lf 14832853147) (lf 891787497708011528) (lf 14832853147) (lf 14832853147)) (node (lf 3211535) (lf 1062977062656868394) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40133852274697) (lf 3227975) (lf 40133852274697) (lf 40133852274697)) (node (lf 127004935774343) (lf 8043591149838238384156) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595131529) (lf 891801246301208588) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 8707610878401625505806) (lf 15638257831) (lf 15638257831))) (node (node (lf 113811198713999) (lf 3416479) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781505959783715618958) (lf 8043681222930297585694) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197556239) (lf 88521021210650) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507191861423) (lf 909808493555761172) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 30238650343447) (lf 7379409281792660979736) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 7600896323561772761134) (lf 16711622809) (lf 16711622809)) (node (lf 14295802005) (lf 1071967772794011722) (lf 14295802005) (lf 14295802005)) (node (lf 14020102025498287898684) (lf 8707908122574102265882) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 51129237069845) (lf 9150422813661565763608) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564857) (lf 9371873840927309676616) (lf 1564857) (lf 1564857)) (node (lf 6241755165) (lf 107761266884616) (lf 6241755165) (lf 6241755165)) (node (lf 3375385) (lf 1062960569982206002) (lf 3375385) (lf 3375385)))) (node (node (node (lf 756688309946753158) (lf 3424597) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 97318121824393) (lf 8043708243428550230044) (lf 97318121824393) (lf 97318121824393)) (node (lf 129207314784459) (lf 88520215838734) (lf 129207314784459) (lf 129207314784459)) (node (lf 128108608430249) (lf 7305793436785970806798) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 26939175854089) (lf 6420169578360718196752) (lf 26939175854089) (lf 26939175854089)) (node (lf 16174686381) (lf 6641611585233067819048) (lf 16174686381) (lf 16174686381)) (node (lf 122609439662223) (lf 1157533967026012198) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279995991999184944) (lf 8781559987581718446100) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 118209782161559) (lf 7527028270378879615000) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107771) (lf 8855419035764380090414) (lf 8389107771) (lf 8389107771)) (node (lf 119311441649815) (lf 6124949611188743929864) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056893) (lf 11140481062) (lf 1056893) (lf 1056893))) (node (node (lf 8117414157133615939724) (lf 8043708241229526974488) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459212463857270853) (lf 9372026973210245202010) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087583) (lf 7231790286609372577804) (lf 6376087583) (lf 6376087583)) (node (lf 3408159) (lf 129755526299716) (lf 3408159) (lf 3408159)))) (node (node (node (lf 42334217707533) (lf 3178857) (lf 42334217707533) (lf 42334217707533)) (node (lf 59927477723179) (lf 9150341752166807830558) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132458639373) (lf 693635715132768276) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930605) (lf 675621310784782356) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403094675) (lf 7600833256674315042832) (lf 10403094675) (lf 10403094675)) (node (lf 1548469) (lf 9371765736944066543656) (lf 1548469) (lf 1548469)) (node (lf 7583965201) (lf 141302814277674) (lf 7583965201) (lf 7583965201)) (node (lf 16913465556) (lf 1062931982679687190) (lf 16913465556) (lf 16913465556))) (node (node (lf 7969714099905612644488) (lf 7527055291976643887128) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564735) (lf 7822320307239519846454) (lf 1564735) (lf 1564735)) (node (lf 8120901657) (lf 8559955857719852957704) (lf 8120901657) (lf 8120901657)) (node (lf 3318163) (lf 127550328553514) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614550798350) (lf 6862900449926877265948) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 179226167328839) (lf 725162012505718792) (lf 179226167328839) (lf 179226167328839)) (node (lf 17114587295) (lf 8560036924712169029644) (lf 17114587295) (lf 17114587295)) (node (lf 3309867) (lf 130857453863016) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 10134610055) (lf 3408193) (lf 10134610055) (lf 10134610055)) (node (lf 1409192) (lf 6862963500321660567580) (lf 1409192) (lf 1409192)) (node (lf 114912455614661) (lf 725164211797442572) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810593) (lf 666610813532012558) (lf 1810593) (lf 1810593))) (node (node (lf 25840603766799) (lf 3252619) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122169894) (lf 7527109338470707314718) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132676) (lf 141297310842902) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574799) (lf 8707610881700160389140) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108525670547) (lf 6715317487938654404632) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825541145) (lf 7527109346167288709164) (lf 3825541145) (lf 3825541145)) (node (lf 48933972254741) (lf 13154394180) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 1044919782925025306) (lf 2039929) (lf 2039929))) (node (node (lf 120407060603019) (lf 7822239225953552613400) (lf 120407060603019) (lf 120407060603019)) (node (lf 17114325151) (lf 8855364999165921312826) (lf 17114325151) (lf 17114325151)) (node (lf 122610245001371) (lf 882780298319118344) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375377) (lf 15972810794) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9740205152083120300036) (lf 3162443) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1035927981531660455) (lf 9371765730346996776988) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8560262138234951729288) (lf 1157552656979132428) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892551) (lf 882783596853936142) (lf 1892551) (lf 1892551))) (node (node (lf 113810124955783) (lf 3539325) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288703017) (lf 8043699237328807100446) (lf 3288703017) (lf 3288703017)) (node (lf 100948774286038799349235726) (lf 1044923634571608090) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773452495) (lf 9932521492) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1252030385236410391) (lf 7895918115857467949080) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 32439015923739) (lf 9150422825756193669166) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804037) (lf 13557047370) (lf 14832804037) (lf 14832804037)) (node (lf 2089087) (lf 91262820892710) (lf 2089087) (lf 2089087))) (node (node (lf 85835946946058649289785356) (lf 7600959361861928157208) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548473) (lf 8043708269816829296716) (lf 1548473) (lf 1548473)) (node (lf 16980353243) (lf 8781559980984648679432) (lf 16980353243) (lf 16980353243)) (node (lf 3490073) (lf 1071984262045827122) (lf 3490073) (lf 3490073)))) (node (node (node (lf 900812294652559497) (lf 3539287) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 15637815465) (lf 9150566931048665137180) (lf 15637815465) (lf 15637815465)) (node (lf 1053962173398221003) (lf 1157533965415399438) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 136904835670185) (lf 7453376396575170412558) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82209907429036952849072140) (lf 8043483056850111528976) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 32439284441139) (lf 9150368779262130241576) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191291231262545068174) (lf 1071947981584711718) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107241) (lf 129752305074196) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026202252887867526) (lf 8043537104443686584344) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094009373) (lf 9372026949020989390894) (lf 4094009373) (lf 4094009373)) (node (lf 14430036119) (lf 5460875831733246869512) (lf 14430036119) (lf 14430036119)) (node (lf 2105597) (lf 8781532975879558823974) (lf 2105597) (lf 2105597))) (node (node (lf 34636696870935) (lf 9371873814539030609944) (lf 34636696870935) (lf 34636696870935)) (node (lf 1459212463857246212) (lf 88520082333708) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 8523604047) (lf 81373255860236) (lf 8523604047) (lf 8523604047)) (node (lf 3211559) (lf 8781560015069509140550) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9887797121270329483268) (lf 3178861) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11068532865974057410572) (lf 7527046288075924013086) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 100344827939109294114897932) (lf 141297176625172) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639378441600868396) (lf 8559964871516177481748) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 1269907) (lf 7379481334988652527632) (lf 1269907) (lf 1269907)) (node (lf 31339772796951) (lf 8043618178033072422952) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027448465) (lf 1318954) (lf 14027448465) (lf 14027448465)) (node (lf 16913170612) (lf 107762206408726) (lf 16913170612) (lf 16913170612))) (node (node (lf 1269787) (lf 8043564126041450856472) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 9371864823832450269238) (lf 8523341883) (lf 8523341883)) (node (lf 14564384921) (lf 82472499068936) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 891820483057057834) (lf 3449251) (lf 3449251))) (node (node (lf 7010483411371519295630) (lf 7822131141761518780444) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 127008023060679) (lf 882794046778015752) (lf 127008023060679) (lf 127008023060679)) (node (lf 761945) (lf 76969169731596) (lf 761945) (lf 761945)) (lf 3440941))))))
set_option maxRecDepth 524288 in
private def p30738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7740d88285212e0a043f7847b107342e48518d0704360e5c85447ef819e06c404a802d013a00c40178033026a05fc0ee8285212e06f4007848b0f2e42cc3dac02d026a06c485747979e960cfc7a0447b805a0274018802f006604d40bf81dd03620a1484b81bd1e8a42cc016809d006200bc019813502fe07740d88285212e033c04a82812146086c6838377001206f47a2846903ba00cc017800f005211ec3da8f8088f70d5413881dd067e41e47d6847b051a0a6411f863d1f7111ee019802f0062035c06c8211001a003c005826b0fde1fc43b3876b10ee21fc3cb87b10d0602ac09f87e309760c64329847a8f6b003c674907b02821dce3da877310720fd283dc54520f5341e85a833f1a0e34141e950b599e633d41e94f459e8a0cfc7a750a1850a06c40ee817f026a00cc0178031013a003401681852142019476c9097a12e42d41db83c905e207fc095833314d9425e1a19097076e428c10d90a994de427449550a18362033c04a90a1215142e61788329025542de1c68342a153003400790a8a143033c0d88095030a0a140de81dd02fe04d4019802f00620274007802d0696428485a8251076e0f240ff8a6ca16b428c10d8953213a2be2859c2f12163094411050af85f2428e09590a3026142b6543909d125d42ae29a8518a0e71dac83950a99d96122c76c50a79d52122c75250a58f8e222c3fa50a38b0a426a63fcc7d18fe0f4a850cf6509163d8284fc63d047d427610b858902f5426e10b817aa133190c207509784260e440ff507d8c8218fc183c02b001106f60d881dd026a00bc018800d001e002c01681bd060e41f284ad0011081424e31d862ea1230d8c3f1508f8c7218ba846c0ab21171f84844c89f0f31421e29c8518a10b0fcc41a876b1082112a83dc5370a2d33a67bf848b1f1130be31f840e9137225c3e8485b8eaa177c3a348458eaa1d1a3f1c7570b720ecc0e3881f0cff22dc3e646038eb61b6c180c3b3112a225c41141bd91360774017803101ae180c0de80a306020c1e182830688f711ec3ab875b0cfd0c060d88033005e00c410880cf001e0c041aa83630fc621142c6800f019e421c3f1800d10b60254234844b185e20fa42dc0071d463dc429b8518908b063c3e38773108a113a3f1c7e3012a3dc42458f748fc701947ba4301801e06c48438ce906020c1a23dc7e30b72071c3e687d10efa1e04448884f0db611ec34047e38d0619fc2db847b0db621342a5c8b711210c06006800b0602207440f87870efa216c3e681c70bf217fc2db85b90fc60fcc2a590848fc730bc41941bd83ba226c30181b1005e00c4067800f20de0c14674907b06c606f43f19087a10e026c7b8849b1ef1421e1448f788fc700c4017906f060a08a4067802f01b20844007800b0fba1f843f187670ede1dcc43f87990f6a02ac0a08545094e33a4845908721120252843d0870c7e3dca845c5d90962151c306886b0efa213423d8682a11311a434150878006103c7b9507b806200bc0ee906f060a226c30181b101ae0844006800b0602207c3be87cd038e16b42db85b920f608a2842c683028221fc45787aea0f7033c00787dd0fbe1d9c3b5887f10821a0c83d844d1ee9180e017803101ae0844006800b06be09ec3fe88010efa1e0440f87d1038e180c1808307827e1ed43b987e304550c0618083070765420e461885aa1031fbc83fc8af10fd41f66168dd51c0a150c17c86fd02661ca4395817aa0f7019404a848b09223e9a83cc2891f6d41de81487f09137226c0189075852640a4839c7f104d530be3b3887f0d05226e018802f03ba0a4c837830706020c140d880d70422033c006800b04e20d7c44d81c70f9a1f443be8781103e20041d9827f0eae1d6c617809b08d219f443f87670fba08a244dc1dd005e00c4149906f060a0c04183835f0422035c30183b3103a1e1c44d86eca0e32044409877d0efe207c3e783b30c06071a837c227027e1f8c836c88b0f6941ae14a829b18b12d8e3b1875f0eba2d8c5af8675169941a682683f29077219c41d5067a066113a832d05b04dd1db63b68000a0c70a4c13750618022411e823800120bf40c43e2505d80c200223bdc77b0ff1416e3fb905980021dd63bb8774a0af40941f950558ef61f9a829c7e707ee41463bd883ca09f22c43cb504d9076219c3f24843913e210a825c48b07d541260d9801101011eae45787aaa08f06cc0c64b818d4a1a845c0504580320022821c29504d5410614d822ca07f104c1f9503b860a40ea81ec7630ec2189c3118635087619a281dc2e510161dac3ef822aa07314d437b4791915e1e4281bc7610ebe14e437b480d9116203281ac44d206700044219031913e1db2817c0e5002e01840635029a00208a25aec06120512c6e3b1875f16ba2c6a816d02107b540ae4338846a053008c004502787ee40968058840a04711341ef9021907e407e457882aa03b1d843ae855d0e25406e29a83ea96bb1d8c3af86790cf62d7258dcb1b0cea2c6280cc01f0011405e0309015802e0022809c46f07bd4046116900304dd403e3b0875f0df140363fb826ea01722c441a47f3913e1fca593c27908e62c9a804c55f0a35401e14a8d45200b08b4801c7f1200322c43ef4fff895e0fda654cca9052a327a6a2c29504dd33de67b82951a893ff632087149ff7189c31183f90871) (ReplayFast.packedGroup 6 0x99c0148440860f09542118306952325bc051898e924b246c051892494fb04d404e821702ea426c2b386110c32188c2c285890b1608045378ab5157227e43ac812315220c746158c330b5e16c45588abb06ea0f4c0eb8377012229f41ac8ce985de0ecc63fc811116e207a619c7590a562154618c77d11461c82615c2d3059a29f4856835905de2044409877d0efe207c3ff83b3052e09ea3e2c89f0f890bc618e87e2847b03e409641bd837a07740bf8135005e00c404e800d001e002c11e82f1076e425c583892b065a09440d88dd1186237d2583c32f160d0bc611e81dd026a00cc017803104220034007800b005a41c41788c2b125630cc10d81dd026a30ac6ef81b10266150c70942f18016003411e82f11867377c44dc2f904450bc6017802d026a41c40ee80310016003c0068211006608f406b81bd05e2226c495821b186530d62a1812c986700b4017813520e20774005800f001a08440188033047a035c0de82f1113606c40958dde94d71904317489b877606c409a81752136159c2c28589026229bc55a85b3043629f41af8a6a85e3077409a809d05e230ac495889b185606c410d893106b630cc1b989470eae16e40e387d30f0622f439a4c33843630d416983d3186630c460a4c35986a3064618c543026530ae10b90a285e306c409a8c7f12560bc444dc92d06be088c6158c191baa30546e8824f07a60d941b78935128e0cfc2dc827b038e226c4004c2b85ea05fc43f8c2b186233a412783d299d330b419f8c28986337c419f8df2985730c419f8c2a85e305fc10d812b1ba6375419f82f098ff06c409a909b19d2159c2c2858914fa2ad41af85b314d7071c3e7877f10ae149211ec1bd03ba05fc09a8033005e00c406b8211013a0034007800b005a08f463f8313076e0efc84b8a6b12560cb4193893112663a5c1a188389d2f0d6c74b4a6b877e0edc1998a6b068629b263fc0cf0362001c04a8093042202748388c7f0776428c4958937214e086c498835b214224f42d981c70f9e14a63bf88570a514286280858107c2428474d50a7877a0ed40d8821b0a0204cc2c085c307c2110c32f86f90d221cf2851c1752136428c08c858906b62a42852c2172136188c1e94c7f836205fc1788355214624ac49b8c7f0436140409985812149428e10b81752136046408d85890b162a4455a8ab9063a16cc83dc1c705de1f3c453881299d3085c6748174a0e305fc04e821303fe05fc6738185215131fe0bf82f105a60a1463f4a6b86aa0c4c1978333065229a45358e9785be0de483882ec99d718dc3174ce9842e426c31185850b1204c453787b586d61e5e16983d285e3425c43f83670f6908f60de81b103ba05fc09a8033005e00c406b80d9013a0034007800b005a08f43cb83b7077e425c1a1883905e233ac128821d065e24aa3cbc1b1019e024c0328003013607740bf8135042202743cb8eb719d20ee41de8e9706aa061467590a9125624dc12a822320f63acc19f8ea4a0f7140424d83e10dd624f44a185b30eb6071c3e787d30efe1e0c42b88bd0a561cd42b789470de2251274bc3b906ee04d475b81dd02fe084404e8ce7125a24ac49b893506be14041c6838f126642b4051893b1d2e0914321863d09c13a5e09a8eb71d323a5c13382ff0532191432e8603128533a675b817f212e33a41aa8ceb125a24ac49b8255049e140463f83c504460dbc4a385b9038e1f443c0880104fe19cc33b86eb12853ade10b817499d3425c67483c302ea24d41b282228f2f06c40ee817f026a02748518eb7030a429c854907b025a24dc2c0850107c21e5c2218255125542a61dd809d04020e6c30885eb0bea426c4bf80a313ad429e0bf90972152428c83d812d126e160428090a587c21e5c850c2550885425e10981fe9d6f04d485182f503ba05fc04e887f19ce04d485182f51d6e41ee093909b20f315fc28b4ce7877602741008391073618442fa909b135f26c4051897290ff0d0c67381ff0f6b24d484e8a9c847b06f40ee817f026a00cc0178031013a003401682850f6a08f41db83c9068607fc41c8ceb04a224ac537858902ed20e65368333126908f63da8281050a07740bf8135005e00c404e802d047a086c41c887f02ea24ac10083910bd6254c0c2895e847b0884006823d0f6a06f40ee8135135e3ac419f8ebe9e8b12c41f94ceb9d320cfc74b4c7f98fe0cfc6418c8707a526be142817f005e035c108809d001a002c0168ce906ee0eec0ba8ceb135e24d449c8931071a0e4c2db835b126625240e383150eaa341e3e983b30f0620924d7c3bb04020e442f585f5135e26d422389b099d700b404e802f02fe0a1467483bb02ea0034007808b19d60954765817f006600bc04e802d092600240148d071d6f0d2c49a4d07877608041c88611088226b2675c00d1d4133a61a18ce703fe05d449a4ce78426085c49a47b583621ed4178c2f102562c1e199822092cb259484e8b0690ff20e40ff83d31256188c84d48398426085c49547ef99d6339c1e9447b999633341e9423d84e206c40ee80cf001a003c850823d0fde019404a90a7091611ec75947ef9d523adc23dc33f031e4294136423d85020a140de81b103ba05fc09a8033005e00c404e802d212e11ec00180651e8a42cc41c90a31a0e086c11e839b215111ee016809d006200bc019813502fe)) (q (ReplayFast.packedGroup 6 0x24ec27d83fd2172096c22043ad84620aba14fc3c9077e0c4c0bf8135001a003c016832f06660cdc4f68a6f14d229dc2c48177024a29cc2b781ff06b2299c2948a7104b316bc61941ff8eb20bbc618881083a706f40ee817f006600bc01880d701b20844006800f001600b453e81ff122e24ac49b821504b20ed41dc83bd03a60a7c0ea85c70b96173449e8939128e086c496836110090a7e0e98259077a0ee40ee802f005a002c007800d0422036406b8031006605fc0de8a7d03fe245c49b892b025224f410d892d053e24e41d688058b5e430c4a185070cba1bac33990ba875b0a7c016800b001e00bc019800d0422036406b803102fe07740de8a7d03fe245c495825903a6086c094893d127216bc49683ad06a624d40c483930f8625243b587b10282176c866429f83ba00bc016800b001e003410880d901ae00c4019817f037a29f40ff8917125609641da81d3043624b4094893d023a0ddc10a8937026a02742e5850103ae022400490c7219624ec1fe90b9044a08dc11a8231215a432419c8269074209ec2f987fb09ca1e1c34e8805053d43261da891702fe08542e581d7001a003c016893503120e4c3e189490ed61d543d881410bb6432428084df09ca122c229843d0cba1b22865c3b906ee24dc10880a3215a0e541ce82311266252413386450cba197c4a189450d3e0c6430150c7805a002c007800d0422036406b8031005e00cc0bf81dd037a29f40ff891703a6047412c83b5042a172c0eb8089001224ac10d892d025224f41de8937026a02741d68353126a06241c68393071e1f0c4a490ad0ed6028c3d8893b028242e42a285db046e431c864c5e71282169c86650c78a0218ac2c3871a90ff19bc3174529842a172c04881d683a709641da81dd005e00b4005800f001a084406b8031006605fc0de8a7d03fe245c10a893103a607542d285c70b961734294893c83a700b4005800f001a084406b8031005e00cc0bf81dd037a29f40ff8931044609641da81dd005e00b4005800f001a084406b8031006605fc0de8a7d03fe245c10a887f127a074c0eb85a50b961734294c939128e431c3ab87350a5222e20e9c1dd005e07fc016800b001e003410880d901ae00c4019817f037a29f443f893d126e04d412c90a7215a028c49d84fb077a245c10a81d3012224e42d790c721920ce4865894907421d5417d813f0f621dac3e1818b0baa433449f857b0bda18aa866c5690a4b1834292886b10ab22dc42a50cb89f60ef41bb83990be624cc3158c2b0b0e1d644a250c986ee24d40c4838d07261f0c49989490ed60c543aa87b10766050441285690bb621c63c188710c19429e1c790a71269431e2d7825906ee07fc016800b001e003410880d901ae00c4017803302fe07740de8a7d075a0d4449a818907261f0c4a4876b0f6205042b485db218b1834434878711821d0a43fc259077a0ed40ee802f005a002c007800d0422035c018803302fe06f453e81ff122e085449b892b026a02742e38581023e075c043800910fe0ce485390ad014624ec27d90b90c5608d42f983a0a14f0ddc1ca839d1266252463fc755185521fe016800b001e003410880d7006200bc019817f03ba06f453e81ff126e160412c892b026a027449a8189071a0e4c1c787c3215a1dac05187b11276050427d83fd21721514220823718fd09660ee802f005a002c007800d0422036406b8031006605fc0de8a7d03fe245c10a892b214e0db412c81d50b96173410d8939128e24b41b090bc84b30774017802d0016003c006821101b2035c018803302fe06f453e81ff122e429c1b68215126e24ac09a809d023a04a449e821b125a1ffc1e982db059a250c85680a3127621fc86189390b9609640eb50c38b5e19e485d425989f6022400483fd2172096421e84410916184426f50b987fa00aa43fc02d005e00cc09a80311256245c1b6821b125a05fc1a9887e8fff1d7c3b08763128e25144a185b106c215bc33b852b04fe215c45387fea14f00b4005800f001a084406c80d7006200bc019817f03ba06f453e81ff1256245c49890a72172430410a81d507a6172c2e682d31272251c496835d217942e60ee802f005a002c007800d0422035c018803302fe06f453e81ff122e42e4860c371044542fe2b385870b02251449e831d0b6230ca85ec5b50cf642ee13f847f100621464398850a173084406b802f03ba06f4016800b001e0034018803302fe29f40ff8931214e245c10a8937125604d41e982d305b60b344968943215a0d643ad80a3127642e485481d70b4a172c2e68939128e19ec13f87391002225c45d50a9842a074c85450b98eb60d6400585cf0be625241c486a1217204fc3d8876b0f860624134827b0e8a42bc3fd50b9862a42d61d9884521672074857c8c3118142a627d862b0b0203e409750a7801a1d4c3ae875f0ec225244a3894506ba0c7417788110efa207c1d9837f070a062409f87c3214722c43d850a18ea61d743af87611292251c4a2838919cf0d7418e8ce883ff00b4005800f001a084406b8031005e00cc0bf81dd037a29f409a809d042607fc100839707360e7c6738377076a183c2fa892503aa2ae455d875518560be4548507192ea028c4df4c7f8cbe1c6a615c351062a0b7c1d98c7f05d92aee4c380a313bd2ae64b880a313390c1e0048307156b) (ReplayFast.packedGroup 6 0x84c0de8135006600bc06b8211013a00340058ae5103217d438d820090330e7c1cd839707220ddc1088abb135e24943aa8355037e26a43e983410f062062572c923139a26b44cc88158eaa0d540df87cb0f9a1e1c3be8815103e0ecc17f83408e371c6c3cbc57b15c91c6e27d8135019e0034007800b005a18ac38d8797000a247432b865f0e291c6e27d800300d6247426f86570cbe0fe438d47978f2e06b42dd812c95cf276c051898294e729cc4e64ae58b0e1c5a570c42109bd2836228809507d6375a4f5c3fd0011264e26f84e512db19bc364491d89f611041fd824504cd1e5e0d685bd012a24721d1c211157226bc4928a9105e30c5474b41cb85da084c09a8033005e00c406b80d90422033c04e800d001e002c0169097040e183c30886130c2a17ac2f885f50bee0bc40c88193032a072c1b683d3074625544b3895f12ba25643aa87c30146256c4a681290596076404b83e11d950e8e1b683d3026a02741669071074641f438941cf93721c5a0e5c2110396253c4b3895912a600243aa80a304b625344a882390621072e4b68211039641c450d8a0e8397084404e83a303960b3454889af04b61e5a0e5c3d3039e072c48ec3071bad0bc609a809d0426081c2fb85f10bd6173c17681bd005e00c406c8211001a003c00582f1123a24644b3895f12ba1d542d687c30382256c3e6877d10d618342b586f312c5247609a809d0426081c2fb85f50be2184c30882ed006600bc016891d12db1d5448f83a3139924764c9800b001a035c0178135037a0bb4178809d0426081c30a85f70bea173c48e87b5042227ac1668abb124a1d1c55c835f037e1f2c3e687d10f0e1df43c088c1103e20044b6827a93d70bdc1e949a984222aec4928ab9037e0e1417f8d06932700b4005800d01ae00bc0198135037a0bb41788993013a084c10385f70bea17c42f586130c22173c10889a90746286c83849bb80c6024a4d4c9a91373197c22089b78c7e1c724d4c923138a27344d685ad06fe07044cac743215e1f2a4c9c09d0426081c2fb85f50be2185430986110b9e08441b283d305a60b348388abb124a0e8c3a3835f037e1f2c3e687d10f0e1df43c088c1103e200413d896d0f2f1e5c55c496d870a21141d982990632260a3a3c969014625b21d1c65f088218fc50b871d00520c42178c135013a084c10385f70be217ac2e782ed037a00cc017803101ae0364108800d001e002c0168747123e0bc44a7891912c6257c4ae835b14190bc601782ed026a027410982070bee00b4005800f001a036406b8031006606f43a3891f0be217ac30a85cf04220e8c48e82f0923f1d543ac89ea923b04d404e8213040e17dc2f887978622190438942f184461e5c1a7891d06e6264c12d89ab134e247c4d4837f05e1264e49089b7132e26ec4dc831d070a1f8a48ec993123a26444ca8a0d8b5a06fc2b58a0c95b31e1443a4a77855e0954119840f088126364c9898f088e26323a3c135013a084c10385eb0b9e08443a3894f1232257c1ad81bf0b5a21863e5878710c2164a3a3c09d0426081c2fb85f50be217ac30a86130c22183c84b821107461d1c0028a1720e2273450d8a738eaa283a50dc22f0621285e32f8c2f0881283e4cc898b04b626b23a3c12b035a000c031806b0446375c16983d3050e128c1f3865f04ce426422043a38426088c169836707a50bb61098135006600c406b80d904220274006800f005a29cc18983b7078e0cbc1998329066e425c10385cf0c22184c2f585f10bea17dc0bb80f7141e0bb40ca812507461d1c12d8af515e61f0c578474795fa2bfc3e18afa87472bac57387c315d10bb60188a0f037a00cc06b8211013a003400582ed142e0e8c5718a1306b61d1c0df4a1780060abc15a863d0485283e3aa8759161d0e8e0de803101ae0364108809d001a002c01682ed07461d1c0df8a17141e286c50ec56b03fd1d1e00687cd0f9e1df43bf881f10260ecc1778aef070a2b821d1c3a314ee287450b8a1b001215ac15782b500521a7422087470c8a231c56bc72314fb1dfc4524a7786b62bac5768ae90b5a15ac50ac1c1141b18343e688b710d50bb61088a77141a0d6c0df87cd0f9e1df43bf881f10260ecc176830315ee0e2456c4a0d942a028c5064a7795ae028c5724a73842604d40ba909b0c2216142c4858b0afe080410380f706ee0e441cb839f04b2065c0918a6914e227b43aa8759177927b653985a713da2dac6158b7894e72db46158b7a94e32ee45b48b770eb230aa534cb970eb22e445c98b950f87169c4f6429f9a0e06fa12cc2f90261074e45b87fc837b04d4019802f0062035c06c8211013a0034007817f03ba06f40e983b7077e0f2484b829f122e24ac1968327066a24c449989450eb2096c0c487c30ed61ec40a0825903aa299e2d285c10b8e250449e89ed8ba2433212cc21101ae00c4017803303ba06f40e9809d026a05fc1db9097053e24ac19a8945001a0cb4498832712661d6412d81890f861dac3d881410ad60c4c12c81fe900b0f8404b425b86f230aa12cc031005e00cc0ee81bd03a6027409a817f076e425c14f892b066a25141968931126e245c1e483bf06260034007802d06b20d741a8892d128e062429485cd0f8624e40eb876b010e1ec40a0856b04b6096449e425b878e0edc04e8581023e00241d6892f0146))) (q (q (ReplayFast.packedGroup 6 0x1d1e182906f01422672134c21b18ee04d4492874704d20d7c1c6839313523a1a1d1c2f9060f00b438d83b9077a0eec0e581bd026a0274006800f001604ac7448dcf04463a141388289074613ec3d883eb209612640458a710c220c1a3d8c4fb037a0034748800b1b9e003c74483b9026a00cc04e802d0b020c1c03287b1051a09ac3f8876b106a221c55c8423142e099c15484e29573129c1f98e8a942f129c21184d51d1e3a4c4d7c6d30d4d1ec6016809d001a06f40078e890b0204d427d83b9060e000c0058dcf00ca1ec4017853f0b0213ec1de83bb013a29c42f6898d0882195c32f8712931b13ec74883bd0772108c26a8e8f0dd63a4c14c86d313011fe6253800d001e3a2401683b90742247419c842304da3a2c3fc905107e51ec627d83b90be60e741cc84df084624721d1c02d037a00340e5812b0e360ee40058dcf0446003c7448135013a0e8c1f58501011626bc18343a38016003406b802f03961c6c1d181bd0256033c6e78e85005a088c1388c77001e3a24019858107c2025400180651d1a2184146838f072a09ac3f8876b0f6220d455c898d083e3d14745498d837a003463b83bd077600bc06b82110c56285c2a285e50282050c4c680a104b626c250bc02d142e1c5a55cc00d037a003c2988e88952304f44ce486187720ddc108892515220d6c0df87cd0efa207c1d98315063a2ae4573865f0616099a1d1c39d07320e4c1d1471b8396064c0de8033005e084404e800d00161c6c49b8923013e07a40f580a112ea26fc166886115c30f944f6c2cd06be06fc3e5878711820ad434e86c5108a2732430c12b18ea31e46e783d30f6b0a14111471b8396064c0de8033005e033c04e800d001e002c016871b13da218463a8c791d12373c3da80930136019424c83e114ef29c42f385ed0a2929c627d8ae10c55218609a80cf025a218460f8c2314d30bd41e98de9059a093c6f38311060a25c6499809f12e12186534821b10c2026a4f6c0cf0e3604d404e89ed18ea31e47448dcf0f6a026c0498e850a0212641f08003135e18ac53883d306ca09a41578a7704aa158c2204a71859a093c741829314e126be2bd851684d31d1c4d7826914e342b4050897893db033c09689ed184629a665e821b07c2026a4f6c135019e086c430809b183e0bd41e98de9059a093c1888de7060a2ae2430c5810a020f842218cb905ea097c1e9471b825631d463c8dcf04460b4c0e7c28507a5072e0c981bd026a00cc06b80d9013a0034007800b005a085c0ba909b0c2218842c285890b1615fc0e581cf10c203dc38d8ae9034a0e3438b486187d23c9238dca8705db0e5438b41cf805a04d484d857f0b12161431186210c22085c0ba8193037a00cc01880cf013a003c00582ed01ee04c43da89bb039e0b345438ae9034a0ce4173800f0016093c1f48e05207637d20e7c21702ea426c2c280f7039e04c2176d09b0b12161410b8175019e02744308aed02620bb454341cb826a426c2bf85890c42184410b81750422033c04e871b15de0ddc1cc8393039603dc57481a48397426c2bf85890b0a188430889ed00062bac0e549eda13615fc2c585890b0a188430c8af304460fa46f58cbb012a0a2424f845114d227b45384af383962bc610d809295df426c2bf85890c4218445768aef15d3000c0358ae895df085c0ba909b0b0a03dc09881a506ca0d12576d09b0afe16242c286230c42184410b817510c204c43da81cb0126000c575c06515d3137c271863b08191c6e09a909b0b12161410b8175150e0b341ce90a50e3603dc17a8130950f2ba405180a1150d2ba6559809f16891c6e09a88610e350bb616682ec90c3426c2c48585042e05d408c822305a6429414281ca8e3704d484d86c98afe161428b42ed842e05d40e7c2f52149072e1f48dea832706f409a802f0062035c108809d001a002c10982ed03960c4c1db9097040e173c2f885f50bee073c0ca819103261b244b389530eaa0dfc38d8325129e212e1a888158e861d1685983b28e37259c3aa895104b6253c19887168d930f1c1db809d065a0c9c19a891f0d920eb400446c984222a4455c825b135d073e09a809d04260edc10385eb0b9e08440e7891912be16b443081c0839f04d404e8213076e081c2fb85f1064e0cd438b41cb85da084c09a8033005e00c404e802d03960e5c1cd871b039e25544a680a312b217d427d82010322064c4f5800909ca427c01541cf8e36072c1cf839b072e0e441de83b906ee0bb41098135006600bc06b80d904220274006800f001600b40e785f5040206440c981970d9227344ba899914e627143aa85d5039a1d143158567102a272418c874311821e1c4508720902b160c2be89c10f86270a3a2c5d50eaa13f427c89c7137a1a842d4874511821e1c425847f0cf20f9610d896a839b171c2e581d1039a0f946eb46c989f627ac26f84e50cde002423290b9046e1b2432e86eb091210f20e7c1cb073e0e6c1cb82ed006600bc0169071102a184430985f1039d205601782ed03960e6c006821101ae0e444d7839715720e7c55d875504b62a44016871b042604d404e82010322064c0cb809d102a206683e8714902b1bcc28c471b83960e7c1cb839106ee0bb40de802f0062035c108800d00161c6c48c896712a620544a8471b83960e7c1cd839707220ef41dc837705da) (ReplayFast.packedGroup 6 0x4d40ba909b024a045c83c41c1872a286a0d5c193037a00cc017803101ae0844006800b03560c4c14f81cb12aa29bc509832f066e07a457181c11609072e189832d06660cd44c589371246072c4e4429f83560f1c1db8313032606f409a802f0062035c108809d001a002c01682f1060e24ac48c809f03d202844a689590e8e0a7c1ad894f064a0cc415782b50c7a1b141218003000a20623a3c4fb07960f1c3aa87590eb6259c4b189610d8a150632c86e8860f0cbc11042f183560f1c1db8313032606f401780d7013a0034005832d064e0ccc19a830705e10e0604e83c7076e0c1e12882ae85e308444b882f1013e0e0448b893103822512178c92f123625bc4c181cb83d207061ad8759053d06fe05180a1125d06ae0c981bd026a00cc017803101b20844006800b005a06ac0df895514de284c84d81eb0ace16142c58b01160a16cc3ac8a14837f06ac0c981bd026a00bc01880d701b20844067809d001a003c005802d213a24ac48c809f03d207ac050894d12b206fc0e081cb1832375c60a8221043e2b941b582cb035209a61c783d28397002c007800d005a04d484e892b123225640e084fb00c602540e583bb077a0e3c1ca81a912a2179c2de813d0c5615ec4ae41cb93760b2c15a86c314ed070663a8c791d1231dc110821f15ca0b2c1b581ca837f13ec09a909d123224ac0df82f101ee09a4096830700d629cc4ab85b703821f443c0884f08fe19cc17a821f07470b2c145430781ee04b42c084fb13d614dc21d42f1983e308c6f58c210442087c57282f50596072e4af83d30b5a0e740e0899512cd06fe09a909d039606fc07b806305e204b20e5c4fb07760ef41ca8951027a25742bd85ed07f218ac21d84df0a82412a0dfc135213a24640e5830712a60d540df87d10f02200407c8135213a24640e5830712a60d5427d812d05e201941d182cb0e8d0e8e4a5809b04fe0f842e18673093d0c1e1b2834285e3160427d89eb012a073e1f0843a839704ac09980070446025416583e1074506ae0c981bd026a00cc01780d70422033c04e800d0016072c0e781ab126e248c04f81e903d602844ba89bf0eee0bc460c8c17182a0c1c16689ed15c20f4c4b58367055e08bc50742f1801a26ec1788a0d142d0bc6491800d0016086c4c68a1b131626b417889988eef248c134830715c106ae0e781cb032600bc067809d001a003c005877703560eec1de8abb141a375c3cb8ae503520e3c3fc8003000a069a3cbc7771576002c00680cf0326073c0d58a0d001e375c0e58135006600bc0168861073a0e3c1ca81a914d203fc0d2800300d6376c3cb858d005a00bc019813503262184006800f0016375c1de83bb07722bac13382a90466377457384b7083e113c82b8dd895d710bc2ce862a95d3179c31541ab8eee073c0e58193026a00cc01780cf001a002c0168abb0356086c4dd8c19182a218457482cd07a52ba617b877695cf18ac22085e5081d218643087de83572aec3bb82e7039e064c01880cf013a0034007800b03560f341e782d31376375c1278ae51ba206a419c903b1ba906ae10d89bb1832375c60a83d306ca2b940d4c1ab000e06a2572c4fb0bce29a4538862b08a216041f54abb85f21dda55cc5e50c5529de35e862e8dd71d8c28386ea94e70f842e184a0941b086c4dd49a98bce13ec1de83bb0b7a114431584e309be10a41548266924b1d8c3754777839e03fc3bb48618146028485647778396073c1348193037a00bc06b8211001a003c005802d13522184146838f035206942c6806300d6088c6e98ddb04e209ac3fb8777108e24942274861877a0eec134809d141a000c031806b182e375c43087f914e606a23fcc38d1baa25c418287f91ba128361de83bb04d2033c04e81a7034a0e4c53b84fb13d6179c26f8599141a16043154a7790c21d5455d49a98396073c0c9800d001609a44d480631bbd29ce2f38a7114d316ec2de83ea93530694111898d86ce0d1238dc50113d6179c22884de84d303dc09541cf8396064c0de8033005e035c10880cf001a003c0058269000e1c6c49b809f12ea073c57981211319073e1668223142e073c50b89a90265285e1ce838f072a29ca4d4c2cd0e8f150c1d1471b84d2001c0de80cf001a002c3a3871b131b2bc46e747f98c8209123efc93b013e25e23a3c747077a0eec1348007000a072c0c981bd006600bc01880d7019e0274006800f001600b411182710e363a246e78c770512025474284690a02122c24c8e8d135221842538a71131a112c30885f3088221043fc82550ed60bec74187df0526089a4d4c02f01ae0844006828d04d61fdc3bb88470896249605090a712611ec640f83b28e8f09a400381cb032606f401780cf001a002c3a387b10436024c6e78c1f026a29a23d8caf118451d1e0de800d0016088c169871b039f31d463c81cf1b9d1c6e07c8268874732f46f58cb9039d09a60e58193037a00cc01780d704220034005871b06ee09a449b809f12ea0c1e1ce838f072a2b92134c71b077a0eec0de80cf013a0034007800b060e0e8c7448dcf0436024c04d806509320f8453b81bd001a0e8c0078e890016373c06783070436026c24d8e910126019474685011d0a00b438d83b9077a072c0c98033005e00c406b8269051a0e5474387471d060aa412a8e930dd23a3c25b86d313b1)) (q (ReplayFast.packedGroup 6 0x24744e2829f062909a61b682150b8e04a431581d503b213e4031821b012d07364d682150de6270413481cd0c560a7e27e84f9138e26f41f28353218509a61f482f91d1108d616682151316285c11a83d30ea61d7c3b089cb19ce272211ac36906ea272c3ab81c1141d05d6016800b001e003406c80d7005e00cc0c981ab022e08540de813502ea0db413482350c32188c2bd85870b020a7c16683d3073a0bb214fc09f042225f44c1897b0eb21f0c38d897e846b02840f581e90422033c04e8235053e1d4c3af87610f2e1d143fc89db13ba274c292c56f0a491d163a28761125d1e5e0948c1918f2322c10d806310090a7e166836d042a04d41e9839d071e0e5414f891f0f2e1fe44ef899d13b60c6440c89d30ade24744eb85c10bca18ac2808507139e27642d7860d10d221ac43687870efa1dfc460884d114a21143d9847e8f2f0db410a82cd07a60e741c78395053e247c3cb84fb062a1f443ff89e513ce27844f1856f12391ffe09e899f0f86268a3e8c36d042a171c09481d503b2018c2e7c0ff035d0a7e37987ff0de21fe44ee89df1362274c3ab87d0846b07ac04f813504220274430876f12fa04f44b8823512f615a414f87530ebe2614292c5b10a490a7e27d831512fe1f0c3ab8759130a1bc44c1426986da0854108809d053e0b343a282690c4615ec2c3881c84d31d142e7893b0ff209a449782cd06da085440ec3d3073a1c5a2e7c7451266212c3a9875d0ebe1d843b18949128e25144a185df070a0c6434f884511821e1c40e83b306c2173a425c745059a0db410a83d306ee0e741c78949126a177c42d8919128a206449e856f109624744a085c1157124763aa85a7218920661b682150b8e04a40ea81d900c6143c40c49198eaa1bcc378893d128e1f461ab85b10fa1216e1b68215059a0f4c1ce87450ffe1c5a425c5df0eaa14042838939128616bc34f860d108a42bc43447ff859a197c13382330e390a7e108809d10c20a7c30c857b0b0e160449f8945127a1d643e189410e37145c1a7c36d042a04740cd81d4853f13ec3b7893f053e0d3c4a28759046a24f43e18941062a1ffc2e7c21b125908d61b682150b8e04a40ea81d900c603fc4f58009046a00aa1a7c4fb0ec21bcc18a86f1127a25044a387570f850a7e3b78269125e1dbc49f8269053d0c5610a891c84d313ec10a87610cbe26e437984430be60fac2e5862a82eb00b4005800f001a036406b802f0066064c0d58117026a084404e817503d207ac050871b0b9e159c311857b0b0e160442d879703820b3410a884b1342279418a875904b607fc4d9834f04d1212e1668215027a269c4cf8759063a212c3e183d31866268c2d789a913351e5e4ea87451521173e16689190b9e1e5c3fc8745042a248c4d089e50eb2096c4d98369071e24bc1e94923827a269c4258923125f1d7438b4923842a0f4c1ce838f13561ddc4cb491d8b822ba2425c31d0eb20d3c67445cf859a08543a2899d062a24742e789db0eb2096c4d8836907a61d7c42589dc923b0e741c789df18fe26c248cc98f0ff2216e4c8813d13121d161ca87448ff313ec2f683f9088213943198a768f2f13ec16687610cbe173c2d28441073a0e544db471b813e085409a8211013a21844b784fb0e36159c30886190c4615ec2c3858112fa260c4bd8759063a1f0c619897f0b5e25dc2288a7109420244111471b89f6027c0f581e90422027438d89830eb20c743b7897d027a25c43fc87970ebe2614425c35d19d11e5e10a87970c551fe62e085c712fe1f0c4bd47978ad60c743ac85f3130e1ddc4b9879705a60b6c4b4898106b20ecc40e881f10421e1c3be877f11821ff4452884504fe1ece36987228eef0c743ac884a8edf13ec2f683f90b4a110426f84e50c661d743b1896c8e3713ec04f81eb03d20854108809d0ec2197c2d2844312fa04f4572897112fe1c1c4c387550f8625ec37787f9130905d6016800f001a036406b802f0066064c0d58117042202744988175051a0b34853874512661c6c2e789448e3706ac10a8193005e035c108800d0eb20c7412d871b126a02ac1b4879907a61dbc3af87b3128e05041ae8a1c8e8b0b3411782ae8e370c743ac821504b624d41b483d30eba1d7c3b18949128e250c1c2835d0d3e1d1442d45cf842a1d8486083d282eb24c410a81350422027443090ad02ea173c2b386190af6161c2c090bf127e251449e89470eb20c743e18375186625040ea85af0336067c38d89388b9f24c485084fb042a169449f8777123225143ac85ce923313ec32f84430e0e2b944a489410eaa17541c487c3127a1bbc4a387f986ba16ac3e8c7430e6a230446188b28eef169449f8777053f25143ac8a6709f6085414f477789f6197c22083fd123a0b4c11141759262428410a81750c2218642c090bf025e251c07b83752152075a178c529127105d610a8931214205d44a2875909f6169449f82f10b9f173c533862a8b9f0c743ac85cf0be625241c487770f2e212c49a4797842a0da41c683d28eef0e2418e875905a60b6c496894306b21a8485a45a589f608542f683f90c5610ec2e385438b960faa178c931042a42840ba89450eb20c7427d893f0ad60bc449e8c330f861694574894085e313ec10a85c7053f18ac0e5c5f30e2d05d627d85870cbe110c220854307f22b942894117842a) (ReplayFast.packedGroup 6 0x1343bb876f07ca189c30e83d1078a07b425284a307c21c6c3a28b1d00e628fc17681d70e8f01ac00447458eba1d8c5c58761171a192457b875f04361c0238dc75f0eba2e3c3b083e50ec62e2c62086cf8cee1c0410d8b1c83db1d743b18b8b09ee1d845c68577041e1d7c5c7875300da038c3d087a30f4a1df43bf87810f9a22d43dd882310de05bc0f68a3f01222c7433b83610e6507b609a875f0eba2e3c3a9861507a20ef42dc83630c1a07141d981ed02fe080c54d44eb87ca1d743b08b8d0ec62e2c3af8b8f0c4e188c30e83d1079613ac33b8675163a2dfc3e186d70e8a127c252806500da023c0488909147e084416485b906c61b3c3d0877d0f9a07140e381010e3615ac2bb8b871356143c3a3904502f11f0e3ae876317161d7c5c78677163a1d845c68321063a2bdc10d8b648f83022c00446d78ec21d7c37b46cf80da023c48482110d9d13ae3ae8761171a0f9460687771a8610b421b876317161dbc27588930efe1fac36b8577135601541268af68f670fd43cbc3dd0f13407c419477786420c8c57b805513551b5e1f28c0d1a8610b421b875d0ec62e2c3b784eb11261dfc4528761171a1d4c39244eb87ca1d743b18b8b0ea6189c30e86150dba1b5c27784eb09ee1a745bf8b831212129407284e48edf0b1c1648af700a624223a3c3e50eba1d8c5c5875f171e189c311861d07a20f2c0be909b0876303408d80270cee19d40048b1d16fe022c252474587ca1d743b18b8b0ebe2e3c1f08b7f0cea303421b8d428e3705fc1f2875d0ec22e343b18b8b0ebe2e3c3a986270c3a0f441e2810103aa28fc39285670366229433b86750efe2c745bf87a3094a023c48482c90d9f13dc0714605859213dc36e456786c616e439287391146150e45b88b487cb0f94080875d0ec62e2c2a18af7058e1d845c683210ace19cc3a9862307a20f2c38d87250c0a15dc36e89ab112605f43bf802d0fd609321f2c75d0ec22e342a18af70642159c3a9871b07ca1c92366c62707a20f3c36743ffa07a198a1f2c7530ebe1d745c78761171a159c2a18af706421b345c2876317160b1c1f286930ce6189c31186050ad615cc36e8b8716fa224c1f0877f0c5e1fac1ff824d005a10ea38dc75d0ec62e2c1638761171a0c843af83e50d261a542b386730ea6189c1e883cf114a22a43bf878111261fb436e824d09ee00b448486cf811e03ca366c56f0b621c9429388551145169617386f88a871d8c3af83e50a85159e1f2875d0ec22e343b18b8b0ebe192457b854387f61a522a0c6d9013a1a7415a45258f0a1f021fdc7610ebe086c37c43e58ec218b43ae87148703061466443699706178454d43598b72071a18ac67f11450c4e367862d0d990bc631183d1079605e400c817c85db18741e883c503b203dc0eb429f9a6212bc6a942698c76103a12dc165046b000402081eb0ec907fe3ee81eb915e1e220e7c7e720a20fd20e6c3cf077a009400f82ae8397157c20741bd81fe019c00441ab8eba17cc31541a183420d5c1a98a248343287c1b08a4c833b1d642b585d10c19064e53e882082eb14040e741178c2a1d744c94033877a18541024031806600bc01880d701b2084404e800d001e00b40c981ab042a045c18983cb160e05d44958955013e07a40f580a1129a25643a384fb033a256c11a85670c2218642bd858712ba258c09e87c312a2257c1928c330b5e255c2288a710942024410e419d89f60f2c10a81350b8e160431585f30bda259c4ae813d12a20cac1928963129e1ddc4a9829f03320efc85b4175870205d20ccc19d033200220bac327160e02740df89710fbe05d404f813d12ea25f42bd876e82eb2c1c0df87df064e25c419a832d07960efc1898211126e24c44a2875904b620e40ba893d0ade07fc1ac892d037a15ec49f87c3186625042d781a105e106f627d85a5062a24fc3e1894082eb06fc3ef84fb064e0cd41e582150b8e160431585a50395045e0d58193026a00cc017803101ae0364108809d001a003c005802d02ea045c4958955013e07a40f580a1129a25640de81cd0ea61d7c3b0896512c609a4292895a84d31d8c4b081291832322c1f0821f12ae0a2433a8c92839b0734134895b046a18642bd895d0f861c6c4af429f847242e2134c36d09f608542e385810c5617b44ae813d12a20e541e982cb043d06f609a894f037a1d4c3af876112ca339c4b141bd929e255427d81cd037a256c11a85670c2215ec2c3895d12c61f0c18e895f186616bc4ab845109be138c1fd8a76846b256c27d8315046a257c3e1895c837b25542c081bc839b1d640e68962846b13ec10a85ed07f218ac2a1843a839b13ec3aa875b12ce258436282d10a8106f64aa84fb042a171c31585ed12ba04f44a88395037a0f4c165821c837b0dc410e4175835608540c981bd026a00cc01780d701b20844067809d001a003c005802d022e05d449b809f03d207ac0508975137e0b3411a836d04d20f4c0e6839d072a159c30c89cd133204f44e18579138224744e2834f053e067c0048405046200aa14fc5790c4218441f48f1b060a155478782a909c909a63a9875f0ec2272c4e48269025214944e042698ec6271c3af89cb183231e4645821b00c625ac04b86770936324a0e6c36d059a08541e9839d071e0e544e689ad133204f44e185ed039a272413489c10ade)))) (q (q (q (ReplayFast.packedGroup 6 0x1d7c5e6862307a20f2c5b7835d063a065c4e8817d02020bbc409877f0f9e0ff41ac8a5487fb1d843af81250df5065e3b0875d17960c743af8bcd06ba1d8c5e482c904220a743a9861d07a20f142bb83fd0202041452a81d500c60ffc3be88b5032e07361d9882103331dfc4528720832f1d743af8bcd0ea606645608197178e16ac39a41998eba0f2c1de837d070e0e0c5cd8b4d0112066411881cd06210ffe3b0875d17960c743af8bcd06ba1d8c5e482c904221d4c40f88a307661c9432283e5033200245cd819106fa2b021fec7610eba2f2c2bb831d0ebe2f341ae8763179213dc1648211053a01b43a9861507a20ef417788110efa1e843dc881f01be05b41d9809d026a07a41038ac0853b0da41e783c505160a721f2c6270c460f3c1e5804d15690a763ae876117961d8c5e4829d0c8e2ecc3248b0b07ca244c1b4875f179a18741e883c5165219dc620807314aa226c0ec43e58c4e0f441e7805301e50a761f283ff0eba0ff45b7876117961d8c30e83d1078a0be40ec8a5508a62c2c33486630c620c843ae875f179a0f1430e83d103b229541b185b9041a188c1e5847f12260a740168035058f05f44e8429d8ec61d745e484f7058e1d7c5e68753079e0ef412687e90fd61df43bf88b50f462084449873901c20ecc36d809d053a0adc5b1447f8ec61d745e482c70ec22f2c3a9862707a20f3c079802d00a209344e887ed0aee1e04454872488a71d741fe8b6f07ca0da43af8bcd0ec62f2431383d1079e086c1328b2901e6047c48943ff8ec61d8431b82550cc50ff63b0875f0b490f961e28369079e1d743b18bc90ebe2f346a1867705162ca21b4c7610eba2f2c3b18bc90ebe1a6c80786930c5a086c33182ed961619246a441ed8f9a22dc3dc41218f02225208fc1b104e219dc039809b188102de6028c010826302a05ac045001102461e783cb202a099a044c6d70eba1d8c5c58761171a02245be86470ae613cc3af8b8f0ea6188c30e83d107960f1437c8091163a0b0c33b83610dba2244449877d0efe22d445287390e4a16e42d58323147e2e244d5812903aa0d3c0be8179033e4112048c0910ec21d7c3b180890df2086c33440918eba1d8c5c5875f171e0f943b08b8d01122df43238d430cea2dfc33b8b1d0ae602d4036808f0122242451f84eb0df20c8410d8af6816b1d743b18b8b0ec22e340448b7d0c8e1d7c5c783e51a8619dc58e83cf078a0a2a044c7610ebe1bdc31381ed005a188c05a84410c8a047c1ea875d0ec62e2c0448b7f09de1d7c5c786750b6a1d4c176806d08fe2134427877d0f02224445d86dd07561ce205ac11f07aa0f943ae876317161d7c5c7808916fe19d45f384ef0b6a07b40168761171a1d4c1e783cb077a108c0908d430c922bdc1338643048a0bb403683fd08fe1c6c426877d0f4221ac448860d016a2424164854101bd02d63ae862707a20f3c07880b7016a0da2176c75d01122dfc0f6802d0c4e0f441e782ec823f1d740448b7f03da00b431383d1079e047c176c0f305da242208fc3ff03da00b4311862708760ff408f43ff83da00b43118627087604843ae876317161d7c5c7808916fe19d41f283d10796324c0be89ab02ca329407e855f02bd0ff6090875d0ec62e2c3af8b8f01122dfc33a81ed005a0f9431383d1079e001c03180610066330c0788c6b153624240ee80a1194a2e0c1fc8162823f07b401686230c4e10ec09084430c8a1d743b18b8b0ebe2e3c0448b7f0cea047a090c75d0ec62e2c3af8b8f01122dfc33a81ed005a0f9430a83d1079e0f2c1e283bd0046009c2008207214a32945c38a9b027226aa044c1ed005a1d8c3b086270c46022436b83e107fe110a044c1ed005a0f943ae87610ebe189c311861d07a20f3c1e583c50966048432284430882099c1f08029170a1c0417c8c9302fa26ac0838165147e32940ec808903aa03ec004412187ca189c30e86d707c212941f284b31a86195c123846903da00b4208875d0c4e188c30e83d1079614741f081751a2e127c00783d900ca20ac41687670ed61f743c583fd023e324c0be89ab02ca18bc65284530395047e3ae8761171a1d7c5c787530e360024090811f16ca28fc18e856687fb07b420883e50eba008c01483fd007e31ac66e8b830146089a259c1ed005a0f943ae876317161d7c5c786270c46187433b87c3163a1b3448484b3093e1294221843b00ca01b40488645147e1b3c5c284eb0e3707b4016875d0ec22e3431183d1079615ac2bb8b87135610040be811b001113ae3af875d171e0d8c2dc8763171613dc16482110ec22e343a983d109d51b3e3af875d171e0d8c2dc8763171613dc16482110ec22e343a983d10ade13ae39288a3114a1df43bf87cd0f4621b40e280df0c1a05fc0f2809d00662a6a259c75f0eba2e3c1f087610ec61b3c5c541ed87ca1d743b08b8d0ec62e2c3af8b8f0c4e188c27586450c922bdc0f68c0d088619dc33a8b1d16fe086c1f0870083db1d743b18b8b0ec22e34275864915ee19143af8b8f0ea61dbc02a805313562424107857709ee07b45bf85b50cea0bb403680e30f421e943d3877d0f021e0c426886f113211fc23e860d0db20f542598b831ff61c5a176c75d0ec62e2c3af8b8f0cea0f941e783c5188201dc1458b1c83db1d743b18b8b0ec22e34275864915ee014c48480551356) (ReplayFast.packedGroup 6 0x1d4c05f80c115aa2d7c1c382bd0802037c06e85fd02ca07e43ea878711421c92200c75d0ec21d8c5ec83230aee1d4c1d6cad70f45012e3ae8763008627a448a81990236188c313843b07ca195c1e783bd00960b0c1d68116858706643ae8763122a1d845ec804313d215dc107806d0ebe2f6c3a98bd105862d7c18980a3057a31bc62f80df097212bc3d28c630f02122c43781970b6a1832161c3cf077a0eb208dc00500061d8c3ae87610c2a0f441e783cb077a009c0118029040e099c56a8635023619845ea89eb02722f440508c4e83331d743b18915000a000c02189e9041e01b45868035058a066417682c30efe1e8c07180dd09da02745e889eb00950b0e01a875d0ec21d8c5ec83230aee083c3a986270c461eec452816f026a0b0c0ca84408587001400187630eba18541e883bd13d6008c5e88bf1040e028456a41998eba1d8c48a8b0d058a010c4f480350ec22f641918577041e01b43a98017003a017c161819901c50b0e3ae87630ec2189c311861509e213b40cb8bd109be1394245843904f718c4331414d8eba1d8c48a9037000a000c3b08bd9008627a41918577041e1d4c31386230c2a09ec0a684f109da13d40cb8bd1177627ac1618b0d006a05c45fa87bf002e1e0c26f88ab0916065421c42c3800600144f5875f0ec2188c02681750ded09ee81b875d0ec6010c4f483cf077a0af416282c116be2c34597823105862fd400b82ae832b1914391414d8eba1d8c48a903700061d845ec804313d20c8c2bb806d03d200dc01a8bbb161a0f9432282c3165e024c1e2861d07a207543af875d0ec62f6c1b0876117b2010c4f483230aee083c03687530e4a228c452814d190e1df43bf8ad50ffa20840ca827b07660cec5d542c38eba1d8c01a8b0d006e2eec1f286450ec22f6419185770ea6100410d8b7105860bba200c75f0eba1d8c5ed835d04362dc20f4c20f02e2038c0a9c7bb114e1e8a0a6c20f114a22ac3bf87830f4620843df80df076607a40b6414995aa049609b83110111046e3b1875d0c4e0f441e78405003a10045e880f11776245401b80a117e1012e3ae87630c4e0f3c1e880f1122a188c30a84ed09ea13c45e88bbb032e137c245843a80871d743b080430096054c0aa87168097010c025875d0ec2052c0a487168097010c09a806d0ec61d741e883c5077a0024030806300ca012c0198a6515aa0534044815717aa1774092811a857f0a64670411b8ebe1d743b18bdb06c616e410683c5077a07143e587870faa07d41be811a829b1d7c3ae876317b60d8c2dc820d0c3a18541c1814d038a1f2c3c387d503ea175c0f7c5a317ad05363ae8763078a0ef4092c18102370d0c5d54043879e0f2c1e283bd00864292025c61d07a20f14031903703a9010e03687630eba1d7c5ed876117b2188c1e883cb02f20404092811b00120124025814d0086005c586866907fe2b5448a832117ca328c63382c503d207748488cc10392299208dc3d10796188c0bc875f0ec2046c08c86fa824b0f441e5862302f204043ae87630c2a0ef4030820715aa07bc0928a6483df082c031806d0ebe1d743b18bdb0ec22f643a983c50b720d8c22987cd0efa207c33c8b2f03de2c3419082bf07660e0c1be8089216e2eaa0f7c75d0ec21d8c5ec8055009e2eec48a82c103dd19e63af875d0ec62f6c2dc820b00da114c3e6877d0f42018401683cf077a020c0458915032e13c407182bd058a2d7c5868253055d07be3b1875d0ebe2f6c2dc84f50ea615cc106886b0c1a17745ea881f0f420d8c31183cb01c6037c016803703de27a41d9909b0632055c044467590e61efa2d2c5a50cea104c67b8cda8ceb335c67882951a5916966768d19052a334a2a5c06900420022229c363038d0d6607c8516816f0d6405b8d11083234521ffc7630eba0ffc323845287ff1d8c3ae83ff1775150630687bb114e21b2279c7810f490536311861507a20f2c1de814d2136005c10341f78faa07da277c8c30fa913ae0b881ed038d12ce129822088ff018c01943fb810600221acc0b7083a0d62163c7630ebe1d7416383fb17b5114e3268b0c87ff192458441258ec21d7c09281230df50ff6306872514fa21b21fdc67916610da600282f90256012411042c78ec61d741634359882a34a2176c7630ec219a43ae8bd913d22c345dd864d0072302a163c6750cf62cba161c725102222dc451429d886e0f9a0f9c7850f5106660cc87a2832f065c3b0876303e618cc33141f38ec21d745e5876317920bb40cbc29d00da1d743b08bcb0ebe2f343b18bc90ea6065c5d984f30c8e07cc1fd8b2883e70b0c33b836104fe1b742a587fc832f0a74036875d0ebe2f343b18bc903e600b4029891304220b2427b80e30f421df43fe819716de086c594867706c209fa0cbc75d03e601544e88053032e244a0f9c29d00da1d843ae8bcb0ebe2f34313862307a20f3c1e58359122603c403081f314aa02642dc836304362dbc18e8369020204141634369841a41ea0f9c627079e0f44078809d053a01b41b4875d0ebe2f343b18bc90ea6188c30e83cb078a023459482c30cee0d845f38c0d04fe1fec40082230f0e1e0417c87d5117605f464981d50e7227440b2817f0bf232940f981fb15810d6614e861d07a20f1406783590436026c04b806305f207521acc75d04220a7403687611796)) (q (ReplayFast.packedGroup 6 0x187430a83d1077a046c0bf820315aa060c0f7411b8eba1d843b18bd90ebe2f6c025813506c616e431183d1079603642b7820d0646041c0b881ed0385034e3ae876301a6046c2d08bd682370ef4069858d01fe01ac0d881ad078a0d1208bc3cb077a190418840d3809604d43b1875d0c2a0f441de820315aa034c5eb81831991034e02581350eba1d8c31183d10796034c06cc11b13d1034e3ae87630ec22f642bb80d30ebe2f6c1b185b9041a03545e9810703861f3c3bf88570a4d03563ae8763077a1854025813507a2080c56a81390a1a2f5202ac3630b720152069c75d0ec60ef430a804b026a0f441018ad503022eac1e2834680ab1cd4028cc311169013e319862e8097012c3be88b50ebe1d743b18bdb06c616e43a98734809b0c74177404b8ebe1d743b18bdb06c60834021876117b21d4c313862307a20f3c3dc88a300962dc402689e90aee0c8c0b7816d005a041c0798bd3122a00d401b8b0d1776086c5978073009e0654221404f85820f541f0819709e242f2026c75d0ec6012c5b887610ebe188c1e883cb009a05e409386f6809b228c021875d0ec21d8c5ec87530c4e0f441e7805117aa15ac02a891501e601340278b0d06421c8a02ac75d0ec21d8c5ec805117aa15ac0258b7110d61f5c3af8bdb0b720834021875301a6045c1d2832106322c340448055029e05cc56a85dd0c1a07e406c80d517d9045e3ae876300a22f54451875d0ec21d8c5ec856b011901561e883cb0c4605f401682f10eba1d843b18bd90ad621ac3d0875f17b616e4106875300aa2eec27a860d033a03842ee8bd7013a2b540a380330163068c00440518eba1d8c0258b71103e1d7c5ed8363041a010c3b08bd90ea6189c1e883cf02a2055c56a808906320e0c1d9805102e603cc058891480a31d743b1804b16e21f5c10680430ec22f64313862307a20f3c1e5817d00a2034c48a804f01de0134334809d192230fc0d981f081a71d8c3ae80b1858a0b04586821b165d01463b1875d00a2015448a82c51619012e40f87d70f721d7c3ae876317b60d8c10680430ec22f643a9862707a20f3c18e804b13d202c42fd856b0ae62f545dd812502a2055c56a808907060ecc0fc809d01de24540698116824b188c1e883cb023740dc0bc40d38ec61d7431183cb074e0b140698b0d03f2015456a81512135045e3ae87630ec22f640588573177615ac5ea85fb0f72012c4f4831d103e1f5c3af8bdb06c608340218753183a05440ab8ad501120e0c1d981f9058a035c586805517d902c63ae87630ec22f6418e88a3011b1d4c390404d809e01441ff404b863a08342bb810502d9010e3af87610df2012c3b18761009a010c31b8662808b225c3f64043817a0134058875d0ec6012c022876117b2010c4f483230aee01b43af8bdb0c4e188c1e783bd088610e401680570c860394120821f0106023415a800914ca16e41b18117020e2f4c317850f0d7a103a08bc20f09d502c6022804300ba0bb2026c75d0ec6086c597804d016102f63b0875f207101363af875d0ec62f6c1b0804d15aa012c3b08bd9008627a41918577041e1d4c05e40c181f602fe0318008817b08bc5af838705760732042c8a70f750136042804500121d743b18045010a0ef430a83d10162012c1878203017a05fc3b08bd9008627a41918577041e01b43af8bdb0ea6013453285b906c6071418a8720817b03dc00440b180961d743b08ffc815f20841d9408587a2018423f404d8c3a0f441e2819103a9012e0268045009603f4004404b8ec61d7c3ae83d1079e0ef4030806301220abc0198b5f15aa027c48a80850106065c34d82c719f2012c66e404d808a1d743b1804313d232c4026809100121d8c3b0875f0eba0f2c1de83110dee022409d850f17a902460308c72809b32c43ae8763008627a430a83d107960ef404e82070291012e3b1875d079e0ef404e8293055e2d7a023c193076501163ae8763008627a40258045003e008405880b316be0c4c0238ca91935011e3ae87630096010c4f48045015e2b54010801f07960ef409240458eba1d843b18bd90c4e18541e883cf07960ef407880190036011c022820707fe19a456a81251945012e3ae87630ec20f3c1de89150332012c0168017003601345dd84f50122191405e8b5f017e0ada05ec75d0ec61d845ec804313d20c8c2bb820f00da1d4c15e83ad01c502463ae8763122a012c30a8017077a0f4400c820715aa006c1e782af16be027c0488c5520d618e463740918ec61d74025801b079e0ef400b8915033201345dd84f5055e2d7c00e8627022e024416185a4816f1ff445b87a081231d8c3ae8627022e0c4a025c1990eba1d8c48a804313d2189c1e783cb0236012c5dd803709ea024405e80c104ce02dc1188237022e0b0a060c7630ec202fe3188660817b2fc460287630eba189c30a84e5181e12ec5e84091800a000c3b18761004202443198660809706640a6875d0ec6245481b876117b2010c4f483230aee083c3a9861d07a20f141f286450096027405f8bd109da10045af80bd15aa178406083a705822cbc10d8b71020a1c9453288a103aa1e1c0bf81f681831d743b1804313d2083c03680c088031d743b1804313d2083c03682bd0183100406f40bf809602740cc83e50c8a1d743b1804313d224540a6876117b20c8c2bb820f00da) (ReplayFast.packedGroup 6 0x34e414c804b0d2a128c69a8b6304f20d82025cd010176065c019806b1a72024414c827104d61fc445888350122340405d81971a720a6404e860f079e0ef415a87630ec218cc31f8d331a4a12ec1f98b510c8e2d4a019c3cf012202741de8197056a340431687630ebe0f44313861d0c2a0f141a480d90d2a10fc03280ef03ae00cc272845508ba190c6a980d3053204042d240338c3a0f141e8806503ae02741e7862701de0ef41a482b50ec600cc22c8d5305320e040268361120628b40398c48806718741e283d103ae02741e7862701de0ef401982b50ec61d7c0258d5305320d8421e8b5116aa240c08f8a2c887b1a7c48280a115190d8658c869f16290366048809d0c5a1d8c3af83cf078a0364307806508aa0d8206cc43d078a0ef41a483d10122027401983cf032e0ad430e843f00ca075c2ee8d530702114c5a780d9166d0e06026876307021a7c5ab45dd832e02446808299052619da21fc0bb1a8110f631687630ebe187430a83cf078a168c22c806506c31a4c145419781220274680862d0ec61d7c1e886270c3a0f3c1e283bd0c7a10f41b086c300ca01ac22a845d01de075c349828b0692034c0cb8293087e169659e8a291682047c47e443f8122027421e806b0201065e613827919b9034e1e8809d006633941498b13162e29e45888b1b030e330a05dc091013a340431687630ebe0f3c1de8445017610f415a85dd00c6034c34a8657087e1d740cb8b2c887f10fc2d241978c4e111430e84a30ec62c945958b150d42065a32bc5dd00c6189c222861d0c5a1d8c3af869509460f3c048809d077a10f415a8d01096e195c0cb85a505262c4a069c61d088a1774031862d0ec61d7c31380d28bbb024404e8445087a02ec2ee8d008cef19046704657896e12c467086431a5917761e7809d077a0ad41e283490bba195c59b82991aa5195e25b8d528bbb111430e86150b460f4404e80331aa60a6425b845301b22d3a275c6270c2a18f432184dc812331cc03486270122185431c863f09b902ee25384450c1e018403380bb1a0218b43b1875f09d61a542ee44eb9a0218b43b1875f079e0f14138828b0d2611a4275844a8c1f189c30a843d09c502460488c7300d2350205cc41307b5024604880b918e5169662282791a95065e62284731a9502e6307861d078a0f44030806703ae18b43b1875f0d2a189c22284a31a0218541de83490b4616940cb8d530cae02e41c04657888a10fa0cbc1970ec62f145df869f1aa5183e03380610c5a1d8c3af86951a021d7418980b9817217761e283bd06921694222861d0c2a168c31384a3189233246a78b2704f22c7c0c38a7e8b4b31242398d4e8123024422286270c3a1d8c3af862d01a70f3c1e280d28ae715ac275c84710ce1fdc275456f802201fa2b5c4450c3a18542d1844d0896354c1c0c3810d4a1a8c02143818ec6013434f8b3d070228c2275c10104d9034e14580d30d2512e64808911014a23b223fc0a101462a2a21fcc490c5a1d8c3af86270c3a1a542518d4f08e610fa229c7630eba2b1c56286a1151110fe0cb87630ebe2f0434f8b250cee2f0a21ec62d0c4e18541b0863b09bd10165a28bb70d422ed2200cbb1164619dc5d743ff8c860ac21f2ca87121d0eb60ee80ab000240c43cc43618ec61d741e783bd06261b1c31e82ae868f0834083831f02e10c8616a80ee863b1a9c225902b111905ee024817a8633142c16e80f0862b10f4310843e86030dd439e42f18a0216f431542ef8eb61b6a176c50901dd076610a81d8858f0b5414542c382c6057400c832f02f90aee1b18736849b183c30984a2846f15ec2f684fb0c5507de10880750b6e071a0f8c00120be06220f7c0f9210d07b60328460839f073c11541c5864209320e1c63f20390676245819980ca025205fc0ff017d065644c819390e61e9a0c8c2c909ee037a0abc6270c4602f421c415181f200220a6c5b908a6053439c414f8abe056a0a6c8bd029321cc3e941478c6a110a028c05114c6293c0c38a0a80a301445578183175104961f084a4823703f480441019992340419f8d0c81b3061c66440d58f0a1f6a069c0bd0941012e3b1875f032e1a6c163804a811b0c0436e4051830a0604569404d8eba28cc3ae8b5907022d0a025c75d079e0f14620828b0096238403d88f8809701d403b8a2680871d743b183d1008618741e2804b14ca40dc0ec404b80861d743b1862707a20f3c1e583c5077a012c09a804d01e6429448a89e900a2065c03a8bed02ca40dc60c40518c4e010c069861d094619cc3ae87610ec62f641e783bd078a0f2c0258135009a42944f483230aee1d7c5ed83630b721d4c028404d81a61d7c3ae876317b60d8c2dc80430ec22f643a986270c3a00b408d8bd3009a27a42bb8323011a065c06c84a2811b08343af875d0ec62f6c2dc8363005a046c5e980d5011a071402183cf078a01ec597828b0eba1d8c3af8bdb0b720d8c016811b17a601344f4876117b215dc191875301b319cc028c0510e7102363e6877d11461d743b1802d02362f4c02689e90ec22f642bb83230119013606a804b026a1d7c3ae876317b60d8c2dc820d0ec22f6431183d1079605e4093810116e2070c3e7877f1026013206ac04b026a1d8c3ae86230c2a0f441e583bd02fe080c56a818317ae035406c411b81a6012c09a875d0ec6))) (q (q (ReplayFast.packedGroup 6 0x38123fdc2d709cd1fe617382208fd718dc3f547ef84e2087a3f6c4151b0d1fae12a82408fd310743a947e7865a099a375c6eb05b60b5c10f426384c61f8e17982208fbf06c404047db84f201fa3ecc265085a19923d3c7a710911f5e3bd888e8fab10dc1f447378eda1f1c42187368fa7144c2a283e908220fd239ac73507e51f4628e87cf8f160f7a39bc4110e6d1f362c685450a351f2e07e851a8f93039c04947c78f160f6a3e1c00d02ad1efe27e84e68f771b4c32841d1834e08540e8862a8f5b010c3fb47a9881e10342538411205a112a3d3c77b04d51e9621283e88f3b0a64135479b89f20f9a3ccc6db07651e5e0ed80cc8f2b16342274793852608b23c7d00504d51e36810844a8f17407c0004787802241623c2c58d08991e0e149826a8f0310641fa477f848e087a3bec41d1b090876129821c8ef312c4813844a8eef12cc12982f70482090c1ca83d28eeb00342c8477185e642c23b7c50501e11dae2c5812e8ed3150c37342a58c7a0a943b3c24f0481126624c83ea8ecb003482c475388de003c1ed47378e6e102a3a8c2fb04891d162a284a7081d1b3636687f68e870aac1204741851a09aa39ec0d100161db433b807e8e730b9c13882228e5f21c4464467d8e5e1b4433e468384f211cc3414737894e112a39ac44b082211a41f347338ae6402c1fa4731884a1c9600e80588e4711cc225472189620fda30ac1210c2901563ab8054829b08340a645678eae159a0e0c32703811c6e10687e2837f06fc3ef43478ae20d1a0bdc33302f50aee3ab82ba8e031d6439141c7841a071a37dc7550e8508463aa874081bb084406e46ed8eb21c82374c7570e65038e10880e281bf084406f46dd8eb61b720b8c20f02e105b6107816c82d7083c0b5416f841e05ba373c7570e691b963ab87308dc71d5c39b46d98eb61b6236dc8730fb1164640d85908daf206c3c746cf90ce1f22366c8670f291b1e433878c8d87225c42946a5912e200230ec8a70c391a86453885c8d3f22dc4314695916e205a349c88b0f8d19ee44587ac8cf3227c4404677913e1e4a32bc8b110f11936458878a8c9722bc43b461d913a1bb2306c8750c191856437860c8c1f21b4306460590d618322eec8690c190ece41283b28b4b208c1d940018eca00022c8c779000115ce3b4800086c31d5c2ea85ab06c107d610581f481c3084407041f9841607e2180c75f06010c8610c832085db08641764191842206422b5c75b0c09072e01381ca82eb16040ba45298a0229ca079c21901e503b610c80ec81e3086407841d5842a0752077c21901dd075e10a81d6840f084c10342038426080a275c7630dd1139e3b186e689c31d8c37244558ec61b8a0bec21702f905de10b817682f3085c0bc420184260802102c2130409114e3ae8750887f1d7c39e431984320c621a7c5c1069d10f61d9860d15b2209a1ffc3b31052209a1e7c63b09b20f2e011840e877b01840728096857f0a6c14c8f428573139c30984e085670acc1dc82b882af1dc4000411f804a058a08bc79707e5036640d879c81234234116404390ce1e6a019c63f0c82010c04e86270c2a0f3c1de82af012219140198639022e139415f81571666047c672403381b203f401940d98c82036404841579a6212ec6a940d98c7e0f3c1de8043013a0abc31c82bf01b219140ab4101849608aa06cc76101b100ce01983cf0796411413340d981b2040456f864715b50afe15f8293053633f215fc2bf19990f4680587f0878b0fdc3538381863a20da1b0c5910e86219443988c8869341a4116431d913e222214fd001105903663b1876101b107ee116819780021dd43f2411f9a1a0c14658404380863402080c6490c962d2206ccb5b15ba19345a3404b8b42146a021c63f0c82012c31c80d9077a0f3c1588d53006631cc67281fb1a6234343198043032e18cc6a487630ec21d7438b854502022cd4182811f1961040631687630ebe1a7c36983f71a9e20cc3498489092222bc2348d21189220ac209801307b5010e6a4862d0ec61d843af875d0c4e188c0218b610da6191c6a781011695065e08b80fb2031036632080d88203040434940d98c7203640484101891210e206cc3cf077a0ac41e283491aa633940fd81010ec61d8459f8b3d1a8a192483b408987ee0136000883511621da2025c04b009a316431c864119fa33d401986270c2a0f3c1e583c5077a11ec158863f19e2137425780d9193e1d8c1e783cb078a0ef43f78117060a02245c08b32823f007c0cb404d9a82012c31c8c73053e0f3c1de86390c820ac431386150c7e137431980ff009a047a14fc64103f7354c14a8ce4832f03ec0198008823f352414f87630ec22d4c5a886471689036600f81fb0199034e253844e8177414c116404d8066189c31190150881012e0258d011a8218e41e283bd069218b43b1875f079e01346a786930d2a11a4294827104d61fdc4338847089615ac1ff829e809b18e431f8d530c4e185426e829f009a1b4c048c6331a9101363b1875f0d4e0c745e788870cf641ca025cd01051a0f141de83490c5a1d8c3af86391a82012c349869508d214a41388572809718e41e283bd06921d8c6a98d4f052a339431b864309d6352414f86d302022e7a019c3cf012202741de8197056a02ec680862d0ec61d7c313861d0066018c0358c3b0c1e) (ReplayFast.packedGroup 6 0x274c0288d4d13b224946a38a5d0da60b2410888c51196150c1ff86e7063616c451b89db8de629624ecc2150432237c1098a0313ae304401b803514a2197c50c49d78432085c4eb89d90cbe015a4ecc219042e01624ebc017003231c40ee8cac93ab017c01a8c1093a7084c10a8a031282085c3838705147a27460ae813719591a8630786a10a99273e10c821311d20b2455449cd842608545558183149502f610982150179272e1098215042e24840c18934938b0d8c1918577059227140f9852507fe078c0ef89c9832206cc0b641cd859207324e2c8ad0dd9270e52f8181159d27060c085b915a125061098215042e25040c0892887fb0c8c2bb83fc937b18a41e6865b124926e607084f30b491e6609b83170f3207e205ec0bd155926de4b683d28b831704415495b9362256a353c2990d4d26ce2e081d68a7714ec29f83d2900b09a449688049363103427d840e9357119427c84668d5f16f425144fd8d5e13f42754931801e24c2484c4b720cd012e07f804a86631bdc19886fe8c27122c23041478c22184c20781470811117622d845108ba254a1b3c38d04460d9c110475f89f21d7c28d89090a3126a629683e8934f19bc23349a390c6179c232466584aa19924d0c6290c3e127c10c82150129053e1098217004e053a4c3c21904260f341dd80c9018a008415840fb8426085c01280fb130d267e20882470ccd267641d83f29337086410b8056933308641098023099e03124cbc41100b126562ae840e9327157420349918426085c07e814e931f0c1466a498d810a02ba4c5c4690f8d26261b186e68f471c0453e87a2930f0c3c0ac4985820a0b924c1c6330e4e199a4bfc305185925f6326857292f710742098c0286530ca4121432d865a0c9412140cb8512088a064c0c90006032a4bbc42d003a102a477c05700ba142419048d391de04dc4694975897640fa0a9c3230aee05bc0a980e0864f027c1c381f8859b0c9c166822f04cd25c619186ec92df122c1f3496d8b0215e4206496b8ab2103a4b4c28705060d32142c281050a0d323a1c66d0c5d0c1e010863d0e850a9631e801b04a6220442e82a504420aa4183803292cf13fc2f384e492cb0594088496389220a2404b496184a6006c31b87eb044222044afc243072a0c940194043808622324aec83707e50c1e00d830700ae0bb4443495b888610324acc95912b612dc25d8fac92b73ee42588fb0840b0e7c2fb82048b7f16fc21f49599ca6392c2578e4c92af161c2c183e892a70fac23283e70b02179c2dd84fb07a524b62f2892c92a311c41ed43df88e21e341ef494f8b9607624a6c5c703b1252e111832d043d252620e83da922300a448849478a0e13aa4a2c253127d250e7d784151f4924fe10f836b044124f612a821e927700a4207493986da088a49bc5f308a524ce36b8830926310541ed492f82ca0102489c9130ca524b62bd82f0925712dc2274927890e10841e94367864e0b4c1b3834c923f086410b801b123d248e0d98bf2923f094c02b491d8c7e072a48cc34503492456209865107e6244e41d887a9223190c20544558a0e11522f8c5f10401243e00c80c0921315e4482c5ed07a52406182886a91fb018407283bd012a20ae1b881d48c1317fc303860906fe20aa47ac0fd0ac2145a46dc5b910f3150c37148638912216a408c3730d2210fa0bec58b066e05f23c4c78900ea01ec47a4789944201dc46d477790ee08aa3b1c58b02f105861b7843e82bb057400281608d9718c436f86ca8ec3186c001800500421d7c16a85c10b8e14623afc5bd0b86146216ac099012a0b5407847458dbe1a5a0a2d04f214602ac3a28144806700cc408475d80661dda0e8c03303a10bc601982f0846f00cc11b462b80662b921e9c0330c550d3601983d286970d2c1da834c8c4711a42538462838722bc56840bd83062932019c0bd1a42188c01987610eba1c4c2a281c31a62218c1fa87890ebd188e05e81c30c45189e328877f0d01188e01987630ec2189c31186630cc2099421d475f8ec21d7c81b86f710f2326247cd06d027d23865008137124d230e5298abf03022e62460c9ef1502061453d48b781ca016245ac4af210922c61238228915f2e9c0c08a60915321c445586ec914f005c0de4043808602aa452c01b0011227e03585a108c922760ee87ad84de1eb4055413b954a2a5409d8934912f12c48424895802a224e3c583dc90f3147443c488b805210323b4c7690c09221e00d8886911342bc37d488784a60172440c253043d21e600a83dc90ef415443e47f9848e1fe243ac66b0c5d1e9e3d3844a90e70774055486f853608a2436c5430c0921ae0cb822a90d3002c2c848678dae20f21e8c3d104d52196187824490bb094c42e48639a6234842098d4890c319b4032849108c5217600d824090b719b42314857917a1b8a429c5bb0b45213e0348008909b0dc4145484b87360812423c5810af2101a41cc0ff0a3120d602683f281e70b3c0794751851a1d42419c4af089520ae37388298a861ec2413c46f07be1134412c51d0b1a1462411d05b04d920860d98081103f19dc3b647bf84ca10b43ec821f08160b5c3df481d8a8a206e28e8516903318c4317481781fe146a3bfc2710efd204e0ab8693031520461b582cb07a5201631d840a9003416c13547ff8a0624923fec47308de)) (q (ReplayFast.packedGroup 6 0x139a092cbe904260644022821503ce04940e685d10baa2a943828050824b084c0c8821513ee01144e585710ada15d45518aa5153a1c1402881e3139e0494379870d0dde2a3c54a80bd06ba041418d83850e350496109821911d208544fb86290c3e01b403a8125153d078e31483cd03c5079e109821911d218a41e684f709ea2aa454e81e38cb224920e6c045042608540c889f70b5a086447489cb041218a41e688710c0a183445e867f10aa07cc29281cd155224944de865914da2a74162831f13bd07360228213042a06444fb85ad043223a44e582c904260864474821513ee262455686ef0de22a8c547831b06b6277c0fb41c78c0a215429341918c3e0f0c21f819104320854022818311b2073452484f70426071c02887550bae272c10480bd0b5635346a886d31a8e078c1fe89cc83c7086410a88d913ae304401b80351482197c508419184320854022818311b2073452484f70426071c02887550322175c4e582090786187c34e8845119210fc05e85ab10e215dc4e688c50a86232410482150b561b9c438835d0ae228d43798a44839b084c10a81c700a2064410c8045030623642eb89cb0c520f3410b84e7124a1a743228845118e29f40e689cd137a19644ea8a10839b0c8c2bb8700838f086410a8045030623641098629079a073452484e7038e1acc51480c9013e31c20e6c191042a01140c189cb0426085c0e681df03c62734383870513a228e20f1c69d043208540c188d91452027c27b82c90eb6175c4e582090aee078c43885dd0c1a202444c84ef03e60a84177832701c2192409b822b005e065a0f1c2150786187c2d5843f1499077e30b83bb08a5073630b83bb08a61aec360862e8323086410a8045030623644e58213074e0e2c0f181df070e0e0c0288a291472071c3838a49139a13dc0a98035005e416450887e5045e089c6714045842608540228aa703222e8c0e6838b070e01440e38b3a839b08540228a4704262a9c31483cd03222e8c27388a1115e0d8c2dc869d042e26d40e68ba50aee0c8c5f48219121608240f380510bc6211446488cb10e20ffc27682bd173a1adc59d41e78c520f3427382191216084c5538209038e1acc59d8b9d057a1784276843c8323085c02289b5039a2e945f48215148e08644858213154e08241e1861f138a10fc457416d83ce13dc164843d076606dc0dd81930cea06440ee816c83cf0b240f381e503c20ecc0c98675139107365f48045042e26d410a82191216084c5538607039a0c7c18b831b15fe2dcc5b389bd0e0e2e8c02884f70bc6085c4da8215148e084c55382090de61bc45d088af0b6615c43b441cd808a1cbc30381cd042e26d410a8a470432242c1098aa704120ecc3d886750a86177c57f8035068e0f645d045df808a1cbc30381cd0432242c4de85df09ee2e8a397c213154e08541c5838300a21c1c5b94607842a01145238213154e0d6c1b18b670de222ba2efc217136a08545238213154e08241d987b10cea150c1ec8ba10b6615c4083843d03c205b223fc675032615d44ef43d98dde22bc2dc86e6839b086448582c505922bfc4de8ba2808b08641098209128207340c0835511e2011430385ff0ae215d42bb8ac9156e2b3c02a8149038a0ffc16282c914ea278456641c584260c6c3798a928293084c45f86ef13c50156109821506f20dfc54c870700a1011610981cd0302086447883551282082410a805514ea00d4162831f029201441ec8acd0eb613dc23f837915321c1c5678649008a1e8c0714045863e0b1401a81b302e21ef402281c488ff0c7c1628035076626340c989d887b3086410988f1041218a41e684e70d66071c56180c9151613b423f837b17c226e20a4c941063e0864109818111e20b1401a8355041218a41e6875506fe26341ff83b30366232c0c980e30bfa13dc4228acd0d3a139a02ac213039a060410c88f11282082410a83d900aa0e9418b832306362a645678a93137a2b3427b870700a21c3456585db0df6232443886f1138101560e68181042608540a4837906fe2a6402888a115a2084c3838055159d071e31483cd0d6a139a0a4c1cd03020f6410c821311e2082410a83c30c52187c1e68149057a0b245458acd09ce278434e86b70d6a2adc561805109ea177c21f884513821cba0a4c1cd0302084c0e38a9312820864478820907b20d5405780850766064c4ef814907fe216445f89e50dea2b242d981f6838f08240e6818107b20d540578085128204140e3817083ef041c0b881f70a5600bc3e349e5839a0d540c082131382278e3738ad093c318a41e6865d1249277e01b84f513bb05c44ecc1b301c50f66109875b0eb22b344de8ace838f084c0e681810786187c0e38757087e2b420e3c1cd042606044a0821911e200bc2c88831006e2adc0828355041208541ff83b310b205240fb88c3038e2b241ec89d387c234720e3c6290c3e16cc0e3806d094a0f54295498d806a0b144c68170839b08540e68a611143187c1e1843e839b084c10a8a0306fa25041ab89d314be0c8c2bb81cc842315dc4b841cd8eae085410c88df0426082431481cd0c8a1c0445088ad215e0ffc16082bd0592288c5178a5d0ff61ad434e821100a107363ab82150432237c1048629079a24940e68a5c93a70d5c3ab8213042a280c1be821911be25041048629079a) (ReplayFast.packedGroup 6 0x5bc0d9810309da0eb406e4121824a05340c08213043223c44a0814902da02341d280450ce606d44e081c3057622f423f8ab7117604841bd8a8b06f22a64016803514ea0b34322865d0ad6150a0dac125029a25040c0814902da023402a83fd0aee084c10a837f00a20dec545837915320cf410c88f106aa01143398617041218a40da854309ee06dc4608691157e01d42db81b91132064c428887101be11f425a809d088a2b0c36284e28373086410988f109ee0f341dd86dd06ba192434e8a75045e0ac20dbc4f700e609f440181d30326224407186dd005a00d432282cd14e906d6109821911e20854345868d157e026c03a8c2882db08641098125029a06044788045042a1d6c3ab854315a21a2c3468abf013601d45ef41498432084c092814d030223c41648543008a085416088c10d0e0af454583830c5d02361098125029a06041aa8941041202342ff85710aee2b241fe81c507fe0522046c213024a05340c08941008a19cc10a808d062e0c8c18d8a9907fa2a4c38380510de2070c4e082bb116642bc37d85db0e1a2b2a046c219042604940a6818111e20d544a080450ce6189410482150c5216941ff87b107661a9409088bf0cea11fc55b816d037206d421e89c10b6e06dc2d988c302e22b24345802d07c2150c2218645011906d6092814d0302084c55b8355008a19cc2fc81bb0db2150c0da8219042604940a6818111e20d540228673042a1a34460807304fd06ee04e8213024a05340c08617042a18a41dd869d097a2b0c27283f91596176c2298050837308240a683550f6205b41ff88bf0b4a13cc10c8213024a060447880450ce608540dd80df0bf201cc03a88c111861a440dac6e3038505b610c8213024a05340c088f106aa0114339821509e213dc46185430d16236c0e1414d824a011410c82130412085431483cd042e2a9c4da890b036a05340dc83fd0eb215dc2ef8051071605b45d181e90c8a13ac335835b173a0ec627e862e86b708240928213154e08644858217136a06e41fe87590aee05340da8215008a177c028838b02da2e8c2f1867309da02840dd82c116421a340e185b910e2215a0ddc5a5087a13cc0dd80de83d31d6433985670e022e9c456868d07fe0b0459041b9824a1cbc0a681b50432242c10b89b504262a9c0228673041208542ef80510eaa06e45d182c902da0ffc2ff8571117e2e8437186ef174d06e62938044829b06d410c890b042e26d41098aa7024a01143398209042a0ec418b832306360fc41fe8b670e0e01442f186f10de6070c5d085b90ae2041c371814d117a01cc03a88711642230c27b868f174506d6092804507520eac1af81b906b606d41b18b2116ce2e9c3468ba30bfa086448584f7042e26d40f485710aee2e8437983fc8bfb2c845b382191216085c4da803504362bfa2fdc6e309e221b2046c2c909ee02322f0c2150432237c5238125008a0b041648a230d1a150a2efc61707760c9c229457589ee18542b5456d84260854092856d09de060c4e582170dde1bc40998aa3020e325a277c1250ada272c02286730426085410b84ef00a215d437786f1026629140858a348aeb084c10a89f70716175c05e85ab0aea1b922b6c045024a19cc1098215030a061c27780510baa0dfc2b68a0906ae17463748575911222ca2b6c213042e085448b86ef0de204cc4ff89f30217042c64b45438426085452e81811599149e31483cd0e4e0c9c27544ef8c2e0eec229870310e90ff609283fd1749070e0928213042a070a1fec213042a270a1f8c125042608545b98a95030628e21ecc55d0a350e1e3358818870718a41e683bb0d6213ac31b82b086bb0b2436c43278cd6423a177c66d00ca12442324227842a08640ce86250c52085c4cc8017116e015c132843883c7099410f41dfa066112a0e6c7270cc106463938662808b0114092c213042a06a4663404d8046030a022c04d042a011409281870432084c0c288d50322281427b82c90eb6085c48b8209114228242d583570dce22f443885710ada15dc4ff8a01140e1bcc38289f300a20c6c304404d808a08541098617077617540288453042a01140928185030e084c30f804d06ae0d44504816113e501360928045030e061410982150baa01442e989fd0d8a27c41bd869d042e245c2e88a010e0a281c19185fb043223540c88a0509ee0b243ad8625041218a430183b30c8a191c0c9867513f20fe4220802d1a5e038c0b883f1002201320c8c045024a06140c38213042a18a41e684e7032217542e980510d6627f20c8c045024a061c0c281cd0322084c10a88a114120d5c2d5875704121da20e6c213042e085448b85750aee27e40f18a06832304941098045030e061410a8629079a139c4508a0906ae1d5c34e821911aa085c48b82090bfa13b427a89fd13f2073435b81e300a227c4503837f057a0c8c85a4125808a08641098209042a0f0c314861f079a272c0c889f711d22fa409289cd0646077c2fe84f709da2aa455084e7039a1adc21f869d00a22a1405e8389057a0d8c85a41df8426064402289cb042a27dc09289cd0aee2fa42d6820903be01442ea81f790e222ac4b841df808a272c09289cd0aee0c8c5f48213042a06444fb85ad0412077c45441e78a4a07cc4ee41df808a084c0c885d31542077c35c86bf0c5d073631483cd0d66))))) (q (q (q (q (ReplayFast.packedGroup 6 0x85c10a8187122e0c8c2bb821911aa1d640228673041217541bf8035141216ac1ab86e3117a22fc43883ff09e213dc16089fb140a1a3c4604035805e0dfc02a85d5010a04940c28213042e08540c389170646086446a8759008a082401a85a913f61a2c3488a0511820b241a98814806b01140928055005e06140c3803506fe17540428213042e085448b85770eb208248624035842a086410988d509e213dc4fd868b140900be042875900aa049402286730432084c1048215139615dc19180d7030616b447485df00a21754017803709ea0374046887107560b0445e86e311821a3405e402f80aa084c10a8125008a035c0c185df00a2175410c88e90b5a02144e585770eb2082401784f103ed00be02a812501ae060c1098a9d042a01142ef80510baa16b404289cb064615dc3ac86730c4a18a41e68a9f005e00d41ea808d0d0a1a2c05e85670c8a10e484984ea811b084c10c88e904122aa44e784f7015d00d6109812500aa035c0c185ad010a272c1918577006a274c5514035820e05c429588550f7100be1098a9f153a086447485770eb21894314802d006a00bc53687c7011a084422188a307c2215455181070a55035e09280551396086410a88d901ae00dc0178a41020a16a42d38a430f8e274c522410580aa0494109821513ee086446c89cb008a177c028838b0bae021419185770eb208240828211115622b443883ff09e213dc5218a490d1e1a2c0d04105842a086446c812500aa272c06b8037148200d4508804505920b0415e8a49143e28a432e86870215035e1098215024a01142ef805100aa27dc2eb821911b202144e583230aee1d643398209024204cc52480d707560b0450f868f0d1a290c2fd80bc81af085410489cb0432236410989f70bae04cc524838b020a035a099c2c909ee035a090c215024a011402a89cb0b5616a42d3858f017a290c5228d3d0dea12240f78a351a3a325c08487ce82170f241e6802d04ce08cc31740d781ae18340f980e0820b086410a88d90ce6082430084f114861a3c34581a1017a0ffc45f86e2811b084c10c88e90412191432e808c81bb00dc27a80af83ce1832046c575155102160428055024a02340c18213030a2aac2d680450ce6085431483cd0bbe15b402880bd0baa0d8c37188b3215e02bc1d389cf108a196c34e84ea815f02340928055030a060c1098aab0ada02f41b185ad008a19cc37188b3215e08542ef80510baa02bc1d286fa815f02340928055030a060c1098aab0ada02f41b185ad008a19cc37188bf042a177c0288755010a08241ff80af070a0fc2057c755042608241e683bb07fe0e24542822f064e0ac2042c055024a02340c18213030a2aac10b8935043223a42d680450ce629b401a856d017a0d8c37188b9010a0d1c55186f3151e04140f78c96811b015409284ef042608544e68187140d015609280450432085402a8a4711be02341648543015e149c1fe40af808a01540468125042a291c10c88df0592150c05782c114461a1c1d782131406085c494857701ba05bc09b8139147a296c388862e81bb015404685e10386085410c88df0582288c0228125148e0b242a1868f14a616d41d5867310f21ee206bc1dd03ca15040b740af842a086446f82c514320af451782c11446085c49483c90c520f34016803701b6035c528865d04ce13ac14482ab18250236109821500aa280c10b89290432237c523812501ba02340ee80af07520d4c1a88a23146e1bc41fe8577021605bc01a821b1431042e10a8055011a084c501821911be027c51780a114ae042c523812500a207941be88890f6d042e30b83bb0299023610a8055148e085c494821911be023401a8a19015e0d4c1a88a23043628da057c217042a015449480dd02160ff41918759148e084c501837d041202bc53e8217042a0154494810b04220ff2085c217042a015449486f10dde28dc52c81330215023610a821900aa237c04680e10f3e42bc0c98a470426280c1be82171252049409083fd02a604dc09c81e1147a296c37d870f00a1048606e821500aa291c1098a0306fa08240a48be907660d440904149842e085402a8929063604863788a3681bb085402a821314060494090805101ba17e452381c306ae0df402286730ba1048610a821300aa280c10c88df0c2e0eec0908a570292027c517814d8d8a114a0a4c055042a048452b81c301ba16c452c8213024a16d446185f9148e0d5c3ab808d14060df410b89290432237c1048799147a1c1c1fe83230b4a0ecc27986db01c207e401680370272294452d83f902e9048610a8055038603742d88a59042604942da88c30bf2291c1ab8757011a280c1be82171252086446f820901421e6451e870707fa0c8c2d284f30d86038406f802d006e01b4528852902ea11141f684be81bb070c10a8055148e0d5c3ab808d0426280c1be821712520494022867304121b8c45e88bf07fe0c5c191831b147a0ff451b870700a2178c438857113b5023610a8055148e084c501837d042e24a410c88df024a01143398209079a182c30084f109ee13b4461854314ae1a3c342868b0386068437188bf07fe0c7c1918a1907fa196c1d84055824a01143398219042605344a0818111e205240b6808d074a0dec02a83fd0aee06d40e189c1057622e445d88bf010a13cc090817103ce) (ReplayFast.packedGroup 6 0x18fc100860d0c7e04fc00a83d783c218fc002855d0c5e103c1eb84d90d72172e393871289b318fc002837b0ba10f5e00283d70b9504fe09f860d002a03f43398005000e0f542ae86070bbe103c7dc8ef3094e13643458f751c9a196c7a7413f827e03f43038f048d7f05bc3568184827f18bc00a86730aba181c09f46bd8fd60954110895f043d183631f82010d7d17ee0f383d5000a051c07f834b0c5e15742fd840f1362116c289802f0c191a160f086bd08de1a1235ec0050b9618d435e46bf83c21afa019c32d00651afe31f86070d7d1a2e12a868a8d7f1a7400286bd9fde1c9c2ae86bb8e321c4c2fe840e8d6f003c6b846b385ee088a345c221043e24fc1218241065a0b2c145839513420a12162c66f0589177e3178015000a0f542ae8607081a103c7dc85df094e0f3c35e86b91c9a3dd4389865b0b0e3d3c42e895a87e3059420e823487af11bc3d441e183c218fc100c0ff000a18bc1a5855d081a103c4d884cb08b6144c01785810c1907860f0820101f23afa100c1e107e218fc34586d301fa03fc07c846f000a1574206840f0822129c10085130a3a1e341eb42018aba179c77083cf1d023ac41a585a31c5608042de8e95067e077454f468b8aba11bc002840d081e1044253844b108220fc32b907f0c4d175e19f8305200d0fc607c8ed883c318fc303868b0c7e0782195c29507e215cc13890011162087a0f0c5d70bbe341431780150c8a00141ea855d081a103c2538f750d623ee41e786b91c9a1c74389865b0656161c7a781e112b51ac631786730d3a19c2345c63f0d151a3625b86148d17181c345868c83c3220442e82cb03c11a9614a81fb860a07ea346c0ff1e691a2e31f80fd1e0a157431780150ce604fe002840f094e3e5433883cf1cd204fc32d8f648c0f11bc00a86068d0b001431f87368cff416c6a246758aba00d2331c0fd01f239ea32fc0f91ad502ae82780aa828b001414981dd20c605143f8465b85260eb2324c00f083a1f1a0f8d0590532403209fc1dd02ae41b482c880f0fee001419f826f03e20a3412282fb130a04fa323d0810d0112560ee833f0f590e1624a83848c4715741e7461585320eb226bc41d125d132626b84c907a5158e2b184d7081d184e002837a8c1b14cc1e9441b8836147c1ee460b84e21d02304c2991001010e02189ae831f1a4c0c74607800a1cda2aac33f1a8910ae2aa842b081918161ca82ae8c070a641374601860a41022ffc7190bfb0e6449b45fb885217e62aa840c808310640b2824b0081127e30c8621093e23f22fac0f91d651786125822888ab138422a82dd05b6016a25fc46f097d177e07e8ef28bb703e475c45d781fe3c722eac0fd01f239d22e8c0ff1e65172e07f8f308b5303fc2d4420f841a083c08845b981f203f473e45b79092112a2dac849106516c62c8883d12e916a607c8e8e8a53004c29445a784f202022d2c27904d9163e2fa820289df13bc38e458988f21f3a2bfc57f00260044765457f9c2600546ef457788f21f1a2bac2d7124915c623c80b88adb188c05c456b860a1e4a2b3c4bb12ea0e044d74557811e015a2a1c4bb053222722a0c1dd158914ae19f882286930a341a4452988261f1a293c51d0112151428944fda0b21fdc3c143c5853212ec1e244f589760222279c71f0ca513c67c38f25067e3eaa277c73f0d5113b6129830689870cfc13644bf882600543e344bd848e015a25ac415001e20d21d8c4690761123e20a83f288ff106441a447d88321cca085c10b00b510ce1d380568757001c07283ab0bd60312167c2cf06990ff60b2841d024224cc02043ab800a001c1d543f9911e26ba1f8c29510010ece1238306876309c40678096875f1e2c09043ab81ca40bc06283a98736080a092c4a7024a1f1a1d3ceb702f2162402d43a58126025c2e581d4870b12741e943838bce214a1bec1c902590dee237873686f3024c3b7809880bb0014216805c86bb0cbc2bf909a86b7085410c8092859b104c166435186da0dac1a883c106da0dac0788092869f0d3c04c4355882620d21a9c4150f8d0d4604c850501250d1e1c6834c83e712140f94147899615640a3433d9056025a191c4671356241218fc5eb04010c6e00d80be862f006c3b0412b842e0854095430182423982166c4151acd0b162668467100a118a160c0270852155c20642bb8b76170c23242a588260fd213ec6d710f908ce03284c3090a118a108c28d045107e63af846683ef0074216840c83e7123c1e941e988d210443e341e78c6a1efa0f0c01b0eb9074603181d083a7247c15241cd883e249a0e2c95308c5037e31880de817b0b2405e41c38912268a0ddc0f5208906e631981cc832318cc0c841b78b7226220dac433135106860328612832b01944b141938cd61b2a0c3c27904d5061631a87d882f7085c0bd40af804a02ba0c0c027132105c6034899882df18d44bb416d8c86222a0a9c91f12c1053619b87628293172440841338b9a0c02092c46908c50486007841d07b9042e1998178820f13fc077410586e6171421f40df8dbe198a06ec53507d102ee25d829b0175035e1dc83c7062102f627b80df032a0d72057c64110c9023616582ae810b0a2410f40559cc239b42578e64808b17a422940358c7e24ea017c213042a049401780510bbe0112017c085024a015401781850426)) (q (ReplayFast.packedGroup 6 0x1645fb4103879a0eec1588215042e34ac15f8c8d145a25e408186088eab1d5469184591a551d5625884bb1a6d1a261e683bb0562185c31484dd0426085410b8cf319f633bc64e8c7d096211ec51689791512040c09c808882b3084c10b815902b60bec2a2868919f602ec67746898f06400c3c944bd8432084c30b862909ba0f341dd82b1019212f4629408b87860f340458689051512f663684bd18ad1cf630b83c30c3e0f3443a828b0a161d5204ec75d080502361098215145a027c4fe404d88061cf430b83c90432084c31483bb009a0274046875f19f6337c68484e3052624741888ca7060a1d8659988fb01422a0a026c73d009a1d7e31d83c3079a1d7403188750515013610c8213079a0eec1588c6d00ce013239ec73d04e2100c0c0875d00ce315c6298c5b189a0a54182878e8ebb084c10a875787860eec07f89188e83315c6298c5b18a2175c62644bd98960a5413587f120021fdc10c82170eca1bbc25e8bee8e7b185c314869d013a138c48e863f07920eec188872d88a6157438e46918b1a24aa23dc3c907860f341dd8299053611ea233c219042a001c04a4459895e12dc62e44038c2e187c2d18754844f0f54314861f044e128420184510ea9100e201872d07860f34113828b0d12187c31483d5094209c42348219042611640038467018a03fc2c680f901fa1cbc63886910e7a3042348cc29185a306c60f833f031d116620182270c3e18a41ea84590941100e39683cd0786089c145868f0d221a2423484028e13004c3e343e58432084c1f2440387aa18943148709037210ec201862e8e131d0411082f90e12147439787ce8e130014384862e8e830f241e68a6b04cd1cb61ea822707860f3414586910d1211a439f83690e5a1f4410c82170e821c3402f4741803a189431484390c5e195437b472d844e0f0c1e6828b0d1218a41ea86250432085c02c805704ca1b1421c445987860eec004874708b20d0c01747098dee1c2428b4369802a004c60a422784e2085404582890e5a1d0411380f906d20022113c3d51342089c67f8c97002a41643fb8ce30f0631c23a0c08b0e7e1d043aac02f07860eec1a24741851209c41ea89a10b4233fc3978d0b20b6130c663473f81f204ae17c812a8e5b022c1ea828913421cb4535473792f6302420a8d268e5f003c00a8bf28e5b0f0c1dd8457068a00ba1f2ca8707ca23fc05288ea87cb086410983e48e37163419c802e8e230a5425787a68b0b0b4c13342c3802e213a0aec2c30b0a0572387c5bf0de210fa371c5850dc51c3610d86fe8e0f0ee432c850709d60c9c492450b80c601942d142cf80ca00220cfc395059d066e0cf819b001103be28580ee8e070b4c42647018c86051237cc06503751bc62998518868f00442b94325864a0d1a377c29504510a8e010864105461d9a323c64704d507fe080824b03fe135a374c5bb0bd20f4a371c12702f11ad64db84e48b9b156c28d42bb85761b8a22ec5cd08ba214c1f545cd8b7a11442d1458f8186163c06341d78b9a075a1cec5c703a903be16e80ee85a3001436c851684631c9c3208021047208c438a81910d6a0e7416882b48dcf025427f80b305a904560b2800d02291b9629a851683f318b40fc84648dc715e419146d98db20fa236fc76b0df91b76238844c8db724b4243823708cd1b661f5892d0a311b5e7c2829b1e811b2e149829b1ef51b1631f862e8d870be4110459980d61662020c00d008115c60098570828b006c0a2405d8c6a0172360c00d125d089e0328226854f190415345638046158a215c63f0855070e33681c2858318d416042338cde08ca0fbc63503ed1afe33d81128d7b133413446bb8a0e1fea35bc26504411ac671d85d71c8d0f2e26783ca8cc31b7c3304381935e0e041f9434f800e0d3a345c2210446094414242a786160a9c12244e78372199c16d84e68d0b004c2c8465f8c6e1af232dc7270ded189e337908e8c4709940424613a05215ca13fc61b11f902de05b827e869f0bbc2488289069e032a306c4ff05b203c22ccc66d0b31181e39385fe89af005426b419784e21a5a0a5c1972081050e0cb8792823305940a1405d823207dc132814b00b90e1614483850779166626084cb07a612342cc84648bff18fc35d45fb88f20f6a2dbc591096e16da2f7c5ef08a5177e07c80ff1d2917463968660831f07740c781568b5317fc38945898026416226cc71d0d72103a0a2c91f02890ff6369862687af00541fe40d581aa232a1bdc7270df90b2e009858883c30a54135877f04510466132842d0232078402e411984ca088408c805c84030cfc33f41e78e4e088c082c6fd020a1be20f0c14d0ccd04fe31f8673027e21fc00285fb06f505164a2885d04a62204121822105960e54196834c827f04fc07f80f903c205142d481e70d3a17446b6800f07ad079e0f0813f0b5203fc07c8673000a079c6b6800f0d09051609f80f901fa07843398005028a39f473f846f0402197c2e881e6840300140078736828b04fc07c8673000a001c1ea86b10402003c1bd84d90d16174435b8d6f01f235cc19f8305028a188c6af45d18d7e18ba26cc00503ce35e21bdc13f03c203e476e42018d6204fc07c81e10ce6001400383d504020dec34586131d3a157420783cf094e389432d8ea886f700141bd8ed6840300141bd8ed4827f) (ReplayFast.packedGroup 6 0x2342037c01100162fcc48f808d07920eec1888219042a28ec0378906816f143410c8213042a085c09e88e100de234a026c04d186e085c01c82190e622fac006812a809b00e40958c3d00e2143431483cd001a2fac48f804d027204f408784eb1886309410c8215079a0eec10b8c2905620a544c088cf12361e3c27b82c90da60d7c05b80e2821f18e4087862e809b00345f5891f184a01c401c850d042608540b8804d0006005c60981dd0eae307a0b8c00d17d6247c612897f0a19043e337807680e301c406e803880e301c408785350071043e286808d0792084c10a83bb02e200345f5891f184a30b4188830513ea043c54b4071807214343128219042608543148011001601c41f081e9044e110448f814f19061d7c63d42278072086410a82170e6208f45f941e9807202341e483bb0622247c0f440718432084c10a822711aa01c44fd42278432084c03c806f11d907a60a78bf282e300e4095c14f182900e625084dd09421294113866d007218d43174039894204ac1138491094a347415f8c3d002600e43b1841106d100e668e850d03d212842528171057e31940958227092230f4009876d211207743128219042618a410b84431812034447588cd014e00e425388e312220f9215fc1e9094204ac1138491094a05c468e84690c920afc208836917d62fbc00984051246129415f841106b60da610c82170e490d6e68e812b08d2192425082270922085410b8beb00261f3c28e823c857f12941ad801d057d0d6e68e812b08d21924250822709221c245f542bf8942089c09584911a3a11a415f83690f8d0afe15f815083d3129410c821706b62fe400e80591a3a12840958227092207a460f435b894a347409584690c9232fc31a84a10e86089e250812b1a3a089c314861f06b51296250812b1a3a089c314861f0eca0d6e252806506b51d960958d1d044e1d9410f476982ca1f0c33d81108ecb128409584910eca347423482470ed6300c32487691a4d1dae68e8c370026143448f8cd51202340a0f4c01303d11d9625087670ec91da625087678cda013a3b2c4a10256124468e82270eca226c1b44765825634742348591106202e46a347639a3a262c09544a18806187c314812b0942085410c8d1d044e26ea3b0c2190426005c061475f860a27d403788e68e37091c83a44058a1a055c349840480f701ec0c6440583ba062438d84048dcb01a44c3450b8432084c10b80a501462332233c66b212510160ee8812868b32d414a8cc483331474811412b87860eec1a2802f0c2e084c10a861f08ce04ac0d284050a1600dc6238199005e163468e8d3d08e240d20ccc0130022226c644412b880604ac10c82150332311a095c46707860eec1a28d0b19fe01b4017812b0dc91cf613c852a8e5f14346168c1f1852310c6098c37067e150a233c467188e0f0c1dd83451a1600bc07f80f908ce33fc372c58d0afe331c64b833f208d14360468cac89bb03fc20244d98c7e265223dc037043d099e30b83c90432084c31483cd0776085c133873108f5053e07c814e897301cc5164405842608542d0806b034d100620883e887cb0f2410c83cd042e1c9413343d18c4a18a40278440855f25f401d41cf8ac2146a04fc21904261d8203ac2190426085403a84b9013e2c4c0398a2a813f027c0518abc830300542c8415998ba335430b8219042618a41e683bb1a560adc272829b0ec103ee07d8bf2829f085410b8c34820712241f340fb80163052050c42307d1027610c821700ae01641238411039d013610c821700ae016421b804c811b03f40468213042e15840ad80191821023604680fd0ac223d428e86e50a723474016872f082a224a046c1811a5d022e006801117d501de04e861f078618e443a843f0c5200dc10c8215080626ec3178067043e088c00380030c2e084c1e683bb042e0d14017808b055e03ec26f808d02b601da046c50d0dee1c144de831280ef0f241dd83110c72145c379871880eb0864109808d00ea01dc03d88e5014a23ca03bc2190426085446b80a511a901d6109821500ee028403a89ee811b040c03a808c8207086410a88f700f6237207dc63907920eec0a7855d06221362045c639110203ec045855d006a145c35c86f30e25022e1e6862904aa249430f84a30c4a185c10c821509be11041f3810301160f9411781590f1230e460d8c3709621d7a0acc2190426243455880a11759022e10c8215182631a43c48400806f0f4401b8003013900de1e683bb0c2e18a439e84dd02b20ad401b8641123e18943f5844109d618bc04e845301160f9c08183e518c231b422c840482b300dc10c821300420564062473d806e157401a8403006e00a432086170c5206f43ae873d09c51d7e109821715662dd409b89be8e6f301c0b28c8e8207040c39b8d0e8d1318f443a44bd84aa18dc11f447b89ba0ac40644037806e0f4604e83c3079a100c031832705150afe003812a806f0274003812b006d0566033840282071cdc689841917fd01361e48219079a085c1238267132e073a01bc09d009a09c400184bd000e084c10b803702b605642a28cd91996337c66a872108f60f4201bc2190426185c31484dd079a0eec15880c9000612f43aa8689020600dc149829919bd00de00182190426085c135897912062a243f8900b07e60fdc20880370272))) (q (q (ReplayFast.packedGroup 6 0x3442628862870b1c6438a83930bdd0a962ac853100e1072e04a85c1012d05ce31f896a82b3104c16882a4828f009c4b6895b1362072c07e817302361af41e581470b2a05620bed06d028100f64be803c82bf057c0be8718870713cc38c422789aa089a1c0c867091d0da6182833f202108de1218221048200cc10f415182a20d7c00780131aba021e003889b05f214e40438130825b04b411b42a780420a9a158c5f10a35069625e838d072e0692139c273073606920a8c35f01f2054401282f90a721bf4158812e82a305441af436789760e021afc015001e35ea1aec4af08de421218cc66b06310d6e03087c8863321842488289032a134c18c869686b30d6400a8013001e35521acc3591aea002c6eb4359802200346ad434d897618521a4c5eb10950d1631f855d0a360cde28b840f1362179c2dd896d00e105a61b28168866b179c27c80708143108c31a855d081a101c00280a100ea146a192c6330b950c8e12384190d810c761f088fc822b088c10f82e7048e0454360851d080108ee28c85170b2a154c038423988f224c2019c239047600ca188c30906160322178cf2700ca37b2103c20708261fb2103c77d1e51069e0d3820703590b6e2c6902285a3151440d83dc8333145c2c68198859311bc44b412d86ba04b2039c40f136201ca101c39f040503d607a9018858b18842be816d09c90ad61da83c105690b0619a8066857f14e41ac42bb85b619744a342b78c4e114a158c3370b16426a103c391040d080e2fb8202855f170c14bc50100e1038627b80e0850b3e2c7c686d31f1d09d614d82951c8d09ce1b2838f00cd00ce1ca803284db14b403841a98a6a06a2135c58709f601c2133cd9f0826368211ec94303eb106420e8fa081ab0cec2f1833f03ea035437d42378a72145a113c4c700e102f614982950179086629f83ea842f1fdc367818c842b3e9c2388fb68427384419f8dee841303fc0d640e1859203820fcc32f1d6d00be07c8537005d02c6012830f0ac2058c058851a83d3190c01a89b10bce01c203ac5e70b7614b407d807100ea1e6a0b9c635004e072c08d855f0582179c0f489b10b2e01c20adc0f502e6056a0f9c42f07cd07a628b83830a35074629a802e839b00740f1826500ba0fec0e2c42d003a016a017c02f0a2d070e8298228805f00bc36c4033805e00ca0cfc02f033d06fe01782ba835700bc19141a9805e0b420cec02f03f1065e017845c82e300bc3744169805e0c920aec02f02b9059e01786da82b300bc35a414f805e1a2a09bc02f070904ae017865e821f00bc2cc40fb805e1322071c02f03e5034e01782c481a300bc29d40c9805e0a12061c02f12d102ee0178366816f00bc0e640a5805e0712045c02f05e101de017823680eb00bc3154073805e06aa038c02f07a5019e017834c809b107c24083e68077087c11083e707d21a3c379866880730c743f984bb05321a9c13586d1032d00de03481c2805f18a410a82130432185c312804d005e00dc031809508d203fc0e8858d0b22212422680370432085401c819d1a7900de01c8215042e02dc0038c35005e02dc033806b188e013401c850d0432085c038803718c201cc6918731180e1cdc06885730c9a00ec123847a80e700bc05b806b00ce01c401b8c6119e6187c03a86290946311c0268617042a0f341dd83ed0eda137c8448327056a34dc3aa82990c1212e40544037806e00bc05b806718ae01342c888490c3e01d4314806b094611a422584b7096233ec2338cee806f013401780b700ce164442490590fee00e403a806b006e311c23482190426085410b844d089616340d4833904da09bc13a8273014a088c23d82e7048e01cc5f7873108b201dc6364073809a15cc32681570cf6311c2868165011601cc01d40a58ba600e428682190426082410a8217095612c414b80a50146142c46a816702ca05a42d6843d17c61cc45ee40718c3e01d4314802f016e01ac251806708d201346478c4b0b22212422584b100e2119c64640b78eba00ba04fc165055d02763b6884301a50236258844a811701344b2850c805f043c017406f8aba1af2017c403011a0f241dd806f06220f0c1e6809d011601a41a182b1130e00bc22d80b68117022c04f409d8c2e0eec31f872c811718a430b83ed09ca00e410a8219033a053c026808b0e5e027420281b3192d02de01c821904260324034876108a20f441f3409f811a0f241dd83110a1a340c4c7815881170234045409d879a0eec158808d07920c442868c51196632dc1a28305013d022e3a08c6c80eb406c01c406f80721904317804d043208541e183cd07760d0c0178403033a19b422b866f08b60a2c3728675056a1cbc03a8c5118ae31a439e8c5a809b013401c82150432067401b89bb00dd01c664784b7192901be01c8219042a0674201404d809a00e4037814f011603ea037c0390432085c21b826500bd013601c850d0432085c038804d0022002c39f8bf30e62247c6468c7b00de15140878c95013a312c07181370175027663d8217007208643988c8d0a1a005c04e8305190501be008800b17e6247c63d8217007208643988c8d0a1a084c05b806f0272043c071801700b204ac2088007018a030c2538348825700e400b899b0586099a071cc95191a185c10c82130c520f341dd821718960adc27284bb037e) (ReplayFast.packedGroup 6 0xfe32880bd007d17066d483871b4d149e29387ce8b7b06ac1f3416782ce0f022dac01d059d026e285809a8b67105408b45ad8b1a0f022d3c41108d2421208bc11707e6147441b851910861e522cfc4af0b1702243e69066889f1f34227455f8ac2162a0c2c55d030a00143034337a0fe0e620e6c5910b69071620a86c08387005426e41858aba01141ec416f88de04fc0cc408d88de023208dc4710a51009e013855f023603f419b40ef89760a6c0e140ad84ca05bc0e68185038a02b407745998c8205122c5c64101fa23d4187851b0e3a17a442940dd8782037480d83250bd2022a2c1c5eb02b515f6320814504aa12442bcc1a90255133628e87b2866b402c80083f5133e08aa199c4cd0fc90a7e2ae81a90782406c1998335081d0486090829f0bc1102607d84088aeb1eac3d74565805204aa2b1c6190c22168c205436785360d9a29ec413059106ae21a81aa8a7714d480d83e908d2104445a425b802a0d5212bc4790a51042e006825a80b3042c02c40eb81d6006c12b805680ab015429d8fed09623f8a29dc4bb096e3f6a283c33f1e7113162ad8070897b17ac2d142b1863e0ac21bac52f047506fe28c81bf0a350bb67e28f9d067e3cea0bbc6c902ed041e07682ed020e14ea039c63f0e2605c403941d786ea075a22fc6eb07cd08ee11d859b0a310e561ca8312884301940e5441f898a12f21f1c3e3083d0d4e03585a108c2046c1a940738c7e146c389800500e50f8e296842107c5107e20f804d08be132c283441f854a18b41f5852d0a620f9c20f853700e2146c2658005081d144628883e884db170c13641618dfa058437b453b803a1022232c6d308c914de29682ae86df1b4c14a84c88293052421f836f0445133e79784cf1f650dae1b5828a856f17dc15b43c18a6a144a16ec7ff05ba0f02286c63f011e16a2285c5010871133e19f8f9085af0b5c33442a58ab2154406882a5083e0f9a152c5590aa2034415283ea88bf0134157845e80ef01dc4b7419d81fe06721a9c4cf06a513062418070852f14d480d8483052e0fa2246c5310a31120e298849888cb17841f2c87709ed06ae218807082cf0e2c80d816701b9034624380d081a7034c33684650982118a087c06b035619b4035810f08c506ae336848d09060f940d544c189820aba283c21900e10b6e47a85610a3a0b6c28d4505906640947ff434390920d0a0ccc55d03320f620f4c64107b215740f48516833b01ac2d0819c899b1b1c36044ab9c4200346b1440784f2130a0c1caad149a060c5d342af8b3612aa069c48d090601c2037c4cd0cde034c231800300dd034e06984cd0c76157435e8407000614044d3859b055e08ea1e0c7ff0aea0f041d240d3800e001406944f9802615da27bc24b0ca113ce7bb8d930bc23cfa1a8c00700ce0d440a744ed849e094403344eb849e09440a782d385ee019a01bc489006e0faa160c2d3058107a601481e8825304a44a643838a8a0e0a106c0230379082e14d8601211621ca0c5c20b041a062a26fc0cf013513763b6859110860d0e4188826856b0e3c15a834289b339c47f484b11fe11356335874489a70a4c30944c984f2191a263c473036600442d34465935611942468070897b1344038440b8a5e154c2894173800a0ccc003840b02e602dc0388a6908c105f60ee816502fa1f0a194c3291d6d0cce21085f886530ccc194449585321252023c6530ca21d6437686d5008d12e6188824288070bec27741318262100c71a41318dae0a4c14c8f5e825b04b409844ab8b2a01c21ccc46f20260f6c0dcc51d082206e2022c727064a1c641cc8044894b1b8413d41718b0205c2250c5bd049a168a109c2131c05126e10685b30bb9047e187811e83d316ec4b681e889231c9c31981910cce141c21d447b88e21922139c3b904e50e3629e86de86a703fc1c642c58b0e0b12133c00f06a507d60fa826688bb000c37341e9805207a2058c0f701610f7e00983de832f179c0cb44598c6e19920e9c4ed03a5056e00c815a88a718c4330441b802a106a19ac5bd06690abe2c082ae88a318fc2b1442b803a10aa1d7c00f075d0dee39386f706de0dea118c633048608c411f42bb89360a2415d80ca88970cfc172443d852612c4114909508950aee10f83eb07ce1bd434d86990cd60aea217c0670192097c10f403d802a059401e40f38a0a03ca10bc33f042e09ba216c3c103a9108e19f90648807100c72d44059d920a547524403852a38fa1cbc3970e391006258883487f712c423f43e58b7a179403841b98cb619f40dc43d38c7e264a184c30b0612019a168c005001e10542c8873310620b421e8c02309b1023e2ae84cb098218fc038826b0b061034002823a80bf0a743ea843703c61adc132808f00be0cbc37143cd85320d9a05ac065010a0d3c05a81948793105425788348787004c00a8de11cea0be42ea8539010e088436f812f02f600221ddc4130f7507fe18281fe875300343b4439380ce0b5c0c843918b3e068201dc265086e00ea1c6c5a100d6118426584c10a32146c0d385790b8e01c2081c6ef2006410a01cc4bb0cda040c244841100722572063c0c50752031a1c5c00703a10e2614c879d0fae26ba1bfc05106fe0e2c1c48a84828f15ec280855b0cb6172403840d1890201c203ac91d0aca18fc47a811b00ea051a01bc03700d2)) (q (ReplayFast.packedGroup 6 0x66414181e9044e082c2eb840280df0074011863f0aba10341e783d100de16a42c3829f12b501be31f801d004618bc1a280f9000e0f44253855d07960f3c228842b00de03ec33885330a2604dc2c6857f20cd027600980111d65023e0d983a88053004c014408b84e24122037c01d0046109480a87a50a6214b4287840880bb004c26a405184e20452026c25d043d00d60fe81ae805311c481686dc804f207c263401d8baa00740568e33013a00740378e73003a395400e80270d6238b2013c09d00520a9401a83e2803b0274026801d00a218fc01380ad1dc50146014801d02fe0d2c028863f004e3bec31f802702fe15740b6809d00de0acc1f68eef067e3ba4149901108462ce454282fb05fa005400781e50e32153c42f852502d625cc15f814c80a3007431f80271dfd007604e806f026a02b431f802900a23c9402e8f0d0d96007409f862f0cda3c8202ecf250c7e017409f862f0cda3cea02ecf2507da043c788812903f5014609a80ad0c7e15740b6809d00de00a4159834b03ba04c402883d9068a145c2ca859b0006147428683d3108e022c06982af0a12028c17682cb04260afc0e54051826a02b431f855d02da0d2c04e806f00ba001407c813f0bfe103c317808f029a19b422d82ed154e144c09d85c70b8a17f4028837f06c2060a051ca851542028c474413185660d2c09884f1150905b61028397212d00a62ae863f013a01bc014812b0cea05b42ff89b10e020b14221412985360a4c216410f801e004c6f785b51b1102b604e804b013a01ac07f83530b4215442ac810f01c6069c28c812903ed027604e805d1cd102762be83e1013a159405643e1830a02720a1c6a51fe50486007832a813b017404e863f0241027602e809d1fa215747dd8305057e3e5476c8015028505ce7e785d71f0102de00a80131bb5027602e809d1ec9013615283e3090e0134286817307a60f8411d403582da00d426580b68243009c782401d8c7e15741a283d90a2e00742ca851d1b02143409083d3108e3c7c21382ae875b1d441d64495801a36c2105c35f0415119e00a8f6084173b240068db48143028400680111ab102866b9800b1ba9024625b849480bb01742be8467003a0d1407c80911cba005471540918aba18fc2228467003a103c31789b101421c74013805d0afa0d14253870105f603fc1058eff1ec23c940ee809105263e1a105c7010c7e00741a280f9004e005409f8ebf01fe03e47508e951d023b7c10583271dc1119e2be805d0b9608b2201c35f1b060034744428386be367c0068eb2845b0d7c6db800d1d95089e1af8d7d001a39e20f4c35f1b2a0034752419986be36340068e9a80e701cc6c6800b1be905c66e480111c3d052e1e18ee4820f362c0078f4a80e7003c00981511aad017631f802700ba01cc716405d80e6052c0838e5300ba0cac71e416f8fca1fdc0f04107829618fc43a8607020d052e0a5846700ba01cc0fd82751ce5052e31f829f00e639c40b78e5c820f01cc724816f1ca1035e1108585044501ce02e8073020e18fc013855d01ae3c2a083c63b004e01cc3038eff0c7621d40138107033211bc7844107827e3c22039c14b02e20174112844500e618fc14f813520b21f943fb810703d23eaa083c2250aba0afc31f82270d960bec1148719048e05340428221043e1bcc13882830a2e1e0c083800500ae13ca0a5c17100ba41643f2830502961e4c7cf42278d9608b20b8c05d02e2089c3038f7104d313f43bf84d2844f05c402e83050c0e050c7c341f784421c0c11141718c7621d40b881e982de3f120b8c63b10ea0174182816f02863e7206bc591096e0a6c0a5888f080501ce31f80270aba01cc0c240ad8c7e009c2ae8073864a1574039862f04d226c405040738c5e15740fb800507b2145c2dd80732172089c35685d080e70f642ae85170b760f4c423842702e201cc38e865901ae181418940758e4611cc0c380a30fb5017603a805d088a0272050c5f30d72138a04ec1e901fe00a4321855d136205b40a2829f0ac6110a03ace3b0c7e01d414f8f6080eb05bc31f80270aba3ba47b683271e9201d4056858d102d01d62f08e3a80bb159404e805d00ea3ba204ec09d01423d8204ec09d02de3db204ecf49013a0c9c71d80ad9ede1a34788405d80ba02b204ec135013902b600e80ad00111436037850c808b18cc022457d8c7e0a7a1dbc5650af905ce31f817284e70edc139437d81ee0df21cfc48107d50ade1cf82b689570d7c25541498b920522162c6110589167624382188a2b003c4a44319816a0c62094c36d025104b607c812c8853003c1e4409d8aba03fc28d83450b1a16740018429013a0f4a214c42708521452303c63b053d061631a81848bc324247b7459781fe178228ac07101fe165c28a85c7034d17862cb86f0807f092c20e87e9007e1782285c4af08fd10e637788770f7509fe285827f0871180607e83448bf3382c80b8da48bef0c9c70745ef93061aec0c845dd895e177437740f580c203d226ac591109211c436e88250f9d064e0c9860b09a917a6149906505c6050a2f3c5611df9179614a822c8bc711a43c287d28bbb413424740ef90de03bc3f2854520561a4428d420b896e082a2eac63f004d174e258858a8b97157415f45c381fa073a216cf1500de3c5a078c41909ed02f616a842d01e1) (ReplayFast.packedGroup 6 0x45429d83a91eee3dd4173844a84330074005812f0142008c7d5905902de051c7e341b78cde0472005c01d036e04bc0058f911d62380c29a81d107d223d407f84111dde3c640d981fb05c20ea210ac24b083210e2005c1b7025e051c00581ef825e14d40e883e901fe104419581ee801700340058dde83df3b847f58e1d1e7a0cfc0fd41478c4e14d40e8901b07d203fc28081ef0946128430c83c1028e11020f7d01b0a6a0fa428081d101fe0e1c0f7821383ae11020dbc0231f0e04bc1ac8023036e189c0ef41b7825e0d6401181b703bf06ec7ec41b786b20c9c82c87e500021e442c888851fa23f5c7098ecb1a3e346c239868304f207f409881df01020d5c0db833b051e20a2100c2691ca507be24b821882eb05240ba86f683bf0bf4124822a83af18442bd85a3078102963368489014903ee41888850731008e07d8023039f00746dd402381f604bc01180d3803a3eca011c01d06be3e4470a886920b220c444287e500463f8431380d31fd5008e70a847100460a9416d84110e4e0e6420184531fd1068e6e28d7f064e1a946e341438ac2011207dc0fb1aba03ec0978143034506ee82c87e501a5068e6d5835f07aa370423881df039a1f1c16d85290ae6371c1b083ef1afe18e439383050669050e097835f1b3a050c31384251b51050e6bd8627068e371c80080d3852a034c2f240fb825e0d7c07d81431c2e10a41338e1d08de0c720a1c4151c06050c313819b1c1e084c33f41438c4e066c70e82011bdd03ee097835f01f6068c0a183d504ce11c423c8215064e04847dc4143882a1a1425a873304ce20c42ec847108ea11e423b83dd1fe234fc69d8569064e050c35041a3882a1a1425a873304ce20c4253854508d211e41ee851d0a2e001c23181210cda19bc7fc419b81fe073a07dc0fb053e3e5207dc6271f3e099c07d84791f361d9c7ce4045808a146a0bdc4130885056e37c815a825f0964247817b03ae0afc097415b8376170c2b084910346056a02bc21f127e0b1c02b417b85de0be40f7848f019616fa097c0f90a720be436181ef04b20e3422d812f02f6066a248c5c311ea15842c18852891f14e417c86fe891b00741938fea88b7226c0f7825908b60a1c4d944878ac223d43798716844f19b41134465801e16ca15fc0f90a720be40f782bf04b204bc0aa819a88b70be40fb825888a312c425b8fc888971d9c0f344499dfe15ac72e4443882a366a177c2f50f6902ce177834f059e21840598194885b05bc257899c8857372c73382571cc90f6600984710d0a149c42483d884b303e429c8258884f17e472743e180260f8207dc00f01f500fe007803e811b38f40468f7887cb08841f282228633032410f42ef863221840ca896705dd10362068974884b004c19541e1a0aa1dec0f0440f845608a417d828d07411036826886e881305bc257883b20561cd2201ce151b763c047f5800b0d490fb617d8639049610641c1878087cb09c438d426b802e09aa1f1c01d0bcd0b6e07e82da85bb140c16e43e18d0a05620b6c5f102d904760b5853502390f662c6844882cf14d40b343d38962096a1e8ce5d079e39ba053c271014d045e2098116844f01ac11343cf8b220566418883d02b10f2e25883bd8a6a406c2d383e8873f03e4765439781fe1d1a0dfc06b0cda06fa19bc83f203e0cda1bdc7270dee0dec387439188323f320afce6f070e39c2058c0b102bd0b560d883a8817b02f419e82d4870b19bc027437f8976123a1bacdc1082a3f421b0cdc3082a3f4a1aec63d10fd0d4e2a9849080ef168407f804b091a01dc0d04349803a3e42060c02501810d1600e8f00863b0c9c70d4021823e00842af41cf8b42073a0dac1b50981039e07383a4861f14fc18e42e3895e1c8a162c46f04cd0abe3368a6a854b3f9428a8dba853f11c4133429b82ca23e43e1409381260db41d2426b81ca10ca08cc7730231097620984151b7903ce17b86fe818b01a406680c501e6118211dc01b059d02be07e80ae846703fc0e8415f81fa057a0b3c4990cb60dec21f41618a6a178c80d411f81fa047a08ec1670b3a0e7c08e81610a2107ce24981f2844f03fc0dfc5a1037d05862cd80710b0e0582106c41306b9073e28d820d0a31047e0349018815f158405781cf0692047a106c5450999038e2e680e2840b105409b4021804206f20afc641004a0c3c2b0815e83f7004483081fb0e6507f62d2800b20b507ee2a285ac83cb106423241a7882225ba0ccc4d107210616393838483070a54098417389761a9a0b5c489203504fe3378065046606fc1ba82ae8277151423e4137897620d2098c7870fee061a080c3e5020104a62d080ff2155047629a839f0475045600580fa821f122c80d40fb849610642c888350c2621f435184f6814f11a43b687c5211207740c78189088e06c426f80a681a70b8c83240758b22416400088490fee1e4403a40b7800e039414480cb077a024c24e836d023a0752037c6d30991008e0098950803b00740118601003a18fc2ae83cb004618bc1e78671081a11441e885a904d6161c106806f1e6a0d1407c8185053e1cec299895b0dfe144c380813705ce16340698f751e9e3e8c7dc80b70655034e7b280d30b723bb47818de303660a5410b40d381a602dc1829059101e112c7ca40d382e63d62037c01d0aba0f3c0c2806e815b)))) (q (q (q (ReplayFast.packedGroup 6 0x7c135409d80b2017c008809d1b2610540638eeb003e03f471e82c91ef202141c3824701de3dea063cd93082a031c0428387048e3dec36084af0701031e6c982c51ef1027602c805f00220054134905902de027400f80fd040213741c38e50813b005400081eb20b205bc04e8673010a0e1c2e08247038a3be204ec0150b2220c46d584150ea63f1202cc09d00be0f54008812f002e016471e83d31eed016600a82691ca9005e00f88a701ca005c05b849f04fe016204ec05f002202747bb8d9301c23bac00f80fd1c7a12c4232409d802a01b4097822504d2164482c8157000220c443e87e50cf607ac04e80cb010a0a2417382f705e61f9c0638e4f007e3582063c3b9002a01b400f835b01ce06c407f811102b2109c0b28ef4813b00040f590590fca164443e8831013a105401f87531f7902766d382491b49017e0638fab00220aec0f98263203614d402f846902920fa407981b50dee104421786550e0e225c3178671013a35843ba8160818f031c7d541b9896220f4424844f0e41050e258826c818f00440e881a9203614d424180bf077a03f424983e9094e12c40eb8441052e156c1e083ab1ca9004600880531f65020607e81428023014c00840278b221f3c3e388850371004601380811f7200447d18e09084a3dd2040c02700223e8c0058e09064e008c7db82571f69009e029812f0022022c01382a500160204063822a854b37fc1958e0e84db10f43bf87a6845711c42948fc0810300440138fa901023dc2013c327004d04163958104804f014c0134057903a0f7a013cfc500221ff402b812f01161db433b800b005a08ac01384c71ef9009e0138f1284570044097808b0b2221244188fab01fe209a02bc00b025e022c7068e050ffa383426e87c7000a03f4209822b1c150046136805700a63edc7ba8e0900220a7e195829d864e3ee2136c0531f66015c13680110b220586424883d02c109b66ff8e071c1a10242fb426184c21f8a02bc673025e07440d4901b0a6a03f41f485010d5e128c30c85c90dee196c38f814d0882015c12380530782151429a83e9082209b400885910e6621f43298fae84db14d41f484111c0e382c48987d281a3120413680d08523004441040d59c0e10947d84077a09614b403b859d0916107c0d0853701d21082055c0d501550a3e00a85e8803f03f400f905c84b309a472640b7816e405a098c4130859017e02f81e3053a006407e87c081c300344be8040816b092c2c8886b107a21f41f64081825e10240b7808b20b1009e13c84fd0b22009c0008131104622143c882910d061a04040856f06c603841a086950f4102ce05a80b2832b0d7c0ca8dae849b00540068db283df09941358017045506561af800d1d8505e6310817881670d3c0598195010a21845ae860c83bf0b9c16a40518f8615cc411867b0c9a01420e6c1f706da25344a783ea836f0e446d74189802a09a208ac00d1b59039e03080c901ce019a06fc3f507ee015420987811ac611446d7409d855a136c3a78312809b019c064804c811702746ea80151c09014e00e8053025e022c70180111d61031e0f1826501be0452045c053001604bc7018f911d62031c7c381d1203603fc07e84691e323bbc480876d048e19dc045821e818f04bc7588e03018e047c7cd83e10a52096c003846908f2129c42d8f9c823f1d9c08a40c79f2a11c40e685291f3e008c7cd40538312014c063812f025206dc08f80111bde38742eb81d101fa379208fce951dc2175c0e880fd1d01031e029800b031206dc08f40538016062401d81df03de0964008812f1c2e10241e583bd03a206a41c5901b0a6a38741198dcd094e03f41f483270ac609340a48331018e05e40294259825e3b641de81d1203614d420484a701fa177c1f48ee11d0210c419383690d5e052437586f7051a0f04382831283df04bc70a80111da5077e0c481df03de3852029c05300ad077e00585e9031204bc0ef81ef8b2207bc41e8233064e406c29a84a10fa5077e73181d1114e03f40ef8f010d4a12320c4c00b025e06242bf8627023f17a40dd8e73114e047c79e8f0b0a561dfc48042178d4a3c020c4c12f0afe002c2f48189042e096470b8591106204547098e190492386a12cc00b20b21fdc0dd85e9022a096414788a71cb90a3e27885a51fad096612c80ff114e017421542598b2220c412c8fef0ae23fc212cc4710a52028439e8f38842f085c4538e62842f04bc70a81df9fc2133c7698fe91e5e169436684c68313002c2f4818903760c9c7394189914e085c0dd8189064e38720c4c189064e077a0c4c1bb114e005c097832702ae1a4c79e8ff31dc20cfc0d9842307b201740c4828d094e001c3cb42179c2a04bc12c8f231d820c9c0d98fc9052a175c10b83e31dfa16343e54259864e3f847f58f2f08e2175c16d8f00849311bc05c40d187d60fa421a80d0807700ec13281e30d6e10dc3ea836b0de60b5a115c26503c61adc49f8057058e0cbc1d3419184ca17bc0f1411584ca078c01185ee81bf013c343819081433fdc1938ff4804709940f18727127e129406f828a8017008c00581151b26367c00e812f0142051c10cc32b1b5104560058023025e36746db8d7b1aba007400881470376371a005c00b00463eac10c8dff025e3a8c29a81d1003a23d407f8f73028e3bac78c8f7b0366) (ReplayFast.packedGroup 6 0x189c0058191002e04bc0298ea31d76375475c80231d790106008862700160644097801700a63a8c75d8dd51d663af475c82790206073414a86d3048e01bc10f893f065611a41d1807908be28c200bc053003a005a01dc7290a5e1bda011c47906dd005e00b8011023e002a00bc0110016005c011803b00823dcc7bb8dff1ef23dec20984790ae220b441786570cf20ff2020c0110016005c011803b01aa04bc00880170116164482c883102de3f0c7df85711c1d00ee7b88fa71c0a060c7d440238c4e004200bd01b01a2166c2ad83c080230044020801d025e004400b803b070e008c14481e3010a091c15d8ed31d963ac477085dd1af500ee01d80110046005c15d812f009a3ac201dc327002d008e00e8053025e004475a8dd51d46002c02c803b03c63acc13884710e22008c75e4059825e004475a8dd51d72016408d8eb280b304bc0088eb51d46005c204804f864e3af200bc011002e01060978ed8802f004402c801d002e01040278011025e3b4c131812f013a01c413280c71d9611bc0658e2a813b04bc7584071825e01c41628d7a80e304bc7654017803a004400b8059825e3b7a00bc041002e013a026c12f1d963b4c76e81311dc1005e008812f1d963b4c76e82c50a7a35ec00b8e2a80830074020809d009d0106020804f011a074407f812f002201643318e8b1d4e175c0268ed080b304bc05b80e4809f014c020404d80e20232020c011025e3afa00cc3271f51004600e80191fc201040268387010200647ca8041009a0e1c008808504ca091c15d801906ea37047f98f0506661bba026c0110082021412382bb00320c9c027801f0099013e0088041010a091c09782bb003203c40088041009e021412382bb003202d402c8f931f0203cc2068e4280b304bc0088041057600640ca804f010a091c26980c8809f0064008804105763e8c00a829f1ee9010602c80410ce2013a01fc633007d037608880dc81e700647c98f81002204bc00f80171dda07fc6cc40b59fda3f3c6df81ff1e05010600c8fe1008202d2078c061009b3f447f78ff3081a39a2020c04d00b203cc020404d80b200440978225011a02dc0e8901b0a6a120c02680ff02920fa437b81ab0ab61d341e085eb0ce20acc1a5862f0e160e82020c01900223edc7da8fb90da604147d1841306ce393400c8fb5002204bc00f80171de6368c020827d01e104167dc8fb5025e02dc29a8e4d07d210441b3405980323f8431c801100b203ec393874b0e2a1c4c2a2801101f60c3417d801902ce3e54782810506ea04646e0405980b202d600c8f9480b3016405a80f381e6041600c8011025e01847e881891cd103ce00c812f032a09a406440d78446041406b40c9803200447e88fef1b8239a40ff801f1e0902d600c8fa31f6a02d46d1801500320044097806104b102d600a80b480b30044097807100b1013613080c90d660132038c2610c72074480d853509060e2c07f8149092603cc2b182dd00e201343a4855b07821c740cb8394828717bc10f41118ab606d207dc26301920c64111825f05a503be006805081c30054195402783c20fe200cc0e1004e00647e58f910312398a070c0190022009c07081d1203614d424180ff08d20fa40d584cf0ab60f042c6844d10921dec7c890631cc5038600882bb02ce01660468010804f0044097806101de038400c80590022007c013812f1f2212341168216804f04bc7e58fe9045a009a077c0e100320164008812f003e0184073c1cf1fca3f2c0ff8f0081c3004415d8167025e004405bc061011900fe0b481848033039c05b803f00b2004407781e3051200647c38f9d002a009e23780268033191400c80e1037609a42c880fb028503be07380b701de3e6c72383d31f0d03be07380b7007e0164008801901c206ec13485911ce639bc418825b01720c9c23784d88033098400a8e5d07ca0bdc02680ef1dfe03f400c890f11ea15842e1830d0a6612f40b140ef9cba0a4c09a836908923c9482a80ff0371039e05b803f0022039609782bb04c207440d4901b0a6a120c07f80fd02920fa40d5834b01e61bdc0b0804d029a41543a6855b07820c7c20782470aae087a05bc011007e04bc030c0e500c2098445380c7016e099400b901b0a6a0524079870d074900fe02c8011007e02740738015022203bc00a841508021914214877510621d4c0a1c15f1ce5044604e80e7002a04bc00f8111002a10543998545096a12a4256806105a2099c44a81bd08d211b428e851f0a26072c067803d195e32ac35041119b3a164441888850732068a073c0e7003e03f46db800d01c2174c71f40e79b6e00347c3857320b23bfc0b78305120218cc393804f1fb20cd4123827b0a8a1aac192409d8576059a01fc0590022023404e801f01ce00540778415080200fc72340ef9b3a09a46b440e79b6e00340708f8307f638fa070c2691cb9027604e801501c2105401f8f9b03fe3bba01fc01500da04843ba80010ae620c443e81eb20021d4c01f80a081c336742c888311b8602e423781a2813b36dc006800103d63f4c0208efe811b074480d8535090603fc249821307d1016602c8fb280bf033c04f40598022017c02c808d0139032e1498142811b078c144826504c6005409780c70196023419b8f78819704bc1318265018e078c144801504d2164407d8e50818f)) (q (ReplayFast.packedGroup 6 0x3dbc0a3856301ba0232020c00b005e3a8400e8f630a6a07441f48f5701fe104478880611bfa01040fd40af854e00fa030c3e9203611a4017904b1eca018400e8f6280c3104400e889700c238ea056c1650d7e1f0a024c00b1e9900ae29c81c9009200ac07a812c805701240e4802b018204b2015c04901ee0df405f801d0056055428b404986fa02fc02486c2814b0ce40d681af0362076c1d482df0535027627a8e3a80ab006c12984b90439000e2cc812f0072165c07f877100aa0954095893d010a24fc11080030186076413981a480f31b4422c40719cd201be097803901fe074425584dd1cb901a6138893c80b305fc01c4055807203fc0df800b1c761a2409781d10956007402c851d0b2201546b28d6702b2358a02ac001203e007402a83011cad01562b9900b0b22007403483f300aa056472e4059801638ec01c80ff003a1a240df812f03a212ac28b85450ae6402c06f8e628073002c71d801d0072001c002812b00b201bc29a901b07d21404220861912ae075c052817480df00747318e33003a002c71d812f007203f4002812b00b21dc475b8e55062a0d2c72e8e2b1ad238b472382cd02ca0cfc4d64069882a106472c40598016166471d4039825e002c71d805900d212cc440825300360bcc0048039010610ca034c01d1cc604bc0e8806909560f42034c00b1c76054c12a81d1003a0edc00b83850ac501660058e3b00a702bc320814501610136058855e808b0884111828709d9010619f8f48807f1dc42758318807737f40098f60807310cc4778179064100a6418883d01fa03fc20983f507ba151428e85131eca1634209883d07e6129c20084bf005212bc01c83ab1c6e0c9c71c40399bf20c9c6fd4037803a3f8200bc353008900462ce811d2036115c24083c108161312005c01d006e00440058017025e0894013c38501f60ee41da8065016606440a1802703ce086c1bc8133073a196a01bc00b002e004401ac12f004702cc131801f03de0e1408780fb0772050c0f3803f0045009e040802b072d008e10d87270c66189c1da806500460e9407484e70876186421f803a8047168407f8034802f0074011809d025e008c76e80110c4e008c00b80110016043c13080b3025e3b7c7698ee11d96104c1b384391c56091c063402380463e6c00886270016009c0878023002e3f4c7fb8015052a09a42118e6f114e3ce2013c0110016043c01186271f4a03847df40238022002c0118037021e009c008800b01663e447238f9d1f0e09d42b340278022189c7cf40238022189c00580370046043c01c80e10022002c08782950022002c0598e5d1f96009c7eb40399ce60a3c7ec403780460044313801700720044005812f006e098400f80c7048e3e7c008800b01663e447ce8f871dde0eec1828776807304bc008800b002e00dc01182610c4e229c00f80c7048e00e40208f2f0bae3c02020c2950022002c05982290fba1f8432587f30aaa3c941dd8f3a80733fac7ec80150826004400580b312020132011c0170022189c00580b300463de47b98f7b007238f41b38411082625bc7b840398022002c0598f790da6098409780371ee2031c12383bb122a21f42539055042240ba013c4bb004d00de245904b12de14fc2de8199061d008e008800b0c4e043c7d5801506563f1a00bc01d025e0044313800b002e00e40118eab1aee389c76d8ecd097605bc41d837f07e6069c7624023844a002c00880b301ae0bcc17b8627002e00e4097810f00460c5427087e700ce087c01b8271005602fc1a580ad0082092c029841d15f22c0c17686d31d5e13f47144041825e35ea01cc12f002e3b74008800b002e189c059812f007201047568eaf1ae23a9c369841902020c1400f8e7680a7004400580b3025e10147638ec903ca3b02020c12f0022002c11280b301ae043c31380170072008c3f3821f04e235ec125822d0a560104027c5970b420064205841f03d901060978011001602cc7448e91040e10e474940398022002c059812f1d763a8c75e8eb5042a35ca00bc01d044a002c00880b301ae0bcc17b8017025e043c01187e700ce087c01b82710072370c7e98fe51f36105400680110a56066c79c4039844a002c00880b301ae04bc01187e70c4e0bcc75b810f062a005c01c824b008225540b2804d9e123bbc21c8f0a8083106407340398016089400880b301ae04bc01187e7043e09c408780171b6e00540738413033636742958d88802f0044005812f0166089406b82f705e6008c0338017006f23d42b080fd061a121c15b815c80470bcc17b806507720a0418c82d9074a025c00cc5a101fe102c07140178022189c00580b309c2089406b87e7025e089400580110166035c0fc8627021e0c5400b81f50032092c581895502ca3bdc3698ef8802f0044313800b021e005c7bb8da502423efa00cc12f0022002c08782830c4e08646c940178022002c0598fa71b3e3e847b88fa9042a3e92005c0170022002c33686c4802f014c005812f002e3ad4751804f025e37540058011084a05bc7599059006e00e40b840178022002c00b80150ece189c0118041003210947b98f770b6238f2020c2011ef5008e008800b0cda005c00a87670c4e01a47e38019084a3dcc7bb8413024a096a00cc32b1c05005e0058011025e05ac045801906563dc2005c0410022) (ReplayFast.packedGroup 6 0x166002834280af00141614055800a2292028c0050d91013e002854a808f001428b4045800a1462020c0050a3500260028008807701647184027800a0172003c00500223d8401d8f65005a37f42388007003a3d8c01388a71c7612c402b8778805b001400e8f6300763d940088f61005a38ec2588007004e00ac75080150b15001e00e8f6300763d946c8800700f900ee008803a807b001409f403b80463d82016c005202e001c6c840279e22009c00a812f1d41009e7a48005003a3d8c2c881591ed2078c138808c80473d240118005033a1d0c7b686271ede168441c851d0a36151400e8f63059637f40158ea1009e005404e4023800a3c4400e8f6307aa008c01d90590fee37f41f08f690c661d0c7b684071ead008e002801d1ec604bc7508015079e3da401180268053190402a400d80163d92003c00508523dbc7a4800f082a41642c887f710621d4c7b684b5094e099c234819302b23da2002c00b0082030c014803d008e01140038005025619040a28dc2800f001c19f8005025602d4016800d012a01441b04007800a04ac05a80f901fe04d42cc8d9b02ca0034320808f048e024c003828d03820aac7cc81570216017c836841102f6129c1f784af02823e0c7c981db0a2201dc062405fa0b20224446854509dd001e1538641011e091c0068005016a04d4003805f0b1d024e0478247001a02d40b28005025639140be81dd046a0fbc1d6829a808b024c0518413000a03e43208145008a0914146809f0846004411640458c82023c12780b5026a00140a280f90652028c209830b0612027c19f8045098609c4359404585f61fdc3fa9059101a0b94173810d021201140a780bb03ee2482051c0b501fe04d400280070c820514047824704a2093c05f833f015a0bec185822f06120324805865707ea0fcc3298545094e1c7c3898203019a0d4407680a30fee1e1c6ae40a3894e001400380cd067e02d42618271044635a41b281dd0145032619f87f11016130c39c82e4815b1904122828d015a1fc413740bf8c8205146ce40ada016195c1c183f4813f00446ca4093816a106405f408f800a08da023c041008e00a401e869d0c8218bc05a8135000a051407c8329025603fc00e8d891e7205940068419026e38cc151808f0cda3cec27086d3138e004418a408f8a163cd2023c041005200f407f8641028a001409580b51b123ce479e800d08320d741938f351e76100408583b300dd00f62ef8029000a04ac07c8edd0082030c014803d008e0cfc05a854301f203fc00887710072023c20980af05460a9c6ef857f00ce15dc17b80451dbd023e008839e807b00a406180b501f203fc09a8047067e00f431e8145069635ec1938edf03fa377c057803f02da1d2c154830b0741011e07c8eb0807b03e4770402981f23a84061803d0082011c04780930b223d242958271002200146c88f6103c600a47b4404780823644023808f8022119a023c04700fb00447b04047812601f47a4808f016a0cfc2c8852b20b2055c418887d04e209dc407867b043e088c12382e705ca083c17f83031ed2104c20d8046811f16444188f6d0cda3da4003856d06a901f604981e304e214ac7a4403d8022030c02080ff00fa00f47888415012a37c405a808f0ff2042a04ac00d016a14ac3bf810a807b00f4020409381fe3c4201ec415001a02d4003803d02161f1c12384690442077c04a403d816a1054067803c80fb003406180b501fe3c3c6688ccf00fa37d405682230126087c0678247013d024e07c80ff000e024a056c2710a563d0203ec00d018602d4020808f03661db417382e905d602b433b82230442147413882470e1a0a4403e810b0dfa0dcc2d780db082e0b04291837707fe2162061c0411eae03e42cc80c30192001409580b501f2032c6408c850bb611f423f85490a8e00442fa83af0c9216bc27481c681970324002812b003a032c008823c819702d405fc005017e042a064c599000a04ac05a80f9003a35cc5fe8da517f603242c8883d106200440fa8d9f07ea20d41ed841b0a9213a444a85210c3a183a064c0f9018700441414041803a030c7a6801d008216646d04041816a03e400e8eb502ca00b407f8f73000a04ac7d78135099e0d2c020831503ea190419489ac8187030c00e80f91da5030e00e8f630692001409580ff003a3cbc7f280110c823f2c0a280c3039d031e0088fca8187005405a83f10efe14aa05fc247043e088432080338436090c0198240816b03f405a40b9878e0efc145894a816b004477f80bf00163ba4008800b01720d14002812b016a030c2cc8d7e81871054133905902ae164441a873308d611b443d8693106212b422383dd031615a4350875b0eb2193c65040b59e0a004405a80bf81fe3b8a05ac3451dfe3bec00580b9016a3bba05cc14b016f16640a840b5867e1644411883104e202d4783893d1dd102d60ab8693000e104c05c8733106a0f7423484e9094e17642b484610a9a16348418caf09360632058c299096e18242db83b10151018602c8e2e808336840778ef0802307440208535035200741f4901b0022140409585990881004629a83e901fe004430c81d68083002c0178ea10082364400680611eca05ac094810f1eda3c446fe8f4904f202362958f5680c311140058041003a3d8c29a81d120360fa407f85010a76))) (q (q (ReplayFast.packedGroup 6 0xc6c0374031816a001200cc00101a2001402e808f016a0b446e14003800a000406880b3015e0aec00180310032100402c8fd080630344320814500020aec0a88f87015603440028001015e000c15d8641028a0c9c0a88db7006202cc7e88fd90962028c14c80d9015100660688005000219040a282bb003205446db841906c1006606880050c82051400080af00060aec0598019002f017c12e400180020044097857e8003004400b80010033012c06880050d1203347e84001800200dc00b804500223f5c00290590fee03447c3804100323f4a020c4f10b4900660ce85a1028a010409d8db68003005c00080111fa1000600b8037002200143b6884301a2089400c806305c600047c2406380fa3f5200cc44500e100063b6884300021e4482c88830fee09e423980750b4a061c20387230d0601fc226833b095a16ac15e8018808b034412a893d0172088449f836b07720e4a00cc2a10b261a7c4034017802e011400c8005016a00dc0138fee802f006400b805981a2001433980b50c8205146e18fef0852028200bc0d104aa054c1ea801d064e005a00cc0d1003201143368cea808b0234068403984f211e427c8681082201e200cc0370072006400280b50096370c0028001203e08e420a80b50eda1f141ee82670a3a01142c685a105da3cdc03d882280970abc0684019800a02d406882530036054c00c83970a0d00e601b80d10c82051406880050c821d0c05a8001203e00e40bd85fb1f2d00e606883d5003a09541c28016806f00dc0088e12806f0014000901f006e105439980bf07b900de00280b501a238640a98d5c80331fbc4114005803a01ac70a812f000a034404780af006e02ac00e806500ba037c01c817f0b42067400c889f009607b43378545094e11742f680450362139428e852f09fe00fc1db8097061609c402c85cf03b60e6c11f824700c636ec03480b71c463b341c48ed080d30594089857502810166068801d000a00e42d080af011e00dc022852f007e0c2c1db851d033a02ac19c838f047e091c03180591cae359471183d71cc1018e00e8f7f1b2e3a9c1eb8f8a80b3001400e80d1011e02bc01b80df03e200f47f54019807200640024039803a0014068808f015e00dc06f80ab099e0164031858d1e5e063c01c4059890a0162031c005003a034404780af006e037c02e831700ca02f423480450a3a0014068808f015e00dc3e780ce80b30074267803701be019402e861b00b207b42c68063013209c4411801d1c82063c78a406383aa0dc449c40598c36117427f833c806f0194119848b005e16741f380bd0a1213ec0e581a0800b004400e8fcb00d60344055801d00e200147008f891f1e02bc15c8e41096e00dc129801b02a60c6c04282851e2a022422a8540806f0074068806b1c0202bc72081511b2e24242db858d08de3e3404282551f1603041d7400580d6007470a807100d60344055801d015e0014129801b02a6015418d808508aa022401b8fdf1cbe3f6c1788fdd05321b4c19f81dd151a0ad4554403781a20c6c057803901a200741298085063601540558037002a01640438ed080b3007404880871d1500de00e859100b23f9c3468f2a800b03440578071015600740a88037000a00e403680a71e5a018c034852a814f007426781f080db36e43468d8480c73cb47f1833f0a56029c324400581a202bc00e81510ae6413c031802b00da001476880b11c4501b66dc80b11ac900160318573209e00040f580d1015e02ac00e8005104609c449e821f048e135c7f180b11cc1001600e80050b1a419c7f584b71cc501ae00e8f91003a031c00e80d100da01ac1578fe880d7004c0008791003a09e423c852b10463cbc19c806b0b420312036c0370196034406b801100da00740a280d481af00742bc80271f95032e32080d08183147402240b7803a3a2c1138ece815702dc78280dd1c5a0d1477780c10196035c0a880ab06ba3c2a06ec04f01af002c77440c18b320342055c2990b2212ec2b981f1111e02ac35440b7816e0d14222807100fa3c2a05bc0c1016e032a060c00b0182032e0088efe81830f0c1a2844500fa01c4773404d81a201342af8070809b01c406080d103a60132060c071001603040034071802204bc068863d028a08b403840ad892a3b1204ec24d1d8d01c6008809d015a034431e868901ba035c7eb8fd30022027405680d101ba1a2431e80d7028a3bfc2b9864d0b2204bc05180cb00e236dc191830681af05140a88077028a05442c880d6815b002c00e8f63002204bc34480cf003a3b4c0568fe881bf0d7c08a8ec081bb1a24046c255076e02342c08982813b00447828fd1025e3b640978011001a18f40a281950d1200747f08ff11b820dd40b284f90b2208d470b809d048e00fc18582311fdd036e10f83110461035e04e8ff481ab3f2c7f28dbb08f63852068c00b000d012600e8048819f00747e540cd80fa3f62065c011003a3b2c04e8ed28193095400b405f8962017a062c7df0411030e23884af0a0a0f7c05fc5450a3a011a05dc01d1e9a3d2c052c0b51ea1001600280a4816b00141e740ad800a070a00bc005002d028e00281b8813f0014232409d800a056204ac005022d024e0028176811f001411d408d800a0dea044c005056101f6002859e80ef001426e405f800a162a02ec005059d) (ReplayFast.packedGroup 5 0x3e00480111fb10036008800900163d0401080011ee100260068009001e002c7a3400f801a0024011800f002a3e4c02e8025006500560578e4508de0b2403b8779082205ec00a8545110e006c12980551d56011c093805b01060872004c00900020084011800b00590026006800b1ea2008c006800f015e393c7df84bb0532002477a80271d7200ac78f834d10e6054406c808f01463ed2013c01500ee04dc7da8415011e3692004c0af1c9e009402e80091f6a028c0c080871d71008e009800d1c160004010800b1bed0036006800f0026008c013800b1be5009e013800b1bf5009e0138413079a002c0028e3a804f002c6f84023801a004c01180271bfd008e112800d0826003c00983d5004e383c1e6820d1b92382401780b4803f002c7aa400d801a007c0478028803f002c011400d8826003c01b801f0592003200fc037001a007c0058e3a803f003c005801f000208347aa4037803219c4535400f801600640078fbd004e3d9a007c013001e00640138fc4801f104c00580191ea637e47b58001003e38ec09b800f002a363c0ad8e9e806700047bb401381a2008406880010066004c00c8fc50b1202d444180391f8100ce7be800b00020084003402f809e015c0394019803a0064017803180163d8a017c02701a600660688019004f0004010c02100a50066005801900223d2c1938f55025e3a6400a80271b1600bc00684af018637cc31180951ea100be0088f4b1d3200543b380ba804f004400580191e9604bc74c8015064e3d541e48f650ece029200cc01d003200bc3448641055e0a740a28da9013e256405780271c1d00be2cc801902a200bc157807d1b4500be00c81510d3a004400e83c9005e0abc0648fb4805f0064014c1510169006600886891f5204bc014825305060062014c011025e021404586891f52006603e82af1f45005e7a5800580160004010800680070204000c0d10002000c12a80da800703443208001003a005c0018005005e00640a88253003600a442e8243065a00cc17a830b0062019a00cc00301a2005c002802f1fa500160088641028a054405640038006000401e80708007005c00180d10c82001400080af0156004401f814507720c2c0a884e1003204bc0f4820b013a024c25d82990da6010c1e28139027a2692018c19f01d6016c028812301350066255802b00c1005e00880171fa6006400b80d10c82001402f8031028a01c40db81371f9d00c6000800501a2023c6db803d083204dc7ec4019802e034400080af0022397200bc0d10c82001400c803100be02d40a28071002e04dc7f640318032000c0688001015e00c401d8e6b1cca)) (q (ReplayFast.packedGroup 2 0x1600280d3000a000400e80210061001600a8005001e00340048011004200043208019003a39247d38fa5079a05140fa4005802200240028faa802b003c00680090032002c0088f5b1eba1b4c00a8e3b09760f340b983890832223c13c8d8d0ef637d43018f4b067e00044878f0e802b00440058009002d) (q (ReplayFast.packedGroup 1 0x7400f800d04ca362c0088f4b020e004c1e48df31eca081401a8e3a801b001400c8142801300240024001800a0004004c0190119000602480010102) (ReplayFast.packedGroup 0 0x5800700020d7402640018016002400280010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30738 : (runProg 6 (evenMask 217) (s30738,get4 s30738 0) p30738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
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
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 60] [63] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h61 h66 h82 h85 h89 h105 h114 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s30738 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3531,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z772,Z5067,Z772,Z772⟩,⟨Z1800,Z5992,Z1800,Z1800⟩,⟨(R u48 Z2462 48),(R Z6973 u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R Z272 u5 5),Z3813,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u82 Z1133 82),Z5217,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1951,(R Z6189 u89 89),Z1951,Z1951⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7187 u61 61) u125 125),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z459,Z4817,Z459,Z459⟩,⟨Z1368,Z5375,Z1368,Z1368⟩,⟨(R u112 Z2067 112),(R (R (R Z6492 u61 61) u85 85) u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 (R Z2998 u114 114) 122),(R (R Z7369 u61 61) u125 125),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨Z621,Z4975,Z621,Z621⟩,⟨(R u32 Z1577 32),Z5683,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2279 112),(R Z6782 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3335,(R Z7644 u85 85),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5092,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1846,Z6043,Z1846,Z1846⟩,⟨(R u112 Z2481 112),Z7043,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z309,Z3858,Z309,Z309⟩,⟨Z1173,Z5260,Z1173,Z1173⟩,⟨Z1972,Z6271,Z1972,Z1972⟩,⟨Z2796,(R (R Z7226 u61 61) u125 125),Z2796,Z2796⟩⟩,⟨⟨Z495,Z4910,Z495,Z495⟩,⟨(R u32 Z1431 32),Z5459,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2154,(R (R Z6568 u61 61) u125 125),Z2154,Z2154⟩,⟨(R (R Z3075 u58 58) u59 59),(R Z7439 u89 89),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z654,Z4996,Z654,Z654⟩,⟨Z1624,Z5733,Z1624,Z1624⟩,⟨(R u105 Z2339 105),(R Z6830 u89 89),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3393,(R Z7688 u89 89),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3663,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R Z985 u81 81),Z5138,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1869,Z6084,Z1869,Z1869⟩,⟨(R u123 (R u113 Z2616 113) 123),(R Z7109 u85 85),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z345,Z3880,Z345,Z345⟩,⟨(R u32 Z1215 32),Z5284,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2004,Z6328,Z2004,Z2004⟩,⟨Z2831,Z7248,Z2831,Z2831⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4932,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1489 u61 61),Z5540,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2180,(R (R Z6628 u61 61) u125 125),Z2180,Z2180⟩,⟨(R (R Z3233 u59 59) u61 61),(R Z7568 u85 85),(R (R Z3233 u59 59) u61 61),(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨Z693,Z5014,Z693,Z693⟩,⟨(R u96 Z1649 96),Z5792,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2378 112),(R (R Z6862 u61 61) u125 125),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3439,(R (R (R Z7722 u61 61) u89 89) u125 125),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3733,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u82 Z1029 82),Z5185,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z1919 u97 97),Z6138,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z2675 u114 114),Z7139,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z378,Z4767,Z378,Z378⟩,⟨(R u57 Z1261 57),Z5340,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨Z2026,Z6436,Z2026,Z2026⟩,⟨Z2873,(R (R Z7289 u61 61) u125 125),Z2873,Z2873⟩⟩,⟨⟨Z563,Z4948,Z563,Z563⟩,⟨(R u32 Z1534 32),Z5585,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u123 (R u105 Z2231 105) 123),(R Z6737 u89 89),(R u123 (R u105 Z2231 105) 123),(R u123 (R u105 Z2231 105) 123)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7596 u61 61) u125 125),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z737,Z5036,Z737,Z737⟩,⟨Z1749,Z5883,Z1749,Z1749⟩,⟨(R u48 Z2410 48),Z6919,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3501,(R (R Z7775 u61 61) u125 125),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3542,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z777,Z5071,Z777,Z777⟩,⟨(R Z1813 u97 97),Z6006,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u48 Z2467 48),(R Z6984 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z282,Z3821,Z282,Z282⟩,⟨(R u82 Z1140 82),Z5227,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1956,Z6194,Z1956,Z1956⟩,⟨Z2770,Z7192,Z2770,Z2770⟩⟩,⟨⟨Z473,Z4848,Z473,Z473⟩,⟨(R u123 Z1395 123),Z5381,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u112 Z2074 112),(R Z6518 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u123 Z3033 123),(R (R Z7391 u61 61) u125 125),(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4979,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),Z5701,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2286 112),(R (R Z6792 u61 61) u125 125),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3351,(R Z7652 u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5104,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1852,(R Z6054 u85 85),Z1852,Z1852⟩,⟨(R u112 Z2485 112),Z7049,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3862,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1192,Z5264,Z1192,Z1192⟩,⟨Z1978,Z6280,Z1978,Z1978⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7230 u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z504,Z4916,Z504,Z504⟩,⟨(R u96 Z1445 96),Z5480,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2161 u41 41) u58 58),Z6580,(R (R Z2161 u41 41) u58 58),(R (R Z2161 u41 41) u58 58)⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7455,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨Z667,Z5000,Z667,Z667⟩,⟨(R u32 Z1632 32),Z5746,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2350 48),(R Z6835 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3399,(R Z7693 u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z175,Z3670,Z175,Z175⟩,⟨Z997,Z5144,Z997,Z997⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6100 u61 61) u125 125),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2646,(R Z7118 u89 89),Z2646,Z2646⟩⟩,⟨⟨Z350,Z3885,Z350,Z350⟩,⟨(R u32 Z1221 32),Z5293,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2010,(R (R Z6348 u61 61) u125 125),Z2010,Z2010⟩,⟨Z2835,Z7253,Z2835,Z2835⟩⟩,⟨⟨Z541,Z4936,Z541,Z541⟩,⟨(R (R Z1516 u85 85) u125 125),Z5548,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨Z2207,(R (R Z6672 u61 61) u125 125),Z2207,Z2207⟩,⟨(R u123 Z3254 123),(R (R (R Z7577 u61 61) u85 85) u125 125),(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩,⟨⟨Z702,Z5018,Z702,Z702⟩,⟨(R u96 Z1653 96),Z5813,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2388 112),(R Z6890 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3447,Z7737,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3758,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1044,Z5195,Z1044,Z1044⟩,⟨Z1924,Z6150,Z1924,Z1924⟩,⟨(R Z2680 u114 114),(R (R Z7151 u61 61) u125 125),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z383,Z4773,Z383,Z383⟩,⟨Z1310,Z5346,Z1310,Z1310⟩,⟨(R u48 Z2032 48),(R (R Z6451 u85 85) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2891,(R (R Z7331 u61 61) u125 125),Z2891,Z2891⟩⟩,⟨⟨Z569,Z4952,Z569,Z569⟩,⟨(R u96 Z1548 96),Z5610,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2243 48),(R (R Z6747 u61 61) u125 125),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3319,(R (R Z7622 u61 61) u125 125),Z3319,Z3319⟩⟩,⟨⟨Z741,Z5053,Z741,Z741⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z5951 u61 61) u125 125),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2430 112),(R Z6935 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3509,(R (R Z7790 u61 61) u125 125),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3564,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5077,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,(R (R Z6026 u61 61) u125 125),Z1818,Z1818⟩,⟨(R u112 Z2473 112),(R (R (R Z6991 u61 61) u89 89) u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z293,Z3827,Z293,Z293⟩,⟨Z1159,Z5237,Z1159,Z1159⟩,⟨Z1960,Z6212,Z1960,Z1960⟩,⟨Z2780,Z7197,Z2780,Z2780⟩⟩,⟨⟨(R Z480 u9 9),Z4868,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1407 u89 89),Z5420,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u105 Z2116 105),Z6536,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨(R u123 Z3045 123),(R (R Z7422 u61 61) u125 125),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z645,Z4985,Z645,Z645⟩,⟨(R u96 Z1601 96),Z5710,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z2316 u41 41) u61 61),(R (R Z6817 u61 61) u125 125),(R (R Z2316 u41 41) u61 61),(R (R Z2316 u41 41) u61 61)⟩,⟨Z3372,(R (R (R Z7659 u61 61) u85 85) u125 125),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z153,Z3641,Z153,Z153⟩,⟨Z968,Z5111,Z968,Z968⟩,⟨Z1857,(R Z6060 u89 89),Z1857,Z1857⟩,⟨(R u113 Z2602 113),Z7076,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z332,Z3868,Z332,Z332⟩,⟨(R Z1196 u85 85),Z5268,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1990,(R (R Z6292 u61 61) u125 125),Z1990,Z1990⟩,⟨Z2820,(R (R (R Z7237 u61 61) u85 85) u125 125),Z2820,Z2820⟩⟩,⟨⟨(R Z510 u66 66),Z4924,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1452 96),Z5508,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 Z2167 105),(R (R Z6600 u61 61) u125 125),(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R (R Z3179 u58 58) u61 61),Z7462,(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨Z671,Z5004,Z671,Z671⟩,⟨(R u32 Z1638 32),Z5759,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2360 48),Z6842,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3424,(R Z7701 u89 89),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z185,Z3677,Z185,Z185⟩,⟨(R u82 Z1017 82),Z5152,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1899,Z6110,Z1899,Z1899⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7123 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z354,Z4743,Z354,Z354⟩,⟨(R u96 Z1236 96),Z5305,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2018,Z6411,Z2018,Z2018⟩,⟨Z2840,Z7261,Z2840,Z2840⟩⟩,⟨⟨Z545,Z4940,Z545,Z545⟩,⟨(R u32 Z1520 32),Z5562,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u105 Z2217 105),(R (R Z6698 u61 61) u125 125),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R Z3261 u125 125),(R Z7582 u89 89),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z706,Z5028,Z706,Z706⟩,⟨(R u96 Z1657 96),Z5834,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2402 48),Z6904,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3455,(R (R Z7747 u61 61) u125 125),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z260,Z3762,Z260,Z260⟩,⟨Z1095,Z5199,Z1095,Z1095⟩,⟨Z1931,(R (R Z6166 u61 61) u125 125),Z1931,Z1931⟩,⟨(R (R Z2731 u85 85) u125 125),(R (R Z7166 u61 61) u125 125),(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩⟩,⟨⟨Z404,Z4779,Z404,Z404⟩,⟨(R u82 Z1347 82),Z5356,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u48 Z2045 48),(R Z6460 u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u122 Z2985 122),(R Z7344 u89 89),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z591,Z4967,Z591,Z591⟩,⟨(R u96 Z1559 96),Z5649,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2255 48),(R Z6752 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3323,(R (R Z7633 u85 85) u89 89),Z3323,Z3323⟩⟩,⟨⟨Z745,Z5059,Z745,Z745⟩,⟨(R (R Z1786 u33 33) u51 51),Z5960,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2434 112),(R Z6959 u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3519,(R (R Z7811 u61 61) u125 125),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3595,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5083,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1828,Z6036,Z1828,Z1828⟩,⟨(R u112 Z2477 112),(R (R Z7026 u61 61) u125 125),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3831,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1164,Z5253,Z1164,Z1164⟩,⟨Z1968,(R (R Z6232 u61 61) u125 125),Z1968,Z1968⟩,⟨(R Z2785 u114 114),(R Z7216 u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z488,Z4905,Z488,Z488⟩,⟨(R u32 Z1420 32),Z5427,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z6556,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨(R u123 (R Z3049 u121 121) 123),(R (R (R Z7433 u61 61) u85 85) u125 125),(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z650,Z4992,Z650,Z650⟩,⟨(R u96 Z1605 96),Z5720,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2330,(R Z6821 u85 85),Z2330,Z2330⟩,⟨Z3385,(R Z7674 u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z161,Z3647,Z161,Z161⟩,⟨Z979,Z5127,Z979,Z979⟩,⟨Z1865,Z6070,Z1865,Z1865⟩,⟨(R u123 (R u113 Z2612 113) 123),Z7103,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨Z340,Z3876,Z340,Z340⟩,⟨(R Z1200 u85 85),Z5274,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1994,Z6310,Z1994,Z1994⟩,⟨Z2827,(R Z7242 u89 89),Z2827,Z2827⟩⟩,⟨⟨Z519,Z4928,Z519,Z519⟩,⟨Z1466,Z5536,Z1466,Z1466⟩,⟨(R u122 (R u105 Z2172 105) 122),Z6616,(R u122 (R u105 Z2172 105) 122),(R u122 (R u105 Z2172 105) 122)⟩,⟨(R Z3184 u58 58),(R (R Z7478 u61 61) u125 125),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z679,Z5010,Z679,Z679⟩,⟨(R u96 Z1645 96),Z5771,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2364 48),Z6852,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3433,(R Z7708 u89 89),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3715,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1022,Z5173,Z1022,Z1022⟩,⟨Z1906,(R Z6124 u85 85),Z1906,Z1906⟩,⟨Z2671,Z7131,Z2671,Z2671⟩⟩,⟨⟨Z360,Z4757,Z360,Z360⟩,⟨(R u96 Z1244 96),Z5328,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2022,Z6418,Z2022,Z2022⟩,⟨Z2864,(R (R Z7271 u61 61) u125 125),Z2864,Z2864⟩⟩,⟨⟨Z559,Z4944,Z559,Z559⟩,⟨(R u32 Z1530 32),Z5580,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u105 Z2226 105),(R Z6720 u89 89),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7589,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z723,Z5032,Z723,Z723⟩,⟨(R Z1734 u33 33),Z5870,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2406 48),Z6908,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3465,(R (R Z7765 u61 61) u125 125),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z265,Z3794,Z265,Z265⟩,⟨Z1105,Z5208,Z1105,Z1105⟩,⟨Z1943,Z6176,Z1943,Z1943⟩,⟨Z2750,Z7178,Z2750,Z2750⟩⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z4812,(R u105 (R u65 Z441 65) 105),(R u105 (R u65 Z441 65) 105)⟩,⟨(R u122 (R u82 Z1353 82) 122),Z5363,(R u122 (R u82 Z1353 82) 122),(R u122 (R u82 Z1353 82) 122)⟩,⟨(R u112 Z2058 112),(R Z6476 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R Z7349 u89 89),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z614,Z4971,Z614,Z614⟩,⟨(R u32 Z1573 32),Z5666,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2269 112),Z6760,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3327,(R (R Z7638 u85 85) u89 89),Z3327,Z3327⟩⟩,⟨⟨Z749,Z5063,Z749,Z749⟩,⟨Z1796,Z5970,Z1796,Z1796⟩,⟨(R u48 Z2456 48),Z6966,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3525,(R (R Z7845 u61 61) u125 125),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3533,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z773,Z5068,Z773,Z773⟩,⟨Z1801,Z5994,Z1801,Z1801⟩,⟨(R u48 Z2463 48),(R (R (R Z6981 u61 61) u85 85) u125 125),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z276,Z3816,Z276,Z276⟩,⟨(R u82 Z1134 82),Z5223,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1953,(R Z6190 u89 89),Z1953,Z1953⟩,⟨(R (R Z2759 u50 50) u53 53),Z7189,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z470,Z4818,Z470,Z470⟩,⟨Z1372,Z5378,Z1372,Z1372⟩,⟨(R u112 Z2070 112),(R Z6498 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u123 Z3030 123),Z7373,(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨Z622,Z4976,Z622,Z622⟩,⟨(R u32 Z1578 32),Z5686,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2280 112),Z6783,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3337,(R Z7646 u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5097,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1847,Z6044,Z1847,Z1847⟩,⟨(R u112 Z2482 112),Z7044,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z310,Z3859,Z310,Z310⟩,⟨Z1180,Z5261,Z1180,Z1180⟩,⟨Z1974,Z6272,Z1974,Z1974⟩,⟨Z2797,(R (R Z7227 u85 85) u89 89),Z2797,Z2797⟩⟩,⟨⟨Z497,Z4911,Z497,Z497⟩,⟨(R u32 Z1432 32),Z5464,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2157 u41 41) u58 58),Z6570,(R (R Z2157 u41 41) u58 58),(R (R Z2157 u41 41) u58 58)⟩,⟨(R Z3077 u59 59),Z7444,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z659,Z4997,Z659,Z659⟩,⟨(R u32 Z1627 32),Z5743,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2345 u125 125),(R Z6831 u89 89),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3394,(R Z7689 u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z172,Z3665,Z172,Z172⟩,⟨(R Z986 u81 81),Z5139,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1870,Z6086,Z1870,Z1870⟩,⟨(R u113 Z2617 113),(R Z7110 u85 85),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z347,Z3881,Z347,Z347⟩,⟨(R u32 Z1216 32),Z5287,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2006,Z6332,Z2006,Z2006⟩,⟨Z2832,Z7249,Z2832,Z2832⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4933,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5541,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u122 Z2182 122),Z6656,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R (R Z3234 u59 59) u61 61),(R Z7569 u85 85),(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨Z694,Z5015,Z694,Z694⟩,⟨(R u96 Z1650 96),Z5794,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2385 112),(R (R Z6873 u61 61) u125 125),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3443,(R Z7723 u89 89),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3735,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u82 Z1030 82),Z5186,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R Z1920 u97 97),Z6140,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R Z2676 u114 114),(R (R Z7144 u61 61) u125 125),(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z379,Z4768,Z379,Z379⟩,⟨(R u57 Z1267 57),Z5342,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2027,(R (R Z6446 u61 61) u125 125),Z2027,Z2027⟩,⟨Z2887,(R (R Z7306 u61 61) u125 125),Z2887,Z2887⟩⟩,⟨⟨Z564,Z4949,Z564,Z564⟩,⟨(R u32 Z1535 32),Z5586,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u123 Z2232 123),Z6738,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7604 u61 61) u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z738,Z5042,Z738,Z738⟩,⟨(R (R Z1759 u97 97) u114 114),Z5919,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2411 48),Z6924,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3503,Z7783,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3555,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5072,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1814 u97 97),Z6008,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u48 Z2468 48),(R Z6986 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z283,Z3823,Z283,Z283⟩,⟨(R Z1145 u85 85),Z5230,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1957,Z6196,Z1957,Z1957⟩,⟨Z2774,Z7193,Z2774,Z2774⟩⟩,⟨⟨Z475,Z4854,Z475,Z475⟩,⟨(R u123 Z1404 123),Z5389,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u112 Z2076 112),(R (R (R Z6530 u61 61) u89 89) u125 125),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u123 Z3034 123),(R (R Z7394 u61 61) u125 125),(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4981,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1582 32),Z5704,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2287 112),(R Z6807 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3352,(R Z7654 u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z139,Z3632,Z139,Z139⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5106,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1853,(R Z6056 u85 85),Z1853,Z1853⟩,⟨(R u112 Z2487 112),(R (R Z7052 u61 61) u125 125),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3863,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1193,Z5265,Z1193,Z1193⟩,⟨Z1981,(R (R Z6289 u61 61) u125 125),Z1981,Z1981⟩,⟨Z2815,(R Z7232 u85 85),Z2815,Z2815⟩⟩,⟨⟨(R Z506 u66 66),Z4921,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1446 96),Z5484,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2162 u58 58),Z6586,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u123 (R u122 Z3082 122) 123),Z7456,(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z668,Z5001,Z668,Z668⟩,⟨(R u32 Z1633 32),Z5749,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2351 48),(R (R (R Z6838 u61 61) u89 89) u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3412,(R (R (R Z7696 u61 61) u89 89) u125 125),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z176,Z3671,Z176,Z176⟩,⟨Z999,Z5145,Z999,Z999⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6102,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2647,(R Z7119 u89 89),Z2647,Z2647⟩⟩,⟨⟨Z351,Z3886,Z351,Z351⟩,⟨(R u96 Z1229 96),Z5298,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2014,(R Z6402 u85 85),Z2014,Z2014⟩,⟨Z2836,(R (R Z7256 u61 61) u125 125),Z2836,Z2836⟩⟩,⟨⟨Z542,Z4937,Z542,Z542⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5550,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R (R Z2210 u41 41) u59 59),Z6676,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨(R u123 Z3255 123),(R Z7578 u89 89),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z703,Z5019,Z703,Z703⟩,⟨(R u96 Z1654 96),Z5815,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2389 112),Z6893,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3451,(R (R Z7740 u61 61) u125 125),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3759,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5196,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1925,Z6152,Z1925,Z1925⟩,⟨(R u113 Z2708 113),Z7158,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z391,Z4774,Z391,Z391⟩,⟨Z1313,Z5347,Z1313,Z1313⟩,⟨(R u48 Z2038 48),(R (R Z6452 u85 85) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2892,(R (R Z7332 u85 85) u89 89),Z2892,Z2892⟩⟩,⟨⟨Z586,Z4956,Z586,Z586⟩,⟨(R u96 Z1556 96),Z5611,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2248 48),Z6748,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3320,Z7623,Z3320,Z3320⟩⟩,⟨⟨Z742,Z5055,Z742,Z742⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5954,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2431 112),Z6936,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3510,(R (R Z7793 u61 61) u125 125),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3566,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5078,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1821,Z6030,Z1821,Z1821⟩,⟨(R u112 Z2474 112),(R (R Z7000 u61 61) u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z294 u66 66),Z3828,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1160,Z5242,Z1160,Z1160⟩,⟨Z1963,Z6216,Z1963,Z1963⟩,⟨(R Z2781 u114 114),Z7198,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R Z481 u9 9),Z4875,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1413,Z5422,Z1413,Z1413⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z6546,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R u123 (R Z3046 u121 121) 123),(R (R Z7423 u85 85) u89 89),(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨Z646,Z4986,Z646,Z646⟩,⟨(R u96 Z1602 96),Z5711,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R Z2318 u41 41) u61 61),(R (R Z6818 u85 85) u89 89),(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,⟨Z3375,(R Z7661 u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z154,Z3642,Z154,Z154⟩,⟨Z969,Z5114,Z969,Z969⟩,⟨Z1858,Z6062,Z1858,Z1858⟩,⟨(R u123 (R u113 Z2603 113) 123),(R (R Z7081 u61 61) u125 125),(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨Z333,Z3873,Z333,Z333⟩,⟨(R Z1197 u85 85),Z5269,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1991,Z6298,Z1991,Z1991⟩,⟨Z2821,(R Z7238 u89 89),Z2821,Z2821⟩⟩,⟨⟨(R Z511 u66 66),Z4925,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1456 96),Z5524,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u122 (R u105 Z2168 105) 122),Z6608,(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,⟨(R (R Z3180 u58 58) u61 61),Z7464,(R (R Z3180 u58 58) u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨Z676,Z5006,Z676,Z676⟩,⟨(R u32 Z1642 32),Z5760,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2361 48),Z6843,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3425,(R (R (R Z7704 u61 61) u89 89) u125 125),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z186,Z3684,Z186,Z186⟩,⟨(R u82 Z1018 82),Z5160,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1900,Z6118,Z1900,Z1900⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7124 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z356,Z4745,Z356,Z356⟩,⟨(R u96 Z1238 96),Z5306,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2019,Z6412,Z2019,Z2019⟩,⟨Z2841,(R (R Z7264 u61 61) u125 125),Z2841,Z2841⟩⟩,⟨⟨Z546,Z4941,Z546,Z546⟩,⟨(R u32 Z1521 32),Z5563,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u123 (R u105 Z2218 105) 123),(R (R Z6700 u61 61) u125 125),(R u123 (R u105 Z2218 105) 123),(R u123 (R u105 Z2218 105) 123)⟩,⟨Z3264,(R Z7583 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z715,Z5029,Z715,Z715⟩,⟨(R u96 Z1658 96),Z5849,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),(R Z6905 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3456,(R (R Z7758 u61 61) u125 125),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z261,Z3763,Z261,Z261⟩,⟨Z1098,Z5201,Z1098,Z1098⟩,⟨Z1934,(R (R Z6168 u61 61) u125 125),Z1934,Z1934⟩,⟨Z2734,(R (R Z7169 u61 61) u125 125),Z2734,Z2734⟩⟩,⟨⟨Z405,Z4799,Z405,Z405⟩,⟨(R u122 (R u82 Z1348 82) 122),Z5357,(R u122 (R u82 Z1348 82) 122),(R u122 (R u82 Z1348 82) 122)⟩,⟨(R u48 Z2047 48),(R Z6462 u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 Z2988 122),(R Z7345 u89 89),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z593,Z4968,Z593,Z593⟩,⟨(R u96 Z1560 96),Z5658,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2259 48),(R Z6753 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3324,(R (R Z7634 u85 85) u89 89),Z3324,Z3324⟩⟩,⟨⟨Z746,Z5060,Z746,Z746⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5962,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2435 112),(R Z6960 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3521,(R (R Z7814 u61 61) u125 125),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3613,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z920 82),Z5085,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1832,Z6038,Z1832,Z1832⟩,⟨(R u112 Z2478 112),(R (R Z7030 u61 61) u125 125),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3833,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1167,Z5257,Z1167,Z1167⟩,⟨Z1969,Z6244,Z1969,Z1969⟩,⟨(R Z2786 u114 114),Z7217,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z489,Z4907,Z489,Z489⟩,⟨(R u32 Z1425 32),Z5429,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R Z6565 u61 61) u125 125),(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨(R u123 Z3050 123),(R Z7434 u89 89),(R u123 Z3050 123),(R u123 Z3050 123)⟩⟩,⟨⟨Z651,Z4993,Z651,Z651⟩,⟨(R u96 Z1606 96),Z5724,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u105 Z2332 105),(R Z6823 u85 85),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3388,(R (R (R Z7677 u61 61) u85 85) u125 125),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3649,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z980,Z5132,Z980,Z980⟩,⟨Z1866,Z6072,Z1866,Z1866⟩,⟨(R u113 Z2613 113),(R (R Z7106 u61 61) u125 125),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z341,Z3877,Z341,Z341⟩,⟨(R u32 Z1203 32),Z5275,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1996,Z6311,Z1996,Z1996⟩,⟨Z2828,(R Z7243 u89 89),Z2828,Z2828⟩⟩,⟨⟨Z522,Z4929,Z522,Z522⟩,⟨Z1477,Z5537,Z1477,Z1477⟩,⟨(R u122 Z2176 122),(R (R Z6625 u61 61) u125 125),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 Z3201 122),(R (R Z7482 u61 61) u125 125),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨Z680,Z5011,Z680,Z680⟩,⟨(R u96 Z1646 96),Z5785,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2375 112),(R (R Z6855 u61 61) u125 125),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3434,(R (R (R Z7711 u61 61) u89 89) u125 125),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3716,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1024,Z5178,Z1024,Z1024⟩,⟨Z1911,(R Z6126 u89 89),Z1911,Z1911⟩,⟨Z2672,Z7133,Z2672,Z2672⟩⟩,⟨⟨Z365,Z4758,Z365,Z365⟩,⟨(R u96 Z1245 96),Z5330,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2023,Z6428,Z2023,Z2023⟩,⟨Z2865,Z7279,Z2865,Z2865⟩⟩,⟨⟨Z560,Z4945,Z560,Z560⟩,⟨(R u32 Z1531 32),Z5581,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u123 (R u105 Z2227 105) 123),Z6721,(R u123 (R u105 Z2227 105) 123),(R u123 (R u105 Z2227 105) 123)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7591,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z724,Z5033,Z724,Z724⟩,⟨(R (R Z1735 u33 33) u50 50),Z5871,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2407 48),Z6909,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3467,Z7770,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z267,Z3799,Z267,Z267⟩,⟨(R Z1116 u18 18),Z5211,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨Z1946,Z6182,Z1946,Z1946⟩,⟨Z2754,Z7179,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z443 65),Z4814,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1360,Z5366,Z1360,Z1360⟩,⟨(R u112 Z2061 112),(R Z6478 u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R (R (R Z7352 u61 61) u89 89) u125 125),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z616,Z4972,Z616,Z616⟩,⟨(R u32 Z1574 32),Z5667,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2273 112),(R (R Z6763 u61 61) u125 125),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3328,(R (R Z7639 u85 85) u89 89),Z3328,Z3328⟩⟩,⟨⟨Z761,Z5064,Z761,Z761⟩,⟨Z1797,(R Z5985 u89 89),Z1797,Z1797⟩,⟨(R u48 Z2457 48),Z6967,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z774,Z5069,Z774,Z774⟩,⟨Z1809,Z5996,Z1809,Z1809⟩,⟨(R u48 Z2465 48),(R Z6982 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z277,Z3817,Z277,Z277⟩,⟨(R u82 Z1138 82),Z5224,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1954,(R Z6191 u89 89),Z1954,Z1954⟩,⟨Z2763,(R Z7190 u85 85),Z2763,Z2763⟩⟩,⟨⟨Z471,Z4822,Z471,Z471⟩,⟨Z1374,Z5379,Z1374,Z1374⟩,⟨(R u112 Z2071 112),(R Z6502 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u123 Z3031 123),(R (R Z7376 u61 61) u125 125),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z628,Z4977,Z628,Z628⟩,⟨(R u32 Z1579 32),Z5692,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2281 112),Z6784,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3339,(R Z7648 u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z936,Z5100,Z936,Z936⟩,⟨Z1848,Z6050,Z1848,Z1848⟩,⟨(R u112 Z2483 112),Z7045,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z320,Z3860,Z320,Z320⟩,⟨Z1181,Z5262,Z1181,Z1181⟩,⟨Z1976,Z6276,Z1976,Z1976⟩,⟨Z2807,(R Z7228 u85 85),Z2807,Z2807⟩⟩,⟨⟨Z498,Z4913,Z498,Z498⟩,⟨(R u96 Z1440 96),Z5473,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2158 u41 41),Z6572,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨(R Z3078 u58 58),(R (R Z7452 u61 61) u125 125),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z665,Z4998,Z665,Z665⟩,⟨(R u32 Z1628 32),Z5744,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2348,(R Z6833 u89 89),Z2348,Z2348⟩,⟨Z3395,(R Z7691 u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z173,Z3666,Z173,Z173⟩,⟨(R Z988 u81 81),Z5141,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1871,Z6088,Z1871,Z1871⟩,⟨Z2628,(R Z7112 u85 85),Z2628,Z2628⟩⟩,⟨⟨Z348,Z3882,Z348,Z348⟩,⟨(R u32 Z1218 32),Z5288,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2007,Z6334,Z2007,Z2007⟩,⟨Z2833,Z7251,Z2833,Z2833⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4934,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5543,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨Z2189,Z6660,Z2189,Z2189⟩,⟨(R Z3235 u61 61),(R Z7570 u85 85),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z695,Z5016,Z695,Z695⟩,⟨(R u96 Z1651 96),Z5807,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2386 112),(R (R Z6877 u61 61) u125 125),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3445,(R (R (R Z7726 u61 61) u89 89) u125 125),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3739,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u82 Z1031 82),Z5189,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R Z1922 u97 97),Z6146,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z2677 u114 114),Z7146,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z380,Z4769,Z380,Z380⟩,⟨(R (R Z1275 u9 9) u17 17),Z5344,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2028,(R (R Z6448 u61 61) u125 125),Z2028,Z2028⟩,⟨Z2888,Z7322,Z2888,Z2888⟩⟩,⟨⟨Z567,Z4950,Z567,Z567⟩,⟨(R u96 Z1546 96),Z5597,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u123 Z2235 123),Z6739,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3317,(R (R Z7611 u61 61) u125 125),Z3317,Z3317⟩⟩,⟨⟨Z739,Z5044,Z739,Z739⟩,⟨(R (R Z1760 u66 66) u97 97),Z5930,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2428 112),(R (R Z6931 u61 61) u125 125),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3505,(R (R Z7786 u61 61) u125 125),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3559,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5074,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1815 u97 97),Z6012,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u48 Z2471 48),(R Z6987 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z287,Z3824,Z287,Z287⟩,⟨Z1148,Z5231,Z1148,Z1148⟩,⟨Z1958,Z6198,Z1958,Z1958⟩,⟨Z2775,Z7194,Z2775,Z2775⟩⟩,⟨⟨Z476,Z4859,Z476,Z476⟩,⟨(R u123 Z1405 123),Z5414,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u105 Z2110 105),(R (R (R Z6532 u61 61) u89 89) u125 125),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R u123 Z3035 123),(R Z7412 u89 89),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4982,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),Z5706,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2295,Z6808,Z2295,Z2295⟩,⟨Z3357,(R Z7655 u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z141,Z141⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5107,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1854,(R Z6058 u89 89),Z1854,Z1854⟩,⟨(R u113 Z2511 113),(R (R Z7067 u61 61) u125 125),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z330,Z3864,Z330,Z330⟩,⟨Z1194,Z5266,Z1194,Z1194⟩,⟨Z1988,(R (R Z6290 u61 61) u125 125),Z1988,Z1988⟩,⟨Z2816,(R Z7233 u85 85),Z2816,Z2816⟩⟩,⟨⟨(R Z507 u66 66),Z4922,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1450 96),Z5487,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2164 105),Z6588,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R u122 Z3092 122),Z7457,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z669,Z5002,Z669,Z669⟩,⟨(R u32 Z1635 32),Z5753,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2352 48),Z6839,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3417,(R Z7697 u89 89),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z177,Z3672,Z177,Z177⟩,⟨(R Z1015 u18 18),Z5146,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6106,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2648,(R Z7120 u89 89),Z2648,Z2648⟩⟩,⟨⟨Z352,Z4734,Z352,Z352⟩,⟨(R u96 Z1232 96),Z5303,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2015,(R Z6404 u85 85),Z2015,Z2015⟩,⟨Z2837,Z7259,Z2837,Z2837⟩⟩,⟨⟨Z543,Z4938,Z543,Z543⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5558,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R (R Z2212 u41 41) u59 59),(R (R Z6686 u61 61) u125 125),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨(R u123 Z3256 123),(R Z7579 u89 89),(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩,⟨⟨Z704,Z5020,Z704,Z704⟩,⟨(R u96 Z1655 96),Z5816,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2390 112),(R (R Z6900 u61 61) u125 125),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3452,Z7742,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z247,Z3760,Z247,Z247⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5197,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1929,Z6154,Z1929,Z1929⟩,⟨(R u113 Z2713 113),Z7159,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z400,Z4775,Z400,Z400⟩,⟨(R Z1328 u18 18),Z5349,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u48 Z2039 48),(R Z6456 u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R (R (R u57 (R Z2916 u41 41) 57) u58 58) u59 59) u61 61),(R Z7335 u85 85),(R (R (R (R u57 (R Z2916 u41 41) 57) u58 58) u59 59) u61 61),(R (R (R (R u57 (R Z2916 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨Z588,Z4958,Z588,Z588⟩,⟨(R u96 Z1557 96),Z5612,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2249 48),Z6749,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3321,(R (R Z7626 u61 61) u125 125),Z3321,Z3321⟩⟩,⟨⟨Z743,Z5057,Z743,Z743⟩,⟨Z1765,Z5956,Z1765,Z1765⟩,⟨(R u112 Z2432 112),Z6937,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3512,Z7804,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3589,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5080,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1822,Z6034,Z1822,Z1822⟩,⟨(R u112 Z2475 112),(R (R Z7008 u61 61) u125 125),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z295 u66 66),Z3829,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1161,Z5247,Z1161,Z1161⟩,⟨Z1966,Z6218,Z1966,Z1966⟩,⟨(R Z2782 u114 114),(R (R Z7201 u61 61) u125 125),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R Z483 u9 9),Z4900,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1414 32),Z5423,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u105 (R Z2131 u97 97) 105),Z6548,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨(R u123 (R Z3047 u121 121) 123),(R Z7425 u85 85),(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨Z647,Z4988,Z647,Z647⟩,⟨(R u96 Z1603 96),Z5712,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u105 Z2326 105),(R Z6819 u85 85),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3378,(R (R (R Z7666 u61 61) u85 85) u125 125),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z158,Z3644,Z158,Z158⟩,⟨Z970,Z5116,Z970,Z970⟩,⟨Z1859,Z6064,Z1859,Z1859⟩,⟨(R u113 Z2604 113),Z7097,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z334,Z3874,Z334,Z334⟩,⟨(R Z1198 u85 85),Z5270,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1992,(R Z6302 u85 85),Z1992,Z1992⟩,⟨Z2822,(R Z7239 u89 89),Z2822,Z2822⟩⟩,⟨⟨Z512,Z4926,Z512,Z512⟩,⟨(R u96 Z1457 96),Z5528,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u122 (R u105 Z2170 105) 122),Z6612,(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,⟨(R (R Z3181 u58 58) u61 61),(R (R Z7467 u61 61) u125 125),(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨Z677,Z5007,Z677,Z677⟩,⟨(R u96 Z1643 96),Z5764,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2362 48),Z6844,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3427,(R Z7706 u89 89),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z187,Z3708,Z187,Z187⟩,⟨(R u82 Z1019 82),Z5164,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1901,Z6120,Z1901,Z1901⟩,⟨Z2662,(R (R (R Z7127 u61 61) u89 89) u125 125),Z2662,Z2662⟩⟩,⟨⟨Z357,Z4751,Z357,Z357⟩,⟨(R u96 Z1241 96),Z5309,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2020,Z6414,Z2020,Z2020⟩,⟨Z2853,Z7266,Z2853,Z2853⟩⟩,⟨⟨Z547,Z4942,Z547,Z547⟩,⟨(R u32 Z1522 32),Z5564,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u123 Z2223 123),Z6714,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7584 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z720,Z5030,Z720,Z720⟩,⟨Z1712,Z5859,Z1712,Z1712⟩,⟨(R u48 Z2404 48),(R Z6906 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3460,Z7759,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z262,Z3764,Z262,Z262⟩,⟨Z1103,Z5203,Z1103,Z1103⟩,⟨Z1937,Z6174,Z1937,Z1937⟩,⟨Z2748,Z7175,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z434 65),Z4803,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u82 Z1350 82),Z5358,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u48 Z2048 48),(R Z6464 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 Z2991 122),(R Z7347 u89 89),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z612,Z4969,Z612,Z612⟩,⟨(R u96 Z1561 96),Z5664,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2260 48),Z6754,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3325,(R (R Z7635 u85 85) u89 89),Z3325,Z3325⟩⟩,⟨⟨Z747,Z5061,Z747,Z747⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5964,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2436 112),Z6961,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3522,(R (R Z7836 u61 61) u125 125),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3614,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5087,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1834,Z6040,Z1834,Z1834⟩,⟨(R u112 Z2479 112),(R (R Z7033 u61 61) u125 125),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z300,Z3837,Z300,Z300⟩,⟨Z1168,Z5258,Z1168,Z1168⟩,⟨Z1970,(R Z6246 u85 85),Z1970,Z1970⟩,⟨Z2787,Z7219,Z2787,Z2787⟩⟩,⟨⟨Z491,Z4908,Z491,Z491⟩,⟨(R u32 Z1426 32),Z5453,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2136,(R (R Z6566 u61 61) u125 125),Z2136,Z2136⟩,⟨(R u123 (R Z3051 u121 121) 123),(R Z7436 u89 89),(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨Z652,Z4994,Z652,Z652⟩,⟨(R u96 Z1607 96),Z5727,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u105 Z2334 105),(R (R (R Z6828 u61 61) u85 85) u125 125),(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3390,(R (R (R Z7681 u61 61) u85 85) u125 125),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3651,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R Z983 u81 81),Z5133,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1867,Z6078,Z1867,Z1867⟩,⟨(R u113 Z2614 113),(R (R Z7107 u85 85) u89 89),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z343,Z3878,Z343,Z343⟩,⟨(R u32 Z1209 32),Z5277,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1997,Z6312,Z1997,Z1997⟩,⟨Z2829,(R Z7244 u89 89),Z2829,Z2829⟩⟩,⟨⟨Z531,Z4930,Z531,Z531⟩,⟨Z1480,Z5538,Z1480,Z1480⟩,⟨(R u122 Z2178 122),(R (R Z6626 u61 61) u125 125),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R Z3208 u125 125),(R (R Z7485 u61 61) u125 125),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z681,Z5012,Z681,Z681⟩,⟨(R u96 Z1647 96),Z5787,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2376 112),Z6857,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3436,(R Z7718 u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3719,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u82 Z1027 82),Z5183,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1912,Z6134,Z1912,Z1912⟩,⟨Z2673,(R (R Z7136 u61 61) u125 125),Z2673,Z2673⟩⟩,⟨⟨Z374,Z4760,Z374,Z374⟩,⟨(R u96 Z1247 96),Z5336,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2024,Z6432,Z2024,Z2024⟩,⟨Z2866,(R (R Z7282 u61 61) u125 125),Z2866,Z2866⟩⟩,⟨⟨Z561,Z4946,Z561,Z561⟩,⟨(R u32 Z1532 32),Z5582,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u123 (R u105 Z2229 105) 123),(R (R Z6730 u61 61) u125 125),(R u123 (R u105 Z2229 105) 123),(R u123 (R u105 Z2229 105) 123)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7592,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z735,Z5034,Z735,Z735⟩,⟨(R (R Z1736 u33 33) u50 50),Z5875,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),Z6913,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3498,Z7771,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3800,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1119,Z5212,Z1119,Z1119⟩,⟨Z1948,(R Z6186 u85 85),Z1948,Z1948⟩,⟨(R (R Z2755 u50 50) u53 53),Z7180,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4815,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨Z1362,Z5367,Z1362,Z1362⟩,⟨(R u112 Z2064 112),(R Z6480 u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),Z7353,(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z617,Z4973,Z617,Z617⟩,⟨(R u32 Z1575 32),Z5671,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2274 112),Z6769,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3331,(R (R (R (R Z7642 u61 61) u85 85) u89 89) u125 125),Z3331,Z3331⟩⟩,⟨⟨Z764,Z5065,Z764,Z764⟩,⟨Z1798,(R Z5987 u89 89),Z1798,Z1798⟩,⟨(R u48 Z2458 48),(R (R Z6970 u61 61) u125 125),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3538,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z775,Z5070,Z775,Z775⟩,⟨(R Z1812 u97 97),Z5998,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2466 48),(R Z6983 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z281,Z3820,Z281,Z281⟩,⟨(R u82 Z1139 82),Z5225,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1955,(R Z6192 u89 89),Z1955,Z1955⟩,⟨Z2764,(R Z7191 u89 89),Z2764,Z2764⟩⟩,⟨⟨Z472,Z4843,Z472,Z472⟩,⟨Z1377,Z5380,Z1377,Z1377⟩,⟨(R u112 Z2073 112),(R Z6504 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u123 Z3032 123),(R (R Z7387 u61 61) u125 125),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z634,Z4978,Z634,Z634⟩,⟨(R u32 Z1580 32),Z5697,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2285 112),Z6787,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3341,(R (R (R Z7651 u61 61) u85 85) u125 125),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z5101,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1850,Z6052,Z1850,Z1850⟩,⟨(R u112 Z2484 112),Z7047,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3861,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1191,Z5263,Z1191,Z1191⟩,⟨Z1977,Z6278,Z1977,Z1977⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7229 u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z501,Z4915,Z501,Z501⟩,⟨(R u96 Z1444 96),Z5476,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2159 u41 41) u58 58),Z6578,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R u123 (R u122 Z3080 122) 123),Z7453,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨Z666,Z4999,Z666,Z666⟩,⟨(R u32 Z1629 32),Z5745,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2349 48),(R Z6834 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3397,(R Z7692 u89 89),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z174,Z3668,Z174,Z174⟩,⟨Z989,Z5143,Z989,Z989⟩,⟨Z1873,(R (R Z6098 u61 61) u125 125),Z1873,Z1873⟩,⟨Z2645,(R (R (R Z7117 u61 61) u85 85) u125 125),Z2645,Z2645⟩⟩,⟨⟨Z349,Z3883,Z349,Z349⟩,⟨(R u32 Z1219 32),Z5291,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2009,(R (R Z6346 u61 61) u125 125),Z2009,Z2009⟩,⟨Z2834,Z7252,Z2834,Z2834⟩⟩,⟨⟨Z539,Z4935,Z539,Z539⟩,⟨(R (R Z1515 u89 89) u125 125),Z5547,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨Z2198,(R (R Z6670 u61 61) u125 125),Z2198,Z2198⟩,⟨(R Z3236 u59 59),(R Z7572 u85 85),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z697,Z5017,Z697,Z697⟩,⟨(R u96 Z1652 96),Z5810,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2387 112),(R (R Z6880 u61 61) u125 125),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3446,(R (R (R Z7729 u61 61) u89 89) u125 125),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3756,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1040,Z5193,Z1040,Z1040⟩,⟨(R Z1923 u97 97),Z6148,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2678 u114 114),Z7147,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z382,Z4772,Z382,Z382⟩,⟨Z1307,Z5345,Z1307,Z1307⟩,⟨Z2029,(R (R Z6450 u85 85) u89 89),Z2029,Z2029⟩,⟨Z2890,Z7328,Z2890,Z2890⟩⟩,⟨⟨Z568,Z4951,Z568,Z568⟩,⟨(R u96 Z1547 96),Z5603,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2242,Z6742,Z2242,Z2242⟩,⟨Z3318,Z7618,Z3318,Z3318⟩⟩,⟨⟨Z740,Z5046,Z740,Z740⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5934,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2429 112),Z6933,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3506,Z7787,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3560,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5075,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1817 u97 97),Z6016,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2472 112),(R Z6988 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z289,Z3825,Z289,Z289⟩,⟨Z1149,Z5236,Z1149,Z1149⟩,⟨Z1959,Z6202,Z1959,Z1959⟩,⟨Z2776,Z7196,Z2776,Z2776⟩⟩,⟨⟨Z477,Z4860,Z477,Z477⟩,⟨(R u123 Z1406 123),Z5416,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u105 Z2113 105),Z6534,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R u123 Z3044 123),Z7413,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4983,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),Z5707,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2304,Z6813,Z2304,Z2304⟩,⟨Z3359,(R Z7656 u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z152,Z3635,Z152,Z152⟩,⟨Z967,Z5110,Z967,Z967⟩,⟨Z1856,(R Z6059 u89 89),Z1856,Z1856⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z7072,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩⟩,⟨⟨Z331,Z3866,Z331,Z331⟩,⟨(R Z1195 u85 85),Z5267,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1989,(R (R Z6291 u61 61) u125 125),Z1989,Z1989⟩,⟨Z2819,(R Z7234 u85 85),Z2819,Z2819⟩⟩,⟨⟨(R Z509 u66 66),Z4923,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1451 96),Z5505,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u122 (R u105 Z2165 105) 122),(R (R Z6598 u61 61) u125 125),(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,⟨Z3158,(R (R Z7460 u61 61) u125 125),Z3158,Z3158⟩⟩,⟨⟨Z670,Z5003,Z670,Z670⟩,⟨(R u32 Z1636 32),Z5757,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2359 48),Z6840,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3422,(R Z7699 u89 89),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z184,Z3675,Z184,Z184⟩,⟨(R u82 Z1016 82),Z5147,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6108,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7122 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z353,Z4737,Z353,Z353⟩,⟨(R u96 Z1235 96),Z5304,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2016,Z6409,Z2016,Z2016⟩,⟨Z2838,Z7260,Z2838,Z2838⟩⟩,⟨⟨Z544,Z4939,Z544,Z544⟩,⟨Z1519,Z5561,Z1519,Z1519⟩,⟨(R (R Z2215 u41 41) u59 59),(R (R Z6688 u61 61) u125 125),(R (R Z2215 u41 41) u59 59),(R (R Z2215 u41 41) u59 59)⟩,⟨Z3257,(R Z7580 u89 89),Z3257,Z3257⟩⟩,⟨⟨Z705,Z5021,Z705,Z705⟩,⟨(R u96 Z1656 96),Z5833,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2401,Z6902,Z2401,Z2401⟩,⟨Z3454,Z7744,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z258,Z3761,Z258,Z258⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5198,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1930,Z6156,Z1930,Z1930⟩,⟨(R u113 Z2719 113),(R (R Z7162 u61 61) u125 125),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z403,Z4778,Z403,Z403⟩,⟨(R (R Z1333 u18 18) u58 58),Z5351,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨(R u48 Z2044 48),(R Z6458 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u122 Z2984 122),(R (R (R Z7342 u61 61) u85 85) u125 125),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z590,Z4966,Z590,Z590⟩,⟨(R u96 Z1558 96),Z5624,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2254 48),Z6751,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3322,(R (R Z7629 u61 61) u125 125),Z3322,Z3322⟩⟩,⟨⟨Z744,Z5058,Z744,Z744⟩,⟨Z1770,Z5958,Z1770,Z1770⟩,⟨(R u112 Z2433 112),(R (R Z6945 u61 61) u125 125),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3517,(R (R Z7807 u61 61) u125 125),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3591,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5082,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1827,Z6035,Z1827,Z1827⟩,⟨(R u112 Z2476 112),(R (R Z7015 u61 61) u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3830,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1162,Z5251,Z1162,Z1162⟩,⟨Z1967,(R (R Z6230 u61 61) u125 125),Z1967,Z1967⟩,⟨(R Z2783 u114 114),(R Z7215 u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z486,Z4904,Z486,Z486⟩,⟨(R u32 Z1419 32),Z5426,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),Z6552,(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨(R u123 (R Z3048 u121 121) 123),(R Z7430 u85 85),(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨Z648,Z4991,Z648,Z648⟩,⟨(R u96 Z1604 96),Z5714,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u105 Z2328 105),(R Z6820 u85 85),(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3384,(R Z7673 u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z159,Z3645,Z159,Z159⟩,⟨Z972,Z5122,Z972,Z972⟩,⟨Z1860,Z6066,Z1860,Z1860⟩,⟨(R u113 Z2605 113),Z7102,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z336,Z3875,Z336,Z336⟩,⟨Z1199,Z5272,Z1199,Z1199⟩,⟨Z1993,(R Z6306 u89 89),Z1993,Z1993⟩,⟨Z2823,(R Z7240 u89 89),Z2823,Z2823⟩⟩,⟨⟨Z518,Z4927,Z518,Z518⟩,⟨(R u96 Z1458 96),Z5534,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u105 Z2171 105),Z6614,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨(R Z3182 u61 61),Z7474,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z678,Z5009,Z678,Z678⟩,⟨(R u96 Z1644 96),Z5767,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2363 48),(R (R Z6847 u61 61) u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3432,(R Z7707 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3710,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1021,Z5167,Z1021,Z1021⟩,⟨Z1905,(R Z6122 u85 85),Z1905,Z1905⟩,⟨Z2664,Z7128,Z2664,Z2664⟩⟩,⟨⟨Z359,Z4754,Z359,Z359⟩,⟨(R u96 Z1242 96),Z5327,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2021,Z6416,Z2021,Z2021⟩,⟨Z2862,Z7268,Z2862,Z2862⟩⟩,⟨⟨Z548,Z4943,Z548,Z548⟩,⟨(R u32 Z1523 32),Z5577,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2224,Z6718,Z2224,Z2224⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7587 u61 61) u89 89) u125 125),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z721,Z5031,Z721,Z721⟩,⟨(R (R Z1733 u33 33) u50 50),Z5865,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6907,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3462,(R (R Z7762 u61 61) u125 125),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z263,Z3793,Z263,Z263⟩,⟨Z1104,Z5205,Z1104,Z1104⟩,⟨Z1942,Z6175,Z1942,Z1942⟩,⟨Z2749,(R Z7176 u85 85),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z437 65),Z4805,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u122 (R u82 Z1351 82) 122),Z5362,(R u122 (R u82 Z1351 82) 122),(R u122 (R u82 Z1351 82) 122)⟩,⟨(R u48 Z2050 48),(R Z6472 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R Z7348 u89 89),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z613,Z4970,Z613,Z613⟩,⟨Z1572,Z5665,Z1572,Z1572⟩,⟨(R u48 Z2261 48),Z6758,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3326,(R (R Z7637 u85 85) u89 89),Z3326,Z3326⟩⟩,⟨⟨Z748,Z5062,Z748,Z748⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5966,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),Z6965,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3524,(R (R Z7839 u61 61) u125 125),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3615,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5091,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1845,Z6042,Z1845,Z1845⟩,⟨(R u112 Z2480 112),(R Z7042 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z308,Z3854,Z308,Z308⟩,⟨Z1170,Z5259,Z1170,Z1170⟩,⟨Z1971,(R Z6248 u85 85),Z1971,Z1971⟩,⟨Z2795,Z7222,Z2795,Z2795⟩⟩,⟨⟨Z492,Z4909,Z492,Z492⟩,⟨(R u32 Z1430 32),Z5455,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2151,(R (R Z6567 u61 61) u125 125),Z2151,Z2151⟩,⟨Z3052,(R Z7438 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z653,Z4995,Z653,Z653⟩,⟨(R u96 Z1608 96),Z5728,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2336,(R Z6829 u89 89),Z2336,Z2336⟩,⟨Z3392,(R (R (R Z7684 u61 61) u85 85) u125 125),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3661,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z984 u81 81),Z5137,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1868,Z6080,Z1868,Z1868⟩,⟨(R u123 (R u113 Z2615 113) 123),(R Z7108 u85 85),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨Z344,Z3879,Z344,Z344⟩,⟨(R u32 Z1212 32),Z5280,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1999,Z6326,Z1999,Z1999⟩,⟨Z2830,(R (R (R Z7247 u61 61) u89 89) u125 125),Z2830,Z2830⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4931,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1483,Z5539,Z1483,Z1483⟩,⟨(R u122 Z2179 122),(R (R Z6627 u61 61) u125 125),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3211,(R (R Z7567 u85 85) u89 89),Z3211,Z3211⟩⟩,⟨⟨Z692,Z5013,Z692,Z692⟩,⟨(R u96 Z1648 96),Z5791,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2377 112),Z6859,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3437,(R Z7719 u89 89),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3724,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u82 Z1028 82),Z5184,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z1918 u97 97),Z6136,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2674,Z7137,Z2674,Z2674⟩⟩,⟨⟨Z377,Z4763,Z377,Z377⟩,⟨Z1255,Z5337,Z1255,Z1255⟩,⟨Z2025,Z6434,Z2025,Z2025⟩,⟨Z2867,(R (R Z7286 u61 61) u125 125),Z2867,Z2867⟩⟩,⟨⟨Z562,Z4947,Z562,Z562⟩,⟨(R u32 Z1533 32),Z5583,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u105 Z2230 105),Z6731,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7593,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z736,Z5035,Z736,Z736⟩,⟨(R (R Z1737 u33 33) u50 50),Z5879,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),(R (R Z6916 u61 61) u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3500,Z7772,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3810,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1121 u18 18),Z5213,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1950,(R Z6188 u85 85),Z1950,Z1950⟩,⟨(R (R Z2756 u50 50) u53 53),Z7182,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4816,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨Z1363,Z5368,Z1363,Z1363⟩,⟨(R u112 Z2065 112),(R (R (R Z6490 u61 61) u85 85) u125 125),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),(R (R Z7361 u61 61) u125 125),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z618,Z4974,Z618,Z618⟩,⟨(R u32 Z1576 32),Z5679,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2275 112),(R (R Z6778 u61 61) u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3333,(R Z7643 u85 85),Z3333,Z3333⟩⟩,⟨⟨Z771,Z5066,Z771,Z771⟩,⟨Z1799,Z5990,Z1799,Z1799⟩,⟨(R u48 Z2461 48),(R (R Z6971 u85 85) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3530⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30738 ok30738)
