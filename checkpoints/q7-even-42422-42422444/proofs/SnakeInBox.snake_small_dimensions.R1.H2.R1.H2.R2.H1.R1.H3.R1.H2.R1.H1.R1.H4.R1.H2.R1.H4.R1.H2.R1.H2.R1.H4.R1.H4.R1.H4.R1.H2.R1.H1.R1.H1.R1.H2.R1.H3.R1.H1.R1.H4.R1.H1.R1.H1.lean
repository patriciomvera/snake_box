import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s38908 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277107) (lf 7748524314949199642662) (lf 90117)) (node (lf 1044936280432255142) (lf 6198817663272125448220) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 7896134315035445444742) (lf 9150666044325327929434) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638241477) (lf 882782500161093644) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552868493) (lf 3228003) (lf 945863679390859332) (lf 112711552868493)) (node (lf 1089973376620331187) (lf 8043699237328807100446) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 122059683840142) (lf 1157522971104264218) (lf 122059683840142) (lf 122059683840142)) (node (lf 16443662515) (lf 7748434229762512535566) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429905031) (lf 878288799225069596) (lf 1044950569653698642) (lf 14429905031)) (node (lf 12416622761) (lf 9371765740242601426990) (lf 12416622761) (lf 12416622761)) (node (lf 14564384979) (lf 1157552659529269298) (lf 14564384979) (lf 14564384979)) (node (lf 9445854496202495295672) (lf 7231871359099246788634) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319057) (lf 5829855753602429288464) (lf 1319057) (lf 1319057)) (node (lf 516157) (lf 9150512904345811009594) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 137449758998638) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 9076545771971115532324) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 1044926380397887526) (lf 4630814725)) (node (lf 12684992653) (lf 8043555121041219354652) (lf 12684992653) (lf 12684992653)) (node (lf 8560262142083443769540) (lf 747686058225090572) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 9076743917160580661260) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9961448981879765196810) (lf 3441009) (lf 9224416979728653418564) (lf 9961448981879765196810)) (node (lf 134702859460787) (lf 9150368779262130241576) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027432081) (lf 1157560354500165658) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028021) (lf 891790796511559694) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 50031738724379) (lf 1144001175226703902) (lf 16509747310) (lf 50031738724379)) (node (lf 12819325083) (lf 9371927869829187059758) (lf 12819325083) (lf 12819325083)) (node (lf 5973401625) (lf 141300532330566) (lf 5973401625) (lf 5973401625)) (node (lf 139105067032763) (lf 9002812833374113513498) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 125905424130181) (lf 6862945479326081286160) (lf 125905424130181) (lf 125905424130181)) (node (lf 2105521) (lf 9371864833728054919240) (lf 2105521) (lf 2105521)) (node (lf 6376054863) (lf 639588120282644492) (lf 6376054863) (lf 6376054863)) (node (lf 3293455) (lf 882795694300626980) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4899151877) (lf 3162443) (lf 9224254840246463135794) (lf 4899151877)) (node (lf 1450033) (lf 9371846795140289593372) (lf 1450033) (lf 1450033)) (node (lf 99740291233316286277107722) (lf 1157560353560641548) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9150666052579048063144) (lf 7748326143371455447054) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5435957263) (lf 3506553) (lf 9224317901636362715206) (lf 5435957263)) (node (lf 11437512784544570728486) (lf 8043681228427855724584) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1089990970819895490) (lf 90170758905892) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 66528440148023) (lf 115458251046926) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10478020867438799962124) (lf 1144014369366392867) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8389107757) (lf 8855337975369133785142) (lf 8389107757) (lf 8389107757)) (node (lf 16711884953) (lf 141302814277706) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 9076689881661633511450) (lf 2089087) (lf 2089087))) (node (node (lf 100617059377319) (lf 7896107262643771342864) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926090784102505085681668) (lf 9150539935839179931724) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9371950412022486253726) (lf 7231862344203410636812) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3473693) (lf 8560235096289913225252) (lf 3473693) (lf 3473693)))) (node (node (node (lf 24740152582155) (lf 3342675) (lf 115460666966066) (lf 24740152582155)) (node (lf 11879686289) (lf 8043591150937750011934) (lf 11879686289) (lf 11879686289)) (node (lf 120960037978252) (lf 945844441963970574) (lf 120960037978252) (lf 120960037978252)) (node (lf 13503584177088541573198) (lf 9002749776382260445198) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 14295670941) (lf 3539327) (lf 15570108490) (lf 14295670941)) (node (lf 9076653869361651925158) (lf 9371927866530652176424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916741) (lf 1157540564095877158) (lf 14295916741) (lf 14295916741)) (node (lf 9150697582724241866934) (lf 1125977980356378638) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10551960982613844549646) (lf 1144027568137027662) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 4228309023) (lf 8855419040162426601526) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066907) (lf 1157559258746617938) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056889) (lf 134150754304026) (lf 1056889) (lf 1056889))) (node (node (lf 3288670247) (lf 6420178589958019465240) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 9372062995410194464846) (lf 1630279) (lf 1630279)) (node (lf 2105561) (lf 747674511339733004) (lf 2105561) (lf 2105561)) (node (lf 3326247) (lf 9224480012531250675748) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548875) (lf 3424565) (lf 9076689888258703278118) (lf 548875)) (node (lf 1425580) (lf 7822131141761518780444) (lf 1425580) (lf 1425580)) (node (lf 1646665) (lf 9372063002007264231514) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 108861046964236) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891648401540) (lf 3178857) (lf 1098986069003157572) (lf 918828891648401540)) (node (lf 1482805) (lf 9371873817837565493278) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 88521021407258) (lf 5436448841) (lf 5436448841)) (node (lf 16846315731) (lf 9002812826777043746830) (lf 16846315731) (lf 16846315731))) (node (node (lf 117659959230598) (lf 918820090991108124) (lf 137453047332946) (lf 117659959230598)) (node (lf 16711622825) (lf 9150485876150976970798) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068499) (lf 1157559256599134258) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979451) (lf 8560036932408750424090) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1351717) (lf 7600743184681767469072) (lf 1351717) (lf 1351717)) (node (lf 1564857) (lf 8043744288718243676218) (lf 1564857) (lf 1564857)) (node (lf 16980353243) (lf 1126035157578367094) (lf 16980353243) (lf 16980353243)) (node (lf 3482023) (lf 801730898591891492) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1351813) (lf 3178821) (lf 1098969576329035814) (lf 1351813)) (node (lf 61027123585063) (lf 8043591149838238384156) (lf 61027123585063) (lf 61027123585063)) (node (lf 1044953874766045382) (lf 891801246301208588) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1621357445551554600) (lf 9396142092) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 96216999387271) (lf 3539313) (lf 137452107808836) (lf 96216999387271)) (node (lf 12416622757) (lf 8043600163634562908200) (lf 12416622757) (lf 12416622757)) (node (lf 8855378520966094717072) (lf 801730904430362660) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104664461493) (lf 891790798927478798) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10404369013426366930954) (lf 981877083783626787) (lf 1108019656671527022) (lf 10404369013426366930954)) (node (lf 16845856947) (lf 9150404814656219037748) (lf 16845856947) (lf 16845856947)) (node (lf 8120901705) (lf 13288874054) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663316666) (lf 882790194326568986) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 810742502202318980) (lf 9371702673355143708688) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 565315) (lf 9298086864632337252424) (lf 565315) (lf 565315)) (node (lf 6375989279) (lf 6051225687487578062860) (lf 6375989279) (lf 6375989279)) (node (lf 3457297) (lf 7748524313849688014884) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4899282961) (lf 3293515) (lf 108863597101106) (lf 4899282961)) (node (lf 7583703087) (lf 9150566931048665137180) (lf 7583703087) (lf 7583703087)) (node (lf 44535388921869) (lf 1157509776159227918) (lf 44535388921869) (lf 44535388921869)) (node (lf 9150666052578913616040) (lf 9002704740385986658318) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 792721505079378060) (lf 3244411) (lf 134153707094086) (lf 792721505079378060)) (node (lf 135802102669479) (lf 7896134297435675148328) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995625029) (lf 1125990077601628196) (lf 51132995625029) (lf 51132995625029)) (node (lf 1684412239320891446) (lf 9224317870850037137422) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10537361549) (lf 981886979388497978) (lf 10537361549) (lf 10537361549)) (node (lf 16980091067) (lf 7896134305132256542774) (lf 16980091067) (lf 16980091067)) (node (lf 51133398212635) (lf 141303753916490) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457138711704186634616894) (lf 1125984577425850394) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 127004935774343) (lf 9150512881256066826256) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111747322053) (lf 9372081008709192351820) (lf 117111747322053) (lf 117111747322053)) (node (lf 729121) (lf 8560027917512914272268) (lf 729121) (lf 729121)) (node (lf 3490079) (lf 127554355527716) (lf 3490079) (lf 3490079)))) (node (node (node (lf 24740957921293) (lf 3424599) (lf 1044932977467654194) (lf 24740957921293)) (node (lf 16174686353) (lf 7379535385880762466334) (lf 16174686353) (lf 16174686353)) (node (lf 61028197556295) (lf 1157552657113350158) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 7305658328797149446158) (lf 1974385) (lf 1974385))) (node (node (lf 116560313417880) (lf 756683906732064784) (lf 1126027458379579466) (lf 116560313417880)) (node (lf 3825655833) (lf 9372080988917983051816) (lf 3825655833) (lf 3825655833)) (node (lf 14832804037) (lf 11141128230) (lf 14832804037) (lf 14832804037)) (node (lf 66528440393833) (lf 6567779565245240213530) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 122606218076303) (lf 1080983764853276707) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341855) (lf 9150666024534118629430) (lf 8523341855) (lf 8523341855)) (node (lf 999920078253867162) (lf 141302814326888) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2105593) (lf 1125984577426145306) (lf 2105593) (lf 2105593))) (node (node (lf 89464347826477860678582308) (lf 8043492068447412797464) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1468216364308684866) (lf 9298140914424935563348) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 9445732885817342951584) (lf 7305712370893166362636) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391789) (lf 97867675353126) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597575) (lf 3473719) (lf 91266847686694) (lf 1597575)) (node (lf 11068316686594672459788) (lf 9150296715071022415900) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7047028805) (lf 9372081028500401651824) (lf 7047028805) (lf 7047028805)) (node (lf 15638257831) (lf 1044912086343827468) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3506539) (lf 945863681269973060) (lf 1171471)) (node (lf 64324987412517) (lf 9150566932148176764958) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436416017) (lf 1044923634571608090) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 882783597256802318) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1515673) (lf 837756396606275614) (lf 15570157672) (lf 1515673)) (node (lf 67623924949019) (lf 9150512897748741242926) (lf 67623924949019) (lf 67623924949019)) (node (lf 16577650899) (lf 107757106135073) (lf 16577650899) (lf 16577650899)) (node (lf 69827243630683) (lf 9076545766473557393434) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 10773096719422698307588) (lf 6862891436130552741904) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1548473) (lf 8855419042361449857082) (lf 1548473) (lf 1548473)) (node (lf 14832803997) (lf 6124958620587021942796) (lf 14832803997) (lf 14832803997)) (node (lf 3211529) (lf 801730901007810596) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 7305793456577180106802) (lf 11208351879)) (node (lf 11142328850567662002214) (lf 7822257242551085383708) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 58829979623499) (lf 945844441829752844) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789388457) (lf 1098955282677874700) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 927828394321764486) (lf 3252619) (lf 9224480030123436720196) (lf 927828394321764486)) (node (lf 9002857885867424759972) (lf 7379535391378320605224) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1522263958689046594) (lf 90164919828513) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9298276040563618513076) (lf 945833992576909326) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 120409073885339) (lf 981880382318559267) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124085) (lf 8043708256622689763380) (lf 4094124085) (lf 4094124085)) (node (lf 14564384969) (lf 1157559257941311558) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658288700) (lf 9076680874462378754074) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1026919682631049348) (lf 7379508356586416799760) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1614019) (lf 9371909869724328706120) (lf 1614019) (lf 1614019)) (node (lf 17114587355) (lf 7305604284502109274124) (lf 17114587355) (lf 17114587355)) (node (lf 3473689) (lf 9224263839749136498724) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1188989886728962052) (lf 3490125) (lf 945853783786209330) (lf 1188989886728962052)) (node (lf 3288670225) (lf 6862945487022662680606) (lf 3288670225) (lf 3288670225)) (node (lf 12249052440094493458444) (lf 1157516373229092878) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1630370142700265546) (lf 6567779558648170446862) (lf 1630370142700265546) (lf 1630370142700265546))) (node (node (lf 10537345157) (lf 3416479) (lf 1107994367904038982) (lf 10537345157)) (node (lf 135802505322675) (lf 9298086847040151207976) (lf 135802505322675) (lf 135802505322675)) (node (lf 12544308438262711230532) (lf 882796790993436705) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905775308983) (lf 9076842997451894620174) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 121508719730843) (lf 1144026468625399884) (lf 121508719730843) (lf 121508719730843)) (node (lf 12684992669) (lf 9298086854736732602422) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694859) (lf 1044950569250865185) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153061709118619870) (lf 9002956948562189631514) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 819750800968704134) (lf 9372062961325334003728) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 125907571875973) (lf 9298122896727891165262) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827025) (lf 9076536751577721241612) (lf 1827025) (lf 1827025)) (node (lf 3260709) (lf 134151425392676) (lf 3260709) (lf 3260709)))) (node (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 135251876560946) (lf 81000833945388945089052676)) (node (lf 1378131176279400482) (lf 8043618172535514284062) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 100949364644900102929432590) (lf 1157559254183215118) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161131920359472) (lf 91268994875406) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 12282224793) (lf 900799095143424016) (lf 16778215498) (lf 12282224793)) (node (lf 8120639541) (lf 9371864818334892130348) (lf 8120639541) (lf 8120639541)) (node (lf 48934106587207) (lf 1107976778603741222) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445145505848) (lf 7748371185964799000602) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1318945) (lf 1144034160575987779) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 9372062982216054931510) (lf 17114325179) (lf 17114325179)) (node (lf 1126021967331868826) (lf 2105454) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195139) (lf 7231871364596804927524) (lf 3195139) (lf 3195139))) (node (node (lf 128104984289447) (lf 9371765728147973521432) (lf 128104984289447) (lf 128104984289447)) (node (lf 127007486189767) (lf 9150566962934502342742) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892581) (lf 801717706868277260) (lf 1892581) (lf 1892581)) (node (lf 3522861) (lf 7748515307749944885286) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 303109) (lf 3350935) (lf 115459861659686) (lf 303109)) (node (lf 11879686309) (lf 7379454319987958022172) (lf 11879686309) (lf 11879686309)) (node (lf 128107132035271) (lf 725157614727577612) (lf 128107132035271) (lf 128107132035271)) (node (lf 1108013067185733798) (lf 1107962482066538508) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 25840603766799) (lf 3309935) (lf 127556503011396) (lf 25840603766799)) (node (lf 12416622771) (lf 7379481348182792060968) (lf 12416622771) (lf 12416622771)) (node (lf 16174948559) (lf 88521021702170) (lf 16174948559) (lf 16174948559)) (node (lf 1675407239156768820) (lf 882783599672721422) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 32437673631771) (lf 981871586225446942) (lf 1099005860212752488) (lf 32437673631771)) (node (lf 12685107355) (lf 8855401021365870575662) (lf 12685107355) (lf 12685107355)) (node (lf 9076798002144061571270) (lf 17248583748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13946306041455445885018) (lf 7748434236359582302234) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 95119098552453) (lf 6862900443329807499280) (lf 95119098552453) (lf 95119098552453)) (node (lf 1515697) (lf 9150666026733141884986) (lf 1515697) (lf 1515697)) (node (lf 1826911) (lf 639588117866725388) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 7305793448880598712356) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 107764085456946) (lf 13356032135)) (node (lf 12819226791) (lf 9297996768450533867548) (lf 12819226791) (lf 12819226791)) (node (lf 58829979607051) (lf 17248124940) (lf 58829979607051) (lf 58829979607051)) (node (lf 136905372803241) (lf 6567734522651896659982) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1187857) (lf 3375481) (lf 1098987168514785350) (lf 1187857)) (node (lf 65425170161715) (lf 9150422822457658785832) (lf 65425170161715) (lf 65425170161715)) (node (lf 133605361377491) (lf 945846092506480676) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040562678857908) (lf 1098956382189207566) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 981886983952629915) (lf 1144009971319988270) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094074925) (lf 9371927873127721943092) (lf 4094074925) (lf 4094074925)) (node (lf 16711885013) (lf 115459526115402) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245757) (lf 8560181047596826542106) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10846928735012546469922) (lf 8043618164838932889616) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 46734412161093) (lf 9372026963314640552008) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 9002704739286475030540) (lf 14967038111) (lf 14967038111)) (node (lf 3293467) (lf 90167336058916) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1812062219) (lf 3195219) (lf 1098976173398507570) (lf 1812062219)) (node (lf 11879702697) (lf 7379481342685233922078) (lf 11879702697) (lf 11879702697)) (node (lf 120960239378628) (lf 891801246435426318) (lf 120960239378628) (lf 120960239378628)) (node (lf 69826572574767) (lf 7748371179367729233934) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295441541) (lf 3359103) (lf 115456103563338) (lf 14295441541)) (node (lf 12819292327) (lf 9150548923247225389096) (lf 12819292327) (lf 12819292327)) (node (lf 121510330785989) (lf 1157533967026012198) (lf 121510330785989) (lf 121510330785989)) (node (lf 135805189939383) (lf 135249460641806) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 52231030431771) (lf 981897981551394894) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341807) (lf 8855401025763917086774) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139091) (lf 115456103563297) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153061708849987774) (lf 1044919783328120858) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1035927981531652230) (lf 6862891440528599253016) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7822338331541218279556) (lf 9298140911126400680014) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810641) (lf 747674508923813900) (lf 1810641) (lf 1810641)) (node (lf 3211559) (lf 1107975676206366756) (lf 3211559) (lf 3211559)))) (node (node (node (lf 95117487743109) (lf 3514795) (lf 7748524331441874059332) (lf 95117487743109)) (node (lf 133602945179827) (lf 9371783745845017919518) (lf 133602945179827) (lf 133602945179827)) (node (lf 999913480378695822) (lf 1157562552718147598) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1153054011328954544) (lf 9224119712466432475150) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14429905049) (lf 981863889644314640) (lf 1108019656671526986) (lf 14429905049)) (node (lf 12416639157) (lf 7600869301964008489006) (lf 12416639157) (lf 12416639157)) (node (lf 65427317907527) (lf 1157533967831318578) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905641238745) (lf 9002749782979330211866) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 270353) (lf 1144046259834699888) (lf 270353) (lf 270353)) (node (lf 12819226783) (lf 9150485882748046737466) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 17249026170) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 8560036937906308562980) (lf 3260675) (lf 3260675))) (node (node (lf 828759099802173604) (lf 9371846792941266337816) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 127007083520135) (lf 9298239994716249522262) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892547) (lf 7305793435686459179020) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 9002893904764476096550) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 286725) (lf 3309875) (lf 108862791794726) (lf 286725)) (node (lf 1044936280432255140) (lf 6641539521041959993372) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 8486430125394151096454) (lf 9298239996915272777818) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 9076680866765797359628) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293049477) (lf 3260771) (lf 1044942872669405252) (lf 95118293049477)) (node (lf 133053122248883) (lf 9371864810638310735902) (lf 133053122248883) (lf 133053122248883)) (node (lf 1712209) (lf 882794047985975322) (lf 1712209) (lf 1712209)) (node (lf 16846348531) (lf 8560090969007209201678) (lf 16846348531) (lf 16846348531))) (node (node (lf 100066162573446) (lf 774704900767768604) (lf 14093762642) (lf 100066162573446)) (node (lf 12416622745) (lf 8043618181331607306286) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 11946696754) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056315) (lf 7305658335394219212826) (lf 2056315) (lf 2056315))) (node (node (lf 303139) (lf 6198790635077291409424) (lf 303139) (lf 303139)) (node (lf 516153) (lf 9298086856935755857978) (lf 516153) (lf 516153)) (node (lf 8389369885) (lf 141304022384750) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 9224119724561060380708) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155205) (lf 3506497) (lf 11140972582) (lf 1155205)) (node (lf 103915460010125) (lf 6862972507520915324956) (lf 103915460010125) (lf 103915460010125)) (node (lf 972891882211819716) (lf 1157516373094875148) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 66527500509225) (lf 127552744914956) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9961593097067841052682) (lf 3457393) (lf 13154238532) (lf 9961593097067841052682)) (node (lf 12148170917) (lf 7379508369780556333096) (lf 12148170917) (lf 12148170917)) (node (lf 16174948553) (lf 1125988427864424474) (lf 16174948553) (lf 16174948553)) (node (lf 136905641205973) (lf 7748524301755060109326) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 50031738740763) (lf 900812289283219496) (lf 16778215534) (lf 50031738740763)) (node (lf 16845889723) (lf 9150666020136072118318) (lf 16845889723) (lf 16845889723)) (node (lf 5973385289) (lf 1157540566243360838) (lf 5973385289) (lf 5973385289)) (node (lf 140204578660539) (lf 9076599809669085937690) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 99517413499013) (lf 7379454313390888255504) (lf 99517413499013) (lf 99517413499013)) (node (lf 2105505) (lf 7896134315027861192776) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 9002650696090946486284) (lf 8523604055) (lf 8523604055)) (node (lf 3375377) (lf 9076680879959936892964) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4899282949) (lf 3195211) (lf 891810587720859698) (lf 4899282949)) (node (lf 3288719405) (lf 8043699236229295472668) (lf 3288719405) (lf 3288719405)) (node (lf 99740291233317385788735498) (lf 1125988426924900364) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855486620552901755048) (lf 8559982882616152113166) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5436219409) (lf 3539321) (lf 127556637229126) (lf 5436219409)) (node (lf 101717107957927) (lf 8855337967672552390696) (lf 101717107957927) (lf 101717107957927)) (node (lf 1089990970954113218) (lf 141298250924068) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 69826975031351) (lf 945833994456023054) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478164998020239958042) (lf 1144014369366499382) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8389107741) (lf 9150485880549023481910) (lf 8389107741) (lf 8389107741)) (node (lf 1794139) (lf 2105418) (lf 1794139) (lf 1794139)) (node (lf 69827243729007) (lf 9224263834251578359834) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 96218610196615) (lf 9371864802941729341456) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953832472922519257092) (lf 9371900864724097204300) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 778329) (lf 7305649320498383061004) (lf 778329) (lf 778329)) (node (lf 3490077) (lf 115459727441956) (lf 3490077) (lf 3490077)))) (node (node (node (lf 42332338626571) (lf 3391829) (lf 945853785665323058) (lf 42332338626571)) (node (lf 16174686381) (lf 6863008537417445982238) (lf 16174686381) (lf 16174686381)) (node (lf 990906280989720716) (lf 945833995731091470) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13503521126143666798638) (lf 9076536752677232869390) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14295670917) (lf 119859854393379) (lf 127550731649098) (lf 14295670917)) (node (lf 1515577) (lf 9298239969427482083368) (lf 1515577) (lf 1515577)) (node (lf 16443416787) (lf 1157552658723962918) (lf 16443416787) (lf 16443416787)) (node (lf 9372063017957162926262) (lf 9076897040647423164430) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10671579279) (lf 1080980466318344227) (lf 10671579279) (lf 10671579279)) (node (lf 8523341879) (lf 9150566945342316298294) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356763) (lf 1157560358258262098) (lf 138003676356763) (lf 138003676356763)) (node (lf 1056881) (lf 135250265948186) (lf 1056881) (lf 1056881))) (node (node (lf 3825541159) (lf 6862900447727854010392) (lf 3825541159) (lf 3825541159)) (node (lf 47834058006599) (lf 9372081009808703979598) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777825) (lf 9076545758776975998988) (lf 1777825) (lf 1777825)) (node (lf 3424553) (lf 7231925408891845099558) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1161964990027087876) (lf 3359031) (lf 945847186716442662) (lf 1161964990027087876)) (node (lf 1523884) (lf 7895918118056491204636) (lf 1523884) (lf 1523884)) (node (lf 57729259987013) (lf 9372081016405773746266) (lf 57729259987013) (lf 57729259987013)) (node (lf 1099005867796758692) (lf 891789699415851020) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 918828892453732493) (lf 3211625) (lf 1107993268392116292) (lf 918828892453732493)) (node (lf 31339638579237) (lf 8043735266125826129950) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965261) (lf 141297579540506) (lf 7583965261) (lf 7583965261)) (node (lf 16846315699) (lf 9076599803072016171022) (lf 16846315699) (lf 16846315699))) (node (node (lf 117659959279750) (lf 981870486713819164) (lf 1108000964973805650) (lf 117659959279750)) (node (lf 16711622809) (lf 7896134300734210031662) (lf 16711622809) (lf 16711622809)) (node (lf 14967038163) (lf 1157560356110778418) (lf 14967038163) (lf 14967038163)) (node (lf 68727732002907) (lf 91269800181786) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 29140078370853) (lf 8043465042451602014224) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564849) (lf 9150548933142830039098) (lf 1564849) (lf 1564849)) (node (lf 14832853149) (lf 1157562559697469558) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 7748434241857140441124) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1613957) (lf 3195205) (lf 1107976775717994534) (lf 1613957)) (node (lf 61026049777679) (lf 6863008536317934354460) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874766045380) (lf 76970780270604) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1621361843598065704) (lf 134149814779916) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113809185431687) (lf 3178869) (lf 1098986069003452484) (lf 113809185431687)) (node (lf 16443187381) (lf 8855256902879259574312) (lf 16443187381) (lf 16443187381)) (node (lf 1728595) (lf 1157522971775352868) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 9002902898769591320590) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10404369013426501148682) (lf 918828887084204067) (lf 1126034055449444462) (lf 10404369013426501148682)) (node (lf 138001260109979) (lf 9371765743541136310324) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973286937) (lf 17248600134) (lf 5973286937) (lf 5973286937)) (node (lf 1135045111048782010) (lf 7748515301152875118618) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1026919682631073957) (lf 7379472327789397770256) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 581699) (lf 9371873840927309676616) (lf 581699) (lf 581699)) (node (lf 8523603999) (lf 6125012663782550487052) (lf 8523603999) (lf 8523603999)) (node (lf 3490065) (lf 108862657576996) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4899282969) (lf 3342667) (lf 891810590136778802) (lf 4899282969)) (node (lf 3288703017) (lf 9298140883638609985564) (lf 3288703017) (lf 3288703017)) (node (lf 51132458688581) (lf 738678859104550926) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255299691) (lf 9076491716680959082510) (lf 8255299691) (lf 8255299691))) (node (node (lf 7674638256168252850316) (lf 3277179) (lf 135253218738246) (lf 7674638256168252850316)) (node (lf 16577405111) (lf 8043708250025619996712) (lf 16577405111) (lf 16577405111)) (node (lf 64327672045651) (lf 1157562554194542628) (lf 64327672045651) (lf 64327672045651)) (node (lf 1684415537855774774) (lf 127552879132686) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 12684861595) (lf 981891933633462330) (lf 12684861595) (lf 12684861595)) (node (lf 12685058221) (lf 8043708257722201391158) (lf 12685058221) (lf 12685058221)) (node (lf 52232909905995) (lf 137447141359649) (lf 52232909905995) (lf 52232909905995)) (node (lf 115457138711701987074490430) (lf 8560235090792355086362) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 100617059360903) (lf 9371873810140984098832) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840344261) (lf 8043744299713359953998) (lf 125907840344261) (lf 125907840344261)) (node (lf 106390194915959185433296928) (lf 90169349013516) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522847) (lf 1044925280886259748) (lf 3522847) (lf 3522847)))) (node (node (node (lf 42333143965709) (lf 3539287) (lf 9076843017243103920178) (lf 42333143965709)) (node (lf 1466419) (lf 7527109338470707314718) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 17248141326) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856913457) (lf 747675608435441678) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 116560313385092) (lf 774698303698001936) (lf 901194) (lf 116560313385092)) (node (lf 8120639543) (lf 9371765739143089799212) (lf 8120639543) (lf 8120639543)) (node (lf 16443416773) (lf 17248337958) (lf 16443416773) (lf 16443416773)) (node (lf 66528306077785) (lf 7231862351899992031258) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12819095695) (lf 1117012562409111587) (lf 12819095695) (lf 12819095695)) (node (lf 12819325111) (lf 9298239977124063477814) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675162) (lf 1157559260223012968) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105585) (lf 9076897047244492931098) (lf 2105585) (lf 2105585))) (node (node (lf 97318121824421) (lf 8043537104443686584344) (lf 97318121824421) (lf 97318121824421)) (node (lf 1468220762355195970) (lf 9371927890719907987540) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 876611) (lf 801717704452358156) (lf 876611) (lf 876611)) (node (lf 3440941) (lf 801732000519438374) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 13020217476) (lf 3522871) (lf 1098969576328740902) (lf 13020217476)) (node (lf 1351112876781576228) (lf 9297870667660967264284) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 114912455614661) (lf 9372081032898448162936) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 9395847180) (lf 16577781959) (lf 16577781959))) (node (node (lf 17043571204107) (lf 3211631) (lf 9002956971651933814852) (lf 17043571204107)) (node (lf 11363464596172608782372) (lf 9298140884738121613342) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 7583965201) (lf 1157552657918656538) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 7748515294555805351950) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1777817) (lf 878304192522305566) (lf 134155988795496) (lf 1777817)) (node (lf 11584834534455804051482) (lf 9298086850338686091310) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 135804653068487) (lf 107760797171780) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243630651) (lf 9224119719063502241818) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 10773132748219717271556) (lf 7379400270195359711248) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1548465) (lf 9150566947541339553850) (lf 1548465) (lf 1548465)) (node (lf 16980353229) (lf 6567680478356856487948) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 9002812838871671652388) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 882803388466102322) (lf 13355835527)) (node (lf 11879702695) (lf 8043618171436002656284) (lf 11879702695) (lf 11879702695)) (node (lf 50032947060747) (lf 1157540562351046668) (lf 50032947060747) (lf 50032947060747)) (node (lf 136904835899561) (lf 9224479999337111142412) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 927837190414786694) (lf 3277175) (lf 945864778902487110) (lf 927837190414786694)) (node (lf 1499191) (lf 7600896320263237877800) (lf 1499191) (lf 1499191)) (node (lf 1522266157712302146) (lf 90170758610980) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9298276040563618382004) (lf 1044913185855455246) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 120409073901723) (lf 1080959575597105187) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124077) (lf 9150512901047276126260) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 1157560357452955718) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025499227422780) (lf 9224254827052323602458) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1368103) (lf 7379517363785671557136) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 8855419050058031251528) (lf 1630403) (lf 1630403)) (node (lf 14967070879) (lf 7748326142271943819276) (lf 14967070879) (lf 14967070879)) (node (lf 3490073) (lf 945846087204814884) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006739467) (lf 3539277) (lf 1044932977064755250) (lf 1006739467)) (node (lf 7583703081) (lf 7379454321087469649950) (lf 7583703081) (lf 7583703081)) (node (lf 12249052440094493409292) (lf 801729253887852558) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 69826572574827) (lf 7231862345302922264590) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12147990681) (lf 3473789) (lf 9076897071433748742214) (lf 12147990681)) (node (lf 12282388647) (lf 9371873823335123632168) (lf 12282388647) (lf 12282388647)) (node (lf 119311307530437) (lf 882796797234806822) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310421719) (lf 9224416950041839468558) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8117414157133615939724) (lf 963883575726948387) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091053) (lf 9371873831031705026614) (lf 16980091053) (lf 16980091053)) (node (lf 50033349713947) (lf 1157552661676752978) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153061709118619838) (lf 9076743924857162055706) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1035927981531660455) (lf 9372080975723843518480) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 117111747289221) (lf 9371909873022863589454) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105567) (lf 9224110704167666089996) (lf 2105567) (lf 2105567)) (node (lf 3309861) (lf 135250937036836) (lf 3309861) (lf 3309861)))) (node (node (node (lf 81000834017446539126980612) (lf 3440993) (lf 137450899849266) (lf 81000834017446539126980612)) (node (lf 1378133375302656034) (lf 8855274911780210950174) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 114912858267791) (lf 1107974028549603342) (lf 114912858267791) (lf 114912858267791)) (node (lf 140753663492304) (lf 747675610851360782) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 14429708441) (lf 918813493921341456) (lf 134148204118090) (lf 14429708441)) (node (lf 3825541145) (lf 8043735273822407524396) (lf 3825541145) (lf 3825541145)) (node (lf 65426915254343) (lf 1157560355305472038) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955257345633878072) (lf 8560027925209495666714) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270367) (lf 1144034165206794330) (lf 270367) (lf 270367)) (node (lf 12819292335) (lf 9372080996614564446262) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 17248977012) (lf 6241869909) (lf 6241869909)) (node (lf 3219847) (lf 7305658340891777351716) (lf 3219847) (lf 3219847))) (node (node (lf 128105521160359) (lf 8043618169236979400728) (lf 128105521160359) (lf 128105521160359)) (node (lf 113812943986823) (lf 9298140915524447191126) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990885) (lf 9002812825677532119052) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 8560172046994641551398) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 565253) (lf 3375425) (lf 945847188595556390) (lf 565253)) (node (lf 11879686285) (lf 8043537106642709839900) (lf 11879686285) (lf 11879686285)) (node (lf 128107668906183) (lf 725164211797442572) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 1125976880844455948) (lf 1908841) (lf 1908841))) (node (node (lf 43432789811215) (lf 3342703) (lf 1044942873072304196) (lf 43432789811215)) (node (lf 134702591025331) (lf 7600842277067709333544) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027448465) (lf 141297579835418) (lf 14027448465) (lf 14027448465)) (node (lf 1675405039931916340) (lf 9002893891570336563214) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 50029859676187) (lf 981871586225709086) (lf 1108013059601711208) (lf 50029859676187)) (node (lf 16845873339) (lf 9150548926545760272430) (lf 16845873339) (lf 16845873339)) (node (lf 5973401685) (lf 141300398407748) (lf 5973401685) (lf 5973401685)) (node (lf 13946306041455445884986) (lf 8560090975604278968346) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 125905692598437) (lf 7379409277394614468624) (lf 125905692598437) (lf 125905692598437)) (node (lf 1515681) (lf 9372080998813587701818) (lf 1515681) (lf 1515681)) (node (lf 6376087639) (lf 7748272099076415275020) (lf 6376087639) (lf 6376087639)) (node (lf 3293453) (lf 882795691884707876) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1677860869) (lf 3260743) (lf 882803390882021426) (lf 1677860869)) (node (lf 11745419407) (lf 9371783744745506291740) (lf 11745419407) (lf 11745419407)) (node (lf 99740291233317385855918146) (lf 1098955282677243916) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 132506789159081) (lf 7231817309306648477710) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1140973581) (lf 3408249) (lf 1107994367903744070) (lf 1140973581)) (node (lf 65424633258023) (lf 7527172394363048755240) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929206034056162730178) (lf 1157552658589745188) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023543) (lf 1107963581578166286) (lf 2023543) (lf 2023543))) (node (node (lf 119859250954395) (lf 981883680853491747) (lf 119859250954395) (lf 119859250954395)) (node (lf 4094074909) (lf 9372026952319524274228) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 115457378631754) (lf 14564368537) (lf 14564368537)) (node (lf 139105067049149) (lf 108861986488346) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1324083581899038754) (lf 7527172381168909221904) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 42336097181701) (lf 9372062992111659581512) (lf 42336097181701) (lf 42336097181701)) (node (lf 17114587343) (lf 9224065668171392303116) (lf 17114587343) (lf 17114587343)) (node (lf 3326235) (lf 1098968476817113124) (lf 3326235) (lf 3326235)))) (node (node (node (lf 5033287691) (lf 3227987) (lf 1107983372787466290) (lf 5033287691)) (node (lf 11879702673) (lf 7600842271570151194654) (lf 11879702673) (lf 11879702673)) (node (lf 990906280989720716) (lf 1157533965415399438) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129856700463) (lf 8560027918612425900046) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295670937) (lf 3383707) (lf 1098993765584617546) (lf 14295670937)) (node (lf 135802505322663) (lf 9371909852132142661672) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206611) (lf 91270270238758) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372063017957968363734) (lf 137448483930126) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10551960966121102983182) (lf 1080977167783411747) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 4228341791) (lf 9150548930943806783542) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439131) (lf 115459526344786) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105473) (lf 9076843004048964386842) (lf 2105473) (lf 2105473))) (node (node (lf 1384489) (lf 7379400274593406222360) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 9371927887421373104206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2105565) (lf 7748380185467472363532) (lf 2105565) (lf 2105565)) (node (lf 3227943) (lf 1125990074984284196) (lf 3227943) (lf 3227943)))) (node (node (node (lf 112709673787525) (lf 3539297) (lf 108864805060676) (lf 112709673787525)) (node (lf 133603213615283) (lf 7600959365160463040542) (lf 133603213615283) (lf 133603213615283)) (node (lf 114363102445710) (lf 738678859909857306) (lf 114363102445710) (lf 114363102445710)) (node (lf 16577896691) (lf 7231925395697705566222) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282224775) (lf 1143993478645309456) (lf 1126034055449444426) (lf 12282224775)) (node (lf 12416639145) (lf 7600878309163263246382) (lf 12416639145) (lf 12416639145)) (node (lf 12618104422856315822162) (lf 97867340005426) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9445854497302812360888) (lf 9076536759274302636058) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319071) (lf 1144050653250650147) (lf 1319071) (lf 1319071)) (node (lf 17114325167) (lf 8043699252721969889338) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 141303619682414) (lf 8389369941) (lf 8389369941)) (node (lf 3285391) (lf 91270471270436) (lf 3285391) (lf 3285391))) (node (node (lf 8560118009301034123428) (lf 9371864807339775852568) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127008023109831) (lf 9372026971011221946454) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990851) (lf 882782497745174540) (lf 1990851) (lf 1990851)) (node (lf 3506479) (lf 9076680881059448520742) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 548869) (lf 3326259) (lf 891803993067012134) (lf 548869)) (node (lf 12550791341) (lf 6862900449926877265948) (lf 12550791341) (lf 12550791341)) (node (lf 8486466154191170060422) (lf 9372026973210245202010) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 9224254819355742208012) (lf 16443547845) (lf 16443547845))) (node (node (lf 774704907479523460) (lf 3309923) (lf 13153943620) (lf 774704907479523460)) (node (lf 133053390684339) (lf 8855364983772758523934) (lf 133053390684339) (lf 133053390684339)) (node (lf 5436465229) (lf 891801247240732698) (lf 5436465229) (lf 5436465229)) (node (lf 16577880275) (lf 97866064740366) (lf 16577880275) (lf 16577880275))) (node (node (lf 117658348617862) (lf 878304192388087836) (lf 134154512400466) (lf 117658348617862)) (node (lf 16711622837) (lf 7600959373956556062766) (lf 16711622837) (lf 16711622837)) (node (lf 14564384967) (lf 17248436274) (lf 14564384967) (lf 14564384967)) (node (lf 69827377979499) (lf 747682205505208346) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 319523) (lf 6420151563962208682000) (lf 319523) (lf 319523)) (node (lf 96718788214909369626001440) (lf 9371873833230728282170) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853205) (lf 1157560360539963508) (lf 14832853205) (lf 14832853205)) (node (lf 3416479) (lf 7231925407792333471780) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 134151559610406) (lf 11074117765)) (node (lf 846773498580074636) (lf 7379481341585722294300) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1044949476249747652) (lf 801729253753634828) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621361844068098120) (lf 1044912086746726412) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 9961593105863934074890) (lf 3482023) (lf 134153572876356) (lf 9961593105863934074890)) (node (lf 134702322573477) (lf 7379517376979811090472) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027399313) (lf 1157562553523453978) (lf 14027399313) (lf 14027399313)) (node (lf 136905641074869) (lf 8560181040999756775438) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50031738707979) (lf 900827139132686376) (lf 137455329034356) (lf 50031738707979)) (node (lf 138001528610971) (lf 9372062977818008420398) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901717) (lf 1044943976006484038) (lf 8120901717) (lf 8120901717)) (node (lf 1144052860663513306) (lf 9224173762259030786074) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 125906229502117) (lf 8043537100045640073232) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445588753034933305504) (lf 8855365006862502707272) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 9076437672385918910476) (lf 6376054815) (lf 6376054815)) (node (lf 3408145) (lf 9224254832549881741348) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2751668241) (lf 3244363) (lf 7748524321546269409330) (lf 2751668241)) (node (lf 3288719401) (lf 9371864809538799108124) (lf 3288719401) (lf 3288719401)) (node (lf 1679437) (lf 1157562552583929868) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 84671925010446) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 82209907429036952849072140) (lf 3187075) (lf 1044943972583931974) (lf 82209907429036952849072140)) (node (lf 12416639155) (lf 9371846801737359360040) (lf 12416639155) (lf 12416639155)) (node (lf 1744981) (lf 1107975679092113444) (lf 1744981) (lf 1744981)) (node (lf 1684415537923154006) (lf 9002956941965119864846) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 85837127663781805736280076) (lf 1144021519950659638) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107381) (lf 9371846809433940754486) (lf 12685107381) (lf 12685107381)) (node (lf 51133398278219) (lf 17247879242) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827243663423) (lf 10335371290) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 127005338443943) (lf 8043708236831480463376) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953868501719538221060) (lf 9372026965513663807564) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 761945) (lf 738667309669056524) (lf 761945) (lf 761945)) (node (lf 3359007) (lf 9076743930354720194596) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42334217674763) (lf 3424597) (lf 9224317890641246437426) (lf 42334217674763)) (node (lf 11879653521) (lf 7379517371482252951582) (lf 11879653521) (lf 11879653521)) (node (lf 1695823) (lf 1157540562485264398) (lf 1695823) (lf 1695823)) (node (lf 13503584177088541343790) (lf 9224110705267177717774) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 98966516727940) (lf 702640709056036880) (lf 1099005860212703306) (lf 98966516727940)) (node (lf 3825655861) (lf 9372026945722454507560) (lf 3825655861) (lf 3825655861)) (node (lf 14564368581) (lf 11140382753) (lf 14564368581) (lf 14564368581)) (node (lf 9372058511608756486326) (lf 9224470993237368012814) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12819095707) (lf 981902372551442467) (lf 12819095707) (lf 12819095707)) (node (lf 4228243487) (lf 9298140897932261146678) (lf 4228243487) (lf 4228243487)) (node (lf 138003407855771) (lf 1157562557281550418) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105599) (lf 137449289236506) (lf 2105599) (lf 2105599))) (node (node (lf 7046766631) (lf 7379409281792660979736) (lf 7046766631) (lf 7046766631)) (node (lf 12027664488512367419458) (lf 8855419056655101018196) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2105553) (lf 9224119711366920847372) (lf 2105553) (lf 2105553)) (node (lf 3457321) (lf 801731998103519270) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 1044926379994988582) (lf 1106053)) (node (lf 1523886) (lf 8043492070646436053020) (lf 1523886) (lf 1523886)) (node (lf 4899528773) (lf 9298276037806919712880) (lf 4899528773) (lf 4899528773)) (node (lf 16577798375) (lf 9076689873965052117004) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828892453707908) (lf 3309929) (lf 1126007667170033732) (lf 918828892453707908)) (node (lf 33538661834789) (lf 8043744273325080887326) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448785) (lf 945844442769276954) (lf 5436448785) (lf 5436448785)) (node (lf 16309182643) (lf 9224173755661961019406) (lf 16309182643) (lf 16309182643))) (node (node (lf 1253401) (lf 981891931620196380) (lf 1126015363751723090) (lf 1253401)) (node (lf 1531963) (lf 8043708253324154880046) (lf 1531963) (lf 1531963)) (node (lf 135804116164807) (lf 1157562555134066738) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732002875) (lf 747682207921127450) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 88253503491431971867082756) (lf 5829873768000938803216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564833) (lf 9298122885732774887482) (lf 1564833) (lf 1564833)) (node (lf 14832804045) (lf 5682236762817187397644) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 8560090981101837107236) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 1125991174495911974) (lf 13221798021)) (node (lf 61027123585039) (lf 8855256896282189807644) (lf 61027123585039) (lf 61027123585039)) (node (lf 58829174317131) (lf 88520081883148) (lf 58829174317131) (lf 58829174317131)) (node (lf 132506789404873) (lf 135249326424076) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113811198828687) (lf 3277173) (lf 1126007667170328644) (lf 113811198828687)) (node (lf 12685058213) (lf 9150404808059149271080) (lf 12685058213) (lf 12685058213)) (node (lf 50033618231379) (lf 882795697723179044) (lf 50033618231379) (lf 50033618231379)) (node (lf 134705544077493) (lf 9076689875064563744782) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 102815008792731) (lf 981879282806915107) (lf 1126035154961088622) (lf 102815008792731)) (node (lf 16845856923) (lf 8043618184630142189620) (lf 16845856923) (lf 16845856923)) (node (lf 8120901657) (lf 108862456578118) (lf 8120901657) (lf 8120901657)) (node (lf 1144052310303523002) (lf 107762474844186) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1026915284316102788) (lf 7379481334988652527632) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 614467) (lf 8855401035659521736776) (lf 614467) (lf 614467)) (node (lf 14967070935) (lf 6567734521552385032204) (lf 14967070935) (lf 14967070935)) (node (lf 3408153) (lf 891802893555384356) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1188972293469110276) (lf 3391821) (lf 9002902918560800620594) (lf 1188972293469110276)) (node (lf 3288702993) (lf 9371927859933582409756) (lf 3288702993) (lf 3288702993)) (node (lf 42336231399437) (lf 747686058359308302) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960523) (lf 9224065669270903930894) (lf 7449960523) (lf 7449960523))) (node (node (lf 936845490254913678) (lf 3309947) (lf 137452242026566) (lf 936845490254913678)) (node (lf 105015642841255) (lf 8855364989270316662824) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135158341) (lf 801732003941990438) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672215) (lf 1044913186258354190) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14832345243) (lf 981894683016511560) (lf 14832345243) (lf 14832345243)) (node (lf 12685058205) (lf 8855364996966898057270) (lf 12685058205) (lf 12685058205)) (node (lf 52232909905947) (lf 137447611514954) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578889919) (lf 115459056353306) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 127005875364007) (lf 9371927853336512643088) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377215173) (lf 8855401038958056620110) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827037) (lf 738667312084975628) (lf 1827037) (lf 1827037)) (node (lf 3178789) (lf 9224416962136467374116) (lf 3178789) (lf 3178789)))) (node (node (node (lf 42334217707533) (lf 3318163) (lf 11946278962) (lf 42334217707533)) (node (lf 32439284441139) (lf 7822257243650597011486) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028197556239) (lf 88520216395790) (lf 61028197556239) (lf 61028197556239)) (node (lf 13577380161132323012656) (lf 7748380186566983991310) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 116560313417860) (lf 783705503086960656) (lf 16375513162) (lf 116560313417860)) (node (lf 3825639465) (lf 8043618180232095678508) (lf 3825639465) (lf 3825639465)) (node (lf 9003002018649834406084) (lf 141298385141798) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528306077753) (lf 7305649328194964455450) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14966579343) (lf 1135026961187029027) (lf 14966579343) (lf 14966579343)) (node (lf 12819325103) (lf 9372026953419035902006) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967399051418) (lf 1157560359734657128) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3162371) (lf 9224480007033692536858) (lf 3162371) (lf 3162371))) (node (node (lf 101716168335525) (lf 9371702677753190219800) (lf 101716168335525) (lf 101716168335525)) (node (lf 1468220762757849154) (lf 9372026969911710318676) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 876579) (lf 7748434228663000907788) (lf 876579) (lf 876579)) (node (lf 3457325) (lf 7305793449980110340134) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1089541) (lf 3391803) (lf 1107976775717699622) (lf 1089541)) (node (lf 1351112876781576204) (lf 9371657643955939688476) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 119310502125765) (lf 141296773898254) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781927) (lf 76973196525580) (lf 16577781927) (lf 16577781927))) (node (node (lf 25839664226315) (lf 3244399) (lf 9076743947946906239044) (lf 25839664226315)) (node (lf 11363716799950966136868) (lf 9371927861033094037534) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448525) (lf 10805788698) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 8560172033800502018062) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269787) (lf 900827138461597726) (lf 135255500439656) (lf 1269787)) (node (lf 11585104751533025091610) (lf 9371873826633658515502) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14967038151) (lf 1044942876494856260) (lf 14967038151) (lf 14967038151)) (node (lf 69827243499579) (lf 7231925402294775332890) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10773132750418740527108) (lf 8043483056850111528976) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1548449) (lf 9298140900131284402234) (lf 1548449) (lf 1548449)) (node (lf 14832738461) (lf 7231763265011608305676) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 9076599815166644076580) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1368199) (lf 3162439) (lf 7748515314347014651954) (lf 1368199)) (node (lf 11879702671) (lf 8855274910680699322396) (lf 11879702671) (lf 11879702671)) (node (lf 58829040082955) (lf 1044923633632083980) (lf 58829040082955) (lf 58829040082955)) (node (lf 128108474212521) (lf 6051225688587089690638) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 927837191354318991) (lf 3309943) (lf 1044943972181033030) (lf 927837191354318991)) (node (lf 31339772796967) (lf 8043618178033072422952) (lf 31339772796967) (lf 31339772796967)) (node (lf 1522266157846519874) (lf 90168611127332) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9150688575524852891828) (lf 9530064910) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 102265185861787) (lf 1116988373152940067) (lf 102265185861787) (lf 102265185861787)) (node (lf 4094124061) (lf 9371873829932193398836) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 1157562556476244038) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025498824769596) (lf 891797393581326362) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 30239724216359) (lf 9371765723749927010320) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 9150566955237920948296) (lf 1728707) (lf 1728707)) (node (lf 14967038159) (lf 84671790792716) (lf 14967038159) (lf 14967038159)) (node (lf 3522841) (lf 1044925280483360804) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1812045835) (lf 3490127) (lf 11945984050) (lf 1812045835)) (node (lf 7583703057) (lf 8043537107742221467678) (lf 7583703057) (lf 7583703057)) (node (lf 114912724033677) (lf 1157522970298957838) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929871) (lf 7305649321597894688782) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14295474329) (lf 3506557) (lf 1044950569250865226) (lf 14295474329)) (node (lf 135801968418983) (lf 9371900844932887904296) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771155) (lf 882796795087323174) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310323415) (lf 9530359822) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1302559) (lf 963883583041880142) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 9150539923744552026166) (lf 16980091037) (lf 16980091037)) (node (lf 67626072694811) (lf 14094180434) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881521099733975230) (lf 9224317877447106904090) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1035923583082487942) (lf 5829873772398985314328) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125907840311429) (lf 8855419053356566134862) (lf 125907840311429) (lf 125907840311429)) (node (lf 1826977) (lf 7231871351402665394188) (lf 1826977) (lf 1826977)) (node (lf 3326245) (lf 137449960325156) (lf 3326245) (lf 3326245)))) (node (node (node (lf 81000834017453136196747268) (lf 3473761) (lf 1125997771565678642) (lf 81000834017453136196747268)) (node (lf 1378133375436873762) (lf 9150422816960100646942) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 122609439662223) (lf 1157560353694859278) (lf 122609439662223) (lf 122609439662223)) (node (lf 140753663492272) (lf 9002758783581515202574) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 12282175623) (lf 927820693310300176) (lf 135247849963594) (lf 12282175623)) (node (lf 8120639529) (lf 9372026947921477763116) (lf 8120639529) (lf 8120639529)) (node (lf 52232641470535) (lf 1125991177113255974) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775554793) (lf 90170288537626) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270365) (lf 1117024657037197347) (lf 270365) (lf 270365)) (node (lf 12819292319) (lf 8043681238323460374586) (lf 12819292319) (lf 12819292319)) (node (lf 8389369947) (lf 17248993398) (lf 8389369947) (lf 8389369947)) (node (lf 3227907) (lf 747687703063347236) (lf 3227907) (lf 3227907))) (node (node (lf 128104984289445) (lf 7527172385566955733016) (lf 128104984289445) (lf 128104984289445)) (node (lf 127008023060679) (lf 9371927891819419615318) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876163) (lf 9076599801972504543244) (lf 1876163) (lf 1876163)) (node (lf 3408175) (lf 107763280150566) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 2483134469) (lf 3408193) (lf 9224317884044176670758) (lf 2483134469)) (node (lf 12684992677) (lf 9371702679952213475356) (lf 12684992677) (lf 12684992677)) (node (lf 128107132035269) (lf 738678858970333196) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 115458116829196) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863553039) (lf 3375473) (lf 9003056050843736145988) (lf 43433863553039)) (node (lf 103915996995749) (lf 7895990182247599030312) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027432137) (lf 1157559254988521498) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576213) (lf 9076680867865308987406) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 32437539397643) (lf 981891931754414110) (lf 1126027458379628648) (lf 32437539397643)) (node (lf 138001394393243) (lf 9371909855430677545006) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401673) (lf 1107993271278157892) (lf 5973401673) (lf 5973401673)) (node (lf 13946297033705294348346) (lf 97866870046746) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 99517145063557) (lf 7895918111459421437968) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105529) (lf 8855355999663247949896) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 8559928838321111941132) (lf 8523604059) (lf 8523604059)) (node (lf 3211535) (lf 7748515306650433257508) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2751602693) (lf 3293511) (lf 9002893911361545863218) (lf 2751602693)) (node (lf 12819226767) (lf 7527172387765978988572) (lf 12819226767) (lf 12819226767)) (node (lf 99739700883462732043010058) (lf 1157559254048997388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835670185) (lf 7305604285601620901902) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 26939175854093) (lf 3424633) (lf 1126008766681661510) (lf 26939175854093)) (node (lf 11437260579666835947558) (lf 7600959370658021179432) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 981902380739748034) (lf 11007172644) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 69827109511255) (lf 1125977980356083726) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 119859250970779) (lf 927841584031383587) (lf 119859250970779) (lf 119859250970779)) (node (lf 8389107765) (lf 8043618185729653817398) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 141301337702474) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609606779068) (lf 891797395997245466) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1324087979945549858) (lf 7600959357463881646096) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 46734412128261) (lf 9372081006510169096264) (lf 46734412128261) (lf 46734412128261)) (node (lf 14966972575) (lf 6125057699778824273932) (lf 14966972575) (lf 14966972575)) (node (lf 3391773) (lf 1107975676206071844) (lf 3391773) (lf 3391773)))) (node (node (node (lf 5033385995) (lf 3277139) (lf 1125997771565383730) (lf 5033385995)) (node (lf 16174686383) (lf 8043564129339985739806) (lf 16174686383) (lf 16174686383)) (node (lf 114362968211596) (lf 88520216100878) (lf 114362968211596) (lf 114362968211596)) (node (lf 69826438324303) (lf 90169483231246) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12147990661) (lf 3473791) (lf 1108000964973576266) (lf 12147990661)) (node (lf 16577454263) (lf 8855419032465845207080) (lf 16577454263) (lf 16577454263)) (node (lf 14832804051) (lf 141298384846886) (lf 14832804051) (lf 14832804051)) (node (lf 9372063017957968363702) (lf 1098956382189502478) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10551960982613844549658) (lf 1135020368882270286) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 8523341883) (lf 9298122883533751631926) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139035) (lf 115457378861138) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056895) (lf 9224416956638909235226) (lf 1056895) (lf 1056895))) (node (node (lf 2751782949) (lf 8043483061248158040088) (lf 2751782949) (lf 2751782949)) (node (lf 8412670170696942895236) (lf 9150666037728258162766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810593) (lf 8560036924712169029644) (lf 1810593) (lf 1810593)) (node (lf 3260711) (lf 9076897052742051069988) (lf 3260711) (lf 3260711)))) (node (node (node (lf 95118293082253) (lf 3162467) (lf 891820485741428804) (lf 95118293082253)) (node (lf 133603213631667) (lf 7896107270340352737310) (lf 133603213631667) (lf 133603213631667)) (node (lf 122059751022734) (lf 747686059164614682) (lf 122059751022734) (lf 122059751022734)) (node (lf 16846332147) (lf 7305712371992677990414) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429708423) (lf 756688304778575896) (lf 1126035154961088586) (lf 14429708423)) (node (lf 12416639129) (lf 7896026214343152943150) (lf 12416639129) (lf 12416639129)) (node (lf 12618104422856315822150) (lf 141299190153266) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9445854497302812229816) (lf 9224110711864247484442) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319069) (lf 1144052856904466556) (lf 1319069) (lf 1319069)) (node (lf 17114325151) (lf 7896134307331279798330) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 135250735710318) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 747687705479266340) (lf 3293443) (lf 3293443))) (node (node (lf 1044931881915957412) (lf 9372026936926361485336) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 127007486173319) (lf 9298276023513268551766) (lf 127007486173319) (lf 127007486173319)) (node (lf 133056343867586) (lf 7748515293456293724172) (lf 133056343867586) (lf 133056343867586)) (node (lf 3162419) (lf 9224254833649393369126) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 286731) (lf 3391797) (lf 9002902911963730853926) (lf 286731)) (node (lf 12483674284) (lf 7379409283991684235292) (lf 12483674284) (lf 12483674284)) (node (lf 8486466157489704943750) (lf 9298276025712291807322) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443547813) (lf 891789696999931916) (lf 16443547813) (lf 16443547813))) (node (node (lf 918820095555379332) (lf 3342691) (lf 107759522103364) (lf 918820095555379332)) (node (lf 133053390700723) (lf 9150512888952648220702) (lf 133053390700723) (lf 133053390700723)) (node (lf 5436465169) (lf 1157533966220705818) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 801718806379905038) (lf 16577880243) (lf 16577880243))) (node (node (lf 117659959279768) (lf 900827138327379996) (lf 135254024044626) (lf 117659959279768)) (node (lf 12416524441) (lf 8855337970971087274030) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631495) (lf 141299190448178) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979483) (lf 7748380193164053757978) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 417827) (lf 6862873421732043227152) (lf 417827) (lf 417827)) (node (lf 1564861) (lf 8043735281518988918842) (lf 1564861) (lf 1564861)) (node (lf 14832853197) (lf 1157562559563251828) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 7305712384087305895972) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 137450094542886) (lf 13221601413)) (node (lf 1433647) (lf 6862999529118679597084) (lf 1433647) (lf 1433647)) (node (lf 1044953874296258756) (lf 882794047046451212) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1621361844068098088) (lf 9076842996352382992396) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 9961593105864873598986) (lf 3506545) (lf 135253084520516) (lf 9961593105864873598986)) (node (lf 16443154611) (lf 7896026211044618059816) (lf 16443154611) (lf 16443154611)) (node (lf 16174948497) (lf 747687708901818404) (lf 16174948497) (lf 16174948497)) (node (lf 139104664461525) (lf 108861181181966) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10404369013426501156891) (lf 954855485616750627) (lf 137455463252086) (lf 10404369013426501156891)) (node (lf 12550824091) (lf 9372080992216517935150) (lf 12550824091) (lf 12550824091)) (node (lf 5973385241) (lf 1157552660871446598) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663513274) (lf 7305793443383040573466) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 125906229436549) (lf 9150341744470226436112) (lf 125906229436549) (lf 125906229436549)) (node (lf 1597507) (lf 9150512912042392404040) (lf 1597507) (lf 1597507)) (node (lf 8523604047) (lf 9224011624975863758860) (lf 8523604047) (lf 8523604047)) (node (lf 3440913) (lf 891802891139465252) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4899151889) (lf 3260747) (lf 8560181060790966075442) (lf 4899151889)) (node (lf 3288719377) (lf 8855419025868775440412) (lf 3288719377) (lf 3288719377)) (node (lf 44535388921925) (lf 725164211931660302) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052579047833768) (lf 693632415322816526) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 97316511015053) (lf 3219847) (lf 13288456262) (lf 97316511015053)) (node (lf 12416639143) (lf 9371864816135868874792) (lf 12416639143) (lf 12416639143)) (node (lf 48933972369477) (lf 1157560355171254308) (lf 48933972369477) (lf 48933972369477)) (node (lf 1684415537923153974) (lf 9076743918260092289038) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 10478164998020239958028) (lf 981886979388424227) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685107373) (lf 9371864823832450269238) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978123) (lf 141303619682378) (lf 67626206978123) (lf 67626206978123)) (node (lf 69826975227999) (lf 1107970178647932954) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 127005875314855) (lf 8855364976076177129488) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953868503918561476612) (lf 9372062994310682837068) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1056857) (lf 7748371178268217606156) (lf 1056857) (lf 1056857)) (node (lf 3408159) (lf 9224317882944665042980) (lf 3408159) (lf 3408159)))) (node (node (node (lf 15944059559941) (lf 3539285) (lf 127555295051826) (lf 15944059559941)) (node (lf 16174686377) (lf 8043600158137004769310) (lf 16174686377) (lf 16174686377)) (node (lf 61028331806735) (lf 1044923633766301710) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503584176538449985582) (lf 7231871352502177021966) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 116558702772356) (lf 711647908310794256) (lf 1108013059601662026) (lf 116558702772356)) (node (lf 3825655849) (lf 9372062974519473537064) (lf 3825655849) (lf 3825655849)) (node (lf 16443449557) (lf 11141390374) (lf 16443449557) (lf 16443449557)) (node (lf 2039929) (lf 6125057707475405668378) (lf 2039929) (lf 2039929))) (node (node (lf 14966579355) (lf 981902379597906006) (lf 14966579355) (lf 14966579355)) (node (lf 8523341871) (lf 9371927874227233570870) (lf 8523341871) (lf 8523341871)) (node (lf 1126021967399051474) (lf 17248878696) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105597) (lf 1107970178648227866) (lf 2105597) (lf 2105597))) (node (node (lf 7046766629) (lf 7600770210677578252312) (lf 7046766629) (lf 7046766629)) (node (lf 12027664488512367419458) (lf 9150566961834990714964) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1712289) (lf 7231925394598193938444) (lf 1712289) (lf 1712289)) (node (lf 3375405) (lf 8560090982201348735014) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 11140677670) (lf 1597573)) (node (lf 1417261) (lf 8855148809891132719132) (lf 1417261) (lf 1417261)) (node (lf 7047028807) (lf 9372063014101892137072) (lf 7047028807) (lf 7047028807)) (node (lf 15638257863) (lf 945832893065281548) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046286980976582788) (lf 3342697) (lf 115461874925636) (lf 7527046286980976582788)) (node (lf 64325524299827) (lf 8855419026968287068190) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965257) (lf 1157540563290570778) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 7305793436785970806798) (lf 2007157) (lf 2007157))) (node (node (lf 1261056277933719577) (lf 783713199668355102) (lf 9224471030620763357266) (lf 1261056277933719577)) (node (lf 67624059232307) (lf 8855364992568851546158) (lf 67624059232307) (lf 67624059232307)) (node (lf 14430134471) (lf 891820489163980868) (lf 14430134471) (lf 14430134471)) (node (lf 68727731871803) (lf 9002758790178584969242) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10773132750418941878306) (lf 6198808649475800924176) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 2105535) (lf 9371909862027747311674) (lf 2105535) (lf 2105535)) (node (lf 16980353237) (lf 6051171644292049518604) (lf 16980353237) (lf 16980353237)) (node (lf 3178761) (lf 97867541135396) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1171591) (lf 3260741) (lf 9224471006431507546150) (lf 1171591)) (node (lf 11142112670088899641358) (lf 9371765730346996776988) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 43435877294091) (lf 76974471593996) (lf 43435877294091) (lf 43435877294091)) (node (lf 128108608430249) (lf 137448349712396) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 783713206245908614) (lf 3211639) (lf 9224471022924181962820) (lf 783713206245908614)) (node (lf 16443154597) (lf 9371765736944066543656) (lf 16443154597) (lf 16443154597)) (node (lf 12470404365078758056002) (lf 891802896977936420) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 9298276040563618513108) (lf 9224263827654508593166) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 120407194837147) (lf 927837185984806947) (lf 120407194837147) (lf 120407194837147)) (node (lf 9224227824150620029082) (lf 9371864822732938641460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384981) (lf 141300532625478) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 882790196742488090) (lf 2072701) (lf 2072701))) (node (node (lf 1026919682362613892) (lf 7600842263873569800208) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 680003) (lf 9150548940839411433544) (lf 680003) (lf 680003)) (node (lf 14967070927) (lf 7231817308207136849932) (lf 14967070927) (lf 14967070927)) (node (lf 3424537) (lf 9076689887159191650340) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1188989886728896516) (lf 3457357) (lf 9076689894855773044786) (lf 1188989886728896516)) (node (lf 7583703085) (lf 9372026939125384740892) (lf 7583703085) (lf 7583703085)) (node (lf 100344237589254090412032012) (lf 747675612126429198) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8255266891) (lf 6125057700878335901710) (lf 8255266891) (lf 8255266891))) (node (node (lf 936845490254913676) (lf 3391869) (lf 1098987168515080262) (lf 936845490254913676)) (node (lf 12819292339) (lf 9150512894450206359592) (lf 12819292339) (lf 12819292339)) (node (lf 12544308438262711230546) (lf 1157522971909570598) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204444672183) (lf 9003056021156922195982) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 103914386186381) (lf 981896874993221667) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091061) (lf 9150512902146787754038) (lf 16980091061) (lf 16980091061)) (node (lf 52232909840411) (lf 141304022384714) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578693311) (lf 945840591525789722) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 127005338427527) (lf 9372026932528314974224) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111478853765) (lf 9150548944137946316878) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827033) (lf 9002749775282748817420) (lf 1827033) (lf 1827033)) (node (lf 3195173) (lf 11006754852) (lf 3195173) (lf 3195173)))) (node (node (node (lf 42334217805837) (lf 3375457) (lf 134152364916786) (lf 42334217805837)) (node (lf 11289668611578937106466) (lf 7896044219945569435678) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 61028197523471) (lf 141296774529038) (lf 61028197523471) (lf 61028197523471)) (node (lf 111225898279995991730552880) (lf 8560036925811680657422) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10671562887) (lf 837748700024881168) (lf 16509747274) (lf 10671562887)) (node (lf 3825639449) (lf 7527172396562072010796) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 1157559255793827878) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 738675006250450970) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8191210140627843104910) (lf 1144034160575987747) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 9298276005921082507318) (lf 12819325087) (lf 12819325087)) (node (lf 1126020867820241050) (lf 1157562558757945448) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3187075) (lf 6567788577942053109796) (lf 3187075) (lf 3187075))) (node (node (lf 128104447402149) (lf 7600842268271616311320) (lf 128104447402149) (lf 128104447402149)) (node (lf 118211393167559) (lf 9372062998708729348180) (lf 118211393167559) (lf 118211393167559)) (node (lf 194620672196642) (lf 97865930522636) (lf 194620672196642) (lf 194620672196642)) (node (lf 3506477) (lf 882796791396335654) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 106501) (lf 3522875) (lf 1125991174495617062) (lf 106501)) (node (lf 11068316686594672459788) (lf 6862945485923151052828) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 128106595147973) (lf 141301337702433) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1098955282677579788) (lf 15503777959) (lf 15503777959))) (node (node (lf 43431850270731) (lf 3285391) (lf 9224317900536851087428) (lf 43431850270731)) (node (lf 101716973740197) (lf 9372026940224896368670) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448521) (lf 17248239642) (lf 14027448521) (lf 14027448521)) (node (lf 68727329169461) (lf 107761669537806) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 17044376608779) (lf 927828389891694622) (lf 137454523727976) (lf 17044376608779)) (node (lf 12685107379) (lf 9150539919346505515054) (lf 12685107379) (lf 12685107379)) (node (lf 16577650887) (lf 1157552660737228868) (lf 16577650887) (lf 16577650887)) (node (lf 67627146502203) (lf 7305712378589747757082) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 99517413531813) (lf 6198817656675055681552) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105533) (lf 9371927876426256826426) (lf 2105533) (lf 2105533)) (node (lf 16980353181) (lf 7305550241306580729868) (lf 16980353181) (lf 16980353181)) (node (lf 3178765) (lf 9224173767756588924964) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1630343) (lf 3211591) (lf 8560172053591711318066) (lf 1630343)) (node (lf 97318524477583) (lf 9150422815860589019164) (lf 97318524477583) (lf 97318524477583)) (node (lf 58829174300683) (lf 9395511308) (lf 58829174300683) (lf 58829174300683)) (node (lf 136905372803273) (lf 6125012664882062114830) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927837191354310790) (lf 3342711) (lf 13288161350) (lf 927837191354310790)) (node (lf 34638307680295) (lf 8855274917277769089064) (lf 34638307680295) (lf 34638307680295)) (node (lf 120410953392339) (lf 141298250629156) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298262528114529304756) (lf 78072708153358) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 119857371906203) (lf 1144009971319816227) (lf 119857371906203) (lf 119857371906203)) (node (lf 8389107771) (lf 9150566944242804670516) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 115454224449569) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245789) (lf 7748524308352129875994) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10846928735012546469922) (lf 7379535378184181071888) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1613893) (lf 9298239987019668127816) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 693631315811188748) (lf 17114587351) (lf 17114587351)) (node (lf 3277083) (lf 11006459940) (lf 3277083) (lf 3277083)))) (node (node (node (lf 5033271307) (lf 3162451) (lf 97863917453362) (lf 5033271307)) (node (lf 11879702701) (lf 9150341752166807830558) (lf 11879702701) (lf 11879702701)) (node (lf 121509793800333) (lf 882794047180668942) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574799) (lf 738668409180684302) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12147957893) (lf 3539325) (lf 14093533258) (lf 12147957893)) (node (lf 16577388723) (lf 8855401018067335692328) (lf 16577388723) (lf 16577388723)) (node (lf 14564368595) (lf 891803996489564198) (lf 14564368595) (lf 14564368595)) (node (lf 140204310323383) (lf 134149948997646) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 34636696870927) (lf 981897974504865827) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341815) (lf 9371900852629469298742) (lf 4228341815) (lf 4228341815)) (node (lf 67626072629275) (lf 17248698450) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153061709118423230) (lf 127553684439066) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1035927981128999046) (lf 6198808653873847435288) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8412670172896167502018) (lf 9150566958536455831630) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810649) (lf 7305658327697637818380) (lf 1810649) (lf 1810649)) (node (lf 3162407) (lf 1098968476817408036) (lf 3162407) (lf 3162407)))) (node (node (node (lf 86321394720901) (lf 3490145) (lf 891820483325509700) (lf 86321394720901)) (node (lf 102816619602099) (lf 9297996769550045495326) (lf 102816619602099) (lf 102816619602099)) (node (lf 122059751022790) (lf 1125988427059118094) (lf 122059751022790) (lf 122059751022790)) (node (lf 140753663295664) (lf 9076545759876487626766) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 14429659271) (lf 981863889644052496) (lf 137447141654602) (lf 14429659271)) (node (lf 8120639513) (lf 9372080991117006307372) (lf 8120639513) (lf 8120639513)) (node (lf 65426781003847) (lf 1157562554328760358) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775456473) (lf 738675008666370074) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 270361) (lf 1144046255204073507) (lf 270361) (lf 270361)) (node (lf 17114325175) (lf 8855337977568157040698) (lf 17114325175) (lf 17114325175)) (node (lf 6241869853) (lf 16778535034) (lf 6241869853) (lf 6241869853)) (node (lf 3252619) (lf 7748380198661611896868) (lf 3252619) (lf 3252619))) (node (node (lf 128105521160357) (lf 8043681219631762702360) (lf 128105521160357) (lf 128105521160357)) (node (lf 118210990497927) (lf 9150666042126304673878) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990887) (lf 9224173754562449391628) (lf 1990887) (lf 1990887)) (node (lf 3440943) (lf 882796793812254758) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 4630618117) (lf 3440961) (lf 127554489745446) (lf 4630618117)) (node (lf 11611185293) (lf 7379472334386467536924) (lf 11611185293) (lf 11611185293)) (node (lf 128107668906181) (lf 1157515273583230988) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 945832894944395276) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43433863667727) (lf 3408241) (lf 9076843027138708570180) (lf 43433863667727)) (node (lf 12685058227) (lf 8855220874082240544808) (lf 12685058227) (lf 12685058227)) (node (lf 16174948557) (lf 1107974029354909722) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028053) (lf 9224254820455253835790) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 50029725442059) (lf 1080950779503992862) (lf 16375513198) (lf 50029725442059)) (node (lf 12819325107) (lf 8855419035764380090414) (lf 12819325107) (lf 12819325107)) (node (lf 8120901719) (lf 1126007669787672644) (lf 8120901719) (lf 8120901719)) (node (lf 13946306040904549089338) (lf 801725403449671706) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 125906229469349) (lf 8043492064049366286352) (lf 125906229469349) (lf 125906229469349)) (node (lf 1450145) (lf 9150503904843137646664) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 78074720927756) (lf 6376087583) (lf 6376087583)) (node (lf 3244303) (lf 107763145932836) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4899086341) (lf 3342663) (lf 9076680887656518287410) (lf 4899086341)) (node (lf 855780697969049742) (lf 7896107269240841109532) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 99740291179273090748661770) (lf 1107974028415385612) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150666052579048063176) (lf 693632412906897422) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3288473615) (lf 3449251) (lf 115462009143366) (lf 3288473615)) (node (lf 93696104730989123407855654) (lf 7896107275837910876200) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1089988771796639938) (lf 17248321572) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 69827109511223) (lf 8560235084195285319694) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1286173) (lf 981884780365135907) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 9297996782744185028662) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 127554154201162) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609204125884) (lf 9002902905366661087258) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1324087980348203042) (lf 7822320286348798918672) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 11953868503918762827842) (lf 8043735291414593568844) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 17114587295) (lf 6567779557548658819084) (lf 17114587295) (lf 17114587295)) (node (lf 3440925) (lf 1125990074983989284) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1155085) (lf 3293523) (lf 8560235103986494619698) (lf 1155085)) (node (lf 11879686313) (lf 6862999530218191224862) (lf 11879686313) (lf 11879686313)) (node (lf 120960239378572) (lf 141296774234126) (lf 120960239378572) (lf 120960239378572)) (node (lf 69826438094895) (lf 738668411596603406) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14295474309) (lf 3506559) (lf 1126015363751493706) (lf 14295474309)) (node (lf 16577388711) (lf 9150566937645734903848) (lf 16577388711) (lf 16577388711)) (node (lf 134704470319301) (lf 945847192018108454) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372063017957968232630) (lf 1107963581578461198) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 86441664369572614550798350) (lf 1144027563506122787) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228309039) (lf 9371909859828724056118) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356819) (lf 141301337931858) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056893) (lf 10335666202) (lf 1056893) (lf 1056893))) (node (node (lf 57727112241189) (lf 6198817661073102192664) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 9372026966613175435342) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1777873) (lf 91268860657676) (lf 1777873) (lf 1777873)) (node (lf 3309863) (lf 9224471005331995918372) (lf 3309863) (lf 3309863)))) (node (node (node (lf 112710479126669) (lf 3195235) (lf 9076689904751377694788) (lf 112710479126669)) (node (lf 102266796671155) (lf 8043681222930297585694) (lf 102266796671155) (lf 102266796671155)) (node (lf 999913480378695822) (lf 1157516374034399258) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16443662547) (lf 801718803963985934) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905055) (lf 981868287690563608) (lf 127557442535506) (lf 14429905055)) (node (lf 16711622839) (lf 9150404811357684154414) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748167) (lf 1157540564901183538) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302006923448) (lf 6567788572444494970906) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319065) (lf 5756068777307456864272) (lf 1319065) (lf 1319065)) (node (lf 9371806279240076607646) (lf 8043708259921224646714) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369933) (lf 141303753916526) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 9002758795676143108132) (lf 3318163) (lf 3318163))) (node (node (lf 1044936279962468516) (lf 9372062965723380514840) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127008023044231) (lf 9372062999808240975958) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443580645) (lf 107761535320076) (lf 16443580645) (lf 16443580645)) (node (lf 3195187) (lf 891803990651093030) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p38908 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49067e385531f7d48fe4688806a47b080401c8428a4770a541c2880711a2207291cc36b06da485601c9214a46f18041ee523584720832919c68b050d48c60cb8224a45f18f43804c1f983e30741d2522d86d60832665ccc919960e92915c147052a1efc914c8bf1011489e34185fca44b19f42fe5223832e0d2c15852218c2217f290fc34b04be0e9290ec60908b1486e1e4842aa433164c39f5217855207b40d751ff876247fa90ac61703b1484e1518284a4230a8c072520f8d1617f23cec79d118e210a89ad1350fb1216e5b3885a919b21b4466520d8f3e20e2905d139108548261a19202a40f1f6c3cfc8b10f3d1d2e194820c8b4f1d742d3874aa40b1d743a552038ebe160c1c28147103a480646887bca3ff1384260477b800a000409587b70ef6211c22151fd91a2227a8d0c85b181722c44644b9b843e021255cc6070bf92ade15781b08e2f46b40dd471390fe17ba386c55523b51c2e3b387650e161c34389871718152ac63b5876915722ac430e8ab68e231a148d0470b8ece1d943888b970e162e6a388c7110e0a2e528fdc86d107945fe8bf84428eeb1dd400551f9a30a1f5a8efc76b0ed2477a8fbc00b0eff1dfc3be51f5888645741f447838f061f828f9c7e107da47c63c1883ea3df20dc1f651ed875e47628f5c8c70f3947a628780370215479e26280eca33f06148cf81bea32f061415d919716d547961d581850ed61da431f86410812076c1f481bb23c720f443687dea38f1ffc3b987d9238d47860aa810a96d31dac3b486210c462da28edc3af23b5477e310862317ed477620783e8a3b713dc8ecc3ed096a475e41b9135918e21625b3c8b11089217e3b38765226a1ca439285f30bee17ec33e86830d121a2c5b3885f1a0947561e3919190521dbc3b6c76d0015217e2ed85e109da0e3c0d9839d05c20c346ab8d7310be35d25aac21f0361217e1d787690eca2dac15d88030efe217c5aa8d189a8f00840ca4b679aae0c345b3885f0efe200c6ba8d0516d706148c84b6796ce46ac6824b67875e0c348ea838f03660e7417081851aea2d9c2588d731a0a1dac3b382750ffe1dcc45786cb0d921a448c1865316d52d9e18687651a8e46c435e8b671a86154c64b4d4789de0ebc2f285d308ee11f40198405082e351c6458c810c9a46926a3c1b3073a0e8410091d71a8e35ac2a981e51551475e1d7876b0ed21d948eb8b6316d22dc42a98653234a33f28ebc7650dd21af46a0855316cd47560d9838f073a0b840c287691a0e357c6bd8d7f057609d43ff88030ee61dfc457885f23aa475c27784f71a5e00dc2028417228635a43748b62a3af357c1d78d7f0ed61da43b385e10ba61b2425886e90d2235a45ae863f082e14628eacd5f075e35ec3b487650bc2176c2768d1b16ab13342588b550d7a2d5a3eac7830fa9474e0ef8883875e1da43b385ef10fa220c3b7877b0f9a21740c984b30512131435951358bb6174c89a8568a3a31a2c8e7c3290e4d47361d784b2a397456442b514b8016452c0ca51c981c6004a5a6c65f0cb22d328e3c1e50379454e0c29152a38b13dc8be51c3875e1a4c348827322c612ca8e0c86d10bd46fe0368c38a37346e42f751bd875e1a5c8ddc5ef096646e644191b7912e21728dac029036146ce1d5840f07d546c63b587690eca2dc45b48657169d46be20b863ea35b17bc3ec88c710fd46ae15d8d74a35300ac009517d875e12d413a916390be21b44015153845606fa89ac54303661d9c3b2839d071e0ed43448727061a0ca48be91a105c244d48a99162a34f077c0de5163a26e350c8d39163234a32828d3c64d1ae1458e02e9163088646946bf84691a6546960c282bb230717bc8c18274a26b06cc1c7839d23420b841da8543030a341c67e83ad0c9a454c8b09134a347009c00951a18ed21d9428886daa2fb1d9c3b286890e4e0ca468286890ece1d94393854322fa35c28cfc7d90ee61ffc13a519d805203b28cdc5f10ed61da42f285e10c1e108c32451998052004a8cbc1bf232b44e43ff519384e21ffc3b987d90379464615d8274a317220c2f7517da2fa350a8c4c7fd230b23143e6517d8be20c341da81b3030a0eb4326918b231211148c291911872113468c802d22f946461d0838f004a087c0448209047e463e0548012a30b17c465f91851ae646368c391830bdd462e02e8c96a3130eb40c29168a30f0a441394797918a1e5a8c2c7690ece138c35751839106200644b8800a30311048bfc00b108a22c43ba517d89c20f7a8bdc60d1afd45e63618b24a2ef1b0c8bac6c117c145ce3b48767054a1ac28b7c05d22dd45c68b08442a2df17bc234888522db110c8b5c86d109132de65b81df1a8145a68b08440a2cf1dcc3ec81baa2cb00cc0095163830a45863bb8844a2bf0fb48aed1451085456e4209159918a20a28abc7690eca143436d5155875a17ba8a9c0370a1e12fc084915181b2004a58fc3ad0ed61d9458f8b210cae110a8a7c02f0025453615386b0a2971f34462876ca29317bc1f6914790fe45164638836a287326c6a285531abd1dde3bb9141910217ba57cc7690ece2be45888693162544fe5ed865917a944f628784c2a27722c44405139918e1f6289bc3ab075a348289acd07190233f467c83ad0c9a44ce02e8469088544c60c281be84df061c137512f830e09c2257c3af095d) (ReplayFast.packedGroup 6 0x1d9c5e48157138601f4522808d0b060d0c0cb8b2f05e20a560ba922a80fb023c012807d1ae6181c55b415782ae0abc6b941578ed61d945e2849304aa05e4047805f03121da45e3876717921d6c597833d05e22abc4fd8295100e20243c287870f4a20743df80c5070a055c9478a4482af02443b487670eca0e8c0a480d524d21acc541815719392abe3b48765178e14b4178876717920cf40bc8189052a201c3c287ad021d023e3b48765178e1dac5e28aaf0c3e2b1c0478b450332066c3b48765178e1dac5e2861d1742254430d85e50bc210ac1ef84eb1ae546ae2f285e107420e7491e4b73807208025a2c08f1ae626d630382af2369023e3b28769178e1dac5e28aaf0c3e2b1c59589c30ece2f243498691165e2f0c0cb819d15e2023c4da4b2b8bca0e8c1d080ce955f1da43b28bc70ece2f245578b2f168a2dcc5958a451ae603843488bc296e7359c5758765155e2cbc30187690ed61904306839d071e0a8c170808116e334148d58cea96db1d9c3b282bb1b162d7e3938b57865a217a5a2c765155e0abc5974b2b8eca2abc59785e507460e840cb819d15e2033c04789c295d7180c3b587690c2207bc3204aaf9ace180c3b48765178e1d9c5e4876b073a0e3c14486931ae645cc3588d050bee19ec3208d7503de28be67582e113e30aec040487d90fa17ba4dac0e1148925163c488a2914300c406646b98a5a4a6a047c13f041e01a40478c388c9319242f886468d671ae42f986b2913f0094009448f874206de1ce820081031d943b58b6d036e2d14247876916e218740408aeb0eb6093c33888a10f0e1ebc51789f105ee05dc294810e81031d9451789f116ae1dac5b6876916e206dc5a2861d0ece2dcc4a285e507460e841ce8397113e1a4c59580811ace26d411280e301c2004c043804b019a2abc018926c936b1dac3b481a5032e192244fc89f1ae502063b28a2f13e206dc5a28047010226d2517c89f16ae1d943b48b710ece2dcc6b986932511227e5ab87650ed62db43b48b71036e2d1430e848f0ece2dcc3ad868f16be17fc31f85f70d624a94575824f068219c444f8785119e1cd42c180e1145d4a965af85ff0ed21d9c3b581b70c7e17dc35886110c920e74936528981b62caa5abc7670eca2dcc3b48b7116ae1a440db8b5f16a635ca5afc7650ed62db40db8b450ed22dc430e8d6696a71dac3b487670bfe1abc4a1c5f70c7d25061dc8d18836f1d944a0876916e21dac3b38b73128a17942f081b712862d5c3488d73168e10ac2118d190c1e17fc320801b0d721abc0ed82890d02341413887fd055e1dbc65f87cd03252d1e3028b0180560f7a4a1c7650ed62db40db8b4709161d9c5b9857f0ed22dc43ad85e50bc22d7c1db89430852186c9448b01136a0954338889f0f0a2134229806b145e03842758b2b0d2635ca580c7650ed62db42f283a30742033405480ab16022d4c32d8d70a5132d7c1e7928892872d7c1e7894296bf1d940db8b470bca17841d183a1084600dc5af80cf187226d4035928901be28ba5afc0230bc217942118943806e4a220dbc765128a17942f085db036e0f2492f84630ee7008c1e5c037002506de3b3876516e61da45b88b570d221dac5b681b7155e187c2228d671ae617fc3b941b78ed21d9c2f285e107420e749528d73036e186c215820307920f2c15786b8836f4a946b984450bca176c6b386350ee60f240db84628ee710243b2894112861da43b385e10ba61ae435782890cf619fc3408d751aae341413887fd0ede20a43b98d19082e34ac28c84f716bd1dce00d83c2836f076c22284090eca250c2f084c50792497c68c801b078220a4415876f0ee61f5c3c881b70eca2514953c023002506de2048765128200cc01c83f3009e31ac6758b53013a06da952c7650ed22dc43b38b73128a17942f085db07460e841ce86910d262d5c59583c924be03842318023002600cc01c80cd24da02121fbc3f700254a8e01a8012a543456441a529f8aae34f294ec255092619c294dc3430b061bcc39a88bb2533234446740818bca0e8c1d08080a52f466c32040818102033a94ac4cf248a22ea949c7d3106321b441847b58f1a1ed2948c2af0d614a3e2c18146a51b17bc414928b918a21f2944c765128a004a943c397071e217c19752738d1249ca942c68b06560a1a941c5f3050d4a061d6805b087d49fe69a84691b0545ce303868122e549f625a885d8016217444b8778a4f7058c09b52798bca1784013842aa4ef013c3eb878f918a1e3a93ad1ad037d49ce3b387650e4a159442f51f18fc247c41f552718a1e49aa937c03724d549b612f819703f149ae1d98406a4bf127492f5249a492051a921c20103fe097c9215269871e174c0b752678c020f7a46cc5cb0e9223644375265a4b215a2931c609035d498630181ae93c3027404d89e0a4bf0f24211524f876216bc92e924e8cf31dac33c525d8b0a161c1ef49e793ce02644f7525b903a0e12927c497249e17a292cc4bd097e1a242b64a7b94f6027404d8a5894f729ec04c8b04a4af07e4101861103b149561d883dca4a7065c10152518cf61b72927c41508f1493612c82068dbf1b7c2fb86e2a49717ec009487b8f1a21ea45ec787117949262e587bd11a221c2923c8d10fd14916468886290ef1e2c43b85caa487181c0d8485190f2214246cc8db11b1)) (q (ReplayFast.packedGroup 6 0x33c4e7806b12a22f1c4a08201040600d48cc4bc78bca1784215802b079203b25e2c61b0eca1da43b58c0f05e21d9c60886930686160c1d0839d052a062410181e715c92ee617881750a5a043a5d0c7690eca185416a86870db91f9645287e496a7008c10f81ac8af71d9c3b2876b1822160c2bd8a4f01c22fb2557c7690eca494240fc7690ece137c33f86ae8f5f22fc3d7478b903e0e1203fc7650ed6008c03f8b528aff180431f40c3838608fa03fc7650ed21dac60780c313fa0bdc296876718221d6c5d085830af615fc5278bed00fa038403f8b3b139e1a4c3c586f30c36011c0228bb923562b923c5c17711821e2c5574bc397da038459d4bb18aae30125d0c7650ed21dac60780c313fa0bdc296817700be1d9c608875b0bca174c1d1802f006e043c3d687af0f0a1e1c3de887313f2293c0a49269152e2ec42e585a917412ec63b2876b0bca0e841d180cd139e174c2438ba188f22f7a061c05f0ece1d943b58c110ed2303c3ad85e507460e845d080ef01ea03dc0178b47152e02045fd80cd149e05cc17583610a3e16944e785830686482406192489743008c3b5876516a725e400948138ece1d943b58c110ed2303c348869317da036c59d478d91860b043c688129017236c4054b478ece1d943b58c110ed2303c06a87a517da1a443b287690ed6303c07a80f701021b7c5fd86c11b092d1646087b390f21eca597cd271a8211a46b44af78062004a4fcc343028d25063b58765128218744fc49418ed61d944a08bb895d30e841ce9252958b172c062878910e92ade4e1886e94831ebc45f88728f131e243d44a2f88d22f824e1c8db0f8922be01592669053231c45747798622460a3b7c183030e32aa138c1870ed21d9c3b2867b0db61b7435884ef05660a24258916304e11ae63bc800a896706148c940ab81560bd61d88ab6815702ac2598d190d7217842f2842309661da43b383a1073a0bd410182af0c0e1acc35884e30cf61dba35cc4110d711dbe2e985e10a321d945d885299a56355c27b8d74896717842f284230ed61da43b385ff0c9218fc56385f7252102ae29485ff0c1e1dac3b486410c7e10241d989c31a3217fc05587690ece12cc35891c90d5d12ce0ed80ab09660a24157818707420e5c65f801b03261f343b787fd04e60c34009820b00460892259c67f0cfa0ea43b487670d6613146ab8d7900360f14414876f10ae12cc2a88d42938734143b48767138527fe6828d75073a0e3c5174529876602ac29489ff143b035c00949ff8ed21d9c8a886b285eb17942f0842b0ed61da43b282f51ace303c5dc89f98c462b924f6c607035d14a61d983a1073a14a48cc82028a5317942f0842b15e20bd62f285e108561da43b28d671a3210444a08bba81571d942f285e107420e740088ab705ea10ac05580390402359c68c8ceb03ca104456240ab80222adc17a80ab0f4a0e841ce8529006a0802294c5e50bc210ac3b28af10a5227b46b389418c3e2b123d2c7690ece035406986b285eb004455b80ab0bca17843d28037084502ae17a8011156e00343b587690ece17942f083a1073a02ac15786070d6206bc01b80350bee0804450c4230c7d02ae006807d0156021c3f440ab8ece1d943b48c130ed630442f285e107460e8445080cd15d200cc05480ab0c3e108c5938be30c92196c6b447e98ece1d942f283a307420e5c067822513a646fc57b42f580222adc006868f00fa1da43b285e50bc20e8c1d0839d05ea039c0768035055e07e401b802f01ee03d421180cd01022d4c4fc8bbb12822fba17ac011156e003417a80e5006a00343b587690ece17942f083a3074200dc01780f701ea108c066808113fe17fc3f449ff8bc21794211868f0ed21d941ce924313f22eec573804913a127e62f085e508461dac3b282eb13f227b45728049139d27e63b587650eb62ee45628a411762187c28f929a85eb004455b868f055e1ab406d803505e927b630e8d170d73103469345298ed217842f284230eca14a217ac76b0ed217942f083a1073a07e417a929708550bd61ce83a103f21da43b282f50a532eec4ff804b15cd0bd61ce83a103f22bc43b587690c921d943ad8529158a29044fc82f50c3e1ae2294c39d074207e43b2875b0a52187465d8ce303ba28744f682f725352bc63b5876513fa2b940258bb88f4b17fc3b587690ece2d4c31f80e10f492b1e3b587690bca17841d0839d03f2108c308863e956f13ac5a34aaf8f66043a450c5e507460e841ce88a103f1291616f86de811f0f1c949819280fb01f45228765011d01f601a807d197e1d941d0839d155d270e340914c92a3291403e876507422cac4e18951002630e465f839d017631ac0188aaf83f233ac0ee8ac6950708ec0ea4a4580460e741d0807d0eca2a0c56381f9001a17942ed83a3072e08940678af1138630e403480bb148a31ac0a9823b040e04b40574a8380fa1d942f283a307420e5c0118225019e2bc44e18cbf1872062c0348b2f01ba2912403c3a1073a080a047c951002501f63b28769178e1dac5e2808f004a01f4563861f100e06b43018d6693f70f94404d1470bdd201e10f808e8fd318fc3d2c5f70d61085e1278341042e19c40abd1fd0fd101f604780250eca1da45e38767179201f43498691165e2f0c0cb80e1011901f6047802500be06243b48765178e) (q (ReplayFast.packedGroup 6 0x17ba5d8c285170b00bc0b180131707037409a4b4789de0fb2571cc0d15c6188c5db4b458bca17842144b3f8ece020459e8707167d2cee38a870f01852c9e0b1813c96432bd45ed870917b12bfe6b884691a552bd63b3876516fe2e143838b8292731d9449c85ee95e317942e9861708ed2ba632f865b00fd2b9664d85571b052ade44091548e2f061438b4a858eca0e841c78c6f189231e4234855718b6185c309823f18ea1d0c03f865b1641296e3b5876515122a1432c8a5a952f257c2f74a95960a2eac32c8ba494f329ec4de469d8d3a1a9c2fe4a4f8b621d62526caff22f22c6a213c4a704d20332212c4250bbe109a520c3550e7928ee24e85870bd119be3b1866e942b1d9c18286a10df927f61a1873293f317342e8845e93a714c42da84970bd1114e1dc848908a525f601780ae92f3172c55b81608b0300a4930414782f201ac2c08146919f19fc1da84e309811ea617b852d0b96290408740c3818600bc3b28767119e25e44be87a90025233e3b3876512fa008c46749cf8d061c9a4bcc02b0ece1d944be88cf919e004a4a8d1f10379233e01780c290c708ec10647e98ed61da4307857f882e15fa1f9c61307e51f0634287c087e71a148ab40c387e6030c01587a9805217943b387650bb6118c3f48bc88187030c3b3876512fa4a9a1f9c7a9018700dc03f87670eca1da460983f3177a18742f285d3018631a46938d4108f211ac5f140c38eca1d9c2f283a1074603344e983f30ed61da42e9838f0c9211fc06187670eca2f8c03f8b270cb6233a1f9c3f30eca1d9c45d89d307420e3c5f18863006a08fc467c7670eca2f8c593809d18dd1eae43c87aa91770e8c2f283a10199218e3b3876500fe0e841c7865b164e00d411f43f38bca174c1f9847e8f8b095424980c48f831da43b2860d0db51ea63b3876512fa004a3d1c67b0bfe0e0630685fc82bf18bc2fe414182f2026c2d480c50f461ea446d88a50f8a1f040af8381028102ae1d980ab2352218a432c50f0209218e2f285db08c5207e302881e903b05dc17b852d021e2d1437947c390f21f0a203c3b30bca178420384011027183c21547a58c0a17f2227c44f149a28ec0918a14889f113c53c811b172d1e1e3b387650cfa1c9a3c2c3c908c515ee1d9867f2279113e090811915290f76188917c8183338c6b682bb1a0101fe3c3807f0182204c61e40c1889e01fc2ed87670ed217940608bdf0d6503063b2876b0182293c40e897907961dac3b2807f0bb6030452780e117da15ec40e8769181e1e944fe82f70a5a113c3c389790eb617942f08463076e181426883dd10c610a43c2861b11761bca40ec7690ece037406f86b29027113c3b2876b0bca0e841d1807f019e273c3c385db017631c4409802b08b5204e3b2876b12f2453a227c7650ed617941d083a300fe033c4e780c1149e25e42278ae5008a27f40688b4700251e1e3b2876b0182293c3b38c110ed2303c34886931785113e3b2876b0bca0e841d1807f019e273c3c380ab0ece30443b48c0f089e2cec3498c3d017631c403f83970eca1dac4bc83a1044a1ef6014914e8f0f01f403f876b0eca46fc57a444f87420e5c91840f18f0e03c20a1c277065d03c643284ce818303043c287bd089e1d943b5807f072e0e840a1822515ea17941d1806901e11f1e30483dc828b0b5c36f414381821e143de87670eca1dac608858302ea01fc3b48c0f0bca0e8c1d080cf139e1f1c5f681430d262cec4fc806915ea065c0a280db15e1051603f87650ed617941d083a3019e273c3b38c110b0605d406087850f7a27e403589510f8e2fb42f081452435050e3b5876501821e143e38bed119e1ef43b38c110686160c3ad87310e061d943b585e507420e8c03f80cf139e1d9c60883430b0605d42ed85d313f2050c035811512a2118c27584e10ad635842aa8c048f8f1d943b585e507420e8c03f80cf139e218c3de87671822160c0ba8769181e176c348852513f2134403583b70f8d113e3b2876b0ece30441a1858301e5051657587650ed617941d083a300fe033c4e780c10f0a21343de876718220d0c2c181750bb6174c40983b7079201f4035848d028a308c227811510be31142b68bb090271d943b585e507420e8c03f80cf139e03043c287bd0ece30441a185830bb603cc03587c788c62542079c175028d03063b2876b02ea1da460787ad018227f429682f7021d030603f87650ed617941d183a1018203c606789ce81831d943b4876b181e03cc5fd851f10e21f1c3b38c110b0605d43ad881307060bac04080f1152e16942e580c102c1204e45d87650ed62ee459d8769181e03cc5fd851f12f21d6c40980d70dde1b0404080f581ea004a079c7650ed62ee459d88bb103a1d9c608834302ea01fc3b48c0f0eb617941d183a101e603e454b808105d60d841c2881301b6033c5f689cf0a4a094412686f315ca2bd430d8ae897731f1c3d687650ed605d403f8769181e17941d183a1177227f45e285c30a3e2fec07980f9152e02041b081610122032c4e787650ed61da46078bc50a3e2fec2e187ad177227f4178881d0f8e1d9c608834302ea1d6c07980f9152e02041b08385017e05825e2c7650ed21dac60782f10ece3044349875b11761bcc5e38bc497bf13ac2314bc78c361d943b4876b181e0a2409f807f12f217941d183a1073a) (ReplayFast.packedGroup 6 0x353a558c60d168a17e42478bcb09de00bc009801515622cbc4a091bf08d2195c69e8c8b0aaa2b728dfc3ab19da357c64d91431a8a061425a805d10b946e62f285d307420e5c23b91a18166466e03c822497971da43b28144971f0eac8f99130952b1dac3b28a94971b1d9c3b28bd117a61c1c5e54b798ece1d945bc8b3b171e1c1c5c65197916222528bcc553179531163b587651afe35246b184690aa231128abd15724fe353a8b3cadd176a188456f51579b1635946528d4f0aa6476a8aad139105532063a18d74977349fc5dc4c5199263504327805d0aae110a5dcc05d17f51dde09285e50ba60e841c78c7918a2316c3bb860d047e31bc23f8c69041a0c9c6248c810a862ee41868c6f0c96183463483ab030a1dac3b487650dbe0acc2f7887f1102231c45888370fb223240df81bd0e3e2ba432c83e9228f188c5ee4c818ed61d9462f84690aae311689f8b0c977313bc106830d0c960eac0c2876b0ed2150c2f7887f1102231c45888370fb223241f683eb0e3e2ba432b8b230c4606ea5bcc7670eca2ee45c44777824a1ddc63c4b2b81b6041a3bbcc7518b60eac62881850eca17942e983a1071e08fc637847f041a192c3a1830d0eee317c2348bdb064e155c62447778a86056e38f8777119104960ad91551a5600bc2fc87690eca0eac0928163002635e459586df020a0acc06883e5026a25f4186822716f233b4667864b1767061c8c14b79875606140df87e11032221c8cf8d071687192c2f74b2b8bf200bc009816309de0f940588465156333ac6b887798c962eca1f2c023165504961d58b430c1a1dac3b487650bb6174c1cb838f065e15ac10682270ef20acc36f84ef024a2ac46718ced199e338463f8555062212d45c88b93172e216430e8657118e20dc1f24ab18e162ac46408c4519fd2ac638583ab15622de45d984691a7a322c622c555228d2ece0c283ab22912de60c2876b0ed2326c6af83110aaa12d45c88b9310b2187c8b34ab187561dac3b28d691926354c1888555172e12d45c888590cae231c8f7412589de0e5c1c7832f0ba6176c2b5802f1aca360c6528d6f19ee17e42478b450026005409281e5156104964a0812515ba154c6a74add8ed61da45d98c010c462b72092c1850ca6195c8a3812517f51de61cb838f065e083411385d30bb615ac1d58d790e16465c667877918fd2d0e3068c45168634d467c8d27072e0e3c1978b79190d31165a18c44953f1dac3b48a9e968717942e9816308ee2d0a622c60d0bf21da43b28397071e0cbc10682270a221b7c159802f002600548ab9179188a466c6718ccf16f231fa8cdc64b232f0eac0c29274a3270c446494c45875633dc6528c45030a01540df877f80161dfc3ef51798bf24a9a8abc397071e0cbc6c18d691a0e326c5bcc3110ed2123c5a28ab116ee188430f8b788ef3061c3bc5155982a056a64ec02f19392d761c7839d05c21d9c6c18ced1afe341c6af8185057613dc0408b5d0e124536383917c982b18642fc83a1073a00bc0098c15233207e260ac02b23352d6e1c7839d05c234bc69a8d3319b227c467c4a2d87560aec1f68d0d1072192c3a188b1112a199a3bec5ef00161dfc4424083875600541c7839d05c21dac0408c150e8633dc6528185037e2d6c3ef886d107a1df41f6800b0cae015408e8c45010628b260acd8b19e6342c6508311233d056e3b487650bca174c1d08397071e31e46288c5b18aa06141d58cab047e31bc23f820d0c960c34197815b18ca30548a384ef16372c6c36f5147875606145f64c158aa2317a3e5c76b228d056e08a820d18de1aec60a85f90bee1dac3b487650956453436c84c318be04cc2348a5b15fa16940ad87cb104e21ac27d851f16172f84588865917b92bf63b5876515fa2c2a8a6c7690eca144436f5147a33e2d340404cab995631e25fbc70916dd2f8e113919e97772d2435f8bce96b31dac3b48bf70d7e2d6256bc76b15ad2c262fc8b08975b0b4c0854b9985a647241414b7792821dac3b48ae30e122ac45cc862316ed2b8e3b587690ece2b8a56bcad723be2eb24a0c7690eca01fc4a08be30c422eea6b0c71f234212d256cc7691a5e35a46bf8d5f154a13dc56d86bf15b2477c5d74b09802617dc14183a1073a07440ce9256953b1dac3b48a9c960f187c3108b08953f2c8c54f8623160d345e38391d899570e3c1ce82e118de314463a8c5513e31d0c4f84c9d82c6042a56dc7690eca01fc5ff861f15b531c60b1802f002604d40688104987b460c6854b1b8566460a54ecb1b153a187c58c4c238d7e460a609c5f7050d304641b8b46981f13bc8a44c05802600545fdc3ab07da002c5f9c837118e1dc25f6d1b909692d0e2fc8b41874617941d0802f002602c401180ce954b1dac3b48aa516d22d0430f8b4296b7362c8cb8d0c955b338c0608aaba33e3402552c76b0ed22aac556861d15492b3e8d681bc81af17e400985f70506035c0814aa796b22a9c30f8b5a959b2b34567861d15792f8e3b4876512822b9a5efcd69165e2f263a18666949b1da43b28a4c960b1dac3b48b11161e18745824afd97a619645e64a4d949a2f2435f86bd15f92f263b28769149a02043608b1c978f00bc0b180b69127231c4494bc5873a0e3c17080c101012f0e30e8ad8977b0aec67f4bb997e61c245fa4bb18bf217dc5d84bb7910e)))) (q (q (ReplayFast.packedGroup 6 0x254e3b487670eca2f4c4a98bcf17a22bf46bf8d071abe360c35f914c95f331242f085d3036a185428c85e50182024423f81250a5245bc6bc4aab8ba6176c2b585e10a321dac3b48765044e2a845e58d1b17ae2f545ed86bd0cb235fa550cafd22de360a0dac7650ed22be40da84ef0dbe0acc0608091071e0e8411f820d061a2a843068b45091e301c54f8aab19c5301e57c860d1542123c5a287650ed206d427786df05660304048838f074208fc106830d17ce06141158d071ad2471c13a41b5818202441c783a1047e083455085f70ece1d940da8725065a150c9438cd919c22b7c8f641b5818202441c783a115f208fc2e985e508fe18343b38765168a123c0da8a9f1a4e35a46b78d53075611bc58a8d1716252a7e3b48a9e836b03043068be7045606d46b486d903452f9e048838f074208fc2e985e508fe1dac3b48ced19c62b7c54a8941159a2e0632c9146836b174c2f280c1012211fc306822b1ad22a940da8125159b1dac3b48acc95f30304048838f074208fc2e985e508fe2a842f085190ece1d942ed8af916b62b445ae8ad7179611bc1158b1516261c1c2b38b0c95f30304048838f074208fc1068aa1065a2be49438ade95a302441c783a1047e174c2f2847f0bc214645ad8b5d08de2bf2553c76b0ed22a9a559cb770ed21d9c56887091566187c5c04bcb9a6a301c6c54ad795ae33ca5b6cb6d1a192c1e6938d6d09ee354a560c76915812be655085f70ece1d94392832d0a864a1c66c913d19e52b7e66c846f19d92aa62e985e50182024423f87670eca049458a8b13161a2be43838d8695430304048838f07422b7c11f85d30bca11fc3068c49041a0c9c0928b070db2123c5508aa8960f2f2c56f412598b604946974aa98ba6176c2b5876b0ed22c3c5888b0d1536346c30f8d6e9543174c2ed856b0bca024423f876b0eca2a8466c8ced19c233dc2378be7227d2a862e985e5012211fc1158d2f1ad2450c6a28aa908d606d45654a9f953e2c1c550861d15312b7e65d8d33018202442f285db0ba60e841c78c491b1611fc11f820d064e15ac6224ac195ba2b7c30e8ac0a3730c9c143516f8ece1d942ed85d317a62f445c687090ad60c9c5be4ad799b213dc67041a38ed22b5c0d1513da3b63382690c61f1acd32ee2f085d30a32030404885e50bb60e841c78c4908fe08fc10683270ad62f0c62d852915f9316e236846f1a4131262fb87670eca473a06ec13b027a03ec06e8012980f13dc6b24bc38ba61794048847f1b0634bc6a28af108d62e32578cd2f09ee357a56bc76915ae477c5e1412588d63512060c5f70ece1d940608617024a1c9c3928329065a150c5788c5b18aa31bc62483ab030e317c326916e976300d40854af18182185c2fc83a30bca0e8411d80310412004c57891b90166087c0674baf9a0e061c6bf8d2f1a0e47146af4ba9830e09d25b2c8c7106e2c261d583e8824b04941cb838f018231ac11d820d065e17e41f2c0310026058c1f280ae8f9b06641014125824a31aa0d1cad7175e187c55f41458bde4a2c3e6408f8306023a092c0c1047600c41698b08818317dc3b38765028a049430985f90bee176c2e9839d071e068c1708cab0182143c2618c9d0ad92d8e1f88b39879e101a59bc163166d03062fc80330026183c2478613071e0e7417080c1193a058c1fd8b3787ca02c2441c74319da341c6af8d45030a0aec5d440c18bb6174c2b386130c1e1da41cb838f065e03046c58d6d1a16328468d877706222e4c30f8ab481830e5c1c7832f0bb6174c2b38613073a0b8430780c119ee35bc6528d651a9e34342a982bb15510306309838f073a0b843078d1b16ca03048f991fc8347068c2ed85d30ada0e841c7888292e3176c2e983a1071e15ac441c327041a2ec411f41a3824a17e42fb913d024a184c59c860f0bf217dc3b483a1073a0e5c1c78b6312e231e467b8d6f1b1632946b28d4f0066123c0c2864d0aa6004c8fe801523e62aa459b82770416068c66581df15be220c8f84b378bee17c43b487670d62361c3748b37237a301a4b8c1250c262ce44b88d7496730e841c78ae1864e2a161068b27047d25c65b18743024a183c68d8a85091e25c48fe8d52950b1d942f285d308fa317c5428bda92e31d0c325860f0bf21d94019848f002647f45708ce312e22ce413b820b0346077465d4b398eca25bc06185f70be21da43b386b1167246f46b549718eca1d0c4b8864b0bee0a1c040830d182a358268dcbe7253e323a5f3c5550aa2322a5b1c1250bf231bc6c18ced1a8a357c019864f0aa2004c5b0c015030a357c3078d690c2617dc5b0917323a6330a5b0cd5f1ad235fc3b485e10bb635ec01586e909da346c2668be695531dac3b48b6316c2187c55451fd8ed21d9403f8c090c3e2b828f9c76b0ed21b0c35f8bf118022b7c1fa8bb58c422ed28f8c6e91b0d2cfe59f8b3b16c930563b487650e861b046044b658ece020459f870916c92ea604087690ece15445b28b630e121af48be47778ed61d9c03f8c030e122e42092c5f70ece1d9409281458e4e0cb442f8cea824b04943bb8c15028a0c9c16b8c1295a32b443108ba8a3df465c41c4145824a1ddc0a28c150a222f2a5dcc02d03592ac60c29148828b34ac2e985db0ad630543b48765156233dc6528bb909de05125dcc1850bf200bc00980151772) (q (ReplayFast.packedGroup 6 0x6fa06bcc490346185c2e985e50182024423f86111536349c6b48ab31ade192c3a180d7044e073433383fd810222648fd83fc81af030404883a3041a0c9c934803505a6035a54dc1a314b6185c2e985e50182024423f8125037d296e30b86111689068e0608091071e0e8411f81a28c43464c55643ff87fe2e3a1fec3ab0ed21d948bb83ec87e31ba436441bf8ed62b340df86230c3e2e920dfc76b0ed22f743108ba6834703040d183fd0c1e184c6798d6d1afe08ac54f83f1037e11b46a443fd8346030404885e50ba60ff452d8cf30c1a11fc56f81bf19c5296e1fe81a3036a0304048876b0ed21d9c3b285e50ba649cc23f9137024a2c540df8b13161e296c306864922f634cc6c58d490812194c383805b23e9296e0608125226e06d493987690eca18646938d691ade3504329870700b6110c42188c7106e1f641f69153127313bc15986de87fb068c06085e50bc20ff4679860d08522f9a1fec1a3018202442f285d3045645ec23f8d69168a04945c041a3834624e452d86bb073a0e3c17081b50a1e00dc10680c1012217e42fb83a3064e49a41fe8a9a94b706d42878a4c87fb06d42fc85f707f60ff452bc407097d24e60d186bb018202443b285e50ba60e741c7893908fe33b456f8b1507ea1d0c1708c4919ed24e60d186bb018202442f285d3073a0e3c52b82e11271295e0da9273034608342fb85f10ed21d9c2ed85d3064e295c13b86b10ada2aa252bc5d30bca0304048893988fe04941facafb0ed21d9458a86bf1621068e10680c10ed61da40d1860f0c9210241fa893919b233b456f8ccf07560fa40c38837118e210c43f89a7065a2d0c67b49a7818217dc3b38765072e0e3c1978c7f0e4a01642a18cdd0c9a110a49cc6bb071e0e7417087690ed61924204860f061a06d4060927304562d6c68383ab057624e427789a707d524e604085d30bca0304048847f0ed204945a483ff8d7a2d3a1fac1a30c1e174c2f280c1012211fc106876507460e84624832724d20fd46768adf19ee296c3a18099019a272a1fac0c1041a0c9c62487690ed6068c32484090c1e08ac69783ab07ea13bc1f58837118e210c64d80591a5e0eac6c181251a8a2b94327844287eb06d462485d30bf217dc2ed856d0985068e35d820d018202441d1839d071e295c1ff82e1154e33b46718ae9034624e456c832d07f20fd4934810a834733b41f88a9d03452a9e35d838f073a0b840da80c10bf217dc115850f1ad2341c25f82bb154a0fe45b1801287ff295c35d80c118920ffc6768ce319ee24e43a183f112810ffe1d180c1012208341939269036a295c10485f90bee08ac6b483ff006e143c54dc01308022ce425f43ff818202442fc876907e20ff40d1894100261af406581e507fd295e35d8618934f20dc46387ff16d525c61d583ed0d9220ec459c8971165232e0c18d46910f225c46544078026036408243ff94ae02644d340cb874617941d08079019506fe3b5876915362c4430f8b0e836b06d430b83a10c1e0e7410081b5037e0fe444383ff09de17e4009802b080d24e63b4876515d208ac6718cf319ee1d0c03f8be10c3e2b4a443c0c1012206d430b838f074208fc104860f0bf20e741f883fd037e07ec0cc8012837f030404881b50c2e0e3c1d0823f07fe13bc309860f073a25c454e818504562a7c6b68a4d05660b840df8c490fc235bc40c864b0e86221c49c4a9d873a0e3c6718cf312821b0c3a18aa519ee1d2c1704971818202440da8617071e0e8411f820d07fe184c3078769073a35fc6af8d6912821af43618aa505c2312419389711b06326c2aa916687ff06d430b83a10c1e0e741008af9018202440da8617071e0e8411f860f153a0fd41ff8ae908da2a7c6a04971836a185c624897087ff06d41fa86130c2e183c1ce838f1afe33b46b483ff05c2341c15d8aa487ff06d46af861719da174c1ff80c101220e3c1d0823f041a17e42ed8c49064e360c2b58c9b002615546a2864f16c12a7657c80c1012206d430b838f074208fc3b58765153a2ba458c865716392a7657c80c1012206d430b838f074208fc309860f073a35fc6768d69153a027c5ab82e11a0e0aec5534b57836a357c06080910c2e0e3c1d0823f041a0e8c2ed85d318920c9c6c1856b24d2326c2aa8a8c95f306d430b83a10c1e0e7410080c1012206d430b838f074208fc10686130c1e1d940d18af907ea2f4456c8ce31ada08ac58a874316ae35ba56cca950ed61da456c894097a3185c3078ced1ad22e060f28acc95f31dac3b48ac9179a2f3c57e861f1ad1068e06080910c2e0e3c1d0823f0c26183c3b2839d07e20fec0d18ce31ad235b41158a4d163a0b843a18c491add06d62e987650bee1d9c0da8727065a176c2b4872495b32b345c08b049567349c2378d68836b174c2f280c1012206d423f86150c222be410681c515b22c1c5e58c07168a2ddc4a0865715652b660da8af9041a07140e685e10ba6185428c85e50182024423f861116fa2d140d18ad908de349a5bec76b0ed21d9c3b28b7d179a2f4c5e78bd11592187c3848d6e97772eec5e94af9836a18542948af8980f2bc46bf4af98bc2174c0da86150a321794060809108fe2be40e681250ed21d945e98bcf16921afc6ba4af995f20c342f085d3036a185428c85e50182024423f812512a5267604e809f1339) (ReplayFast.packedGroup 6 0x353c6c1864d149a35bc652855324fe28ba526c3a1071e2a12517c76b0ed21d945ed8bd717aa187c32c8716939f1d9c3b289ce92c324e41fe80c1145e1c4406581850ed21d941869287065a353c6c18d0d24fe193454a4939927234aa4aecc5f18ca31542a8917c927328bc1fe80c10e2235c449c87778bb6174c38185670bca11dc3f0812508d233f462f8b270bb6174c38185670eca346c64587770622195c5cb47e195ea2cec3f049398ba6030438887030bca11dc06587690eca0e5c1c7830d065e24e40928ae908d233f462f919f005e0acc36e8b37249524e63818397071e0cbc186864b030a1da43b285ef10fe231c41b893907da089c11584ef178e2c6c62a49598ece1d944ac895d0e0e2582517c3fd036b03043b48765036925ce1da85fc92a71b6c2778ab09107250432b8b768fc31d9c3b28b2087fb06cc1c7839d07fa03041da85fd0d1a0b8433f92730ed217942e984770fc2353c6868d8b1ade361c93f82bb0dd22d3a3f0c5e50ba611dc0d983fd24e603041da85fd0d1a2d6c1c7839d05c219fc3b487670fc235a46bf8d7b0a52220c3748bf701011f861d581850c96254c6b68d4908d21f824a9c1b3071e0e7417087690eca1d0c5e280810576342467e86e9145d220e0d992730d1a2d6c1d58d071afe351432791a48f9706cc1c7839d05c22dc459f47798756079438b45299a0e0aec6bf40dd864e0a1c06e828487fb06cc2f285e107fa0ec421087790a521e842f085e5076210840d987790f9608323d0c1b3071e0e7417085e10ba614641d088828a53217c29447798bb6174c1d0838f033a159c57085298bb6174c2b387650a5234bc6998d350e86346c4b945298bb6174c2b385e508ee178428c91571a3625344ac83e312cd0ff62f085d30a3206cc1d0839d071e1de429482e107fa1c2e441820c87fb06cc2f085d30a32032c42f8b5b041a089c1fe91570ba6176c42f856b03660e3c1ce82e10ed61da43858b79167e1e846508d631a160c442aa8b931722187c38b4529818217f43b487650bb6174c0ce868112a615ac2948a9e92a71de42f085d30a3206cc1d0838f041a31c411f45298ef206742e985db0ad6178428c91570a522de23bcc5e10ba614640d983a1073a0e3c3bc82e1250e1f2c441cc9d047d1f2e943832d061a06cc2f085d30a322d6c5ae838f073a0b842f28477110634346c582bb0f95220e2ed85d30ace06cc5ae838f073a0b846228883149a020457487a112a51de606085fd0ed21d942ed85d3033a0c9c340856b0ef22a7e6978d331a4e34d46438d231a621d0c374855518111de6553819d064e03042fe827b04fa1a0406581b3030a455c54f8227091e06ac55485ef10fe231c3ec81bb196e35c42948aff0ef12aa63258d70954f067419380c10bfa09f43408205153f174c2ed856b0bc214643b485e508ee455c68d8c45149a2aac5978ae915e235ec3748bf0831f061c0c74a9d81821c42543c685064e2a1a54dd1450ffd2a568c185ef056621fc37188c718212a263438a8785ae0a1a49cc7690eca20dc3ec83ed127244c24d3c32d0e5124f606083cd879a47923f0c8090f9b0eac8ee47a189ee2ef235fc0c10c8d188606091e50be61882323c5fd079b180c30083cc831f0a440c7462181821da43b286dd0db60acc2778b8e87fb35bc3108d0087eb21b43d043cd81821dac3b485e50bc20e841ce81f90846191a0e6c3a1073a067c0fd41b78bca17841e68420836b1a1c0d1c2d70db906763b3876523a1032e1d583af1a450306060839d0c2e032c1d08a868183030406581c5039218442fc83a1073a08243e680128183030409280c101220e3c1d0823f041a08242e985e508fe067406581b50bf217dc1ce81b70c1a068c196913716b60ff41fa8133098603f40e643fd8c1a0304048838f074208fc0ce80cb03b61d9c3b28d0b14b645ec6798d491b16061c58a8b130376192c02d87070fc2110c40c884a87eb03041c7819d073a18341708091074208fc06581db0ed61da43b283a30bca0fd406b83ed107a21b43ef80cd07fa073c35f893d169a06f467641a3871e06741ce81b70c1a0b840608091074208fc10685d30bca11fc9438cd919da33cc1d589a701ae457a0cec0cb0bf217dc1d0839d034618440e481c700260a0c0ce8202950f183c10041b7874206dc0654a5b99e608ac6bf41a3818202441c783a1047e08341938c490ba6176c2b681a287fb2a2404c89ca839f2a1c04c89c883470304048838f074208fc10481b5019617e42fb839d0986068c08081cd802606640fc41a3818202441c783a1047e082406585f7073a49b414140d78ed21d9406b91750101035e35e86c3169d032e06080910bee1d9c3b285e50ba6068c30886170c2a11fc06b8a9b1a4e35b45598d010196089c0e681cf14b60ff46b7832d0e4d0ff66b48d410c9a349c3a183fd17bd296e2fc8013002a061c0608091074649a4649805917f62116277810a8197068c30886170ba61794060809108fe035c54d86151ada2acc52d8d690bf21d94104820d152a21141968d6f0e862b4c01a8013019601244e548458c22185c0608ab31a02061c69383ab1ad217e42fb87670eca0e5c1c78c93065e016439285431a8219342218035108a004c45880150ee9035e0d186170ba61794060809108fe18543088a5b01ae35b46998d7f08de))) (q (ReplayFast.packedGroup 6 0x3745558d710e2201e44ae83ab159a342c6b18d4918ea32840c3864d00b6154c4b0c96108852b360ad85e50ba611dc06e8aab1ae21c4403c895d15821d943b385db0ad21ca418685e10a320eac55382b3159a13dc67f8d3d15a7061c3269182959b1dac3b48bcf15fa2f340e08d2115912b062f085d30a321dac3b48d8b1ade2f2c5538bcf15fa2f3430f81c1159101e62f285d308ee1d9c3b283a30bb60e8411d803101661e842b48aa10e4a08242fd8078954317942e984771a9e49fc566471181ba056c555819d0e22056c0ce8d8b1ae2037455585e50ba611dc2f08519158225745e58aa1159a2a9c0e0832716f92b362e985db0ad2178428c8d4f1aca2f2c8bc8ca4958317842e985190bca11dc11d874b1a9e2f2c93f8aa0955b03041d0839d047600c410481d50336080a4d3cd7f033a0eac3b3876515e2357c5568c6f024a47642a189a722852ab62f285d308ee030411d83fd0f4208341599143061a2eba555c5e50ba611dc1d587670eca17841ce838f19da33cc66e8cf70c9a11a40ce82e1199e061c55385190d121c942a185650bde31fc442805d22d92a9e06b87690eca2eea40fc01303ae1a4e0d08202834f00d45d6415b8ba61a4c2f28477034e056c1da80dd103e2a9c441895d0fc2150c32583ab006a2ab40098d011a8231a400a818700b645fa349caa701ba056c0d385e50ba611dc40f83b50e060e5c1c7832f0f42257434984ef006a004c00a8aab1a02350463481871567016c5fd4aab8c960eac55587431a162ac60c391488d27069c06e815b0bca174c23b881f154e1c0c1cb838f065e1e844ae830d0c960ed41d5803500262ab46a08d6d18d2016c3a186930a86110c466c71f119a2122349c7650ed22f8406183b5073a0e5c261867f00520ac46b5869316692ab66408aab8ed21d942f285e100fe2f8430e842917552a9e06e815b034e17942e98477103e1c0c388c68d0e212576092846918bd207e3b487650bca17846718cf319ba1d0c234807f17c21ba430e8cef1756207c21041a782b603746768d69034e341c0c38d7f0e060eac3b487650bb6174c1cb838f155235144ae856d065e326c5728311172e308c5c9495d9a8a2aa42f285d308ee341c0c383ab0f4231bc092805b181e0eac6bf8d07030e25842218543076a25749514961875645824aecd07076a1da41ce8397098619fc6bd80290dd2330c15882911665069e0ad80c1076a1a342fe80dd19da0e841ce803505a6004c0eb8283034e080a4a9c2d307f91c4641e871091070e8c2f283a1047600c4059820700f3004c03c80ce907b1a341da85db0ba60c9c2b684c1006a2e623e6c00b17e61f321f2c23b07c9056e6b8815b0bc2174c28c870301ba17942ed8397071e11dc2b387790f962c1c3bb832f0f4220f427b8d56907b192c1d58d631a9231d4234855100b61f348ae84428f9717942e984770e060e5c1c78b8d16f20494234832f18be1e8611d8bc68ef3176c2e987030ace178428c8ad719ba11a45c6415b9ae203440ad471185a60a1a1fec23b00620762068c5e10ba6146438180c10746176c2b3803505a607640858109047649a4193813b050e034492541cd8bb6174c38185670eca2e345bc8469064e352468d874317e9056e2f085d30a3203741d0839d19c633cc56b874302b62b6c37481fb22e633ba0adc7030ed21d9c3b285db0ba62ff45ff87090e0e2e2c5f883270ad503763b3876507fa17cc06e815b16be34d20adc15b01ba2a146bc415b81ba0ff42f981b3073a0e3c0ad82e1039a49cc6c58b6d07ff02046c1876b0ed217942e984771a9e2d3493f83fe839b17842e9851903660e3c1ce815b05c203740d187a1193a07341eec32d041907365e58ad11955068e42f915682b703740ce8d788203192c3a1815a81bb34ac38183fd0be606cc0c280c10ed21d942ed85d301ba1b7436d82b309de068c388856702021ddc5268d5f1a0e351457283dd193504062f987690eca030436d86dd0e2203fc08085db0ba61c0c2b384ef05662aa489b85e508ee17d40c283a307420c34943813700260734092895d016201dc06741cd818217cc3b4876512a5068e1fe85f30ed21d9406081a301bb1c0c2ed85d301ba07342b692870f9507360c28aa9226e03742f7887f118e20dc0d9838f073a0b842f285d308ee1c0c1d081cd07da0fa427780d7081232746bf8d6d047e32ac1158b04839b17942e98477036604945978cab0ef206de1138bc681bb0ff42fa85f303660e841c7883d01ba0a140e681b7041a2e1411f41b78bca174c23b870307fa17d42f981b30bb615b43f084c1165e06dc4418aa681bb1c0c1fe85f50be6176c2e9856701ba258241ed1370bca174c23b870307fa17d42f981b30bb60c9c2b689610982130c0db84ef107a2cbc55384691a921d0c2478940954f176c2e9856d0ed23514572848f15822b7430f8bb4907b17cc0d9818507da20dc41e88c710da210c3ef8c51037e076c0e681bd153f0acc141496183660ff42fa85db0e06174c2b68d1b12c204945978a9508d235243a1848f23f92a566038c6f237e00bc517c015002525862f085d30a3244dc2f284770e061d9c3b2916f17b62f646038b070e0a28ba49cc16316810ff649c83fd12c234d4542c85f065a273a4b0c9390bca174c23b83fd018206cc38880cb0bb625844e78d650ace) (q (ReplayFast.packedGroup 6 0x1d9c3b28081031e068c27783ed106e231c421887f036e352452d805b162a2c7c3838b12836f1d943a18a9683470ed406084c3154e17cc6798a5b23c9063e2948cec81031d9c0408b510e0e2d2a06bc38f073a0b841ff40838bca174c23b8079076a176c04189390ad9034646d87f2810717942e9847700f20ed449c85e50ba611dc06580d101ae0e3c1ce82e100f20ed41cb832f041a082c11381b7031e13bc017801301060aec67b81a319b906de6c58d49034711a43f0418f954e11a46a78cdd05762cfa06bc38f073a0b841cb8d0d199e342c67e874308d2020406b87e1145a06dc19740d1871e0e741708ced1b0614a46838aa9167e0c346bf83ab2349032e03c83b501ba0304346864680f31d9c3b285db0ba6034403c8683139e1c94196856880f334ac06e81a315d617842e9851901a2067438180cb01821dac3b487670eca17942ed847700f209d44ae83d10ad20cb43938787041a082c2f9820f0c7e190420481db03822a9c6858d85198e063c1f484f9a28a1f3a1e8c1a301a21c0c0ce807904ea25742f285d308ee0374575876f0bc2146406580c10ed61da43b3876507460e3c3948725061a0cb42f9816f0c8200d408582b303822bf4424864d07a2460c67f43d18ede13dc61e42758346269c06841a38bc2174c28c80d1033a17941ce838f05c2068c6978cf91a66336415d808108ee2a9c8d886570d7a2d620d1c0d1033a0e3c1ce82e10bc2174c28c870307422aac0d1832d0e1503460688d2a839b03041e841cb830a25420dac2250411034606881cb039a06d406e8aeb0ede03043b4876507420e741cb838f05be1b8c27782751b06353c6658c7912ba0064559427581821da406e876b01a21d940e582df0dba17cc31f840915d61b8c2778aaf0bb6174c2b385e5039a11fc0da876f01962aa413a895d13f509d61cb839d0562341c6af8d4518de35ec661855108d60a4459841cd81821a4a0e5c0d101ba07340e58d8319ee31e44ae85fa83970e3c1d081cd047e176c2e985670bca11dc06881b501960374060876b0ed21d942f0839d039608344ae830d12b213e410485f30c7e190420481f90846087c0cc8d0508be0f7c26283e9106e231c3ff885904ea1b8c27784b119c231942fdc22b0c4109d60c382b304e907362f285d308ee03440da80dd072e0e3c0e68cf71a9e49fc3108227041a2f1c19741cd81a206d42f285d308ee032c06e80c10ed61da42f08397071e072c3bb832f039a13e42fa83b1114113e635f80dc839b058c2fd8b4083972aa46768d5f1a8a06142a881cb09de2fb20e5c18501821dac3b487650db61b7c2f982b30c82076c56740d18ef2073406880dd15d61dbc2e985e508fe178428c87a112ba13e46c58bcb1a9e31e45538afd12aa016c0e58c0489f31e844ae85db0ba6159c06e8aeb0ede179423f85e10a32032c30d87cb15521f844ac8849061a00d400988bb0fb20acc61e87650eb61d0c27b84f909e601fc5ed89cb182e151c440c4930b9621d445288a325391f6645d8aa71ac631d40118551188202ec4e240d1839a1de42e985e508fe178428c87a101a225746c582d3154d1e862ed85d30ace178428c8d7f178631ba0e6c5d30ef2178428c80dd039a2d746558ad108de2b5c115893c839b1de41c783a1047e174c2f2847f0bc214640e68d831796257457e41cd8bb6174c2b38779071e0e8411f85e508fe178428c81cd188a2f0c4b343d187fa0b4c1e84779818217942e98397071e11dc3bc83fd10c60b4c3d0832e8ef3176c2e985670bca11dc2f08519073a0e3c3ec8b5d05c21de41ffccf71a1a362c15d83fe8ef30e3c1ce82e10ef222042348d4913e233f2440c5e10ba614643f08c9d250d1f662ed85d30ace02444b381cd15420c9c59341cd8bb6174c2b385e508ee178428c80cb0ef2073432581850fb217ba424cd4909ee34f23ecc87f118e1f644248a4d0fc2346c5748469226230546a44849910222c4464888510da2124325830d064e346c38f87431a9244cc65049678bb6174c2b385e10a32360c6af8c071a8a2de42a8832712ce2a524b0c30d02b7083c10540dd9a56037454e815a903f08ec01880b6891f0c9c10640dd82b6037406087690ece1d940da848f0d06273c39286dd0db60c342a182b309de0b7c6678ce10e23061c8be448f82b606d43888d71091e13bc1d5881f1a1a31e40c3846f07da20dc463887f0bde19346a7481f8c960eac4ae8ab11a09123e247881f02b5220e2a891d8903f1da43b28a448e23056c060848f0d270b7c1fe448f8bb6174c2b385e508ee03743b5876919da338c67b8ce119ba15442348bd517ae187c2478aca87cb11bc8ed43d1847608341cb838f07ca0cba0adc15b0756037406087670eca17942e98477155635c43888961076a220c4ae8d790d1217f4393830d103e0acc5608035018217f42f285e100261a4c0e081bf07a21082349c0350182075406085fd07420e743498012903f00d406083a1073a207a560cd0115a63502556c3b50985220e1da80c1072e0e3c3d08883065e1a2455685fc92c31c446b880dd02b62aac2f285d308ee0eac3b387650bc2146403c895d15822b341968729041a150c5648aa71a16352463a81870c9a016c4b04ac98bc2174c28c85e503822b245838429037d2b261d5876b0ed22f3c5e68ac90c3e47646a94acd82b6) (ReplayFast.packedGroup 6 0x11ac4388b08960f13bc1f54b0583ca06f2580c601082e0f6a57ec4dd098121ee204887a95f7150c2778ae095f3138437e4af58612130a578c5590abe17a2575d18511612b9626f84be95c31a24556489190c2224256fc0c701092b5e3088ad695bb46441e14adb88d62b668fd83ec95af07cc569c2c703ad232601c88c895a30a248974ab7887e2d9c55b4acd893219da564c4c512b12b1e20483d6958313143a94ab988862ace42d91cc956347ec1f54aaf90022ea2555c02b0df9273e4e78728955319f42ff85fc915b154c4564aa7807228b2550d15b07852a5e2098402952b183c20b84029163077445848099012295a52dc49507b528b63078a2c90d321a40ca4a5788d20fb2527c01923ed29368ae8442948b0aec8984a4180560f6a516c417080927f640483ea93e3111426283de93cf180401386fd07b614bc2c685e893c314cc26149cf8a8612d24e5c3b10c0217f24e2d15b087d269e148912e92cf102426292548c471b2431181bc92bb102c1f5495990ea17ba4aad1d70961254600d91f6927b200c8974325863a0c92439c60910e524e625080cc864b0c941d248db8a8203aa468c2ad036123261d992a6918f115c1ef48c5851206a245fc40d07d521ee43d84029177079c458c019032122be277846524d522b6221885b10a922ae124878a914b076c0ea48a38962458c89748a18176005c3ba879900e5225e8c48194912b0ec43d2c67d0f49224626684b0911721dc46f4889861a20f2442c1490119220e304802d07bd21fe01b83b3113d21ee232843e90f31a2c195828490eb47042584873805a06c2438c43f081211141ed486f8cfa2ae2436c3b3079521a6144828490ab154c25a484fa2d6110a426c46b07d9212633689450b9520f636584b50e82150c3964837875e35820a0c48702811ea60bb87a8852b0cec14a4271875e09c2413c3b524b120960ba92029047061c8e142178ebe085a410c9e113cd20763b0881c88a715e4229481b8ebe27f240cc301243d205e3b4922e877f0ea41df43c787520f1a379c7610de51bc63b086f08e931d743a443c187520f021e2c3a907890f0e1d483c28ddf1d843774191830606421f3c3ab07cd0fae1d583ea831b060c0c64195830606520c9c183032503160bc80c48ce31d8c338410f82ee043a398c75f0e611cd63af87348e671d7c399443f875a10fa220c3ad088110f61d6843c88770eb421d4443875a110a336c7630cd9205641388168fe3209c3f8480f90f221523e4c8790f91002e40c800a900b206440247bb90321eea3cac8190f291ee643687b88f3721b43cd479390da1e4a3fcc8a5109d1fce45287f88fdb22943f647e3917e21a23f0c8bf101d1f66468884c8f97234440a47c7912e22b23dbc8970f6d1e6645887988f8b231c4454791918e1e423e0c8c511551e8646288888ca3224432845ef910a17ba2e5c8750b951e1e43985ca8f0321c42e5477990de172a1c2c82307091dde410838480171e0400547718ee2002a258c3af096112d61d784b482e70ec48d1415d82e605723b7c187230d09ce0c38272837b06140de41b9830a06e20ddc18503750fb61d583ec82c305cc0b0475b8eca293a3acc76714811d5e01687c68eab05e43e2475387622c023a8c03724e11cfe1d888ae8e7b0ec492e470b8a6e497a380c30124d91bfe0128b9a8dfb0ec491b46fb8ece4862371c30124451afe0149216819f060406740c983020322066c18101990f6e1d883da82a705f40a946778ed619da33ac76b0ce919ce3b5867287b30ec41ec43df87620f7a25fc3b5097d12f61da84bc89770ed425d43d787620f5a202c3b3080910061d9840088070ecc20144c1876a1302323c7670e7d18863b487008bf71d943ac45298ed21bfa261c7690df912063b486fa82df05ec0b7447b8eca1d5a213c7650ea90ffe3b2875287d31d943a843d18ece1cf21e6c181084d0e8e45f87e2872f0e142e5887b104909d60a4813a8397206c1c241b5870a209c41241a382c602c20c7c185234d04961d584f7110503762f7913b1129020624085d108f501e606e8079010214443e040819a5602040ce80dd018201e41da86890bfa180c3b791370bca174c23b92730e062aac01a81251ae225740998713118e20dc5a380790eca1d9c34487250aca174c1c783a302de0ed452b41338c9a350a092c3a1072e08ec00991a10411020669580dd01022bac0d1876f031e04946b8895d026613bc13a4133806a01e406e8aeb076a176c2e983a1072e06d42f984c3097e15b49538407044a04cc10541b580f20ed401a801301ba2bac060876b0ed20e841cb8641158e070401381b4824b0304040803501ba075c57581a30ede063c03c83b50026072c277812512ba09d66bc83ab0c9645220e6c64b1791049606e808115d6068c3b783ab031e360c6378aa9024a45220e5c079076a0374084802b01b22b1c2f984be8347030403c868d076a068c2fe41b780464a8a0d1c079010220f41699282831f020403c83b5039902060408d2a81af089c10640cb89de3272041c3ab039502062f285d308ee0eac03c83b501ba03041d0838f010608fc0658cab024a035c5548081031e13bc25c83ed0bfa20dc30188c70ede1c4a0c7c5e50ba611dc1c7839d0106032c1708cab024a03740608aa719e6296c1e6408195520e3c1ce82e10756))))) (q (q (q (ReplayFast.packedGroup 6 0x258c6ba9141159235e43a1842b12812b265b38d43026617cc06087670eca176c2e987250e4e150c1968569192e01745bb844292f700e40eb497597e22f6a4b1cd43075a04cc2f980c10ed21d9436d86dd07e613bc1598d5715921da43b386b305120a9c6828927a3160fde400912e877f06fc65f8d190042060c6b8876b0ed2182c6b986490812350c1d681330bea17cc43e9159078a0f0c26284cd089a355c61c84bf00460fda0dfc5f30c12181c3018d191ae606fc1df84c5099a355c28784be90eb1da43b2897a877f35c430486070c06359c0df896310ea350c1d681330ed21d942f085db124e13b401483f31aea25d41df887d12f72da44bd8ad58e8635e21dfc6071ae645643e0869b05120efc0d449758c12180c6b384111a310efe3048d191a860efc226821f1871249e6b886090c0e180c6b381bf12c621d46a18d190bca176c90e87690eca2f045f7844d0cb230e458b8025186521d66b98d43075a34642f980c10ed21d942f085db0c3e1ba46ba86db07e613bc2768d57099a249c43a8ad492c7181c6b986090c0606fc6b88d671a860eb468c81330be603043b587690eca17842ed89750dd235d436d83f309de13b46ab84cd12c625624bac6091a32350c6b881330c06359c1d6876b0ed225d443e87a1082218920dfcd671a8617942f085d308ee108457f81be96e70e841ce8bd896e3089c1044b6f804605240764b69830e06746824b59830a46b48a94b29864e04f241bc743106d232e8c288ca954b138c25f4a9d806e01e24fdc6bd13f501fe03f807886571a2c3b387650bb6174c19546e38072101203fc07f0dc635e2542c6890bf9208e0608a9c8dc7102406086e30072100c6a183ad018217942e9819d15c635c423e88631a0a0764099830d17151b8e1d98823081203043b487670eca0e741c78ceb10be17f40ce8a85065a19f434483dd1a0a35d45b882e10e52082c6b98d57044e2da45b78aa50a862d6437187df1652470434b91cc904701fc03c83b3018235e441185fc95c717942e9823b08f92a761d985fc904719f43418d730dd235d23a2c0c107420e745b984028c3b270c0ae407f8c3a1dac3b38d4310462b8c60185511aae2a743a2807e95c71d9c3b4876b0c3a208c606840915c601fc38185db0ba6159c5f08d750dd21af46b98bf90cfe31243574be18bb6174c2b384090c3603043b4876507e61a1469586db081631245f08d189047350c32783ad0c3a01fc38180c10ed61da43b285db0ba61c1c03c8c011ae21d0c6ba83f31aae159c4b48bb7231620148db88231a0a1a1c36d8c6989de12d2411c7070e121da43b3882304e635cc144867b0d61300603c807f0e061dac3b485db0ba630042b383f31aea1d163a18d708c3b350c204861d0e8924d601b84028e8b01e432783ad018217942e98d710e8a11f4019840509de24d4389918b105246dc5ed8d7507e62fd46ab4bdb8e861b1249ac185126a08ec67549358ed21d9449a865912f51d160608bdb0e892a7654e8d7497c30ec45f04c658056453a62fc1df03752f6e5ed8402961f00845874c5b828a2f7262ac82f0aa246dc8e64c5188ca2e3a624c5db0ba612dc2b34bd797ae09ca622c783111d31061d69168987b0acc144828286571c9c392832b0ad12d2e0ed8b4a98670ecc5ed80129847060c0108bfc982f25541f64c158566269a608c6e90d89303e8fd8b0897b70e841c78033007208fa43ac87517b53026443871e980f08ac0dd4c0580b247da5ffc4ed01d12ff694683c497ef4a643c04077826a01dc0574b0b830e17ba138c6af098a09c23a2c7450ed61da43b28b0a97eb154425a4bed8aa22fb25f9c7690eca1ba43a186c712f62fc6459918a97cf06148a04be187420e743ab820297bf20c41e14bdd80420642450c05311412f6e32985ee97b300e40fc4bd7a2c64732411c70910452f563e78b65a27206f2592c7c50c552c8e21f8b6510852ba63ca883e8e8b2ba43b587690eca2c8c32b8b248e6b007c376c40b078619c69508b0882eb095424983430b0605d446a88a70e661cd433686710dda1d141c24bd38b0a15b25e8c68b24252f3e01683da979b097433b4bcb86f205ba5e4c6890aca13025e2c6e90c4d2f0e2048642977b00a40d64bbb816e02c45dac25b019d2ebe37386c8975b11a421f4bab89ee0fb254dca9b225d2e9e398929924b52e962a1813f02752e6e262854309812e6615981d6972f18f435a4b8d857606f25c5c2b317652e162778b81898a12fa25dc4ef098a12ea5bec56515c12de6159913096ef11943a84b6d876a004a5b1c34b04ae0e925b0c72f0d312c6e1d68b1a962b1cb4393858916292d7e6198c3107492d766478c8d07492d6e207862a96b30aec0dc4b5783b623125a8c2bb225d1a663748698969f0eb438b4b4d84c619da5a5c289035d2b4615d81bd03b62b440d74b458c222d1229ac1030a6a14625a4c4f707d52d1e24c8402968b07bc0ea4b4396ce11025a0c2a505052cfe262854323992cee27784b0967312c459bc40909de101259ac2e102052cce27783ec9663183c2014b2f807200cc7364b218a862b842778a56963f150c5704b1d8a1e1d442028497080a2b8420d8af096371dd456e8b6710f51d6e395872706ee1d6a58cc72d0e4a0d243234b15869e191a589c2ff09852c4634484be961f0f0c949819090e3) (ReplayFast.packedGroup 6 0x82a5ecc2091783097c1a383a4977f061c0c18f8e97430bec1d2471f8aae1c7a5b9c1ef0c2219124ffc1ed0d7e17c40ea49cfa45a0742495c2190411239601888e4920705ec0bf89fe80df05ec0bf8183030a01bc4818b73194e2d8c00689fe921305ec0be83270269240e037817d02fe00a407348f3830205ec472406f80de0ec447987992332061c0c28035199923ce037802b0762004c0c18185006a329a0dbc3b1036d01be0c1806f197a06040be81870f321bfc612406f830e01bc6818799805205f40bf921080e72e841e3406f8f3201bc0c18cad041e131403989030302060c479844d196523c6194856a8f33060c6568185194e178c0c085e7006200e46258caf0846103405d88f080e7060c6568185194e001c0018445078e20b43cc8073120600c405d8c4a9207060c0c28ca7030205ec05d8c4b11cb08ec057406f80be239403748eb8c26273a472c5dd0bce118a037c18102fa01bc49588eb00d6240a037c18111ca01bc03488f291cb06040be890900da23925d3c02301092e868e591cc971707740dd8aeb0fad2dee0ee81ba96e7061c0c18ca896d300ac0734b6382fa05fc0734b4f8d1a12fa58ec40b0c522c24579d1fb111917b630b84028bd717b42f580170ee12bc6327855708852b3e130919a95930eb48b846c1a27245141f586c103792b063458282953b033c12d8208950314cc29445c98b8a171c2e4870906ba2e9a521c5110d0a12fa40bc309102d28ee9238214943f0d4c1e84a1d943a01ac03789aa943b287c036899293cf07943158c450379274e298853f0211057e31a815e8c5b19e41e8862d1552191a4e8c02301c9273e01b851724d515062a0862091b3180c0d5487984120db410548758b0e1634260485f811a021c411c261019920660f982c903ad01e603c8b628fd301e458e476b80f2279a3b4c07915e10c9603c83248ecf01e451d476580f2274a356c079249d17a603c88188bcb01e42f443a580f20e922f0c4f707cd176e36184b48ba70c3410643f395ce2a4a1cec11b14710e3e02991f684e300841e28217a526064a0cec1db035d04ce2d5836911b1030e2f083c68183290c540811916f501fe2b2813680fb0cb4105407980fa35e403c83b30186030403f8a851aad01fe03e8d7916d2350c1d687670eca01fc09985ef2382215464b832d139d01fe03c807d1af20ecc06180c1244a35cc03f8079153a0304277926b00fa35e41d985e50ba60e741c7847d033a33ac42f8c9d02c60b840828a1d10f1067610b8cbf1a860eb403e8d7916d204cc8c588010bca01e454e80c109de49ac2e9847d033a0ff460a8d048157076c315407f80fa35e4411807880fb01e454e8d43018217942ed864f00fe1fa422c8d7104e201f43a18d7507e602ac6ab8cbf0aa2060c5a742719a8601e403f87e916e62b22055c07907e6355c055917304e234122f0c18325190e860c28ace842f01e41d98a9d233102ae0c48d431aae15442ed87030ba6159c03c807f0fd234642f284590ed6186c3b385e11ae613b42668bbf17d22f9422684471592085c10f8af280ff35c403c8ac107e635d46b380c300fe350c3278a9d075a03043b487650bca0e843a186ad015630e46b986e917e621d415980cf0e2627443e280bb0c5631ac0f283fd19d51ab603c83b3153a004c01286ac96ef07940dd4b4f875a45045b3918b236e2d3c21d4271818603043b487670cf609c2560cac100f22dce1d98a9d254d2b062ed87030ba6159c6a1864f0eca2dcc6ab8d71158206140c3896f19d634143a18ba11ae92b066a18c3900ae17942ed845f018631045bb8ac115912dde1d691ba96e7350c2a88d56969f1194634926a962f20c41e2482381861a0c4114aff8a2e0b82573cb950232292a4a0c50f1559201e8f580a48d5b0e841ce927904062502061c5f501861ab431a91ab100e06860d08012959334642268c3893ff0b4c081480781861ab431a88068d5b350c35686030c0204cc1d680c303b632fc68c818313fe083c62d49ff81861ab430185e50266076c06085d300f22dcc201847d0412089c11d8b4f19d51d168c28192828b060c010814503251ab606186ad0bca06842fa85d300f21d148b2847c8d5b201c06146498aa64732099c1331ae10efe02e84428657458421d41bf80420f0a061c0c300f1037606e81cc818706fc65f81831ae2030c6bc8d43075a04cc5649140818735c40df8cbf065635d41df8d430be61d942f085db0ba61c0c3a180c315ce2bfc324856723fa359c30085ff09da35cc3488bea8c9332fc1958d751a860eb40c185f315fe0404186813310fa45643a1876b0ed212fc26289ff050e0a1415986ad1ae62fcc2708d671a3219240108ae388120f124ffc0c113fe00dc3a88ae303a92bfe2a18551155a355a573c1bf197e060c6b88d4315fe15445734aff8266350c1d6918b09de46dc25a8ae78a1e355a195c1831a860eb409985f301821da43b286db0dba0fcc27782b31aae0cac5f68d7895ab00844b1c4cd07890cae6ab85f30ece1d9439287270656150c186917d1a090efe0df8cbf0306350c1d68d71026617cc06087690ece1d941df86011ace462c8a091b712c62b546ba86db07e613bc6ab84b50a8615443928d7895ab2b2456a49638ed21d940f38ae6877f06fc65f81831a860eb46b881330bca17841df85ff1ace)) (q (ReplayFast.packedGroup 6 0x444b82728013022c0c0817b02fa150c02b805d00b6311c60c8c6118da01fc1da899318ee04d4484830d18a60024626878b00ae016c60c85e70bba111422c91a30072316423480068f17008c043400982f605fc00491a5176631cc1598511020d022e2ea818102f6179c0458477015f00bc058408b90ca0e6c0c0817b072a0e7c1c68033015e1e2c02b805d0f7e06040bd817d0116081409a8c9490cb06040bd802f016211942ea85e711e611dc3c5805d10ca1c440c0817d0dfe11142ea85dd0a8632342b38cdf1ab632e403e864d041e10ec5758840932705ec0be864f0c9a360403f8c9890cb015c1cd8395073e0e343dfc71116bd1e2e69c871182f605fc432432b8dea1ac2003c0070012193c19540938046024a137c10f0f5e1e2a0e1c3430e6106e6107819481e702646254093830205ec049899b037234645328711008a294c0e08a59001a02bc60c80950056309c00a839b072a0e7c1c68029183e0ea4037817d02fe070a049c7110056309c4c981b91a4603cc022838d073e0e6c1ca8029183e0ea400a806f02fa05fc04981c3949e002c3e988331a2d03ce4c98d1900521c44007800d002a06044d989b7038626c48e489bf0afa149c0798277184903ce1c6839f07360e5460f826f0ffe1ff43c89185009e0654179833f01e61efc3d7810e838706e40158c270052003400a817d02fe0a2407484c51356070c1e249ab871a0e7c1cd8395183e06040ed81e7186a18440ea818b040a26aa388c17f02fa276c0bd89e51a4634646908c2513ee150c006810509de1c44618850f18520fac557883a9a4705ec0be830d023204d460d4d21837200344814d19801a05ec0bf8d1a8127024c60c800d11e5289626280e8837300ac613800d002a0e6c0c0817b072a0e7c1c6817f184228640148c1f03ba268c5298a251a3206e468dc2b3020534660be817f0fbe1f5c41891851a2f0f140c984c5051203a2512c00d030205ec51249f782fe05ec4f2817d026e27dc08d8c1a944b089c04c80af183128661cd839f1a31264e1cd818102fa0e7c0bf899313b6011450c8a251a2e070468cc02903f1345e0bf817b001a040a512c17d02f6281c0c08993001a02bc51280991831343617e81d69a170c0417c81d699c7104437483c519c618aa468c21d11a134262aa84b49a0f11ac5fd4bad8c9a2eb2682c255092619ba680c09906ca058267fc2fb04b207041004cfd85ee1bba67cc68d19fa0a1c1b7816f0a1633e267ec68d06ea03fc0b78cf98b662ab267bc555239933ce29b852f080933be30b80390ade15b42d7850724d533b62e685d908f933ae25891cb0789338e418888c994f0ecc1f78ca7179e16343ab4ce184ae0e9263cc615244d2efe3c7804e85b300d416c81d895a7052409a46bf893e2f320d0c1d706e60be403c419998f200d463c8bbf033201bc66c86bf18f22efc0cc81a100de33642f88ad299bb087c1054c9b8d7e0e92476c42b0809068663c88ed047208cc5df806f03da07040d083a493ff00d40eb492f9936243e487846d08de410a487d05708d6412a47ac37d0b7e05ba476c1990419118626280ea839316241e8419998f22efc0378199046608e410281c9074a06841a281c118dd07265df8c7903da118415481a8833331e401a8bbf18f227fc1048c79177e01bc10e8219074a0dac0cc803503a106665df8c79033233742fc81c90025239e4768917121e239a476c92f11da027c47a492f8132243c4974cdd98f201bc5df821d04320e941b5803503b1312610c8c4891b308cc10288d899b3082c106821d0432333e11c83a499373a1c73e84691cfd312610e861103de180c1028b4503a600341b581af05f20e9246cc1ef0c0608241058c4911b208e417c8c9a9917087c6454ccd90623202663c603198718349134c8b8412082c43c8c8a997f102c1e1495b899a01ca49bc7090e2a25b2499c937197e24cc32f895a997f196432b892e997b1034584497786f60dc4106493792be25dc32d8936997714f429c8756996f0dcc9164c1586f63052655c72919531cb433e8646994f1d942da87570a5e17923b3c5ad0ecd329622683c2994316e45e5490f813a026c4874c8b804a087c5a98c7f191606c264dc34507492ae62a88ab897ef2fdc3984c978aa24732647c00d041608240d681b1190e0d146474c8b868a322a649c20b0412323e1b68c8b84b20e92643c1b1060206b2640c411078531fe10f802516a60c040d84c79830e06147f441a1977e08740d0846111a117b601c85ec98e302ec02741c38f2a013a0d0cbbf038631c42f881d70bea068263ad047081a40da638cbbf043a180c1c8839304160d141008c6f805206a20e1cbbf0c060e441c9800d043a300410583450352070c1004c6b8b1a179262dc517021131260f78611035a00340eb4c45807249aa61cc21d041524e649c808488c300a45df445d88c2176422e493992720232299c6dd0dca14cc31045bb8b7611ea3cac795106530ce1848633040530562dd85fa981b0c1c0814c038dd22bcc3154c01841a0d1c1044bf98632052c09a47678a621d9a5f9c46d08852fc642d84b497df0c6c1054be98c2e00e45f44bed84120dac5f5c2fb17812fa60ea82fb041a0dac5eccbd904192f9604080390b7a020423e8617092e03fc202479d88da110c3ce80a697c308e41034bdb8442) (q (ReplayFast.packedGroup 6 0x160c398411d830226e41288255156a18e45c840c1872e06040bd817102fa0fcc0e28119066a267c06085c30b8e171429385210a5614b45458a8d14fe2a441ad835d089e04741c181b504a2095452a862d151d0e0e2f1817b05e60bbc52a8a610d4a205a08ec5e3073605ec47088d70e921aec261868f0d3e04721aec5d5071a1b342fd435b82f605f41ab835d14ce18bc22740c182f6071408c8181133e0fcc060804514a903060bd81c5023206044cf83f3072e05c40be83950bba0d6c060838305d20bdc1778a671522298431c8a8f092618bc227863b0d761b4454685a30e92237c43b866f0d571a84323463b82f605f408c862f089e06044cf8493066a178c1cd8171142a14a4589866f15261ca430d868f1b121cc446988d5128a21dc3a38d048c5f17541c686cf0bf503060e2811902f624740be80c106b20d5c1ae8a5d14ce113c268c4d1028f17541c6814689a307042ea839b072a17741cf838d07a2191c4a481fb0bf61b5c43741478bf6276423d40c1838a04640c0817b133e179c1cf80c104aa19dc547411d8e622a4a060c1c5023205ec0608a6107e606044cf817106b60cd41c280470f8606d443388d71236047403783950bba18bc323868f0d562a2c2be803b828e134401d8adc8c5f071408c839702f619bc40d8a928c5b179c1cf863b0cf10d6e0bd87630ec22a3c31c8a90818305ec0e281190302267c48e83f3072a179c2ee839f008e29fc06087630ebe2a3c3168a92818307140bd8119123601bc1f98181133e047401d800b1066011c53f8289123a0cd41cb85e302e205f42f385dd070a1f0c0a380c106b62a2c1e083c91a3e10ac31a862f0bfa2aa434484ec86b705f40bf8a24838b05f41ca85dd02fe222c5258647038a1a8434f80e8838b17741ca817d1116292c1e886470cfa05ec506835b0302265448683f30bce0e7c52489790cf2291c4f488c306660cc45108a290d5217f4453839b073e065c0fd81c50419230e0be8181132a095429682f70ec21a3c2ea8171071a06d446189dd19f927a60be888b149617741ca89e399520f424bcc17d0bba0e541e886470cfa243439689498baa0e343d185fa911705ec0be8a0d06b606044ca83f30bce0cdc4458a49129225e430d89e3049a09545108b4d148d278e39787290a5a0bdc3af85d502e20e340da88c30de2277635d85fa92f30bdc3af817d030226540b885e7073e19e45238255070a1ecc4bc49d98d061caa4bcc52d05ee043a4a4c3971aed222e3978397111622a63948d76914f011450d488b8e5e178c2ea839b071a222c21384c30cfa1caa445c17b02fe1b3c36681068e131e1c3f184fa8e0f06040bd899904aa29ca382c17b02fa29d408d8a36873b05ec0be839c8d7b05ec0be817f13b2046c4f143978e0617541c6847b072d19be08c858315250fce0bd817d02fe27a408c89dc872f17741ca870307a206040bd817d0bce0e7c0bf844f07e61c1c4dc89f30e120e5c12a825117222ad433c863b008e2dd21cbc17d146617741ca870307a22e542c1834302f629c42d5836902fe27cc0c089b90eba05c42f3839f0cde0e140da88e1240a1aec4458b910cf21af45c9863716ea124429583968d7b05f451985dd072a1c0c1e88b950b061c140bd8a710b5605fc4f98181137225243ae806f02e21af42968b8910ee12442438b7513f62dfc1f78d28911705c40da88a902fe27cc0c089b90bc60e6c2498d05072e186c2968529172519be0bd8a710b560da40bf89f3030226e43ae85e3073605c417982e905ee0bbc55a8b3d17262cb431c8b91092619bc2948d230d761b445c392051712146c445466f8c3618f43378b75114e14ac43b46398bce0e7c31c86788e1317741ca870307a205ec0be844f07e61c1c5198b950b0629c42d5836902fe27cc0c089b90eba17540b885e7073e19dc5c884930cae2dfc23b847d01221c244bc471593860582384c5210a562e241f78b7487e705ec0be87150e120fca383c17b02fa1c1c1cec39d14ed2336326805d0622155c5788743119934d668b883f161134ce1bd823f0c2a17ea698c257044934be18b820a91db125c47649fd8756102c4fe4d2b825e349e2c581529a470c1435286209a4309840674d1980b2002a68bc185001522b602e88ac892f101424b926a99f7161c22f4c5d8c1213843a94c53824209ca61ac3ad08da45fa618c84b08852e861938029054609fc14285f3091e082c0d7825706e608745d04c2d864e082a613c23d046a0e92463c027118d309614282f9050d204e2e785d124d6204c2004c1f832a25841394beb861a082a587c36b03622fac4f64aff80ba11a452b915d15e12bae1e1842d16111d5e1d8875681870ea40614aaf8c1a272a532c3af2375296630784170c02190a004c5dd0baa002425585690ace05f40bd832d026927de40289b693cb05ec0bf800d0209276e1cd817b071a05fc01b810315fe04124dfc9bf00a6016460d49bf9832015462349b7a2622ea44d9c2270ba526c618682729357079c587499389de04124adc103020e00dc28c48378c9620da44bc2b101d12196000895a815f06040bd80ae8f7f478c584478b82fa05fc3c5408ba3f2064203fc40d19090026045818102f605f40048c5d00a601646168c890dfe32cc09a8909061a33ec011818102fa05fc042820f00fe1e2e14480e480ff) (ReplayFast.packedGroup 6 0x1d1e0c3927c8e63016c68347238306463203bc00d00ed1c5630787e886630d5c1984343849a0d0a388c1871a31030e01080c28e0f181c58747058c12329a371c183149d1b5e3b087a8811f0ea404746d58cfe2b92369c3ab1a2d17ae02985ea8d9f08e44e746cd9a422a72360cbe92429124e119892a82eb124c0ba411d8c1a0472060c60d01811af60188a828d57181401584eb24a907fe3468aac83fb07fc1cc81fc8d4f008c44246a58c1a2062350c05d15e11a7e3018b728cdf1a34909463b86f617ea1cbc035072d0d761b8835c8c7300dc38846378c2e3112317c6170dc5150618585408c5b0ec465d45c98b26287a2e3c68d050d17163048bce8b8700d456b459f8d1a0a122cec5970eb1160e205857d8d8218aa2bbcb4909ee25522bac54309de2ab22b8c01b08220f122b7c1d703b207b40f58cce8a9b0d4c2c783d08a43102c0df44d188de08ac5c74491862e309a227c57908a10fce2b885cd0add0e768cb87da872f185416f81d8870b1a1c16b828286630cc4172877687073a9476684691d650d7639185b108f50d6e2ea838d0c1a17ea1a1c06d04290cf692287ac8677046451442f38c2a17f2137c81511ad07162328ac883871a142868aac82eb0954336417184aa124c42441598e861b2a0a3c681054e0a12099c5e70bba0ec422c411d8bfe1bd431f40c18bfe1bd4320406b97e21102003c007188100ee0bd817d027232540bd817f0baa0e3401d806b0bf61b5436b810680d70e5c1ca85dd195635da01dc397072a177401d8647115217741ca8647028d00ee08e817d018200ec091818102f604844c6806b141e124c12a876302fe27541cb81710d1e04cc5098575066e1cc446a88770a4e14842968a0914162844352835d1406113c17785c8826705f4060803b024605ec0908901072a17741e8867d02661aa42fe4133818200ec091812102fa05ec480817f0d3a03a208ec0c10076048c0be817b024224040bf85d5072a17741c6859b0b3a282c22785fb08f61b4c36a85fd0e56191c35386a901d101ae060803b024604840bd817d030226340bf89d500d6011c503406b82f605f40c0898d02fe27543168045140100ee0c0817b0bce0e7c08e89990076124c33b8a728077030435e817b023a06044cc803b008e29a4022862d14a100ee0bd8181023a266406086bd02fa281401d87050a5a04cc2bb817100d6113c2ce8a7310ee0e542ee89e302f605f42278175073901ae06086bd00761c1429682f7026605ec0be811d140a15dc1cb85d502e20e542ee838d00d621dc46088d50bf61aec0ac86ee80d7030401d870502f605f408e8a050aee1af42cd854d14de14b40bd89130baa0e542ee838d0bf611ec35d86d50da61cac2fe86470d1e1a9c67e929514d900ee099817b023a03040be81c500d600ec2cd859d14de0d74227413382f60474489817d072a179c2ee839f0ec61d743af8a73089e29dc33c89490c8d01ae0bd811d02fa281406086bd0bc60e6c29385210a5629b45378a6906ba113c0e1870700d604cc29486211a461b4434f8a5f14c60e7419e82ef06c62092099c17b0302266431e813280d705ec0c0899902fa28142f385dd00be01ac3c28a6a8387179c1cf81c2838b05ec0c089990bce0e7c249849114e629a40e1c6370cf100ee060817b02fa0474502857702e221dc3c088d524024914060817b02fa0474502811f0aee1af41cb83950bba00ec0acc68f0c8e206c1ce4133808a294201dc17b030226640be8a05122201bc1ca85dd038629dc323869f0d4229b452f833b008e00ea08ec11d0bba0e544f1811d072e22a208ec17d0182046c2f3839f023a19dc51a411d8182046c0be811d144606044c8859f0d7a17541ca85dd071a17ec23d81590d761a0c382852d038a15d451c86470d1e33f445c89c31a01047608e80c10b3e046c35e85d502fa0e542ee839f071a17ec23d86bb0d060564382852d038a15d451c86470d1e04cc67e8d331172024438a41c581821af429682f7030205f408d899109261d8c2cf8171072a177443b88c10dde1a3c323872a82b305ec0bf862f06ba041a099c17d120a0e542ee85750ae628e4518869d0c8d04760c0817d0182046c4c889050d7a05ec1b4836506c2113c5118a2b008a134450b40c18182179c1cf81c502fe03044f9811d172614b417b8383129605f45198181137205ec538839b02e20e542ee839f02662b9c1e886470cfa09bc0ac833b067e2cb457686a9008a2ad40cb87012442080a137c94b02fe27cc0c089b902f629c40be836906ca0d842278b03167a25240228cff1569056612a826e8267095429682f7068604cc0ac826e8267160c24987a8823b0e0c060817f13e605f45198181137205ec53883970bc60e6c0b883950bba0d6c08e82f305d20bbc55a8b3d165a18e43178b91089e124c2d583850c8e130c40b8ae70d762dd42c1852b02650e160bf89f302fa28cc0bd8a7102e21a3c35286a1170e2b9c2be852717ed0e0e06085e7073e1d8c0e2c67717210476060817f13e606044dc811d008a2ad208ec0c107060d6c08e839703890e0e0bd8a7102fa0da41b0844f0c5e2cf21adc17d018228cc0bd8a71072a177419d8343165a1aac57341c582fe27cc0be8a33030226e40bd8a710bc605c41c2925b0f664a640238b75102e07145c38527021d0716347869f15ce)))) (q (q (ReplayFast.packedGroup 6 0x2daa1bec37d0bf535ae3258d6a9b1319a43314c9b91a2326a6c3c2bb22a530362a88159181a12d26c2c44d1bbd07162f791c10389360e1de877c838b21542a9805d0389360602e80591d6125461d489509af735ec6bfc64f0c9a448a6bdd0f10c9643aa6bcc64d0c963d22546c289151a1ad259cc4cd16712fc63098bf0838b13bc0e2926a9aef133453247e9871a17741ca832f0fd11ea602d87a89aeb154c80b4d73906215c26b8cbd50321022e1078227011524360ef890c9adf077c258913503791be62db847a8837106c37c863e97ef2fdc36d411d8dea04743228267159935b66788c8b1bc52b9600f8ae49ad7462c45981589ad3015c6d54d6780b6015c6c84d638cf6358a6b2c3111751358e37a86b49ac3087c4da4d5f8dea1b6a438c18510e1356e37a81b10d6a15362a686b09aaf106433b4d53874a309c5a2c321040d06865a281ef035e06840d6419d833a06f26a7cd0b00f12fc637086db17e249aa6a4cc8b043e28c26a3c8f304761b026a2c6b70d5e0c145404a8f830a2a3a43dc83122d621ec1e14baf975e1ad26a1c20f040d35062628a0a9a7b083c03e477f8306077c3bf4d238be617c428b86e09a430dec2dd489782fe17741ca817d0736178c27688969a3f1f143144d198456029a68bc21f17c6337252fca5f2211341e00d84110eb132a60108ca89a0b19345db4d019d9617fc76b49c5938a06fa67ec50d24d5338e86185ff21911dfe3bf8c06999f11d423985e4997f20c48b5887b037d2ad655a8ba891af000441891c111ae0f1a52aca55078d32ee326846d159132a60c18c308e8319342f746658e82199206ec64b01b9329e02a8d98988b1f7c0de4c35830a060c7b94c3187521df260fc3a923a92f8e104830d17c530368e088b4980b21844198b3897fb20c48e08b3996720f12397c72f0d652fde3708bf186ee16ea4ecc05d13b12fb679686051ec12fa602e846b14ee30c25e7c2ff0c412eb62358a4d10992e66191820c963317cc58c4b95a10a18247db4b938ff2172a541ca830c0a18048894b91972243943009088972317fc3029082971313343c04b7396e6180c30390e4862b2e2418a4b8fa03e17fc8124b898c06181c88943159fa217fc7e4426f84de0c525c3d0e10c063eda581cb0321fd2dfe87085ff21d91926266864896eb212c5d64a9387562a4a5b9cfbb0bfe3ed25b8cdcb0c1237fa4fbc78313ed2d0e02c8db2967b419c2ff906e966718146ff4b2d88ca2cca587cf570bfe3d82581c5ff22092bc67c786092071022e0ef808b18bd2bb602a800a936f1f7c40189b695cf181c6e54ae580aa47da56ed195225d2b5e8f580a2956b04ac3dc88029567200c1394a9d840206a2438c871176d2a4e9468cbe95232f540c94a8f80b21df2546c6e70c552a2e1d58c04950742942ff909894ff077c3e987df121b06444868c5e918b20140ed88c504e529de1d58d1894eb087c03e4a7391e617c411d83fd0d7a2fb44314a718faa201460f4a6f84760e5a536c1d503b20bec1014a6b9f1a07947b74a699f9e192c7ea48b983ce22e2533c2df0dc126ae20889aa94c70b7c0eb4a5d888a2972530c32904151f6e2a9805d0fb519c620586710a41297e325910294bb10241ec4a55968620b2528c21b0415293e2d78bd2949713bc31b4a49881211942f64a478a1e101251cc14901cd217e2ec858d10bd28de2f9831f050e0dcc1064a35862e0d2c10548098c9a2022519c41103ce09c2518c17d03020212094c13f02510cee1a6834b06760e4c1a6834b019a0212515c7930fa5056e8c2830d02b60652514c2d503a5289e2508458944b0a641d244f989f22c22511d163096128861b98078943f10341384a1b907e0faa50bc5df142b116442f4a0386f61b7219dc08d09420212091c5f30be22852090ca170246280c0908a608247048c19d4a17944e2cb408d8a5e914b1f5411388a50325285627f8cf3097d284e01a811101f2075c0ec8259040528460f387b2941f3acc3268ecc941b00d41638c0d03ad282e41983c4941338fc72384691c79281e2348eb4940b11a44664a0182fe05f407249fb84b603321fbc19307ee1f424f9c37b08f527a623c85af0b6a07fa4f1c7d5100a26e24eec291137127662a9844093ab1f4c40189b99372064a4e7c19512c21dba4dcc1db173244ba4d9c2d5050526c62fa92a2933f0b4c14149998752060c5db802112b126364c68ed4932b13bc45f499183062edc3ea81dd1162243438b498d8c9a3ad24bcc03708361414202497589da14ec072495980ba002a4aac50109ae12fa4a5c02301d525260868050925719c41e249278652167a48ec3c525420faa48dc91310622412489c7d30fbe24460ee88b1037624361078b70920b008420683c4920316142f248e1a30a1ff43b748df8aa601748c048d78866473246ac3270509234e28b88c3806e1012460cab3088122e60c986950c5522a68aa83c4914f0c5c1d2488b8da62eda218c431086a1f6a442c40b17f9220676d864f1d6921de2a8864f14c921c63c18bb310cf26cc898485d9362082a424c4c514852096105881b90f20cba40cc11101d5205e20681dd04e120561108bee8fd315ac01d47db90ba47323e1c05b10e11ece00d8ce28f53193461a4785830e249a3c0c3af12b11d8632589748eb30ea456e47498ec622020b8c17902e1) (q (ReplayFast.packedGroup 6 0x3e406688f70422246404c822f0fea1f2c068817900da05740378187128e03ec48582310b3a25b43af833703960b8c10983a484630d441034213830e24c407c82111232061406688f7013208bc3fa87cb128e03ec48587f301a205e40ae8213127e251c2ce896d0ebe0cdc19881cb12760ba406988fe8427251c49880f9019a23dc108891901320664594815d030a0ddc166896f1c6e39e408c8213126d084649880f9019a23dc10680f900da06640378187030a0c9c18b831f074a05bc17182c50b7a24fc4ab82bd013a20443f9822e81f306641b3835906ca25bc4a38919064e23d2066c0f912620614066823081f301b40ae80f9126105763a58198819b24c403681990e96033407cc0f912d2129c33b40f98cb2196c4b7895712ee16ea066c0d1113a01b407c80cc81f7046419a831281f3120c253866d12d101b6471819903060614120839302ba24c403688f704c209948cf80fb042224648d088f502c216f44b7895706ce40447398f7d046211ac07c9005004a0f2a108c199233e24b44988183030a0d9411887f501f2491c02f821114c20d0419f896d0427167448540fb80da23dc134896902ba24c41c581990cb2196c4b789570e9616ea07cc92d03061fd492380f912160cfc10940f9925a060c0a9859712da0d04109406d82ba24c41c982410332061407c892904be099c496919f12d203ec48c809906ca08bc3fd87ab0eaa017c034806d1216253c2ca815281f3076c0ae8931048206640c1818502c20da47278219125a467c07d8919189e03e21b4c15d1262066404c8919091e03ea0b0c03505a6074207cc0f9008a288c47f40fb82ba24c41c5819919f223d40b7896f0b3216f42dc80fb12ae2594238890a81f305e40c2809906ca08bc02287fb01a223fc3e481cb02c20b9c2d2893f01f225920aec38b0332095c2d3815d12de298423d42ed9f023e0c3a18f7c82bb0e2c2d3825704b60964494825d12d21d8c407816f123216ac1b488f702f224b41208183008a23fc511815d12760bb40e5877713861fb40b080bb04210576496824111ee011447f8a2311ba16ac1b481790332060c03482110fce491c4e1925b02ba0b9c08c893f04ee251a511c339067e24ec46ec0d31215203e61681988b4f06644078b290b7a169a407c25b11ee096412b823311c606644078ba701f62464953802311ba0a8c0d448dd83060614727809b12ae00dc040480f8b9a24b41c98199030606140a9890b00d236f41518c6e81f717341c980fb02a5169e511895688e3121c1208183030a02741b3865f04621fec3f987ab101e237406284710b4e01a427b892d04323962511c19900de2e842478183030a08cc7ba8e4f08da3df207dc5b912ca06640ff85bf12de16f44ab88e30306061451191a70d8624fc16980fb0026009c0128813186a3dda511c05f033201bc0c181850d0e23ac16b86e50be218546458a231c9e11bc7be51a78436061410482331cee40ac2369014a3430e2c12d826102de467e1938206986b13dc61a519b879a239a213c31f0652109a383c7070509465633f84bf001a18143b351938cfe13028c8c37304ba0e928c6c67d0d6e1abc29e83050a5122160108183075222123b3c76724a9236e46d86b4a313015c22684408ecf0f7c3b384c0a30f13346754c6ba4aa0f6c2978c6a968f102c5754217842e0f0a20cc419168e18fa8c1c4ef0dc9460612b917a93db0abc4f6517f829224e28bec40d03ba020a08ec60d023932ee02d8cba9a0b0eb46824bad80b62eb23a0c3ad0e81459e1d591f692b30eb44ac474982f21d220b8c76302e134d61d58d348e2b00dc38a441b8c1e106a047c021011d2a163019166865717fc19548d1805223424bcc3b51509240e307897891a7184c46941e3806a240a0f0c1e303c248ea8bdc13d06f208fa8bcc155027945de2a1813ca2eb0434230516587664592259c1b1096606b28b9cb0522aa15c28b8c41103ce31c28b7c06d009d2fae5f58ba89a9300946a44a73806229ca8b6c30d040d068630181a09a8f00e46a348f38062184447951698c0617f2001c5530c9e000a4f1c0390042133414889e31809459e00780110341458e1d987a2a2c34a9c70d432b8cf60caa4fbcb49057627da404c3a9101136266c48bc2a2bf13dc67548ad8c9a22b22bbc40b0aed456e41d883f1002455e3c18ad0833b13dc0ce4bc3a28a44e45848bc3037523ce479823b10c61af4104832303e62f02675c02119d527de4fb883e91af0ea42f788d70ef9000e001800114ca0ef46204a239ee6335c6458dd6833b288c258885910c244e4402819d16a1453632e86ca833b0a24136819c944713dc5118b6aa29314bc3705143893e450a38dc75d0ebe1c6a8a3c6452287099c33b513f89ee12c289ecee10c9a3af289dc40b162e29fa89bc3b907c610f23a3c05d0aa61d1a6b6cd6d1f012bb61d4801f15d9068630881a0a26b076c0e842f38cf60bca6c1c55300ba0ea45328d83188124363c1890c915b13dc23488aca26711a409250bd8aaa42f260acc150e5935e66bc864f1ed143960c281831ef542960c281831dcd3f4602d80531bd53f26326864f20e93d2618c820a877f154c1df4e3f84ca03326d9c5b707d12fc633d86f517e136ae1078be397c6082a5e1c1db17852b961d48ae489670a240ed84b29b17183c873486790ce) (ReplayFast.packedGroup 6 0x43920c3c199063e01bc180849117b1034605a819903560c7c193806f01a205bc169823b019a0ff42fb82090bd2267a068c19903560c7c18b806f01a203e611983a5058600d4506824101f103460cc81ab063e0c5c03782d3006a040c0b08307046102d60cc806d0b6616b40d38187035601b42d785b10b6616b412e80b50b9e0664194831f00de0824068849103d1034612e819901a20b14109418784ba06ac03685af0b6216cc05a85d1040a061c5a68268830f06ac102819904ba0344109806d0b5e16c42d980b5063e0c5c037881f05860e94130818681a306ac03685af0b6216cc12e80b50ba2066418f831700de09dc13d82050bd2098c40f81d30c2219cc41180d084c70664037826904c6289213dc199053206ac03685af0b6216cc2d6825d016a173c0cc8329063e0c5c03783a50412124411981e884d3060c0c289331ef902d60cc82a303320c7c18b806f030a084c1348c6f05f60e9412c826504ce02d4473893303d639ca134c5d1030a081405e8b4d1266408a12ec06d033206ac194832707e508c65e08c92817b066418f831700de124c1d282c303320c7c18b806f09260e9414b80f903320c7c18b806f0ade003405e85f304f6323c0d7820503da2f6205ec06f03320c5c18f8283052e02f20f4c183030a393c7be8199047e0e6412e825b03d209a44af82310d0e0e1416b86df0dca0a9c306862084d3060c0c28f7d08de026c7b988fb11d608c20f4c921122e195c48f41ab841a07a40c1818503563dea12ac84311260732129c07914c106ae0cc820d047206aa124c3531a5d09160cc82970586065a0f4c199048a09fc1b9820b043207a2122c2a3033109061628303020508c60c1818505d908be51a827e84230b1414c827e83d306640378c39074a0a5c162827e835701bc169803504660a1c13f85f71a16094a0c3c26301a3060c2d785b111ce24cc72f40bd89260e92036c0bd00da238c3de40bd833202f416b819903560ca418f80d1030606140c38f808357034405e8199030606147be81e906e60ddc168815d035507a6068819903d20a1410880bd00de0be403c820a8423060c0c280d1017a06643a5818705ae3e02068c19905a602f6036819901a202f407c83fc817b0664108874b017a060c0c2822f0d0e08347c0831f030d08be0cc80d10505084e3468282830f1aec0c281831f063df41ff81868423034405e806d033208ec11e828303d3060c0c28f7d03321a1c345826903573e047c181878e8625ba068c21101a201b40cc806f146a309a0bbc31f0419034605e806d01a20c040cc806f041a0c7c5ec40d1927e24c41af80910332060c0c3818512520914173822f0fee0e8c3f081e9057e033414c8199054e1aec30d8183030a12047bf86e912d5033601881d0817b0664151893f00da02440cc806f04aa065c18f80bd01a223fc0bb87f7019a24c46138205060e06aa066c06f030a08bc0668241074905de49f8197017a1f84118893f032e061c49d82e52452066418f825500de060c1d282190491034649f8197017a066418f893b05ca0954036809100de06140bb8213184e0e944988241043208bc49681ab01a20ce413381cb0ec625a2109c93f032e02f449d82e500da02440c181870426204440687f3247e0334498820504930a4c49640cd8732061411782450492091c494896911ee07dc2538678817b0664194831f06c60d844b789190b7e11ea036c199017a0b34036829d04a901b605e819905460b340cb806d00de066418f83a5017a0b340668205052e46d41748198835706ac174c5f305050b3603680cd06e601bc0cc80bd053e0af616283a4853f0c5c61c4255862e09fa0cbc27f033103ee2cb815281f317dc14140bd8332439416990e501f602f4066806d033201bc0c18187127e065c48c836104aa0c5c10283a5125a0b8c1188811101a1f9491f80f912760a4e19c829281f30b8c0c1818506060c1418088ff12d624a40f480450c3e03e212ad0e5032e24640cc8b2901f601b412a42698d0e1a2c1ff4255928e06640378183050e09fc343868b07fe25bc10883a5069a0d3c485893702323bf20cbc0fb00da0664037819704fe0844129c29f0749084614c8198832f066407d893f019a01b40378183064e0c5c6508bcb11ea0e9401a85c312ca17442de896f021219e44ab86c3061625a436f86571fb103ee06681990306061418f837906e608e41bd894716522464852896f0232242c919859d126e3e0a05ec0cd00da060c0c2821111ee09544b48197017a0de411c89191c9e026c5668956817b084447b825112520334126892d040a065c07d806d033201bc0c181850bd20e94110827f0382393c05e8dbc81f7066418080fa832f033410888f7049a24b41028251125206640cb80fb042223dc126892d04a224a40cb821d019a08144a3825512d201b40cc806f030a0e948c88cd906f20dec1408919179a2b344b7868b0bb2255c1e8809b126e39e2108c06d079a25a41278253125a24a4108821f019108460668205033201bc10881c1047217a413f4211819a0814036819903f21c0407dc2fb04fd033649880cd0492091c07cc969079a23da066c93101f201b40cc806f030a033447b82111232026411787f70fc203ec18b831f074a08c449f82fb05fa24a402288fe84630b8c109c187030a0af207dc931030a))) (q (ReplayFast.packedGroup 6 0x11143e98087071e30a244ecd5504d605ec0be817f112e00ac0738a01098a0a244518035006e00bc66b8c59113a13bc08382b3225e1ffc89c91531a5922762ea817b02fa17742588861100a09cc186889c914705ec0bf8103020a0acc27788a291c7105c37e48df802e129a46ec00b10c1225e2f185dd09da05f40bf80e70052225a46bc4a710051fa62ea87e8914f002c50d48a18baa05ec0be85dd113b00ec09a8568911705ec0bf888a90ef00e40bd817f0a2e0412022c18102fe2aec4fa804513751b265b385aa86eb21dc1ba8d0e8d3f451441486c90dce22741f58409081e1a7c633489d909a0fac204840f0d3e34fa445c2d7020521f637489e690ef0dd42078d1490a722cc2cc4823844e3142407c17b02fa04da406cb09001620fa404c46b16111fee08287f7896e039a3fac5d502f605f42ee8137026a0cb42b34253894e1f4a036c06d04a50e3e036838e83d301b40f447cd80da1f323f9c06d10111fc60368b888fdb01b446b47e780da2bb23f2c06d1ad51f860368ae48fb701b444547cb80da30c20e2c06d03891f2603688768f5301b46c1478d80da341a3c0c06d1a091df60368d768eef01b465d474180da1d023bac06d17d11dc60368a928edb01b48a5476180da2a2a3afc06d14ed1d6603691668e6301b446f471380da1f6a383c06d12b11c0603689fc886301b421846f180da1df2361c06d0e611ae603687a88ce701b4532467180da2b22336c06d0f01037603680dc8cb301b43b0465780da3102080c06d020118b60368b1a8c4701b455b45ef80da1dc22dcc06d0ed916ae03687748b4f01b435c45a580da2eda2ccc06d2315165e036887c8adf01b48a0452980da17ba26dc06d0e25129e03691f6801701b4005449180da2fea245c46f07d9120e0368950890310341d1447b85622802238c06d11410f3601482af14010da60c0817b06d10e8e036875886ef01b460f437588221034692436994f60da44d6809f13350da60c0817b14f10d9e27284e90bc9001e036864f000d0d963c686f086c700dc62d43618d0e0a0a1acc3090683097c100433f8d022d02174c2e9035d0cd63168528838f17dc0e382828663103c3158af307d50c4e2268a54861714ec08342ed8c2a28a2168c529150214e425f42cd83ae09640ec42c58d0e26ca15fc265019d0af61ba8108853f00bc084429d852e3cd485e90b2852f0a5c86085571e6d0a5e2a985511e850a4e48a8012850318240d642678b2e191a129c38f1889092634082a50e0d060e26d919280cb0eac0ef81830042102c3388b1d161224ac41a91450af246140c983391a6a019412484350e25093e3f682148493122c127845110a61fc410a41e9875e47da0d5c2f914c228843a54199905244e48a284f70576188c5a441878f2620c402891750789057616f89fe82a70394075859102a503e630785fc81a3084c2cf81af03620b141678bc0817b314c8e6406f80de02f42a98555211902f684b8557210101be7998f2b0aa23ca2036c0d1017a01b42a1819906521a2c396806f01f20574140837704163384106415d817a057407c80bd00da150c0cc83290d161cb4037837b04a505de1948bd081f302f40cc83290d163092068c199017a1a2c03685430652092439540bd80da06640378183017a05dc068827b0526084c2e3831f01f206ac0cc8293030601b405e817704f6171c18f8317042603440378233144903e60cc8293030601b405e817704f6171c18f831704ce034403780f9017a05dc0cc818300da09ec3468543155a13bc0c380d10c2e07a414b80810526171c18f861507fe099c8cd8932852f060c71a8e651cae2bfc72a429383320b4c068427b84d23bf477885511ddd09a692085570aaa3eca133c0d103320b4c0cc817701a2061c13485b900de099c11c8233006a042413d85f703ae0c1c1d28317045d09ee0cc806f133e0a1c18188a684cf06640bb80d1030e09a42e88245030601b405e81e911ea24cc01a816103b2099c308867884d305bc5e582d3063e304c16c424581022f942de8bcb2429061e068819905a60ff42fb818710c507a67ed8ef70aae3ee20c3c187133d074e18f9234830f08ec0c380cc8357074c2f48208830b00d408140d181a205de0368543033201bc5948177030a07a41ba81ab00f230b20d5c48f033106160cc829902ef0664193806d0a8604ec594806f04fe0dd4247820b04ae0d4415e40bd833201bc5d0817703320a5c0d580bd05f631ba05ec177017a066414b806d030a084c05a41ab82ee0e4405e81ab043e054c0cc829700da061405a821305fa00a40724241805a498a05ec0bd048905de0cc806f174205da0f4c19900da150c594832700de09fc247820b06f201e20cbc50b155905de0cc806f03d2086410e83a5063e05dc1b982a3032d05de0bb819883d3066414f80d1033201bc24983a5063e2f82068c06d030a034481341ab833201b42a18185016a1a3457e40d1830a03442ab8f0a81a3061480740b5816a40747838557201502d605a85550aa23c1205acd751e2501b6068824100da06146ef406d80da06640d58327065202d412e81e900de087c012808d0b1615ac34682a31916098e10481a90506180c67f425d8b0e15b2120c19903560c9c18b806d00be349c0f480b5065206641518bd3233908c6521851105ae2cac1c241e981a2) (q (ReplayFast.packedGroup 6 0x31f462387f7193e13dc5a48083107e07743c18c7b22621bfc4ce89bf1a690dd60bf817b008a178c1f085d504a212ac28c8105005e078c3c584f706ea33c402c87f51a6a11bc6be47f5830205f400b8019187e1bfc662478b82fe05ec02285e307c2175412884ab0a320414017895b0566078c1f5883b107e46dc45987830fea1a2c194874b107a089c8988cf084a305ec02282310f1620fc445802f12120e6c0c0817d072a0e7c1c6825116ba31843af801700322d7c37f8cb884a305ec022823102fe0b5c08384ef0d0e0a1c194878b107646dc3f48835230a451441f888b005e00341c28289075624243fa87f704a226fc2f742518fee0114484818102fa1bfc5188c7b041e09423fbc045121206040be80170032306c37f8c7a8feb06040be8d0918ee1d7c00b801918861bfc66447e9808a078c4848c7d19be342467a478b808a05ec16b817f160e041a392c3ab08f606ea022c0451a051a7e23683bf8c9a0efa31dc553011d12de13b8a0088f744e42f744798f321e94625917d18ad10863cc87a51896205c62b437598e613dc62c425183ba0632047c3af011d07063cc8cb8830b00bc0c0817b12fa208c0584141a28a136a04dc0210325023e46e84b4808b011404786391a51019e0c0817b1346026c529404587361fa40478639030a11ec25b803506ea011400483ab04d605ec1c6817f00ce13bc08382b305c2290c26281c1094e002c3ef8833078a05020e0c1c10ffe1e2c89741c1a272006c0a0ccd3160a3452033c5e70bc61fa40478639030a10842ea84b7005e11e401a839b073e08041ba8045001206040bd817d02fe0fac2fd883b100207042888107157e27045d18a3f14fa0acc1288067028204645d441c1896e00d4047847b008a09ac1cd817b02fa0e340bf81c08bf70eac45344b7811e11ec022817b02fa05fc3fd447b811e11ec0224069830205f450e8a3d137601a45774185811e01140c2847b82f605fc006810313ca12dc159801500120eac0be80e905120d6e253893c830b0114047817b02fa05fc3fd8045011e05ec0be817f030a00d4047826b07360e341708a430c1a1a141da826b07360e542718a0122d20ac20e0c2e1030b1fdc0834045811e0ed41358395071a00ec407832f0d1201140c2863b03820d6c39283950bba225a0e0c39b072a17f4554847a830b023c57085110d120ed42ea85dd071a18442fe8aa90bf62c62022c08f0c721fa41ba85e70bc610841ca803b04d60e34407832f15c2144445186890982131427783b50baa05ec1cf817f113a11e43fa8035030a0acc022836910ee29b4639869f105501160c0817d0bce17740e082050026024c02f8a1d08b601123fac08f071a0e54135803b101e0cbc3448ae10a22228c31c85d50bce11e43f483750982131427783eb106a20fc8ac878310ee089c3fa8d1d148a334a451c26b073606040bd838d02fe00bc4728b34913b023c31c87e906ea179c1c6839504d600ec407832f0d1213042628ae109de17542ee839f08f20fac41a915910ee34cc3928897919e191a43bc3750bce178c210836918ae1fd600d83c488f7180c23d47e9811e1e960be817f09c22da236cc4e1148518ee047826b073605ec1c6817f001a2794081851105c10f4e1e984c083f718444e5408f811e3552071c0a5240e06ea047c1fb04d618ec00680e3011d1aa600c81dd0cf3094c0c94463899a287a071c39b072a280444b86090561023e31d800d01c607ec04783e102f605f433c8135026e0c342a184628d3b1dbc00c88d68cf30044006826b0bc6179c33c860d08520e6c0c0817d072a177450088970562290437f845e8cf3489c3f4463b83f609ac31d802b112d18ee5b184c514020a24451446396c613143c58bd6879b19342348b2283f71fd40fd429396ca17ba0fdc26b03f6038c14983b10fd218343d24293811e179c1f081fb0bc610a435540e384d6023c1f085e30baa05ec0bf80e283f709ac04783e10bc617540bd817f03f6038e071895a83f7023c1f085e30baa0e6c2f3839f071a0f3421081fb006a00bc1ba82010cf211fc11f8369189a31b463381e515862a6432d8abc83f7179c2f1808f07c20f34210868f073605ec1cf817f0206041416f86d1052617d430381fb0cf20dd4009818102fe05f41ca85e70bba0e7c049805f08c6089450e8b9f13ea2e7455d861f10390a4e0bd817f04d61fa408181050db2179c2f1808f07c20f3421085d502fa17742b49225001e0dd41498907129a046c64a43cd84d605ec0bf863b02060b7c37a860d0bfe023c1f085e30736179c1cf84230c8a0f340fc463b8c1a17fc3f480112449038e2f185d5073605ec1c6817f0a320b8401a8104811f22746aa826b02f605f40bf808f076600dc4ed8103020a185c43b82b309de038c26284b110c220145d4830d026a1fa433e869d0eb5038e30b83b3079a09ac2ea817b02fa0e7c0bf80e9051244bc40191c1096a150c09b87e9244a19f42ff86a914da18ec392408f913a0f342f185d502f605f40bf8caf011e039c0748015001a279414481030a320acc16f83f703ba335a047c89d079a32bc3478d550bc617540bd85e702fe13142758d0f011e280400689e5020613bc28c84230db21b4467582df06ea104450c8ce30c89023e01084c5075e06040be828901c6228c01a802f19ae31640ee808f0326) (ReplayFast.packedGroup 6 0x242f442f380121792149c009074909f643284cd1181078e02d800a824700242f8926b0b5e125c25f8123120107062f8803505be075c370863306121a8c29c86208157185c45a888d0dd202ac3298bc50c4a076c204897b0c5e0acc27783f081571ba401c8617116a223460886c709de0acc202897b081202aa035c64f0aa201aa0b4c169177506361d483c7030b45642cb41818c9a154c32b417f8c9a19c20bec3b10c0a0bca0bdc1db009904ce005883f07cd047e3048bb88237183c4e5411988d21a8208bc3b1235103ce20583a2815f13bc24840998d1a138c15386b68127007c1bb407f83ca1c92034c2a7124d019e0ef8582809711b4311404788121d5a022c6830dc1010689c84da807f1a2c194828680770ca42e34009808a078c484803b001231f401f8cdf075e0104669802b16c613143898cda808300ec004804503c600fc66f8067121231f40bd817f081a335c1d98037020a4a9c2778c2100aa1f9c0478861012500fe033804503c618e43d28cd7081a334a01dc067008a078c1cd8181073e05fc020803f008602644c14009808a24240048047007607743cc8c7a808f019c02281e3121217540c085e7073e0e340bf8639190a02bc6238c9908fe08fc237822b13de011c4d7403b8012019c02289090bc617540bd817f00d2321403f840f190632441d886010076012c4ad86870701012e0228909191a0acc16b81bd193e1f7c27b91c1009500ee0228909191a150c01d8329194615446444069808a2424033840902f605fc01b88d3020a040c64f84ef056606f43ef87dd238222cc365804b0a8600ec1948ca30e863262025c045121212d4646400980ce05ec0bf80090c7200dc08182b3009603cc08c8069008e277c47e8117052504660c0817d02fe263c02389d681e705ec0bf8045006e040c31c83b303c624242ea839b0bba0e7c0fc82010c1e180c907856b007609f42fe4069801218e4025817b02fe011401b81030566078c1cd8181073e01a404c899680d3011448485d50302177408b811b023206f43ef84a711de23c447c404b80ce011448485d5030205ec0be85dd02fe0124025897f1302046c08c898b11e2261a004c067008a24242ea818102f605f42ee817f001201a4024804b12fe260408d81191316261c194856b01e61e6465740f380ce0114206818480d301140f1839b073e01a404cc79903f101a60048045121217541cd818102f605f41ca85dd073e0e34034898f132e046408d89a1134a0ca42b58231084e26a404c8cc519961d0c660406980ce01140bd817d02fe011c4eb89df022e1e646578725015e03ca004c067008a078c1cd817d073e05fc0c481dd03f201a40048133008e275c08f89ea826700240c0817d131e047c4d2406980ce07741cf804503c60e6c0c481f9030204cc02388e900d104ce0bf88fd00d3129c03440af82f605fc3fa4069808a178c2ea817b02fe1f4c3ef81bd03760acc1138209041e063414483850426256a033c04503c624241cd818102fa0e7c0bf80670f3207e4034802301ce28040438a310512083c09992a7006e00bc6428cd7195e1c2c62c805903ba0064491876c80d30e7c02281e307361e640fc8067121206040348091137e02bc6148cd7038232bc05d81dd11d20da2057c045121201a404889bf0f32078c1cd817b072a0e7c1c6817f0c7200dc08182b3015e2d7c6108c1d075e077400c829286d3013c128c78f0b7102be03480bb002e05ec0bf8045006e040c159810509de18e40578909012226fc3cc81e306d2094466f83af0b4e023c8db80938a86024c3f4425183ba09421b4c17f02f6011401b810509de18e465c808f0a86155401d83291991094693b81bc815f01a4022879900ce078c484817b02fe31f46428c1b0fee31ec01b80bb03ba040c02782b30f263112034c067008a24240578c8500d2311a057c04503c6019c2f185d5030205ec0bf80af005e25f444581050206089c15980691852335c28c87a52262343c3f087de80d300bc1d98068815f01143cc806703c624240bd817f18b226fc60c8c4d189618e401b801703ba318408181e905663112049c329007501a6009817b02fe011401b8103020a18e41d981810bce1774057897d07de0fec04988a104fa081403485fd07aa116a0e0cc29003a32ba04cc7990089019e3c5809904a205ec0bf80670566041c27783eb107e178c2ea895b0ebe011400c801b030b1e643d28cac813305ec0bf80670566040c017800d04a2178c2ea895b008a078c626818516c5019e033804503c6339a033c375008a05ec0bf809909de2794082802f00ce31845a78185898a011450082890841019e04c84ef030a20fc584846b00ce0dd43d28d3880cf02642778185107e2c2423583e10bc6179c211804503c60e6c1cf879903f2019c0ee8cb2830b05fc0bd8045020e27943c184b681330dd41f080450bc6179c1f58083107e07743c1913106d2061404c84230f4a070204cc18102f6270404c8a7c830b0614022847918c10da60c2825107c201142f185d50a3211e42f183e10baa094428c83eb107e1e0c8988227030a01142f387a5084627a41b447f5805e264c0c244b7a262089c25b820c8f1701144848c94830b05ec0bf802f1a3606121bac25107c201140f189090bc617540c0817b02fa05fc255851912b60414159802f06ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b2a09fc79722b201d41e3813f23cd0bbe17784cf067a043a229c5790a46172c3fc8452913b077444e4a258c9a11b433847218e4207222e3c0350d1a0b4c2e382829447015c32b439b804e0e6a510c4730066104c2004a1f83be2a424f6c3af0b2d0dd647585170c261a144d18a43024625041ba89ec8b8f28642e34a1d89c212f250dc4df23251ad61d5852886b30abc4da895f06b21ad237cc6e10dba0dc437c4a19859a076468588d68d230ebc3488599110e1c62506c6010fed27460a489d094032ab4260850713ff136417943f18056182415183f1050527f633f86050fed27d601688e293df0f0c524843c92bb1c1c42549298be61c56205892912b90fbe300840508061c5430083ee93db00dc679876911d925d601c860112e927ae34687f693d31a243fb43d38c0a137c33f83d707a649521f3c40d00362bac1f3844309de150c1e284c50979279e92a89e58be612fa356c64f0d592786017817293bf193c23586ac93b700dc8cc49d7854e0e124e5c59109d925c626687c8867713dc4b883ed182e1a5454d42b186760ac24e2c5ad0ad9208e2058822938708e416c49c188162d224dfc3bd0ce526ee5e38b2d1939134615d84d0936747bc1f642bd88d6016c15e83de935f016c8fd916b0eb200543e149ad80b619345f9479d8c9a1e724d4c05301762b5c2f749a58d1625ea422c1551089268e00689a18c2614344cfcaad133b12fc93584970b5e161467982f29337192c29449978b5e12541794977843225dc14949938a7a130a4c7c60f0c8a355c320498b84b20e641c5842085d300a415182e887df16d42f4411d8dea17fc33d860d17ee0fbc08e458f8dea19ec6b1858f0d61179630185e5244103e61d980f887e30dac0d881af05f60fc24c3c5392291260e3068d5e92ff11344e24237846e07424bdc3290eb70a143ad8286808f13140234975945a2a5420b85b5129d25be34083b1005603ac07a828292db1ba459284da8fd311b4326844d25011d6e17c87e9041909e617c82e1070e0ac213bc27704f21d6a4b5c2cf063e09fa4b4c02911a206bc0d8825f0525027604e81ba92cb185c4bd495f805227b24adc2650191256615d8b0492af0c1c10044f9881e13e445d49519456013a045c07d01160f724a7c02b07b6495424a836688ff17b4317849508fd253601b88c3020a10ae089842a928f274c476493f95d2014249ec1db0135228e4be88a3016d24ee1a684be926f1f4c04d434d806a284c07580e71a160d34158493383be0aec5ea809a9263104443ec2bb10f924b62f985f10a221b82494c4ef17020f1207ec0fd0279248e5e48565065a037c09d49218be60f741968c1485ef082c1048321063224520a2c1e705ee051248fc469181e1d0210bc41103ce085a48cc1df0135147e58289e70fbe1a5458b42f783ce103c0c987cf228a1e443e283eb1612014402786290c56147c17b810f0caa05d44a287b0922f17cc28881c11485048e2878122922b08cc149490b88aa1a9a484c55b15f9241e288850f217524062718bc8813b027402741238be62ab401b812291ff0ebc02a80170b4d08c65438cf9046123f613f8369041523ee169921491f30a146128078868b1a2c94281ab11a9050e1a2836b02850bc634a82f083f30c1c0fc408d801a023247bc5af08f904ce1d5813291eb180447191af14b2003418489e114590cfe1b583f0801f0ed41d8800f12ea03b2124c249067d23c669883dc91df0d1c474c32305251bce33f8aa4883f107c37e42f185e21bca473c05b0ce1237601792a690270bcc2ea8515102523662c6849d05e522ae3b188aa91af0d141b682928e3b154432b4697900246dc4438273239a1a5c38e4281805a00e430b81d512f6090414083730c4911860068193078a0a2423043fb84320fec0d448c1804244ea453c3ab02822d222f3c4df0bcd228e24d82be815b05ac0b180ad041a300419748a198121662071c46f0456038a44ed02103ce3df244bc1630205222e53581dd03ce3f9a43bcc7510cb103c208903090470504584480f875a136c8a287db085e2c2215ec4450c4505be15e816e8ff740e4226905481e3166c256851b01e21e1a3fbc02b09c218ca3fad1b911aa0c9c24782990fd3082c1b980788f4b16bc40947998c2e18dc24b85af05e50dd62d7858509a61754179837514b51e2e017816302091dae01b8a468ed3183c01b87511282143c1cf89030b5e1c1424b855b05e51d9616f85170ec91d9e3258b588ecb184c31b862f007207644bd876511da18f40228d210dbd1d962e7853d008a27cc36f42558c9611b412a84428e2b1254385c41d07b51c1625f8a4f15591b2e33f84df0c650e6e30083db08aa0e6a360c3910602054a35bc52f0a311ab62a886708d47150c25e46338c6612fa329c1bb23c60fb231cc00f0bf90346143828324720d14149400980120342124c009049118ce00487668c4b00246a745e9801231aa1b3c00906cd179e0049194835700240d545e580122a122f1c0091935068600481a08bbb00246a945d58012333a2c1c009174115ae0048cd8896f0024613447f80121c1223cc0091891109e00488d8884300245ec43fb8012324a1f8c00917810f560048c8e874b00243604079801201e21cfc0090e290e6e004876a872b00243b4432580120c921c6c0090ec90dd600486ac86d3) (ReplayFast.packedGroup 6 0x104457388f91bde33ac26484c7028a0a2c01083a9091a215c3e8448d83ce1e3c8c287a1009e014445d86290c560934246810f0dae1eb43d887d90f12251422880c502ea152c35c42ef83821a3c0a2818b08222b9c0f380210be615dc70e84bf09de46cc48e88350f1e45640288c810af20bba2bbc68f0316104457380210c0e15dc8d985fb106a20ec8ac91b70e4232022bbc0350be617c427784f71c5a0b7c0ae82cd18661b820e0c68f15ce00d40c584110bfe0edc2f884c509ce138c70e8ceb09de23b40e08e090aee38b2390ca9f09690b4627786f2842f17cc26085ff050a1c84168414595ce0084347818b0752085c51981450d1e2b9c0c58a47098a2a6c70e87d3238246143e8c4b5153e16e20a2c68f03162b9c010841109de291c3e7879103ce0ea4028810d0fa2051470447d195ce1a3c0c58a470fa2200401b8109056644bc50f8def154b23e46ef4a9f8866384a54dcae7148e1f3c8a285f3097e13bc8d98a8495272ccc7154a85824638224b7c2a712dd2a0e210831f10c51c3e0198b6c824b11ac09246d18056138415e46c99c46180c6e5469b9bbe29cc6cf43659c3a0c56206896285d71a6c1ab82eb06c9062e18a8a8300421b44680818b19c62dfc316c05b058711ac0f9c40d0a71062e01b85f503164a9c542418b96fe2a0c22681f3006e2a0c3688d01062a00841d4818b171e0e3c489418b96fe2a0c226818b03e71b24671418b95062dfc0c5844d074a0c545418a930fa62f74107802116fe1b44680805b0be20b0c4b2870f161e0bdc03e81f30c5a27be327864d22391c3e3878b3d16fe1b44680805b062a2a0c01083a9024627bc58142c3846608e418a8a8315261f4c5ee820f05662a6c59e82c31a5e0a4a54dc31515062a4c3e98bdd041e2a4c4018bea93df27bc388884a83172dfc541844d0d92062c67146c996fe1b44680805b062a2a0c01083a908d61b0c1bb800b0d92212c5818a99895a10f2364c05b0be61b0c5c283768317062c0918b0283172dfc541844d0be2076c549880303ae0acc3688d0100b60c5401083a903162c3c36489ef8aa617c421e89ef08ca20bc93591b718d1062e5bf8a83089a1b4468083a9062a0bfc59e912f031611c2549cb7f0da2340402d8a988da31b445398b8e8da31b44671803316fe17d40098023150a015c549831495330c5454180210752129a368c6d1150610345bf831500420ea441f883315d61692549ca8300420ea42dc85ef1523461489c891084a7094c4584a8b8f061f542f9809b187a06f2543c209010a096c51b4a859c5617fc7114a37804645fa47cc03505a61c3a368c7830faa0c545398911171d0bfe2f98a3711f10b4634684bf04261acc17f86d105a109de1448b6104ed1c3e2f985f10e1e0a0a540c02f016d14ae295810e94fb0c0446b4a7b860601e228fc5f305122a7c28f4a798be60bf4181828294ef104463848539f56180c86146c78dd2214c36340d180720b342f980d11a160a0a4dbc2bb136d219e15d886694d7105427f840484a30944028406180c209345624a659c6e01747354a63860e3432530c3ad0dc61d020f1c1e30f01115e22b83d884cf0d541334a5b8aa61dda52aca470dc61f4a486c7d5121919161d781c48c7f19148a1863e9433451c31f47338522291a162c2c505aa1c3e50c828684df1c3c1378732947b16bc29b8a3d0b0e209a529c2df17611e662c28cf30f31128e37a85ff0c1a030432284a30845293e0158af8949b015c524c44d0f19291e0f380190325228e01788a2902700cc409480d875620320c0c05d03011f361d587cc91b7139c46d49b38c9a26ca44ec189113928d61d58a3485df149c177497f80ae25fa240c01b090126a600b89a892ef08744bb479d80b61e721fdc39907f5095602d82548e3b193c38e41698ba205a23a3c3ad0e8d29163278ab88a33174428c48df8756237a4b7c4eb12dd1e6601c8798838317cc0e045e38052178a042c0230109260e33d89828b1f17fc2c74237806208da4d1c021078909762d7825c932f17fc6b1433f85f60cfa390c3490e41236634289a28b7f161c4cb45378a6e23621bec5bf06f907860ee81e09173006445c4431875a10c23edc3ab0fb51cc61d687308e270eb438945e38926178a357c6f50cf617fc357834f1ac516de37085b70db924fe20781e5127e46ca1f7c60f07dd21e612d8879047d28fe237846b21d5281e5038ed48a33177c16e85189313191c2d845038a060bca4c2c44d1b3d260606a813490430ebc0f48b0a8b630dec1b687268ae71cac2d8872681e315cc078409f904226244c0809f1309085e00d8216947b161c2d78568946b11bc325814107d928c655886b494572804514c56105e503ce00f80f2936711a45268a56835700ec0d5892691f30c9c24788f9041523d601b849691d7156c26e84bc8a730ea440642db8aa61ae2085c8d30a2e183c01b82df072e298c085863d06f214e2164c2db05920a4a14dc29b05420a4a3fcc0330c2633f239bc83123822ce237bc68515591b7e1d4840d08d22032365c32704fd172e02b844d0c4516ee01c861703a9068601a81a0810b0524042453991d6145c30980450b761b7a20dc60f082e180431f841b0dee14e447a45238e6e117a267c9b30399118600d878f230a4564028810d08c10fbe20b83ee878f0eac378433d8c0a)) (q (ReplayFast.packedGroup 6 0x116c1d59077006e0e9c95343d189820f441d683a908060eac83b83af210200dc3a881050802183c21544c188060ea41d683af21020eac83b80370ea214f420085f70b6614dc25f43d1875a0ea420183ab20ee12741e84403875a0ea41d7852f210101ee1d683a907561a7420190770a1e01ec1d683a90756100c83b80330d3a12541d380b1254e116a201c4030d3a01ec24a84770b6a16bc50e4403898201ec24a8033082e100c51644c180f61254260869d09c2125425e84bf0b5e16fc2fb8477006629aa03dc69d0a9614c437080b1074e01ec25081a309c2209a0d1c02f034502c62c3858d097901ee01782f309a6209c5e3816300f602c22a5c02f074e05b4058807b150114c61d683a9074e0eac83b8033254e1172297c3ab0a1e41da03dc4a1176a02a403d80128a2b12844fd43d1806e10021a7c5c907a20d3c43944c1880614c4214850f0d39100e201858d0a5e0bcc28a8403075a0ebc1d5854b2165100e34d86c90f5a33ec4fc869d098217dc2f98403001a17a23d6c69b0d92009c92a85f112691a6e1d6869b0b6a1ec43d688748f6316d417984ff0d911eb62f9894e8f3314bc4ff478988420824600838b04491c862f885898bee1fda26cc6050cfe35142c48a1a88af0bcc39084570c0210a222bc02709b2115a39bc3ad216d1c8626c88c68dcf0ebc1d690d70dc3143c36446d7882649541eb800d092a2a5a289c039022d140e2898502825304a407646c9875a0eac85b46b186f608321e9c41707a51a761d6869b875e435a34ac02322c919b6698820c8b3b183c55445778d12156457e454b87560eb41d484e120ed15063368967114d0e5630487f6832f1a241798395032d14f64a0850f0bee49ba28fc3dd17f22452227c6850fed070e30b84bf03862ab2129c01904a50d963018d48830b0ea40c283c286c7005c00c8dc08617079431441eb83d607b414940e380a602ec07142e9883a180452042778a5e0c2a11ec67d0e721ac2068c68d076603442fe421789ee213203cc235047a01e446b820a838b017402d8d8c828b138c10b403b84660c5c1494005800a00ec3648b711bde051455241c380721e620e0c4c50ae1067e1af8e0e8337383c3268e1e81f71e848c2841103ce22e43d940e98c9e169201dc0fb1c2607046cf819f1b6a00146f78363033603a40e28e290eee296c2cb85430aae38743e081c31c5e00ec49382771c59070670981c1038b193471441c181d217c47098033033e36d40e081c51c3907060e080e8833f00140cf419b85d200146f788f90336377a0c7c4cd22bd03a607488f9031d0cc60f38330831f00146f740e99bbe38242278365031e1f7c8fd883101d2147c01089288a3f03a42278365031e1f7c8fd818915261a3c30d85f30c1613841aac4bf09de46ca074c44f06ca03a470e8019089e0d9450f8289000a0d546b784f71bde0e14716435586ca113c0c787d70f42077c50f8a930d2a2d6a074c18f0fae1e848c287df10621e0c1d581df01d20084205809b134618a431587630d2a30ec1aa85a486cb0d94227cddf1c4618040cd8dfe86cb377c15981df003200142f98def01f60a1c1418289032646142cb83291c5e192c714435f875a016c2534355906620fc2058b0907d6148457589a30b42121422785790a362e4a126c05b08d62032002c35f049a377c00286c9028a2dc2002c35f049a377c002830d06c60a440ee81930f9e066c89c8dff0c02388c06b8c5e849b03ec01a81b306c60d541488365094e093470943658be227521afc01906bd0ba671186011bfd03ee1d583af01f50016174800506c60d7c000869c85d30d943fe918506c60ba45b88dff052218040c981e71c450ba61b287fd230a200c1d484a71c2609340a286c905d212360ee809a86cb0d8c3b7835486c72a4c0748e2a86bf006c5b843558d922dc40a28ddf1b960bbe01489b085d31b24147c2910315093602d869a83830f84542419f85fe37ba0cdc0e91c56066c70e84cd033e382401b80e91c5613340cf8e09028a1b2401085f10e6e244a0cdca85028a1b242f981dd033e131425f8a4309de38b445f917d107e0aec0cd419f881a051436481dd01d238ac40b89a3052220cc0cdca8b1bdd05160748e2b0be6079400d8411028a1f7c3eb91fb10621e842b889630c56131470e86e9097e24a4716850d1c11051607483b70c36182c58282b30336067c0a282e91bdd051607483b70c36182c0cd81a5028a2c141598b77003607947158b8d1c5a09340e08e0883372c1415981e50c3603a42f982831bde2e34716819b049b0d8c2a08d22833703a47158b05056617cc1418def028a2ddc208801b03ca0edc30d860b1c121094551819b038307048fd883112520d920e0c227100645b4139414596ee2c141af82b30822006c0f280e9076e186c3058e2b186e17cc2f882890a3e0b946f78b8d051e38b40148187111a18a431588ab0dce1bac3d78d230dc2043c70484ef127d03ee5428e1c81d31a3c0748ddf15ce00840c58e13121a1e0471440e9828a0a242ff83b70be200d40e082ef1c12093427788ed0c5e18dc24b81130a7a274c4a680e90d660b7c1aa859d01f634ac490424d95ce0084347818b091a3204415879113560bbc5428e1d082223e46f78ceb098e0514145828d03ce013c028824d021e28ec3d6448d85de2a1470e868f0316) (q (ReplayFast.packedGroup 6 0x1f5c54d4ab988d628d433884ef0a861bda55bc49115f629624b3c2d5007d1dc65458a568187030c7a642a780b615b20a2c5990b4a20043ea89b881873cb47a282a71af2030c54d8ef512ce3d5c3b8803102891dc61da80211e761dc44cec44d1339259e7a282a71dea35e454d8d47126d24f62a186568fcb4a9c6c6462d88da0a4437045e985661cfa153c0c315363d144bc8a731dea0f4479680211eae3cec2f48e44828b391402d8ca881f30a9c0a240c39e5a030c3168f451af23cec35a91fb15623d7a068cab31c79030e7a68f631e5a2a6c3168ef51ebe3d1407c80c31af216943ea8f651ec23c742dd82911279030e01c83b30d1a034420a82b309de3d7c6bc87e501864a9c6dd40f98cfe03e249bc50f0ea21dac47a88f70812259a316cef5126e18b47964ab380b61b8a316ca9b1e8a00844798f3b0c5a3912558c46919792aa62348822954b11a43564aa397fa14a254dca9b1e152a7e6bc897295373d1477a8a9781d225ca549c4ab1e8a3bb477e827b1dee11a43e48007123e13142228ac6951f1ccc546c7d50b492a2e8a284da950b00cc08b4a6b845616fa52dc2b3074129662218a5596ce16aa527c02f022d292e2538ab294831a1c37c8286947b461439949df80b6277a51dd1b70b4d28ce3698b7494530b4452b4a1f8d0a1da250dd1590b2d280e02d875893ff129c3ef49fb89c6290a4a4c01d1291279e28384da81d319347af407b80f603a2411c07b1045094e03d825284a301ec128467980f619e2363c07b0d8d010603d804093a701ec52a41e380f6078a4cdc07b133526a603d89a892db01ec4b648a180f622823b3c07b0ecd0d6e03d835a80db01ec036438f80f60e3a438c07b10e11f9603d87e48eff01ec3bf489380f62a3a3b6c07b0ed91c4603d871081bb01ec06e487580f62f9a32cc07b0cb1040603d81008dc701ec37145ef80f617ba2dcc07b0b7116ae03d85aa8b4f01ec2d345a580f616922ccc07b0b31165e03d85968adf01ec2b7452980f614a226dc07b09b5129e03d84a6801701ec005447180f611c239fc07b17651bc603d91a48bb300642b6c07b0de114be22687348a0f224c6c445018c9e24a2214c4090d55105e222873e87b320d4297883e875f116c1d8850f075e1d421e9c3d30d1a00ac27091ff169e1404285856d0bb221d421483d887a71a3422d84e123fe21d45a785070ad9097620b86010bce137c1e98a9504ba0f5a4e2cee90aff0aec4e9441b94b215fc20d8af489b3137c36a8a1b09b227124f2c67f14191aa603d86a893b701ec2d287d503ba00644908c3d032513fe27f86d493a707941d0499fa54e36e2202c99f080926ae2268057197d267e2778bf4901f102c010880f0ee1246603d85a50faa2464148850f0de63daa3f6cf5500f603a43c187ec933b4a9c6da499188d60f9a4b9c07b1321019e3e28f1b00ce3c5a391c07b0e45259e29e84c50d352596287857a92c70ecc3b940c3889a288c5cd80c281e7113402b80f2929f133401084389223133421c47ed8faa244221cc7ed08620ddc21c80728f0b01ec14882bb0f0925269538dae928b077c1d043f785760a440ef83f6927f11341bb4093889a024a49bc39f1e9924d60ee892985760e82490c1dd074124761018a630213040c650810888ff11fc2e249178212076c4a449158c2a1b742db89f3072d150627b8540859318541648293140648520aec61502b90b1634382c4813701ec2d285970a7a1f543d084c5151a026a47cc4cd00420a445fe89368b7701ec2dd8965044e0acc06e87e511c7119452548d78d6a47ec463c4f7117d22e61d887a2808f00b4304915b008d22be27b840f180646ca454c2a312d625a2452c02d09d603aa023c02d0c1206740238b4890b700dc1f7433189ee0cc242bc3b32331205e1d989da874301ec1d047d99b5635c20c7c40d031d1f5e30a8685076a245c2fe43818d0a180c1c041a180520682004c02900111f4603d8784828301ec0a046d78812293a0a0c141117d14362ff867f12e513fe286850709fe181426f84d90dae0bca004c2a3001111ee03d847b22a515ee33f8037133a15ea124c02904911efe2b8915516ed1ec634687ad8a1e00dc4cf47378d1a1da238bc037076a4662373c417149d1b8603d864b01ba22942d240f98bfe03e20eac4c50a861a6a060c1d5179a03020c1c55903050f36222840907991b6e27786d48d9322bc047469d837a102c454469b8a1e12f22f4c40b04990e0e1c185e921c611ac86245e988de11b485a45cb8c9e154451145c988d2172a2dfc07b0e2d161e56c86b48a97392c2358f468a7b01ec61144418aa2155c78c43ad881e1efc5bb43a991c61114262844110b6325a03dc3a9075a421403d86c88a6f0aec56e91308a631b6c5e786e480f701ec34e452fa30a1e0c488416f82de04121c6c60509be1b541c683d689830c44139445b8a1e10ae01584e113ca0f7a20ac68d03850f46091897880f7048c270875300f61a721e4c6091a910e9e3048b5280f71b2403d83a70dce0f44058c0b1093a0f2420a8a290979100e01a811687a30e9c1d5c02b09c2279a03dc3ab00f61cda1d7ca1d09c2161c2d7926480f70e9c03d850f006e0ebc3a884010bee0f2425f43af8a1e12541d783c9147a12f21d7c037080a17dc47b8940874f0ea41d683d1092a0ebc84084030162) (ReplayFast.packedGroup 6 0xbb43e743c3881e247a176c2ed03560f0c37083550042235c21b84350dd91b8679e86938c9a1b821e1cf1f1e2e19341aa42ed8c2e3c3432681ab0da23bfa033c7d71e8a030c77a8067122a184c2f88693078600042278f2f0c9a0bb2349c5f70be223ec349491580423d7c47dc90d0f01233e3fb8f308f9f17c44f48f2c878727a479340679e8a3bd40d588ce80cb00840ef8f231e2e019c20587cf1056136c1e18bdd085a0192467c88909b23d9c15d80e91241222626c8f1e910b00844a447d783923d5a3e5c05b05d91f0630a86131e051b862cb91850bee17c4399841103ce026e04d8f3e8da3165c8c285f70be21ccc20881e70d33026c78746938fee3cba1aac5f70a5222148fd825d898a0d520e4c0c31e8a1844306860f039209747888f0d1e063c1c326836084bb030c30681c91e8a17dc308860f04ba2a5c7a2454b83ba2e32220c5f712f509767738efb1de23bb477b825d09ee295c41d8801236e22cc4bd8ee9057622245b541c98186183c30885f70be23d1422081c91e1a3c0c7898469133647ec65e83498fee3c020e4c54b08822a7c7a240998132233c0a38349039118b62fb89da839b08ac0e6454b8882030c307860d0c2217dc7a28ee71dfa3bec7768ef708d2266c06e91fb044e08ac52b8e3509de00bc38284bf155a02dc0b68bd28883030c30786110bee17c47a284411e061fdc78684690c9a09bc7804441818617dc2f884410fee18347a28f310c1e18347a084211ecd1516467893d0de511067a280c30882136407481ab126a3c7a26cc64d12e5126602b8dae888317dc2f8860f1dda11043fb8eea88833bdc210c64d083714a423483efa3f632f21b0c4f70ee10bb623485290ce247ec590426f951632f2117c83f14ad030e54d822f0d26030c1378f451af214a45598e4485ab0b543438361050e2904182831f00761084176434d8aea19c2198c05b15710afe33d891481872a6c11782df07fa00d43eb826f01860ec415f422f845e09bc0618f45149e12641988f411eda3d4c725854b15d90cc65278330867718b471e433184ba35e42208b050c590afe55f833a84bb097477d422f857e030c13784d91e8a2a6c117833f07de35e419885971eb628f47b5433186620afc061826f09b23d1454d822f04d60cfc1f780351af20d342a243ef84d63bf471a864f069b016c1a64331875e030a15fc22f04de030c54d8f4507de0afc20d83310d323d147a08f6d1ea6193c2a8801915c91a666bc8ae9088218b402d846b15f518b67268e4722663902220cf3d052e38f400c86b888370afc1378f45083611047b68e4b0b6b193c5824441953600d4137822f08360afc1f780c30c023d146bc89e508821b442a2ce4d1c92391c504829100321b82220cf431e7a3cfc71e80190c59106e15f83ef018618041378f451dfa3bb471a864f0da10fbe061897515350cee7a2827b1dee1ae471a422f9e3a08bc54d8953006a0b4c0ec81d7066f0b3448e425d9dfa3bb477891331ded08be54d80c304de09743008f45057e08bc7928f231e2e38e432781250da23c62117ca9b006a170c169822f03b10cc677e8efb1dda38d40928ef0857f0cfc54d425d9e8a00e455383ef152a16d40138db311f63c947918dad1e3e1d0c15f841b19da11f471c825d19de126c05d844113990afe35e83fd08e60afc07f88e484df2a6c13780c30762259c77a83b71e8a3c7401a8c7901d22fb41488a2f028909be24c8ef501862a6c3e580351e8a0cc457e833f112a0ec44cf8f571e9a3d8c19f82911c8a3cec235821723b60cec41a883b0a8a0ae43e088010d3209cc19b826e933f3dac7a88f3f1c9213dc361801d133d2bf6198889511e62bf401a8b0700b62752583c8f31c8925864b0876c95d32bf401a8ae8960b016c2ec4b03a3f645ac3e14afd9ed63d4479f8e4909ee2c0a3e5cf451536030c77a849906621a2444a826b0f950cc644a8afd134a3c5c7918f211e322c1478d86e906612c1627b88f31c722c0e00c86c295fb06ac78e44999536144c061441b8072106c5538a95093216d423e4abf802e2afa48ac6f512292bee30284eb0d561d4c204844516452be627084bf23fe24f6277854313650d3601587cb09c217cc3a9834d088a24f450e4af5881213bc1d54adb89ee023a27fcadb0d69097612e84fe95e700542b64ae9852200640a247e58dd2079c31547cb80562834270893a81872a6c06187e50f962ba479987651e4e3d1416f83fd1e5e38ec577c46915db016c3564ae98f963bac3f28a9b1e8a29bc71d805b006a0b7c1cb8109059a08e45318f2f0526193440a8daf003a15b24a4c9491dd519e614886788f971f9454d8ef514de1f2a162c0350589235e005883f0b7245642058aeb0ad91f2e7a2802111ae03a43e54ae7898a1aba46bc05b1c891f9606187e511ae3cb219fc3fd04761af4431833f04112b967a28e4b0a96016c52c48d79e8a3d8c07488d695bb13dc3f947e59dea1f9479d4ad9889a288a3f2c7e51e59238e52c88e3011d275614880190dc6275256bc5510eed2b3623686ac933b154435c48fb8072170c16988fb045f0b3411c803b045e0a4a3f2ca9b1e8a351c01c83b3133a016c02b87e4933b03a401c83b30a52267465f4ac9889a2b1e1078470958720cc59c4abfa54e36a2061c0c31e992af614881449577008c0c340c38186)))) (q (q (ReplayFast.packedGroup 6 0xfe02c85ef0a0244e40ee81bd056600fc82b4665886e421a331c783100a219a022c0190089153e4d785288897193431143d783be25b21e5c3b3069300541e5432997320a4a022c3d71d822694194834907ae19946c08045049a1b0c28e85ef23d61b4c44d884b08d60cec880822b0c9a26b433180a50a9e15243a440458cca360430d8683155e112c36184ef008a0acc34c9102808b1a0c557860d0bde44e43c886d3107e011437a88850fb2424a225c24d0d8614742f791eb0da6226c425846b206a418c115864d146626b433180a50896153c3a446e5960614a2194c32907ae36042f791390b4e2004883886720c10ca61eb8d810d1617bc89c83288ccb360433284a70dc919966c089a520a2169c2f788012272219c86e8683110a436c2ff866521b10f5e1a483d7139919e67668e870cf23b724e6ceb5139a29ae3268ed4939b01743ed43d786920f5c4e6805914d527363b086e58a0219a653f90e287af0d2402c875f109619a4235824d0aa61a7c3ba8409087a111421884c50772428c30083d68cd3140487546658c1a1d8444c80590bde11bc115869909222f0c15984ef0cd219943724329865200fc14282b3051244c411389cc8eeb154c3ba44538912114a3e0c46f0456141a1a4c7c11b022a6c751834901a23afa1a4c3b31b0216744d28ec506923a0254dc7c115360cec0ee843522012a6e6c089a515360d7c4894a9ba16641441d9859d110a436a54bc0d121a91f063e08eb5152b01743bf4a9380ba15b253bce7b06923a6a535c00b10961a7c0f48a7f222127fe5c690ee92b327fc4ac4a5b8812013a2a5d04d0a96434a3f6c68b06521fb41424a418766167251ec64d0ad919e60ef8678945f19345354a098fd2482c60349e58fd219345b3887493b745c43ca8c80939b350c3b649c58c9a32a24cfc05d00b2329a4bdc3b31c22167470b4967803e15b24b0c0170f99254e00b80bb081e07944a4cbbf0b712516115846f075924f600b86d0923b2efc41a4919806e045a48ac40f061521c615d887091f7006c72948e180363e7a1b1c01b06c5233e406804901491f8e0f28a768f4f005c6e844fb802e10d2256c4fb0fc61e9a094c4c5095a04a2465c2bb06b5094e00e85ef0f220774206825322de1202444c4a712252216253880310f30a444b0876e90d3129c3e9480f95821fb614486a88fb300840ee8cbd081a027225dc377097612422bec6d30bde223c2be47cf90f208223e0c0590eff07a4489443580b210d2316c30d0c591c8647081948ddb183486846e1857607743ec46d180b21a4a35dc02100b21dfa34ec9a520891a6602c847a8d27129c4db45e1856627fc0de450180b210da227c8cb0b2d110602a80d0886f00640ee843593fe301a1a4c2910d510cee02c80d0852f3bdc05ac0830392030c2f88f450c9a0d2405a8469052e0cec2a891330bc21d048fd916b23822c2421d8c971046102422284c507ae113a19dc3c31eb90a5e7a284d90392030c05a83e11e8a11a41a4864d010617c4779882315263baa05acf45010601940e480c30882140435d80b51e860a5c30c81010eee0c34431833a816b3d1432680c3088214040e484350d26020c03286171e2602d408087771c6e00dc18686170b2e46142fc85f7086e082c0098eff041e005443446939dda185c77344419e8a1364220462d83be17dc52d828684ab08ac12a44419e8a193403280830392030c2fb8ef304f611044e28efd1de619343a1862d061a0402316c287028e0acc3638ef886933d1403281c906920f0c7a5434980ca3bc406183491e8a020c3f6409b81363d9a2f0cf090c2a3d6a280c7c11e82185c78844419dda184c77d44359e12185c79c43499e0e185c79b408380ca030c7a280830fae0d247a780e909b645141aa8f0d0c2a3d9c27b91b286ab3c3430b8f3c8693020c7a28a971ded03462538a7e8107020c0618f45069210d41aa844107861d047818f170d263c9c0688031022d113e78086151e6111061aa83491e8a193403281c901863d2c79c8f0908d218547ad84f70b0d0d561aa84359e8a030c2fc81c91de60d24776864d15523bac23485f10e8226bc71a802f02e6004c6d4801500ae1f321a4cf450c9a020c0e480c30c2e0d2421a8eff1e121d0421b8ab31c6d10de30b8033022e1b44780443586920d5626c8f448693030c30b86131e8a193404181c91de63b9c774857f1df50bb620485e08137185478640838882030a032c2ed1e8a030c0328d790c2618543eb85f70be2020c7818f0d08d2208c1a4408385da3d1406180651af2184c3eb85f90bee17c477a84db2272020c40787f70135020e0ef8f3d180e38f447d844f005e2212032cf4501860bb46bc87d71dea17dc2f8806501063d041aa88ce810701943eb8ef5018617dc2f88f4501061fdc793809b87863cba041c5970bee17c41aa841103ce03ec04d406580ca3bd43eb82ed018617dc2f88f450c2e3c446bc83490b2e185c2fb85f10822079c07d869880cb1f5c77a82ed0392030c2fb85f11e8a10d421b87f700ca3db47a08f310c9e203a032c1df00ca3ccc2808f1480cb077c2fb802100ca0aec4a2864f1e86102c34e8b85010510de061872105da1f5c77a84351e8a35e421b81df09b644e45c68888886f3cc448c8f22886b3bd417680c31e8a35e431642ed9e8a030c77a87d700ce) (q (ReplayFast.packedGroup 6 0x410c1da8689005e143c00984bf098a00544d2890d106600ac2b8903288a30f8c4d290528747154c047c67313e2195a039c03f149e00642288073095e0f8c26c909a80e71144257803f08a2023c0398083065a0f7403e823502c62fe45698224811f114401f83e30a3a1a5404784d91c49023e28e808f08a2015c22683e30746129c20487df1006234c43391148a3b0f8c8614451807e0f8c0d984512106077c28e90770dd6034404180551bf623740fe8425081e249228ec3e308a2420c01f86950d3237ea228c7030a3a15240ef88c1081629fc486808b099247ec418888f0b4a2c242908629090a195422888510ca115f649288dc8a3b00fc4448549011729fc045851c8a930f8c87044af81a2022c02e808286771cc44f88712811f00fc527803f134a0cec047832d0116008400e86a91bcd023e25789a520aa020c0398019011d0cee4d284af07c6414c81b80730af9023e19d903a80e700842a9805d00e61ff4047451d8fc2020a257c03f134a147454283e3208e410c00c84ae8a3b152428e8709007e00cc1d98013002a1d74257c08b095d1d761f189a509b241a2384c03f134a1a546f5451d807e0f8c01983b30026269400a851d0d33022c34c80828a3b414c81b844d0a3a41a22a4c9a52091147632681811446020c2a1832d164d122602e86d3113620fc32684691466295c52c880d0912166c2a4851d0e121d8c3ae86609537154c0bf4a9988d2476a54ac60d13cd2a461be872687c712b41f149e78c9a11a44f34a7ba29e037c93d47718c9a1dc2129c05704a528b62268dee911342dc34a8e128d53058c56945c98c9a17221f1c01907c512ae1da914e87c700fc527808307c612aa243c64d08d2121c48944ab911242121f1c3e30956149e34483d992260f6441886a8890f47ec8b58a570aea110a1f1c3e3211e00fc25583e3010622240488d3b1a6e0774206891307b247ec3c98831094e1f8465e8051009e24140df84870b42149c2bc8061158a091c5c544ab810612ac444c05d11111c8610787208eff1934863459d8ff637ba2a5c00b109611348c48b9b06ed12ae1f190b7073e435a1f1c01907c6020c255877f0b3a154c02e854b0da62b6c425825d0c020ec466188852251152e01f805d0c020ec4135874703d213bc3ef8a2d110a330c2a54a2d806628b22cec4ab0762020c3bf855300ba18042ce86d315b6212c12e91210c1a48922cec4ab01061dfc1f183b100ba18040f487df10061674661886721951dfe2558083007e1dfc02a89e11c251ff602e86d31066212c41f85530fb644dc57544ab895612be54a8082895712bc1f18083210a1dfc02a87fd061a082c255820c8ffb384c53d87ff15221ff253dc273051207742068abb12251c861488720895f0f8c041803f095e41dc1d9859d2112221453bc055123723746fd44af8d3242dc34a84ae8d3301543bf44af8c361a647034431801630121f1c019010600fc54a802f134a045c81983e3208610c482c84cd123510c6017811720660f8c821867d0bfe10c482d860d0c721dfc02a8deb102a0774206891323f61e4c0c38b09009e0aac23280b9096e02ca218c02f022e40cc1f1904309ee0f661ec88be87c7045c81983b30c1e167495390591bd623fc3f391b7158501ce03986d3086229644308833095e0f8c4d149fb80a6381a4e6c05b00a637ea4bdc22b08de279a491c08b21a923e604590b4909b04441494275804609d4569880f0a860de48e68a7b098a28e2407cb6f167e09d23f6cd3d0ed91d560aa91768dd7022c84143b988d6016c21c800b049a1b0c42583b915311a66307897b03ba00dc47c467988da150c52c4669865a0f748c0807c8ccb0cb41ee807d04ae05fc2a1917a8bcf2a2c10b40fd876a15945be8923065a03f4009403f807e15f604184ad87ba01f4255c227041e2e2a1dfc55300ba05fe234817e8677017451e425d88d20efa022c46d0c9a4a0201fc045007e0cec332825d00ba1fb425580190d1210dc74c87f70c0a19e2255c69904bb00640ee83b509563acc207825d1d2215f402a899f004e243453f8013107e223c3c985e723662c243158629009e3ae42d086eb0dd212b43aa457d9d660974748840f003207742be86d91d75097600c8689121a230441f825c8ccb0cec01f80450d1219a402e8a0d0d321fb43328a768fdb01743448749881a006400585fb10661aa62778b8112091a6602e87ec8cd300fc75a46658d1228342a28e988a03134c0cb443788d2193455b433b807e01147538689076a045401b89410a1e157c25f915102dd00fe00c803e851f1a2409187f6807f0164022800b0bde20fc3c89139007e0a3c19d87d9086e11ac42688090f9a13bc20486f307561aa4148909c886f10dc280433b80b217bc89c8791001620fc3448a0d086e1f64332884d09de1bcc354829121550a3e01f8059008a0a3c21b833b0bde44e40ee8b8d06ea448219dc0590bde44e40ee8b8d086e129c3e990c521a21ccc4fd90ce851f00fc02c80450d121da42f7913903ba2e3421b861b0dda25e414786a8807f0164005883f008a0cec1f08699007e213440484ef08120eac33488768d3301642f791390f22002c41f8689141a07743ec81bd0566203c81c433b808a1d2434c8059086e0cec83447498d121a643b490488d330164334c6a90512249a280c4a70cd1) (ReplayFast.packedGroup 6 0x1ba615d805b08f63f3a32cc35f136d041632c81050dd21aa41e946e9820a1a343fa868d0a1e00dc4a08b4f0dcf14945e946a39af60a9a32cc737020917f602b8d8e820b18fc08243f7831617f2082c121020a17c42fb86130c1e0fdc3518e8b1d063a347288e891d0e1ba40ef865909de12fc3fb84c50f6639ea351c6ed07ef0414309860f02420fdc38486e70f0a398c72f8e611cca1d7415d86a28f0b1e0c3ea812103be064c1488b8d1dc51c267688e5b1d9e27bc3c243f78c261c241fb87a5854e1d76326864f1fb50fde02d81df145e15b4327912d07ee44aa384c60f13de0a9a376cfc9054d1bae6b985288dcf1e042d2864f1dc10f5e327913c820b041434287ac820b048408288811db2397449a8e84820b0414090805b0ed6102405886e71f9241c40ea8f85206e0f5c81e46e7854e193c36f9117224a3f5485482911265041650f8121036604120fcc22b01b9041628780370246240c47a875108fa16f48f4810516260bf4170838b03f2263a36fc64f224d1b0626285430ce2165c232915915c61002354c68d0fe9120e24185288ca3185c1e841218ca204842b846a38e861b1a07dc0fb0b2d15c630b87510a1e23d423e85bd0ae2185c058447f850211fc0ed8a5a8d3b00945b64699898a1a8a328ce7103c6408a0eac52910621dac3a8840908ca0f140ea86708c7f143c37945c79a923752090c8170241164e261863e8afb016c532457b83ea28da2bbc44d08e1048630d839f024115c647a894c88b719ec22d4565803e276a2adc05312a503e600f87e2813303e404c4549860e1b02293c01f22e110663078418807708e401d434f8b260d3a1fdc39307f514962d687a48a431a144d0451d8c1e1bb20e2c0570389136600d8c8085e3149417842c58c2a0b12257c25914f901ce0c48072827f007c09f41878036061a22dc6031ab50d66303835888a3006c36f42798522056e2cb815b0e45091647582f28163143c46180b1075d04e602d888482431b9c22882450c1e143c01b87ad24de230c47a857b0d0a1194204813911ee11f43eb869b0b7a13148f4810502220acc13c80d505c20dac0908fe908b63e0c148902e88b7116c2578e4e88b7016c22d44898c9e1934816424592ea00e430783b501be1f5c287926f118623d408584650812091447b848923d21a6c15992a7098a13647288e651cc6233472f44d9895e3a7c89e897f1b4d122628788c3081249bc232857b11ea017401c83b5048a23dc8f4869b05664a9c262848909b23e9449f8dd289b31a84420884b22b20f143888f84891301742578489078a20b44198b670e2241d43f48df6895f1a84420884722d6456440089a31aca266c81d44ad894e266a244d041090f2754857445b8c9e155c52c40df80720ed4009860f0a1e49bc47a847d11ee059c09b80df0d35114639b901f0c2e171a1f1ca2b0ab62802058c50f0162116a1ecc47d0b9e23b209cc7690d0a143c30788f50ea200dc47b847d0d36059c8f4810505fa0354170836b02710c4e2ab867084a7174450a41fd80ba154c52c40d18882371a045cfc300e7006401f808b07c6034403990d50d120ed418981fd07b2319484141fd8d1242d401989a10dc2439a068c4ad01a2022c18983e3010601740fe843704a6232c44284512235094e0fe80d1010601741898437076a129c40187df01160f8c01f829110ce00bc08b88dd08a2389c129909e88a31444379911883fb0c4c041805d094e200c3ef80d1011601cc1f18d5110ce122488040d181160c4c1f1803f01a207f41e7c0fd010507f6861805d094e200c3ef88670d1200cc4d0911481a3022c03983e321fd022e01f808b076a1364041803f095e022c0fe802f0d120ed4068811707b229da0fec08b0aee1a244aa81970ba200fc01783b5095e07f44a0850f0baa15949328a210802020c262840901a2243402a8a0b123507f601f808b076a237425783e31c0e23e41e7408b895e077c03983e3007e06cc017808b2166248c0418117152e420402a840b1c1e07f4212857c811700fc03984af005e1a54707811701164202220c0570ad90f3e220808286270c4c1e789a508a200fc243802f0d120ed446e811707b2379a243c3b5007e147401f802f022e00fc290852700aa1a24243903a8a4f00bc08b90328a430074045451d810613662b28a7b179111464d283cf06260f8c01f802f0a4e045c81b43cf934a01cc830431388a20c4c1e789a509b200fc34483e30a1e2df425f90690106140481d80210a41136622883cf134a00fc01783e3208e0ed407e80130106005429043138626020c07e83cf807e114403983e30d3a0ecc01989a509b2417a189c51d079e114402e803f134a0c4a290c05d01a10c4e0ef864d062615dc34483b5005e255446e81971bd211cc28787f908021bcc6fa840912da37ca189c01d0aee1a240ef864d005e25540cb852107a2143c4a085d50c2612fc3798a210a8610042628409062640fc4b6903c8a4300bc00e811720622194489844d17bd140634489410ab2143c51085008a3b0f3c228805d00e600fc34e83b30066004c00a80d089b3004c00a92a7022e37b481a8913089a33321e7c45100e60f8c01f805d0c9a269482f9047076a1a24017850f1282004c25f8543098a00542dc8a5922b211942008409079e268c81b445188a201cc01f89a520a2))) (q (ReplayFast.packedGroup 6 0x6860908197001200cc290850f034211f47fe8ff71ff63f8c31f8ff9073e3fcc307890311ea1d44409846511d62334780439f8e8615bc3638c0b05663274780831108c106860d0839e824300240198117024112663c58c9d05fa32dc17041218012143c0cb81c308fa00cc2908ffd1fee3fec7f184991fe6183c48187510baa1194475812089333dc454786f31ff10ebe1598c9c8247048c2c483ae873f143c00480330c2e18dc31788ed08ea175c679853f0f16209a0e1cd470011065e00480330a42143c1d98689073e2df40e184bf0a02269424c8f450afe1a6c0398197233210067de8fb51f7624c47c441978d360ecc00480330a420e7c2878689038612fc280849916fa3d142bf8013002a26942628ae10ab213540cb85d50802102425280b3044e0f1441591390f7e44c487382bb20a51a6e1d980090066466424c850f0d12070c31f9013001200cc2909015073e40341d984bf0a022df47a2857f098a28447ba457f802600544d2908b1fde420c81980731f36227c6fd805512b1126600480330766466434d849900e615fc1d980090066004c00a89a50a1e1a2425f84c503862df41cf852100ca017435d81d50c9a3f2c7eb89311fb11aee7ca8f8d1f26222c3d9469b893215fc1d980090066004c00a850f0d1212fc2628ae10ab20e7c26a81970baa100420484a50166089c33c864d0f7e444224cc3b3001200cc8cc869b0012143c34481c3073e15fc25f84c50066148424c864d1efa40ac8148a1120411a6e004850f0d12070c2bf83b30066004c00a84bf098a2b842ac84d50baa1004204855f0cf115fe0048033134a143c34484bf0a02070c1cf85211fea429c2bf86518c9a428a2bfd0990afe40e2316c021003e36f224cc50f16fa019402e80090d1212fc28081c300ce07521f1c68d00122d3c51084d307c5054602e84988277054409d4435803e10d22f0c1e50b7d16f60128b548ae3403c2afc64d2045125e6e080571f3511f624490110c96405a230c7430e3d10d62268aa123110f6600b838e86eb0dd487e423180a615b2004c8170011077e01c861707b218da058c1e50869002605880088383192c080416f8dc6266a080c3110e4500fe00d8fa4801300fc00481011f723e6c004850f082a3dd434687691f6a2d3c2628e5704561efa080c03f0a1e1054004868d0ed204048438eb72022438c01081df0fea33e403291e900b21782080c03f0d1a25042a1850f082a1da43d88231001205bc75d882d1cd63af475981010c9618b20b7c03f0d1a1fd401f850f082a1a343b48231001201940b7901521161aec873416f807e33e48f482b30a1e2d3c26284150d1a00dc004816f00420704382840108120f1441588312272266c8a990168383002401f868d0ed2143c20a8cf923d20acc0b78b4f098a01cc80680730a1e00243798a11202505be7f780730ece423206fc1e7082211842cb40d980363e6a01fc009007e39fc01f800920ae00fc436800d00123e240b7860f0c2e414c06c8fe503be4174115864b0b7d00fe436800d11b200fc004908721ea143c0b785f70c1e185c25f90e301be404201fc03f10da236400680091d763a44287816f0bee183c30b84bf1d66037c735403f90da00fc46c800d00123ef47cd850f02de17dc3078617097e3ed47ba80df898a0aec8b9403f90da236400680df007e08ac00481c10c961d9c2df82bb03be362c0b741c184560024846850f02de17dc30784bf0dda43a20b7c50f076623d43a8847d11ee15c206fc00901be3fbc28780d9202e192c4cd8831126e17dc30784bf0382403206cc50f10da00343448b7d15c212fc2af80d902dd037e436800d00120ecc1f0861701be241c3d688f50ea2125c23e85718d3616f420340df8012185c43680150ca2192c2dd859703b646140c9829112ca15c406f90888ca321b400a80090ca242342b880df81be210224bc617097218dc24b88f690cb29c42d248518c9632a2420c0650c2e143c47a876b0ea223dc20484bd0e223502416ce6b00e6395a04cc2a3124d01a603480988d47006c35143d9892e0f623fec01b1f411fe67b8801d1ba91f8e00b8dae8faf0aec3c2c3a116961f421a4c01b002e3752004c3b30692002239bc01b00323e12033c01900cd1c2600d8e7a8dd3006c00b8d948d83006447d44b3857612ca351c0171bcd196600b801b1c090f4600b801b1c0506ae18886f082432334032406780363dc2004c00902420f44033850f02462df46a481c482430dd41e880570356019c1d98037002600946d3812103560f4402b8067076600dc00980251b4a364c03dc66300f50f46090806703660f442878b7d006e1a244a0855f02de12fc091839f0d810f4605881ab110206ac0ea8e9683571a8c1e886a303561962360c0290222036c1a0465982420a9c326906d0cb244821a0c1af068206c2004c067024600220eac0370a1e07542fb86c08163048c2c480b08d832ab436084be8cf3286c1e2428f8c9e42a2082c2a90b01019e090810500e60a3c72f864d01fa2a4c033428f820a06ac082828f07a3184c1e8447b80b611b468c428f8242041403986790dd211ec1478fa28dd30a3c7c2447b82420aec082867900e6016c23d828f1f4119e6090810500e6016c344839f0dd23f644a0864d0cf11ba603986890dd23e347c8850f045612fc376c4c50f7d) (q (ReplayFast.packedGroup 6 0x327229fc41d0f31149628886f68a431a1452c85178aea12420d3c15509de069a287d1331cc90f7e90680a4879b2be401584e10be60f7c1e6925485632dbc51c830305611406159884489fb005c05d88070bdd13563cf91eb1072210c3e144cf8d2e211a252c8010981123600b81c8857f0b7c15f415989ee056223ec46f0456133a0e6c46f039911d62378baa88e7188429985cf13e511860f288ae886713dc7e9440593ae3eea1f1c46f00b2203219ccb9513d1090e02a801704850c2e00b856c856b251473241f988de07e2121c1e5081e1b4c69a8725111e196c18541c9881e17ea06fd227222d031601c8117018a00e401985d900b6399c06f8e6e818b07242ec80570486015c00c83b3254e37740628de084870ecc9538dd4839307242ec805700b6043c1d992a70032184c0a284db0b2e0a343c887c5230a45641218a6f1b39090e00c80c502ad07262ec805700b6043c30983b3079608ec35e83fd14da0acc12f916d0e7d06d630988d30a2e0b7c4a3410f806e045c08741758aa619142f8808e821f00dc0ba807303860ecc1f081c90672043c9538e3300ae1b7c4b3410f804210e426381dd0c9e15444f689210a5216642df878f230a0adc15a91c1110e12344588bf5051a09b412188a10e36168c27e886b0f6a06d4087817900990ce601086e0839305d403981c92162193c00c83b30ada015c19c43cba54e36520e4c175057601cc147892082eb00dc1f182a700ce05d420284890c1e070c13583b30a5219148e081c906be4a9c21989ab07963792219cd671cf201ac6c8440587c60a9c03381750386290421c84cd20490f8e1538ff487970dd45fa434380b61b2452c41b9837201f2153c175054e0d0c6bd83430386068401c80210c1e1914294814503922ff414484c506be23241f18599110e14a48e080390c1e0f2c02b8da51b42368c6d387430b76154420287190c7a1cba1a1c1c30342008452083430c9a23242308433039201f45648e3088c323cc76b443394821c443a3883309de18bc20481011c550d0e52088f3004200e41d9852906be4a9c1e580571b450a9e3288175038600643078039157a0a9c322852903920d7c1a143e387c61af21a1c3b300724a9c85190a721523a5c1f185ba854f23cc52082a71d350ce69538e0282eb05d40338343006e0ecc19c90210c9a4a9c6ee83f780ae259a19cd023018b10440f3864d0e821e0426d879310620d7c3ea87c509b2040445d8a470c52111c19c866b042a1fbc3d580c5009d0d0e0ba8ff483d301740f4417583860d0c0d08d470866193430b83b307ee05d453543f78c9a0fdc4f7867d223105d602d81748867008401c83b30a5220c48e0835f03be13bc25a92a70796015c21984d91b390f2e29480390c2e261465f434391920d8c6a381c30ca200e430b83e10c8a14a42d2835523820d7c3ea8e951176077c10784ef00fa2fd474f417580321b8c4e9800b0b721f4c446828d10661e3c0abc01903ce104445d84d9009e18a41a1815702e9070e0048fc30012070c03980ad12e5070e00483b30796016c02b8b2f03864a9c6ed41c380120ecc6a392a7038510d62268564879700641e5443180ae32a220ac05713521d5452c440780ba1762200c16302690f8e11d816311450f2e00480770ad90ebe05a8f1e873f016c02b8d9286ab030c05a835486eb13bc24c436b896e0832170c32d07ba01f46988bf90e722a420d5c1ab01d509162368a4483ff015c035c551089a10d459b806a83ab007c21c41c380b6015c6cd41c180da2d2c1ad4197822a09ec7df81971f7906ae4e580e48343185c4f14197862216648db873f0bb62282091c4cd086104864e182928203007c65240fb8a52007c226887a819f193483640b98aa6017432b89bf112502de4029156815b193c326910c80ef193488140098a1e01dc5a7800900660ecc1cf80770f62183c2878b4f03fe065c0048033024101de03b80b7015a3d1203bc50f00121e2c03b86170c6e18bc47a84750a7e0912056c0090066215c08a8123016e065c00480330a420f2c06780fb0c1e1d443b584650812040482e905b1f12415c4cd80dd03ba1e4c113804f015a02e44be4101801200cc29080b7079618fc0cb81011f7a43d487c81c106e904063708a6903563efa07dc0090066148405b81970c7e040482e905b20663e2482c905720a6192c07d4101801200cc29080b7019e065c31f83cb0202100437090e721ea43e41ba864b151d0406846908b210e192c0d540cf816e033c0e18fe4819f18fc05b81970386405c23e8f750202404a05bc197001200cc28780b70d1a07fc5a78769019e04861e986e6819f143c05b8b4f001200cc1d9839e816f00240198121036601dc1d980b72332019205bc00900660ecc02e8197016e004c00a8d7b03a902de09081b3034201de00480330a42143c1d98163229e1e2c64e82fd05c20e2c1b9836b016e25f403b8473019d068638b812300ca065c004803307660a3c02e8af3002504860cb850f001200cc1d98121076e06840ff8b4f0a4a2f4c1cfc163080d068638b8121076e070c0338197001200cc290850f08fa075402e849900c904860cb850f02421a3420a81ff169e1da40d083e307a50686004850f006614840cb847d0c7e3ff47fb8ffb1ff214947f987430d8e0ebc5e94121801204840d0802d0e1d) (ReplayFast.packedGroup 6 0x1b1c0688043024e14a451a835f0115032e4d28197019602d413d837b0e1a0562065c9a5064e058c59381350a86162c3be85670b5e032c7dd8fdd22663f7a0cbc9a508ca11a47df8fbd09ee1fc47dd8681019602d413d8d09106e216418688290ab20a1a065c681237223540d18bc7059e096c14d40039f86000c0cb803d0196006c1dc8fb6824f000429491fb08ea2c247de83bb0c45032e11786831cae193406881270f52208c05a8e5b07ba01f4334860d04ae032a093ce570c9a03441cb8233024e205409085d8845f395c56e8e62839b0e5c19b82330241069e2378cbc832f000c068803d14d209ba093ce570b92363a06dc6d30ad9022e27b8fbc80873efc56e8fe080073f0c7c78003008600f47db864d08d21ea404580b48087000c534803d00861ea405a816317f21fcc2778c9d05660b2c06d873e808700bc534803d1f7e14a42cc87b92382200402180b504f60c443f08d0919ee13043be873f09de132417282950566478409340438a5247ec0b18bf9008612dc10689bb061a17a2021c2cb132a3272001c03d0006010c0cb864d1f7a3dd427b82bb0cc620fc45b914d07d9065e0cb84690f5202d41f08163065a0f745fc8b27096e150c2b191ed0a6a13bc17e878a832f3ef44388f74808708ec1ee80b511e6010c3268fb68087010c27b81598f523ef2021c0430e023ed2001c03d14d2065c0d381591f7a11a42a891ed09de126405a800303f905668998f750576198c45b8158834f3efc7c18fe109ee198c11741978476218c186873f0a520acc8fd916b137602d412e819681b712dc2e9403d807a3f3a021c05d0d7500f601e80db1f3a3e140d38e531f3611a44d28fa5226615447d189ad0d0e0b1416b8843109646e47b89145227202d46038b0900861d7a0d3cf9b0c9a11a44d28fa5226615447d1802f0d0e0b5c54491b9061a02d457f82b503f9036e01e80db134a00f47c740db81b63e2c7d984691f8e0f8452780811cb2069c7bb822b039a3f1434382d7070a2a248dc827b07e62c342578aaf159607947e041cd839a095444c854304f60fd4594815508f5069e01a8fb308d20ec40098015004e371c0298491034e26a206dc43314d20b5423e868705ae46e413d80da856b21143bd40db8d0e0b5c8dc80b515120c341c28a69076200ac8a780d11f6e07f412e805d0ef6210c4d98155228a13bc58481070812036c37e82b488fb3e5c7b78f890aa211a423e8e51128a26b47c688430c0218343e0447d93c213446df443385aa3f4c5348a4f08f90b5653484330c2a0b547cb8f8914de0e5c2a88e51044e2eb43ce84ef02aa294a219c6bd006a0ec40098015004e1b2c219850e8d970b4c11d83fd02c2071c18087888d7b3e5c7ca91331f1119b602a84908ccb074c16987f5091e30b401a86cb0bee18922e7c6810fe904862e1861102410dee7f08a991f7d0b3600b8dc4807b00f47cf40cb847e150c1bd82dd230647b2045c32d07ba058c5938bf90a8612dc8f682cb019500f6045803d149e3f0c1188683155e0b34382805b0b9e016c332438780fa0f7412b823f070e23c2166c6e71ee908c601a861505be0b340ae8683155e0cdc101807d065a05cc1c8866c807b293c068803d1f66396402d82311eee08ac4a28fc10c022a52118c3b1072e00d41138013004e1af201ec0d114d20ec41188027002600d401e82b5856a3dec3738aef0e0b0f0c72d42b59f060ad47e6403d8c02183401e87050e1e1c5e2a8800713e219ca387c60d0c0225ec72b47059eea393c02d86ed948a131415e403d8c0203447df8f831cca016c4d784d504561f043ef80a50bde00f46034231880608c2373ce57128a3ed227ec55109a108c653482310c0218347bd84db0f823972118c2311b1e36f44a28dc88463005c1188e5c89a3015c00b8a58866f185416f839702ba00d419b43e584560efe02984fc81a311a42378e5681173e7c068840307ca02d41df808b1eed0efe26883bf1f79134627b8a4f115a395c2688f7487cb0f947e28f771f66293c15d84690c9a19a472c91530a86016c42787de87cb01f41ee8257065a0f947de8a4f0cd208fc731854306f21ae456987a687cb293c334854307ca476c234882c8dc3009c95146c988d219340fe46bd89fa371a287c2690dc217f472b42698b4612442348e5681a303447d28fa31f3a44cc7cd40d181a229a413486c9022e00d401786bd0a1e01747de450f87ca143a364cfc71f8a28147d946c78a1e398a068c3b101a2000400a8a69229e004c01a86bd1f8e3f143638f768d7b11f47f08aa51f7911f627b850f06c23efc23e8f7481a302d4068826b0d7a3f1c7e28f771f660e742348e5913c212646e384ef00ae124235ec26b0d7a3f847de84690aa21ae48f683751cc51af653486bd13c215b4287805b1f7e0e747ba46bd8d92293c37340d194d21af47d9803502e6034235ec03502e61b2452786bd0dcf13dc370850f8a1e395a370c6c30da7014c6e246c994d215b2363c39d1cb11af673180531ba11aee2a989b28d3720fc425883307cd19ae34686458036103431fc4db228a0fac5c286788bb729543f4439d9b0e0e740e645d99046396a2ebc3b511b9029e8bc80a68b3f2e0c2cf45d5898a150c8c945cf953602d22d1c46f0921108e2118a188b1300d42bfc2df122e05722acc2b302b114d601781630a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x29c7d085771b99029e02d85ab0f3e1ae42368543014d06061b182971f6e0b6c7e7415580a62d0a07fc61700123ae474889e31d6102be308850c802300d408b80af002203fc1d98039254e00e403a810f1c2503fe85f80ff1d1e37e400c81131e4e41dc16d907c81ff00847048113010603fc7508059066232a207fcea701fe044e01a92a70bf2205401183dd00fa052411c82330c4a213407240ff81060b6c8634011802242dc8428eb5003a014c07f85ef0f22149c8768a4121c103fe01c861713a900460088765021d01d608581b48023015c05780110c2201d4530907c80eb015c03a89c51d5101d622680ff089a007403a85652189004600e801102263a3a076c55300ae2892008c011003a017c076808300fa00d45648ea90c9a2af4755867d05c103b6753801d218e01d607687e88023015c00e80111d463a3c226815d1d52076c3268155010601f4196820f17ba1f4c3cd916b00ea2e948c4415583023aa2008c01d0022044e83c907d0c9a11b416d8083065a1052008c44d002203fe0418ac700f90046341811501fe31e431c8011072e0b7c0ae823904660424183829304060c6c5f7835306960d44395832b001d03fe08a8683003a017c01a839705be057404082390466042418381130526080c4ad8c33063618c431a85b708ba0cc425482f30e761cac2a1918901db1c4442540af815e02ce00490b6815f1a2407680b3015e1a24004877f003a00242a5907a81db00ac3fb84e113fa28342f8893a81670ed401a92a700123822057c00900b6017407e8e3c811702bc36a4031811603b4001800911e608ec104820f01fe00c47c3904b208e193454688ba806303fc076808b0476082400183b515ee3004479803102aa00240678acf0a5202cc8fd8465060105560aa808a81ff03b4045800301fa019402e83b500624a9c07f415594e627a400140ff8476083418682091802000c1da8af7159e0894472898b046e055415980ff163e2ad2180c87716110b5e234864d00322ada0c1c44d1be10406206810082db1514856407b80f63eb2076c00301da00240b6905500060ed4431823b15ee0c3410480150e4103b607690ec82db01ec7d340ed86024154045800300120ed401880ed066223cc11d820918022bdc1078acf0166119427c90e081db022c16b8003030600241da803111e608ec431820918022bdc186820f159e005407688e501660cc40b6846508ee12541c684f921050c06001800902323e9a16bc02105ad0bf650d84d88007351c00141c78386420209dc8691175049e2ae83250275000e11d81270e96071c57b82fd000608241078c0111e600c456780b308ca0c0411d81c715ee0054104820f10c60c3401880ed00ef01dc86b4301a0be13e482242ffa1de193489042fd824e08ec3a581c70412083c6008a6f11e600c457b8015159e02cc23282ff05fa413c85d8faf0efe0b5a17fc23b024e218c3a581c704122bdc0188015041e0c3417f8301209203b4198c77f216d0c067d582ff847630040e3820915ee2b3c01880b308ca083c08c84f909ee071c57b812704760f7404180310412300456780b308ca00540e388f311ba19b471142fd823213e488a42e589ee20f216bc23b0062218c104830d041e03b2153c1b3211a0a9c82042d580ba0e8a167c1c321bd049e0b0808a811f00ac047408b824e022a162c0b51ed1000e0018fa8824f00c40e392a7024d071e2fc833e81db165c39f9185056644d40c8400f81da161400741698b5e05a20b0c23b05a605841fe81c706022a0a045c23b0062083419f8c0101150ad605a8f4e8537114481a4295a21a2ac484b428788da07f213dc5db1b8509a621c8f8484b7070c7d9425180a612b2117c551068504667e7807b134a046411788e0823301ec4d2825b04a2000c03d826904f601944ae811884f7000c354807a84d311a47d286a900ca0174383869a84b709447cd8a69000619ac03d4255876a453c19381630b3d094603d89a5045f000c03d868d13d6283417f83d2824f058c117407b80f63f3a06dc0a90109032e02e855702fd01ee7db8421000601ec06581271f36193406d87cb1ca5049e00083cd0671032e0658f9e81b7005425540cb80f6000c06580010799032e06d80ca81a314a48fd8b0915ea0fb2065c07b002a000c1da80cb1f7e3e247de8e57073a4a8c7ba407b800601ec0688f9b08d2193407e8eeb00ba2ada068c07b0006034407e806500ba10da068c00301fa01945278e5707c6016457a826880f7034403d81271f4a000c32682510662394a128c00301a201ec093864d08d214842eb8496824f000c32684690d0a138409384be832f1a14013863309a6065c37b856108ae115438541978a1214fc1cd407b81a201ec7d2819703c6394a0cbc1971f0908be40f88e50347126c366419788d23e8c4668eeb005e000c32683b5032e4a9c24b41978922296427785430f1649ec06a84bc80f7293c0cb8a3d00b639447318e6500f6393a0cbca3d036e056602d85fc824f13bc2c340d181a23e6c06dc6d90005034600183b514d203447cd8f891f7e3ef472b839d1eea00d48d180db1cad03467cd80cb80060ed4632408b8c220cbc1c4838b04061b3a001c0031f9d010e2068250807b103433c40039f86000c01e89a514d2010c34382d7237202d413d877d0f521012021c9a50196) (ReplayFast.packedGroup 6 0x1d60088075012a12b40858117076a4a9c0ac410b826600ac18885a70f6e200426082891d6e3b0c38981290e8d025618887590ebe169c401883f10c2212c3db876f01be042c879809521b21bcc4fe84ef117e421a085c759133501d6008807502163af40a28ec91dc211441e68e9e828b002c425825d1dc1042e03a801102160ed49538117028a056675b85b922b23a640808da0828b1a2416b87491d21042e08b810b02673adc74c840d0902101c21685388217042c22886c91d25042e7588e91081a17bc2fd879109de13dc2bf8eba80eb00443ac875f0fa620fc425883300ea042c0998117028a43dc4c8816c828b44ac0a289d4826704cc87b846b02af07cc85641338ebe20fc01581330d56102440490f682671d6440187d302660a444dc81458c221ccc88e4133a1f603c4887410b8eb2168c1f184ef0812042c1d587410255042e1f184090ebe20fc3ac880302161aac09586c9052904ae206908c821721e487d82db221d01d6008810b00e903c6235875f10961c4c2a984c5087a297412640758ebe20cc425883f110a01d41da811701e21bcc05784ef025626440ab412b8d86421a078d0f3132242aa03ac885022e04743af8833107e01d486c8d591aba4244235840d090224140998aeb088e03c452c40758ebe04ac1dc8833107e241446384c521ea01d419b412ba10e11ac32881fc823b43cc16190aa821700442d184ef0ebe20cc442810b022e2c443798437098a2414844410b87c6045c206875902161d04840410b8ebe212c12e908481ff103485040df88d61a8203dce4100aa366a035ce9b009b468c6d14011809a01ac0088e551f4e00d402d8fb100f6045c7cc801b133a3ea41da92a704f501ae46480df009a004401c861701fe070c0ac875d0aa2045c1b183431b1e01ac72940ff81be013401c811706c63ee472b82511b89037e02680111cca374c7ed8053002e002c42580391f7e1fa408b8fa480eb1abc0e6404d809a3a9c06f85b500e9037e02690b6818b129c1af89fa8183192c4324075809a0044866404d80ea01347424075809a00240609051003201d2060c011009a03044648019018a00e430b90571f9208ba062cfd102dd03060089073009b004402680c1018a037c0a281c70072185c1d98eb70c9e07fc9538da081bf03047708eb70c9e04ac0e340c5818a08cc75b40c583663af444080c48183037c08581450c96071c01c861701fe17fc0d086a50cf61bd45f8811d0832140c2f680c10b1e10240ed81f1051209c457382c88343043c75a40ff834200e41db8617076603fc0ff92a71b4505160a28ebc8217037c08581c78012070c758410b8216192c095c039076625d474886c10aa20f2c02b88e2821725d474f40df84063ad2050c4110f2620c4027806309b1013601c86170022037c0958021009a43ac0e1810f00b6253c371800b0fa6200c60289b9098a0a244cb82692255025618885551a1202545d4404d8256008406f80110142071c00880df02560284085803900420ecc4288053254e30ac0268e188143002401082cf03c6068401c80210c36185c1d990fb1a9635349538e1b00a602ec371800b0b561f4c40188b5180a1e7c4dc84c50992131c144899721fa15b41d2822701420efc2d4846508ce197431b878709de22f417886c4838f26740e1412b81be144c01c8617001200440e3812b003208dc84382698aa2193c1a142378072185c1d9908d054e016c3d184868257144c008812a828b042c08740df8a26002400880df038643540e382cf21b200e400483b30c9614a43c992a70a4e383a06fc5130022051411b81a101be08cc01c83b302af0084871841103ce4a9c0c18e1481bf008401c861707662324134810f00b60d7c00585b90fa6200c44688330f1e26e414681570316037a134c02121d2386c20881e7030508de8569087046706cc119414580720ecc0958203028a08dc01c83b3254e384a0a2c14522c1080e0d98202828b0084029800b0b72212c3c787e90a4e43a2095c03907660064095864b0ada4a9c4e6412b83c6423204ac5010255013632580390c2e1d0c4cd85bb0ade15b40a2879303b6465c145828d009a119404b8a5b0bd901363338661012a08b4455804d009e1ebc29542378c96014c654418380a6060a119c64f0189080e32680c483bf009c19e41b58b1a11620c1c0bb1291052e2268dca824f1634276407583c6418a008c0112092004428980748157016409140759d0a01d4004906080eb00e403a80ab148200e40a583af07ba01f419682390466170c48181210a3e130c093835306fa059c17987270be610620a5c0590e6e00e41d9814b001613bc42588330c6e18bc2328409254e06d42a9869f087a060c81d41b59f12416456a9032815700e400483b3015640d412d905f20a210d49538dec815700e403a80ab0cfa00e41d981b5075e4a9c17041b58e6e01640ef84ef0016218442a905481570ecc055860b18f1052e02c800b10c221542589059099a40ca055c0ab075e077c30b83dd047200e403e862504660ecc953861700121414698814b14260e440938bfe81571cdc0558f851f263e24266826881571cdc02c81df015613bc31d40aba0a6416482d90570dc602ac2b6418180a601646d8401180223eac72e85130012096c1d98039254e0d8c0c083dd00fa0cb4113820f1f6e)) (q (ReplayFast.packedGroup 6 0x3a1c326801106c208c474540ad88060044013809b08d6016c0f990388137009c82a407588de41b2026d0730c9641b2024ced31d7e44cc76640278092009c02680750022100c04d8901015a10341eb867f0c7d02b674f864f0a5247ec5148e988137026c1eb852923f602b47498ab11d8502b61eb8529106247ec2b680ad081a32f421781be815b3a6474f83c322661dc474a8e9d09de184437a867b14cd026e535852923f6026c65e84691da9026e2cc91b71d2601f41ee832d0ada09d4035c0571b29012675a8027809a01d4008802700d6012204bc46b00b60d3427f408b8ee215d40bf406b80d6240402d85ef228a16e48ac846b0cfe1b0c12684ef155a150c52c864f051e2d1c05780fe80d711ac02d808a809301340138075002201ac0248901012e11bc33f90871af6191204bc049012e02b434780af0136438a056c80d015e10342079082812f0b4451a406b920201ac23790f680d719fc024890100d61a3c057809b21d101ae3a4908c80931b5426f81df09de2f240248a351c2a014c2f7914507d602bc20790e28093386c02985a321ed009e013801100b601d4026804900d602b42b6406b80b617bc8a2846b042e28f42b6864f0dbe05f40ab404980b617bc8f5835f0fa611ac03e83dd041e089c0c880a500920932013c011009a01ac6bd802721b211bc29491fb034e2c242149080804f35ec3478027017e15b402980970182103429491fb0f260fac2778588818319ec30a80c10dea22e48469087146a13bc53340c1a10606dc70840bfa1ea14a42b691fb00a6069c70c81b72115009e45385290ada10348fd805308ea3854843802702b1025e29491fb0f26025a04dc05303ce103c0608b09041e20d441d82f704161e3c8c287a110020b8c186804f00a2291c314862b175205e405f852d051a1d8c10a87eb248e22f492d82b90ddd01ae008804d00d601d204bc1e7081e013c04b8b0880d701ac06185ff00fa0f741078227013501ae03580c380a6044c70940c189f222ec0f3840f012e2542035c5a7236e1d643e9867d07c201f41ee832d041e089c3b681910512076c04d861103f618e4035846f21b2203c46d84a305c1026e3ac87d303220f84035813b070501ae2f791eb119d013604d804d00ea0044061806b018609e4327864d01823b82035c0fd1dca193c26d9145076a15b402b8edd08d232f401a806a81873ae40608ebd05223adc325815a818304541e7409b813604e4008809b00ea013402d8115079e28f41af912b0c9e1ad204dc09b21d5029e300819681370044026807501fa026c6bd84db228a069c842409b809a01d407e801108de35ec068404d8022026c053804d0522030476184690c9a0f0c2cb84db0b321c8c75f9185228a20041868611032a064c65e8b0913ba083c0ed8e930812003410386010c861afc1ed40c18022026c02680a70366030420180c31d31030614881b30c9a165c3e88723230a0d5c0ca819304960ccc1738a3d06c2015c160824f102101360538edd08d21934026852907de3a6a026c3b1147a015c01a804c814f06cc7588eb90186100c748409b8182004403a809b0272016c51e811c8137029c876809b0242420486c8a5f1516069a090c1b30242030c8434121852204843e98803139d0486237829123f611d4584812b0c9627b439187d1230a0d5c18781950326092c17382c10186202c6888d130395026e0b68121210e4364418809a824347ec2378b090242069c84041219062026c2079083102a0cb45288120814f06cc053816f0eb205b40c79087018643620c7c5ef228a11bc584856d0c9604aa0b7c053139a030c707416d85221f4c0dc414581763872060c1b7028a01d40b68139052222140298e1b018238520b6c29102da016c3f6416d910a014c709414587621b840a24159876e229c2a0840f1721051603a8011014f029c88290ed224a04ce02d846b0aa2193c52c40a787ba0cb4113810b077e385c0538e30821711bc23590f2818710341488463013613340c7918703ce20cc41784f1100a1f1c3b782eb134d01d603a80c308061cda06fc0531b59030e03a8f1d018601d474240c380ea004408580c301be01643af883f026611ac0b68cbd207504ce33f87492065037e02c875f107e037c235813303e640ea099c0590d920a6a06fc15920ad030e0a283e1121e01643af80c30f9a212c82b80df0265051602c875f1096051423580df0f9a05bc8328fc90ee905be33e81fb20be1b24834414587c2243c828875f107e18141d8805917561f3482d905318f20afa085c01100ea042c0a2905508d601643af8833109620fc1f3903882db1d7c41f8059147a05660d39032828b042c03a805900221d8482a846b0f9a05143448fc90d6905160fd9066826741d4834868903f5049620787e4821701d4008810b20c21d7c430812520de415c324903a824b1d7c41f81a70d9240ca085c07520c2004403a875f02160494425801120ae037c1189074824b01643af883f10c20494425905b08d6154c38987cd087a131420b906a824b085c27b8b49227e072420484c51556414a085c75f107e1d841d8805908de1b2423a87cd20b6414c300852918f235ea061c0590db6168a04dc4cd120901d601a8019002201d40d9808301863d1403280b501360ad472381251ed102561da92a680eb01d402c805d1d69) (q (ReplayFast.packedGroup 6 0x7c20c7c0171c4903fe020818f01fd0646873855b1c31063e02083e102be05f62ad8e1282bf38441c183e521c502961858e18811f010405280ff038a023c1858d9a811f010405280ff011e154c72383c31c85023e020807100e600fc30480a501fe07140474155828a06b44c58200828b08644bb88ef162903fe7598f451d6e090c6cc40a580e201cc01f8609008200ac37280a4817b1a2c0ef404180e201cc01f80d90c1223440eb814501fe107405e888309d20d9c039803f0c1208bc149874f0762331c4c9841d0646191c65585730b6617dc33b80e10c82076c02080ec817b01c40a2841d0c1202f207fc07100e600fc30488d101b20514117829306460ec466387570b8a139427484c313f2117c37d856901fd05161d8867d0d56057c4af40ff8e56127c4a140ed837a06ec159822706fd038603b80ad008e0bfa05ec8d101b208bc149832319f61bec358872880e3080c1e4807109c2080c3ab8c5d093a00ac07080bd08bd039e0fd90b681c30eac215849d085633ec50e40bd8b2a039c07b811680e306cc10181c7076200ac8a782030c1200ac03890d722123b0432786e5123242fa038cd7b040601c4304802b017a3ad476b8edb1daa3b2c38b855103ca178426d86730cb6197c3e286910c4d02f66bd820300e2029405e91172246079451740bd80b618240be40a5a1d60744870407180e2080c30490d722123b04327910308da08ac6a4805b0c1200ac0a280a509aa07f2038c20303ae1824015807116a616f407081b703b60a2444189f50eae111420480bd216e3a9c51790c6817b35ec05e90f1057a3b6a05ec0bd1d6a3b542a88214817b28fc07f8b0920aa3d14252883a80e335ec101860911a203640eb822f052600ac0388321017a03b40aa90f11db6448c2368017082905560aa8eb503b23a9a0aac85b216e431c2a8818e81db384c6cf8e2f1c12016c0c840bd817a080a038c20303ae00ac038844511062c0426280bd216e433475390c7038a091205ecd7b0c1202f40769073039a3b6a076c6090466073407f9054817b384c6cf80ff1c5d01c66bd820303ae00ac118815500e243c476d912301da3d92038c02b00e2083c2388eb51d4e07140c84071805621cc1448609035a076c00b80711d6a0cec7224071802e014c0c180bb071e16e400584090fbe200c3cb88610eae301c03884c520da02f47af41559af608c40aa90f12246071400b8a3282ab18240aa820f035a076c11980ff1e8a13ec87542339d6a281c27e42319c2638ac6f78e2f1b6a27642a88311099d08be10c81f5177907c66cf8e23128a38a20aac4711dae3a1472283110aaa07c203dc15500f5085e03c8208842b19342348b0922ba10ea101c11d1af625ca0ffc0bb123a20220fec02b10b642fa0fdc64f2199055e015815683ef005c6db41df8546077a0f9c017038107c634b88fe83cf076c2df41df87e20a120e3c1c702f1076602b819083af1824468802b054606c410c8583048216f42a4896b052505e64da895f02f2097c4ab41d387b2381a0e8c22b0bc107360298017104103865a985bd043e07d407089388397083410c81c986420a4a0dbc21f036d071e27586ab12be0bd415781b98c7a0d3c35941b78af606b2053c009014d060e00b81828107020c16241a180361f8a0cbc62d0ff1043e0c4810e82f30abc452415b804628e2082c1191f59009e0c48026806300c400840d983ee0412001c003002101860bc8060816305e4562403f807e3972055c7e7022500fe0958119007e096c7d4404b8b9a094a01fc0111ef604647d5803f015629040258fcf032e020c0ad80d901623ed20adc64d02b60a1a0cbc963032d012e52083b30c0a0bd435584eb112a104c30983f9231a468c291404594aa011201fcfb700b6012c3d287fd159a00fa025c0ab0eba016c17a844500963f3a0adc96306c502ae08c8fab02b6004448c81a11f763e6c266801b1f7208ac3df8fb50c1e02ac33489630a8637148e68053147502ae00d8083006e02aa0d0c15b1232016c4b1836300162184425819701061a7c7d086491fad065e008838682b7056c08e81970c9e016c38e86ad08da1f242b683bd1f41065e7ef8fa5099a3e9401f84388323193c2a883a91601063e23684d082fb1544047416f888a2b1a0adc1191f4e0ecc53485290ee6056a08ec919023903fe02d864f01fd033e15d819913821ffc42c883b019e2daa0b6c46b077d056e6e282cd071d03fe07f8015026505660298cbd01760f7a0abc367083e0bca09dc40f10f904e62a1843c8257002408ec1191f55042638881128077022c74c40118022199401a82d303a604242fb875b050600ec104836903a10426169803503b2075c0848a6303a6047202ac0551c7500ee169803500760c0c08440499da201247594121830215b208ec03b11f9044e419883f0e2903fe23586ec80230044013811881bf022c81d40d18dca17cc04b40cf91660c3417240c39d72193476e40c180b2014c6d740af80b2037a056c0cf20a9026e0f48528804f006404d8011004e02b41f08e87125e193406080af0136009c0568e870c9a00441f0892f09b60f0c8a28e830dae2c22057c09b004e02b4743864d00220f8449780af018309bc73d40af804e02b4740809b1d0e193400883e1125e02bc7468551006a05cc05fc39f0ce102be04d80ad004e) (ReplayFast.packedGroup 6 0x74c833413f819e4124002813f20cd003e078806d001e257c0ed8d4901c7038c742906d141237ba071d0431cfe37ac0719056801f3524020800f20aa41248338e851bde1fec09fc46b0e69040e1cf80ad125e28b4311400f91a2352406c822f0526003c056892f09b6451407f839f0b3a188a07fd0431756416a078c06d008240e2067c44d0009030621c84cd000a29340c5406b939a01aa02ac0c100aa3652061c1e50822061a05bc35b094e0a243ef858103b627fa036c817016e01b485f40b780da030c0c480b7019e352410f8d610412089c42981c72191033e05b802901e226d4157820f1c12113406740f1a19203fc70440c380da42da05bc04120f501b605b80c301e201b4205891f220503c605b90d680db02dc03690fe818702dc020908e816f01b406180b6819f015c08540c3805219f415780cf12be26d46b08607018603c40e68e23003e113402b8a33222103c60208103214e08644688029008203c474b813b11de0daa09dc02f033503c60208170818706cc33e8359098a257c0ed8d61018643842058e1321d6007c1e280f10cf1042e00f813f0b71030e4af89b504323584303810b005201040d980c31d2200bc0a282b3033a0802061c0410185042e02090828187156c6fd40b7818601b4014813b0216063c05b80f3037638b476c8d49033317d48a7418f8216445427b86631122444a085c0412132042c0cc865109b504ee03680c3005204ec87080b721dd04ee061804100da420c845813b2111030e0368029031e06dc06181d11a92087c2fa8209229e089c0e9840b123e3b520e9c46b0759074606181b7039b102c48f80f31c5106ee00d83b8818706dc01480c30bea453c0dd821f00fa082411381c11d72071e26687be83833d1402c807f803601fa0ddc029036e030c2fa914f0375030e3418029036635240618d49037705f475a41b7805206cc87081bb0bea453c0db41bb8d0600a46a481b7018700bc06181af0682066e18382cb033506de00d83b91d95063e03680410052040c0ab81b70bea453c0c7821f037608220c7c5f5229e01040c741bb844e0eb42358e96836f040c0208683005206cc6a4818f005e051406182b3035e0d040cec3070337225c2a4418f87863a640b8c9450ab638020abc04121090516014804102ad040e020909881ff13340ea40f19256195468f882a81c3058c0178102819f181c07840b79382033c41f85f3016d01b630188d11a920364020806d136a257c070821911de076c1b580ff20f60cc44948ead1c1a42ec50490d081ff036403689b5043223bc157895f03b6010407080290cfa180c0a282bb171a1f7445980ff00ee0e820a2c2ff01af035c2df406d8c06234406c8029045e0a4c007806d0c060cc43eb90ca82170104853406d81b2180c468822f0526003c19180d5005201040364071899a042a036c6031a9205c403687d700ee02dc41f88c680db180c6a4817105fe0f442b78b6700da442c76390dd0fd23882036c2ff09b6180c410820d0416089c2df81db035e05142fb806d00b6279c76f406d8c0601c4036846f0a0d05c608e81550576055e08e878482ab3a741e89095139a208208ec6512109003e19180290d06331c3a6872d162a1c9c133800e81ff0aec0ce84f7098a2eba078c2bb033a13dc05b84c5116e2eba070c95f03ea0abc06c86030cfa18344cb86f509ce08f4149874d13061b7428c8422817b007c0e04071a1e601c487a406d9d623aec75c806d033901c6266819c80db3ac42668e90808301c4039804113d2182408e4041808201c4039811c80832464036804100e202f4824406d923201b2052cebb014a014c70c406d80560ec48a7804101e2038401586091a92432c15d806d1c123a9c02b81f280db3a8470390b503ca005c03640f181c201c43048041005603543048d49066218243eb90bb1d5a383402d830a81c318246a4807107621824913861311a206cc047804100560cc429480e1149e03c416a90be81e30ec4913861303663cec1ee807d04ae055a070c04100560ec48a781d31d410106527804081ab234406c822f096e0ca2020c07100e600fc3048d490081011e0b28ad2808306cc0388073007e023c05e80471d0a06cc015807100e600fc3048041011e234403e821902ae011c05e905501aa41c4833906f08c2418206ac1b3005601c4039803f0c12010404788d100fa08640ab83dd065a02f41f080d9052619a4070837906e6158c15e81350d6e0354083408f8cfa03c407f4047808201c4039803f0c1200ac0d988d100fa08640ab808f1db2011c760408f836600ac0388073007e182402088d100fa08640ab83dd044e0554047846b02e20eb487f417188d60eb4023911482af0f743418669047e1cf44c4408f811e055c86e813b21b5055e023819082ab01040388073007e182401583b10366036466388d107ba08bc11f86690e7a158c32381570b62177c20e82e90bee164a07fc4eb06b103c630480f0808301c4039803f0c12352402040f189d61aac4af82af172d030e1548154811f435402390e680830104047807100e600fc0d9817901fe03c432681c51c8e283c0618ec31b420794246801711be103c4b085a109e21c4c4a4888d099605c448a40f1811e03fc020802b08d619340e2818f01e2066c2ad9100831f07dc3e68f5881e31934078818f0ab6)))) (q (q (ReplayFast.packedGroup 6 0x24bc08180fe808723440078029009201c42de81af02a6076c086801b0242010c073856c808704840214071809202640078289055e01c4073829d0b4a1df440290d316a24132038c2af001e01046a48070815b1b7c0c840719af602b2024c00f005201c40d781db0092039c29485bf074202f48e08227056625a4183809f81d60394262820d025a2cec083404980e2026406b80410b7a00a422e868f035e256c0d8825f03b6003c0d98d7b010203541c480d906120c1c1ff823f084a19d407580e5041a12a42738591026204b417985c109de1c040248383013e194c40e81ce81af00a403881b1035e097c02080d707120c1c17d80eb01ca06ac0d9823f041a04b413b40d780e203560078d7b01ad01c6468809905120aa403880b92196089c29b904880e30abc00780d51af601c206ac02911a20aa4144800f1af60352038c0711d0903562d28785100a0acc06a80cf052504260a18109065d04864cf81c51e8904261b88532813300a404c8109033200a42de81af11a204842a48969096e08341b788a28243234401481af0b7a04ec07d410981320aa415684b70212069410441098552026415684b7001e04246a4820d065e0dbc085ca81034625f2084c2a9055a03ee25b80b881bf086414940b98396082204cc041036602e404c85f10be6181c30180b78052037c1fd80b681f304440a940f380520fec05b8389072204441978cdd02a5037e165811101d6261c0d540b7840206a410e897705260b742994099801e35ec0d9800f017202642de8041016e06cc00780b9013200a40d781db0082035c18382fb01d603940d585bf04ee089c096820c81af00a40d781db12d202f619080d68173003c15782a9017217c42f98603034a35ec26d91390412082c1138b79017902e60078d7b01720ab415482af001e00a402081b301be03cc1c5820116a602de05680b7216d03ce197829301c7086492681ac81bf0ab41548289001e169440280d505260b7406740d5805208640d681db04ca09640428207061a09cc07140b985520ab4157822f0526003c02082dd019e035414e877d1d563cfc05c90b881ab3524056c529106201c400d80ad1d6a07144104071881a006c13780710cf1033e0b28321027a04d42c580d30ace16b408340bd88e61be2059c01b02410266157895f136a181c014867b08b60262056c7091d120c5473e40ab80520e4c1c882ad04462a7204cc34106b20c242a64093889a172a03fc05701f500ee593802f080205340b48566801f003c04c800f001200ec824803b0126180c30385f1001e0024014807f043e3374104830d044e02ac3bf80de81571a240048be30576241c85d8955017901fe049800f0076180c004804100fe41ec70490c3019e015c3c6407f801e02cc01dc093001e1a2401d80ab015a003c3018029000a087c66e8209061a089c06f864d2222087c104822701fa03a402e807e800b033c0028057090102ae01d800f0d1202ac056c0ad0c8902ae007803b01260ed401480ab043e337468b8209061a0aec11380df01aa453c4c640d58be2181c3018cdd01aa087c104822701fa070206fc5a5118a16fa06ac68921ce255428880bd8a4a0d7429840ab801e03f47a2803b0d120ed401480ab00da02f48a78d98817b1a2407e81091e8902ae0498189170d00ee049818915e2055c00780fd0d1200a4020811d0b4a201401d821f19ba0824186822704e62d5c2df4093801e00240208d49017a024c81890431bd21134055810b208e39f407c879509b102ae004904301fa3c5c02e80d5125e112c8254093817a003c07e8d490012037c055810b01263a846cb8ea5038a2922049c00f01fa35244bc8139001206040d98619012603cc70540939092024a09cc009030242d4703801f0bde1e4407c40ab81be02f400780fd1a92002406a80ab1d523a8432680b7838a120a055c00f076a331c06f80bd01fa35244bc80090052060405b80ab1c16383432687d6815711344f280ab0a3903ce3bb85430a49037e020800f001241ec05ec00f1a921a2400480bd01be04e4079810b073e022c4978d4920d214bc6f840f3801e02f406f813901fa352434480d5073e0024497808b1e3a03cc6f8413981fa35243448f451bd604e40369052827335246f5800901aa415c4978e7f0456056206fc0bd008240cc020800f01fa35240a8868901bd02f600780fd1a921a240a2815f017a042c0e2813901163b34723806d1b4104e60e2846b011604e47ac852f1b6d04e60e2808b1c5203ce00f844d0fce12ec4258138817b003c07e8d490d120ed401480d5198e071405e808b1dbe03cc6d040bd8116448415d80bd1c51057e0a2800f01fa35243448f45016e042c0af8d9900da3aca0afc00f021603f47a28d490d1200240af81098036042205bc00f01fa3d146a483b500520354663899f02e2366475d801f057602da0b8c171057602f470941719c32007c17f8892828b352400780fd0d12055c01dc03b02170ed43de403b8082054401d8041023a025a079c44d0157007c01484b31196083c144810a80db007c055400f82ee003c0369060801f05dc00740f18d4615b2007c81701e201b4014800f028a180c0798815043e082411384b7055202b40f381a8828b352406a80f3a0aa41246f780f320cd003e078806d001e41547428603027e412410f8209044e) (q (ReplayFast.packedGroup 6 0x39ea002c00f00aa220402a800f008202f400780130366180c01d83b500f6010c30385f30be2001400d80f501e6069415681090415001630185f3007600147a290e100da384a02ac043002606cc007860300760ed403d86070082015403880ce80ab17cc02080550ada19640d083110de21cfc1e882b312aa18844964071802606cc007860300760ed403d80090166004c01d85f30c89010e00981b3001e180c01d83b500f6181c2f9804100e202e46bd822712aa188405286e90b4a15b4438878322620acc49680431d7502966bd80ab139a16942b687830cc644c405283d0815735ec2f980090b4a19143c186632262036c052c2b31259027e00486451cf9004e009800f013e0132009c09f1d0a003c01d8013013e00240208d49015e0294818904120663c542358312814b027c03ac03b0012412403a826e8027027c01d8009001e00a402080a50186002405288d11af6004c49782930642059409e8543017e40cc1379042813f02ac06a809f016e010474b409f801e02ac02080b71a9201540d98029013e0d0414480bd0181027e01d80091a92003c020809f01b202f406940d9a0fe37e449e8f2681a735240078029008216943c1880501a61c4456883d081a73ccc79781f91e6102ae01d80090052010405280ab01870e6406c82a9022201bc064842501bd02ae02080b70076234400982931d2e0104052803b005223444e6800f1af6002419080ab02ca41ec09e81350a8615841f480c308d62eb422184ef108644e407681db035e034c08383730171030e8469087073a422a05bc0b7001e220402080c31a92033e37480fe8187010401d8009001e029437480c300de1314440803d807a3a9a061c03b11a2030c0098292816f033c05b80d598fe035205bc00f1af602dc0d9802906820a24067800f0082038c1008b5302420302071c0cf11a2003c014838b065e038a067c00f1af600ec0048029016e01040528425019e0e64154811100de032406fc1af09ae137417d810108ba040c17940cf819e00ec4688013052602ac06f41038cea020425441018a16059c0834013876a00a4009821907a902de46880d9045e0a4c05b80c30202003c4404101801e00ec00481011c7a3abc18886f1013e3ab2080c04106ca1ba409087da818700ec0048ea700522344007803b01560c840b2813d0ac20fa409a8d7b0b4a1e0c07681db035e034c1908165027a191405c84b906e6041a05bc0c3016d03d601d800921961b4479d40c3801e35ea05bc0c3019e037c01d8009016d037e01d8009014a16943c180db1b0e431a06dd0bb21a2279470640cf947e09ba061c03b00121a1406c88d1045e0a4c0558645016f169479d801b0e2102ae190851114860b740b28981020d027e1da8380809311ac473404380b6015c6d2403b8052012400781b3007617d4301804300f7087c66e92a70156082440d80db0149010e01d804300520662021c03b008606245788041008600ec30186070be617c400781b3017a1694402866300f602dc0aa407b8512069442e406f80520aa440c403b9a9201bc007803b11a201ea01dc00f007601be468800f0082010c014809f00aa01bc81a8e93212e37f479580bb002e0c442f78a4b0f220a240a981af021a05ea037c06f0082010c00780bc80df0104021809f00aa03c40208043013e003c037804100aa003c01480410b4a14a42b68785018219cc3dd91c103420a241368129096903062d2856d100a196426081a0813f027c0208043211d027e00780410086027c05ec28f2109027e40b800f0082010c04f9033208239ec4ef9030813f14a48e085a5100a00a40078785056603040d781db017a16fc4b482270222027a060c8d100520a2415480cf04e60a4c18680e2808700a40218049854603ec2c180490be617d41428283015b0c5c07a81528087010c10f80ad001e06cc0608d49008700a4021819911a2010c00780ad00f7035406140438086003c52f8043015a01ec24140ad8052010406f821f1ac202940a486a7015a040c8ce80e50a76049a06fc02910da00a406f85f5229e0402081c1a50552085a080c00f0086040452f85288203006c41881030201037e007803b001e35ec00d80df005206bc0ed8043017a25a406c811101d6131433c841121fd037e46880290086003c15485a50a521e0c41891030202301c8a981db056606b406780de8203366c75181011d61040e1c7819e809300a415180fb0091030630180c08133026404240ff8b4a04840054043902e010a06bc01f094d010e01480430546035c07dc5bd043e17cc13140d780860a8c2c1802901ae17cc142831f062e054c53c83fb0525035e02180498b06035445440438052010c0cc8d49009203544688043001e030e41282190185035601482a90a9206ba061c4b7052605ac0854049808600a4024821f010a02b42fa918f041102b610f802902922b7c4688c7f0bb9012601480430332010c007803b91a200a401d8163021603ec1028c868087003c0d980430c0602b4024821f018302ac41240ad8092029610f8a86813314541044049808600a400781890092026407385290186214a04cc0430132180c0078041014a3a1409f9054814b0294440840d13ee02b2052c5a50cc60f4406080a480e308747a44049808602640078289034a082c1868d7b09b616948a2880504e6) (ReplayFast.packedGroup 6 0x87c37f80550d4e0f244848a2681f70c9c5698c2d041a086c110837904220a4a043c1490046021c13086a681f3008c15840f580ba35a2079c0d11ce100e601c83f6808700e4021404980720122007c039001d03c601c82fc80ff00e403f40ed8072153a068c03901a1026e01c809a81d700e437240978072025a074c0390dd5039e01c864481cb00e40ba40e38072134206fc0390cf1036e01c899881b300e452c40d5807214f2069c0390a81033e01c827c819b00e40c640c9807221d2063c0390c45031601c843e818700e421d40c1a29e39c2050c03904dd023e301808f014102fe01c8a1a817b00e42d240bb804202e608c8f72816f00e451840b3807232a2057c039154502b601c8482815700e40c240a58072136a050c95f055e13ac3a981b90d55027e8c280958072165a048c87f007d023601c8528810300e44b94073807201ca03dc03915b101de01c844e80eb00e41e340738de613bc0a04071807215b202cce6701763752029c9a5004100e603a80731af615c401c898d14e6218c19185e28073023401c809101020cc403a80730ae2124c03d8d7b00a601dc34485e500b2025421285f11a92384c06480bb147e26f202ccd7b0d120e5403a405380e2027c029803900b20cc204fc07b00ea006c00b811d074e384a02cc0730ae217ec27b815d05fd014e03d80751af601640298f4514ea384a04ac08d00720cc4039857100f601d46bd868901fa25e42f28f450c12016408e801b00160f8c08990e2811b01c401c833100f601d4204840d023a0e9c2e2811f02de384a038c039066201d40398571092601ec6bd81db03da07bc0388cdd1c26060c20790e0807301cc2b8807b00ea35ec1d980091a8e00e430b8077131a227c4378e1321da005c02980bb024617ac08e879108fd01ee6bd807500f6124c326808d0be2184430b86151a9219d488883311c5202544c6823b10c60824600832311de07ac16380cc812b005c207809108d602ec0ff80810192271c4de81db0c3e10944e48241060a0cd2046cd7b00ea01ec326808d00fa08241058bef01d20db4213805d03d6444408f811d0036235c04a8330811b01d403d864d043e38a400b8057011a218c2b5820d14d607b4113809502da0cc204acd7b0766002401c828110de01dc08e8123223d023603a807b0c9a087c714805708f2081419f9111074a29ac1988a3f12c101ee039857080eb01cc008857080e735ec002807300ea3eda037c26b00dd01c618d88e8802300c40b08010807700ec0028070807701d40028073007e01ec0e1803b052e459400a8005007e010434a808d02961cc2046c0051f3d00ee0398005007e0f7411a807d00660ecc953803b044901ee03980051f5501d66bf800500e619347e7407180e60462013d0270c9e1ea2010c02100e229bc01340719fd201be811800700ea0084309806f0d06225408d900f203e40942af8a8e80df0624003806f00e201d40159165000d01d600380210c2600647fa8075201e078c738407580661a548078ddf0abe26ac3a04071a04e403c56b8e7080df00240e1900a800f001c807406d949e39c2003d0230042001c801868300da2abc1e1901e80db11a4326826f1fe9011602d8044800f408c010848900da400c6748ce5204e11a42a887c9154a136c0038057228a295c58484f508a501b6244900320321a1429280970a8639c40bf80570bae377a010c18900623fa40c48031201e0624018855f0042043c0c48031201d00860c4803100424054804806d1ff600ac1d88529229e2acc73b406d831200c4815841b202900860c480310a520084036802b1ffe0ec48a78ab31cd101b61d8802b00da4044037914f1ce501be2f380d1203501b601583b10a5247ec036806f229e39aa037c46f08ea122c5848af5201501b6234801900560ec48a7852923f6280c13c8e7513fa1aac1768e6c80430624018852900e201b4808901b1fee0ed401084311bc223741af8e7280db14a40c4803100de3ffc7f6900100420ed40368dd711ba0d7c734406d8042015c226806d04f2401a037c529031200c40378ff11fde0ed403d88dd1cce019c1af406f831200c4010807510ca0a24148841b00dd01ee0cb84411ba901be805901300de025203ac0210312106c0188dd90a5247ec0d388bf00860dd47354071831200c429491fb00e240144638ff680e3062401890030a5247ec27b88bf07da11a47f7406f89c61bcc01180f701d501b632b85d5031901ae23480070aea1dc202ac5f31a9101367a280571b6d010e2d2856d0fce015c7a2403d811a02240a780c7052500ee18e83510801004e0f280a0801f11348c486990781001601d80050cde0a8c10983b50052160c07d80ac800b00ec1da8029229e004c2f9803b001e0104002804d0086001401d80410026180c1da800f036601ec7e880f0800b0014009860300760ed400780410366015403d88810dd200242b6806f098a00f40358e9080ab004c301803b00120ed400780410366015403d80e7017a006c206824d02fa438202ac013000a0aa41c8860300760ed40078029036601ec02a85a501f2010433189cd001604441e880e505961494288812f020d01560d9800f0026180c01d83b500f617cc00485290c8a006c0624005802617cc01d800f0082001402680430082003c002804d2072001403a4043813e))) (q (ReplayFast.packedGroup 6 0x3540078011000200560028fc28023103400d80df000200440ee84c9098e1314206801b016e023405e80ab0142039427a8793094e1f543c18485013a10bc1448051009e2f74086806300c2252c617401180220002001c0010082003c00081b30032000400a8017001602340028fa70036000c0f48eec802f005400b800f000206cc00cc00b01d9005e0058001000a005c7d8803b1f4d005e00080051b86024c7d34015800200140058f98801f002c0074011800a0462007c001000a04aa006c0410001002e0408000801313bc018400780ba02d40264001800e000400485e3047200d416c85f92331002600082ef000f0044000c00100120f8405c800700410006000800f004a002a000c001001a0024228900e8003003c00a80010c0e171a007c015001d00360008607201e015c6a48dde8017003400c80170016019c01f89e11b79002e0008d6100160d22006c001201e01c402e80f51ac20032003c001049200042e7801d000e403c7fa800d134a009a00ec96f0001002e04781788003001c812800b000200248078f0b0aa605fc8114001a01e000402e80f50afa24444f08f00802b00b41d880c1005a182400480eb201d002e00e8009201e002c00a8609149e012a00ac00907c202e2005c00b001f403c02b805f0109002e001801d204a005400780cd076200248078dbd005a002c81381330181002e812801d002a003c06683b1001236f4304802d01a6378c663800a801f403c043800f00fa25c48134015802a006c066401580020edc00a801f204d00960018de0802b0ec400a801d0012002c3008cc301a635b2005c1150012403c005840f011a47ec404806c803b006400e401f8012403c4ef86ad003e39c200ec189201e007438180250136020a012c01d068a008200ed0250312002480790270aa20074024809b1ce2003400f80e3005e045c066401fa01e0024234802f022e3fda00ec4cd18aa2412006c0b51e1900268018037003a00240068355003e3fd406d900e803f403c004800d06aa001c801802b01c10076003801d200500360039003001a007608b8028801b008480781171fea0c9c1a29027001a403c0038551019e051c8124007800e4062004d0030012001c0c480292031002648c9002800f001c0049002801f403c6c2821f1ef500360018d84801737740018f08800f00748128007001601a47f5400b801201bc01e80b8800f011c00580fd204e003c00e90250cfe27f4004900f00d6025c2228e71003e015c0038dd5043e181c012869d18fe022400680a91689011e00e80732049003e005801d204a19fc00480470172003c7f44047808e403c00f805b1ce2002c00e90250cfe008419388d5184a0a2415084b700ee467a023d00f003e016c738800b003a40944fe82551fc5007e005801d204a19fc4fe900f007a027c00f400f854a2352005c01d204a002c0078f0a803f11a428b80d8801f403c02e85448017011c00e90251e1a002c6b08de080170074812900f00ba27f47fb801f081a002c2fd884b106613bc0074047801202e40328047003a40944fe8ff70cfe403c02e8748808f019480780470196409a023c00900a602e200ed00f007a0074023805500ca032c4d2902680ab1a34807809704aa39c2023c009007a02ea00ec009007a02e4010801d20561a34004803d017202943e280e7024a3fdc5069020803b1a34004803d017202548c280bd201e00746f080e700323fdc3838f0d11aa029c1448046803b002401e80b9201e015c00e8074807b403c01e80551fee00b452780f280ab0ed43de808b0d12409c02a86850d1a00f48078e7100b200b40684059a01e359c738846919aa33447f18ffb1baa016446684690ee2023406e8049018e166c27983f5045a151c22487790c3a028a045c03d01160e547fb408ba01e024402b808b201d02468078469007a02348fd916b0ee22c2404584ef081201745568543018611142e280991ba900f680780e700aa023401e8de10842403a003c007017100f602b80d6800f09ac003400d801a00f2009c01f002501fe0028296806300c424c40458c1e02ba014cff5008a45940148ff5008a403c8b280231b7a00cc22680910c1e01fa048c0f11ef1011601f8091043e39c4107801b201e361402284711bc1024601f8e710122006c807805b136a40942668d8506ed03b67d48005200103963a2809481c3017407240cd8006375204fc003032d02660018f00810f13340664085869201c2025c0ed1ce1011e082889d0325000e02581490006011c04284e9013e2b4c09b832d0ace1744043800301f6026204fc0fb000602140b383671216087c04cc0470082008401f40878dfe38fc1d34085800605cc0ad80ef02b62dbc181804715a60c641908293010e086c04c404793c2000e0258023008e027c04280031362178a04fc04700960524011815b13a2027c10d822105260be415580e110be285c276409f82b61a9c07c81b4810b011c0a480230222027c18c82930436021456f87ce813f04440238bdb14a20a4a023c321008d012e2eb80f709ae137427080230292012c17980f9043e03dc26b84dd004613840a4804b05e603e41078b6d01fe2744144803f013e00640ca4077841e01da07fc11101de2b4c1a3821b039103e604284a10d4d03de0118b6d01f603fc2eb80f902b603dc37940ff8292) (q (ReplayFast.packedGroup 4 0x3e7a001c013001600440018001000a00fc34a8007029600e40788dc8800f003c00d8001002e244401d8005001200440018001000a0ecc3d18019000e3732004cdcf01263f7a003c0010076003c002803f002a006c00c8dd31ba20aec3498c0d0012001a00cc0010076003c002801b00ae01ec34985511fc1005e00880030002001401f80150d2a00e46df4013801e005c008800300020014005803f22ca008c266801507663e247dc8fbb1b8a023405e80ad0f062014009801f16e63ed400e860f244a3efc1878b6b0031007e11482b72261007600a8001000a3e240088003007e45940118dc51f7632d4658808d017a02b440280131f6a00740f08b510031007605e8783000a2e3400cd1631f79005e0058001000a003c0748011000600fc019801b008a3ed200ac001000a002c01f8015064e123c11380bd0f0644c4159827f053201e200ac0010022000c03f8005007e006c02180ad00ba1a546e2400f8016003c00880030002001401f80330d2a371c7d98057089a005420484111f822cc423280c516ce032200ac01b015500460008011002e003c00a40178142029420680010022005c05f81bf0af212140ee801b228a1e4489c83eb0fb201440278b7b037a13bc28d85a1021a091c15980190162018c0594019801e0a7c6314017881a) (ReplayFast.packedGroup 0 0x1a000400180050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38908 : (runProg 6 (evenMask 217) (s38908,get4 s38908 0) p38908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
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
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h50 h51 h54 h57 h69 h74 h75 h85 h101 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s38908 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,Z7598,(R u1 Z4 1)⟩,⟨(R Z1040 u68 68),Z5057,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1813,Z5863,Z1813,Z1813⟩,⟨(R u113 Z2551 113),(R Z6997 u119 119),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z289,Z3769,(R Z7741 u101 101),Z289⟩,⟨(R Z1302 u81 81),Z5280,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R Z2029 u101 101) u119 119),Z6308,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨(R u113 Z2928 113),Z7121,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u75 Z558 75),Z4124,(R Z7819 u119 119),(R u75 Z558 75)⟩,⟨(R u96 Z1450 96),Z5531,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2219 75),Z6512,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3104,Z7413,Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4734,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1627 32),Z5729,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2363 48),(R Z6698 u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3327,Z7499,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R Z7619 u119 119),(R u1 Z45 1)⟩,⟨(R u85 Z1129 85),Z5097,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1865,Z6050,Z1865,Z1865⟩,⟨Z2647,Z7020,Z2647,Z2647⟩⟩,⟨⟨(R Z321 u3 3),Z3828,Z7758,(R Z321 u3 3)⟩,⟨Z1340,Z5337,Z1340,Z1340⟩,⟨(R u112 Z2071 112),Z6344,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2985,(R Z7137 u101 101),Z2985,Z2985⟩⟩,⟨⟨Z628,Z4249,(R (R (R Z7844 u54 54) u118 118) u119 119),Z628⟩,⟨(R u85 Z1506 85),Z5580,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2249 48),(R Z6572 u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3141,Z7441,Z3141,Z3141⟩⟩,⟨⟨Z925,Z4788,Z925,Z925⟩,⟨(R u96 Z1656 96),Z5760,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2406 48),(R Z6897 u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3388,(R Z7527 u119 119),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3661,Z7696,(R u4 Z156 4)⟩,⟨Z1201,Z5156,Z1201,Z1201⟩,⟨Z1896,Z6096,Z1896,Z1896⟩,⟨Z2676,Z7075,Z2676,Z2676⟩⟩,⟨⟨(R u4 Z360 4),Z3863,Z7781,(R u4 Z360 4)⟩,⟨(R Z1385 u11 11),Z5377,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R Z2134 u73 73),(R Z6386 u119 119),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3009,(R (R Z7153 u54 54) u118 118),Z3009,Z3009⟩⟩,⟨⟨(R Z692 u10 10),Z4509,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1534 32),Z5668,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2287 112),(R Z6608 u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3211,Z7459,Z3211,Z3211⟩⟩,⟨⟨Z967,Z4862,Z967,Z967⟩,⟨Z1734,Z5799,Z1734,Z1734⟩,⟨Z2453,Z6949,Z2453,Z2453⟩,⟨Z3455,Z7546,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z250,Z3706,(R (R Z7713 u54 54) u118 118),Z250⟩,⟨(R u96 Z1241 96),Z5242,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z1975 u101 101) u118 118),Z6142,(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨(R Z2808 u51 51),Z7092,(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R u74 Z504 74),Z3886,(R (R (R Z7803 u54 54) u101 101) u118 118),(R u74 Z504 74)⟩,⟨Z1408,Z5411,Z1408,Z1408⟩,⟨(R u74 Z2171 74),Z6424,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3049,(R Z7169 u119 119),Z3049,Z3049⟩⟩,⟨⟨(R Z749 u11 11),Z4648,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1578 32),Z5698,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2334,Z6644,Z2334,Z2334⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7480 u54 54) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u4 Z995 4),Z4923,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1765,Z5836,Z1765,Z1765⟩,⟨(R u112 Z2482 112),(R Z6967 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3506,Z7566,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,Z7603,(R u1 Z14 1)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5066,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1818,Z5867,Z1818,Z1818⟩,⟨(R u113 Z2558 113),(R (R Z7004 u54 54) u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z296 u69 69),Z3793,(R Z7745 u101 101),(R Z296 u69 69)⟩,⟨Z1307,Z5291,Z1307,Z1307⟩,⟨(R u48 Z2041 48),(R Z6318 u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2936 113),Z7125,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4153,(R (R Z7826 u54 54) u118 118),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1457 96),Z5548,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2227,Z6524,Z2227,Z2227⟩,⟨Z3109,Z7417,Z3109,Z3109⟩⟩,⟨⟨Z883,Z4743,Z883,Z883⟩,⟨(R u96 Z1644 96),Z5738,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2377 112),Z6710,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3335,(R Z7514 u101 101),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3632,(R Z7627 u119 119),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1166,Z5122,Z1166,Z1166⟩,⟨(R Z1869 u68 68),Z6066,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7027 u54 54) u118 118) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z332,Z3832,(R (R Z7762 u54 54) u118 118),Z332⟩,⟨(R u74 Z1347 74),Z5358,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2079,Z6358,Z2079,Z2079⟩,⟨Z2990,(R Z7141 u119 119),Z2990,Z2990⟩⟩,⟨⟨(R Z643 u9 9),Z4293,(R Z7849 u119 119),(R Z643 u9 9)⟩,⟨(R u85 Z1510 85),Z5595,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2259 48),(R (R Z6582 u54 54) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3155 u117 117),(R Z7445 u101 101),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z930 u81 81),Z4798,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5766,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2410 48),Z6932,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3395,Z7532,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3668,(R (R Z7700 u54 54) u118 118),(R u4 Z160 4)⟩,⟨(R u32 Z1210 32),Z5184,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1928,Z6112,Z1928,Z1928⟩,⟨Z2680,Z7079,Z2680,Z2680⟩⟩,⟨⟨(R Z400 u68 68),Z3869,(R (R Z7788 u54 54) u118 118),(R Z400 u68 68)⟩,⟨Z1395,Z5391,Z1395,Z1395⟩,⟨Z2141,Z6398,Z2141,Z2141⟩,⟨(R (R Z3023 u51 51) u57 57),Z7157,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4535,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1549 96),Z5681,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2304,(R Z6624 u101 101),Z2304,Z2304⟩,⟨Z3234,(R Z7467 u101 101),Z3234,Z3234⟩⟩,⟨⟨Z972,Z4880,Z972,Z972⟩,⟨Z1749,Z5816,Z1749,Z1749⟩,⟨(R u48 Z2467 48),Z6953,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3465,(R (R Z7552 u54 54) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z261,Z3719,(R Z7719 u119 119),Z261⟩,⟨(R u96 Z1247 96),Z5258,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1989,Z6148,Z1989,Z1989⟩,⟨Z2840,Z7098,Z2840,Z2840⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3987,(R Z7807 u101 101),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1419 32),Z5417,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2180 74),(R (R Z6431 u54 54) u118 118),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3054,Z7400,Z3054,Z3054⟩⟩,⟨⟨Z765,Z4693,Z765,Z765⟩,⟨(R u32 Z1582 32),Z5702,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2343 u101 101),(R Z6660 u119 119),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7485 u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1011,Z4932,Z1011,Z1011⟩,⟨(R (R Z1788 u3 3) u51 51),Z5845,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2487 112),Z6983,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3528,(R (R Z7583 u54 54) u118 118),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3577,(R (R Z7608 u101 101) u119 119),(R u65 Z27 65)⟩,⟨(R Z1116 u21 21),Z5070,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u4 Z1834 4),Z5871,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u113 Z2605 113),(R Z7010 u101 101),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z3808,(R Z7750 u119 119),Z300⟩,⟨Z1316,Z5304,Z1316,Z1316⟩,⟨(R u48 Z2048 48),Z6326,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,(R Z7129 u101 101),Z2958,Z2958⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4211,(R (R (R Z7833 u54 54) u118 118) u119 119),(R u75 (R u74 Z594 74) 75)⟩,⟨Z1485,Z5563,Z1485,Z1485⟩,⟨(R u75 Z2231 75),(R Z6537 u101 101),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3119,Z7421,Z3119,Z3119⟩⟩,⟨⟨(R Z906 u50 50),Z4757,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u96 Z1648 96),Z5743,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2387 112),Z6888,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3352,(R Z7518 u119 119),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,Z7688,(R u65 Z126 65)⟩,⟨(R Z1170 u21 21),Z5141,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1879,Z6074,Z1879,Z1879⟩,⟨Z2667,(R Z7031 u119 119),Z2667,Z2667⟩⟩,⟨⟨(R Z348 u69 69),Z3854,Z7768,(R Z348 u69 69)⟩,⟨Z1355,Z5363,Z1355,Z1355⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6369 u101 101),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2994,(R Z7145 u101 101),Z2994,Z2994⟩⟩,⟨⟨Z654,Z4401,Z654,Z654⟩,⟨(R u32 Z1520 32),Z5627,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2273 112),Z6592,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3181,Z7451,Z3181,Z3181⟩⟩,⟨⟨(R Z934 u81 81),Z4828,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5778,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2430 112),Z6937,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3436,Z7538,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3677,(R Z7705 u101 101),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u32 Z1218 32),Z5197,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1948 u54 54),Z6120,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2705 u21 21) u54 54),Z7084,(R (R Z2705 u21 21) u54 54),(R (R Z2705 u21 21) u54 54)⟩⟩,⟨⟨(R u74 Z496 74),Z3875,(R Z7792 u119 119),(R u74 Z496 74)⟩,⟨Z1399,Z5395,Z1399,Z1399⟩,⟨(R Z2162 u10 10),Z6409,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3035,Z7161,Z3035,Z3035⟩⟩,⟨⟨Z707,Z4620,Z707,Z707⟩,⟨(R u96 Z1559 96),Z5685,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2312,Z6629,Z2312,Z2312⟩,⟨(R Z3258 u119 119),Z7471,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z983 u81 81),Z4902,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1754,Z5826,Z1754,Z1754⟩,⟨(R u112 Z2474 112),Z6957,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3493,(R (R Z7558 u54 54) u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z269,Z3759,(R (R Z7725 u54 54) u118 118),Z269⟩,⟨(R (R Z1278 u9 9) u57 57),Z5263,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2002,Z6160,Z2002,Z2002⟩,⟨(R Z2866 u54 54),(R (R Z7102 u54 54) u118 118),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u75 Z544 75),Z4009,(R (R (R Z7811 u54 54) u101 101) u118 118),(R u75 Z544 75)⟩,⟨(R u32 Z1426 32),Z5480,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2191,Z6442,Z2191,Z2191⟩,⟨Z3077,Z7404,Z3077,Z3077⟩⟩,⟨⟨Z777,Z4707,Z777,Z777⟩,⟨(R u96 Z1602 96),Z5706,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2347 u101 101),(R (R (R Z6676 u54 54) u118 118) u119 119),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3319,Z7491,Z3319,Z3319⟩⟩,⟨⟨Z1022,Z5001,Z1022,Z1022⟩,⟨Z1797,Z5854,Z1797,Z1797⟩,⟨(R u113 Z2506 113),(R Z6988 u119 119),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3534,Z7590,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3613,(R (R Z7613 u54 54) u118 118),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u85 Z1122 85),Z5078,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1850,Z6030,Z1850,Z1850⟩,⟨(R Z2626 u119 119),(R Z7014 u101 101),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z308,Z3824,(R (R Z7754 u54 54) u118 118),Z308⟩,⟨(R u74 Z1336 74),Z5330,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2064 112),(R Z6334 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7133 u119 119),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z621,Z4233,(R Z7837 u119 119),Z621⟩,⟨(R u85 Z1500 85),Z5573,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2236,(R (R Z6552 u54 54) u118 118),Z2236,Z2236⟩,⟨(R Z3126 u57 57),Z7437,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z921,Z4773,Z921,Z921⟩,⟨(R u96 Z1652 96),Z5747,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2401,(R Z6893 u101 101),Z2401,Z2401⟩,⟨Z3375,Z7522,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,(R (R Z7692 u54 54) u118 118),(R u65 Z130 65)⟩,⟨(R u85 Z1185 85),Z5146,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1891,(R (R Z6084 u54 54) u118 118),Z1891,Z1891⟩,⟨Z2672,Z7071,Z2672,Z2672⟩⟩,⟨⟨Z353,Z3858,(R Z7773 u101 101),Z353⟩,⟨Z1373,Z5370,Z1373,Z1373⟩,⟨Z2121,Z6374,Z2121,Z2121⟩,⟨Z2998,(R Z7149 u101 101),Z2998,Z2998⟩⟩,⟨⟨(R Z668 u69 69),Z4419,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1530 32),Z5646,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2280 112),(R Z6602 u101 101),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3191,Z7455,Z3191,Z3191⟩⟩,⟨⟨(R Z958 u51 51),Z4854,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1723,Z5785,Z1723,Z1723⟩,⟨(R u112 Z2434 112),Z6943,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3447,(R (R Z7542 u101 101) u119 119),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3699,(R Z7709 u101 101),(R u1 Z205 1)⟩,⟨(R u96 Z1232 96),Z5225,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z1971 u101 101) u118 118),Z6134,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z2796,Z7088,Z2796,Z2796⟩⟩,⟨⟨(R u74 Z500 74),Z3880,(R (R Z7799 u101 101) u119 119),(R u74 Z500 74)⟩,⟨(R u75 Z1403 75),Z5405,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2167,Z6416,Z2167,Z2167⟩,⟨Z3045,(R (R Z7165 u54 54) u118 118),Z3045,Z3045⟩⟩,⟨⟨Z740,Z4632,Z740,Z740⟩,⟨(R u32 Z1574 32),Z5694,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2327,(R Z6637 u119 119),Z2327,Z2327⟩,⟨(R Z3262 u119 119),(R Z7475 u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z988 u81 81),Z4910,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1760,Z5830,Z1760,Z1760⟩,⟨(R u112 Z2478 112),(R Z6963 u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3500,(R Z7562 u119 119),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z285,Z3763,Z7734,Z285⟩,⟨Z1284,Z5267,Z1284,Z1284⟩,⟨(R Z2025 u101 101),Z6168,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R Z2892 u118 118),Z7106,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u75 Z548 75),Z4031,(R Z7815 u101 101),(R u75 Z548 75)⟩,⟨(R u96 Z1440 96),Z5513,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2206,Z6500,Z2206,Z2206⟩,⟨Z3092,Z7408,Z3092,Z3092⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4720,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),Z5714,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),(R (R Z6688 u54 54) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3323,Z7495,Z3323,Z3323⟩⟩,⟨⟨(R Z1036 u68 68),Z5020,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1801,Z5858,Z1801,Z1801⟩,⟨(R u113 Z2513 113),Z6992,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3540,Z7594,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3560,(R (R Z7600 u54 54) u118 118),(R u1 Z6 1)⟩,⟨(R Z1041 u68 68),Z5060,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1814,Z5864,Z1814,Z1814⟩,⟨(R u113 Z2552 113),Z6999,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z290,Z3771,(R Z7742 u101 101),Z290⟩,⟨(R (R Z1304 u73 73) u81 81),Z5284,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2030,Z6310,Z2030,Z2030⟩,⟨(R u113 Z2930 113),Z7122,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4129,(R (R (R Z7823 u54 54) u118 118) u119 119),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1451 96),Z5537,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2223,(R (R Z6514 u54 54) u118 118),Z2223,Z2223⟩,⟨Z3105,Z7414,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4735,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1628 32),Z5730,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2364 48),(R Z6700 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3328,Z7500,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3618,(R (R (R Z7623 u54 54) u118 118) u119 119),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1138,Z5104,Z1138,Z1138⟩,⟨(R Z1866 u68 68),Z6052,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2648,(R (R Z7022 u54 54) u118 118),Z2648,Z2648⟩⟩,⟨⟨(R Z322 u3 3),Z3829,(R (R (R Z7759 u54 54) u118 118) u119 119),(R Z322 u3 3)⟩,⟨(R u74 Z1341 74),Z5342,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2073 112),Z6346,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2986,Z7138,Z2986,Z2986⟩⟩,⟨⟨Z634,Z4275,(R (R (R Z7845 u54 54) u118 118) u119 119),Z634⟩,⟨(R u85 Z1507 85),Z5581,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2253 48),Z6576,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3147,Z7442,Z3147,Z3147⟩⟩,⟨⟨Z926,Z4789,Z926,Z926⟩,⟨(R u96 Z1657 96),Z5762,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),Z6898,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3392,Z7529,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3663,(R Z7697 u101 101),(R u4 Z157 4)⟩,⟨(R u32 Z1203 32),Z5160,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1897,Z6098,Z1897,Z1897⟩,⟨Z2677,Z7076,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z372 4),Z3864,(R (R Z7782 u54 54) u118 118),(R u4 Z372 4)⟩,⟨Z1388,Z5378,Z1388,Z1388⟩,⟨(R Z2135 u73 73),(R Z6388 u119 119),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3018,(R Z7154 u119 119),Z3018,Z3018⟩⟩,⟨⟨(R Z694 u10 10),Z4511,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1535 32),Z5669,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2295,(R (R (R Z6612 u54 54) u101 101) u118 118),Z2295,Z2295⟩,⟨Z3222,Z7460,Z3222,Z3222⟩⟩,⟨⟨Z968,Z4875,Z968,Z968⟩,⟨(R Z1735 u50 50),Z5801,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u48 Z2457 48),Z6950,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3456,(R (R Z7547 u54 54) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z251,Z3708,(R Z7714 u119 119),Z251⟩,⟨(R u96 Z1242 96),Z5247,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z1976 u118 118),Z6143,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2810 u51 51),Z7093,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R u74 Z505 74),Z3954,(R (R Z7804 u101 101) u119 119),(R u74 Z505 74)⟩,⟨Z1413,Z5413,Z1413,Z1413⟩,⟨(R u74 Z2172 74),Z6428,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3050,Z7170,Z3050,Z3050⟩⟩,⟨⟨(R u75 Z761 75),Z4657,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1579 32),Z5699,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2337,Z6648,Z2337,Z2337⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7481 u54 54) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u4 Z997 4),Z4926,(R u4 Z997 4),(R u4 Z997 4)⟩,⟨Z1770,Z5837,Z1770,Z1770⟩,⟨(R u112 Z2483 112),Z6969,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3510,Z7578,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3572,(R Z7605 u101 101),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5067,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1821,Z5868,Z1821,Z1821⟩,⟨(R Z2574 u118 118),(R Z7005 u119 119),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R Z297 u69 69),Z3794,(R Z7746 u101 101),(R Z297 u69 69)⟩,⟨Z1309,Z5293,Z1309,Z1309⟩,⟨(R u48 Z2044 48),(R Z6320 u101 101),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2937 113),Z7126,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4169,(R Z7828 u119 119),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1458 96),Z5560,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2228 75),Z6528,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3113,(R (R Z7418 u54 54) u118 118),Z3113,Z3113⟩⟩,⟨⟨Z894,Z4746,Z894,Z894⟩,⟨(R u96 Z1645 96),Z5740,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2378 112),Z6712,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3337,Z7515,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3633,(R Z7628 u119 119),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1167,Z5127,Z1167,Z1167⟩,⟨(R Z1870 u68 68),(R Z6069 u101 101),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7028 u54 54) u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z333,Z3842,(R Z7763 u119 119),Z333⟩,⟨(R u74 Z1349 74),Z5359,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2083,Z6360,Z2083,Z2083⟩,⟨Z2991,Z7142,Z2991,Z2991⟩⟩,⟨⟨(R Z644 u9 9),Z4333,(R Z7850 u119 119),(R Z644 u9 9)⟩,⟨Z1511,Z5597,Z1511,Z1511⟩,⟨(R u48 Z2260 48),(R (R Z6584 u54 54) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3156 u117 117),Z7446,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z931 u81 81),Z4803,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5767,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2411 48),Z6933,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3397,(R (R Z7534 u54 54) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3670,(R Z7701 u119 119),(R u4 Z161 4)⟩,⟨(R u32 Z1212 32),Z5185,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1929,Z6114,Z1929,Z1929⟩,⟨(R u49 Z2692 49),Z7080,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z403,Z3870,(R (R Z7789 u54 54) u118 118),Z403⟩,⟨(R u75 Z1396 75),Z5392,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2142,Z6400,Z2142,Z2142⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7158 u54 54) u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4536,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1556 96),Z5682,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2306,(R Z6625 u101 101),Z2306,Z2306⟩,⟨Z3236,Z7468,Z3236,Z3236⟩⟩,⟨⟨Z979,Z4882,Z979,Z979⟩,⟨Z1750,Z5823,Z1750,Z1750⟩,⟨(R u48 Z2471 48),(R (R Z6954 u54 54) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3467,(R Z7553 u119 119),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z262,Z3724,Z7721,Z262⟩,⟨Z1254,Z5259,Z1254,Z1254⟩,⟨Z1990,(R (R Z6152 u54 54) u118 118),Z1990,Z1990⟩,⟨Z2847,(R Z7099 u101 101),Z2847,Z2847⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3989,(R (R (R (R Z7808 u54 54) u101 101) u118 118) u119 119),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1420 32),Z5453,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2182 74),(R (R Z6432 u54 54) u118 118),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3066,Z7401,Z3066,Z3066⟩⟩,⟨⟨(R u75 Z767 75),Z4697,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1599 96),Z5703,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2344,Z6664,Z2344,Z2344⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7486,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1016,Z4947,Z1016,Z1016⟩,⟨(R (R Z1789 u3 3) u51 51),Z5846,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u49 Z2500 49),(R Z6984 u101 101),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3530,(R Z7584 u119 119),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3579,(R Z7609 u101 101),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R (R Z1117 u21 21) u54 54),Z5071,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1845,Z5872,Z1845,Z1845⟩,⟨(R u113 Z2615 113),(R (R (R Z7011 u54 54) u101 101) u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z302,Z3820,Z7751,Z302⟩,⟨(R Z1328 u10 10),Z5305,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2050 48),Z6328,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,Z7130,Z2959,Z2959⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4212,(R (R Z7834 u54 54) u118 118),(R u75 (R u74 Z595 74) 75)⟩,⟨(R Z1487 u21 21),Z5564,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2232,(R Z6539 u101 101),Z2232,Z2232⟩,⟨Z3120,Z7422,Z3120,Z3120⟩⟩,⟨⟨(R Z907 u50 50),Z4758,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u96 Z1649 96),Z5744,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2388 112),Z6890,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3357,Z7519,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R Z7689 u101 101),(R u65 Z127 65)⟩,⟨(R u85 Z1175 85),Z5143,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1880,Z6076,Z1880,Z1880⟩,⟨Z2669,Z7036,Z2669,Z2669⟩⟩,⟨⟨(R Z349 u69 69),Z3855,(R Z7769 u101 101),(R Z349 u69 69)⟩,⟨Z1360,Z5365,Z1360,Z1360⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6370 u101 101),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2995,(R Z7146 u101 101),Z2995,Z2995⟩⟩,⟨⟨Z660,Z4405,Z660,Z660⟩,⟨(R u32 Z1521 32),Z5629,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2274 112),Z6596,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3182 u54 54),Z7452,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z936,Z4839,Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5779,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2431 112),Z6939,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3437,(R Z7539 u101 101),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3679,(R Z7706 u101 101),(R u1 Z195 1)⟩,⟨(R u32 Z1219 32),Z5198,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1950 u54 54),Z6126,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2789,Z7085,Z2789,Z2789⟩⟩,⟨⟨(R u74 Z497 74),Z3877,Z7794,(R u74 Z497 74)⟩,⟨(R u75 Z1400 75),Z5396,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2164,Z6410,Z2164,Z2164⟩,⟨Z3037,Z7162,Z3037,Z3037⟩⟩,⟨⟨Z721,Z4625,Z721,Z721⟩,⟨(R u96 Z1560 96),Z5686,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2313,Z6632,Z2313,Z2313⟩,⟨(R Z3259 u119 119),Z7472,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R Z984 u81 81),Z4903,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1756,Z5827,Z1756,Z1756⟩,⟨(R u112 Z2475 112),Z6958,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3495,(R (R Z7559 u54 54) u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z270,Z3760,(R (R Z7726 u54 54) u118 118),Z270⟩,⟨(R (R Z1279 u9 9) u57 57),Z5264,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2010,Z6162,Z2010,Z2010⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z7103 u119 119),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨(R u75 Z545 75),Z4013,(R (R Z7812 u101 101) u119 119),(R u75 Z545 75)⟩,⟨(R u32 Z1430 32),Z5489,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2197,Z6444,Z2197,Z2197⟩,⟨Z3078,Z7405,Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4708,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1603 96),Z5707,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),(R (R Z6680 u54 54) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3320,Z7492,Z3320,Z3320⟩⟩,⟨⟨Z1024,Z5007,Z1024,Z1024⟩,⟨Z1798,Z5855,Z1798,Z1798⟩,⟨(R u113 Z2508 113),Z6989,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3536,Z7591,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3614,(R Z7614 u119 119),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u85 Z1124 85),Z5083,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1852,Z6042,Z1852,Z1852⟩,⟨Z2628,(R Z7015 u101 101),Z2628,Z2628⟩⟩,⟨⟨Z309,Z3825,(R Z7755 u119 119),Z309⟩,⟨Z1337,Z5332,Z1337,Z1337⟩,⟨(R u112 Z2065 112),(R Z6336 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7134,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z622,Z4235,(R Z7838 u119 119),Z622⟩,⟨(R u85 Z1501 85),Z5574,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2243 48),(R Z6556 u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3127 u57 57),Z7438,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z922,Z4774,Z922,Z922⟩,⟨(R u96 Z1653 96),Z5752,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2402 48),Z6894,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3378,(R Z7523 u101 101),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3647,(R Z7693 u119 119),(R u4 Z152 4)⟩,⟨(R u85 Z1186 85),Z5147,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1892,Z6089,Z1892,Z1892⟩,⟨Z2673,Z7072,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z354 4),Z3859,(R Z7774 u101 101),(R u4 Z354 4)⟩,⟨Z1375,Z5373,Z1375,Z1375⟩,⟨Z2130,Z6380,Z2130,Z2130⟩,⟨Z2999,(R Z7150 u101 101),Z2999,Z2999⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4449,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1531 32),Z5649,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2281 112),(R Z6603 u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3194,(R (R Z7456 u54 54) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4859,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1725,Z5787,Z1725,Z1725⟩,⟨(R u112 Z2435 112),Z6945,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3449,(R Z7543 u101 101),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3701,(R Z7710 u101 101),(R u1 Z207 1)⟩,⟨(R u96 Z1235 96),Z5227,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z1972 u101 101),Z6136,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2797,Z7089,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z501 74),Z3881,(R Z7800 u101 101),(R u74 Z501 74)⟩,⟨Z1404,Z5407,Z1404,Z1404⟩,⟨Z2168,(R Z6418 u101 101),Z2168,Z2168⟩,⟨Z3046,(R (R Z7166 u54 54) u118 118),Z3046,Z3046⟩⟩,⟨⟨(R Z746 u11 11),Z4633,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1575 32),Z5695,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2328,(R Z6638 u119 119),Z2328,Z2328⟩,⟨Z3264,Z7477,Z3264,Z3264⟩⟩,⟨⟨Z989,Z4911,Z989,Z989⟩,⟨Z1761,Z5831,Z1761,Z1761⟩,⟨(R u112 Z2479 112),Z6964,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3501,(R Z7563 u119 119),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z286,Z3764,(R (R Z7736 u54 54) u118 118),Z286⟩,⟨Z1287,Z5269,Z1287,Z1287⟩,⟨(R (R Z2026 u101 101) u119 119),Z6294,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R u113 Z2921 113),Z7118,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u75 Z555 75),Z4045,(R Z7816 u101 101),(R u75 Z555 75)⟩,⟨(R u96 Z1444 96),Z5524,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2212 u11 11),(R Z6502 u101 101),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3100,Z7409,Z3100,Z3100⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4725,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),Z5720,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),(R Z6692 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3324,(R (R Z7496 u54 54) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z1037,Z5028,Z1037,Z1037⟩,⟨Z1808,Z5859,Z1808,Z1808⟩,⟨(R u113 Z2518 113),(R Z6993 u101 101),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3542,Z7595,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3561,(R Z7601 u119 119),(R u1 Z7 1)⟩,⟨(R u85 Z1070 85),Z5062,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1815,Z5865,Z1815,Z1815⟩,⟨(R u113 Z2556 113),Z7000,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z294 u69 69),Z3773,(R (R (R Z7743 u54 54) u101 101) u118 118),(R Z294 u69 69)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5288,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2032 48),Z6314,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2933 113),(R (R Z7123 u54 54) u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4148,(R (R Z7824 u54 54) u118 118),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1452 96),Z5543,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2224 75),(R (R Z6516 u54 54) u118 118),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3107,(R Z7415 u101 101),Z3107,Z3107⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4737,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1642 32),Z5731,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2375 112),Z6704,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3331,Z7512,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R (R Z7624 u54 54) u118 118),(R u65 Z67 65)⟩,⟨(R Z1147 u118 118),Z5105,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1867 u68 68),Z6058,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7023 u119 119),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R Z323 u3 3),Z3830,(R (R Z7760 u54 54) u118 118),(R Z323 u3 3)⟩,⟨Z1342,Z5353,Z1342,Z1342⟩,⟨(R u112 Z2074 112),Z6348,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2988,Z7139,Z2988,Z2988⟩⟩,⟨⟨Z638,Z4276,(R (R Z7847 u54 54) u118 118),Z638⟩,⟨Z1508,Z5585,Z1508,Z1508⟩,⟨(R u48 Z2254 48),Z6578,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3152 u117 117),Z7443,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z927,Z4794,Z927,Z927⟩,⟨(R u96 Z1658 96),Z5764,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),Z6899,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3393,Z7530,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3665,Z7698,(R u4 Z158 4)⟩,⟨(R u32 Z1206 32),Z5164,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1924,Z6100,Z1924,Z1924⟩,⟨Z2678,(R (R Z7077 u54 54) u118 118),Z2678,Z2678⟩⟩,⟨⟨Z377,Z3866,(R Z7783 u119 119),Z377⟩,⟨(R u75 Z1389 75),Z5381,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2136,Z6394,Z2136,Z2136⟩,⟨(R (R Z3020 u51 51) u57 57),Z7155,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z695,Z4512,Z695,Z695⟩,⟨(R u96 Z1546 96),Z5671,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2300,(R (R Z6616 u101 101) u119 119),Z2300,Z2300⟩,⟨Z3226,(R (R (R Z7463 u54 54) u101 101) u118 118),Z3226,Z3226⟩⟩,⟨⟨Z969,Z4878,Z969,Z969⟩,⟨(R Z1736 u50 50),Z5813,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u48 Z2461 48),(R Z6951 u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3460,Z7550,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z257,Z3710,Z7717,Z257⟩,⟨(R u96 Z1244 96),Z5248,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1977,Z6144,Z1977,Z1977⟩,⟨(R Z2812 u51 51),Z7094,(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3977,(R Z7805 u101 101),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1414 32),Z5414,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2177 74),(R (R Z6429 u54 54) u118 118),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3051,Z7171,Z3051,Z3051⟩⟩,⟨⟨(R u75 Z762 75),Z4673,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1580 32),Z5700,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2340,Z6652,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7482 u54 54) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u4 Z999 4),Z4927,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R Z1786 u51 51),Z5843,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2484 112),Z6970,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3512,(R Z7580 u101 101),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R Z7606 u101 101),(R u65 Z19 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5068,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u4 Z1822 4),Z5869,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u113 Z2603 113),Z7007,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z298 u69 69),Z3799,(R Z7747 u101 101),(R Z298 u69 69)⟩,⟨Z1312,Z5298,Z1312,Z1312⟩,⟨(R u48 Z2045 48),Z6322,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2939 113),Z7127,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z565,Z4172,(R Z7829 u119 119),Z565⟩,⟨Z1466,Z5561,Z1466,Z1466⟩,⟨Z2229,Z6532,Z2229,Z2229⟩,⟨Z3114,(R Z7419 u119 119),Z3114,Z3114⟩⟩,⟨⟨Z904,Z4751,Z904,Z904⟩,⟨(R u96 Z1646 96),Z5741,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2385 112),Z6886,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3339,Z7516,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R Z7629 u119 119),(R u65 Z71 65)⟩,⟨Z1168,Z5134,Z1168,Z1168⟩,⟨Z1874,(R Z6070 u101 101),Z1874,Z1874⟩,⟨Z2660,(R (R Z7029 u54 54) u118 118),Z2660,Z2660⟩⟩,⟨⟨Z346,Z3847,(R Z7765 u119 119),Z346⟩,⟨(R u74 Z1350 74),Z5360,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2084,Z6362,Z2084,Z2084⟩,⟨Z2992,Z7143,Z2992,Z2992⟩⟩,⟨⟨Z647,Z4349,(R Z7851 u119 119),Z647⟩,⟨(R u85 Z1512 85),Z5603,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2261 48),(R Z6586 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3157 u117 117),(R (R Z7448 u54 54) u118 118),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z932 u81 81),Z4816,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5775,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2428 112),Z6935,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3433,(R Z7535 u119 119),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3672,Z7702,(R u4 (R Z162 u3 3) 4)⟩,⟨(R u32 Z1215 32),Z5186,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1931,Z6118,Z1931,Z1931⟩,⟨(R u49 Z2693 49),Z7081,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z404 u68 68),Z3871,(R (R Z7790 u54 54) u118 118),(R Z404 u68 68)⟩,⟨Z1397,Z5393,Z1397,Z1397⟩,⟨Z2144,Z6406,Z2144,Z2144⟩,⟨Z3031,(R Z7159 u119 119),Z3031,Z3031⟩⟩,⟨⟨(R u74 Z704 74),Z4572,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1557 96),Z5683,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2308,(R Z6627 u101 101),Z2308,Z2308⟩,⟨Z3250,(R (R Z7469 u54 54) u118 118),Z3250,Z3250⟩⟩,⟨⟨Z980,Z4897,Z980,Z980⟩,⟨Z1752,Z5824,Z1752,Z1752⟩,⟨(R u112 Z2472 112),(R Z6955 u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3488,Z7556,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z263,Z3756,(R (R (R Z7723 u54 54) u118 118) u119 119),Z263⟩,⟨Z1255,Z5261,Z1255,Z1255⟩,⟨Z1993,(R Z6154 u119 119),Z1993,Z1993⟩,⟨(R Z2864 u54 54),Z7100,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3993,(R (R (R Z7809 u54 54) u101 101) u118 118),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1424 32),Z5459,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2183,(R Z6436 u119 119),Z2183,Z2183⟩,⟨Z3067,Z7402,Z3067,Z3067⟩⟩,⟨⟨(R u75 Z768 75),Z4701,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1600 96),Z5704,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2345 u101 101),Z6668,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3317,Z7488,Z3317,Z3317⟩⟩,⟨⟨Z1017,Z4951,Z1017,Z1017⟩,⟨(R (R Z1791 u3 3) u51 51),Z5849,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u49 Z2501 49),Z6985,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3531,Z7588,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3591,(R Z7610 u101 101),Z35⟩,⟨(R (R Z1119 u21 21) u54 54),Z5072,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1846,Z5882,Z1846,Z1846⟩,⟨(R u113 Z2616 113),(R (R Z7012 u101 101) u119 119),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z303,Z3821,Z7752,Z303⟩,⟨(R Z1333 u10 10),Z5306,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2058 112),(R (R Z6330 u54 54) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,Z7131,Z2962,Z2962⟩⟩,⟨⟨Z618,Z4216,(R (R Z7835 u54 54) u118 118),Z618⟩,⟨(R Z1490 u21 21),Z5565,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u75 Z2233 75),Z6546,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3121,Z7434,Z3121,Z3121⟩⟩,⟨⟨(R Z908 u50 50),Z4763,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u96 Z1650 96),Z5745,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2389 112),Z6891,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3359,Z7520,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3642,Z7690,(R u75 (R u65 Z128 65) 75)⟩,⟨(R u85 Z1177 85),Z5144,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1881,Z6078,Z1881,Z1881⟩,⟨Z2670,Z7068,Z2670,Z2670⟩⟩,⟨⟨(R Z350 u69 69),Z3856,(R Z7770 u101 101),(R Z350 u69 69)⟩,⟨Z1362,Z5368,Z1362,Z1362⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6371 u101 101),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2996,(R (R (R Z7147 u54 54) u101 101) u118 118),Z2996,Z2996⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4409,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1522 32),Z5631,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2275 112),Z6600,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3184 u54 54),(R Z7453 u101 101),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z941,Z4848,Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5780,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2432 112),(R (R Z6941 u54 54) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3439,(R Z7540 u101 101),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3686,(R (R (R Z7707 u54 54) u101 101) u118 118),(R u1 Z199 1)⟩,⟨(R u32 Z1221 32),Z5203,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1963,Z6128,Z1963,Z1963⟩,⟨Z2790,Z7086,Z2790,Z2790⟩⟩,⟨⟨(R u74 Z498 74),Z3878,(R Z7797 u101 101),(R u74 Z498 74)⟩,⟨Z1401,Z5402,Z1401,Z1401⟩,⟨Z2165,Z6411,Z2165,Z2165⟩,⟨Z3042,(R (R (R Z7163 u54 54) u118 118) u119 119),Z3042,Z3042⟩⟩,⟨⟨Z724,Z4628,Z724,Z724⟩,⟨(R u96 Z1561 96),Z5690,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2314,(R (R Z6634 u54 54) u118 118),Z2314,Z2314⟩,⟨Z3260,Z7473,Z3260,Z3260⟩⟩,⟨⟨(R Z985 u81 81),Z4904,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1757,Z5828,Z1757,Z1757⟩,⟨(R u112 Z2476 112),Z6961,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3496,(R (R Z7560 u54 54) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z272,Z3761,(R Z7729 u119 119),Z272⟩,⟨(R (R Z1280 u9 9) u57 57),Z5265,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2021,Z6164,Z2021,Z2021⟩,⟨(R (R Z2888 u118 118) u119 119),Z7104,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨(R u75 Z546 75),Z4017,(R (R Z7813 u101 101) u119 119),(R u75 Z546 75)⟩,⟨(R u32 Z1431 32),Z5505,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2200,Z6446,Z2200,Z2200⟩,⟨Z3080,(R (R Z7406 u54 54) u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4709,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1604 96),Z5712,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2351 48),(R (R Z6684 u54 54) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3321,(R Z7493 u101 101),Z3321,Z3321⟩⟩,⟨⟨Z1028,Z5012,Z1028,Z1028⟩,⟨Z1799,Z5856,Z1799,Z1799⟩,⟨(R u113 Z2509 113),Z6990,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3538,(R (R Z7592 u54 54) u118 118),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3615,Z7617,(R u1 Z41 1)⟩,⟨(R u85 Z1126 85),Z5087,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1856,Z6046,Z1856,Z1856⟩,⟨Z2645,(R (R Z7017 u54 54) u118 118),Z2645,Z2645⟩⟩,⟨⟨Z310,Z3826,Z7756,Z310⟩,⟨Z1338,Z5334,Z1338,Z1338⟩,⟨(R u112 Z2067 112),Z6340,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2978,Z7135,Z2978,Z2978⟩⟩,⟨⟨Z626,Z4236,(R Z7839 u119 119),Z626⟩,⟨Z1502,Z5576,Z1502,Z1502⟩,⟨(R u48 Z2247 48),Z6562,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3130 u57 57),(R (R Z7439 u54 54) u118 118),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z923,Z4778,Z923,Z923⟩,⟨(R u96 Z1654 96),Z5757,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),Z6895,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3384,Z7524,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3649,Z7694,(R u4 Z153 4)⟩,⟨(R u85 Z1188 85),Z5148,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1893,Z6092,Z1893,Z1893⟩,⟨Z2674,Z7073,Z2674,Z2674⟩⟩,⟨⟨Z356,Z3860,(R Z7775 u101 101),Z356⟩,⟨(R Z1381 u11 11),Z5374,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R Z2131 u73 73),(R (R Z6382 u54 54) u118 118),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3005,(R Z7151 u101 101),Z3005,Z3005⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4481,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1532 32),Z5658,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2285 112),(R Z6604 u101 101),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3208 u118 118),(R Z7457 u119 119),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4860,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1730,Z5788,Z1730,Z1730⟩,⟨(R u112 Z2436 112),Z6946,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3452,(R Z7544 u101 101),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3703,(R Z7711 u101 101),(R u1 Z212 1)⟩,⟨(R u96 Z1236 96),Z5230,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z1973 u101 101) u118 118),(R Z6138 u101 101),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨Z2801,(R (R Z7090 u54 54) u118 118),Z2801,Z2801⟩⟩,⟨⟨(R u74 Z502 74),Z3884,(R Z7801 u101 101),(R u74 Z502 74)⟩,⟨(R u75 Z1405 75),Z5408,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u74 Z2169 74),(R Z6420 u101 101),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3047,(R Z7167 u119 119),Z3047,Z3047⟩⟩,⟨⟨(R Z747 u11 11),Z4644,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1576 32),Z5696,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2331,(R Z6639 u119 119),Z2331,Z2331⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7478,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u4 Z992 4),Z4916,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1762,Z5832,Z1762,Z1762⟩,⟨(R u112 Z2480 112),Z6965,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3503,Z7564,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z287,Z3765,(R Z7737 u119 119),Z287⟩,⟨Z1293,Z5271,Z1293,Z1293⟩,⟨(R (R Z2027 u101 101) u119 119),Z6298,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R u113 Z2924 113),Z7119,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u75 Z556 75),Z4059,(R Z7817 u101 101),(R u75 Z556 75)⟩,⟨(R u96 Z1445 96),Z5526,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2214 u11 11),(R Z6504 u101 101),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3101,Z7410,Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4732,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1608 96),Z5726,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),(R Z6694 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3325,(R Z7497 u119 119),Z3325,Z3325⟩⟩,⟨⟨(R Z1038 u68 68),Z5053,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1810,Z5860,Z1810,Z1810⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6994,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3553,Z7596,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3564,Z7602,(R u1 Z13 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5063,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1817,Z5866,Z1817,Z1817⟩,⟨(R u113 Z2557 113),(R Z7001 u101 101),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z295 u69 69),Z3774,(R (R Z7744 u101 101) u119 119),(R Z295 u69 69)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5289,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2039 48),Z6316,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2934 113),(R Z7124 u119 119),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4152,(R (R Z7825 u54 54) u118 118),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1456 96),Z5547,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2226,(R Z6520 u119 119),Z2226,Z2226⟩,⟨Z3108,Z7416,Z3108,Z3108⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4740,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1643 96),Z5733,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2376 112),Z6708,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3333,Z7513,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R (R Z7626 u54 54) u118 118),(R u65 Z68 65)⟩,⟨Z1148,Z5116,Z1148,Z1148⟩,⟨(R Z1868 u68 68),Z6062,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7025,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R Z326 u3 3),Z3831,(R (R Z7761 u54 54) u118 118),(R Z326 u3 3)⟩,⟨(R u74 Z1343 74),Z5357,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2076 112),Z6350,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2989,(R (R Z7140 u54 54) u118 118),Z2989,Z2989⟩⟩,⟨⟨(R Z641 u9 9),Z4285,(R (R Z7848 u54 54) u118 118),(R Z641 u9 9)⟩,⟨(R u85 Z1509 85),Z5586,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u48 Z2255 48),Z6580,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3153 u117 117),Z7444,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z929,Z4796,Z929,Z929⟩,⟨Z1659,Z5765,Z1659,Z1659⟩,⟨(R u48 Z2409 48),Z6900,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3394,(R Z7531 u101 101),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3666,Z7699,(R u4 Z159 4)⟩,⟨(R u32 Z1209 32),Z5183,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1925,Z6110,Z1925,Z1925⟩,⟨Z2679,(R Z7078 u119 119),Z2679,Z2679⟩⟩,⟨⟨Z382,Z3868,(R (R (R Z7787 u54 54) u118 118) u119 119),Z382⟩,⟨(R u75 Z1394 75),Z5389,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2138,Z6396,Z2138,Z2138⟩,⟨(R (R Z3021 u51 51) u57 57),Z7156,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z697 u10 10),Z4533,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1547 96),Z5679,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2303,(R Z6620 u101 101),Z2303,Z2303⟩,⟨Z3228,(R Z7466 u101 101),Z3228,Z3228⟩⟩,⟨⟨Z971,Z4879,Z971,Z971⟩,⟨(R Z1737 u50 50),Z5815,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u48 Z2466 48),Z6952,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3462,Z7551,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z258,Z3715,(R (R Z7718 u54 54) u118 118),Z258⟩,⟨(R u96 Z1245 96),Z5253,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1987,Z6146,Z1987,Z1987⟩,⟨(R Z2813 u51 51),Z7097,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3981,(R Z7806 u101 101),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1418 32),Z5416,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2178 74),(R (R Z6430 u54 54) u118 118),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3052,Z7398,Z3052,Z3052⟩⟩,⟨⟨(R u75 Z763 75),Z4676,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1581 32),Z5701,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2342 u101 101),(R (R Z6656 u54 54) u118 118),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7484 u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u4 Z1005 4),Z4929,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R Z1787 u3 3),Z5844,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2485 112),Z6982,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3527,Z7582,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R (R (R Z7607 u54 54) u101 101) u118 118),(R u65 Z23 65)⟩,⟨Z1095,Z5069,Z1095,Z1095⟩,⟨(R u4 Z1828 4),Z5870,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u113 Z2604 113),(R Z7009 u101 101),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z299,Z3800,(R (R Z7749 u54 54) u118 118),Z299⟩,⟨Z1314,Z5303,Z1314,Z1314⟩,⟨(R u48 Z2047 48),Z6324,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,Z7128,Z2946,Z2946⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4197,Z7831,(R (R Z588 u10 10) u11 11)⟩,⟨Z1473,Z5562,Z1473,Z1473⟩,⟨(R u75 Z2230 75),Z6534,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3115,Z7420,Z3115,Z3115⟩⟩,⟨⟨(R Z905 u50 50),Z4752,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1647 96),Z5742,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2386 112),Z6887,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3351,(R (R Z7517 u54 54) u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3637,Z7631,(R u75 (R u65 Z125 65) 75)⟩,⟨(R Z1169 u21 21),Z5137,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1875,(R Z6071 u101 101),Z1875,Z1875⟩,⟨Z2664,(R (R Z7030 u54 54) u118 118),Z2664,Z2664⟩⟩,⟨⟨(R Z347 u69 69),Z3852,Z7767,(R Z347 u69 69)⟩,⟨(R u74 Z1353 74),Z5362,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2105 u9 9),Z6366,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2993,Z7144,Z2993,Z2993⟩⟩,⟨⟨Z648,Z4389,Z648,Z648⟩,⟨Z1515,Z5624,Z1515,Z1515⟩,⟨(R u112 Z2269 112),(R Z6588 u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3158,(R Z7449 u119 119),Z3158,Z3158⟩⟩,⟨⟨(R Z933 u81 81),Z4818,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5776,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2429 112),Z6936,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3434,Z7537,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3675,Z7703,(R u4 (R Z164 u3 3) 4)⟩,⟨(R u32 Z1216 32),Z5189,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1946,Z6119,Z1946,Z1946⟩,⟨(R u49 Z2698 49),Z7082,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R Z405 u68 68),Z3874,(R Z7791 u119 119),(R Z405 u68 68)⟩,⟨(R u75 Z1398 75),Z5394,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R Z2159 u10 10),Z6408,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3032,Z7160,Z3032,Z3032⟩⟩,⟨⟨Z705,Z4601,Z705,Z705⟩,⟨(R u96 Z1558 96),Z5684,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2310,(R Z6628 u101 101),Z2310,Z2310⟩,⟨Z3253,(R Z7470 u119 119),Z3253,Z3253⟩⟩,⟨⟨Z981,Z4900,Z981,Z981⟩,⟨Z1753,Z5825,Z1753,Z1753⟩,⟨(R u112 Z2473 112),Z6956,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3489,(R (R (R Z7557 u54 54) u118 118) u119 119),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z267,Z3758,(R (R Z7724 u54 54) u118 118),Z267⟩,⟨(R Z1275 u9 9),Z5262,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z1996,(R Z6156 u119 119),Z1996,Z1996⟩,⟨Z2865,Z7101,Z2865,Z2865⟩⟩,⟨⟨(R u75 Z543 75),Z4007,(R (R (R Z7810 u54 54) u101 101) u118 118),(R u75 Z543 75)⟩,⟨(R u32 Z1425 32),Z5464,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2189,Z6440,Z2189,Z2189⟩,⟨Z3075,(R Z7403 u101 101),Z3075,Z3075⟩⟩,⟨⟨Z774,Z4705,Z774,Z774⟩,⟨(R u96 Z1601 96),Z5705,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2346 u101 101),Z6672,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3318,Z7490,Z3318,Z3318⟩⟩,⟨⟨Z1019,Z4971,Z1019,Z1019⟩,⟨Z1796,Z5851,Z1796,Z1796⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z6987 u54 54) u118 118),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3533,(R Z7589 u101 101),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3596,(R Z7611 u101 101),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1121 u54 54),Z5077,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1847,Z5926,Z1847,Z1847⟩,⟨(R u113 Z2617 113),(R Z7013 u101 101),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z304,Z3823,Z7753,Z304⟩,⟨Z1335,Z5309,Z1335,Z1335⟩,⟨(R u112 Z2061 112),(R (R Z6332 u54 54) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2965,(R (R Z7132 u54 54) u118 118),Z2965,Z2965⟩⟩,⟨⟨Z620,Z4221,(R (R Z7836 u54 54) u118 118),Z620⟩,⟨(R u85 Z1497 85),Z5569,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u75 Z2235 75),Z6548,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3125,Z7435,Z3125,Z3125⟩⟩,⟨⟨Z920,Z4768,Z920,Z920⟩,⟨(R u96 Z1651 96),Z5746,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2390 112),Z6892,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3372,Z7521,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3644,Z7691,(R u75 (R u65 Z129 65) 75)⟩,⟨Z1180,Z5145,Z1180,Z1180⟩,⟨Z1887,(R (R Z6081 u54 54) u118 118),Z1887,Z1887⟩,⟨Z2671,Z7069,Z2671,Z2671⟩⟩,⟨⟨(R Z352 u69 69),Z3857,(R (R (R Z7771 u54 54) u101 101) u118 118),(R Z352 u69 69)⟩,⟨Z1371,Z5369,Z1371,Z1371⟩,⟨Z2110,(R Z6372 u101 101),Z2110,Z2110⟩,⟨Z2997,(R (R Z7148 u101 101) u119 119),Z2997,Z2997⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4417,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1523 32),Z5644,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),(R Z6601 u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3190,Z7454,Z3190,Z3190⟩⟩,⟨⟨(R Z957 u3 3),Z4849,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨Z1712,Z5784,Z1712,Z1712⟩,⟨(R u112 Z2433 112),(R Z6942 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3446,(R (R (R Z7541 u54 54) u101 101) u118 118),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3697,(R (R Z7708 u101 101) u119 119),(R u1 Z201 1)⟩,⟨(R u96 Z1229 96),Z5205,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1968,Z6130,Z1968,Z1968⟩,⟨Z2795,(R Z7087 u101 101),Z2795,Z2795⟩⟩,⟨⟨(R u74 Z499 74),Z3879,(R (R (R Z7798 u54 54) u101 101) u118 118),(R u74 Z499 74)⟩,⟨(R u75 Z1402 75),Z5404,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u74 Z2166 74),Z6414,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3043,(R (R Z7164 u54 54) u118 118),Z3043,Z3043⟩⟩,⟨⟨Z738,Z4629,Z738,Z738⟩,⟨(R u32 Z1573 32),Z5692,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2315,(R (R Z6636 u54 54) u118 118),Z2315,Z2315⟩,⟨(R Z3261 u119 119),(R (R Z7474 u54 54) u118 118),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z986 u81 81),Z4905,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1759,Z5829,Z1759,Z1759⟩,⟨(R u112 Z2477 112),Z6962,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3498,(R Z7561 u119 119),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z284,Z3762,(R Z7733 u101 101),Z284⟩,⟨Z1281,Z5266,Z1281,Z1281⟩,⟨(R (R Z2024 u101 101) u119 119),Z6166,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R (R Z2890 u118 118) u119 119),Z7105,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R u75 Z547 75),Z4029,(R (R Z7814 u101 101) u119 119),(R u75 Z547 75)⟩,⟨(R u32 Z1432 32),Z5508,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2203,Z6448,Z2203,Z2203⟩,⟨Z3086,(R Z7407 u119 119),Z3086,Z3086⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4717,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1605 96),Z5713,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2352 48),(R (R Z6686 u54 54) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3322,Z7494,Z3322,Z3322⟩⟩,⟨⟨Z1030,Z5016,Z1030,Z1030⟩,⟨Z1800,Z5857,Z1800,Z1800⟩,⟨(R u113 Z2512 113),Z6991,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3539,(R Z7593 u119 119),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3616,(R (R Z7618 u54 54) u118 118),(R u1 Z42 1)⟩,⟨(R u85 Z1127 85),Z5092,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1858,Z6048,Z1858,Z1858⟩,⟨Z2646,(R Z7018 u119 119),Z2646,Z2646⟩⟩,⟨⟨Z320,Z3827,Z7757,Z320⟩,⟨(R u74 Z1339 74),Z5336,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2070 112),Z6342,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2984,Z7136,Z2984,Z2984⟩⟩,⟨⟨Z627,Z4237,(R (R (R Z7843 u54 54) u118 118) u119 119),Z627⟩,⟨(R u85 Z1503 85),Z5577,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2248 48),Z6566,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3131 u57 57),(R Z7440 u119 119),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z924,Z4779,Z924,Z924⟩,⟨(R u96 Z1655 96),Z5758,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),(R (R Z6896 u54 54) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3385,(R (R Z7526 u54 54) u118 118),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3651,Z7695,(R u4 Z154 4)⟩,⟨(R Z1199 u119 119),Z5151,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1894,Z6094,Z1894,Z1894⟩,⟨Z2675,(R Z7074 u101 101),Z2675,Z2675⟩⟩,⟨⟨(R u4 Z359 4),Z3861,(R (R Z7777 u54 54) u118 118),(R u4 Z359 4)⟩,⟨Z1382,Z5376,Z1382,Z1382⟩,⟨(R Z2133 u73 73),(R (R Z6384 u54 54) u118 118),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3006,Z7152,Z3006,Z3006⟩⟩,⟨⟨Z671,Z4493,Z671,Z671⟩,⟨(R u32 Z1533 32),Z5661,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2286 112),(R Z6606 u101 101),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3210 u118 118),Z7458,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4861,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1733 u50 50),Z5797,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2437 112),Z6948,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3454,(R Z7545 u101 101),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z247,Z3704,Z7712,Z247⟩,⟨(R u96 Z1238 96),Z5236,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z1974 u101 101) u118 118),(R Z6140 u101 101),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z2807,(R Z7091 u119 119),Z2807,Z2807⟩⟩,⟨⟨(R u74 Z503 74),Z3885,(R Z7802 u101 101),(R u74 Z503 74)⟩,⟨(R u75 Z1406 75),Z5409,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2170,Z6422,Z2170,Z2170⟩,⟨Z3048,(R Z7168 u119 119),Z3048,Z3048⟩⟩,⟨⟨Z748,Z4645,Z748,Z748⟩,⟨(R u32 Z1577 32),Z5697,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2333,(R Z6640 u119 119),Z2333,Z2333⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7479 u54 54) u118 118) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z993,Z4921,Z993,Z993⟩,⟨Z1763,Z5834,Z1763,Z1763⟩,⟨(R u112 Z2481 112),(R (R Z6966 u54 54) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3505,Z7565,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z288,Z3767,Z7739,Z288⟩,⟨(R (R Z1301 u73 73) u81 81),Z5272,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R Z2028 u119 119),Z6300,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2927 113),(R Z7120 u101 101),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u75 Z557 75),Z4101,(R (R Z7818 u54 54) u118 118),(R u75 Z557 75)⟩,⟨(R u96 Z1446 96),Z5529,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2217,Z6508,Z2217,Z2217⟩,⟨Z3103,Z7412,Z3103,Z3103⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4733,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1624,Z5727,Z1624,Z1624⟩,⟨(R u48 Z2362 48),(R Z6696 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3326,Z7498,Z3326,Z3326⟩⟩,⟨⟨(R Z1039 u68 68),Z5055,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1811,Z5861,Z1811,Z1811⟩,⟨(R u113 Z2550 113),(R (R Z6996 u54 54) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3555,(R Z7597 u101 101),Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38908 ok38908)
