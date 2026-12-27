import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s18748 : Store4 := (node (node (node (node (node (node (lf 40133852274697) (lf 1157560359734657128) (lf 40133852274697) (lf 40133852274697)) (node (lf 13826064583) (lf 1125984577425588250) (lf 13826064583) (lf 13826064583)) (lf 132507192090799) (lf 3506553)) (node (node (lf 120958896832669) (lf 1126010965704917000) (lf 120958896832669) (lf 120958896832669)) (node (lf 5436416017) (lf 1108019656671526954) (lf 5436416017) (lf 5436416017)) (lf 66528440295481) (lf 9372080991117006307372)) (node (node (lf 61027123585067) (lf 693632409685622798) (lf 61027123585067) (lf 61027123585067)) (node (lf 16711885015) (lf 9224471024023693590598) (lf 16711885015) (lf 16711885015)) (lf 2105585) (lf 9298140914424935563348)) (node (node (lf 67623924949019) (lf 891803990382395412) (lf 67623924949019) (lf 67623924949019)) (lf 1810649) (lf 3211591) (lf 141298384650278))) (node (node (node (lf 1216014783430770703) (lf 127550328242184) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1044953874766045382) (lf 9224416956638909235226) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 1153054011328954544) (lf 9297933711458680799248)) (node (node (lf 12148121769) (lf 3355607052) (lf 12148121769) (lf 12148121769)) (node (lf 6107603027) (lf 1107994367903711282) (lf 6107603027) (lf 6107603027)) (lf 68727732068411) (lf 8043618185729653817398)) (node (node (lf 7583703087) (lf 747675606824828942) (lf 7583703087) (lf 7583703087)) (lf 104576584825608357357961242) (lf 3244301) (lf 84664610144264)) (node (node (lf 16980091067) (lf 4563812372) (lf 16980091067) (lf 16980091067)) (lf 66528037642313) (lf 3375445) (lf 141303619682346))) (node (node (node (lf 679963) (lf 135247849226248) (lf 679963) (lf 679963)) (node (lf 5167996997) (lf 7748524314949199642662) (lf 5167996997) (lf 5167996997)) (lf 68727597867061) (lf 9150503887250951602216)) (node (node (lf 100617059377319) (lf 91264028819468) (lf 100617059377319) (lf 100617059377319)) (node (lf 102762089264516544363790356) (lf 1108016358136594482) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2072701) (lf 9150666026733141884986)) (node (node (lf 7718002739) (lf 945833992576860174) (lf 7718002739) (lf 7718002739)) (lf 6241820749) (lf 3522847) (lf 141300532297740)) (node (node (lf 12819226783) (lf 137447141310484) (lf 12819226783) (lf 12819226783)) (lf 909419) (lf 3195235) (lf 108856349327393))) (node (node (node (lf 118759605141657) (lf 111055640870920) (lf 118759605141657) (lf 118759605141657)) (node (lf 52232104534031) (lf 134148203773994) (lf 52232104534031) (lf 52232104534031)) (lf 69827109511255) (lf 9298059827641410191404)) (node (node (lf 32438747504683) (lf 108856349327372) (lf 32438747504683) (lf 32438747504683)) (node (lf 14564384979) (lf 1099005860212703300) (lf 14564384979) (lf 14564384979)) (lf 69826975227999) (lf 9298086866831360507980)) (node (node (lf 8120639529) (lf 9224480000436622770190) (lf 8120639529) (lf 8120639529)) (lf 6375989279) (lf 3473723) (lf 108862456250388)) (node (node (lf 2105521) (lf 1098993765584617492) (lf 2105521) (lf 2105521)) (lf 7583932461) (lf 3375473) (lf 1157555959406379078)))) (node (node (node (node (lf 1188989886728962057) (lf 1157562559160598638) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 44535120453701) (lf 945840589646479386) (lf 44535120453701) (lf 44535120453701)) (lf 1144046262788374734) (lf 3277179)) (node (node (lf 86441664369572614550798350) (lf 1108000964973576200) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16174948559) (lf 111055641018418) (lf 16174948559) (lf 16174948559)) (lf 113643749955257345633878072) (lf 9150512897748741242926)) (node (node (lf 97318524477583) (lf 78069889138702) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564368537) (lf 9224317903835385970762) (lf 14564368537) (lf 14564368537)) (lf 3350935) (lf 9298276023513268551766)) (node (node (lf 137451705696443) (lf 1071947978161569812) (lf 137451705696443) (lf 137451705696443)) (lf 2105561) (lf 3342663) (lf 1157540564095877158))) (node (node (node (lf 113261375783055) (lf 78069889089544) (lf 113261375783055) (lf 113261375783055)) (node (lf 12175328519692063703115) (lf 91264028917798) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 7852679219) (lf 8855419025868775440412)) (node (node (lf 15369412777) (lf 115454224007180) (lf 15369412777) (lf 15369412777)) (node (lf 12470512453668972429395) (lf 1098989367538040882) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 114248139091603013227069530) (lf 9298140897932261146678)) (node (node (lf 11879702697) (lf 1071934784022069262) (lf 11879702697) (lf 11879702697)) (lf 138003676356819) (lf 3211535) (lf 141300800765960)) (node (node (lf 16980091053) (lf 127550328553492) (lf 16980091053) (lf 16980091053)) (lf 1621361844068098120) (lf 3539285) (lf 141300532297778))) (node (node (node (lf 3557007381) (lf 891797393312530440) (lf 3557007381) (lf 3557007381)) (node (lf 5436448837) (lf 9224480013630762303526) (lf 5436448837) (lf 5436448837)) (lf 13724936103172250681396) (lf 8855392010868080934952)) (node (node (lf 1384489) (lf 3355787276) (lf 1384489) (lf 1384489)) (node (lf 1098999269854716114) (lf 1126035154961088562) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 8389566525) (lf 9298077857433082495048)) (node (node (lf 16443220149) (lf 1107963581578117134) (lf 16443220149) (lf 16443220149)) (lf 8389369885) (lf 3522857) (lf 134148203487244)) (node (node (lf 1564861) (lf 1071965570347876372) (lf 1564861) (lf 1564861)) (lf 8255299691) (lf 3342691) (lf 115454224400417))) (node (node (node (lf 102815008792731) (lf 134148203626504) (lf 102815008792731) (lf 102815008792731)) (node (lf 100949364644900102929432590) (lf 1126008766681628714) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13798732086666477846582) (lf 9150503889449974857772)) (node (node (lf 1342130966965370923) (lf 134148203773964) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 135804116164807) (lf 1126034055449444420) (lf 135804116164807) (lf 135804116164807)) (lf 115457138711701987074490430) (lf 9298122895628379537484)) (node (node (lf 12416639145) (lf 84666958954516) (lf 12416639145) (lf 12416639145)) (lf 14967070879) (lf 3375425) (lf 141301337702420)) (node (node (lf 1459212463857270853) (lf 1108019656671526932) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1639371844128178220) (lf 3482023) (lf 1157552661139882058)))) (node (node (node (node (lf 1206988891270283277) (lf 1342275592) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 57729259986953) (lf 1107970178647736346) (lf 57729259986953) (lf 57729259986953)) (lf 1144045712696787118) (lf 3416479)) (node (node (lf 8191210140627843104910) (lf 78066667864076) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16174948553) (lf 134148203774002) (lf 16174948553) (lf 16174948553)) (lf 9445854497302812360888) (lf 9372062977818008420398)) (node (node (lf 131403384938639) (lf 1044913185855012878) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794139) (lf 8781695129655400267858) (lf 1794139) (lf 1794139)) (lf 3514795) (lf 9298276037806919712880)) (node (node (lf 4094124061) (lf 3355787284) (lf 4094124061) (lf 4094124061)) (lf 942187) (lf 3244363) (lf 10804936746))) (node (node (node (lf 26939175837705) (lf 2818736136) (lf 26939175837705) (lf 26939175837705)) (node (lf 120410416455883) (lf 1071947978161668134) (lf 120410416455883) (lf 120410416455883)) (lf 8255332435) (lf 8855419026968287068190)) (node (node (lf 1876149) (lf 137447140917260) (lf 1876149) (lf 1876149)) (node (lf 14631469267) (lf 1071972167417741362) (lf 14631469267) (lf 14631469267)) (lf 139105067163867) (lf 8855337977568157040698)) (node (node (lf 16174686381) (lf 909805195020877838) (lf 16174686381) (lf 16174686381)) (lf 138003407855771) (lf 3522833) (lf 141303753916424)) (node (node (lf 8523341883) (lf 137447141163028) (lf 8523341883) (lf 8523341883)) (lf 136904835899561) (lf 3318163) (lf 115459526115378))) (node (node (node (lf 14429905055) (lf 3355787272) (lf 14429905055) (lf 14429905055)) (node (lf 14765654221) (lf 115454224252970) (lf 14765654221) (lf 14765654221)) (lf 136905641074869) (lf 9298239969427482083368)) (node (node (lf 10920940892388331929608) (lf 108856349179916) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 134155184308437) (lf 1071965570347876420) (lf 134155184308437) (lf 134155184308437)) (lf 1153060609606975676) (lf 9150539933640156676168)) (node (node (lf 65424767508519) (lf 8560235084195285319694) (lf 65424767508519) (lf 65424767508519)) (lf 14832853149) (lf 3309867) (lf 1157560353694859278)) (node (node (lf 1548473) (lf 945866977925742612) (lf 1548473) (lf 1548473)) (lf 8255266859) (lf 3178861) (lf 141302814277700))) (node (node (node (lf 119859250954395) (lf 115454224400392) (lf 119859250954395) (lf 119859250954395)) (node (lf 131405532717199) (lf 1107996566926999594) (lf 131405532717199) (lf 131405532717199)) (lf 140204310192311) (lf 8855401020266358947884)) (node (node (lf 4094009387) (lf 1098987168514752524) (lf 4094009387) (lf 4094009387)) (node (lf 9076798002144061571270) (lf 9076707920249398837318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105473) (lf 9298239989218691383372)) (node (node (lf 16711622825) (lf 1044919782924828692) (lf 16711622825) (lf 16711622825)) (lf 17114587343) (lf 3522881) (lf 141297579278362)) (node (node (lf 1630279) (lf 747682205102555162) (lf 1630279) (lf 1630279)) (lf 69826572574799) (lf 3277173) (lf 1157562556744679498)))) (node (node (node (node (lf 43433863553039) (lf 4563501064) (lf 43433863553039) (lf 43433863553039)) (node (lf 128107132035271) (lf 1125984577425801242) (lf 128107132035271) (lf 128107132035271)) (lf 7584161841) (lf 3359103)) (node (node (lf 1319071) (lf 1098956382188716044) (lf 1319071) (lf 1319071)) (node (lf 50033618231379) (lf 945864778902454322) (lf 50033618231379) (lf 50033618231379)) (lf 2056315) (lf 9298140896832749518900)) (node (node (lf 1071961176731410574) (lf 1125977980355641358) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 67626072694859) (lf 9076897078030818508882) (lf 67626072694859) (lf 67626072694859)) (lf 3211529) (lf 141300800765985)) (node (node (lf 8389107741) (lf 115454224187412) (lf 8389107741) (lf 8389107741)) (lf 16443580645) (lf 3457359) (lf 141300800765994))) (node (node (node (lf 221205) (lf 111055640625160) (lf 221205) (lf 221205)) (node (lf 128657491853515) (lf 891803990382641190) (lf 128657491853515) (lf 128657491853515)) (lf 68727597867123) (lf 7822320299542938452008)) (node (node (lf 1324087980348211239) (lf 891797393312530444) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 46734814781461) (lf 1071984262045827122) (lf 46734814781461) (lf 46734814781461)) (lf 1144052860663447738) (lf 9298077849736501100602)) (node (node (lf 3691421747) (lf 1098956382189010958) (lf 3691421747) (lf 3691421747)) (lf 9224371956933029675162) (lf 3490077) (lf 17247322124)) (node (node (lf 12819325111) (lf 127550328700948) (lf 12819325111) (lf 12819325111)) (lf 1080992018976014504) (lf 3490145) (lf 141303216980018))) (node (node (node (lf 14362787998) (lf 130849266024456) (lf 14362787998) (lf 14362787998)) (node (lf 52232104534087) (lf 135247849472042) (lf 52232104534087) (lf 52232104534087)) (lf 1117027413064843444) (lf 9297942734051098345516)) (node (node (lf 128104984289447) (lf 130849266089996) (lf 128104984289447) (lf 128104984289447)) (node (lf 65427317907539) (lf 1044950569250865220) (lf 65427317907539) (lf 65427317907539)) (lf 69827243729007) (lf 9372026963314640552008)) (node (node (lf 12416639143) (lf 8781695092272004923406) (lf 12416639143) (lf 12416639143)) (lf 16980353181) (lf 3359031) (lf 17247322132)) (node (node (lf 1515697) (lf 1107996566926999572) (lf 1515697) (lf 1515697)) (lf 16846250187) (lf 3211631) (lf 141304022384708))) (node (node (node (lf 85837127663781805736280084) (lf 1126008766681628680) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8781650092566125297806) (lf 1126015363751493674) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139654554370230) (lf 9150666019036560490540)) (node (node (lf 26941189349415) (lf 1108000964973576204) (lf 26941189349415) (lf 26941189349415)) (node (lf 8120901705) (lf 9002956972751445442630) (lf 8120901705) (lf 8120901705)) (lf 1056881) (lf 9150666037728258162766)) (node (node (lf 34638576115755) (lf 1125984577425457172) (lf 34638576115755) (lf 34638576115755)) (lf 1827037) (lf 3227973) (lf 1157540563290570778)) (node (node (lf 179226167279687) (lf 1044919782924959770) (lf 179226167279687) (lf 179226167279687)) (lf 13503584177088541573198) (lf 3408249) (lf 1157560358258262098))))) (node (node (node (node (node (lf 40134926016521) (lf 1157562558757945448) (lf 40134926016521) (lf 40134926016521)) (node (lf 14362935495) (lf 84666959151130) (lf 14362935495) (lf 14362935495)) (lf 132507191861423) (lf 3187075)) (node (node (lf 1302559) (lf 1044950569250865160) (lf 1302559) (lf 1302559)) (node (lf 7583965201) (lf 1126034055449444394) (lf 7583965201) (lf 7583965201)) (lf 113643749955258445950943320) (lf 8043618181331607306286)) (node (node (lf 61026049810447) (lf 747675606019375118) (lf 61026049810447) (lf 61026049810447)) (node (lf 14564384921) (lf 9224480031222948347974) (lf 14564384921) (lf 14564384921)) (lf 3219847) (lf 9150666041026793046100)) (node (node (lf 67623924883483) (lf 909818389160312852) (lf 67623924883483) (lf 67623924883483)) (lf 1810641) (lf 3227975) (lf 91270270189606))) (node (node (node (lf 113811198828687) (lf 134148203315208) (lf 113811198828687) (lf 113811198828687)) (node (lf 127557846040777) (lf 9224470999834437779482) (lf 127557846040777) (lf 127557846040777)) (lf 7986913395) (lf 9372026932528314974224)) (node (node (lf 1417385) (lf 4563566604) (lf 1417385) (lf 1417385)) (node (lf 7718215763) (lf 1126008766681628722) (lf 7718215763) (lf 7718215763)) (lf 69827243696219) (lf 9297996782744185028662)) (node (node (lf 3288703017) (lf 747675608032788494) (lf 3288703017) (lf 3288703017)) (lf 121510733439179) (lf 3293453) (lf 17247322120)) (node (node (lf 12685058205) (lf 108856349179924) (lf 12685058205) (lf 12685058205)) (lf 66528037642281) (lf 3391829) (lf 141303753916458))) (node (node (node (lf 679987) (lf 137447140917256) (lf 679987) (lf 679987)) (node (lf 42336231399437) (lf 8781541983078813581350) (lf 42336231399437) (lf 42336231399437)) (lf 66528305913909) (lf 9298077839840896450600)) (node (node (lf 11678318759) (lf 945847186716147724) (lf 11678318759) (lf 11678318759)) (node (lf 102762974726248130400632852) (lf 1126030756914511922) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389615733) (lf 9298239979323086733370)) (node (node (lf 1482805) (lf 1044913185855406094) (lf 1482805) (lf 1482805)) (lf 8389369941) (lf 3162407) (lf 115459526115340)) (node (node (lf 17114325151) (lf 909835981346619412) (lf 17114325151) (lf 17114325151)) (lf 1007723) (lf 3228003) (lf 108860308766788))) (node (node (node (lf 1269787) (lf 115454224252936) (lf 1269787) (lf 1269787)) (node (lf 61028197556239) (lf 137447141310506) (lf 61028197556239) (lf 61028197556239)) (lf 69827109511223) (lf 7822338316140471222316)) (node (node (lf 10994736881380318609451) (lf 115454224400396) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 14564384967) (lf 1108013059601662020) (lf 14564384967) (lf 14564384967)) (lf 69826975227967) (lf 8855392030659290234956)) (node (node (lf 8120639513) (lf 747682203089190932) (lf 8120639513) (lf 8120639513)) (lf 14967070935) (lf 3506491) (lf 111061479538708)) (node (node (lf 2105505) (lf 1108000964973576212) (lf 2105505) (lf 2105505)) (lf 8389238829) (lf 3408241) (lf 1157560357452955718)))) (node (node (node (node (lf 24740957921293) (lf 1157560360539963508) (lf 24740957921293) (lf 24740957921293)) (node (lf 48933166964805) (lf 1044919782925025306) (lf 48933166964805) (lf 48933166964805)) (lf 1144046262788374702) (lf 3309947)) (node (node (lf 10671579279) (lf 1126015363751493640) (lf 10671579279) (lf 10671579279)) (node (lf 14027448465) (lf 115454224400434) (lf 14027448465) (lf 14027448465)) (lf 136905775554793) (lf 9298086850338686091310)) (node (node (lf 131403519221927) (lf 891790796242714638) (lf 131403519221927) (lf 131403519221927)) (node (lf 16711885001) (lf 8781695125257353756746) (lf 16711885001) (lf 16711885001)) (lf 3416479) (lf 9150666044325327929434)) (node (node (lf 1126004373065261210) (lf 1098969576328445972) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 2105553) (lf 3457353) (lf 1071947978161569825))) (node (node (node (lf 113261375897743) (lf 945833992576417800) (lf 113261375897743) (lf 113261375897743)) (node (lf 1486246156383649867) (lf 891803990382493734) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 8255365235) (lf 9298239962830412316700)) (node (node (lf 1876137) (lf 127550328307724) (lf 1876137) (lf 1876137)) (node (lf 120410953392339) (lf 1107996566926999602) (lf 120410953392339) (lf 120410953392339)) (lf 114248139091603013227069498) (lf 9372026953419035902006)) (node (node (lf 11879702673) (lf 1125977980355821582) (lf 11879702673) (lf 11879702673)) (lf 122610245066907) (lf 3244303) (lf 141301337702408)) (node (node (lf 16980091037) (lf 130849266090004) (lf 16980091037) (lf 16980091037)) (lf 1621361844068098088) (lf 3359067) (lf 111055640870945))) (node (node (node (lf 5704491029) (lf 1044919782924828680) (lf 5704491029) (lf 5704491029)) (node (lf 5167947789) (lf 4563812394) (lf 5167947789) (lf 5167947789)) (lf 13724918087124272185396) (lf 9150539916047970631720)) (node (node (lf 31338833174537) (lf 111055640805388) (lf 31338833174537) (lf 31338833174537)) (node (lf 120960776315090) (lf 909835981346619460) (lf 120960776315090) (lf 120960776315090)) (lf 114852675792889672658288700) (lf 8855365006862502707272)) (node (node (lf 134153036562613) (lf 8560181040999756775438) (lf 134153036562613) (lf 134153036562613)) (lf 14832853205) (lf 3162411) (lf 141303753916428)) (node (node (lf 1564849) (lf 1098987168514752532) (lf 1564849) (lf 1564849)) (lf 7449960523) (lf 3178857) (lf 115457378631748))) (node (node (node (lf 120409073885339) (lf 135247849472008) (lf 120409073885339) (lf 120409073885339)) (node (lf 114912858300559) (lf 945866977925742634) (lf 114912858300559) (lf 114912858300559)) (lf 13798705064518622036022) (lf 9298077842039919706156)) (node (node (lf 1417261) (lf 909835981346619404) (lf 1417261) (lf 1417261)) (node (lf 14430134471) (lf 1126035154961088580) (lf 14430134471) (lf 14430134471)) (lf 140204578889967) (lf 8855419052257054507084)) (node (node (lf 12416639129) (lf 891797393312530452) (lf 12416639129) (lf 12416639129)) (lf 14967038159) (lf 3408193) (lf 141303216979988)) (node (node (lf 178125984563269) (lf 1126034055449444372) (lf 178125984563269) (lf 178125984563269)) (lf 1639378441197944876) (lf 3506545) (lf 1157555959674814538)))) (node (node (node (node (lf 1207006484530069517) (lf 91262015340552) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 57729259970569) (lf 1125984577425653786) (lf 57729259970569) (lf 57729259970569)) (lf 1974385) (lf 3441021)) (node (node (lf 270367) (lf 78068681129996) (lf 270367) (lf 270367)) (node (lf 14027399313) (lf 135247849619506) (lf 14027399313) (lf 14027399313)) (lf 9445854497302812229816) (lf 7527172400960118521908)) (node (node (lf 855780697969049742) (lf 1071934784021889038) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 51133398278219) (lf 9224416987425234813010) (lf 51133398278219) (lf 51133398278219)) (lf 3547567) (lf 9372063014101892137072)) (node (node (lf 8389107771) (lf 4563746836) (lf 8389107771) (lf 8389107771)) (lf 23757471850) (lf 3260747) (lf 17247387690))) (node (node (node (lf 82209907429036952849072136) (lf 3355607048) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 129206509478091) (lf 1098969576328544294) (lf 129206509478091) (lf 129206509478091)) (lf 8255332403) (lf 9298239963929923944478)) (node (node (lf 125356406571176) (lf 84665214124044) (lf 125356406571176) (lf 125356406571176)) (node (lf 14631485651) (lf 1098993765584617522) (lf 14631485651) (lf 14631485651)) (lf 140204578791643) (lf 9298059835337991585850)) (node (node (lf 11879653521) (lf 945833992576712718) (lf 11879653521) (lf 11879653521)) (lf 138003407790235) (lf 3408153) (lf 141304022384648)) (node (node (lf 4228309023) (lf 108856349327380) (lf 4228309023) (lf 4228309023)) (lf 136904835670185) (lf 3375457) (lf 141301337702450))) (node (node (node (lf 12215107736) (lf 111055640805384) (lf 12215107736) (lf 12215107736)) (node (lf 1695823) (lf 127550328553514) (lf 1695823) (lf 1695823)) (lf 1135043461982748884) (lf 9372026945722454507560)) (node (node (lf 11879653543) (lf 111055640870924) (lf 11879653543) (lf 11879653543)) (node (lf 1761367) (lf 1098987168514752580) (lf 1761367) (lf 1761367)) (lf 1153060609606779068) (lf 9298113886230101524552)) (node (node (lf 65424633258023) (lf 9002956941965119864846) (lf 65424633258023) (lf 65424633258023)) (lf 14832804045) (lf 3326251) (lf 88521021014036)) (node (node (lf 1548465) (lf 1044946171204288532) (lf 1548465) (lf 1548465)) (lf 7181262891) (lf 3244397) (lf 141303216980036))) (node (node (node (lf 119859250970779) (lf 909835981346619400) (lf 119859250970779) (lf 119859250970779)) (node (lf 131405532684431) (lf 1126010965704917034) (lf 131405532684431) (lf 131405532684431)) (lf 139654621749462) (lf 9371909854331165917228)) (node (node (lf 3020251149) (lf 1107994367903711244) (lf 3020251149) (lf 3020251149)) (node (lf 8120901719) (lf 9224281872839343685702) (lf 8120901719) (lf 8120901719)) (lf 1056895) (lf 9372026965513663807564)) (node (node (lf 16711622809) (lf 1071941381091704852) (lf 16711622809) (lf 16711622809)) (lf 17114587295) (lf 3547567) (lf 88521021210650)) (node (node (lf 1468220762757857351) (lf 84665751126042) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 69826572574767) (lf 3211639) (lf 1157552661676752978)))) (node (node (node (node (lf 1215997190170869775) (lf 108856348868616) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 128107668906183) (lf 8560181047596826542106) (lf 128107668906183) (lf 128107668906183)) (lf 111225898279995991730552880) (lf 3383707)) (node (node (lf 1319069) (lf 84664140333068) (lf 1319069) (lf 1319069)) (node (lf 63227757764691) (lf 1044943972181000242) (lf 63227757764691) (lf 63227757764691)) (lf 69827377979507) (lf 9150666023434607001652)) (node (node (lf 8781505959783715618958) (lf 693632411296284686) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 50033349713947) (lf 9224471030620763357266) (lf 50033349713947) (lf 50033349713947)) (lf 3293449) (lf 141303619682337)) (node (node (lf 12685107381) (lf 130849266024468) (lf 12685107381) (lf 12685107381)) (lf 1908965) (lf 3490127) (lf 141301337702442))) (node (node (node (lf 417813) (lf 115454224007176) (lf 417813) (lf 417813)) (node (lf 128657491869899) (lf 945847186716393510) (lf 128657491869899) (lf 128657491869899)) (lf 68727329415253) (lf 8043681228427855724584)) (node (node (lf 161631296618535) (lf 1044919782924828684) (lf 161631296618535) (lf 161631296618535)) (node (lf 64327135158293) (lf 1099005860212703282) (lf 64327135158293) (lf 64327135158293)) (lf 1144052860663316666) (lf 8855392020763685584954)) (node (node (lf 3959857203) (lf 1107963581577969678) (lf 3959857203) (lf 3959857203)) (lf 9224371956933029609626) (lf 3522845) (lf 4563673100)) (node (node (lf 12819292335) (lf 130849266237460) (lf 12819292335) (lf 12819292335)) (lf 1117020815994978472) (lf 3514795) (lf 141303619682354))) (node (node (node (lf 1253401) (lf 137447141097480) (lf 1253401) (lf 1253401)) (node (lf 61028197556295) (lf 137447141163050) (lf 61028197556295) (lf 61028197556295)) (lf 1135041811574325428) (lf 8855274919476792344620)) (node (node (lf 128105521160359) (lf 134148203626508) (lf 128105521160359) (lf 128105521160359)) (node (lf 65426781003847) (lf 1071972167417741380) (lf 65426781003847) (lf 65426781003847)) (lf 69827243728991) (lf 9298276015816687157320)) (node (node (lf 12819292327) (lf 9003056021156922195982) (lf 12819292327) (lf 12819292327)) (lf 6376087631) (lf 3309881) (lf 10804936724)) (node (node (lf 1515681) (lf 1126010965704917012) (lf 1515681) (lf 1515681)) (lf 137454927306954) (lf 3244399) (lf 1157536168196784198))) (node (node (node (lf 85837127663781805736280076) (lf 945866977925742600) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5436465225) (lf 1108013059601661994) (lf 5436465225) (lf 5436465225)) (lf 2039929) (lf 9298239971626505338924)) (node (node (lf 61026184060971) (lf 1071984262045827084) (lf 61026184060971) (lf 61026184060971)) (node (lf 8120901657) (lf 9224317901636362715206) (lf 8120901657) (lf 8120901657)) (lf 2105599) (lf 9298239990318203011150)) (node (node (lf 67624193450035) (lf 91262283989012) (lf 67624193450035) (lf 67624193450035)) (lf 1827033) (lf 3293509) (lf 1157562553523453978)) (node (node (lf 179226167328839) (lf 1071941381091835930) (lf 179226167328839) (lf 179226167328839)) (lf 13503584177088541573166) (lf 3424633) (lf 1157562557281550418))))) (node (node (node (node (node (lf 40134926082057) (lf 1157559260625666158) (lf 40134926082057) (lf 40134926082057)) (node (lf 14362984647) (lf 891797393312727066) (lf 14362984647) (lf 14362984647)) (lf 140203773485263) (lf 3219847)) (node (node (lf 52228882915343) (lf 1071972167417741320) (lf 52228882915343) (lf 52228882915343)) (node (lf 14027448525) (lf 1126035154961088554) (lf 14027448525) (lf 14027448525)) (lf 113643749955258445950812216) (lf 8043699246124900122670)) (node (node (lf 61026049777679) (lf 78068144308238) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564368585) (lf 9002956974950468698186) (lf 14564368585) (lf 14564368585)) (lf 3252619) (lf 9298239993616737894484)) (node (node (lf 94905178124558541550665754) (lf 945847186716147732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 2105565) (lf 3260743) (lf 141298384797734))) (node (node (node (lf 95668115996815) (lf 78066667864072) (lf 95668115996815) (lf 95668115996815)) (node (lf 1663051) (lf 9224480007033692536858) (lf 1663051) (lf 1663051)) (lf 8255348851) (lf 9372026936926361485336)) (node (node (lf 15369347241) (lf 108856348934156) (lf 15369347241) (lf 15369347241)) (node (lf 63228026216531) (lf 945866977925742642) (lf 63228026216531) (lf 63228026216531)) (lf 69827243499579) (lf 9298077847537477845046)) (node (node (lf 7583703057) (lf 78068681359374) (lf 7583703057) (lf 7583703057)) (lf 138003542139091) (lf 3326221) (lf 17247535112)) (node (node (lf 16980091061) (lf 111055640870932) (lf 16980091061) (lf 16980091061)) (lf 62129453998121) (lf 3424597) (lf 141304022384682))) (node (node (node (lf 1946361877) (lf 84665214124040) (lf 1946361877) (lf 1946361877)) (node (lf 6241755211) (lf 9076689888258703278118) (lf 6241755211) (lf 6241755211)) (lf 68727329169461) (lf 8855364989270316662824)) (node (node (lf 12215189671) (lf 1071947978161569804) (lf 12215189671) (lf 12215189671)) (node (lf 134704738771155) (lf 1108019656671526962) (lf 134704738771155) (lf 134704738771155)) (lf 8389615709) (lf 8855355999663247949896)) (node (node (lf 64324987412501) (lf 1071934784022282254) (lf 64324987412501) (lf 64324987412501)) (lf 6241820701) (lf 3211559) (lf 141301337702412)) (node (node (lf 516153) (lf 945864778902454292) (lf 516153) (lf 516153)) (lf 876619) (lf 3260771) (lf 141300532297796))) (node (node (node (lf 3959660571) (lf 127550328553480) (lf 3959660571) (lf 3959660571)) (node (lf 61029271330887) (lf 909835981346619434) (lf 61029271330887) (lf 61029271330887)) (lf 69826975031351) (lf 7896125292435443646508)) (node (node (lf 1342130966160048171) (lf 127550328700940) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 16577667287) (lf 1126027458379579460) (lf 16577667287) (lf 16577667287)) (lf 115457138711704186634616894) (lf 9298113888429124780108)) (node (node (lf 94300641405253634983526424) (lf 84665214124052) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 14967070927) (lf 3522875) (lf 141300800765972)) (node (node (lf 9445588753034933305504) (lf 1126015363751493652) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1639378441600843852) (lf 3441009) (lf 1157562556476244038)))) (node (node (node (node (lf 42333143965709) (lf 1157562559563251828) (lf 42333143965709) (lf 42333143965709)) (node (lf 57729259987013) (lf 1071941381091901466) (lf 57729259987013) (lf 57729259987013)) (lf 1080995317913600174) (lf 3375485)) (node (node (lf 12819095707) (lf 1108013059601661960) (lf 12819095707) (lf 12819095707)) (node (lf 14027432137) (lf 127550328700978) (lf 14027432137) (lf 14027432137)) (lf 136905775554777) (lf 9150666020136072118318)) (node (node (lf 105015105872015) (lf 909805195020632078) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564270233) (lf 9224471026222716846154) (lf 14564270233) (lf 14564270233)) (lf 3449251) (lf 9298239996915272777818)) (node (node (lf 137451571470490) (lf 1107976775717404692) (lf 137451571470490) (lf 137451571470490)) (lf 1712289) (lf 3162443) (lf 1157560355305472038))) (node (node (node (lf 1187857) (lf 84664140333064) (lf 1187857) (lf 1187857)) (node (lf 1486246157188956235) (lf 909818389160411174) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 7986896979) (lf 9372026939125384740892)) (node (node (lf 15369412781) (lf 130849265844236) (lf 15369412781) (lf 15369412781)) (node (lf 119861130461395) (lf 1126010965704917042) (lf 119861130461395) (lf 119861130461395)) (lf 114248065300118170422165562) (lf 9372080996614564446262)) (node (node (lf 16174686383) (lf 78069889384462) (lf 16174686383) (lf 16174686383)) (lf 138003407855819) (lf 3326223) (lf 141302814277640)) (node (node (lf 9298010295745849426076) (lf 134148203626516) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1621357445551554600) (lf 3473755) (lf 111059332055090))) (node (node (node (lf 29139004497941) (lf 1125984577425457160) (lf 29139004497941) (lf 29139004497941)) (node (lf 120960239378634) (lf 108856349179946) (lf 120960239378634) (lf 120960239378634)) (lf 13724936101522781667380) (lf 8855419032465845207080)) (node (node (lf 57727112241161) (lf 137447141097484) (lf 57727112241161) (lf 57727112241161)) (node (lf 134154915848402) (lf 945864778902454340) (lf 134154915848402) (lf 134154915848402)) (lf 139105067245757) (lf 9150512912042392404040)) (node (node (lf 1499191) (lf 8560199055398266290190) (lf 1499191) (lf 1499191)) (lf 14832853197) (lf 3195179) (lf 141304022384652)) (node (node (lf 1564833) (lf 1107994367903711252) (lf 1564833) (lf 1564833)) (lf 7449960491) (lf 3211625) (lf 141301337702468))) (node (node (node (lf 102265185861787) (lf 137447141163016) (lf 102265185861787) (lf 102265185861787)) (node (lf 131405532717255) (lf 1044946171204288554) (lf 131405532717255) (lf 131405532717255)) (lf 13798732086116386258998) (lf 9371864818334892130348)) (node (node (lf 3288703019) (lf 945864778902454284) (lf 3288703019) (lf 3288703019)) (node (lf 16577650899) (lf 8560199086184591867974) (lf 16577650899) (lf 16577650899)) (lf 9445881521099733975230) (lf 9298140910026889052236)) (node (node (lf 16711622839) (lf 909811792090447892) (lf 16711622839) (lf 16711622839)) (lf 17114587351) (lf 3473729) (lf 141303753916436)) (node (node (lf 178126521434181) (lf 1126035154961088532) (lf 178126521434181) (lf 178126521434181)) (lf 1957999) (lf 3539313) (lf 1157559258209747018)))) (node (node (node (node (lf 1207006484530167821) (lf 2818670600) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 57729796874249) (lf 891797393312874522) (lf 57729796874249) (lf 57729796874249)) (lf 7584211049) (lf 3506557)) (node (node (lf 270365) (lf 78069889089548) (lf 270365) (lf 270365)) (node (lf 16174948497) (lf 137447141310514) (lf 16174948497) (lf 16174948497)) (lf 9445854497302006923448) (lf 9150503893848021368884)) (node (node (lf 1071961176731410598) (lf 1098956382188765198) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 67626206978123) (lf 9076870056433054236754) (lf 67626206978123) (lf 67626206978123)) (lf 3383707) (lf 9372081028500401651824)) (node (node (lf 4094009373) (lf 108856349114388) (lf 4094009373) (lf 4094009373)) (lf 1925349) (lf 3293515) (lf 17247535146))) (node (node (node (lf 96767761850510) (lf 4563566600) (lf 96767761850510) (lf 96767761850510)) (node (lf 119860593524939) (lf 1107976775717503014) (lf 119860593524939) (lf 119860593524939)) (lf 7718199347) (lf 7527172394363048755240)) (node (node (lf 1368103) (lf 84665750994956) (lf 1368103) (lf 1368103)) (node (lf 1744981) (lf 1108000964973576242) (lf 1744981) (lf 1744981)) (lf 138004481663163) (lf 8043699252721969889338)) (node (node (lf 16174686377) (lf 1044913185855258638) (lf 16174686377) (lf 16174686377)) (lf 9224371956933029675210) (lf 3375389) (lf 17247141900)) (node (node (lf 8523341871) (lf 111055641018388) (lf 8523341871) (lf 8523341871)) (lf 1117024664621449416) (lf 3408225) (lf 127550328553505))) (node (node (node (lf 14362591384) (lf 115454224187400) (lf 14362591384) (lf 14362591384)) (node (lf 61028331806795) (lf 130849266090026) (lf 61028331806795) (lf 61028331806795)) (lf 1135043461982748852) (lf 9298275998224501112872)) (node (node (lf 12416524455) (lf 115454224252940) (lf 12416524455) (lf 12416524455)) (node (lf 65426915254355) (lf 1107994367903711300) (lf 65426915254355) (lf 65426915254355)) (lf 1153060609204125884) (lf 8855419050058031251528)) (node (node (lf 65425170161703) (lf 9076743918260092289038) (lf 65425170161703) (lf 65425170161703)) (lf 16980353237) (lf 3359023) (lf 141297579147284)) (node (node (lf 1548449) (lf 1071967769371164692) (lf 1548449) (lf 1548449)) (lf 16846282987) (lf 3309933) (lf 141303619682372))) (node (node (node (lf 15944730714125) (lf 945864778902454280) (lf 15944730714125) (lf 15944730714125)) (node (lf 8781650092566125297862) (lf 1071972167417741354) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139654621749430) (lf 9298140892434703007788)) (node (node (lf 12617908397) (lf 1126010965704917004) (lf 12617908397) (lf 12617908397)) (node (lf 5973385289) (lf 8560235114981610897478) (lf 5973385289) (lf 5973385289)) (lf 1056893) (lf 9298276018015710412876)) (node (node (lf 1531963) (lf 1098962979258581012) (lf 1531963) (lf 1531963)) (lf 778273) (lf 3178821) (lf 141297579343898)) (node (node (lf 1468220762757857351) (lf 84666959085594) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 62129856700463) (lf 3252619) (lf 1157555960211685458)))) (node (node (node (node (lf 1216014782356914191) (lf 111055640559624) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1044953874766045382) (lf 9224263834251578359834) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 1153054011731804336) (lf 3408255)) (node (node (lf 1319065) (lf 91262015406092) (lf 1319065) (lf 1319065)) (node (lf 5839167571) (lf 1071965570347876402) (lf 5839167571) (lf 5839167571)) (lf 69827377979483) (lf 9298239976024551850036)) (node (node (lf 1071961176664227982) (lf 693632412504244238) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 67626072694811) (lf 9224480037820018114642) (lf 67626072694811) (lf 67626072694811)) (lf 3326217) (lf 141304022384673)) (node (node (lf 12685107373) (lf 134148203560980) (lf 12685107373) (lf 12685107373)) (lf 2007269) (lf 3277139) (lf 141302814277674))) (node (node (node (lf 679957) (lf 127550328307720) (lf 679957) (lf 679957)) (node (lf 1679437) (lf 1044926379994939430) (lf 1679437) (lf 1679437)) (lf 68727329415221) (lf 9298059825442386935848)) (node (node (lf 161631833489447) (lf 1125984577425457164) (lf 161631833489447) (lf 161631833489447)) (node (lf 64327672045637) (lf 1126027458379579442) (lf 64327672045637) (lf 64327672045637)) (lf 1135045110511911098) (lf 8855401027962940342330)) (node (node (lf 3959873587) (lf 1125977980355887118) (lf 3959873587) (lf 3959873587)) (lf 6241869901) (lf 3359007) (lf 10805084172)) (node (node (lf 12819292319) (lf 134148203773972) (lf 12819292319) (lf 12819292319)) (lf 1117024664621220008) (lf 3539297) (lf 141303753916466))) (node (node (node (lf 10330573028833030774804) (lf 4563812360) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 43435743043599) (lf 108856349327402) (lf 43435743043599) (lf 43435743043599)) (lf 2023543) (lf 7527172396562072010796)) (node (node (lf 15637881001) (lf 135247849472012) (lf 15637881001) (lf 15637881001)) (node (lf 119311441748167) (lf 1098993765584617540) (lf 119311441748167) (lf 119311441748167)) (lf 69827243663455) (lf 8855365009061525962828)) (node (node (lf 16577388711) (lf 9076897040647423164430) (lf 16577388711) (lf 16577388711)) (lf 8523604059) (lf 3359035) (lf 17247387668)) (node (node (lf 2105529) (lf 1044950569250865172) (lf 2105529) (lf 2105529)) (lf 8389533773) (lf 3285391) (lf 1157540566243360838))) (node (node (node (lf 85837127663781805736230924) (lf 1044946171204288520) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7583965263) (lf 1126027458379579434) (lf 7583965263) (lf 7583965263)) (lf 66528440393833) (lf 9372026947921477763116)) (node (node (lf 25841409253391) (lf 1099005860212703244) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564384981) (lf 8781695123058330501190) (lf 14564384981) (lf 14564384981)) (lf 2105597) (lf 9372062995410194464846)) (node (node (lf 32439015923739) (lf 91262820859924) (lf 32439015923739) (lf 32439015923739)) (lf 2105567) (lf 3342661) (lf 91270269976614)) (node (node (lf 118211393167559) (lf 1098962979258712090) (lf 118211393167559) (lf 118211393167559)) (lf 13503521126143666798638) (lf 3449251) (lf 1157555961688080488))))) (node (node (node (node (node (lf 1188989886728896521) (lf 1157560360137310318) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1646665) (lf 909811792090644506) (lf 1646665) (lf 1646665)) (lf 131407411798191) (lf 3244411)) (node (node (lf 10551960982613844549658) (lf 1098993765584617480) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 14027448521) (lf 108856349327410) (lf 14027448521) (lf 14027448521)) (lf 113643749955258445145505848) (lf 9298077843139431333934)) (node (node (lf 91277957943850287122137102) (lf 78068681179150) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16711885013) (lf 9076743951245441122378) (lf 16711885013) (lf 16711885013)) (lf 3318163) (lf 9372026969911710318676)) (node (node (lf 104466222637210) (lf 1044926379994693652) (lf 104466222637210) (lf 104466222637210)) (lf 1777873) (lf 3293511) (lf 1157536166049300518))) (node (node (node (lf 113260302041231) (lf 78068681129992) (lf 113260302041231) (lf 113260302041231)) (node (lf 50033081294923) (lf 91262820892710) (lf 50033081294923) (lf 50033081294923)) (lf 7852679251) (lf 8855401011470265925660)) (node (node (lf 1482921) (lf 111055640625164) (lf 1482921) (lf 1482921)) (node (lf 6107619411) (lf 1071967769371164722) (lf 6107619411) (lf 6107619411)) (lf 67627683373115) (lf 9371864823832450269238)) (node (node (lf 11879702701) (lf 1044913185855193102) (lf 11879702701) (lf 11879702701)) (lf 121510733439131) (lf 3162383) (lf 141300532297736)) (node (node (lf 12684992669) (lf 115454224252948) (lf 12684992669) (lf 12684992669)) (lf 66527500509225) (lf 3473749) (lf 17247535154))) (node (node (node (lf 5704458261) (lf 84665750994952) (lf 5704458261) (lf 5704458261)) (node (lf 5167996941) (lf 9002956955159259398182) (lf 5167996941) (lf 5167996941)) (lf 13724936103172250681428) (lf 9150512894450206359592)) (node (node (lf 12215238823) (lf 1098969576328445964) (lf 12215238823) (lf 12215238823)) (node (lf 134705007206611) (lf 1126034055449444402) (lf 134705007206611) (lf 134705007206611)) (lf 8389615677) (lf 9150503904843137646664)) (node (node (lf 16443187381) (lf 1098956382189158414) (lf 16443187381) (lf 16443187381)) (lf 8389369933) (lf 3326247) (lf 141303216979980)) (node (node (lf 96718788214909369626001440) (lf 1044943972181000212) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 876587) (lf 3309923) (lf 141300800766020))) (node (node (node (lf 3959676955) (lf 130849266089992) (lf 3959676955) (lf 3959676955)) (node (lf 61028197523471) (lf 1071965570347876394) (lf 61028197523471) (lf 61028197523471)) (lf 13798732086666477846614) (lf 8855355984270085161004)) (node (node (lf 1342130966965354539) (lf 130849266237452) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 14967038163) (lf 1108019656671526980) (lf 14967038163) (lf 14967038163)) (lf 115457138711704186097745982) (lf 8855401037858544992332)) (node (node (lf 12416639157) (lf 84665750994964) (lf 12416639157) (lf 12416639157)) (lf 17114587355) (lf 3350935) (lf 115459526115348)) (node (node (lf 46734412161093) (lf 1071984262045827092) (lf 46734412161093) (lf 46734412161093)) (lf 1639378441600843820) (lf 3457393) (lf 1157540566511796298)))) (node (node (node (node (lf 42334217805837) (lf 1157562559697469558) (lf 42334217805837) (lf 42334217805837)) (node (lf 40136939708425) (lf 1098962979258777626) (lf 40136939708425) (lf 40136939708425)) (lf 1144046262788145326) (lf 3391869)) (node (node (lf 14966579343) (lf 1126035154961088520) (lf 14966579343) (lf 14966579343)) (node (lf 16174948557) (lf 130849266237490) (lf 16174948557) (lf 16174948557)) (lf 136905775456473) (lf 9298239972726016966702)) (node (node (lf 131404458746023) (lf 945833992576466958) (lf 131404458746023) (lf 131404458746023)) (node (lf 16711884953) (lf 9224480033421971603530) (lf 16711884953) (lf 16711884953)) (lf 3482023) (lf 9298276025712291807322)) (node (node (lf 137451705688218) (lf 1125991174495322132) (lf 137451705688218) (lf 137451705688218)) (lf 9445732885817342951584) (lf 3195211) (lf 1157562554328760358))) (node (node (node (lf 9346855575561) (lf 91262015406088) (lf 9346855575561) (lf 9346855575561)) (node (lf 1486246157188972619) (lf 945847186716246054) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 7986896947) (lf 9298077834343338311710)) (node (node (lf 1876141) (lf 135247849226252) (lf 1876141) (lf 1876141)) (node (lf 14363033811) (lf 1044950569250865202) (lf 14363033811) (lf 14363033811)) (lf 114248139087094465260372026) (lf 7527172404258653405242)) (node (node (lf 11879686289) (lf 891790796242960398) (lf 11879686289) (lf 11879686289)) (lf 120410684874907) (lf 3490065) (lf 141303619682312)) (node (node (lf 4228341807) (lf 135247849472020) (lf 4228341807) (lf 4228341807)) (lf 1621361843598065704) (lf 3490139) (lf 141300800766002))) (node (node (node (lf 46731190542357) (lf 91262820859912) (lf 46731190542357) (lf 46731190542357)) (node (lf 120960239378634) (lf 111055640870954) (lf 120960239378634) (lf 120960239378634)) (lf 136905641205973) (lf 9150566937645734903848)) (node (node (lf 57728185999369) (lf 4563812364) (lf 57728185999369) (lf 57728185999369)) (node (lf 134155184283858) (lf 1044943972181000260) (lf 134155184283858) (lf 134155184283858)) (lf 1153060609606975708) (lf 8855392028460266979400)) (node (node (lf 65424767508531) (lf 9076707889463073259534) (lf 65424767508531) (lf 65424767508531)) (lf 16980353243) (lf 3244331) (lf 88520215658510)) (node (node (lf 2105535) (lf 1126008766681628692) (lf 2105535) (lf 2105535)) (lf 8255266891) (lf 3309929) (lf 127550328700961))) (node (node (node (lf 119857371906203) (lf 111055641018376) (lf 119857371906203) (lf 119857371906203)) (node (lf 122609439694991) (lf 1098989367538040874) (lf 122609439694991) (lf 122609439694991)) (lf 136905775308983) (lf 8043744281021662281772)) (node (node (lf 33538124898317) (lf 1044943972181000204) (lf 33538124898317) (lf 33538124898317)) (node (lf 16577650887) (lf 9002920943954426413126) (lf 16577650887) (lf 16577650887)) (lf 9445881521099197104318) (lf 9150666036628746534988)) (node (node (lf 12416622761) (lf 945840589646282772) (lf 12416622761) (lf 12416622761)) (lf 14967038111) (lf 3506497) (lf 141304022384660)) (node (node (lf 178126521466949) (lf 747682203894595610) (lf 178126521466949) (lf 178126521466949)) (lf 69826572574827) (lf 3178869) (lf 1157560357721391178)))) (node (node (node (node (lf 1171471) (lf 3355541512) (lf 1171471) (lf 1171471)) (node (lf 99135164195684672269221896) (lf 1071941381092048922) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7584211025) (lf 3539325)) (node (node (lf 270353) (lf 945833992576417804) (lf 270353) (lf 270353)) (node (lf 1728595) (lf 909835981346619442) (lf 1728595) (lf 1728595)) (lf 9445854496202495295672) (lf 8855364995867386429492)) (node (node (lf 1071953480082833550) (lf 1107963581577723918) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 52232909905995) (lf 9224444009022999085138) (lf 52232909905995) (lf 52232909905995)) (lf 3178761) (lf 17247535137)) (node (node (lf 8389107757) (lf 111055640805396) (lf 8389107757) (lf 8389107757)) (lf 1917156) (lf 3342667) (lf 141300532297770))) (node (node (node (lf 114361021759633) (lf 108856348934152) (lf 114361021759633) (lf 114361021759633)) (node (lf 128656686547147) (lf 1125991174495420454) (lf 128656686547147) (lf 128656686547147)) (lf 2007157) (lf 7600959370658021179432)) (node (node (lf 30239724216359) (lf 84666958954508) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327135158341) (lf 1126015363751493682) (lf 64327135158341) (lf 64327135158341)) (lf 1144052860663447770) (lf 9150503897146556252218)) (node (node (lf 16174686353) (lf 1071934784022134798) (lf 16174686353) (lf 16174686353)) (lf 8191345281055680184474) (lf 3391773) (lf 141297579147276)) (node (node (lf 8523341855) (lf 115454224400404) (lf 8523341855) (lf 8523341855)) (lf 1117024664621449384) (lf 3473761) (lf 141302814277682))) (node (node (node (lf 14362787992) (lf 127550328487944) (lf 14362787992) (lf 14362787992)) (node (lf 44535523139599) (lf 134148203626538) (lf 44535523139599) (lf 44535523139599)) (lf 1135043461982617780) (lf 8855220876281263800364)) (node (node (lf 15637749927) (lf 127550328553484) (lf 15637749927) (lf 15637749927)) (node (lf 52232641470535) (lf 1126008766681628740) (lf 52232641470535) (lf 52232641470535)) (lf 2089087) (lf 9298239987019668127816)) (node (node (lf 11437512784544503578662) (lf 9224317870850037137422) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14832803997) (lf 3457327) (lf 10804871188)) (node (node (lf 2105533) (lf 1098989367538040852) (lf 2105533) (lf 2105533)) (lf 16040943819) (lf 3342701) (lf 141303753916484))) (node (node (node (lf 33537051025421) (lf 1107994367903711240) (lf 33537051025421) (lf 33537051025421)) (node (lf 8191291231262545068174) (lf 1098993765584617514) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136356019486902) (lf 9371927868729675431980)) (node (node (lf 1433647) (lf 1044950569250865164) (lf 1433647) (lf 1433647)) (node (lf 8120901717) (lf 8781596043866528170054) (lf 8120901717) (lf 8120901717)) (lf 1056889) (lf 9372081008709192351820)) (node (node (lf 33539064422427) (lf 1107970178647539732) (lf 33539064422427) (lf 33539064422427)) (lf 106390194915959185433296928) (lf 3195205) (lf 1157536165243994138)) (node (node (lf 179225630408775) (lf 891797393312661530) (lf 179225630408775) (lf 179225630408775)) (lf 69826438094895) (lf 3277175) (lf 1157559258746617938)))) (node (node (node (node (lf 1216014783430656015) (lf 115454223941640) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 118761216090310) (lf 9076743924857162055706) (lf 118761216090310) (lf 118761216090310)) (lf 1153054011731607728) (lf 3506559)) (node (node (lf 1319057) (lf 2818736140) (lf 1319057) (lf 1319057)) (node (lf 63228026200147) (lf 1098987168514752562) (lf 63228026200147) (lf 63228026200147)) (lf 69827377979451) (lf 9372026952319524274228)) (node (node (lf 3288719377) (lf 9002704740385986658318) (lf 3288719377) (lf 3288719377)) (node (lf 67626072629275) (lf 9224480056511715786868) (lf 67626072629275) (lf 67626072629275)) (lf 3178765) (lf 17247076360)) (node (node (lf 12685107357) (lf 137447141097492) (lf 12685107357) (lf 12685107357)) (lf 1908841) (lf 3293523) (lf 141303216980010))) (node (node (node (lf 417819) (lf 130849265844232) (lf 417819) (lf 417819)) (node (lf 5436448843) (lf 1071947978161815590) (lf 5436448843) (lf 5436448843)) (lf 68727597867093) (lf 8855355982071061905448)) (node (node (lf 161631833538599) (lf 91262820859916) (lf 161631833538599) (lf 161631833538599)) (node (lf 64327135043605) (lf 1099009158747635762) (lf 64327135043605) (lf 64327135043605)) (lf 1144052309766652090) (lf 8855419042361449857082)) (node (node (lf 7717969971) (lf 891790796243107854) (lf 7717969971) (lf 7717969971)) (lf 8389369947) (lf 3490079) (lf 17247535116)) (node (node (lf 17114325175) (lf 135247849619476) (lf 17114325175) (lf 17114325175)) (lf 1925227) (lf 3162467) (lf 141304022384690))) (node (node (node (lf 10330573028833030774792) (lf 108856349179912) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 61029271330891) (lf 115454224400426) (lf 61029271330891) (lf 61029271330891)) (lf 69827109511283) (lf 8855337969871575646252)) (node (node (lf 1044936280432255142) (lf 137447141163020) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 135804250415315) (lf 1071984262045827140) (lf 135804250415315) (lf 135804250415315)) (lf 69827243663423) (lf 9150512914241415659596)) (node (node (lf 1107989974287311014) (lf 9224470993237368012814) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 8523604047) (lf 3391803) (lf 17247535124)) (node (node (lf 1450145) (lf 1071972167417741332) (lf 1450145) (lf 1450145)) (lf 8389533741) (lf 3342703) (lf 1157552660871446598))) (node (node (node (lf 120957017759898) (lf 1107996566926999560) (lf 120957017759898) (lf 120957017759898)) (node (lf 5436448841) (lf 1126030756914511914) (lf 5436448841) (lf 5436448841)) (lf 66528440295513) (lf 9298276000423524368428)) (node (node (lf 61026049810471) (lf 1108019656671526924) (lf 61026049810471) (lf 61026049810471)) (node (lf 14564384969) (lf 9076897071433748742214) (lf 14564384969) (lf 14564384969)) (lf 2105593) (lf 9372081009808703979598)) (node (node (lf 67623924949035) (lf 91264028819476) (lf 67623924949035) (lf 67623924949035)) (lf 1826977) (lf 3162439) (lf 141298384584742)) (node (node (lf 117661570236615) (lf 1107970178647670810) (lf 117661570236615) (lf 117661570236615)) (lf 13503584176538449985582) (lf 3473785) (lf 1157559260223012968))))))
set_option maxRecDepth 524288 in
private def p18748 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x176a385c3c90856136430346fd965215da36ac57503dd1606302858103f5181e25785058a0a181a0f1c1e30716078401b464d8a0213fc36a870b074e1932344c6fd0d120fcc37c47378596114a392c3cd16691c7e02187b88e2b094c07b840e8ca3140427f84fd0ca11c4e04580588e0f10c43fc45c58b8a0e4a323c7bf00861fea322c7a303c2073c0ee81d70efa1c943bf46378c8a191c1d086368db3022c01545d98c0a176235cc4d9082a000235acb77017d1a8e3c481530f651a865b280be8b9317241c945c18b820e4a328c7110ca20e9c36b469f885610cc3de468189fa1a9c350849d0d45129625280048cfb13f433686b9093a1ad2316c42b0b85189610681ea8c4703cc3a34615848e1d1a2fcc2470e99151e5c380e68a830fdc1fa80008a731e6c01e87588a6f0e4c59c81f68a6706ac26944f9851a0d341c7441b89f2106a040c09b010100160f081d7177203d4002452f8a8e02f2289c5eb0a1716ec297448987320e5a03ec2eb00a9017e30a805d8b7614e2026c04d00ba06040c1879280bb1e940be87be809f144c2a0404d8ee21dec0bf8774801b140427d84088003140427d838503c6075c00080810c59002e3bb82470e6d0016340866c8003140427d805d0a16013c383838b0a6e0e24006800100be088a000c4fb0a02078c0ee838900c21894026869f0716078401b86230db2001400080a1001619f2006c4fb0a020e2c0f081e3006e188c27e8715069202541c2800c809f13ec280838b03c2078c01b86230a6e13f438a8349012a0e14027800d80fa0034128866c809f140427d838903c607740278488800313ec280838b03c2078c01b86230712077438f800109130184312405f8e4e0e2c1c4821f07120e140f181dd00c20b2c1758bbd00ad017627d8501012a13fc38984f107160e241c281e303c214cc2fc8bcb0c4a0bec0b1805f00ba013c01b87070c46000436c822305a210dc1cf848897970e240f181dd00c11bce1ce86f2979313fc27d84748ab3186c2ac4b9d973a01ea5e3c20d0fae0b6c3e64bc58f2a1f4c07f87848d571f7c3f4825b0ff9194e0ae847480fb066403e45fd8ca61aac3e282110fa114f630d853c8b4b17f42d2451586ee16cc28a853d010d17ce30285f2978705342364bc189fe13ec3964bbf873a11525dec4ff09f607740e7815f0e5b0bbc23946538d56084c32946818a0213f427d872d0d021c525ddc0430f992d763eb82410fdd1a061f086808e5b140427d8b5c8ca7083c3ef40058a0213fc1de84fb0e26189432986d9074e00143964b5d87ba0f8c33e45318a2614c23dbc1f30def2ce41c946f389fe13f422a466d83c2075c07a84fb0a021bcc27e86f707be19b2393c39b0a0213fc06b83b68e4b057c0a986a68d5b010c3db45e787262d74115450f8a1e179a355c7270e4a0834396458b8bd2162a2a4c5130a911a9e27d85010d5613f435686a717730e2c1c28250976f07e45dac1ed17672d142bf46a787ba1a9a5d8c31f0fcd183e308860e8c272cc4073457b8b6215ea2fec5fd0c252ebe0f58575872615d430185be975b1f9412d88089757022c0374ba989fe13ec2394b5984862d6228bc6030a2d2dd627e84fb096e0cc43aa45478a8e2dd40fc4ba785d608125d2c12701e92e8e39e873f03c9108628084208ad715ac0e34b2f87262cbc0724ba1882a0ff2288c539030a14442b14b9f87b60e5a2fdc5130b79143628685fa973b0ddc29b86110b69168e30885a28b7314442dc837697370dec13b46198c3618623c8c18114951dfe3c9879103c91df63be877f03c92e660dc81868eaf1d5c3ac81e496ab2d54073460b8b62182a2a2c3930a8a02ea5cbc0210a56160a2c7cb290b1d14ae2fa852a972b13ac23c455d8c3615725c9c3d5072d13a627984e89723184429b456d89f2106c0e385e70bd215b25c7c4f509f20f9a5c6c5f50c0d2e2e1ce83969713152c2e8c6030ba12e1e5aa822c8dff140427e84fb0dfe0fcc37d4b8589fa195c34345878b62161a5c1c0f701d1154e07e80e88a1314242a94b818aa607ac284857c96ff0f4c5bec22f16aa03a25bdcb4d03ed2de6284854696ef151c0fd8b758a121622294c6050a512dce12e8b6a96e308343eb4b6b878a2d6e5ad83928b2317d42c84b6796d6010c5b34b6f8f420adc3ca4b6d83ae073c0c384b896d71de401c8768964b0f345924b69856e07ba5b3c0410ee9167e2d8859e8b3b17742ce4b65872615162a286050b81041608280be96c7202c15b87d69683201c12d87e28ebb13fc27d8b408eab1d543ba80390eb9147e301851e96c30f145afc50704592d76596859096b7171c5a1cb53045d195e28084fd1686195a5acc22d16af2d1c0f54b558aa22d4e2d885948a0f16541c985070b8d2d4612d822f169f07ec5a6cb370b1d2d2e1208b49845a07bc5a3c58d168b180c2ba42e989fe13ec17484729687140427e83e107c61a3a5a0c2ed08e5196621787ae8caf19641ee86568a071534281854501752cfe03a8014967b09040f74b3b872607ec59cc5c1166f18142c04b3587262cbc074454f8bea153a282c5050b87170c1c94b3385d60aca592cb2516630e4c597c54f165b17d42e14b2b8a9a2ca63028544964f2c9c21a84270f752c9e3fb84290f652c9607f80e896471fd407f87888eab00ec01f875496430e2c1c481fd0439) (ReplayFast.packedGroup 6 0x153c07e8553008217042f98b290a52301405f826102a605540a881850ac6157c29f861d010e139c00d8467012e13dc2b54c0f87262d4c117831b1809303629f81c698172fe4604c2530db1301e188822e97cb2cdc2f98be503f530162e083930a522ca45a98021017e08bc0d98153062e0614043853f0ac5300e07e80be980305540a8857097ff010c5fec03d1141166613485990b652fee37b81f897f309042f34bf78aea2f625facb4704552fce2e180fd0a9e03925edc20d03f1272e0f782a104591d2607982470e920c44116497381fa039244cc043151d212610881f88e93039c1f5817517b5181602185bb807a26aa1bac253054f08041038bd882f30e4c5a98499054e095c11582530402081c020857b02f203cc0f588e6854f0b4c10282530456095e123824111cd06c601e897282f3170c2e384190a9e17042f980e501ce03dc063814d00860fac0c981b0828b261c2e1854f07262d4c2e085f30b7a2cdc1ea814517ce03dc072817907aa0a9c23e8be70222173412b8241007a272c5a78914854f11ac2dd814d0192031212bcad309ea251a0bcc5c30a9e0f542e085f317ce03dc07480e502220e4c5a985bd06ea13dc23e847f0902173407880f301da0a9c120822d04560c5c18988db0e9222640bc8256854f17344744299842621220a2c2a705b60f542df85b70b86171c2a7839316a615ec2e68145045a08ac14c82530c0a03cc0f788e0828b0904569847d150e26cc15d8144889711f42254145828a112a5f8c09d013201525b4c043150d0a9e169839316a6081412982a6969f09745a7822a930f2da44c34bef811600925b4c0430b9a2aec1c9857b16d22a3212bc2570ae12da61208b6883570d640d580808217042c5f6c0d301850a9e153822e97d700bc0094be9841e07e255ccab908cd16ee23383ab09ae104c1f085bb08112f9e06380c3029a11b426b841108162f8e1448be297cb094c23684d708210dd6235814d018a03241d783ab040e0f842dd8200836311b423584f3036212040c2855d0abe15a430e837509cd2f8e09a842097c3090415c81ee9787135c5e14b1d88d22ae61d584d71639290e0a680c6930f010c55c48c78a461542462c1110185186e100820703d517ee072822b07d203dc2fd461184a60802302c0e507d203dc209840c8c072d5c11545ef819203dc06145dd88fa17042f9846a8b9b0f545c545b18b621734020803d12c5106620c80ed07d117362e68043146117362e685c30a9e0e4c5a985c10be616f402185dd145617bc5ee822b0622094c12e89210beb1b645bb85f181ee05d407445ef848e22fa2eec3d5171617a411582530402081c2ee847d146517a612382411181177623383a909ae104c20445cd87262d4c16982db0b9a290c46282470456094c10245cd85b616fc2db839316a617042de80430b9a28aa2e9c0f3048e0faa2e6c3d505a62e2c102820304a6081c117822b0532091c463847d088e0f741d445bb84a608aa2d8c03d130d16be123822a8ae7135c23344f584ba07ea243c4f7090d120e27b848280f7025403d4079812a01e2272c4f309c9139e27984e6890b13dc24244cb89ea132a2b2c5730ac914ee2b9853a8b3716ec2d745678b76166a29fc5bb0a7d14962b385248a3b159c28e45238b62148a28dc5b10a3516662f485988aaf17a42ab455f8c22157a2d5c61b0b55172e2ee85f08b8f17d42e945218bea14822dec6050b99146630285188b6f180c2f745b58c06172a1c9c5c707250dde2de83768b6716dc1bb456f8b6a0dda2adc5b306ed071e2b781c682cb156c0b243ff89b20f241ff40878126021a044c093011100ce04b80328a6713f42994bdf833a2e9237fc5410dfd00de04f8036806b027c01a407f813601fa20fc501083d1076280841c97bb0f4c1164061813a018226ac4fd09a9125e27f8496892b13fc24a449389fe124a248c4ff0921024604c809089df13ec27744ed89f613b2269c4fd09a5134627e84d0899f13f426741ff881a07fc209820707512f6e26084bc8bf7104c129840c8ae3071c1bb85fb0ae115a62b481c6965b022c0134b1d8826102a2edc2730db1072e0e585db159210d458e45db886210cc55a41cb885a10bc2158ab6823b0e4c59685da822f045c0e5811c97b309040f54bd7879608aa2aac5e10c3615525eac2410f891c1e21587068b7f16fc1c94b3b8a0e08bc1888b3b05652f4e1e58b5a8c1712bc2cac60b0b292cee1698b3a97a30c441594bcf976607e25a6cb4d045d2f362188bcb88661eca5d8cbb503ed2e1e5d981ea96ef022c039477b89fa13ec3bd4b65841a07a235ac4ff09f611d4239814d05a61ad2296c5670a592ce6106857f168a07a23efc38b071208723c9c7970f3a08343ca46cd882a1f82365c47d08d518de28086370d9a0e9c1d186ca8d9b140427f86f9074a1b323c4c0cd01791e06197823a8ed700ec3b545f789fa13ec19684b68b0b07ec23585850bba17da304c5dd0c111d5619987548d4f1a9c40346378a0213fc31b47798ef21e8a3bdc333096d193e02187808c9b1f7c40082db0fe518ee27f864d0c9e0e8431d47798f360b6c3cb477783f62cdc2a646a984ba1ad2353c7e105b61fd218ec31d17621de218ec31d06321dda340c681094a13f43538681093e1aa235fc50109fa0004386849f0d7d1dd62c187598bea)) (q (ReplayFast.packedGroup 6 0x208c15f881089ef225447488a3103211f40668ab9017a00e4169814d0e2622da273c25303f511b6496803f123905562e185910a9e171c3a483930af603dc1ea81551182261c40941d983a607640a5437587aa2e2c2e183930a9e16442e3857b0e9223f44728c5311550c6e1208c4282ab030c055839681f3055407c89df00762ac20aac94102a90c5e4e2803b153109861c9857b06ea2b620aac0f90b860e4c2a785910b8e15ec3a4815191ee207c4c388e2828b1d143a181e481f318144a08261028a03e416d84990b860e4c2e085450a9e161c59485f301ca03a412b81fb008202fc07680f1008609640aa8151030a15742af861d09ce119c27b83a70f6a15a2130c5c3072609842a785910b8e15ec3a4826991c22f84452426181f2051424c85c30a9e039407480ed01e2098407885c30b22171c2e085f307aa16c41158bdd04a60c4418b831b040a0b4c0ba8499097e12f426b84c108da0f940aa815304fa061413485670ac516c61208c1a84c3170c2a780e9181e094c10282d304c1112623e8448828b25040a2457381e62cba16cc043007a268a0bcc2470482233a0a2c1450b6103e60bc82d901f2250457b8adb072615ec5ec820f110904c6098841e84f700ec4db41b187360e5a07cc0f705b207fc0bc80f90ae609ec0d8804305b60e4c2c381fb04a61b6449b41b1808206c2189c2410b860e4c2c8857b0bb509ee07e825d17f228fa07cc0f705b207fc1ea85c3072617042a785910b8e161c2f985f505b6010427a87c301f2095c5f281fb008609ec12982590822135c23384f705f222645018241041e2f742fd8721062603c460048998db2212e496820f104d1f0e1c980410af6170c2c887c3113227c23e1c3930b0e0b6c27a857b01ee07ec12986d912462f8448145f582f20b642e18591072603dc3e185f5008215ec44c8a148beb170c2c883930af617d46048bf916d11f0e1c9857b01ee07fc07e8a3917c2260216cc17905b2170c1c9854f0b22171c2bd884b0e9223b447b87c317b2238a438cbf910e208440fb484b872615ec5888af718962b6a3e1c20d11c51f0612e822a85b30b643024573872615ec2e1859111322b4216cc1450b6203f407b85c30726153c2c885c70b0e1d242b9891105b2010445c81f91176083445b4599841e212a16cc5c30b220b6c16a82d911720c6c116822f048a090411f87c10f861662488c3930b0e244449f8c0903f524fe2e18591072615ec44c8b689223302c16d8b688ae7170c2c883930af6161c0a285b101fa24442fa81f90ae6083401e8908922303f416d85f5913224fa2b9c03d1221095e16d81f882f305e412b89410ae5095e07b817903fe25044a980fd0b860e4c2a785910af6010412b822b17ba094c1888201040e2f644a285f5142d254e61e8a3e92830e6c5c948998482176e1508bdc83ff035c061417982f207fc2b9c3930af60dd456d41ff81ee0f542e685c10b7a17cc2ed80b501fa31544a0895112a62fe423e825303fe104416985728bb717342e085f30b7a0e4c2bd85c30b8e0f542ed824117f2094c1008205081a104410382d30826135c0f4846717ce0f9421f8a468bb728ec56c8b1d15b905e644c81790bb5261e1098bd8923f1644116417982f2261a44cc1450bb716c407e80f70bb6226461e8041142d22662e68c55113209045fc85c30726094c2c8857b04022f74103831b03d20adc48f4c5587aa09cc1008205081a0bfc14882229133010448e45db81fa30f407b88990bb60e4c2e18b530a9e171c3a4889498a70afc59e4c5181e6004a2c5c0f317d51206240859689c308ac1f083fc87f309042e085bd0b861d640f88415183a0eac10382f90402162c12984e107f10fde12983f7040a0b4c236447f88fe30a41d4437586ea2fe25d3c31105660b4c609421b85d62e9c10182870435313e15a82b0963b11f458e421b84060acc10d832489ab12fc25b81a109a931360b68492989708345ec4b1d8186031c064814d1639312646a8c47807622a25f2cb2917ca02fa3a4c3d50e912f9607b8be4988b09042e183930b2215ec621c22d187f0c4461f4c4185a607e261fc2b1056a07ba61ec2411875186e129861a98772fe41c98c3984a615ec30d4c3786620ac261ac22b1867094c5d34c3185d6080a617c2d305652f461698bd0985b17442df4325864a0ca41c74941947603f44a049cb8b860e4c2c8857b13950a8615081ee98572d140f54c29840e080206dc0db184f05640624c2584b6179a611c5910b8e304260fc5c30b82153c2c885c70be6039407380f702ea031c0a6846d09ae0fdc1f98c1f045d30862c381f8978717041c985c30be62d4c2a785c7045a039407383eb062203dc0ba84c1018e2f0c25d4c1f862212ec26083e6983b10541d640d981b2030a60dc043183300f44d04c1788f60eda60ac5250af9180e102820304a6081c30145b3882a17041c985c30bb22d4c2a785c707f608b407483e509ae0c440ba84c10975162e2e085c30b7a17642a785c7019d120628480e4868f0f941fd84c109ae12ea10bc10301c9040618b825f045d033e20a80fb020203b40788245019d040608084e307f503ee20a80e701ca0f9c1f481af01f60d1c0c980cf847e15c42d984810b160ea41d580cf042d15562aa81069827096c0fd4c1184560fd41f44c05808600f44be42618b86) (ReplayFast.packedGroup 6 0x19fa45bc3cf0a0213ec1158bdd04a612945c1840e88af13fc27e838b070a105422b867f849a1bd222bc24109fa13fc33f87d3116e1e542d680a1084a115c3ea45ad879e17242e185090b2216b438ac50109f6039438a822e916f0f3c15a88b70faa109422388b98b6e16fa45bc4fd09fe19fc05084548e531f1c1098728913305fc074489587a613f427d84b709720c440ba8b7c8e471e5410987228cab081c27f84fd0ca20e941d0865490e3160c0fb48198846109c40082e90fe5204e21183928ff72d142a5475f8faa15cc3e682bb0ebd1f961d186ce8f97030423a47c9870a0df415583348f8715d40f4448187a6120411547b588fa1fb23c5cb3101c515a62b4879e8f0710ac3eb47698ffa08343f047558f4a0f3440447498a0213ec0f081cf022a044c13884088e8b13fc27d8c4108e51d0e21b8b268d2313f427d86908e7f083429b473d87120e1416882ae8e770f3407247218a0213ec13684088d970f3429b46918eaa12da346c0430f7516ae17485aa8d13108c365464587120e1415582c88c3b109c15b82a88c2703fc05d46058c0a203c17487fb086a1efa302c42f0f7d078e04581e3004917ee1da879c8beb15d40f645db80861e6a2e9cb430aa10fde1fb850109fe13ec34445b187e21a3a2d6c4a501cd16ae5dd87a68b3f167c1f7459b8fe60adc3ff4573856e0afc3b4456b85de08122b4c7a509b21e8a2afc76f09b21db2270c80309b220021f7c3ef072513063d1879d09b21c9c32244bf87a6179a25ec5c10b7a0eba251c25b079611fe5bd822a883303fc59743fb893612745ad43f98a9e03a21fbc5410a0213fc27d868d07e21a421adc7e90fb608343e343478fca1f6410688028643164424d85c28627128c002430388521ee216ac4b910110a9e1e984fd09f607ac2bc857b0b220e4c5ee8425062212dc4044269841a09a2150cbb303ed09f628480e884d32e1c0fb42618cda1274116425f86960cea10dc1a701e90546096841e822f045c08c8129018902e60e08090805300a4067815101fe038412d80b9097a170c2a780e501e6238439f873d043502e607f84150b66170c2e082470eb22ca42de881907f6033405c41518052033c3c287830bd2230407980fb147a0544070825b043628e20a8c0290bd223040798c230b8503ee20a80f9985a0fa205cc0b908c60eaa067c029019e0e6c07d80d703fe03dc07c82410b860e4c2a785910b8e1d642bd80e917ba05d41888347082607ac10383b881f307fc07b80e104b6054407c8acc81c3170c2a785910eb203820a8c1ff01ee097c1208bf9072630e40a8425f83fe03dc07c81518b860e4c2a785910eb215ec07280f309c2096c13440f981ae03140a681ff01ee0e6c1f685c30b82153c2c8875901f217cc07280f309c2094c1008205112a0864169810908d6107c60b412b825600da07dc0290b860e4c2a7857b01f605445fc825304b6097c07f80e501e60a9c476425f854e29020a8c0fb0052170c2a78a3b01fe039407988e281f70c4c60d40cf805203ec0a880cf04822fe412d82610b66097a130cbf904b609042e085f30b86171c2c88c1101e609f4476425f84c22bd2067c151005203ec2e085bd0b861d642e3854f15b21f2c3e4841505420ff42d9825304b6097c067847f15990a863e487cb0726161c1508acd04b621c2150c0f70b8217cc2e18591018e030c0a680c907ee0fe41154151805203ec1c9857b0b86171c2c8854f05420b5407280f302a10b5612080ff182203cc46142a195b228ec07f85b3048e238a13ec3f701ee290a07dc029072615ec2c385c30b8e16442a780fb0542091c16a826881f709f402183930af603ec07988cf17c2228216ac2db18250a86115825b04d203cc60880e481f707c401485c30b8e16442a780e5171e3044123824111ca1cec07d427d8052170c2a7804304fa03fc07280f317f909f61c9857b0b8616442f48bdd04fa03cc15088c084fb170c2e385910a9e03942f48c10838f096c115415586060182080c4cb0c1e15aa07dc0290b86164408085c10b7a171c2a780fb05aa307a07cc7590b22153c131810301c31384072402980520e7c0aa80f9052e12642e183930a4216442bd831b11ce26ec0798247167e171c2c8854f01e6091c11580e10459053e079861281c30d6c07283eb07d20cfc090827d0642106c28785ac805300a42e18591048208b41c9857b187e03e2014c0290b8217cc2e185c70b22153c290815501f20a5c24c89bb11ce03cc12385d3002a039407380e1083208ac1168193069201d40d7817506b6053c0e3446985a6119e15a82ae81c3170c2a780e101c9071e0c283210b36158a070c5c30b2208b418880e1185e2f0a0a7c31109322e3c1f584c1067e12ec19084d70b56166c30684cb08fa11a40a9814f0f16071a014c15511f62b7c07982470b862fe4290854f04a63144072802d003203dc014895882ab0f540d883d501f2055425f85c3072617042df854f0b22171c2bd85f30b6e03a43a48b8b0abe05d447488cf08ce05f419888b6897f0f545c584bd0b860e4c2a785910b8e15ec3a48b3d11560afc47e44bd8ae62392233c47d097e12f426b84c108ce111c2b3c2d3056a0ab227bc2d306eb0cc4159415581ee0dd42e183930b82153c2c885c7165216f42f9874902aa03f42bd83d5171613dc2afc987167a))) (q (q (ReplayFast.packedGroup 6 0x75c07a865e838b00a427f84fd08aa0e8c0e28661014218f20e2c4ff09fa11541ee80630cba06d6050863480d306d43f7865900521f6c0da87ef0f320f1c2e08b370b7a01a412982150fd6140427d840f03c600341ea87f10b86153c00280f70fde1f6c0e28799078e13fc27e838b070a03a4072849f0cfd0856014841503c700041d481c588c207e20dac06904a61f6c01487450f32140427f84fb0b122de423a814d030e1e1c05f80f701fe103c3f5418789fe13ec32940698f321f6c1e380290a0213fc27d838b06fa01a413a87eb082a000437c806b0fde11cc16981f30afe160c2da8759183a2e8406480b781ee03fc061878680d7117c23087b680d31e643ed83c700d21fc40fb8b370b8210cc3d7406987aa2dd40fb87e7166e1ebc21a85c080530e7c28084fb001600a403483d50816102407b825306b60e7c44a879280d3002c00784ff09f60e2c1be81e1039e09d403483f7022a194c005800f07160df413a806900520e7c1ad83f701ee0f0428084ff09fa01ac5a0825b082a1e5c3d48711085e170c2d9854f07c60392035c50109fe105437c406980160e7c3b487d2805301ac005c00b00521fc41e2807b00d20ba440787bf085e170c2c88c3480d3002c32380299726238c01487f5016e01a410380e10c2218542f340e1886a1ee2014c0b711c6003c10380e100521ecc2178bc10ff100a6103800f016e0384014843517821ef2070c4150c2201a42e185c10eb216f45d083ab01ee03240618bf9178902de103800f0fd6238c3f3802917821fba014c069085a00a2034c3c507821faa014c1e103ba075c0e784150c22170c2e087590b7a17cc1018ba107560b4c07b80c908d6030c05b87870efa2fe4014400f81c223041d08001001e0d740058207073e13c40f081dd00d2061c38e86050f1e037c3998655067e06d20c3c31109fa13ec25d81d7039e061c1c5837d03c2073c10081c504f204540f141b58b922de417c83a7042a16e42a280bd0c3e06d415441c58a0213ec0f081cf04e60f54089840a81c32304103820107160df418e81c5063a03dc46082070402094c005827304fa1fc430287a50eaa0384404427d9182081c1008273063a03dc129800f06220e8427e84fb097605d419b87990fd601a41fe827d0bbd0cde27e800f062213ec25d8337077e0e5a19bc175063a2304103820104e603dc12983a10e4603a42a685510bb22d4c1fe861504550c7646082070402080c1c5837d03c2031c19b8279006e0c7219bc00b0a0213ec20583d50e66084c3ec431d80a20092154c46309c9071613c8407072d01ae1cf800b068d018e1c58385049d003e1d08001001e117c035806316e21f8a031c06b073e002c1a3875d09f613fc2398475074e081c0ae805100c607141cb84b504ff0e140eb808100d907161cf81e103ba037c31d406389fa13ec1c2837d03ae018a035c3a10002003c22f84ff09f601ac39687ee80d7003c1d0800108be01ac3d182e903c207740eb81cf0f3610d43bf406b801e0e84000845f0016081c5e0880f00d60e441008253045e165c28484fd09f6071425d817501ce03cc3a541c584060aac3fc84350f7901ae000845f0a0213fc27e838b070a114c1268b5d101610e43784063866e2e6425d400f874207840ee81d7039e01a403185c50b7e16742e883e507ce01ac079800f032b09045d1400f873e081c28084fd0e1a0d6c3e381e70e0a080c16982ab001e1f9a031c06900c60f8c0358729031709042e483930a122d4c072822f0e2a15043e9407b8bf21fc2035c79904821e52034c3c5078e1e62031cb5f07160e1412683a1040e0e7c28084ff09fa1bac2e2859d06b61f1c10182d3001e1f9c17482ab08a61ed43f7400f89fe13f4154861d056a01aa005c4ff09fa126422b80010786003c24e849b0986002c031806916be01ae22987ec80d314041c58385049a16fc5a286eb000213fc27d82b50f9211cc373846103de1f5a031c50109fe0e2c1c2824f0ddd002e00784570002127c24c850109fe002c35b86c08017003c22b8001093a12641c2837d03ae073c00580630676062c35f400b88ae003c1e1800100160d7c034800107f61f1a034c39f08ae003c000800b09b62d7426184ff09fa0e241c2824106b61fb417487368017003c005807b05f209fc26284f10ade01a45c8806a80f71c5c120871880d7126410384570002003c24e84c5098e01ac261839f09fe13f403d824106b61fb422987c9040501ee000850109fe13f427d87c70faa091c229807b0f9211cc313846116b901ae280862900f6092c12387c680d3003c26282f909e209fc2ad853d0b72130c22b8195001e115c000849d0a020714034806b0c6206dc04341c5801e130c22b8001093a127c24c850109fe13f435f8b5d08c21af43e484530d76079c3ea41958c02187c000849908ba12140e284e907da2e7a007c3c308ae000424c850109fe13f4278838506fa1c4417c88c3066a1c3418984a506ba0c742df86c300c617441f283e704fe0cf4007862b00d20ddc319400f812a06540078b9c86ef024c0db8514809f013c1bb48e3840e30c2461c207186223061cf85fc9177126435bc1d7039e062222bc45707420f7445d849f0932075c0e7818909fe0e2c1c2824d0d6d22ee1c58385049a19b222bc729074213fc27e838b070a195422b867f87c2) (ReplayFast.packedGroup 6 0x200426c8803096e03c437886ef036e118432286e681e313ec27e8395096e0c441e083f10a0e08a2054c38b00d60e14126866d07360e743ff83c10a0213fc27e837d04ea1aac370822b0dbe1b745a9843907dd00061ce806b0782140427f84fd082a000412087d5015203c4388847d0b562d72078c241073a1f54035839509fa13ec1f184c300f612dc18885ab16ba108c0c5879480031054000838b00d60e14126839b073a0f0428084ff09f613c41c481b50dde18fc0b083a70d8a0874078871b03ce1b8c17b83430202202c24284730c022c8436e835f04aa16e2080c16109b2138c22f80fb032e048c08041e78faa0e241c282b5059207a4174857b1016117c1c940f18a0213fc3778389070a11f40db8439087e0b242df82e9168a07a43eb40ed80d60e5427f84fd09f60e2c1c287eb078a03b43fe80f1100e11cc1ce824d0fa6201412081b50986202425b84b9062219140ba81b70f3e0f7c2a341b78a0213fc377843f0dc506d628084ff09fa1bc432183a30de903c607687fd01e201ac3f583c50a0213fc27e838b070a1f4c1268241073a201423e86f50c821bbc2df83df074a2d1433481e9015a111434a40f186060e7440240ed80d61fac1ca850109fe0e641de87d3100a081c12082a70f3d03860f5857b078a0e4a035c0af00d5029661683ea80d701ac1ca80a50e421e5c27d85010812094c0da840b0e92061c3bc87a303f6161c076842d00821dc410a839307861e92052c0a50e3e03b2035c0ed072a01ac39080a50e3d01ae07680a5072a140427d806b0fc20f1c20580f70e92061c3f1842d165e03cc3a0406b81da02941ca850109f601ac205871e80d701ac07681b5072a14041c58389070a1d240c380e101e20b6c1ef839d073608741648b630c9a2f1c36740f181c20e543a4818701e61d2c0708501072a0f1c07684fb085a170459b80f109ce1022078c0a50c4503861be8389036a0e543a4818705e203dc03580a509fa13ec07880e10d4e0f1c33985c30a9e038c0ba849f05a903c61be8389036a0e543a4818705e203dc03580ed0a0213ec204827104a603c416d82d7078e1d44072854d0a9e14a401081e7036e00020f3c0ed09f60f740db866d046219dc15285c2836f03b405281b709d2187c29f8041010d03c627d83950a02102407b80ed09fa19c433983c707ba199411884b70cde1274407842d165d01ae0da84fd07160e241c2806b073a0e6c3e8821d0592166c2fe86d280d70e5428084fb073e03c40f384090816094c1ca8749073e03b40da838b07120e141ce82c9043a23041e3800509fe13f427d86db0da601ac1d18b630f9618f20f3c0ed014a06d427e838b07120e141ce87d3059208744028769056e1b4a078c39f0a0213f41c58389043a17f436b40ed836a0e5405287f50e421f7427d850108121e6c1e3825305521d0c1cd87cd0e7e1fca052c1b504e6029418e80a5036a03b420a839b0fe503b605281b5073a1fdc28084fd07120e1416487cd0ae61c12052c39d078209cc0528431067e0cf420a85c30b8e0f942df85b50002137c26e81b509fa13fc280871107120e14164870516de03b4078875f06820bdc27882b70492079c38d857102c20eb219fc2730986010c1ce87ba867b0e6c35640f9800a140427e85b10d15029600281b504e6029407c83c107361fcc20a83e7063b130c154c39d0fed03e613981b51796171c1e085c2814b0aa413980a5086213fc27d8475029a0f040c3864f063a03e219bc5c707d10c761f986a0814b0e5411e8273036a08e411b8311086213ec27f82a908e60b4c18e839d073602b40528b21066e0cf420a87d10ffe167c30e433d870a0e24164850109fe13f438887050d3a19442cd844315c10cde261868c863b09cc24c850103ae073c18e83dd093e062432d431d872a13ec27f82a908ea140427e867b07e6195c0ae8748855309cc0da800509b21c1c1ce880b09860e6c1e08801082a30b41f3427d89b20012139c1b516ce06d43238215872a1dea0f9c32f047106d60da839507160e141288236836b06d4175839503e60aac5dc823883e70e542fb82b1065e08c41cd8b210bfa01340eb81cf0312140427e86b10d660f7435741b5873a1cf2054c3ed07160e141be822504ea02a412d824d036902a61f6822500d20e2c1be8275082a0e7c28084ff09fa1bec37c84410d2e1f7c0548636838b097423f41b597aa0f1428084ff09fa1e5c36687e10dde1bc436e84c3087215042d98bac80d301a40e28029073e13fc1c58389070a093410e81f305a606d43ea82410cda1b1c2308ba9101506d61c58385049a0e241cf821d09fe13ec0da824104e61e5410a842308e62d7210ac3c509fa13ec2e1818b0a9e0c440738175094a12ec03d41f380520e2c1c2824d07120e7c10e81c500d209f40da82410f8a1e54139821503e509ce28084fd04e5085621487a683e70f142e0818b166e089c0f941b58a0213fc27e86c50d921b1c10a8441074619740da869284fb0e241c5839f043a07840eb87d50482085407a865c84f3090410a41c580520e7c28084fd07160e241c281c5049a087410a827387c20f8c36b42158a0213f436283df0d91078e1f086be838b0e7c1c58389043a0712070c0e10fe90716014850109fe13f40f186db038a1b5a0f1c4ff0052078c0e283dd00c61b1a0f1c50103c2)) (q (ReplayFast.packedGroup 6 0x1a0a007c75d07da03fc3278b22801b065c34f875d1799002e1c58385049e003400b807b001a005c03486050016003c3ec80e10369002e006800b002e003410387d9002e00340da83c500d218145d7400f801a005c000850109fe081c00783b5100500360348063001a00a405386f3004500a61c5838900c601a400680010a0213fc1db82231861008e175873c801b07840eb80f5014202a400680f30239003600284ff0cd20034011804e801b14043338005036a0f1401180290f4610b42f3825307e200343cf402989fe19a400281b50a0213ec0498029100e00341ea840b04a60882054c0a1000a06d428087390152024c0db87468153073c0f081dd03ae051428084fd07120e145d1873505960ae408040a181e206d2049c66707e20fcc240400b802e01a4000850109fe0ed4363800b10050226198806e80530f14014404f836a0f143fc879b0053117c0674023978201a200bc1b501e202a4050838b070a01a4014824d000a1364000850109fe0ed410383b7019206d41e7849906fa005c071833505d21f5c3c681eb0aee15e45948591017615041144017815202841c5838500d200a4126800509be13741f680010a0213fc1da81b509fa13c40f081cf062a0c7c24e86f10dea0fcc20b83f10d0e1b8408d802303fa005c31786e901260224179804e81c700141f6850103c2073c37583f3022a1a12054c7270051028601480010a0213fc1da8207036a1c9c05481630142038c01481b50856000428084ff076a081c1e78bf681c710ac27f8501000200a41db80c9076a01a40da83cf09fa13ec3ea8785098600142e08545165203dc05e840f08ca118c10a40a1815200a41c5838500d20934000850109fe0edc24c81b509fa0e241be80e30fae1f5417484c3066a0b243e683190dda1c34387870107c2110c33a80a10d31038e0da8029073e000428084ff076a0edc064820707160e1412680a90482038c1c5838500d2093424c81b509fa0df4398872f05d2130c19a872b06321bb2071c241079e2f642bb85790a321644004800704c2140427f84fd0de2038c37a4163879e20143e9842517ed038e0b182fb05060494243841b0a1e17fa054c06900521c9c5de800109fe077424c84fd071202a4229806116661f2402b40a980d200a43938bbd17920e2c1c2824d093206d427e837d066a02a418c818b0ff219b4351849d0d4902a603480290e4e2ef45e4838b070a09340da88bb01c61a041208b5d0f0a054c3d34029815201a40ca82e90f46087405481e3000200a40da83cf09fe13f421587a108a61e5415a82410f8508c606680ba843b02a4034819505d2078c0008029036a0f3c0f081d7084a130c3d1847d0b8217142de85cb075e1124064814301ea02ca10ac1fd0e11078e054879c832b0e1424c837d066a06d41c5824f03c6065421881b501e20f3c5af4195879e13f40f081dd03ae073c0a282470329078e05481b506321e6a054c0a9062606d41e7850109fa0e2c1c281e103ae093407880f50cda127433586f10b86179c2a7859107e222dc311418b84821f32054c1b5079e1264034838506fa062c19a82e903c62d7421585c30b2202a20f1c06905d206d41e7869f16bd062e0da83cf09fa0e2c1c2824d03160656116866d06421bb20c5c1b5032a0f3c12087cd086208540c5817503c506560ca8499036a1adc35f806905d2105412083e10fa61e0c2d642158b862e342a780e707c612b20cac069032a094c100838b0712088a0cac1b5079e0654118822a832b06d41e78499070a0df42c985970c12142410a83350fe610c418c821d036a0e2c1c2824d0fa209040ca421d8932075c0e784ad01ce0f7c0c486be842b16440da83cf00d20ba4316880080d30854000806904920e2c1c281e103ae1f7c12780f50bfa087432e4249836a08c612087d0801b0f54006422181ee120210ec38b071208840008069036a0e1412687d10bfa09e210ac0010a0213fc1c58389043e0ed20f3c17f166906de0008b9280d710ac1c9400180d600040dac7af00761d920cbc76f00761efa0cac175094a038a08ec79503ba075c0f081cf0eae140427e8389070a1e6c16582b90cc6040637283df0dc5038e27e866d0dda127c33e4001839e0e5427d850100021024129840b01ee040444a81d703ba078427e80e30efe12dc19885da820301ac1c58385049e0e5428084fb00021024129839d073603c433680ab02021ffc40683c5036a126c2f34101823a04020b0c5d10b190476055806b07160e1412780f1036a130c1ca850109f6000420580f70812094c3d2874d01e61202080c0f1073613ec1ca8501000210241298803078a10942f340f183c207740eb81cf048e0652000c0ab000103b65fa8b3c81c713ec27e839516d902de1ff842b023902b610381ec815330cc1174001871601ac1c2824d07360e7407683c10a0213fc00087c70fda1fa420a80a901c60f8c05b8439087a19e4056869a81c71fa43f687c70a0213fc27e838b07120e14388865108fa08743f782e90fce0b2415b8704816f01ac3e383c107160e14126839d0fda0e6c3f4841501520e5427e84fb07c6130c3f884b902ea170c3cc854f016e038a054c50109fe06d4377863f087210fc1d387c280030e2c0358385049a0e6c1ce80ed072a140427f84fd09f600043ff87d1048219b405488191782) (q (ReplayFast.packedGroup 6 0x1a606b839b016601a40ff42e385c60184029411585fa04521d4c3d507511386121822c89bf0d9c1594465856e1192031c3c700c503d61ec80f487ef10d41fb44dd80420c440ba808300e5136e148813085ff0a4417f821e851f2e843ba81f684730f6411c423b87b208ea09ac28f026a107a263c3d7072d0b761e182dc898b0f4c1e58a54820b054c08240e9820603a20cbc19708e5130624584588977122c239434188b20d0422a44b994f210cc52842198432107a25bca590856296a25ac93d084a24e2011c3d7004512be1ec8396895b10bc58a44a5885e10cc4f6449f956a108c559449d927610ac49e449b946e10ac51a4487942212162158a1289030f145a5447f886a10a41ce8af888e310b4555446f85de11da235cb8907d1119615f8998866714ec2d44239866608e203ac24b00ea10f40f7446388622a8a230c33703dd117e1e38a4e88af0f141e3899688970604534444988f6135c239419788ee06fc0cb416d82da125a222c25d169a13d2221cb470c4911062bc854f05ed10fe07983fa887b305400a443982ba26ba1fcc3f90b7d106628282dc880f0ae4203441784961892203c2b713390ff65cb81f687f70f1c07343f9968a18921fbc42908662c6a11dc33304750fce2198b168543083c15043f1878628021f7caaf08662c4a002c23d000a07da1f6ca63143205f454a43e7886a109c55d43e382fa039a1f0c3c1078e2952150c2a103190f7e10781f687bb24cc21989568793083c0b143bd86f20e0c13a4337866e15e21d6c3c1078e299a165c2fd05950eae2ba834685bb130c25641b98372003a130c2dd04c20aba142c3c5041e2fda08ac23b050a0452168c383070e0b421d4c4eb096d0e8e485803b125d0e16157838505650e3e01d890c87170f041c9438982ba03121c2c34b05a10d3e1a784ce86fb083c425803b104909b607b83f8846f0f142ba8be0804709b411d8023046d0dde10781ec86e70d2c1a98238845f0f4c117437180b600221b7c2e1055d046e1078bb681eb0cb407a811b04750db618382ae86d70d2c00b42cf88f60402101c2ef04050b36167838105990c6e1e2831a86d30f146224363841a17d21afc24112610d7648f857886b711ec23b4359808600f448342d587820b5207dc3c101f50d461e28bf88603108c225427f869209fa034c12700d103d61ec80f485ef03cc05441458736051214ac3d30455070e0e182f681e30c040784093852a024a1a6c3590a650d1e10981ec868306a419fc35509a50cf61ce814901650ce6090841a866b252c4ac825b1299044e09481bb0182044a192c36709dd0c861e68418863b159430b40b7879202da18ac2ed05650c4e01d875285530e6424583b684470f0c15440978606088a04ac20d17f5004604a80970021008e102802304010c0e101828704090bee5da81f4850b08e4142823a854f03cc12382a685ef0dcc27642f1879a0e4a08dc28500520acc08d82b085d30f042df42d787ae08ea16ac5c30eb22e82164c0d7077101f604c809d00f90aa6261842501490a9e5ee83d316a909fe0cc84ca84fb0e6424583ba82bf0bb40af416f82de059c062427981162ddc03683510101071e1e581c682d30494141841a81bf05a409480c101bd09ce04882e706d20aca130c30505fa080a12ac15b018d093e00f852b10e1088e111820284430884126c24d04c6099c54b424d954e097454e4249869e134a119c28b006d08a605380c2844324dc497825b1261087606b816d018908562048411025a1082011c363004507f620a83e883cb090c0f540b986de02e2076c24301d9078e29285d683c3084c0f541dd805e001a0ebc111018d073e54d820f151906de1778056836b035c062419786e213ba0cac51d0af9063e28b8526831b083c0f5411d823a0eba0c5c32d0565061e157825f0565008e17f802282e7098c1174163857e07b20a2c0d7077504de0c4806c823b161c2e7411b85fa04561b58016820313ac23940f9881610445f180c281eb0cb411c40f188de3132071c301092903861ea8488819f0bb415740bb86da06fc23884ec81530f1c07240a1861e05cc0304093826e00da03dc2ff061a015a034c401083d018e0798c51118e0392027c39b0165013619682b080530d341a982b0800300041924023800213e200bc001071d003e00081e4801706340e4818e8003002c00083d90d21003611e800584a608da000c001072e001400583d70f72001400583d70ed500160008397032e003c006849d000900360cb800f094a140427e81d7039e001401483ed000a00342b480010a0213fc27e81e1039e013408a80170d1e094c20a80230bf5013627f84fb07da001400686530ad1008e27d84ff08e60fb40f081dd03ae073c08a877d002e1ad40fe8796801b065c00784a507da0f0c006800b03c2073c0268023022a005c1198b8501d61e2a011c197001e129427f84fb0046194c02740238a0213f40eb81cf0045013e00284150e4e1382026c197000a003c252850109fa075c0e7802987e6008e0c486c2802f1bfc07c400f832e13fc27d800f08e609f43de803b0ed9003e0cb800f002e1e8c35c84c0802f065c1e1801702fe09f43de4017801a065c38585c30f7a2e34257803b0abd003e27f84fb08ea075c0e7818907da0e141be81e1030e04543ae853900a2003c13f8339009a) (ReplayFast.packedGroup 6 0x9a0edc20d03b62f6a0cfc46903f102065d58b77033e020229ec057014211da0afc42502bd14ee08780f9037e031a174c3c505d1026e133809a8a731dd40fd4533870e2e6a0b9c3cb02e513f626585a5058506e60cd81b889ef0c2c2494219877608641db43eb849603cc1f544198786109420c44f38496063225ec42308fa12f2274c0ff0e750b0621784291631079e017824700c504e621981e680f701ec04b40058076010c01f8005027225ba122c2ed031504e60ef839b0272001401d803f058210bc4b8896b041a09141c983c712c90b061cd8005007600fc4b8803f0076001409c84d7041a09144bb8139000a0e7401d803f05da0b044ba896d0852057c0c5897889af077c4b544ab804a00dc0154299853208342cc42998532286a254cbe9176606321a8c24b0da904e60028514822b0acc1578311056a1202002c005022a04e41ce803b03be0d444eb89c3085212a4169837513b60e6c4e9815f041a0912254c39d0076001408a835113ae10a40ef89c302720e6c4e98457012911fe1228392889b10cc2148b0c8813097459d43e5886610a458f4351800a04e41ce803b06d20b04217842913d10b061e282ed019e090412cc2b505660c445a442458b0e15ec0fc81db85a6119c0f6414f878e053a0bdc03b00862712002c03b00860914002813903b605ec160847e82f704e40bd81db0076010c1e2857504b227120bdc00502f5076e00281390076010c0ed89d105eb0f1412083f885d309040e242dd84b6090413442c1873a010c1c8842f08522c1458c824105de180a12cc2410c360d42002c0050076010c122c39b13b9076e1ce803b008610a44f0400d8b0e15ec0fb800d03d5001609c839d0076010c12289e1138a10a410681db000908fe106823e800b0e542e083f9166e0012122c139073a00ec021802313c2277c454883b08520ba41258213185508fe1098874827304e4113c03b008626da0edc3c7133105ee01d804313a105c601d89c28273045409c803b136904561978115056504ee1768171019d04e601d8043136e0e6c1e2839d0076076c09c82ed019e0acc15a89bd027613f209ec43308522ba209cc03b073a26f41e2839b03b600ec21485bf0b8216dc2f9813d056a04ec09c82d309fa0aca09cc03b02f626fc3448139060105ee1cd89b882770f1421485c3171a0e4c2c385bf0b6e17441ca84c3088e113409d82dd09560c4426b82b305a607ec60981f904a6089c1f284130742102456f413d878a00ec1cd84290b862e342e085f30726161c2df85b703b6010c1588c37055e0c441698b5f16b6304c0fc8245047e09644e084c305ba04ec22682f5058216842d186190852130c16e84a9027a05ec27984e90d121f3c2b741db83be0e745678ad3085216fc2e085c30b6e17cc5c681db15aa13dc15a82b1186e0abc1888ad705a614ca27bc47d08520c04223813909861a2427b8ad683b7077c17680cf06ea0acc15a8ad70622076a299c689027a0b72293c433085e2baa28ac03b007e25a2175c2ed05d62732289c20d179e1892283c3930422308208ac395065e0452282c20d179e105a280c3c509ff0f1c53544fd86220dd419789c10902276a27dc2b3022b045415844f9848e088a205c4eb07aa102a278c1c903a60462093cba5024e072408c428f91660a3c45e44d3807e00e44be44d182d2144c130449787222d3a232c427086a21a2227cad702fe2972224c3d703e50a2e1ca845284c30a0c1304257885a1bdc12b4037851600da203c833076300f4431436d90ba083442f436b839e217442f820d10c9073e0e783658422084c54341bd8076245a048c1bd01210c4e01d89788613010c4cc405f80be01e2181c04112c90bf62328a5f0576264a17dc40714c10bc614788df02fa22f2147c18302fe22d213ac08b00d90986092803282d7015402c830902d508ae045805483130ad4169836c80df01bc0cf8188840b0f0c1e28a7283bf077c599407d80fa0bf208ac07d022906e603e81b8825301f409440f580fa03d2011c07d0045000603e8000802f01f400b400f80fa003a0efc2eb00fa08141b28303055e09841b541db8786130c21285c50b9618242238449095105c60ae80c508ee0ec40b8844f060e125a076c39101d90736045871300aa05ae0b5806082bf0f0c1c94137884a0b72073c3c50455027e1218bdc813b15442ea80e707d61284178409b87820a3a04cc3c50b5d022609b855280fb09d4044807d0f6200f43ad407d813213c403e84d0813313c403e8099013a2fc416981cd013e0c440af409984ea026404d806e83ab097417d41cd865e0c4a0afc4f90076076c0ea81df039a1d5c2698762813b13c40ed8099039a02745f8815f00a513e601d874e89e3010c01d876689df091c079822289cf040c05b44d387a61112268c03b0ec104de5958c028113026404d81d5039a022409b4217879a085a1c6c5d301c90dfe13381fa84eb09d4189c03f062509d63ad80390ee5027e1bf809f01320e340128027022209d2094c129018e0704007436d841a2eda124c2431691038e24a80e306d904a60628129018d04ce268824909ca134a01bc133006d06f60de8056863b0c740c244e5858e0ac20dcc167037111ae0848bec84ab043c12a437388d6039208ac3730229100e144840302a1138e059839d07090bf60dd812d001d))))) (q (q (q (ReplayFast.packedGroup 6 0xf44d841418b362ff2082c1050b1e180a044c141027e022232cc03b13c912fe12183d3072612fc2bd8253185207921b9c03b130909ee0ef827a869710541b942c186960b0232bc87f085e21822b4c5691199195601c897a8b3f167c3c4432181e60c82329c3d307a22ab229cc0f30a71194601d899e8c9f10bc2118a5685ab108c49c40b78c9e02dc16a8ae28c9f0b54572464d857e16ca1c7c38f1261191e215842f15591916516803b1305190e2178423155119063fd81ec8c7f0cbc27d4313807e0c4a27bc4f7076d18ee0bf8b24893b18ec24e463d84a6081c14a463b885e10cc4b04637957e10945614635957a109455d463394ae109452d4631886610a44af45fd87ca17f2317c1030e4918b6549862b88562a52314c3cf133d189e1218c3a8c47248401d89028c3f10bc214895c8c3b0f4c42d45fd8bfa10942118ac88bfb2b142158ac686a728a401d897e854b10bc2198a48825b04b4152428d851a0d4a145c2c5051513961e88898869710d42fe42cb86960b2a164c39b059102761e1809c864f0c9c272422b85de080c115830d03990a565ab82948c370cc41ab8c36857700e44d542a38aee0a8c2e042b7856e0aec15c8ab28b7716ec558435797560d5c04045dd8bba294230cc03b1075185e0708a8e8be700f441945df8bbe17ca246c48d13a200ec552449f936a00ec544448d807a010c4d243cb80ca00521a3c3cb068e1232160c2c1093d01de03b84e68c2b10a453b461380762652308c42f1111182e5c988668c1300f44d44605954a00f44d2460384c62f5a156c25b07960ab2205c423154104561e2811504820b4c5a7428987aa13ac144840a8c032e4c4e445ff8072268a2fec42d084e2b122fdc427153d0c3e1e2830e8bf3109c46d45f7885a10d449d455b87b2156a2f9ca51007626622f3c3c70b91177e01e80431321177601e89908bb7083c0064545819a15122ecc0f317e50b3e16783ae8ba700e44d445cf807226822e5c24b112d046e0c5804d05a60ad408d4189831601340c48a528b8b00fc01c89068a8b03fc1e685448b7324cc01d890e8b670f1c1a8448784b62f4a10cc487043210cc512434784b60d1a2d8c3cb09190d1e07682b5068d061e10782ac811f0144047818681b3042406c40b980c202e22d7cb3707bd08be5e8822e82770bb409d45ad8a120c6a2adc005072d12ee12e83de89670f3c305822e891b096c1c98b5b0b0e2e9a156c1f71762160c15a8591180e0ac2145c2ad091a0a2a080c101055d0fee28483fa880b27f421489f2832f122c0cb84890ad60bbc20284ba832f15ac1778196890b28842198a0a889712142258a22890b10942148a1288f321342198846889710cc50743c9940210cc4f942a3854607b21b8c25b05410db64f7803b12c50d9e01d897086bb00ec416434785620abc18882d306d90c3e12087c0855300ec480425f889627ca10cc42f090902e602980b900ad06de02b80c906e104b606b80c30552122c1cc8489025a100410c409785de06dc04b830f08ed04ee067815d02760acc23c839706ce12cc12f42ff8aea0f22152c0d70ab50a7e06b83b705fe051214dc305055d05b60b68a0684630d1c37e823082db00ec4b6410189d60404183816c83d30e4414f81f905360a941ae81e8853f15fc2c18b450b2207a414f8bdc85970aac1654335866a16b4585825d15f916b6133826315d916ae12e8b7e88e70f0c53440738076244a037c06f00e5112e01d8964863f281c01c89a486330c6418f8a08867f27cc137c039132105b6239816d08f109ae0d0833e830309ac137416b85ce023c0b5417d82fa293422589f682fb06040be818315450606502817f143905f60c0817d14d10cce199807884b3033c17682588637165c18d4325886a0c922d2c039134d166e125859a866f092c19b45a187860f1c53c4337866e07aa2cfc6fd03c10f8e1e380f307c50fb61f6859d8b3a060c0bf8a028b3b1e444fa45938b26297a181c03d060510f621e81ea808300f4021804112cd166e5c082f68b33292c49680fd1451164e0218a4a8b1b05740e5457381a603540074455899a115205fc0bf04a603dc36c4571856a2eda2b4c3d1079e232a2b2c2670eee03a22afc3d102a605fc0444361885e16fa18dc57d06350d4e1a98250810f0d8404344d5842607721b9c0f306e50ed61ca84d484df09bc00b42ad858a0b7c1564325884e10c456342f1885210bc57f4135877604d41da41bf891612ec23b81bf06490b8e1718058851f0bc414788c9030223322adc48b07320aa41dd8291043d067e106819f16c90dce1e383728983108c2ee42bb886e0aea1b6c3cb16a104e61e8813886cb0d941b6405f8332017a1f5c3c707d503a61e680e887cb10bc1f242c1886a0b020d2c48b0732114c0d284c080c7092c03142898512104227ec03f11350e361e9838c85770adc15d82bf1515017e13f834900bd139e1a184fc88df099c27341fd878207f21d9c20302ba0e241d9846e8a73091c07d409b8206026a28fc099048e00bc2c6851f18a1140e07e850312e513a63098b2b09d10ffe29c83fe8aa70a34185c30b043d12c64508091807222d202ac09100a90bf60ec80b285f70bf417d8a76856f269c4d682b713410a2e258828a8a8f0014428454182d60aba180c42311720c0229fc851007620c2149c2870526) (ReplayFast.packedGroup 6 0xec44f413f8a7e01042ba85af04be0cfa05fc5b507250106136829d008207a42ef84751892083c1c880bf09ee00ec5528243052a2d640f281c504a60c442bc893316ee153c2f886d8817f083c1c889a713a213dc04481e5121e15dc09f80be83d309b414e804107ba11d2020c0410bbe07a4107831883d300f421a89a503d22282020c3190472010214ec29d07be11d630c886287bf0a7418cc0430be50a762ef826d053a0c641e984ff07bb08e427b431983e20c641ee803b08e90f762ba88a886330f64006429d8bbe0f1c021803d0aea2282136c29d072203bc3158631156e2354431820f0c662a941218b59052a07940e284a70632094c2bc83dd04da1b6214ec5df053a0f7c55b88d510c60f442bac57509e50f7e14e85df07be0f4432c43df853a177c01d85f70bf10a7602185fb008600f4450883306a20a745f4857f168a13ca05fcb37165202fc1ef4633841e131c55880ff0b3518c631584330cb118ae21884350b1d17ee01e86988b4b010427bc4f70b4917e641d828513a117de41d89e502fe2c9400683d713bd0bee17d85f4845b0bfc52b413d827a2a542128a90831b09040c685770af22cdc2c88be917a208b22edca4f050a21422e7c1cf03ca261c46b45af877e16ba0edc3930af6170459b863d03b6215a2cac25d0b2916d633f85da8b5b21a4212886c8b2b090c150454384ba098c56844759532218c1428aa487870a441db42df953210cc57d42898786216a09bc241026e16545ee4195842613540ca81e48003077c4688a4d153e2a5c23a842301ee03fc5508a9d06aa040414482df0001109e25b83e70582109c120849b012f167c0a680968a0b083455588d3149e14142cd82d301fe0404553452f81ee166a289c243041a144c5e88b58813f15ec5a9809e880b0ad461b84048a5b090c12c451d8bee24ca213c427086a10a458245018bf223520f4c24303d113ae3458ac089732ce45ed44758b5a0bda04fc243187e027a1e0c0fd0d510b3e1f080230789047628080230781014e0458052817b083427580bd029a2e5423a82d308f604745ed40bd817a14bc2a182d30b6a0b3a25bc4b70bf62a6225bc43508522be2213caa9084e2a921f3c3e7155d12d655f84271561126e232886287670ecc22eca51084e295a226c633086610a454143f7889a0fda22dc68f086a1a421f9c3f315610ebe0bf843e86b705fc0a74211819a084442483af05a60d6a14fc39b053d0a9628a85ce83670e7422d412388ba18aa077c6650971032e33784b6813b0a9424d40878c6212d200fc0f30139001e01780fd0a3a14b45bc8509000e007c00d8c0312e6048c06581b301de021a34fc2f717120faa299c3c306a108561c3853304291a761e988f487830f041e38a748c5318a44cb469b807a18761e1899e879f1a6c1e7861c8d3722041e8885286ab13ac1aa82b08b8b171448d469993620f444c845d38ba6282a15dc2bb141905ce295817289bf137c27645cf8b9e280a34bc25d01311a56217843513c50b5616a893a8d272ff446a445f91b6109446f43c5878a117a2d2c5a514111a361e38a50898b131434642a9807e0aa21f8c3c707e11a462198b088ad710d42b541b7966e14640db468198820aca2d7c6810b5e1e02347caa508622ab2346c3c1154d0fde554842515590c9619283f68d1710b455846098c122aba344c3c70786296a343c863086221b2238c4711549114e431842d10d50ed6219892a834b122c22981a5026506de0fc82d3036d0ea621a842f160d0d561d4835507691a1601d89148d0710cc4f545af84a616ba340c32f189e0dda2d7c5af0aed185e02186188acb040c133856503f6019c5cb43cb8a460f2a2b8ca950c2e2a320c5c04d0ae2062a33fc3bf0c7919f621a8429110d0d7601f835c8cf710d42178954895b10d4256467998322a2a33bc1df0cb117fe2ff8a048697092c081834a8c2b00ec452461386121776526830903be1772184c6130076077c18443b3886a185203dc3b300f519d619788448ce70acc2b882b08ce3237421188da8677014419d82b28cdf10bc2198a848cdb00ec4e7466b807600fc4b54669841e199e1ba8571186d191e3238667155519861e086608ccf191c2198b0e84bf00fc12f462b8a4e18aa0e3c57503c105860fe8161038d0fee12d809882570f0442c403787f6179a015c38302550096088808b0056009401b80c28ccb10d42188a5a89ef00ec01f896e877313dc1dc4663808600ec4ef4661878e0f0c53f4317859606fa16cc2d9062d118e21a846287ef0fdc55b84251565197e106820f10f9116e0a4845a8cbb277402189a8861b0c34030412b82561b62251c20f0486128a006c20f0019196e19783148c7b083c23f436f858a0dba156c20f055903be0778c0c8ae30b4c2b84621841e099c3654389865e08ee1ab82b0836f05740db8388847308ec11c8253047a0a82127c20f005e099c081824e82ab0554389453d8dee0f7a29bc15d05da14f20b9c54f0b2205ca1ffc26702060ffa259c43302fe13642594203898603cc0178620812b083404a419f8726161c2bd819e812b080c04a4469842214da006c00d07250bbe15c85f4825704ac596420388d217d203dc20305de057403d402d805a2cb22b5c433111513762b5820282e705cc131810309ba03a22b5c63d0ad5180e12189ca8b1f)) (q (ReplayFast.packedGroup 6 0x214440b883310d2219442f8863057e03cc12584b900ea0b4c1ba884680070004003839b073a000c0ef8041102e010c40f4041800e0e741cd80010006077c002831310a1000e001800510a220cc32688688007205440d8811104620841e382bf06c50006031800707360e740208087000207c40ef84270766140401180030969000600088a111a21404334809080030e44000845d149a294c07a8513149d00060e7839101120004339811b0cd20c445ac85d30c861412000c0f50001022625b82c107ce000c06680bd0969021e020800707360e7404481df059e021a044c04100c6001c1cd839d039e025c4c88a4d0bb6022407a803d0d19025e1ce80971142234446d83c705fd025e1cd81cf073a0c4c1e383930c7a15ec54f8163134502260ed82fa80c7001c1ce8063000a21b42d68817106621a415f853280c7001c1cd839d072a0104344806303be0c94043c2b707561b5412588d680c71a24031844d132208b45264063839e1a2403185fd0c6a117c07980030b36033412583370a0618dc07b81e10b3e104c0438577029a103459b85bd0422094c1388295152d018e0e783930bea15ec15b85cf0c7a2a5c0e288d080830014003c0070082018c044809710a2205c419885f03be218c30584af01fe21842208be0812f0e4421a842f012e077c42a8889103e12bc43d824309b9025e40d887510ee091429688728113018c02080070112025c0ef85df095e077c34981df0c0a090c26e82c10b9a000c2754097949a268c17588d113460e4454b8243007a2a6401c8a0504b230dc30d8aa1056a24bc21180ed01fa093454f823101c22a6a044c09703be177c04b804103be10bc21a8391011200ec27b89e30456243a04bc04100c6001c1368615085e0e440bd8171048600ec12c89cc80c701040038063012e1a1c0ef885e812f15ac21981df10f1018e0208007020a04fc0ef80ef04be025c22d8023032e0fcc001c0ff01e6166c031800309d1025e121809684bf237c21888d4812f025c0cbc4310b1d025e0ef83250396065c04b83ee827f0e4452688d11546268c23182df08562a842968a9700720d7418a4105886a10cc33b84330cd900ae01580808083010400381051066217c0ef83b0820b001c020810503be185a082c03b106d010600380410bba04fc020c041000e041414e81df06121a4c01181df063e0c8401e825e86432abc2a28ab0863f077c1ec848906270adc2d94309800e0104082829d03be1a4c0038041020a0a740ef84bf0c090a764d1829d05d700f407a8a98853b234454b83d3061104160208105095e077c14e818c820b001c30a8041000e0414136c0f502f504160bd803b007e270c4b5861b04860dd448582eb020a1802020c007008209b445088d103be00f446a426d8c2a077c0c6c043188d01060208007031a09b4329831303be181418f8603134d0c7e0ef86050486194c1ee43138ca62a5c184c4a7134509b6136829d83be010c01d84bf13a109b601d835b139d06360c681c503be008c12f803d06422ac212fc023064226aa0e2caa313460f4401e8039153228141c485d9125d06360c6803b0046077c02189e50c76277a0c6c17b0076273c01f896b065e0e2418a890b0abe273209fc007061101063098007800e0a74003813f008207140c6853f04be20cc43082430072211c1ba861b05a6125c413425f8722022401d803f104a186c416418d8722063443688610856090c12c886a838b03d40c6886d106610ac43580390cb611e20c6c4330625001e09f8041000e07140c68669096219a41ef418d8722097c0c688d284bf10cc01d88b0838b083c08d81c503d322840f48090838b10cc0f4826c800f083c09f83910082001c334811b038a19cc1888b59063d07161c8842f007600fc4bb852d02d9001e107813f072201040e2825f078219cc1888b5907ee191c4d287ad0f5600e40b680cf05da0ad416281ed039a15f4003893087830e44219803b094a14b44ed425f841e097c339832f06ba00e44d88425085626b44d784c7019e0bb415d81bf056a03fc11889a886bb0cbc2258219098e033c17682bb037e0ad407f82310909097e1c88433011200ec01f8919071225e20e2c391019607144c8825f0a5a293a12fc20f03d200e41e441e9865e19ca0e2c4330ca104fe0e2829d038a04fc02081e901ea097c43083d304862e4c612886684bf00ec01f8839105a0f4c12183750c360b4c5a7882483d314fc0e2c13f008207a40e280f504be0a14469425f80760f7c453837506620c5430d82d3115e22440a9c153078107a609f804103d2097c1ae83c50c790d7602682b50b65097e31e83cd07a6046c01d8b9313a907a609f804103d215d407a8b93098907a6107866704bd04fe09f81e9053a0f3c29f835d10662184253c24307bb0d442f380f30096149400a435d80760d6c42141e9827e01040f483dd06b90f7e01d84fc87bb18f41e8869c86bb07a409f80410ad218f20f4c1e9078e18f402041e9827e176c2ba803b0c5104fe0f4813f053b204401d8816827f07a409f829d067f0f4443683138076210a14ec13f03d2010414e8833062600e4423431387121764413429d86ba0cbc01d884307120c54412855f108109b601f88bc83d304fc02081e90b5e0f4413686990072284a136c3d10b5e0c4a0f4c0bf008104fe09f81c59192) (q (ReplayFast.packedGroup 6 0x8fe51580ef109d069606b839d025a0694182827c846f077c192421d8b02076a0f9c1db166e1e040f9832f04a608f40fd856704e1056e0ef892e82b305640ad800e83cb079440e887b05720bfa0f2c1f10af608dc40f888303ca0c0411f416f843a05ba148c9d3138e22ac41e84a313cd0846148841e826308741cd80d70772136c108813086530e1c249421d87360ca410e84db02890bbe4308a8905de2692073c44301cd0d76269836c86530354194405586ea015208dc5270c5903fe08d80fe86b719ec28e4355895a13aa1a8c6630b750cfe1d48470866b0e7419a433787b206c211cc1cb066e10bc552823914110cde5838239143d0cd60a4845481fb03f422943338ba600fc1b342fd8002301216dca9b153e23445508a87152e0d9421182da81a7034c17e430b81ae0b242a983b686070b2418583b685b7090c0f040cd800225fc417889d0bd212a410782db060603344c24329843a0eda192c0011455021e10786728007000c0434321800615d20e3c003038d02fe00180be801b000c006431f800611a2189c0030811067e001819e8613000c23f424980060922181c00316b10a8e00182a28603000c31342ff80060d4217dc0030be90bbe00182fe84b3000c12c42eb80060cda174c0030f810b96001836085bf000c26042d580061382035c00300d50b3e00188128553000c25e429d80062cd212bc00304ad0a5600186068513000c230427b8006111213cc00307f1029600180a484e3000c36a426d80062d3a12fc003171d093600185c8848f000c2df42338006170a118c00307d108be519803b131508b6001853c8457000c17740e5800618f2018c00301e611840f785790a42153c6288beb01ca10fc0188169035e1552113c2270c9619241d08638844f089c38183a50da1089e1d387e484230e1c2498144840b00ec49940db81ae14dc06d41f180060e4a06dc0c301b606d4278807d077107860018bae82df03540b780b283b7000c2e041cd80e60ed449241bd83be24bc00086230a6e01cc496849d012a24d20c3c187055217120c3c00300e6000431181870a6e12740de803b188a24220dec00300e600043118537093a061c622892c830f01cc00086230a6e12741c7832f05620ad40c3803b125a24942d98892830f242448285b311210406342893880ab0154159407383be0e8c0808073030e16c407a838e830f040407a81df039a07840ed81bd0442000c0c38826837b073421781bc83c3253c217893083b707344a4842f1259073629b81cc820303d41ea8b9303622e2c0ed81e103e20834102810105a607e42bf8b450c4a00141af42058c3e0b520f8c95b085224d20f0c1db07aa06c407a81e106d225320f0c09503b7076c198846c83b7000c5c983d50362250c5c5894706aa0acc4a482d30846141c41441cf80061054079824b08c107360008622812b000c04a417183be2e4c579412f821609540078159025d037e06f84aa825f09542b980c480e701cc49b412b823a04bc5f7411d8db208cc5f74003878e04ac00183ad03be047402183e08007000c0958171038b008c2ad8a4c82e3000c330802308e504ae0b881c50256000c2c982390606156c52841c581ea000a0cbc10f03fe14ea001c003078905ee51b803b131d05d6000864482e308141df8171078e05d431f83f082eb00e430e4171878e1a6c2d0412b82560cfc144412b82560f1c2a38b9282570f1c095415386e628ba067c0cf136e010c4d0414797260e741aa40558652015209fc32f012104f63398105841e0412050c3330585018603080a105ca11da003c007160210ac57f41238732131a08dc435085e23e2082c86b085621b206ec39d028e037405940998076026207fc8d5085a237207ec4350c2103be10782e881db09742c48597045e13d2067c03b0cf103361888672817b10a43414099807a2aba04bc40b153d024633585fe810f23bc18088f280eb14942848065802a018e032843e808303ac059402d83f207ec19a820d109220a42a1886e800f108c2128b02800700ec22b40018002000c42e8001000600ec41a40038006000400380b5119e19e4152804101ea186c0164041816a04f40918a93019e0c5417682c5065e0734016c0751511001e0018435000209ec0018433000200ec00389c08007000c016800100c500b60168003800600044d088cf00822a2401e80f51515010605a8075054a186c33c402d8006000400340038002000c0168679152a233c52582a507a20e242ec892c805b000401d80430a2a264c4db80411381000e000802d0006292a016c02d010e000454a88cf152213bc544408985da1502043c03b005a00044da89bd114613bc4e0402d805a077c000867900c7077c113402d800202d401682a5000e19e407a80631511001e0038002805b000405a82a5005a2a1c5258a950cf2018c544832f07122e2c1598315125a0f5c1698a9307fe2a3a031ca4b119e018c03aca4b0b32079c49640638476022c1888541054e0b2c0ba827504f206ac0d9402d808600ec00189c1114626cc4db83af0aa2148c5a9802d136a01061978389062a24242af89be805b091c04c869718a2094c0168908800f00ec0218515136626dc198861b01ea0dd418a8909136a0b4c0a989be800700ec4c94001800e0e741cd80630002000c02081df0cfa126a020c465000a) (ReplayFast.packedGroup 6 0x132a010c0110496004c14b802107d617542eb857b0a1207ac21f820b032200c2010c0210096017a010c19901e6092c0248c510042011417540498332092c2908579009100860cc824b004201260f58045841600c60258345014100860cc8345049615e42bd854f003e10fc250827902d217ac02e804b00f10046079824b002607bc14485770af215ec5a28b370a42153c2e38c510022005417b843f07d604941418199069206bc010806f075e007c250800104f205a4018856d0bc217ac2f685e509a2156402e85490a1a006403c8049008a055c068816509060bcc17c81f480df066413f80658c1a018e2ae801d030900860cc806b05ca0c7413f4013804203cc125801303de15e4290854f00c9004e01080630496004c14b82b5055e0b4c0378bcf03d501be037824b01e6082c03a85d707d601dc2918551087e05dc01c84e680ef2cfc03b801480eb03cc03a406f849603cc21182cf079600da031c02100c6092c07080850a6e038c2a8857b013e1894037833710fd038e1f1886a80c7092c079806281c3021429b8021002603cc125888f00c713cc1078579087a153c03140858002004c0bd80850c8a091400e8a34810b00841218259146a0c6c28483e28043000432a8085004200740c4824b010a007429b8a53149e29640cf80e70c9e096c0448a54810b008400e8337149e06c442883d5055a2952010c01d14b6004e14b80e1030603cc125843f0a9a15442a585290a4615ec2e880110026005459f841709e607ac0f783eb04be08c414083450416130c09282c30b52169c2d185310a1e15bc130841b04ca0214081802081c3007413740db8002289c29b80cb06422142001c00311e103361778aa8817b007411b402b893200aa04ec01d1495024e21484231469009e1978a72802f06d40ff82e705c2014400b82930592024c2018026812b0a3c1258288810f02a41c6854f0cae08ca040c3810706087c20f82c880df13cc446400f82120434007402d873a131a015c64501ea05ea00ec087000200ec0ef801d1302270c29b89b3139a10bc1b4401d810e025401d801d06220cc4015802d00de027429b89c1136a26ec04089be813b00044bf406f80760254043802b003a0cc4188800100de05d40bd89890866121a037c03b012a021c015802d003a0cc41888537094a01bc4ec89d513b613640bf829480df00ec252806f048622c445788ad0103096c259406f810e00ec0ef827917ba0a442cb81ff0a1203dc27280e0805b266c4cb8993005a0dc4418402b812a00741988311010e00ec04480bd0056265c0168b608057025400e8331010e02241888001005601bc0ba817b045e05fc09b406f805600ec04a801d0662021c04480bd065609540858537013a13b409c80f703fe047407c867f03562092015c03b012a0074198808701120c444e089bd02fe106200ec087000200ec18a801d02ea03344c6401d8076021c04a801d01120acc11d82d3030e00ac27a826d0b0600b40b989bb048622b2016c9930486227a015c997136a229c4ea824f1071007604a808703be0074016802b077a0202016c03b000a021c18a81df01c6036c21781f10b0e30bc016401d812a00ec0028087062a2e4c12a84a500de020c04581c3030e08cc2c8801d107220d4408824305d100760f88587003a00bc45384bb11450076119852b003a006c129825d01ee26d433f841081c7276445789bf1082165448b40878076025407a832f062a12940ef8087132a273c0bf814f1149021e01d809501ea0cbc18a84a5071204ec04380e3104a2104421883108de20fa09dc001132625fc41a89c1121205fc14e862f01ee26ec0ff82d71372094c18f4095827604f4000803b007e258c04a8333066e14dc4168515043202fa04ac03f007604ec09e8515041a02542198673065a25e209dc13d007e05b401d800112c604ec4bb842f105a0a1428a413d807600fc26b40e387ae07ca070c03b03be273c01d89c1108622c4107859a813b00040bd853707ca00ec0ef89cf0076270442188b1041e19fc0f081f30486276a044c36f01120384244809d025e04b406b81ff118a0cf407b840101d606a416481b3040e0ad4071816b007612940ef81ed0af2153c2c880a9120a2654187813c82d705ac32080a882d7077c492885101962934077813d83be2994465832110a5038e24f808901c2027409780d7067a069c46281ff17be03dc0ef82a500e20c440718993134226cc4e0890902fe16aa071c03b10ba24b452581e7119d02760008353011203840ba80010482096404e836881130004044835d02e202241ce813b025e09545c981d10292038c22c8341056a0b1c19e816b030e09cc2a082d30596077c04881df027a00fc0b6829903a904f609e81ab8626197c184416b8222075c0b5833b095505c61528089873a077c044812f172607440a4853701c611645df81ab04d609d4038831102e2046c24f823f037a0c4c543423f847e09c60ef844f11c20a9c52e423f96e6061a0b8c089025e05240e8839d0a6e038c5df81ab08b22e4c135807106220ad40ef84810c8e093417d85090cbe2a5c0b888eb075e2992044c00106a600040ba83270bd208fc31180810116186c1888089013a2d8211fc00102ea17a40ef823f04e205ec1ba8331028e0b4c1368369085e2912138c00106a6077c11f843306d1)))) (q (q (ReplayFast.packedGroup 6 0x3dc08980410029007e00c85fd0006005c0ef8395015602bc0cb801f09da00a427182d303e2161c00e82db019a0c4c42581f8805717f400ac24d0a12007405480148053005c0ef8214800f00642fe81df000e0b6c17a8115126900560ef8a53149a29644c88a4b002a295a001c003014e0312001c0b10005001e525885d119e2a4449682031529000e00c8017172617f40b3814b034607640dc814d02860e5c2638229014e044420083b9005a0c4401582af056a000c0148b6b003a0332001c1df000e0b6c001824904e100ae0ef82d300a200ac0368090805b005c26381df056601c416980910057006400b8b930bfa0874014c019002e2e4c2fe801d019a09740c34021803a0b6a00fc37b05ce0e1200cc017005a0222003c1df000e2bb45788aef15e6091c16f847d098616dc1698467088d005e0148001002e006400e81b5003d005e00b8029003a000400fc8bf002628a200bc01903be005c00f802b028a0a7c14d8020805703c4247838480430514018821e802f00642448017025a0a2c0d24017803200a400e80d7073605340ef801700660cdc010804501ba013c19e822900fa0b24185802b076e0a1c23d8451046a0abc19782d3030e0aec2b28267142208642c240458032035c09380c280670064014801d002e12241ed80730932077c11080d707360084019804501d2040c10b80eb01ba013c19e822900fa0b241db8207061a11441fe8055056230dc03382d3062209ec0b64045803200a400e839f0ae2004c46c4033805200742a68509166e03b40fb8a89041e218200bc1df0032035c1cd80d902de07fc07b800f01020cf40ce81a70352005c075827503660acc15a83110066006419b8029003a00840548551008a0aec430825b010d0086014801d149600844644045805215ec1bb82a480670114152801903fe03dc05485510af600cc20980ad05910116014801d1496036c46440338052007415280a9012a15442bd8037020a07b2014c029017a06d400c4029817a14dc05e8019003e12240ef80290056054411480688057035c1cd83028053077c05e801901ae007c018802903a6030c5d2804f08a20ac409f80190912077c1ed8331012100a600c80bd003e00a4015403181ae0e6c1e181448057077c05e801901ae0e6c059821b03fe06ec5ef811904ea0242014c14902b1007e06b839b0262034c02781670772007c194841e803f0ee410883ba8033007c00e801903be2a1c4688a9d153603cc12581cf03fa0ad42ea85d70562027c2848a97087e03d4197817c803f007400c81df149900660148031005601cc00f8019003a077c5468365013500ae0158537006200a400f80190236061c0818267016d00c6014801f003200c400e8a8d119e2a5407980f5151205e40b040318052007c00c80310856007454688cf029e14e42ce8389151100c600e802b003214dc549402b8032000400e8a288053006400e8a8e804f193c52c84291501007e04e80198026006400e88d680330834009801d11b20b740f488d2802b0834167857b02c5004e01080f3003e092c0098223004e02d40148429005607bc14485790a42153c2e38c51002a0bdc21f83eb023e0a0c0cc81af030a158c2b0850b0aae143c00c8033020e0fd415040198506085c00c8269067100ae21480f3049610ec15e82bf0d3e0fac2ea85d70a46142400a843f032206bc288807880530084079824b003e088c00985e7006e0bfc05285250a120af415f84c9002a0bdc03c81af00c614d2013c02101e6092c00f8223002600740008a3700560cc40108029003a007c00980f30496088c0008a370056009c0498147068e28c2014c021003e004c014801d005700044f7402981e6092c1118027085200040158a36804f03cc125822305fe0ad461b800102f5008600f843700260084188802704962d8424084050899009e0108013008a0c8433a885280430ac412582b503de008400f857b059e096400e8a588043007c12582b503de15ec167831514e203d40af8a84803f092c0098011004e0ad40f785770af22cdc2c8801f13fa00c40108a6f05660b4c0fd8253046a00a41688250804300441258027056a07bc2bc8591003e004c4fe803105d20d5c080401f8496009c15a81ef0af21644008801f044a0b5417483fb062202240098929047627ea00fc01f004e092c15a81ef0af600440098049055600841968123065e0c5c500806b13fd00860b68021066201ac5388089037d012600f802704960ad40f78577166e15ec0088049003a293a024c123003a295409182b305a60e6416382c507160dfc0e6818101ea08d414681350916032a00fc02704960ad40f7857b0022004c024820d0096007c53682b301ea29f403582ed14f5012e0088013009208344fc824b004e0ad40f785790b220b5417483110476249a024c24b004e0ad40f785790b2215dc59b804905aa0c4434040498496009c15a81ef0aee2cdc00880130092007c3404049849600440cf80130ce601160228021065e10cc527404582da0cb41e440278022009a018c311065e0b5453740278026007406d8c3713e500861988026803f29b419789f88023092c00980f30022008421e80150412083429085230aa2175417b843f07d608c40c983430242007c20d85e30c1e132c2508232803f0d0c2a882f7087e06bc0c9801f00ca) (ReplayFast.packedGroup 5 0x1ec07b8083038204a408b800f0046007400c801b0632084c0038bfe8033031c07b801b000609342848019003e079441d401f800607c428d84d503190076001801d12a220ac2e581c6803b00541268509015200f40798890801303140048359000616e2004c0030026032400e801f041e169401082d303f215fc28b81dd0012000c5db80471151008606b80d50192015c02c805b011a00242b9851903b60184007401f800611d200ec0130632083c12b8043007a0a8c0db89ae8037000c04c865c801f000c16081cb066a133424a83070365001600080170006001400d85a502aa014a002c01b000a00740a4800f04510076002801b0296066c0d1827500390016001800501ae013c00d81ff001e069c5ef82750b490016001815d003e006c2d2808b004a037c010839d000a11ac20e82cd056e0b04248860905f6081c113402181660304255401f8006169400f819d034e09d200fc01b001e04ac00ec0030b49006e06a8c268033000c00a80a901e6235200bc003019d000617e8000801b008c1eb800d00250006001800102a5005600185de8027000c16c401181ae030c10084030591002e001893311aa16544314007805e07740c7801a8007000400e80031452000c45f8013046d000e29b80170032000c1cd80d717262314003801d03be2a8c4688a4d10be2a7c0ad8a870496130c2c581e307d5001e0018019002e0e6c5c98007003a17f400b8a9514962a4446780f3006e088c27c83ed047a112454440078032005c001839b172617f406b88c5000e0074009889301de02fc4694007803a004c40b40038032077c0018007001600741b5801103c2062c072824110c1004600c800700160074126850903be0dac5258a91151a233c54982f70bde0aa2005c00b085210bc573801311fd002e01386710016108c0088a908017004c54940078032077c00382f1012d001e00b800303be001c00581c514c9002e0018007049a142400580150032077c00f82db07c623aa00fc1f10af6077c026803f056a0dac0f64015802a077c07a88ea802b07c42bd81df05fe092c15a81eb186e0a62005c1df01ea2b2a003c01903be08940104003802e001c00180c50156131a001c017000e0f5c27d8017000e0cbc1eb8197002a002c191807f00320d3c07c80f7000604bc0d680eb003200aa00ac0bb09bd001e00b8007118a075c08884ab004a023a003c019002e042c2fe81df006a005406380c5021e03540518573003a0b6c0668007099e0d3c1a681a1070201c405c4015803e005c0858035000600642fe81df003a0b6c06680150186028c00384cf02660de41c181c909da108413b840e802b)) (q (ReplayFast.packedGroup 3 0x2400a800300220e740078019095e17340ae835b01fa0cfc1aa82630a3d0066001858c8023000c0ae82c0801f000c0ae80fe8013000400b800500060054004800f040e004400c80f30496006c41d888301f6221401181e48037084c00d40198012003c10380110006207c10988f6801f002400780031891003e12581e080130d640048023001e010c01e88a1002a006c1a589aa801f00440ff820701ee005402181408013000c00a800903fe03dc021803d063212340f388a08013006c00a83190426002401e80c90086030c29788a0801300f402188a1032a2692003c005002e000406280c901aa035c00480c705c6) (q (ReplayFast.packedGroup 2 0x4c005820f0006185c203400b8006004c007801102ba006401d8863002a000c00c803b00722354005824f04721234006835080330054001883b134e1a54310822d06a20974006848c802300f402182570871003e0018013001e05741ad400f80060df40078359121d003e001822b0409002600380050002) (ReplayFast.packedGroup 0 0x2005c00280070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18748 : (runProg 6 (evenMask 217) (s18748,get4 s18748 0) p18748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h66 h67 h74 h75 h82 h85 h89 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have u11 := (R u75 Z512 75)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s18748 := ⟨⟨⟨⟨⟨⟨Z159,Z6668,Z159,Z159⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7433 u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2817,Z3863⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R Z6862 u68 68),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u48 Z2048 48),(R Z7685 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3061,Z5508⟩,⟨⟨Z1163,(R Z7038 u74 74),Z1163,Z1163⟩,⟨(R u112 Z2274 112),Z7795,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u112 (R u96 Z3310 96) 112),Z5845⟩,⟨⟨Z1485,(R Z7218 u74 74),Z1485,Z1485⟩,(R u112 Z2477 112),Z3644,(R Z6408 u89 89)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z6725 u68 68) u70 70),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1869 u68 68),Z7478,(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R Z2892 u118 118),Z4811⟩,⟨⟨(R u82 Z920 82),(R (R (R Z6906 u70 70) u74 74) u89 89),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u9 Z2090 9),(R Z7703 u89 89),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3112,Z5658⟩,⟨⟨(R u32 Z1210 32),(R Z7096 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2318,Z3375,(R Z5969 u68 68)⟩,⟨⟨(R u96 Z1549 96),(R (R (R Z7238 u74 74) u89 89) u98 98),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2645,Z3707,(R Z6484 u85 85)⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),(R (R Z6762 u68 68) u74 74),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u54 Z1930 54),Z7598,(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z2959,Z5387⟩,⟨⟨Z967,(R (R Z6961 u70 70) u98 98),Z967,Z967⟩,⟨Z2158,(R Z7728 u89 89),Z2158,Z2158⟩,Z3158,Z5747⟩,⟨⟨(R u9 Z1273 9),(R Z7130 u98 98),(R u9 Z1273 9),(R u9 Z1273 9)⟩,(R u48 Z2359 48),Z3467,(R Z6068 u70 70)⟩,⟨⟨(R u96 Z1606 96),(R (R Z7256 u74 74) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u54 (R u49 Z2682 49) 54),Z3767,(R Z6533 u98 98)⟩⟩,⟨⟨⟨(R (R Z617 u68 68) u74 74),(R (R Z6831 u68 68) u89 89),(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨Z1992,(R (R Z7649 u85 85) u98 98),Z1992,Z1992⟩,Z3005,Z5471⟩,⟨⟨Z1044,(R (R Z6992 u70 70) u98 98),Z1044,Z1044⟩,⟨(R u75 Z2219 75),(R Z7756 u98 98),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3228,Z5794⟩,⟨⟨(R u32 Z1431 32),Z7172,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2410 48),Z3594,(R Z6198 u74 74)⟩,⟨⟨(R u96 Z1656 96),(R Z7275 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u54 Z2750 54),Z3826,Z6588⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6700,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1819,(R Z7437 u89 89),Z1819,Z1819⟩,(R Z2834 u115 115),Z3870⟩,⟨⟨Z748,(R Z6867 u68 68),Z748,Z748⟩,⟨(R u112 Z2064 112),(R (R Z7689 u89 89) u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3078,Z5563⟩,⟨⟨Z1180,(R (R Z7043 u74 74) u98 98),Z1180,Z1180⟩,⟨(R u112 Z2281 112),Z7802,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3328,Z5860⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R Z7223 u74 74),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u112 Z2482 112),Z3651,Z6424⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z6738 u68 68) u98 98),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R Z1892 u33 33),(R (R Z7578 u89 89) u98 98),(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R u49 Z2902 49),Z5183⟩,⟨⟨(R u82 Z924 82),(R (R Z6910 u70 70) u74 74),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z2104 u33 33),(R Z7709 u89 89),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3126,Z5700⟩,⟨⟨(R u96 Z1232 96),(R Z7114 u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2333,Z3384,(R Z6000 u68 68)⟩,⟨⟨(R u96 Z1560 96),(R (R Z7242 u74 74) u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R Z2649 u50 50) u51 51),Z3715,(R Z6500 u89 89)⟩⟩,⟨⟨⟨(R u9 Z465 9),(R Z6784 u68 68),(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u54 Z1936 54),Z7632,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R Z2968 u50 50),Z5399⟩,⟨⟨Z989,(R (R (R Z6971 u70 70) u85 85) u89 89),Z989,Z989⟩,⟨(R Z2183 u98 98),(R Z7732 u89 89),(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R u54 Z3176 54),Z5759⟩,⟨⟨(R u82 Z1351 82),(R Z7135 u98 98),(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R u48 Z2364 48),Z3515,(R Z6089 u70 70)⟩,⟨⟨(R u96 Z1643 96),(R Z7261 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u49 Z2692 49),Z3774,(R Z6541 u98 98)⟩⟩,⟨⟨⟨Z647,(R (R Z6836 u68 68) u89 89),Z647,Z647⟩,⟨Z2002,(R Z7659 u85 85),Z2002,Z2002⟩,(R Z3021 u51 51),Z5478⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R Z6998 u70 70) u98 98),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2229,(R Z7767 u98 98),Z2229,Z2229⟩,Z3236,Z5805⟩,⟨⟨(R u96 Z1444 96),(R (R Z7192 u74 74) u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2431 112),Z3614,(R Z6208 u74 74)⟩,⟨⟨(R (R Z1733 u33 33) u50 50),(R Z7290 u74 74),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u54 (R Z2757 u50 50) 54),Z3830,Z6608⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),(R (R (R Z6714 u68 68) u70 70) u74 74),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1828,(R Z7442 u89 89),Z1828,Z1828⟩,(R Z2839 u115 115),Z3875⟩,⟨⟨Z774,(R (R Z6884 u70 70) u74 74),Z774,Z774⟩,⟨(R u112 Z2073 112),(R (R Z7694 u89 89) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3100,Z5585⟩,⟨⟨Z1193,(R Z7047 u74 74),Z1193,Z1193⟩,⟨Z2295,Z7819,Z2295,Z2295⟩,Z3337,Z5869⟩,⟨⟨(R u32 Z1522 32),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u49 Z2499 49),Z3665,(R (R Z6450 u85 85) u89 89)⟩⟩,⟨⟨⟨Z365,(R (R (R Z6752 u68 68) u74 74) u85 85),Z365,Z365⟩,⟨Z1899,(R Z7584 u89 89),Z1899,Z1899⟩,(R u49 Z2910 49),Z5303⟩,⟨⟨(R u82 (R u66 Z929 66) 82),(R (R Z6916 u70 70) u74 74),(R u82 (R u66 Z929 66) 82),(R u82 (R u66 Z929 66) 82)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7714 u89 89),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3139,Z5713⟩,⟨⟨(R u96 Z1242 96),(R Z7120 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2340,Z3399,(R Z6024 u68 68)⟩,⟨⟨(R u32 Z1576 32),(R (R Z7247 u74 74) u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2669,Z3756,(R Z6506 u89 89)⟩⟩,⟨⟨⟨(R u75 Z557 75),(R (R (R Z6818 u68 68) u85 85) u89 89),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R (R (R Z1976 u70 70) u98 98) u118 118),(R (R Z7636 u85 85) u89 89),(R (R (R Z1976 u70 70) u98 98) u118 118),(R (R (R Z1976 u70 70) u98 98) u118 118)⟩,Z2988,Z5413⟩,⟨⟨(R Z1012 u18 18),(R (R Z6983 u70 70) u89 89),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z7737 u98 98),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,(R Z3206 u118 118),Z5771⟩,⟨⟨Z1369,Z7152,Z1369,Z1369⟩,(R u112 Z2378 112),Z3524,Z6164⟩,⟨⟨(R u96 Z1648 96),(R Z7265 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u49 Z2699 49),Z3810,(R Z6548 u98 98)⟩⟩,⟨⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z6841 u68 68) u98 98),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z2019,(R Z7665 u85 85),Z2019,Z2019⟩,Z3044,Z5495⟩,⟨⟨(R u54 Z1104 54),(R Z7006 u70 70),(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨Z2236,Z7774,Z2236,Z2236⟩,Z3264,Z5812⟩,⟨⟨(R u96 Z1457 96),(R Z7196 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2435 112),Z3619,(R Z6304 u85 85)⟩,⟨⟨Z1765,(R Z7413 u98 98),Z1765,Z1765⟩,Z2795,Z3847,Z6628⟩⟩⟩,⟨⟨⟨⟨Z310,(R (R (R Z6721 u68 68) u70 70) u98 98),Z310,Z310⟩,⟨Z1850,(R Z7452 u98 98),Z1850,Z1850⟩,(R u54 Z2853 54),Z3880⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6898 u70 70),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2084,(R Z7698 u89 89),Z2084,Z2084⟩,Z3105,Z5645⟩,⟨⟨(R Z1198 u85 85),(R Z7052 u74 74),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2312,Z7830,Z2312,Z2312⟩,Z3352,Z5922⟩,⟨⟨(R u32 Z1535 32),(R (R Z7231 u74 74) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2550 113),Z3684,(R Z6464 u85 85)⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),(R (R Z6756 u68 68) u74 74),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7588 u98 98),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2947,Z5375⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6937 u70 70),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z2145,(R Z7719 u89 89),Z2145,Z2145⟩,(R Z3153 u121 121),Z5723⟩,⟨⟨(R u9 Z1257 9),(R Z7125 u89 89),(R u9 Z1257 9),(R u9 Z1257 9)⟩,Z2344,Z3456,(R (R Z6056 u70 70) u85 85)⟩,⟨⟨(R u96 Z1599 96),(R (R Z7251 u74 74) u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2677 u115 115),Z3762,(R Z6520 u89 89)⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R (R Z6825 u68 68) u85 85),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1988,(R (R Z7641 u85 85) u89 89),Z1988,Z1988⟩,(R Z2996 u121 121),Z5429⟩,⟨⟨Z1022,(R (R Z6988 u70 70) u89 89),Z1022,Z1022⟩,⟨Z2201,(R Z7748 u98 98),Z2201,Z2201⟩,Z3222,Z5785⟩,⟨⟨(R u75 Z1394 75),Z7159,(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u112 Z2390 112),Z3572,(R (R Z6188 u74 74) u85 85)⟩,⟨⟨(R u96 Z1652 96),(R Z7270 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2724 113),Z3820,(R Z6568 u98 98)⟩⟩,⟨⟨⟨Z694,(R Z6855 u68 68),Z694,Z694⟩,⟨Z2027,(R Z7672 u85 85),Z2027,Z2027⟩,(R (R Z3051 u115 115) u121 121),Z5503⟩,⟨⟨Z1149,(R Z7020 u70 70),Z1149,Z1149⟩,⟨(R u48 Z2259 48),Z7779,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u48 (R u32 Z3284 32) 48),Z5832⟩,⟨⟨Z1477,(R Z7201 u74 74),Z1477,Z1477⟩,(R u112 Z2472 112),Z3635,Z6324⟩,⟨⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7428 u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R Z2808 u51 51),Z3859,Z6648⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z6672,Z160,Z160⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7434 u89 89) u98 98),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z2823,Z3866⟩,⟨⟨Z724,(R Z6863 u68 68),Z724,Z724⟩,⟨(R u48 Z2050 48),(R Z7686 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3073,Z5537⟩,⟨⟨Z1164,(R Z7040 u74 74),Z1164,Z1164⟩,⟨(R u112 Z2275 112),Z7796,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3320,Z5847⟩,⟨⟨Z1486,(R Z7219 u74 74),Z1486,Z1486⟩,(R u112 Z2478 112),Z3645,(R Z6410 u98 98)⟩⟩,⟨⟨⟨Z346,(R (R Z6728 u68 68) u70 70),Z346,Z346⟩,⟨(R (R Z1870 u68 68) u98 98),Z7487,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,(R u49 Z2895 49),Z4900⟩,⟨⟨(R u82 (R u66 Z921 66) 82),(R (R (R Z6907 u70 70) u74 74) u98 98),(R u82 (R u66 Z921 66) 82),(R u82 (R u66 Z921 66) 82)⟩,⟨(R u9 Z2093 9),(R Z7704 u89 89),(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3117,Z5661⟩,⟨⟨(R u32 Z1212 32),(R Z7097 u98 98),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2326,Z3378,(R (R Z5984 u68 68) u85 85)⟩,⟨⟨(R u96 Z1557 96),(R (R Z7239 u74 74) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2646,Z3708,(R Z6488 u85 85)⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),(R (R Z6763 u68 68) u74 74),(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1931,Z7601,Z1931,Z1931⟩,Z2962,Z5388⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6964 u70 70),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2159,(R Z7729 u89 89),Z2159,Z2159⟩,(R u54 Z3163 54),Z5748⟩,⟨⟨Z1307,(R Z7131 u98 98),Z1307,Z1307⟩,(R u48 Z2360 48),Z3498,(R Z6074 u70 70)⟩,⟨⟨(R u96 Z1608 96),(R Z7257 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u54 (R u49 Z2686 49) 54),Z3769,(R Z6535 u98 98)⟩⟩,⟨⟨⟨Z618,(R (R Z6832 u68 68) u89 89),Z618,Z618⟩,⟨Z1993,(R (R Z7651 u85 85) u98 98),Z1993,Z1993⟩,Z3006,Z5474⟩,⟨⟨(R Z1064 u17 17),(R (R Z6994 u70 70) u98 98),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R u75 Z2224 75),(R Z7757 u98 98),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3229,Z5798⟩,⟨⟨(R u32 Z1432 32),(R Z7189 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2428 112),Z3595,(R Z6202 u74 74)⟩,⟨⟨(R u96 Z1657 96),(R Z7276 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u54 Z2754 54),Z3827,Z6596⟩⟩⟩,⟨⟨⟨⟨Z261,Z6704,Z261,Z261⟩,⟨Z1820,(R Z7438 u89 89),Z1820,Z1820⟩,(R Z2835 u115 115),Z3871⟩,⟨⟨(R u75 Z761 75),(R Z6868 u68 68),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u112 Z2065 112),(R (R Z7690 u89 89) u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3080,Z5564⟩,⟨⟨Z1181,(R Z7044 u74 74),Z1181,Z1181⟩,⟨(R u112 Z2285 112),Z7804,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3331,Z5863⟩,⟨⟨(R Z1516 u85 85),(R Z7224 u74 74),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u112 Z2484 112),Z3656,Z6433⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6741 u68 68),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7579 u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u49 Z2904 49),Z5188⟩,⟨⟨(R u82 (R u66 Z925 66) 82),(R (R Z6911 u70 70) u74 74),(R u82 (R u66 Z925 66) 82),(R u82 (R u66 Z925 66) 82)⟩,⟨Z2110,(R Z7710 u89 89),Z2110,Z2110⟩,Z3127,Z5704⟩,⟨⟨(R u96 Z1235 96),(R Z7117 u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2334,Z3385,(R Z6004 u68 68)⟩,⟨⟨(R u96 Z1561 96),(R (R Z7244 u74 74) u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R Z2650 u50 50) u51 51),Z3733,(R Z6501 u89 89)⟩⟩,⟨⟨⟨(R u9 Z466 9),(R Z6787 u68 68),(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u54 Z1943 54),(R (R (R Z7633 u85 85) u89 89) u98 98),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R Z2970 u50 50),Z5400⟩,⟨⟨Z997,(R (R Z6974 u70 70) u85 85),Z997,Z997⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z7733 u98 98),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,Z3181,Z5764⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z7139,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u112 Z2375 112),Z3517,(R Z6096 u70 70)⟩,⟨⟨(R u96 Z1645 96),(R Z7262 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u49 Z2693 49),Z3793,(R Z6543 u98 98)⟩⟩,⟨⟨⟨Z654,(R (R Z6837 u68 68) u89 89),Z654,Z654⟩,⟨Z2007,(R Z7660 u85 85),Z2007,Z2007⟩,(R Z3023 u51 51),Z5479⟩,⟨⟨Z1095,(R Z7001 u70 70),Z1095,Z1095⟩,⟨(R u75 Z2230 75),(R Z7768 u98 98),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3248,Z5807⟩,⟨⟨(R u96 Z1445 96),(R Z7193 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2432 112),Z3615,(R Z6220 u74 74)⟩,⟨⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7291 u74 74),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u54 (R Z2759 u50 50) 54),Z3831,Z6616⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z6718 u68 68) u70 70),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1834,(R Z7443 u89 89),Z1834,Z1834⟩,Z2840,Z3876⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6890 u70 70) u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u112 Z2074 112),(R (R Z7695 u89 89) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3101,Z5608⟩,⟨⟨(R Z1195 u85 85),(R Z7049 u74 74),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2300,Z7822,Z2300,Z2300⟩,Z3339,Z5870⟩,⟨⟨(R u32 Z1523 32),(R (R (R Z7228 u74 74) u85 85) u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z3666,(R (R Z6452 u85 85) u89 89)⟩⟩,⟨⟨⟨Z378,(R (R (R Z6753 u68 68) u74 74) u89 89),Z378,Z378⟩,⟨Z1900,(R Z7585 u89 89),Z1900,Z1900⟩,(R u49 Z2911 49),Z5308⟩,⟨⟨(R u82 (R Z931 u81 81) 82),(R (R Z6934 u70 70) u85 85),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z7715 u89 89),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3145,Z5715⟩,⟨⟨(R u96 Z1244 96),(R Z7121 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2341,Z3433,(R Z6028 u68 68)⟩,⟨⟨(R u32 Z1578 32),(R (R Z7248 u74 74) u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2674,Z3758,(R Z6508 u89 89)⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R (R Z6821 u68 68) u85 85),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1977,(R (R Z7637 u85 85) u89 89),Z1977,Z1977⟩,(R Z2993 u121 121),Z5414⟩,⟨⟨(R u82 Z1016 82),(R (R Z6984 u70 70) u89 89),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z2189,(R Z7738 u98 98),Z2189,Z2189⟩,(R Z3208 u118 118),Z5772⟩,⟨⟨Z1375,Z7155,Z1375,Z1375⟩,(R u112 Z2385 112),Z3525,(R Z6174 u74 74)⟩,⟨⟨(R u96 Z1649 96),(R Z7266 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u49 Z2700 49),Z3813,(R Z6556 u98 98)⟩⟩,⟨⟨⟨(R (R Z670 u69 69) u73 73),(R Z6848 u68 68),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z2022,(R Z7666 u85 85),Z2022,Z2022⟩,(R (R Z3046 u115 115) u121 121),Z5498⟩,⟨⟨(R u54 Z1105 54),(R Z7007 u70 70),(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨(R u48 Z2248 48),Z7775,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3274 32) 48),Z5813⟩,⟨⟨(R u96 Z1458 96),(R Z7198 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2437 112),Z3620,(R Z6306 u89 89)⟩,⟨⟨(R (R Z1786 u33 33) u51 51),(R (R Z7423 u85 85) u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2796,Z3852,Z6632⟩⟩⟩,⟨⟨⟨⟨(R (R Z321 u3 3) u5 5),(R (R Z6722 u68 68) u70 70),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1852,Z7455,Z1852,Z1852⟩,Z2865,Z3881⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6902 u70 70) u74 74),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2086,(R Z7699 u89 89),Z2086,Z2086⟩,Z3106,Z5647⟩,⟨⟨Z1199,(R Z7071 u89 89),Z1199,Z1199⟩,⟨Z2313,Z7831,Z2313,Z2313⟩,Z3357,Z5942⟩,⟨⟨(R u96 Z1546 96),(R (R Z7234 u74 74) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 (R u82 Z2552 82) 113),Z3686,(R Z6468 u85 85)⟩⟩,⟨⟨⟨(R u9 (R u1 Z414 1) 9),(R (R Z6757 u68 68) u74 74),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7590 u98 98),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2952,Z5377⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6940 u70 70),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2146,(R Z7720 u89 89),Z2146,Z2146⟩,(R Z3154 u121 121),Z5734⟩,⟨⟨(R u9 Z1260 9),(R Z7126 u89 89),(R u9 Z1260 9),(R u9 Z1260 9)⟩,Z2345,Z3458,(R (R Z6061 u70 70) u98 98)⟩,⟨⟨(R u96 Z1603 96),(R (R Z7253 u74 74) u98 98),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z2678 u115 115),Z3763,(R Z6524 u89 89)⟩⟩,⟨⟨⟨Z565,(R (R Z6828 u68 68) u85 85),Z565,Z565⟩,⟨Z1989,(R (R Z7642 u85 85) u89 89),Z1989,Z1989⟩,(R Z2997 u121 121),Z5460⟩,⟨⟨Z1024,(R (R Z6989 u70 70) u89 89),Z1024,Z1024⟩,⟨Z2203,(R Z7750 u98 98),Z2203,Z2203⟩,Z3223,Z5786⟩,⟨⟨(R u75 Z1403 75),Z7160,(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u48 Z2403 48),Z3586,(R (R Z6190 u74 74) u89 89)⟩,⟨⟨(R u96 Z1653 96),(R Z7271 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2731 u85 85) u118 118),Z3821,Z6572⟩⟩,⟨⟨⟨Z695,(R Z6856 u68 68),Z695,Z695⟩,⟨(R u48 Z2035 48),(R Z7676 u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3052,Z5504⟩,⟨⟨Z1152,(R Z7023 u70 70),Z1152,Z1152⟩,⟨(R u48 Z2261 48),Z7781,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3300 96) 112),Z5833⟩,⟨⟨Z1479,(R (R Z7215 u74 74) u85 85),Z1479,Z1479⟩,(R u112 Z2473 112),Z3639,Z6348⟩,⟨⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7430 u85 85),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R Z2809 u51 51),Z3860,Z6652⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z6692,Z161,Z161⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7435 u89 89),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2827,Z3868⟩,⟨⟨Z739,(R Z6865 u68 68),Z739,Z739⟩,⟨(R u112 Z2058 112),(R Z7687 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3075,Z5554⟩,⟨⟨Z1167,(R (R Z7041 u74 74) u85 85),Z1167,Z1167⟩,⟨(R u112 Z2279 112),Z7800,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3322,Z5848⟩,⟨⟨Z1489,(R Z7220 u74 74),Z1489,Z1489⟩,(R u112 Z2479 112),Z3647,(R Z6412 u98 98)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z6731 u68 68) u74 74),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1871,Z7488,Z1871,Z1871⟩,(R u49 Z2898 49),Z5053⟩,⟨⟨(R u82 Z922 82),(R (R Z6908 u70 70) u74 74),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z2095,(R Z7705 u89 89),Z2095,Z2095⟩,Z3121,Z5678⟩,⟨⟨(R u32 Z1221 32),(R (R Z7107 u85 85) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2327,Z3380,(R (R Z5992 u68 68) u98 98)⟩,⟨⟨(R u96 Z1558 96),(R (R Z7240 u74 74) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2647,Z3710,(R Z6492 u85 85)⟩⟩,⟨⟨⟨(R u9 Z460 9),(R (R Z6781 u68 68) u85 85),(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u54 Z1932 54),Z7603,(R u54 Z1932 54),(R u54 Z1932 54)⟩,Z2965,Z5393⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6967 u70 70),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2165,(R Z7730 u89 89),Z2165,Z2165⟩,(R u54 Z3166 54),Z5757⟩,⟨⟨Z1317,(R Z7133 u98 98),Z1317,Z1317⟩,(R u48 Z2361 48),Z3500,(R Z6076 u70 70)⟩,⟨⟨(R u32 Z1628 32),(R Z7258 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u54 (R u49 Z2687 49) 54),Z3771,(R Z6536 u98 98)⟩⟩,⟨⟨⟨(R u9 Z624 9),(R (R Z6833 u68 68) u89 89),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1994,(R Z7652 u85 85),Z1994,Z1994⟩,Z3018,Z5475⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R Z6995 u70 70) u98 98),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u75 Z2225 75),(R Z7758 u98 98),(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3234,Z5800⟩,⟨⟨Z1437,(R (R Z7190 u74 74) u85 85),Z1437,Z1437⟩,(R u112 Z2429 112),Z3596,(R Z6204 u74 74)⟩,⟨⟨(R u96 Z1658 96),(R Z7277 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u54 (R Z2755 u50 50) 54),Z3828,Z6600⟩⟩⟩,⟨⟨⟨⟨Z262,Z6708,Z262,Z262⟩,⟨Z1821,(R Z7440 u89 89),Z1821,Z1821⟩,(R Z2836 u115 115),Z3873⟩,⟨⟨(R u75 Z762 75),(R Z6872 u68 68),(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u112 Z2067 112),(R (R Z7691 u89 89) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3081,Z5581⟩,⟨⟨Z1191,(R Z7045 u74 74),Z1191,Z1191⟩,⟨(R u112 Z2286 112),Z7816,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3333,Z5864⟩,⟨⟨(R (R Z1517 u85 85) u89 89),(R Z7225 u74 74),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u112 Z2485 112),Z3661,Z6444⟩⟩,⟨⟨⟨Z353,(R (R Z6749 u68 68) u74 74),Z353,Z353⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7580 u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u49 Z2907 49),Z5189⟩,⟨⟨(R u82 Z927 82),(R (R Z6913 u70 70) u74 74),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7711 u89 89),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3130,Z5707⟩,⟨⟨(R u96 Z1236 96),(R (R Z7118 u89 89) u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2338,Z3390,(R Z6008 u68 68)⟩,⟨⟨Z1570,(R (R Z7245 u74 74) u89 89),Z1570,Z1570⟩,(R (R Z2651 u50 50) u51 51),Z3738,(R Z6503 u89 89)⟩⟩,⟨⟨⟨Z471,(R Z6792 u68 68),Z471,Z471⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R Z7634 u85 85) u89 89),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,(R Z2971 u50 50),Z5408⟩,⟨⟨Z999,(R (R Z6981 u70 70) u85 85),Z999,Z999⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z7734 u98 98),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,Z3191,Z5765⟩,⟨⟨Z1360,Z7146,Z1360,Z1360⟩,(R u112 Z2376 112),Z3519,(R Z6100 u70 70)⟩,⟨⟨(R u96 Z1646 96),(R Z7263 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u49 Z2694 49),Z3794,(R Z6544 u98 98)⟩⟩,⟨⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z6838 u68 68) u89 89),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z2015,(R Z7661 u85 85),Z2015,Z2015⟩,(R Z3025 u51 51),Z5480⟩,⟨⟨(R u54 Z1099 54),(R Z7002 u70 70),(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨(R u75 Z2231 75),Z7770,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3260,Z5809⟩,⟨⟨(R u96 Z1446 96),(R Z7194 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2433 112),Z3617,(R Z6228 u74 74)⟩,⟨⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7292 u74 74),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2787,Z3832,Z6620⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R (R Z6719 u68 68) u70 70) u85 85),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1837,(R Z7444 u98 98),Z1837,Z1837⟩,(R u54 Z2841 54),Z3878⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6891 u70 70) u98 98),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u112 Z2076 112),(R (R Z7696 u89 89) u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3103,Z5622⟩,⟨⟨(R Z1196 u85 85),(R Z7050 u74 74),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2303,Z7828,Z2303,Z2303⟩,Z3341,Z5871⟩,⟨⟨(R u32 Z1533 32),(R (R Z7229 u74 74) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2507 113),Z3668,(R (R Z6456 u85 85) u98 98)⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u70 70),(R (R (R Z6754 u68 68) u74 74) u98 98),(R (R Z400 u68 68) u70 70),(R (R Z400 u68 68) u70 70)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7586 u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u49 Z2913 49),Z5373⟩,⟨⟨Z936,(R (R Z6935 u70 70) u89 89),Z936,Z936⟩,⟨Z2136,(R Z7716 u89 89),Z2136,Z2136⟩,Z3151,Z5720⟩,⟨⟨(R u96 Z1245 96),(R Z7122 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2342,Z3451,(R (R Z6036 u70 70) u74 74)⟩,⟨⟨(R u32 Z1581 32),(R (R Z7249 u74 74) u98 98),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R Z2675 u115 115),Z3759,(R Z6509 u89 89)⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R (R Z6822 u68 68) u85 85),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1980,(R (R Z7639 u85 85) u89 89),Z1980,Z1980⟩,(R Z2994 u121 121),Z5415⟩,⟨⟨(R u82 Z1017 82),(R (R Z6985 u70 70) u89 89),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z2192,(R Z7739 u98 98),Z2192,Z2192⟩,(R Z3210 u118 118),Z5779⟩,⟨⟨Z1378,Z7156,Z1378,Z1378⟩,(R u112 Z2386 112),Z3536,(R Z6176 u74 74)⟩,⟨⟨(R u96 Z1650 96),(R Z7268 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2718 113),Z3816,(R Z6560 u98 98)⟩⟩,⟨⟨⟨Z676,(R Z6849 u68 68),Z676,Z676⟩,⟨Z2024,(R Z7669 u85 85),Z2024,Z2024⟩,(R (R Z3047 u115 115) u121 121),Z5501⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u118 118),(R Z7015 u70 70),(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R u48 Z2253 48),Z7776,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u48 (R u32 Z3280 32) 48),Z5814⟩,⟨⟨Z1466,(R Z7199 u74 74),Z1466,Z1466⟩,(R u48 Z2460 48),Z3632,(R Z6308 u89 89)⟩,⟨⟨(R (R Z1787 u3 3) u33 33),(R (R Z7424 u85 85) u98 98),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2797,Z3854,Z6640⟩⟩⟩,⟨⟨⟨⟨(R (R Z322 u3 3) u5 5),(R (R Z6723 u68 68) u70 70),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1865 u98 98),Z7460,(R Z1865 u98 98),(R Z1865 u98 98)⟩,(R Z2888 u118 118),Z3882⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6904 u70 70) u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u9 Z2087 9),(R Z7701 u89 89),(R u9 Z2087 9),(R u9 Z2087 9)⟩,Z3108,Z5648⟩,⟨⟨(R Z1200 u85 85),(R Z7072 u98 98),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2314,Z7832,Z2314,Z2314⟩,Z3359,Z5950⟩,⟨⟨(R u96 Z1547 96),(R (R Z7235 u74 74) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 (R u82 Z2557 82) 113),Z3703,(R Z6472 u85 85)⟩⟩,⟨⟨⟨(R u9 (R u1 Z415 1) 9),(R (R Z6758 u68 68) u74 74),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1924,(R Z7591 u98 98),Z1924,Z1924⟩,Z2953,Z5380⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6945 u70 70),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2153,(R Z7722 u89 89),Z2153,Z2153⟩,(R Z3156 u121 121),Z5739⟩,⟨⟨(R u9 Z1266 9),(R Z7127 u89 89),(R u9 Z1266 9),(R u9 Z1266 9)⟩,(R u48 Z2350 48),Z3460,(R (R Z6062 u70 70) u98 98)⟩,⟨⟨(R u96 Z1604 96),(R (R Z7254 u74 74) u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z2679 u115 115),Z3764,(R Z6528 u89 89)⟩⟩,⟨⟨⟨(R Z588 u11 11),(R (R (R Z6829 u68 68) u89 89) u98 98),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1990,(R (R Z7643 u85 85) u98 98),Z1990,Z1990⟩,Z2999,Z5464⟩,⟨⟨(R u82 Z1030 82),(R (R Z6990 u70 70) u89 89),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2217,(R Z7751 u98 98),Z2217,Z2217⟩,Z3225,Z5792⟩,⟨⟨(R u75 Z1406 75),Z7170,(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u48 Z2404 48),Z3589,(R (R Z6192 u74 74) u89 89)⟩,⟨⟨(R u96 Z1654 96),(R Z7272 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u54 Z2748 54),Z3823,Z6576⟩⟩,⟨⟨⟨Z697,(R Z6857 u68 68),Z697,Z697⟩,⟨(R u48 Z2038 48),(R Z7677 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3054,Z5505⟩,⟨⟨Z1160,(R Z7024 u70 70),Z1160,Z1160⟩,⟨(R u112 Z2269 112),Z7783,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3306 96) 112),Z5836⟩,⟨⟨Z1483,(R (R Z7216 u74 74) u89 89),Z1483,Z1483⟩,(R u112 Z2475 112),Z3641,(R Z6402 u85 85)⟩,⟨⟨Z1796,(R Z7431 u85 85),Z1796,Z1796⟩,(R Z2810 u51 51),Z3861,Z6660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z6696,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1818,(R Z7436 u89 89),Z1818,Z1818⟩,Z2829,Z3869⟩,⟨⟨(R Z747 u11 11),(R Z6866 u68 68),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u112 Z2061 112),(R (R Z7688 u89 89) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3077,Z5557⟩,⟨⟨Z1173,(R (R Z7042 u74 74) u89 89),Z1173,Z1173⟩,⟨(R u112 Z2280 112),Z7801,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3326,Z5849⟩,⟨⟨(R (R Z1513 u85 85) u89 89),(R Z7221 u74 74),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u112 Z2481 112),Z3649,Z6420⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z6737 u68 68) u89 89),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1873,(R (R Z7567 u85 85) u89 89),Z1873,Z1873⟩,(R u49 Z2901 49),Z5179⟩,⟨⟨(R u82 (R u66 Z923 66) 82),(R (R Z6909 u70 70) u74 74),(R u82 (R u66 Z923 66) 82),(R u82 (R u66 Z923 66) 82)⟩,⟨(R u9 Z2096 9),(R Z7708 u89 89),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3124,Z5679⟩,⟨⟨(R u96 Z1229 96),(R Z7112 u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2328,Z3382,(R Z5996 u68 68)⟩,⟨⟨(R u96 Z1559 96),(R (R Z7241 u74 74) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2648,Z3712,(R (R Z6496 u89 89) u98 98)⟩⟩,⟨⟨⟨(R u9 Z463 9),(R (R Z6782 u68 68) u89 89),(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u54 Z1934 54),Z7615,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R Z2967 u50 50),Z5394⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6968 u70 70),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2168,(R Z7731 u89 89),Z2168,Z2168⟩,(R u54 Z3167 54),Z5758⟩,⟨⟨(R u82 Z1348 82),(R Z7134 u98 98),(R u82 Z1348 82),(R u82 Z1348 82)⟩,(R u48 Z2362 48),Z3506,(R Z6088 u70 70)⟩,⟨⟨(R u32 Z1642 32),(R Z7259 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u54 (R u49 Z2688 49) 54),Z3773,(R Z6540 u98 98)⟩⟩,⟨⟨⟨(R u9 Z630 9),(R (R Z6835 u68 68) u89 89),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1996,(R Z7656 u85 85),Z1996,Z1996⟩,(R Z3020 u51 51),Z5477⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R Z6997 u70 70) u98 98),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u75 Z2228 75),(R Z7766 u98 98),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3235,Z5803⟩,⟨⟨(R u96 Z1440 96),(R (R Z7191 u74 74) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2430 112),Z3613,(R Z6206 u74 74)⟩,⟨⟨Z1723,(R Z7279 u74 74),Z1723,Z1723⟩,(R u54 (R Z2756 u50 50) 54),Z3829,Z6604⟩⟩⟩,⟨⟨⟨⟨Z267,Z6712,Z267,Z267⟩,⟨Z1822,(R Z7441 u89 89),Z1822,Z1822⟩,(R Z2838 u115 115),Z3874⟩,⟨⟨(R u75 Z768 75),(R Z6883 u68 68),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u112 Z2070 112),(R (R Z7693 u89 89) u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3086,Z5582⟩,⟨⟨Z1192,(R Z7046 u74 74),Z1192,Z1192⟩,⟨(R u112 Z2287 112),Z7817,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3335,Z5866⟩,⟨⟨(R (R Z1518 u85 85) u89 89),(R Z7226 u74 74),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u112 Z2487 112),Z3663,Z6448⟩⟩,⟨⟨⟨Z354,(R (R Z6751 u68 68) u74 74),Z354,Z354⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7581 u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u49 Z2908 49),Z5283⟩,⟨⟨(R u82 (R u66 Z928 66) 82),(R (R Z6915 u70 70) u74 74),(R u82 (R u66 Z928 66) 82),(R u82 (R u66 Z928 66) 82)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z7712 u89 89),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3131,Z5708⟩,⟨⟨(R u96 Z1241 96),(R Z7119 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2339,Z3397,(R Z6020 u68 68)⟩,⟨⟨(R u32 Z1574 32),(R (R Z7246 u74 74) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R (R Z2652 u50 50) u51 51),Z3739,(R Z6504 u89 89)⟩⟩,⟨⟨⟨Z472,(R (R Z6807 u68 68) u89 89),Z472,Z472⟩,⟨(R (R Z1974 u70 70) u118 118),(R (R Z7635 u85 85) u89 89),(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,Z2986,Z5409⟩,⟨⟨Z1009,(R (R (R Z6982 u70 70) u89 89) u98 98),Z1009,Z1009⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z7735 u98 98),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,(R Z3205 u118 118),Z5770⟩,⟨⟨Z1364,Z7150,Z1364,Z1364⟩,(R u112 Z2377 112),Z3521,(R Z6102 u74 74)⟩,⟨⟨(R u96 Z1647 96),(R Z7264 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u49 Z2698 49),Z3799,(R Z6545 u98 98)⟩⟩,⟨⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z6840 u68 68) u98 98),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z2018,(R Z7664 u85 85),Z2018,Z2018⟩,Z3035,Z5494⟩,⟨⟨Z1103,(R Z7003 u70 70),Z1103,Z1103⟩,⟨(R u75 Z2235 75),Z7773,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3261,Z5811⟩,⟨⟨(R u96 Z1450 96),(R Z7195 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2434 112),Z3618,(R Z6232 u74 74)⟩,⟨⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7412 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2789,Z3842,Z6624⟩⟩⟩,⟨⟨⟨⟨Z300,(R (R (R Z6720 u68 68) u70 70) u89 89),Z300,Z300⟩,⟨Z1840,(R Z7449 u98 98),Z1840,Z1840⟩,(R u54 Z2843 54),Z3879⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6894 u70 70),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2083,(R Z7697 u89 89),Z2083,Z2083⟩,Z3104,Z5628⟩,⟨⟨(R Z1197 u85 85),(R Z7051 u74 74),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2306,Z7829,Z2306,Z2306⟩,Z3351,(R Z5914 u98 98)⟩,⟨⟨(R u32 Z1534 32),(R (R Z7230 u74 74) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z3670,(R Z6460 u85 85)⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),(R (R Z6755 u68 68) u74 74),(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7587 u89 89),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2946,Z5374⟩,⟨⟨Z941,(R (R Z6936 u70 70) u98 98),Z941,Z941⟩,⟨Z2144,(R Z7717 u89 89),Z2144,Z2144⟩,(R Z3152 u121 121),Z5722⟩,⟨⟨(R u96 Z1247 96),(R Z7124 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2343,Z3452,(R Z6044 u70 70)⟩,⟨⟨(R u32 Z1582 32),(R (R Z7250 u74 74) u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2676 u115 115),Z3761,(R Z6512 u89 89)⟩⟩,⟨⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R (R Z6823 u68 68) u85 85),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1981,(R (R Z7640 u85 85) u89 89),Z1981,Z1981⟩,(R Z2995 u121 121),Z5427⟩,⟨⟨(R u82 Z1019 82),(R (R Z6986 u70 70) u89 89),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z2200,(R Z7740 u98 98),Z2200,Z2200⟩,Z3211,Z5784⟩,⟨⟨(R Z1386 u11 11),Z7157,(R Z1386 u11 11),(R Z1386 u11 11)⟩,(R u112 Z2387 112),Z3540,(R (R Z6186 u74 74) u85 85)⟩,⟨⟨(R u96 Z1651 96),(R Z7269 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2719 113),Z3817,(R Z6564 u98 98)⟩⟩,⟨⟨⟨Z679,(R Z6854 u68 68),Z679,Z679⟩,⟨Z2025,(R Z7670 u85 85),Z2025,Z2025⟩,(R (R Z3049 u115 115) u121 121),Z5502⟩,⟨⟨Z1148,(R Z7016 u70 70),Z1148,Z1148⟩,⟨(R u48 Z2254 48),Z7778,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u48 (R u32 Z3283 32) 48),Z5816⟩,⟨⟨Z1474,(R Z7200 u74 74),Z1474,Z1474⟩,(R u48 Z2471 48),Z3633,Z6320⟩,⟨⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7425 u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2807,Z3855,Z6644⟩⟩⟩,⟨⟨⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z6724 u68 68) u70 70),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1866 u68 68) u98 98),Z7472,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,(R Z2890 u118 118),Z3885⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z6905 u70 70) u74 74) u85 85),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2089,(R Z7702 u89 89),Z2089,Z2089⟩,Z3109,Z5649⟩,⟨⟨(R u32 Z1209 32),Z7079,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2315,Z7852,Z2315,Z2315⟩,Z3372,(R (R Z5956 u68 68) u70 70)⟩,⟨⟨(R u96 Z1548 96),(R (R Z7237 u74 74) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2628,Z3704,(R Z6480 u85 85)⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),(R (R Z6760 u68 68) u74 74),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u54 Z1927 54),(R Z7593 u98 98),(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z2958,Z5386⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6960 u70 70) u89 89),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2156,(R Z7727 u89 89),Z2156,Z2156⟩,(R Z3157 u121 121),Z5743⟩,⟨⟨(R u9 Z1270 9),(R Z7128 u98 98),(R u9 Z1270 9),(R u9 Z1270 9)⟩,(R u48 Z2351 48),Z3465,(R (R Z6064 u70 70) u98 98)⟩,⟨⟨(R u96 Z1605 96),(R (R Z7255 u74 74) u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2681,Z3765,(R Z6532 u89 89)⟩⟩,⟨⟨⟨(R Z590 u11 11),(R (R Z6830 u68 68) u89 89),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1991,(R (R Z7645 u85 85) u98 98),Z1991,Z1991⟩,Z3000,Z5469⟩,⟨⟨(R Z1040 u68 68),(R (R Z6991 u70 70) u89 89),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z2218,(R Z7755 u98 98),Z2218,Z2218⟩,Z3226,Z5793⟩,⟨⟨(R Z1408 u89 89),Z7171,(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u48 Z2409 48),Z3591,(R (R Z6196 u74 74) u98 98)⟩,⟨⟨(R u96 Z1655 96),(R Z7274 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u54 Z2749 54),Z3825,Z6580⟩⟩,⟨⟨⟨(R (R Z719 u70 70) u74 74),(R Z6861 u68 68),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u48 Z2041 48),(R Z7684 u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3060,Z5506⟩,⟨⟨Z1161,(R Z7034 u70 70),Z1161,Z1161⟩,⟨(R u112 Z2273 112),Z7794,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3309 96) 112),Z5837⟩,⟨⟨Z1484,(R (R Z7217 u74 74) u98 98),Z1484,Z1484⟩,(R u112 Z2476 112),Z3642,(R Z6404 u85 85)⟩,⟨⟨(R (R Z1812 u97 97) u115 115),(R Z7432 u85 85),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R Z2813 u51 51),Z3862,Z6664⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18748 ok18748)
