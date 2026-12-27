import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s10469 : Store4 := (node (node (node (node (node (lf 17314365450) (lf 69827243630683) (lf 16509747250) (lf 17314365450)) (node (lf 1324087979945549858) (lf 3391797) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 179226167328839) (lf 9371765743541136310324) (lf 179226167328839) (lf 179226167328839)) (node (lf 8389369885) (lf 15972810774) (lf 8389369885) (lf 8389369885))) (node (node (lf 25840603750411) (lf 115457138711704186097745982) (lf 15973810286) (lf 25840603750411)) (node (lf 32439284441139) (lf 3162451) (lf 32439284441139) (lf 32439284441139)) (node (lf 14631420107) (lf 1318994) (lf 14631420107) (lf 14631420107)) (node (lf 1908935) (lf 1107976775717404698) (lf 1908935) (lf 1908935))) (node (node (lf 10330573028833030774806) (lf 3350935) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 3825655833) (lf 3260771) (lf 3825655833) (lf 3825655833)) (node (lf 5436465225) (lf 135249057988616) (lf 5436465225) (lf 5436465225)) (node (lf 1941613) (lf 91270471270436) (lf 1941613) (lf 1941613))) (node (node (lf 122058542678175) (lf 3522841) (lf 122058542678175) (lf 122058542678175)) (node (lf 12819226783) (lf 3506553) (lf 12819226783) (lf 12819226783)) (node (lf 65426781003799) (lf 135249460641806) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727597867093) (lf 137450094542886) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 110512261177481) (lf 13946297033705294348346) (lf 130855172161606) (lf 110512261177481)) (node (lf 128104447385737) (lf 3473729) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 9371900852629469298742) (lf 128106595147913) (lf 128106595147913)) (node (lf 6376087631) (lf 15569666070) (lf 6376087631) (lf 6376087631))) (node (node (lf 1187857) (lf 2105599) (lf 134156391448686) (lf 1187857)) (node (lf 1482805) (lf 3342675) (lf 1482805) (lf 1482805)) (node (lf 121509793849485) (lf 16778215457) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958055) (lf 671770) (lf 1958055) (lf 1958055))) (node (node (lf 32437673615371) (lf 3514795) (lf 32437673615371) (lf 32437673615371)) (node (lf 1531963) (lf 3408241) (lf 1531963) (lf 1531963)) (node (lf 7583965201) (lf 9395650572) (lf 7583965201) (lf 7583965201)) (node (lf 68727060930637) (lf 130852890460196) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 270361) (lf 3522847) (lf 270361) (lf 270361)) (node (lf 2105535) (lf 3277179) (lf 2105535) (lf 2105535)) (node (lf 8120901717) (lf 90162369609750) (lf 8120901717) (lf 8120901717)) (node (lf 138555110105268) (lf 1044946175365038118) (lf 138555110105268) (lf 138555110105268)))) (node (node (node (lf 1812062219) (lf 139654822838458) (lf 13556662346) (lf 1812062219)) (node (lf 1062952877965025444) (lf 3342661) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1663051) (lf 9372080996614564446262) (lf 1663051) (lf 1663051)) (node (lf 2105567) (lf 90163309215770) (lf 2105567) (lf 2105567))) (node (node (lf 7674638256168252833928) (lf 3195139) (lf 127556905418802) (lf 7674638256168252833928)) (node (lf 16443154597) (lf 3375457) (lf 16443154597) (lf 16443154597)) (node (lf 61028197556295) (lf 135248588226610) (lf 61028197556295) (lf 61028197556295)) (node (lf 1108016365787725990) (lf 16778215450) (lf 1108016365787725990) (lf 1108016365787725990))) (node (node (lf 85837127663781805736280076) (lf 3440913) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124085) (lf 3211639) (lf 4094124085) (lf 4094124085)) (node (lf 185823505596499) (lf 137448349712396) (lf 185823505596499) (lf 185823505596499)) (node (lf 138554573168812) (lf 11140481062) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 319523) (lf 3211559) (lf 319523) (lf 319523)) (node (lf 2105505) (lf 3383707) (lf 2105505) (lf 2105505)) (node (lf 52232909905947) (lf 127554354970646) (lf 52232909905947) (lf 52232909905947)) (node (lf 69826975031351) (lf 9224471006431507546150) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 112711552868493) (lf 139105067245805) (lf 1900626) (lf 112711552868493)) (node (lf 7583703085) (lf 3293511) (lf 7583703085) (lf 7583703085)) (node (lf 58829979607051) (lf 17248337958) (lf 58829979607051) (lf 58829979607051)) (node (lf 9445732885817342951584) (lf 11140382746) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 14295670941) (lf 3285391) (lf 1108015258624950322) (lf 14295670941)) (node (lf 65424633258023) (lf 3539297) (lf 65424633258023) (lf 65424633258023)) (node (lf 113813078204559) (lf 91268592222216) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255283307) (lf 1098989367538040858) (lf 8255283307) (lf 8255283307))) (node (node (lf 52228882915351) (lf 3293463) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091067) (lf 3375481) (lf 16980091067) (lf 16980091067)) (node (lf 7852433491) (lf 1044926382544830478) (lf 7852433491) (lf 7852433491)) (node (lf 61030076637231) (lf 15570616358) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1315079681447600162) (lf 3195187) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 21743960136) (lf 9371765730346996776988) (lf 21743960136) (lf 21743960136)) (node (lf 138003542139083) (lf 13556596758) (lf 138003542139083) (lf 138003542139083)) (node (lf 2039929) (lf 1900594) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1122313) (lf 69827243630651) (lf 16778215474) (lf 1122313)) (node (lf 1324087980348203042) (lf 3359035) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1646665) (lf 9371846809433940754486) (lf 1646665) (lf 1646665)) (node (lf 14832853197) (lf 16375513110) (lf 14832853197) (lf 14832853197))) (node (node (lf 43432789794827) (lf 2105473) (lf 16510681206) (lf 43432789794827)) (node (lf 1378131176279400482) (lf 3195219) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1679437) (lf 2105576) (lf 1679437) (lf 1679437)) (node (lf 1908903) (lf 409626) (lf 1908903) (lf 1908903))) (node (node (lf 84628054252200188107210760) (lf 3416479) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8120639541) (lf 3309923) (lf 8120639541) (lf 8120639541)) (node (lf 7583965263) (lf 127552476037128) (lf 7583965263) (lf 7583965263)) (node (lf 68726792478797) (lf 1044926384021225508) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 999903581619609742) (lf 3391773) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1056831) (lf 3187075) (lf 1056831) (lf 1056831)) (node (lf 65426780905495) (lf 137448483930126) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867061) (lf 909818389160411174) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 110512261243017) (lf 13946306040904549089338) (lf 134153707094086) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 3178821) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107668906121) (lf 9371909859828724056118) (lf 128107668906121) (lf 128107668906121)) (node (lf 6376087583) (lf 135255500439574) (lf 6376087583) (lf 6376087583))) (node (node (lf 82209907429036952849072140) (lf 2105597) (lf 135255903092846) (lf 82209907429036952849072140)) (node (lf 33538661834789) (lf 3359067) (lf 33538661834789) (lf 33538661834789)) (node (lf 130305886871693) (lf 16778272890) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023623) (lf 1900570) (lf 2023623) (lf 2023623))) (node (node (lf 50029859659787) (lf 3547567) (lf 50029859659787) (lf 50029859659787)) (node (lf 67623924949019) (lf 3441009) (lf 67623924949019) (lf 67623924949019)) (node (lf 1522266157846528083) (lf 111060070252556) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727060930605) (lf 135250937036836) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 270353) (lf 3178789) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 3391869) (lf 2105533) (lf 2105533)) (node (lf 8120901705) (lf 213014) (lf 8120901705) (lf 8120901705)) (node (lf 136355885252788) (lf 9076707902657212792870) (lf 136355885252788) (lf 136355885252788)))) (node (node (node (lf 5033385995) (lf 2072701) (lf 15570911306) (lf 5033385995)) (node (lf 8707709976289488437388) (lf 3162439) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 58829979639883) (lf 141303082745889) (lf 58829979639883) (lf 58829979639883)) (node (lf 2105565) (lf 1071946878649925658) (lf 2105565) (lf 2105565))) (node (node (lf 12147990681) (lf 3219847) (lf 1071967769371164722) (lf 12147990681)) (node (lf 1098981675520925860) (lf 3440993) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 61029271330887) (lf 1157554859894734918) (lf 61029271330887) (lf 61029271330887)) (node (lf 16712016041) (lf 127556905418778) (lf 16712016041) (lf 16712016041))) (node (node (lf 10478164998020239958028) (lf 3457297) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8389107765) (lf 3252619) (lf 8389107765) (lf 8389107765)) (node (lf 1744981) (lf 127552744472588) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 108862791794726) (lf 1957999) (lf 1957999))) (node (node (lf 417827) (lf 3260711) (lf 417827) (lf 417827)) (node (lf 9445588753034933305504) (lf 3539327) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 50033349713947) (lf 11140382742) (lf 50033349713947) (lf 50033349713947)) (node (lf 1684415537923154006) (lf 13288128562) (lf 1684415537923154006) (lf 1684415537923154006)))) (node (node (node (lf 112711552966797) (lf 9445872510601273245884) (lf 15972810834) (lf 112711552966797)) (node (lf 7583703081) (lf 3342663) (lf 7583703081) (lf 7583703081)) (node (lf 12175328519691929477130) (lf 127554489950246) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 23757406242) (lf 909818389160312858) (lf 23757406242) (lf 23757406242))) (node (node (lf 1252047977422454807) (lf 3293443) (lf 1108016358136594482) (lf 1252047977422454807)) (node (lf 65424633258007) (lf 3162467) (lf 65424633258007) (lf 65424633258007)) (node (lf 122609439694991) (lf 1044926382142177288) (lf 122609439694991) (lf 122609439694991)) (node (lf 8255299691) (lf 1107996566926999578) (lf 8255299691) (lf 8255299691))) (node (node (lf 52228882915343) (lf 3326231) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685058221) (lf 3408249) (lf 12685058221) (lf 12685058221)) (node (lf 134155184308437) (lf 9529868302) (lf 134155184308437) (lf 134155184308437)) (node (lf 13577380161132323242032) (lf 130853024677926) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 99517413531813) (lf 3277107) (lf 99517413531813) (lf 99517413531813)) (node (lf 21743960140) (lf 9371765731446508404766) (lf 21743960140) (lf 21743960140)) (node (lf 138003676356811) (lf 671766) (lf 138003676356811) (lf 138003676356811)) (node (lf 13872528070710259286072) (lf 15838576690) (lf 13872528070710259286072) (lf 13872528070710259286072))))) (node (node (node (node (lf 40133852274697) (lf 69827243499579) (lf 13288226886) (lf 40133852274697)) (node (lf 1384489) (lf 3506491) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 9371864823832450269238) (lf 5436416071) (lf 5436416071)) (node (lf 16980353229) (lf 16509747222) (lf 16980353229) (lf 16980353229))) (node (node (lf 113260302041231) (lf 1056895) (lf 135255768875116) (lf 113260302041231)) (node (lf 1378133375302656034) (lf 3277139) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 7315497035) (lf 17248927854) (lf 7315497035) (lf 7315497035)) (node (lf 2023663) (lf 13288128538) (lf 2023663) (lf 2023663))) (node (node (lf 10330573028833030774792) (lf 3449251) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8120639529) (lf 3342691) (lf 8120639529) (lf 8120639529)) (node (lf 7583965261) (lf 9395421196) (lf 7583965261) (lf 7583965261)) (node (lf 68726792478765) (lf 11006263332) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 270367) (lf 3490077) (lf 270367) (lf 270367)) (node (lf 466993) (lf 3219847) (lf 466993) (lf 466993)) (node (lf 1108007568621101254) (lf 127552878690318) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1675407238955171892) (lf 127554489303078) (lf 1675407238955171892) (lf 1675407238955171892)))) (node (node (node (lf 109961364504713) (lf 139654890217690) (lf 135253218738246) (lf 109961364504713)) (node (lf 1417261) (lf 3260741) (lf 1417261) (lf 1417261)) (node (lf 972891882211819656) (lf 9372026953419035902006) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 14967070879) (lf 747687700647411738) (lf 14967070879) (lf 14967070879))) (node (node (lf 82209907429036952849055752) (lf 2105593) (lf 137454926381166) (lf 82209907429036952849055752)) (node (lf 64324987412517) (lf 3539291) (lf 64324987412517) (lf 64324987412517)) (node (lf 1062970472298815628) (lf 17249026170) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 2023591) (lf 15972810778) (lf 2023591) (lf 2023591))) (node (node (lf 50031738740763) (lf 3178761) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751533025091610) (lf 3457393) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 185823237144659) (lf 9395912716) (lf 185823237144659) (lf 185823237144659)) (node (lf 68726792233005) (lf 1044946175230820388) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1319071) (lf 3260709) (lf 1319071) (lf 1319071)) (node (lf 2105529) (lf 3416479) (lf 2105529) (lf 2105529)) (node (lf 8120901657) (lf 15569469462) (lf 8120901657) (lf 8120901657)) (node (lf 138554908508340) (lf 1071984265803972646) (lf 138554908508340) (lf 138554908508340)))) (node (node (node (lf 1155085) (lf 68727732084845) (lf 135253487173706) (lf 1155085)) (node (lf 1433647) (lf 3211591) (lf 1433647) (lf 1433647)) (node (lf 50033081278475) (lf 1157554855733985288) (lf 50033081278475) (lf 50033081278475)) (node (lf 2105561) (lf 1107975676205760538) (lf 2105561) (lf 2105561))) (node (node (lf 14295474329) (lf 3252619) (lf 1098989367538040882) (lf 14295474329)) (node (lf 65424767508503) (lf 3473761) (lf 65424767508503) (lf 65424767508503)) (node (lf 100949364644900102929465358) (lf 141303083761772) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117024664621220008) (lf 1062960569982205978) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 17044242358287) (lf 3211543) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107757) (lf 3277175) (lf 8389107757) (lf 8389107757)) (node (lf 5973385299) (lf 1107962482066341900) (lf 5973385299) (lf 5973385299)) (node (lf 69826438324303) (lf 111061815083046) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1351717) (lf 3309863) (lf 1351717) (lf 1351717)) (node (lf 5704884297) (lf 9371765723749927010320) (lf 5704884297) (lf 5704884297)) (node (lf 67626072694811) (lf 409622) (lf 67626072694811) (lf 67626072694811)) (node (lf 1684412239320891446) (lf 13556596786) (lf 1684412239320891446) (lf 1684412239320891446)))) (node (node (node (lf 112161729937549) (lf 2089087) (lf 16509747282) (lf 112161729937549)) (node (lf 7583703057) (lf 3244363) (lf 7583703057) (lf 7583703057)) (node (lf 13826097355) (lf 1318962) (lf 13826097355) (lf 13826097355)) (node (lf 1958121) (lf 1071947978161569818) (lf 1958121) (lf 1958121))) (node (node (lf 1252047979033067543) (lf 3318163) (lf 1126034055449444402) (lf 1252047979033067543)) (node (lf 65424633159703) (lf 3195235) (lf 65424633159703) (lf 65424633159703)) (node (lf 131405532717199) (lf 111059801817096) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449960523) (lf 135255500439578) (lf 7449960523) (lf 7449960523))) (node (node (lf 52231030431767) (lf 3424537) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228341791) (lf 3424633) (lf 4228341791) (lf 4228341791)) (node (lf 65426781003847) (lf 111060204470286) (lf 65426781003847) (lf 65426781003847)) (node (lf 13577380161132188794928) (lf 134151559610406) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 12080971941) (lf 3309875) (lf 12080971941) (lf 12080971941)) (node (lf 179225630408775) (lf 9371765736944066543656) (lf 179225630408775) (lf 179225630408775)) (node (lf 137453853442267) (lf 1900566) (lf 137453853442267) (lf 137453853442267)) (node (lf 13872528070710125068344) (lf 15972810802) (lf 13872528070710125068344) (lf 13872528070710125068344))))) (node (node (node (node (lf 1188989886728896521) (lf 67627146502203) (lf 15570878534) (lf 1188989886728896521)) (node (lf 22542605918217) (lf 3350935) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899528713) (lf 9371873831031705026614) (lf 4899528713) (lf 4899528713)) (node (lf 1826911) (lf 16778215446) (lf 1826911) (lf 1826911))) (node (node (lf 113261375783055) (lf 1056889) (lf 137454792163436) (lf 113261375783055)) (node (lf 1378133375436873762) (lf 3293523) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 114912724082829) (lf 17248993398) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958087) (lf 13556596762) (lf 1958087) (lf 1958087))) (node (node (lf 14563877001) (lf 3482023) (lf 14563877001) (lf 14563877001)) (node (lf 8120639513) (lf 3285391) (lf 8120639513) (lf 8120639513)) (node (lf 7583965257) (lf 1044926382410612748) (lf 7583965257) (lf 7583965257)) (node (lf 59930564993069) (lf 11006525476) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 270365) (lf 3490079) (lf 270365) (lf 270365)) (node (lf 96718788214909369626001440) (lf 3244411) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8120901719) (lf 1108013061212389390) (lf 8120901719) (lf 8120901719)) (node (lf 138555110105300) (lf 1071947978161668134) (lf 138555110105300) (lf 138555110105300)))) (node (node (node (lf 1812045835) (lf 139654890217658) (lf 137452242026566) (lf 1812045835)) (node (lf 130303739076749) (lf 3293509) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874766045320) (lf 9372062982216054931510) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 106390194915959185433296928) (lf 11006148634) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 79724190736521) (lf 2105585) (lf 137455463252086) (lf 79724190736521)) (node (lf 11363716799950966136868) (lf 3318163) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1695823) (lf 15570313266) (lf 1695823) (lf 1695823)) (node (lf 1630375) (lf 16509747226) (lf 1630375) (lf 1630375))) (node (node (lf 50031738707979) (lf 3408145) (lf 50031738707979) (lf 50031738707979)) (node (lf 12752224443) (lf 3277173) (lf 12752224443) (lf 12752224443)) (node (lf 185823505580115) (lf 135249326424076) (lf 185823505580115) (lf 185823505580115)) (node (lf 138554573168844) (lf 9076707901557701165092) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 303139) (lf 3326245) (lf 303139) (lf 303139)) (node (lf 2105521) (lf 3506557) (lf 2105521) (lf 2105521)) (node (lf 1794139) (lf 11006148630) (lf 1794139) (lf 1794139)) (node (lf 2023543) (lf 9076870032243798425638) (lf 2023543) (lf 2023543)))) (node (node (node (lf 95118293082253) (lf 114852675792886373586534460) (lf 137452510462026) (lf 95118293082253)) (node (lf 61026049777679) (lf 3260743) (lf 61026049777679) (lf 61026049777679)) (node (lf 58829174300683) (lf 11141390374) (lf 58829174300683) (lf 58829174300683)) (node (lf 2105553) (lf 1125990074983677978) (lf 2105553) (lf 2105553))) (node (node (lf 14295670937) (lf 3260675) (lf 1107996566926999602) (lf 14295670937)) (node (lf 30239992635415) (lf 3514795) (lf 30239992635415) (lf 30239992635415)) (node (lf 114912858300559) (lf 1157559260491448428) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449976939) (lf 1071967769371164698) (lf 7449976939) (lf 7449976939))) (node (node (lf 34636696870935) (lf 3277079) (lf 34636696870935) (lf 34636696870935)) (node (lf 8389107741) (lf 3309943) (lf 8389107741) (lf 8389107741)) (node (lf 6241820755) (lf 9076707888363561631756) (lf 6241820755) (lf 6241820755)) (node (lf 69826438324271) (lf 11140743206) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1315075283132653602) (lf 3326247) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 21743894600) (lf 9371765728147973521432) (lf 21743894600) (lf 21743894600)) (node (lf 104576584825608357357895706) (lf 13288128534) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1684415537855774774) (lf 671794) (lf 1684415537855774774) (lf 1684415537855774774)))) (node (node (node (lf 1171471) (lf 69827243729007) (lf 16778215506) (lf 1171471)) (node (lf 11879686313) (lf 3359055) (lf 11879686313) (lf 11879686313)) (node (lf 14631403723) (lf 2105394) (lf 14631403723) (lf 14631403723)) (node (lf 2023657) (lf 1098969576328445978) (lf 2023657) (lf 2023657))) (node (node (lf 1252047979033116695) (lf 3326211) (lf 9076897073632771997770) (lf 1252047979033116695)) (node (lf 1107989974287311014) (lf 3228003) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8781650092566125265038) (lf 9127477256) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8255266891) (lf 1108016358136594458) (lf 8255266891) (lf 8255266891))) (node (node (lf 86441664369572614550798350) (lf 3490073) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341883) (lf 3449251) (lf 8523341883) (lf 8523341883)) (node (lf 47834326425623) (lf 9530130446) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007157) (lf 135251071254566) (lf 2007157) (lf 2007157))) (node (node (lf 12081004709) (lf 3326259) (lf 12081004709) (lf 12081004709)) (node (lf 179226167279687) (lf 9371765739143089799212) (lf 179226167279687) (lf 179226167279687)) (node (lf 8389369941) (lf 15838576662) (lf 8389369941) (lf 8389369941)) (node (lf 2056315) (lf 16375513138) (lf 2056315) (lf 2056315))))))
set_option maxRecDepth 524288 in
private def p10469 : Prog := (q (q (ReplayFast.packedGroup 6 0x19e037807880c70b1c174405d80e6029a02dc1b7089d014e234844080a308d4173403780e6113201ac19b000208ec1614003819e09dc01a8037064a0cb4193821f0005010e080804180020a541728230807311640a8403783460c8a01ac19f0645000e19380ef01d203b40758317000603ca019c2c5033500c60f8820a805b092c134402b85be097200fc2b704bd006e0fb801984f2005e17282d0802b08dc000400b831e07f408782b280130a0c16c4005888e066a001c0bf017208a4117830d00120c0c0a3822d061e08ac188800305fe072c111809903ba0b3412382b505120b2c122825d002e00c419b81e30602007c17b80c700d200ac0b58039008200cc17c4003845208bc186822d061e0024018822b062203bc075800503c60c04001830503920cd4048822f045a01ec0da4003845208b4187801f05ee031c0348009060605ac117830d028e000c00a801b00320be417a809d001609441298245048e097414482b50066010a00ac031032e064c09640058452007c17b8017045e0c34018822b0622065c0c9833703920c1400180150259000e114801f05ee00241818003000a0a3c17a401f805608a4116830f00120c0c0b5803104560c4411180ef01d601440168037006a0c0417c80d3018607f400f82db0126090c03a80ae805b00ac114822d061e08ac016831080a3005c0158229045e0c34116830f006208ac18882ff03960cdc016c1e300a1005e0158229045e0c3411680090606051c11583110446077c0f4801705fe02640e580d503ba0b2412182eb042e060401c82f8802f014c116822b045e00240f481a3036a077c0158031045203bc07680eb011601ec0018093054a005600a8229045e0c34116830f00120c0c0b581470446031c0fe82dd048a007c034825105f2005c17a809d0059007e00a8229045e0c34116830f00120c0c0b5822b0622088c15d801f03920bd400c830480a7077c0158229045e0c34116830f00120c0c0b5803104560c440cb8193066a072c0e482ff060a04b400a801900360bd417c801f018e030c17b8051806e0c02015c22b04520c44116830f06120784117830d00120c0c0188197032603b407a8305025a0054028833703960bfc00c801b05ea0be401580c501860bf405983008013065c0ca80090006036a028c22d0456079a00fc22b04520c4406b8181045e0c340a4809d00d608b4187822301e2007a015c22b04520c4406b8181045e0c340a4809d00d608b4187822301e207840b4801f83fa0b6c16e8243048a098c12882b300a200ac0c7805b003e018c17d4033845608a41888223032203c4074818101ae063c073805d00c20bea004c031045208bc186822b0622065c0c980090396072417f8305025a005400c801b05ea0be4035809d0302035c005824f0486098c029400b802a006417a806b006500260188229045a0c3c117830d04560c441118315066a0424004809b0596091416e800b00ce0c240f0816903f9019e114822d061e00c418a800b066a0424199810302a6019c0b380ff01f2039622582928017031406382fd00160bda033c031062a0cd40848229045e0c34004809b0596091416e825d062608b4187822b0622088c0fe81fb03c6019c18080430549026e0188229045e0c341118197032606440ee81db028a050c0a481d3060a0c1c17a812d005e04fa004c09b013a0bf400482f480cf07bc0188229032a064419a8109066605940b1830a806705240164031845208b4187822b032a064c018816902da0c2417b815b006e07a2018c22b045208b41878311032a064c01881df03c2056c1844031838208a4116830f045e0c3411583110446065c07880ef00660be4033818101ae0aec10b80e5018a031c17582ef05fa0bdc1218249059209940ee8053028e052400a830305ea002c0184033845e08ac0e781d1038208a4116830f061a088c17181fd05b60b741708243048a092417582cb04be00cc17b8069008a000c14782f5013a05240ee4033845608a41888223006a00cc184830102fe034c10b42e3818e030c17b803306010aee06b818103fa085c16d82ed05d50a9601b82f6851f065c07880ef003200c2145c2af051d098612582608503066c14582e3057509560a8824d80020a941638236813f0b8c126408b813e01ec045406381d2064403140af850202ba087c24505b90436172825481b704340d0810e816701ec06d80b281e70c7c18e80f2862f0c5c18c80f285070bc4141446b834e06ac215429f85e20a7a15ec2bd0335095e163825685330abc14c4277833a0c8a11ec001047708f411d4241848209da234c2770202090414d423384660a54080446782ba118e080845182a20a5417282a2853b0b4c14e42c180e21142137c24104dd08e60cd82c104720a94231446581f6112c150446382b2053a067c22b0452033a041c0710105118605c815d08a9117e04b814e88bb0abc153445988b2066a22dc19b029e11661608457858e0a92138c19b04e20b9415e40cf81d603a4067820e88ab05440538097854e0abc13e4083812e020a229c071017211360cd844d014d114605c80a6889f0b040cd426b85c609aa226c2c104f70b1c13d4027805e009a224c2bf0891112e171828a889301c40cd4447857a11161728294846b08d415f819a88870b94138444180e2020a051c0730145) (q (ReplayFast.packedGroup 6 0x100405e8161074602cc1fa805506b604e40b48121069205bc02640b3832a03b40de83fc8123068420c811b035606840d383ab012202e40f88161007e039c21080ab04ea0b5c095810e81570584059845d015504ae0eb81f6809b0544007824c807f058405d8073002a076c12b827b007e01340b3411b835e06841ec40f3837607a2041c0b90105031e0b080730286029422e8151009e08f2022c0c7008903c60de8380810302dc04040cf883e06ec20d40bf82b20782033c0c502b5007600e81a107f1007600e80338342106200ec01d023600cc0f88067034e068421040ab82da036202ac01100aa07bc00a406782c202ec03781b700b6029401b845702a2013c0e940338236007403781a7035e0684033836d00660794010403382c202ec1ce839f036e03c40c0402182c202e4037845300660294227817f006a02fc120845d00d602ac06c810f02a207dc0c58021040a033a078c17f01e2054c079411b835602460d08422803b02441e28091025606840d581af034e07741e5837107860074073c161017601cc227803704ae115c06c804d02a10246073812b035606bc0ee81c1029206dc1e880710892113c14e845700d6046c0e7840102c202f40da815103ee05bc10e8181017a05840a98159028e10d421e8091023e061410641cf8342039c1c4414981ce069c1fe4045808a098417940e7839e01cc09581af03ba05240db844f04f6115c03581f103be058405d818102ce03c40da817f02a6056406481f90152039c0f583f083e306841be4149839e06bc0d381dd03e2058405d83db03f60534040c2a30552110c06280810292056a0fdc0bb02c2054c0ac8429028f02c40a341f1834e0e020e7c073035606bc23581b7039e077c1ef41cf834206ac1c5412b835606bc0d381dd032a073c1c9836907220e341ca81b702c202ec229844f0192115c03580e702560e5a0e7c1cf00e60e8a0e7c1dd034e06bc0d581e5057a110c1b581cf02c206040a981590746077c05d80f1073e05fc079c1f901e5073e1d081cf074507be12b803e83d3113c035812a83cb06dc1d6412582c2025c0b3411b824a046a042c085010107760ee81b7034e106a0eec3c7035e07720f1c07303bf09c40e741dd87ee01cc019824107ae0dec0e7c0b702fe052404041c7842602a40f6418f80de00d20c6c15907fd06060b080ee829f0a2c22e80fb81f6077c0a7416d8096054208dc013023504560af8035014a0a6422e8029022a054209ac099053e04d2020c04101fd05960078000825301cc0b2405180e605d406581b900a204a2084c0ff00ee0a4c0b7844b02da047a081c00f0479011e0128120801b011c0064101816e0172074c12f0205029e0af829908ba029c01440e5821209e206ec0b70101030607280f6812b010c0c781da807700ec01f80c100890236000829b0552037203bc15f08a203fa033c159015a019a00ec1b70791001e0438077003a001a03dc2a300f60434024c049007d01860af80e8805f05cc00981dc804b00bc030818d0049009e04a80268053057c080401d811a00a400e410382be040a070c15f039e065a030c02f004e0094070806082cb09340cb414b82e6071c154814a81cb039407fc15f01fd00160de8004825308541044067830205940334097812e0532093c1270251046e0b9811a839b071c01940e9838e0aa407441c780260002081c16f08c5037608080a7825e040c090406781f60a44146826f014e0374033418180de113c0198181014e09bc0f281cd00cd070e0e2803282cb071c0e1806702ca029c13641298252000a0f0c0ad02fb032c0ba817c83bf05bc091811e83bb09340a7417f80e605fa078c07301e1076e039825480b701bc02d41d380de08f2095c21f03ed01a6095811e80cb01a4032815f007507460088000838b01c400040dd838a0792067c0dd019a033c02f41cf84660a8a0e5c16100f507260af80b700f506d60ba8150833705d40a7419982d20fea0cbc15f02990656039807107a2068c1fc419382be118a0c8c03f020202fc14d4003800606620c7c16f025e04820c1c123025e0472018c07300610216042807c8303060407d400d805e00320c0c06f050105fe227827b014503c605d80f082fb117c0454149810a05220b6c12301ed05ae05b803682d304ac08e4167817601720b2c15903c9056e05c80a2829302a403e413f8102021409f414780fa07ac04281f9010207d40a2c06b04e504fe09f807c825b01ac0fb40d982c204b2048c211041a03640484143817600da09fc0a9014504b605e803e80ef021c03b4005800a04c4080410f817a1102084c10d007d033e0678284820705bc0a840f583ee087410740ef81de0292079c0a903d503c615e801703e903be22e814c81db116407440eb88ca0532074c17302a1039e0fb8151043a05bc10840db830605f206bc07108c1035611381fc81a70894110407780de01da022c0690089033e15b826680030a1c00040c5850e09fa05fc28704b502ce1578258815f0bc415540a7858e0b3a052c2c30335027615c818e81370acc0c740998562063a000c23f0001024e118800080bf019402f408b80e60292040c071010101b60dd808a80c301b403040918456086a018c19b089a0b0c15f82af05a60a9c173803102a1022e0db842680f701cc22a407982c60402035c2c705a9) (ReplayFast.packedGroup 6 0x1b40cf807300ee041c01b4007800201b4037800700c2002c1fa806d0346007c02a806d02be01bc046800f002205540ab8159002e009200fc1ad0089002e036806f00c2001c023800b086201b4037815f011a0044007801f00ee041c012401f80da057c037808d002205bc0258121025e064400f80bd07c9007e00e81b1027a0d9a005c06d000e011c037806102be002c1f18437009a02f413a82d7014a07dc22081d7033a10ca005c06d00aa01b40af806f000e0004023808d02aa055c0ac803d0016005e0b781710096047c0908123025e03040148191020a0a5c05a825700d6019401d801f00560b8404d80d5044a07ca005c001000e011c036803d00de05540ab815902be006c0ff846702a201dc1518457020a04342218017089e0194013819d07ce04cc0ea81f703e602d4113800a807b01b40af806f011a01840aa8157033a10ec01e816f02e2012c08f8121024604bc0608029020a0a5c12b8065007600ac198809a807b003c0af819302a204bc22b805b0079011e036806f00c2001c00083f500da0154036815f00de02340078011033e05540ab802502de05c4025811f0242048c09780c10052041414b825700ca00ec015832f013500960c9812f02420d0c1b2802506a5001e00381a3035a0102003c001009201b401f806f000e00dc020c06d007e108a003c001009201b401f815f00a201bc0838041018201dc07f800f024605bc149811f013e09ac1f5800706ad00fe0af80bb007e011c027804b01ca059a023c15f00f6054201bc15f00a2067420a83df02be02540078011006e0d3c215834106c206dc0238069084901260cf806d02be0144209804900ab041c0844049833e01bc0aa815700da057c04a802f052e095c13d845700ca05440b78171009e012c08f805d0076048c05b826101820c6c082809c805f003c008815f005204bc090816f02a20a8c086802f016e01240e4402f86760d6401283468003000402a808907ea0654017405580da06b40948081008b068c211403d886e10e40b48354804f057c05e80d9021e07dc0fa803d00b2015c0ec804480030654000808900da065c150844b01f2041c15184430552057c0b2814b03a20cf404280e1025e0f541a5802706b90006036819705460aa4062844300e2057c039814b000202240408055033e105202ac3cd00aa0fa2045c3df00aa0f2a022c04501a5022603f806c80e301bc036815f029601c403f83f48103065c151810d02be0202013c027021d0216042807f086d02160cf807f086101c6036815f029a04a4151810d00e2020609280bb009101c6038806d00de057c0a5807f082901c6036815f00de052c0cf807f082501b600e806d07a6068c203401983da079c05481f9014600640fa406d803a0fcc03880b700da101c0b0804d01ce067413a82d7081204ac220406d881a067c20340318042053415182a90886031401c815a80130024066401b8062006c1d84055816e04fa01cc0a901420212010c15d012e0b0200dc031074600e4018802106d606540448055003606a41cc401b816e0ebc1c780810036077a02ac36b032a01540364089834a06b4010803107320eb41c781bb03c5008601883a300620dac01081a90072057c0188195035a01b40dd83bf01760222036c15f022a029414c845d00520544097816f02420edc1dd80bb01e50086018806d073200e40af8031016e00840d283af0113006c15182a9002e03140fb820300b900860188089004101b60188399006201b4044c19f075501b6010805583760eb2010c021075d00e600e80310749006e0b08151040e080400d805c806300c41c3803902be00c4201808900aa00c403681a9085901b602a80390062100c0d6842f018e00fc036800f011501a6074806880ab00c41f0803902be00c420180550113014420b40558062065401c815f080602dc02a8363006e0ca4195811100fe055c0aa8089085a04f4090811d02de036c0c98077030e050409a408982be01b4044808b86a201a407481688113003c081804304ea0764220407f82be03ac0c180e080c70a4415480fa80a3004c0b981da806f070c05b844f006e095c0244039806200742074031807200c41ba81b9037e00c40458175032a057c0c981b5025e0aa40b28050807300c401c808a80a30fd40cc834880730dd40ca80388063014401881bb00c606a41c04063806206fc02880cb011605d4076815f032601dc0ed812f020e004400781ad082a0d841a08047069d00c60ca808b00a200e40ba80cb006206b41c2403982ea00e2028c051011601fc1b94051811605d406580d700fe01440dd8381034a0e12028c175019601440ca806280ff032c0ba819501da057c0e4815108ae113c0dd807f034a0f7a03fc3ef033e0fb2028c08b032a02ac044838302b2066c0be82a901520dbc03f805106fe023c0b28344811302ac065817502be07240a883dd07820a8c0ac844502fa03fc054810700fa0f6404483388157032c0ba80bf070607241ee403982be00e2045c08b003a0fca045c08b003a02cc0ba801d06ee03b40d2840c811700741f9801d015600740598195011605d400e840b00c7018c22d408b82ea08e2031c153089e09ec031808b038e0822076c0bb039502ce06583f28157103c0dd8408809b02ac11e401d83e2024400e8195034e06bc0d583fb07a2))) (q (q (ReplayFast.packedGroup 5 0x3400780090006000400e8419000e0cfc0438107002e09d406e837a801b00041fb400782160032001c003023a04840bd8006800704ec001800700290026000841900220d7c0048275033e007a007c00f00020d32007c01d000210640078009038a09d414d837b004600960cf841c80470fdc05c819d0882063c20d81d900f100860008418803f06741fb841d0106106a00ec00100661012002c3ab033e0ebc1d3819d003a0eb400283a8803b06841d2400582ba0012001c1370005006e05e810f028a07da00cc13100f1000e09d8002802300441af401785320a2c07e818301ed00560bc811e800f001c0934003800e000a002c1950009002e0ca80928013065411e400786420006003800106d5001e003800106e9001e003800b02ba0024000805106f1002e000800900e60de41c281cd034a03c2004c015001200040d183728013001c004815d0016000400d80b906de00740a981590706006410c801f002e0e040ce837c803f02e4039845302fe0af42218038803b0574018401580020df2005c001002a001c004815d001601cc000808d06fe0df40ce8381036e016c2298457009e054200bc1b706fd002e000800b002b0dcc0d1837c8017001c004815d0002006c05c800b0706086400c81530042053c06482d701e9002e0ac80ad00ce018a004c001070a067c1be4007803a0ddc000c00700020e8a003c0070016009c00a815f0002006c00483bb0176009400080070016009c004801f0736068c00b4009803e0054003815f0002006c0ff807f014e05640aa827d05ae008c05d816703ee07d405180df01860354068800880470ef40d183a0803f001c0058027002a057c000801b016e007c011802582a60564012402782be009c08b81190325009e03980430226076a012c3bb07660ee40ce8019076e08640db83b4804703840948117074d007e05b80150016001c0af8001014e09d416b8441075e0eac0fb819d03ae0eb200bc00b000e00040708129022e0eca00ac19f00020eaa005c073000e057c000801b03fe0454077844f014a00d40ab815504ae115c14c806502a200a407f81890282041c0bb82ad015e098401680990076038c011805e800f000400e83a48003002c1fc800b000e00040a9818d003e0f12005c00b0082002c00a806d00e60184209401580e601b4005801502de04840978029052e09ec0d6815f012a013c08083d8802b06b4039806d02be054403b82a308ae041c222802f0029002e0d1819f00da000401f800702b2054c00b800b02e60f3c21f801f816201f40d981ea802f01b401f806d033e001c005816f024204bc0148297053609ec120808a8017) (ReplayFast.packedGroup 2 0x420d841d01720dec0f18163000e01e4029829703ae04b2006c19d0831002e000800983461062002c0750007000420c8003001a00240008005033a004c005837a80130004004400b8016111420d8019004900360008003082100260d084048007000c00083c6800f07540ec801a8007000c00083a88007)) (q (ReplayFast.packedGroup 1 0x107c065816b0016001c0018001001a033a005c00b00020f5a006c0010019001e00083f70122001c010400f80020dea003c19d000e00042024007833e) (ReplayFast.packedGroup 0 0x200241eb8007078e00141d483f7001e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10469 : (runProg 5 (evenMask 217) (s10469,get4 s10469 0) p10469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6527 := (m.poolC false [24, 58] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h52 h57 h67 h73 h74 h85 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s10469 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3119,(R (R (R Z7641 u21 21) u85 85) u89 89),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R (R Z960 u3 3) u51 51),Z3564,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5597,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2364 48),(R (R (R Z7339 u21 21) u75 75) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z314,Z3235,(R (R (R Z7674 u21 21) u52 52) u85 85),Z314⟩,⟨Z1255,Z3697,Z1255,Z1255⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z6466 u21 21) u85 85) u105 105),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u115 (R u113 Z2604 113) 115),(R Z7421 u77 77),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩⟩,⟨⟨(R Z588 u10 10),Z3328,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1419 32),Z3771,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2035 48),(R (R Z6827 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2734,(R (R Z7489 u21 21) u85 85),Z2734,Z2734⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z3439,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1606 96),Z3863,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2205,(R (R Z7116 u21 21) u85 85),Z2205,Z2205⟩,⟨Z2958,(R (R Z7577 u21 21) u85 85),Z2958,Z2958⟩⟩⟩,⟨⟨⟨Z186,(R Z3130 u57 57),(R (R Z7656 u21 21) u85 85),Z186⟩,⟨Z1031,Z3617,Z1031,Z1031⟩,⟨Z1854,Z5692,Z1854,Z1854⟩,⟨(R u48 Z2403 48),(R (R (R Z7347 u52 52) u75 75) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z353,(R u112 (R u96 Z3300 96) 112),(R (R Z7682 u21 21) u85 85),Z353⟩,⟨Z1307,Z3706,Z1307,Z1307⟩,⟨Z1959,(R (R Z6489 u21 21) u85 85),Z1959,Z1959⟩,⟨(R u115 (R u113 Z2614 113) 115),(R (R (R (R Z7427 u21 21) u77 77) u85 85) u105 105),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩⟩,⟨⟨Z632,Z3337,Z632,Z632⟩,⟨Z1466,Z3827,Z1466,Z1466⟩,⟨(R u48 Z2050 48),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2748,(R (R Z7508 u21 21) u85 85),Z2748,Z2748⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3467,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1647 96),Z3870,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2254 48),(R (R Z7293 u75 75) u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7606 u52 52),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z3157 u117 117) u121 121),(R (R (R Z7660 u21 21) u85 85) u105 105),(R u1 Z205 1)⟩,⟨(R Z1143 u85 85),Z3641,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1871,Z5707,Z1871,Z1871⟩,⟨(R u112 Z2475 112),(R (R Z7400 u77 77) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z405,Z3319,(R (R Z7706 u52 52) u89 89),Z405⟩,⟨(R u74 Z1353 74),Z3758,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z1989,(R Z6527 u89 89),Z1989,Z1989⟩,⟨(R u115 Z2626 115),(R (R (R Z7433 u21 21) u77 77) u85 85),(R u115 Z2626 115),(R u115 Z2626 115)⟩⟩,⟨⟨Z695,Z3394,Z695,Z695⟩,⟨(R u32 Z1520 32),Z3852,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6981 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R (R Z7567 u21 21) u85 85) u89 89),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3500,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1657 96),Z3881,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2308,(R (R Z7314 u52 52) u75 75),Z2308,Z2308⟩,⟨Z3018,Z7631,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z289,Z3189,(R (R (R (R Z7667 u21 21) u52 52) u85 85) u105 105),Z289⟩,⟨(R u32 Z1216 32),Z3649,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1891,(R (R Z6404 u21 21) u85 85),Z1891,Z1891⟩,⟨(R u112 Z2487 112),(R (R (R Z7411 u21 21) u77 77) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u74 Z504 74),Z3324,(R Z7725 u89 89),(R u74 Z504 74)⟩,⟨Z1375,Z3764,Z1375,Z1375⟩,⟨Z2016,(R (R Z6806 u21 21) u85 85),Z2016,Z2016⟩,⟨(R u49 Z2686 49),(R Z7465 u77 77),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z737,Z3428,Z737,Z737⟩,⟨(R u96 Z1549 96),Z3858,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u34 Z2144 34),(R Z7101 u52 52),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2803,(R (R (R Z7572 u21 21) u52 52) u85 85),Z2803,Z2803⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z3555,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5137,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨Z2329,(R (R (R Z7335 u21 21) u75 75) u85 85),Z2329,Z2329⟩,⟨Z3052,(R (R (R (R Z7637 u21 21) u52 52) u85 85) u89 89),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3120,(R (R (R Z7642 u21 21) u85 85) u89 89),Z141⟩,⟨(R (R Z962 u3 3) u51 51),Z3589,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1818,Z5671,Z1818,Z1818⟩,⟨(R u112 Z2376 112),(R (R (R Z7340 u21 21) u75 75) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z315,Z3264,(R (R (R Z7676 u21 21) u52 52) u85 85),Z315⟩,⟨(R (R Z1278 u9 9) u57 57),Z3699,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z1924,(R (R (R Z6472 u21 21) u52 52) u85 85),Z1924,Z1924⟩,⟨(R u115 (R u113 Z2605 113) 115),(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩⟩,⟨⟨Z590,Z3331,Z590,Z590⟩,⟨(R u32 Z1426 32),Z3773,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2038 48),(R (R Z6833 u52 52) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2742,(R Z7495 u52 52),Z2742,Z2742⟩⟩,⟨⟨(R Z774 u77 77),Z3452,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u32 Z1631 32),Z3866,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2209,(R (R Z7117 u21 21) u85 85),Z2209,Z2209⟩,⟨Z2959,(R Z7580 u89 89),Z2959,Z2959⟩⟩⟩,⟨⟨⟨Z187,(R Z3131 u57 57),(R (R Z7657 u21 21) u85 85),Z187⟩,⟨Z1036,Z3632,Z1036,Z1036⟩,⟨Z1864,Z5697,Z1864,Z1864⟩,⟨(R u48 Z2405 48),(R (R Z7386 u52 52) u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z377,(R u112 (R u96 Z3306 96) 112),(R (R Z7683 u21 21) u85 85),Z377⟩,⟨Z1312,Z3733,Z1312,Z1312⟩,⟨Z1960,(R (R Z6491 u21 21) u85 85),Z1960,Z1960⟩,⟨(R u115 (R u113 Z2615 113) 115),(R (R (R (R Z7428 u21 21) u52 52) u77 77) u85 85),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩⟩,⟨⟨Z633,Z3339,Z633,Z633⟩,⟨Z1485,Z3828,Z1485,Z1485⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6974 u21 21) u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2749,(R (R Z7510 u21 21) u85 85),Z2749,Z2749⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3488,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),Z3874,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2259 48),(R (R (R (R Z7295 u21 21) u75 75) u77 77) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7610,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3158,(R (R (R Z7661 u21 21) u52 52) u85 85),(R u1 Z212 1)⟩,⟨Z1147,Z3642,Z1147,Z1147⟩,⟨Z1885,Z5934,Z1885,Z1885⟩,⟨(R u112 Z2479 112),(R Z7407 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u74 Z497 74),Z3320,(R Z7708 u89 89),(R u74 Z497 74)⟩,⟨(R Z1355 u89 89),Z3760,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z1994,Z6584,Z1994,Z1994⟩,⟨(R u115 Z2663 115),(R (R Z7462 u52 52) u77 77),(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨(R Z697 u10 10),Z3395,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1532 32),Z3854,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2136,(R (R Z6986 u52 52) u89 89),Z2136,Z2136⟩,⟨Z2787,(R (R Z7569 u21 21) u85 85),Z2787,Z2787⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3503,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1658 96),Z3886,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2313,(R (R (R Z7320 u21 21) u75 75) u85 85),Z2313,Z2313⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7634 u21 21) u85 85) u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩⟩,⟨⟨⟨Z293,Z3210,(R (R (R Z7669 u21 21) u85 85) u105 105),Z293⟩,⟨(R u32 Z1219 32),Z3651,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1896 u33 33),(R Z6427 u52 52),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z7415 u77 77),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3325,(R Z7728 u89 89),(R (R Z534 u3 3) u9 9)⟩,⟨Z1376,Z3765,Z1376,Z1376⟩,⟨Z2018,(R Z6812 u52 52),Z2018,Z2018⟩,⟨(R u49 Z2692 49),(R Z7466 u77 77),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z739,Z3430,Z739,Z739⟩,⟨(R u96 Z1556 96),Z3859,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2183 u98 98) u105 105),(R (R (R Z7107 u21 21) u85 85) u89 89),(R (R Z2183 u98 98) u105 105),(R (R Z2183 u98 98) u105 105)⟩,⟨(R Z2862 u52 52),(R (R Z7574 u21 21) u85 85),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨Z920,Z3559,Z920,Z920⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5257,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨Z2335,(R (R (R (R Z7336 u21 21) u75 75) u85 85) u105 105),Z2335,Z2335⟩,⟨(R Z3077 u52 52),(R (R (R Z7638 u21 21) u85 85) u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3121,(R (R (R Z7653 u21 21) u85 85) u105 105),Z159⟩,⟨Z989,Z3595,Z989,Z989⟩,⟨(R u34 Z1819 34),Z5679,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u112 Z2388 112),(R (R (R Z7341 u21 21) u75 75) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u48 (R u32 Z3274 32) 48),(R (R Z7680 u21 21) u85 85),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1279 u9 9) u57 57),Z3703,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u34 Z1930 34),(R (R Z6480 u21 21) u85 85),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u115 (R u113 Z2612 113) 115),(R (R (R Z7425 u21 21) u77 77) u85 85),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩⟩,⟨⟨(R Z591 u10 10),Z3333,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1431 32),Z3774,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2044 48),(R (R (R Z6920 u21 21) u75 75) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2743,(R (R (R Z7501 u21 21) u85 85) u89 89),Z2743,Z2743⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3456,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1636 32),Z3868,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2240 u75 75),(R (R Z7122 u52 52) u89 89),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7582 u52 52) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z3152 u117 117) u121 121),(R (R Z7658 u21 21) u85 85),(R (R Z189 u66 66) u67 67)⟩,⟨Z1095,Z3637,Z1095,Z1095⟩,⟨(R Z1866 u98 98),Z5704,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2431 112),(R Z7398 u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z379,(R u112 (R u96 Z3309 96) 112),(R (R Z7684 u21 21) u85 85),Z379⟩,⟨Z1316,Z3741,Z1316,Z1316⟩,⟨(R Z1976 u98 98),(R (R Z6492 u21 21) u85 85),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u115 (R u113 Z2616 113) 115),(R (R (R Z7430 u21 21) u77 77) u85 85),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨Z634,Z3351,Z634,Z634⟩,⟨(R Z1490 u21 21),Z3829,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z6975 u21 21) u85 85) u105 105),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2754,(R Z7540 u52 52),Z2754,Z2754⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3493,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1654 96),Z3875,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2261 48),(R (R (R Z7301 u52 52) u75 75) u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7619 u52 52),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩⟩,⟨⟨⟨Z247,Z3163,(R (R Z7665 u21 21) u85 85),Z247⟩,⟨Z1148,Z3644,Z1148,Z1148⟩,⟨Z1886,Z6012,Z1886,Z1886⟩,⟨(R u112 Z2482 112),(R Z7409 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u74 Z498 74),Z3322,(R Z7709 u89 89),(R u74 Z498 74)⟩,⟨Z1370,Z3761,Z1370,Z1370⟩,⟨Z2001,(R Z6656 u52 52),Z2001,Z2001⟩,⟨(R Z2680 u114 114),(R Z7463 u77 77),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z735,Z3424,Z735,Z735⟩,⟨(R u32 Z1534 32),Z3855,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u34 Z2138 34),(R Z6990 u89 89),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2801,(R (R Z7570 u21 21) u85 85),Z2801,Z2801⟩⟩,⟨⟨Z883,Z3505,Z883,Z883⟩,⟨(R u34 Z1723 34),Z4848,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2314,(R (R (R (R Z7332 u21 21) u75 75) u85 85) u89 89),Z2314,Z2314⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7635 u21 21) u85 85) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3211,(R (R (R Z7671 u21 21) u85 85) u105 105),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1221 32),Z3665,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z6450 u21 21) u85 85) u89 89),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u115 (R u113 Z2602 113) 115),(R Z7419 u77 77),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3326,(R Z7731 u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨Z1380,Z3767,Z1380,Z1380⟩,⟨Z2019,(R (R Z6821 u21 21) u85 85),Z2019,Z2019⟩,⟨(R u49 Z2693 49),(R (R Z7477 u52 52) u77 77),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z743,Z3434,Z743,Z743⟩,⟨(R u32 Z1575 32),Z3860,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2203,(R (R Z7110 u21 21) u85 85),Z2203,Z2203⟩,⟨(R Z2866 u52 52),(R (R Z7575 u21 21) u85 85),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z3560,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5362,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2344 u77 77) u105 105),(R (R (R (R Z7337 u21 21) u52 52) u75 75) u85 85),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨(R Z3078 u52 52),(R (R (R Z7639 u21 21) u85 85) u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3125,(R (R (R Z7654 u21 21) u52 52) u85 85),(R (R Z164 u2 2) u3 3)⟩,⟨Z992,Z3613,Z992,Z992⟩,⟨(R u34 Z1822 34),Z5686,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2401,(R (R (R Z7342 u21 21) u75 75) u85 85),Z2401,Z2401⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u48 (R u32 Z3283 32) 48),(R (R Z7681 u21 21) u85 85),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1280 u9 9) u57 57),Z3704,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z1954,(R (R Z6488 u21 21) u85 85),Z1954,Z1954⟩,⟨(R u115 (R u113 Z2613 113) 115),(R (R (R Z7426 u21 21) u77 77) u85 85),(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩⟩,⟨⟨(R u74 Z606 74),Z3335,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1432 32),Z3823,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2047 48),(R Z6965 u52 52),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2744,(R (R (R Z7505 u21 21) u85 85) u105 105),Z2744,Z2744⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3465,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1642 32),Z3869,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2248 48),(R Z7161 u52 52),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7584 u89 89),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z3153 u117 117) u121 121),(R (R Z7659 u21 21) u85 85),(R u1 Z199 1)⟩,⟨Z1140,Z3639,Z1140,Z1140⟩,⟨(R Z1870 u98 98),Z5706,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u48 Z2471 48),(R (R (R Z7399 u21 21) u77 77) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z380,(R u112 (R u96 Z3310 96) 112),(R (R Z7687 u21 21) u85 85),Z380⟩,⟨(R Z1333 u10 10),Z3756,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z1977,(R (R Z6511 u52 52) u89 89),Z1977,Z1977⟩,⟨(R u115 (R u113 Z2617 113) 115),(R (R (R Z7432 u21 21) u77 77) u85 85),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩⟩,⟨⟨Z638,Z3393,Z638,Z638⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z3847,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6980 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2781 u114 114) u117 117),Z7544,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3496,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1656 96),Z3878,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2295,(R (R (R Z7308 u21 21) u75 75) u85 85),Z2295,Z2295⟩,⟨Z2999,Z7628,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z287,Z3184,(R (R Z7666 u21 21) u85 85),Z287⟩,⟨Z1167,Z3647,Z1167,Z1167⟩,⟨Z1887,(R (R Z6402 u21 21) u85 85),Z1887,Z1887⟩,⟨(R u112 Z2484 112),(R Z7410 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u74 Z501 74),Z3323,(R Z7710 u89 89),(R u74 Z501 74)⟩,⟨Z1374,Z3763,Z1374,Z1374⟩,⟨Z2007,Z6680,Z2007,Z2007⟩,⟨(R u49 Z2682 49),(R Z7464 u77 77),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z736,Z3427,Z736,Z736⟩,⟨(R u32 Z1535 32),Z3856,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u34 Z2141 34),Z7014,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2802,(R (R (R Z7571 u21 21) u85 85) u105 105),Z2802,Z2802⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z3506,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5001,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨Z2319,(R (R (R Z7334 u21 21) u75 75) u85 85),Z2319,Z2319⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩⟩,⟨⟨⟨Z300,Z3222,(R (R (R Z7672 u21 21) u85 85) u105 105),Z300⟩,⟨(R u96 Z1238 96),Z3680,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z6452 u21 21) u85 85) u89 89),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u115 (R u113 Z2603 113) 115),(R Z7420 u77 77),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3327,Z7815,(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1408 u89 89),Z3769,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2028,(R (R (R Z6822 u21 21) u85 85) u105 105),Z2028,Z2028⟩,⟨(R u49 Z2698 49),(R Z7484 u77 77),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z748,Z3437,Z748,Z748⟩,⟨(R u32 Z1576 32),Z3861,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2204,(R (R (R Z7111 u21 21) u85 85) u105 105),Z2204,Z2204⟩,⟨Z2946,(R (R Z7576 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z3561,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5453,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2360 48),(R (R (R Z7338 u21 21) u75 75) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3105,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3105,Z3105⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10469 ok10469)
