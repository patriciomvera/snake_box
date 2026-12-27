import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s39125 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391797) (lf 8560090981101837107236) (lf 90117)) (node (lf 64325255864371) (lf 8855148809891132719132) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465229) (lf 8043699252721969889338) (lf 5436465229) (lf 5436465229)) (node (lf 13429734148749316948012) (lf 1126030759531855982) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 14026940557) (lf 3514795) (lf 13153910852) (lf 14026940557)) (node (lf 67624059232307) (lf 9297933719155262193694) (lf 67624059232307) (lf 67624059232307)) (node (lf 47834326425623) (lf 909815644810723340) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982748852) (lf 1071941381091704846) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 17044242358287) (lf 3539327) (lf 9003083072441500418116) (lf 17044242358287)) (node (lf 499761) (lf 7600977385056530694184) (lf 499761) (lf 499761)) (node (lf 138003407790235) (lf 88521021374490) (lf 138003407790235) (lf 138003407790235)) (node (lf 1144052860663316666) (lf 1108013059601661966) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 15637815465) (lf 7600770206279531741200) (lf 15637815465) (lf 15637815465)) (node (lf 43435877294091) (lf 8043618181331607306286) (lf 43435877294091) (lf 43435877294091)) (node (lf 2105553) (lf 17248927854) (lf 2105553) (lf 2105553)) (node (lf 3178765) (lf 7453223280784909303834) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13490135185) (lf 3547567) (lf 9224480012531250675748) (lf 13490135185)) (node (lf 16443154611) (lf 8043555121041219354652) (lf 16443154611) (lf 16443154611)) (node (lf 14027432081) (lf 9371864833728054919240) (lf 14027432081) (lf 14027432081)) (node (lf 140203907735783) (lf 84671790792716) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1252030385236410391) (lf 3309933) (lf 16778215494) (lf 1252030385236410391)) (node (lf 9224227824150620029082) (lf 7600896314765679738910) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973401673) (lf 1318926) (lf 5973401673) (lf 5973401673)) (node (lf 136905775308983) (lf 127550328455182) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 122058542678175) (lf 1080958476085649452) (lf 1126030756914511942) (lf 122058542678175)) (node (lf 2105521) (lf 7527055302971760164908) (lf 2105521) (lf 2105521)) (node (lf 14832853197) (lf 1157559255659610148) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513900345000124) (lf 1071941381091704854) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103365704188044) (lf 9371765723749927010320) (lf 103365704188044) (lf 103365704188044)) (node (lf 1053962173398221003) (lf 9150548926545760272430) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16040927463) (lf 1107983375673507890) (lf 16040927463) (lf 16040927463)) (node (lf 3293463) (lf 111061009776666) (lf 3293463) (lf 3293463)))) (node (node (node (lf 42333143965709) (lf 3490121) (lf 107759387836454) (lf 42333143965709)) (node (lf 65424633159703) (lf 7379535384781250838556) (lf 65424633159703) (lf 65424633159703)) (node (lf 14631485651) (lf 9372081008709192351820) (lf 14631485651) (lf 14631485651)) (node (lf 62129856946281) (lf 135249326424076) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 50029859676187) (lf 3277173) (lf 134155988795496) (lf 50029859676187)) (node (lf 12685107357) (lf 9371873817837565493278) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 141303216979982) (lf 16711885001) (lf 16711885001)) (node (lf 113643749955258445950812216) (lf 16778215438) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29139809902597) (lf 1117004865827602467) (lf 29139809902597) (lf 29139809902597)) (node (lf 117111747322053) (lf 7600896322462261133356) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604047) (lf 141303753916454) (lf 8523604047) (lf 8523604047)) (node (lf 140204310388927) (lf 11945787414) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3288719401) (lf 7895909108658213191704) (lf 3288719401) (lf 3288719401)) (node (lf 114912724082885) (lf 8043699249423435006004) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835899593) (lf 141303619682374) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359007) (lf 1044919782925189146) (lf 3359007) (lf 3359007)))) (node (node (node (lf 25839664226315) (lf 3293523) (lf 1071972167417741350) (lf 25839664226315)) (node (lf 3825639449) (lf 8043708243428550230044) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206611) (lf 9372063014101892137072) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867061) (lf 2550317070) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 119859250954395) (lf 3244411) (lf 1044932977064722482) (lf 119859250954395)) (node (lf 8523341871) (lf 7600842277067709333544) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357895706) (lf 127554154201110) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 69827243499579) (lf 130849266253838) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1324087979945549858) (lf 7600743184681767469072) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 57729259987013) (lf 9371900847131911159852) (lf 57729259987013) (lf 57729259987013)) (node (lf 761937) (lf 13557047370) (lf 761937) (lf 761937)) (node (lf 3219847) (lf 107759387836438) (lf 3219847) (lf 3219847))) (node (node (lf 16174686377) (lf 8855401009271242670104) (lf 16174686377) (lf 16174686377)) (node (lf 52232104534031) (lf 9371846809433940754486) (lf 52232104534031) (lf 52232104534031)) (node (lf 7449960523) (lf 1108000967859552338) (lf 7449960523) (lf 7449960523)) (node (lf 3457321) (lf 90164651409444) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548875) (lf 3359031) (lf 9076680879959936892964) (lf 548875)) (node (lf 64325255864357) (lf 6346436651858344083484) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448841) (lf 9371873833230728282170) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574799) (lf 1157562559697469558) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295474329) (lf 3228003) (lf 13154222148) (lf 14295474329)) (node (lf 67624193450011) (lf 8043564129339985739806) (lf 67624193450011) (lf 67624193450011)) (node (lf 65426780905495) (lf 141296640294924) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040562678857908) (lf 90164651393038) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52228882915343) (lf 1116976278524944408) (lf 1044946171204288582) (lf 52228882915343)) (node (lf 1564857) (lf 7896134297435675148328) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029609626) (lf 1157552657918656538) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084845) (lf 137447141638158) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 59926672416805) (lf 8043537100045640073232) (lf 59926672416805) (lf 59926672416805)) (node (lf 58829979639883) (lf 7600959373956556062766) (lf 58829979639883) (lf 58829979639883)) (node (lf 194620672196642) (lf 17248977012) (lf 194620672196642) (lf 194620672196642)) (node (lf 3260687) (lf 9076536759274302636058) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1006739467) (lf 3260741) (lf 13556596774) (lf 1006739467)) (node (lf 16443154597) (lf 6862972507520915324956) (lf 16443154597) (lf 16443154597)) (node (lf 1728595) (lf 9372081006510169096264) (lf 1728595) (lf 1728595)) (node (lf 140203773485263) (lf 9395552268) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10256777044239291973655) (lf 3285391) (lf 130855440597066) (lf 10256777044239291973655)) (node (lf 4094124085) (lf 8855274911780210950174) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 10805100558) (lf 8120901717) (lf 8120901717)) (node (lf 135805189939383) (lf 135247849373710) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 270361) (lf 963865983540813870) (lf 9076843030437243453514) (lf 270361)) (node (lf 581699) (lf 6862999537914772619308) (lf 581699) (lf 581699)) (node (lf 16980353237) (lf 2105382) (lf 16980353237) (lf 16980353237)) (node (lf 69827243729007) (lf 801730896981164054) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 34637770711055) (lf 7600977371862391160848) (lf 34637770711055) (lf 34637770711055)) (node (lf 128657491869899) (lf 9298239972726016966702) (lf 128657491869899) (lf 128657491869899)) (node (lf 1908841) (lf 141300398391364) (lf 1908841) (lf 1908841)) (node (lf 3473689) (lf 130852219371546) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42334217805837) (lf 3244363) (lf 115454224416806) (lf 42334217805837)) (node (lf 135802505322675) (lf 7896044218846057807900) (lf 135802505322675) (lf 135802505322675)) (node (lf 51132995625029) (lf 9150666037728258162766) (lf 51132995625029) (lf 51132995625029)) (node (lf 111225898279995991998988336) (lf 945832893065248780) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 50031738740763) (lf 3277175) (lf 16375513196) (lf 50031738740763)) (node (lf 16980091061) (lf 9371909846634584522782) (lf 16980091061) (lf 16980091061)) (node (lf 51133398278171) (lf 135248588226574) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775456473) (lf 1044932977064558606) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10773132750418740527108) (lf 1135023662652096579) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125358017413317) (lf 7527172396562072010796) (lf 125358017413317) (lf 125358017413317)) (node (lf 14967070927) (lf 11946696754) (lf 14967070927) (lf 14967070927)) (node (lf 2105473) (lf 14093533206) (lf 2105473) (lf 2105473))) (node (node (lf 3288702993) (lf 6862900447727854010392) (lf 3288702993) (lf 3288702993)) (node (lf 121509793849485) (lf 7896134304032744914996) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835670185) (lf 141304022384710) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227941) (lf 1107970178647900186) (lf 3227941) (lf 3227941)))) (node (node (node (lf 25840603750411) (lf 3359063) (lf 1071984262045827110) (lf 25840603750411)) (node (lf 8120639513) (lf 8855419025868775440412) (lf 8120639513) (lf 8120639513)) (node (lf 16443416787) (lf 2105377) (lf 16443416787) (lf 16443416787)) (node (lf 1675407239156768820) (lf 111055640641550) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 51129237069837) (lf 3391869) (lf 909834881834991684) (lf 51129237069837)) (node (lf 12819325087) (lf 9150368779262130241576) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139083) (lf 130852689133590) (lf 138003542139083) (lf 138003542139083)) (node (lf 13946306041455445753914) (lf 945866977925742606) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 31338833174565) (lf 6346382602065745772560) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101532535098593321028) (lf 9372026947921477763116) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1827037) (lf 14093918290) (lf 1827037) (lf 1827037)) (node (lf 3285391) (lf 127550328717334) (lf 3285391) (lf 3285391))) (node (node (lf 32439284441139) (lf 6198817663272125448220) (lf 32439284441139) (lf 32439284441139)) (node (lf 100948774286038799349235726) (lf 9371900852629469298742) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 1157555961688080488) (lf 16040943819) (lf 16040943819)) (node (lf 3506477) (lf 107763145932836) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 4630814725) (lf 3473723) (lf 1125990074983956516) (lf 4630814725)) (node (lf 11363716799950966136882) (lf 8043537106642709839900) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436416017) (lf 9150566947541339553850) (lf 5436416017) (lf 5436416017)) (node (lf 69826438324271) (lf 76970511679500) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14228357272) (lf 3178857) (lf 137452107808836) (lf 14228357272)) (node (lf 138001394393267) (lf 6862999530218191224862) (lf 138001394393267) (lf 138001394393267)) (node (lf 135804653068499) (lf 10804707342) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528440148023) (lf 1071946878649925646) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52231030431767) (lf 1134993975837745182) (lf 1126010965704917062) (lf 52231030431767)) (node (lf 1548473) (lf 9371873823335123632168) (lf 1548473) (lf 1548473)) (node (lf 6241869853) (lf 1107974029354909722) (lf 6241869853) (lf 6241869853)) (node (lf 68727329366077) (lf 1126034055449444366) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11068316686594672459788) (lf 8043555114444149587984) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 99740291233317385855918146) (lf 8855355985369596788782) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15705358564) (lf 16778215457) (lf 15705358564) (lf 15705358564)) (node (lf 3440913) (lf 1044919782924927002) (lf 3440913) (lf 3440913)))) (node (node (node (lf 5033287691) (lf 3211591) (lf 15972810790) (lf 5033287691)) (node (lf 31339772796951) (lf 6862999529118679597084) (lf 31339772796951) (lf 31339772796951)) (node (lf 1522263958689046594) (lf 9371900864724097204300) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 140203773255855) (lf 107761535320076) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10330573028833030774806) (lf 3408241) (lf 127557442535506) (lf 10330573028833030774806)) (node (lf 4094074925) (lf 8043681222930297585694) (lf 4094074925) (lf 4094074925)) (node (lf 8120901657) (lf 115459526115342) (lf 8120901657) (lf 8120901657)) (node (lf 1117028512710705334) (lf 573454) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1319065) (lf 1116991671687995444) (lf 9224480056511715786868) (lf 1319065)) (node (lf 46734412161093) (lf 7896017206044386557996) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353181) (lf 115459526115366) (lf 16980353181) (lf 16980353181)) (node (lf 115457138711704186097745982) (lf 4697931798) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12752126127) (lf 8043708236831480463376) (lf 12752126127) (lf 12752126127)) (node (lf 42336231399437) (lf 9371765743541136310324) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500509225) (lf 111061479538758) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244315) (lf 7231925402294775332890) (lf 3244315) (lf 3244315)))) (node (node (node (lf 112710479126669) (lf 3457357) (lf 135247849635878) (lf 112710479126669)) (node (lf 135252279746738) (lf 9297996768450533867548) (lf 135252279746738) (lf 135252279746738)) (node (lf 64327672045637) (lf 9372081009808703979598) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192074417) (lf 1098955282677547020) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 85232590957989897477251082) (lf 3408249) (lf 135255903092846) (lf 85232590957989897477251082)) (node (lf 4228341815) (lf 9371927861033094037534) (lf 4228341815) (lf 4228341815)) (node (lf 67626341195859) (lf 270358) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445854497302812229816) (lf 909834881834975246) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 125906229502117) (lf 1144046255204073539) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664488512367419458) (lf 7822347323339725979692) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 17114587351) (lf 13154394180) (lf 17114587351) (lf 17114587351)) (node (lf 1056881) (lf 16375513110) (lf 1056881) (lf 1056881))) (node (node (lf 7583703057) (lf 8043492068447412797464) (lf 7583703057) (lf 7583703057)) (node (lf 8117504253868195217548) (lf 8043735278220454035508) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150634525732254580904) (lf 141300801044554) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162407) (lf 1044919783193903130) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9961593097067841052682) (lf 3359067) (lf 111062620389426) (lf 9961593097067841052682)) (node (lf 16711622839) (lf 9372026939125384740892) (lf 16711622839) (lf 16711622839)) (node (lf 16443416773) (lf 141296639524876) (lf 16443416773) (lf 16443416773)) (node (lf 139104933028053) (lf 130849265860622) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10478164998020239958028) (lf 3506557) (lf 8560199085085080240196) (lf 10478164998020239958028)) (node (lf 17114325175) (lf 9371765736944066543656) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356819) (lf 135250735710230) (lf 138003676356819) (lf 138003676356819)) (node (lf 139105067163867) (lf 1098989367538040846) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 10920724719606218145828) (lf 7600761199080276983824) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14564270277) (lf 7527082325669036064814) (lf 14564270277) (lf 14564270277)) (node (lf 1826977) (lf 15570313320) (lf 1826977) (lf 1826977)) (node (lf 3350935) (lf 1071984262045827094) (lf 3350935) (lf 3350935))) (node (node (lf 1378133375436873762) (lf 6715326497336932417564) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 131406606491851) (lf 9371909859828724056118) (lf 131406606491851) (lf 131406606491851)) (node (lf 68726792478765) (lf 1157562558757945448) (lf 68726792478765) (lf 68726792478765)) (node (lf 3506479) (lf 127554355527716) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1646737) (lf 3440961) (lf 9224281854147646013476) (lf 1646737)) (node (lf 103915996995749) (lf 7527046286976412385308) (lf 103915996995749) (lf 103915996995749)) (node (lf 16174948559) (lf 9372062984415078187066) (lf 16174948559) (lf 16174948559)) (node (lf 13503584176538449985582) (lf 9395421196) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 30238650343447) (lf 3457387) (lf 884806) (lf 30238650343447)) (node (lf 138001528610971) (lf 8043600158137004769310) (lf 138001528610971) (lf 138001528610971)) (node (lf 135254427492562) (lf 2550407182) (lf 135254427492562) (lf 135254427492562)) (node (lf 1684412239320891446) (lf 107756703236110) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 104464343359642) (lf 1116985074618228776) (lf 1099005860212703302) (lf 104464343359642)) (node (lf 1515697) (lf 9372062974519473537064) (lf 1515697) (lf 1515697)) (node (lf 8389369933) (lf 11007172644) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792886373586534460) (lf 84667093172246) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 846773498580074636) (lf 7527082309176361648144) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 99740291233317385788735498) (lf 9150512897748741242926) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443547845) (lf 97867339972658) (lf 16443547845) (lf 16443547845)) (node (lf 3162391) (lf 1125984577425555482) (lf 3162391) (lf 3162391)))) (node (node (node (lf 42334217674763) (lf 3342663) (lf 909824986230177830) (lf 42334217674763)) (node (lf 34638307680295) (lf 6863008536317934354460) (lf 34638307680295) (lf 34638307680295)) (node (lf 119861130461395) (lf 9298239989218691383372) (lf 119861130461395) (lf 119861130461395)) (node (lf 9372026984762365821102) (lf 127552744914956) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1777817) (lf 3506545) (lf 135254024044626) (lf 1777817)) (node (lf 8389107757) (lf 9371864810638310735902) (lf 8389107757) (lf 8389107757)) (node (lf 14564384921) (lf 10805411854) (lf 14564384921) (lf 14564384921)) (node (lf 66528440393817) (lf 884750) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 417827) (lf 1080973869248479299) (lf 417827) (lf 417827)) (node (lf 11953868503918762827842) (lf 6863008545114027376684) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 6376087583) (lf 130852689133606) (lf 6376087583) (lf 6376087583)) (node (lf 140204578889919) (lf 7248068630) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 130854635831471) (lf 6346382606463792283672) (lf 130854635831471) (lf 130854635831471)) (node (lf 59929625468997) (lf 7527172400960118521908) (lf 59929625468997) (lf 59929625468997)) (node (lf 1621361843598065704) (lf 141302814277702) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3391773) (lf 9224173762259030786074) (lf 3391773) (lf 3391773)))) (node (node (node (lf 112160656195725) (lf 3162451) (lf 1071967769371164710) (lf 112160656195725)) (node (lf 3825655861) (lf 7822338307344378200092) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530437) (lf 9298239994716249522262) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445818464106941382832) (lf 9002920912068589207564) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120409073901723) (lf 3506553) (lf 137455463252086) (lf 120409073901723)) (node (lf 4228309039) (lf 7527046293573482151976) (lf 4228309039) (lf 4228309039)) (node (lf 50033349713947) (lf 10805100566) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827377979499) (lf 111055641034766) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 125356406538405) (lf 5829855753602429288464) (lf 125356406538405) (lf 125356406538405)) (node (lf 1468220762757849154) (lf 9298086849239174463532) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 17114587295) (lf 1056838) (lf 17114587295) (lf 17114587295)) (node (lf 2105585) (lf 97861232902166) (lf 2105585) (lf 2105585))) (node (node (lf 11879686313) (lf 7600842268271616311320) (lf 11879686313) (lf 11879686313)) (node (lf 44535523106831) (lf 7896044233139708969014) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449976939) (lf 1107996569813041226) (lf 7449976939) (lf 7449976939)) (node (lf 3309863) (lf 1125984577426128922) (lf 3309863) (lf 3309863)))) (node (node (node (lf 82209907429036952849072140) (lf 3408225) (lf 130853829984306) (lf 82209907429036952849072140)) (node (lf 16711622825) (lf 6862963501421172195358) (lf 16711622825) (lf 16711622825)) (node (lf 65426915254343) (lf 10805673996) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461525) (lf 84664945688590) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12684861581) (lf 3408255) (lf 8781695121958818873412) (lf 12684861581)) (node (lf 516157) (lf 9371783751342576058408) (lf 516157) (lf 516157)) (node (lf 138003676356763) (lf 10335035418) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204578660539) (lf 1071972167417741326) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 128104984289445) (lf 9371648630159615164432) (lf 128104984289445) (lf 128104984289445)) (node (lf 1044953874766045380) (lf 7600878309163263246382) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1810593) (lf 1056876) (lf 1810593) (lf 1810593)) (node (lf 3514795) (lf 90170288537626) (lf 3514795) (lf 3514795))) (node (node (lf 12215287987) (lf 7600770212876601507868) (lf 12215287987) (lf 12215287987)) (node (lf 1071978771065200842) (lf 9372062982216054931510) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 62129722466349) (lf 141303753916524) (lf 62129722466349) (lf 62129722466349)) (node (lf 3227955) (lf 135250937036836) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 801730900873592868) (lf 286725)) (node (lf 33538661834789) (lf 9150296715071022415900) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436465225) (lf 9371864826031473524794) (lf 5436465225) (lf 5436465225)) (node (lf 13429788191944845393964) (lf 1157562559160598638) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 114910844559501) (lf 3539297) (lf 111063828348996) (lf 114910844559501)) (node (lf 67624059232283) (lf 6862972508620426952734) (lf 67624059232283) (lf 67624059232283)) (node (lf 65426781003799) (lf 945844441829752844) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135043461982617780) (lf 1098962979258581006) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 34636696870935) (lf 1116971880478433296) (lf 9076870048736472842308) (lf 34636696870935)) (node (lf 466993) (lf 8043699242826365239336) (lf 466993) (lf 466993)) (node (lf 9224371956933029675210) (lf 141297579507738) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1135045110511911098) (lf 130849266565134) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 15637881001) (lf 7895918111459421437968) (lf 15637881001) (lf 15637881001)) (node (lf 58829979623499) (lf 8855274920576303972398) (lf 58829979623499) (lf 58829979623499)) (node (lf 1712289) (lf 16375513121) (lf 1712289) (lf 1712289)) (node (lf 3244301) (lf 8560027925209495666714) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13490266257) (lf 3178821) (lf 11945787430) (lf 13490266257)) (node (lf 12416622757) (lf 9297933718055750565916) (lf 12416622757) (lf 12416622757)) (node (lf 16174948553) (lf 8855365006862502707272) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735759) (lf 8781343810401557757964) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1252047977422454807) (lf 3342701) (lf 115462277578826) (lf 1252047977422454807)) (node (lf 1126004373065261210) (lf 7822257243650597011486) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901719) (lf 1056782) (lf 8120901719) (lf 8120901719)) (node (lf 140204310323415) (lf 7248068622) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1318945) (lf 1116987273641484332) (lf 1126034055449444422) (lf 1318945)) (node (lf 2105505) (lf 7600842279266732589100) (lf 2105505) (lf 2105505)) (node (lf 16980353243) (lf 1157560355171254308) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606779068) (lf 1098962979258581014) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 846773498580074636) (lf 7527109330774125920272) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119860593524939) (lf 9298122879135705120814) (lf 119860593524939) (lf 119860593524939)) (node (lf 16577798375) (lf 1157560356110778418) (lf 16577798375) (lf 16577798375)) (node (lf 3326231) (lf 115459056353306) (lf 3326231) (lf 3326231)))) (node (node (node (lf 42334217707533) (lf 3539273) (lf 1071964470836232230) (lf 42334217707533)) (node (lf 93696104730989123407855654) (lf 7527109337371195686940) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 8855392031758801862734) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 137448349712396) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 50031738724379) (lf 3309941) (lf 135255500439656) (lf 50031738724379)) (node (lf 16980091067) (lf 8043735266125826129950) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 134151224066062) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955258445145505848) (lf 882803388063301646) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10773132750418941878306) (lf 1080977167783411747) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 125907840344261) (lf 7822257251347178405932) (lf 125907840344261) (lf 125907840344261)) (node (lf 6375989279) (lf 137449758998566) (lf 6375989279) (lf 6375989279)) (node (lf 9445881521099733975230) (lf 13153894422) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3288719377) (lf 8043483061248158040088) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082829) (lf 8855355988668131672116) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803273) (lf 135250735710278) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440927) (lf 84669643669530) (lf 3440927) (lf 3440927)))) (node (node (node (lf 25840603766799) (lf 3342675) (lf 1098993765584617510) (lf 25840603766799)) (node (lf 8120639541) (lf 9371873816738053865500) (lf 8120639541) (lf 8120639541)) (node (lf 14832804051) (lf 9372081028500401651824) (lf 14832804051) (lf 14832804051)) (node (lf 66528305913909) (lf 180238) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 119859250970779) (lf 3277179) (lf 1107983372787433522) (lf 119859250970779)) (node (lf 8523341855) (lf 7895990182247599030312) (lf 8523341855) (lf 8523341855)) (node (lf 121510733439179) (lf 141302814277654) (lf 121510733439179) (lf 121510733439179)) (node (lf 67627146502203) (lf 134148203790350) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1324087980348203042) (lf 7895891089861657165840) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 57729796874311) (lf 9371909854331165917228) (lf 57729796874311) (lf 57729796874311)) (node (lf 1056857) (lf 17248632906) (lf 1056857) (lf 1056857)) (node (lf 3227907) (lf 1071964470836232214) (lf 3227907) (lf 3227907))) (node (node (lf 16174686353) (lf 9371909843336049639448) (lf 16174686353) (lf 16174686353)) (node (lf 61028197556239) (lf 9371864823832450269238) (lf 61028197556239) (lf 61028197556239)) (node (lf 8255266891) (lf 1157560358258262098) (lf 8255266891) (lf 8255266891)) (node (lf 3506473) (lf 945846087204519972) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1161964990027087876) (lf 3424567) (lf 909817289648947236) (lf 1161964990027087876)) (node (lf 64325524299813) (lf 6862945485923151052828) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965261) (lf 8043735281518988918842) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574767) (lf 693631310173945868) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295670937) (lf 3260771) (lf 130855037943876) (lf 14295670937)) (node (lf 67623924949019) (lf 8855220868584682405918) (lf 67623924949019) (lf 67623924949019)) (node (lf 103367511432038939215151126) (lf 1157555955514064908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 909817289648668686) (lf 2023543) (lf 2023543))) (node (node (lf 52231030431771) (lf 711654507528044572) (lf 111057922768966) (lf 52231030431771)) (node (lf 1564849) (lf 8043708250025619996712) (lf 1564849) (lf 1564849)) (node (lf 6241869909) (lf 88521021685786) (lf 6241869909) (lf 6241869909)) (node (lf 68727732084797) (lf 1099009158747635726) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 33538124849165) (lf 6862963493724590800912) (lf 33538124849165) (lf 33538124849165)) (node (lf 50033081278475) (lf 7896107279136445759534) (lf 50033081278475) (lf 50033081278475)) (node (lf 1892581) (lf 16510099574) (lf 1892581) (lf 1892581)) (node (lf 3293455) (lf 9224110711864247484442) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1812045835) (lf 3293509) (lf 14093533222) (lf 1812045835)) (node (lf 9002857885867424759972) (lf 7527055294175667142684) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 50033618231379) (lf 8855365009061525962828) (lf 50033618231379) (lf 50033618231379)) (node (lf 140203773485231) (lf 801717702841647116) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1252047979033116695) (lf 3309935) (lf 134153975529546) (lf 1252047979033116695)) (node (lf 4094124077) (lf 9150422816960100646942) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 111055640731662) (lf 5973385241) (lf 5973385241)) (node (lf 1144050661371723990) (lf 137447141064718) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 270353) (lf 1135002771930857507) (lf 9224471042715391262824) (lf 270353)) (node (lf 614467) (lf 7527082324569524437036) (lf 614467) (lf 614467)) (node (lf 14832803997) (lf 141299189956646) (lf 14832803997) (lf 14832803997)) (node (lf 69826975227999) (lf 90164651393046) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 61026049777679) (lf 7896125277042280857616) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 9372026949020989390894) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 1157555959272161348) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490073) (lf 134150754304026) (lf 3490073) (lf 3490073)))) (node (node (node (lf 80999653353768227677749252) (lf 3260747) (lf 7248330790) (lf 80999653353768227677749252)) (node (lf 104465954169010) (lf 8043618171436002656284) (lf 104465954169010) (lf 104465954169010)) (node (lf 64327672045651) (lf 9298239990318203011150) (lf 64327672045651) (lf 64327672045651)) (node (lf 111225898279995991730552880) (lf 1044912086343794700) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 50031738707979) (lf 3309943) (lf 16509747308) (lf 50031738707979)) (node (lf 12684992669) (lf 8855419026968287068190) (lf 12684992669) (lf 12684992669)) (node (lf 51133398212635) (lf 137449758998542) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775456441) (lf 97863783038990) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 99517413531813) (lf 1117024657037197379) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358554284229) (lf 7600977387255553949740) (lf 125358554284229) (lf 125358554284229)) (node (lf 17114587355) (lf 17248436274) (lf 17114587355) (lf 17114587355)) (node (lf 1056895) (lf 15570108438) (lf 1056895) (lf 1056895))) (node (node (lf 7583703085) (lf 7600770210677578252312) (lf 7583703085) (lf 7583703085)) (node (lf 114912724033677) (lf 8043708256622689763380) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063176) (lf 945866981079924810) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260709) (lf 1125984577425817626) (lf 3260709) (lf 3260709)))) (node (node (node (lf 43432789794827) (lf 3424599) (lf 1099009158747635750) (lf 43432789794827)) (node (lf 12416639157) (lf 9150566931048665137180) (lf 12416639157) (lf 12416639157)) (node (lf 14564368581) (lf 141302814277665) (lf 14564368581) (lf 14564368581)) (node (lf 1675405039931916340) (lf 115454224023566) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10478020867438799962124) (lf 3416479) (lf 1044942872669372484) (lf 10478020867438799962124)) (node (lf 17114325179) (lf 8855247895680004816936) (lf 17114325179) (lf 17114325179)) (node (lf 121510733373595) (lf 141303216979990) (lf 121510733373595) (lf 121510733373595)) (node (lf 13946297033705294348346) (lf 1044946171204288526) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 57727112241189) (lf 6641530507245635469328) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 9298276000423524368428) (lf 128107132035269) (lf 128107132035269)) (node (lf 1827033) (lf 17248698450) (lf 1827033) (lf 1827033)) (node (lf 3293443) (lf 7248330774) (lf 3293443) (lf 3293443))) (node (node (lf 11289668611578937106466) (lf 6346391615862070296604) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 100949364644900102929465358) (lf 8855401025763917086774) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250187) (lf 1157559260223012968) (lf 16846250187) (lf 16846250187)) (node (lf 3522861) (lf 11006427172) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1170973288927690757) (lf 3350935) (lf 7748542328248197529636) (lf 1170973288927690757)) (node (lf 11363716799950966136868) (lf 9297915703657241051164) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965201) (lf 9298140900131284402234) (lf 7583965201) (lf 7583965201)) (node (lf 61030076637231) (lf 909804095508955148) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 14228553880) (lf 3211625) (lf 13556596806) (lf 14228553880)) (node (lf 138001394393243) (lf 8043591150937750011934) (lf 138001394393243) (lf 138001394393243)) (node (lf 1108007568621101266) (lf 17247158286) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69826975031351) (lf 1098968476816801806) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86441664369572614550798358) (lf 900812289283219496) (lf 1044950569250865222) (lf 86441664369572614550798358)) (node (lf 1548465) (lf 9371927866530652176424) (lf 1548465) (lf 1548465)) (node (lf 6241820749) (lf 1125984577425514522) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672658419772) (lf 1126035154961088526) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11068532865974057410572) (lf 9371720687753653223440) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 99739700883462732043010058) (lf 9371864819434403758126) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443580645) (lf 16778535034) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 84669643407386) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5033385995) (lf 3227975) (lf 16375513126) (lf 5033385995)) (node (lf 31339772698647) (lf 7527082315773431414812) (lf 31339772698647) (lf 31339772698647)) (node (lf 1522266157712302146) (lf 8855401037858544992332) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9372026984762366017742) (lf 9395814412) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330573028833030774806) (lf 3441009) (lf 14093746258) (lf 10330573028833030774806)) (node (lf 4094074909) (lf 7896125284738862252062) (lf 4094074909) (lf 4094074909)) (node (lf 14564384981) (lf 127554154201102) (lf 14564384981) (lf 14564384981)) (node (lf 1144050110474928310) (lf 13556596750) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1319057) (lf 1135006070465912884) (lf 1319057) (lf 1319057)) (node (lf 42336097181701) (lf 8043591158634331406380) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376087639) (lf 141301337702438) (lf 6376087639) (lf 6376087639)) (node (lf 115457138711701987074490430) (lf 111055640772630) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 130854635831471) (lf 9372026932528314974224) (lf 130854635831471) (lf 130854635831471)) (node (lf 59929625469003) (lf 7527109350565335220276) (lf 59929625469003) (lf 59929625469003)) (node (lf 1621361844068098120) (lf 141300800766022) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3277083) (lf 801725400765317146) (lf 3277083) (lf 3277083)))) (node (node (node (lf 112711552868493) (lf 3539277) (lf 137447141326886) (lf 112711552868493)) (node (lf 135252682408119) (lf 9371783744745506291740) (lf 135252682408119) (lf 135252682408119)) (node (lf 12544200349672429731908) (lf 9298239993616737894484) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 132507191877809) (lf 1107962482066505740) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10404369013426366930954) (lf 3424633) (lf 137454926381166) (lf 10404369013426366930954)) (node (lf 4228341807) (lf 9372026940224896368670) (lf 4228341807) (lf 4228341807)) (node (lf 52232909905947) (lf 1318934) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445854497302006923448) (lf 1044942872669356046) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 98967590600869) (lf 1135043453861691427) (lf 98967590600869) (lf 98967590600869)) (node (lf 12027664488512367419458) (lf 7896134299634698403884) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 14967038111) (lf 17248583748) (lf 14967038111) (lf 14967038111)) (node (lf 2105599) (lf 16509747222) (lf 2105599) (lf 2105599))) (node (node (lf 11879702701) (lf 9150296712871999160344) (lf 11879702701) (lf 11879702701)) (node (lf 990906280989769868) (lf 8043744285419708792884) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 9150666052579047833768) (lf 1157555959674814538) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3211559) (lf 9003056027753991962650) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9961593105863934074890) (lf 3391835) (lf 115460666966066) (lf 9961593105863934074890)) (node (lf 12416622761) (lf 9372080982320913285148) (lf 12416622761) (lf 12416622761)) (node (lf 9003002018649834406084) (lf 738678858970333196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028021) (lf 134148203397134) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10537361549) (lf 3539325) (lf 9002920942854914785348) (lf 10537361549)) (node (lf 12819226783) (lf 7527109343968265453608) (lf 12819226783) (lf 12819226783)) (node (lf 122610245066907) (lf 141303753916438) (lf 122610245066907) (lf 122610245066907)) (node (lf 139105067163835) (lf 1107996566926999566) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 10920940896786848227366) (lf 7822122127965194256400) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 15638012101) (lf 7600869301964008489006) (lf 15638012101) (lf 15638012101)) (node (lf 1810649) (lf 17248878696) (lf 1810649) (lf 1810649)) (node (lf 3416479) (lf 1099005860212703254) (lf 3416479) (lf 3416479))) (node (node (lf 102816619602099) (lf 6862900449926877265948) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071978771065200842) (lf 9371927874227233570870) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 59930564993069) (lf 130850541650028) (lf 59930564993069) (lf 59930564993069)) (node (lf 3522863) (lf 11006738468) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1384601) (lf 3473729) (lf 9076743930354720194596) (lf 1384601)) (node (lf 12685058227) (lf 7600833263271384809500) (lf 12685058227) (lf 12685058227)) (node (lf 14027448465) (lf 8855355999663247949896) (lf 14027448465) (lf 14027448465)) (node (lf 140203907735787) (lf 76970511745036) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 47830836387863) (lf 3506539) (lf 15972810822) (lf 47830836387863)) (node (lf 138001260109979) (lf 9371765731446508404766) (lf 138001260109979) (lf 138001260109979)) (node (lf 135254830153943) (lf 10804838414) (lf 135254830153943) (lf 135254830153943)) (node (lf 1684415537855774774) (lf 4697931790) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 122056529404058) (lf 783720897659125804) (lf 130849266565190) (lf 122056529404058)) (node (lf 1515681) (lf 9372080988917983051816) (lf 1515681) (lf 1515681)) (node (lf 6241755165) (lf 11006910500) (lf 6241755165) (lf 6241755165)) (node (lf 139105067245757) (lf 945840589646282774) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103365905588388) (lf 7600869285471334072336) (lf 103365905588388) (lf 103365905588388)) (node (lf 120410416455883) (lf 9298086850338686091310) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443547813) (lf 945853789087875122) (lf 16443547813) (lf 16443547813)) (node (lf 3211543) (lf 97866870046746) (lf 3211543) (lf 3211543)))) (node (node (node (lf 15944059559941) (lf 3375433) (lf 107756837699622) (lf 15944059559941)) (node (lf 30239992635415) (lf 7896026204447548293148) (lf 30239992635415) (lf 30239992635415)) (node (lf 119861130461395) (lf 9372026965513663807564) (lf 119861130461395) (lf 119861130461395)) (node (lf 9372026984762097385646) (lf 9396125708) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1269787) (lf 3539313) (lf 137453047332946) (lf 1269787)) (node (lf 8389107741) (lf 8043708244528061857822) (lf 8389107741) (lf 8389107741)) (node (lf 14564368585) (lf 8657928206) (lf 14564368585) (lf 14564368585)) (node (lf 66528440393785) (lf 15972810766) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1351717) (lf 1117002666804314147) (lf 1351717) (lf 1351717)) (node (lf 11953832472922519257092) (lf 7600878308063751618604) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6376054863) (lf 141303216980006) (lf 6376054863) (lf 6376054863)) (node (lf 140204578824415) (lf 130849265991702) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 15973466287) (lf 6715317487938654404632) (lf 15973466287) (lf 15973466287)) (node (lf 59928551661581) (lf 7600977391653600460852) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404873) (lf 10805411910) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440925) (lf 882790194058133530) (lf 3440925) (lf 3440925)))) (node (node (node (lf 112161729937549) (lf 3195219) (lf 1098989367538040870) (lf 112161729937549)) (node (lf 3825655833) (lf 7896125283639350624284) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771155) (lf 9372026971011221946454) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153054011328954544) (lf 8560235083095773691916) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 102265185861787) (lf 3539321) (lf 882803388197666866) (lf 102265185861787)) (node (lf 4228309023) (lf 7600833269868454576168) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694811) (lf 17247551510) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827377979483) (lf 115454224416782) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 125356406571173) (lf 6346364587667236257808) (lf 125356406571173) (lf 125356406571173)) (node (lf 1646665) (lf 9371873825534146887724) (lf 1646665) (lf 1646665)) (node (lf 778329) (lf 2105414) (lf 778329) (lf 778329)) (node (lf 3162371) (lf 945853783786012694) (lf 3162371) (lf 3162371))) (node (node (lf 11879686289) (lf 9371765728147973521432) (lf 11879686289) (lf 11879686289)) (node (lf 52232104534087) (lf 8043618185729653817398) (lf 52232104534087) (lf 52232104534087)) (node (lf 8255283307) (lf 1157552661676752978) (lf 8255283307) (lf 8255283307)) (node (lf 3326247) (lf 9076870025646728658970) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10035389090458612408334) (lf 3440993) (lf 134152364916786) (lf 10035389090458612408334)) (node (lf 16711622809) (lf 7527046288075924013086) (lf 16711622809) (lf 16711622809)) (node (lf 48934106488855) (lf 17248124940) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461493) (lf 10334978062) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14832345229) (lf 3441023) (lf 9003056050843736145988) (lf 14832345229)) (node (lf 516153) (lf 7527172394363048755240) (lf 516153) (lf 516153)) (node (lf 138003407855819) (lf 10805788698) (lf 138003407855819) (lf 138003407855819)) (node (lf 138004481663163) (lf 1108000964973576206) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 12416524453) (lf 6346391609265000529936) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 7896026214343152943150) (lf 1663051) (lf 1663051)) (node (lf 1777873) (lf 2105452) (lf 1777873) (lf 1777873)) (node (lf 3522821) (lf 6567779565245240213530) (lf 3522821) (lf 3522821))) (node (node (lf 12483723443) (lf 7822131141761518780444) (lf 12483723443) (lf 12483723443)) (node (lf 130856783577295) (lf 9372080996614564446262) (lf 130856783577295) (lf 130856783577295)) (node (lf 68726792233005) (lf 137449758998636) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277107) (lf 137449960325156) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 548869) (lf 3473717) (lf 8781451909986754379812) (lf 548869)) (node (lf 64325524299827) (lf 9297870667660967264284) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965263) (lf 8043708259921224646714) (lf 7583965263) (lf 7583965263)) (node (lf 1957999) (lf 1157560360539963508) (lf 1957999) (lf 1957999))) (node (node (lf 936845490254913676) (lf 3162467) (lf 115461874925636) (lf 936845490254913676)) (node (lf 34638576115739) (lf 7600842271570151194654) (lf 34638576115739) (lf 34638576115739)) (node (lf 65427317907527) (lf 1157540562351046668) (lf 65427317907527) (lf 65427317907527)) (node (lf 1117027413064843444) (lf 90162503909390) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 52228882915351) (lf 1134986279256350736) (lf 9076897070334237114436) (lf 52228882915351)) (node (lf 96718788214909369626001440) (lf 8855355982071061905448) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8191345281055680184474) (lf 909815645750247450) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1144052309766652090) (lf 134148204101646) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1044936280432255140) (lf 8043492064049366286352) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 50032947060747) (lf 9297996778346138517550) (lf 50032947060747) (lf 50032947060747)) (node (lf 9445732885817342951584) (lf 16375881844) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211535) (lf 738675008532152346) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13490266265) (lf 3195205) (lf 13153894438) (lf 13490266265)) (node (lf 16443187381) (lf 9371720694350722990108) (lf 16443187381) (lf 16443187381)) (node (lf 16174948497) (lf 9150512912042392404040) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735727) (lf 738667307253137420) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10256777044239291973655) (lf 3211631) (lf 127556905664586) (lf 10256777044239291973655)) (node (lf 1126003273486450842) (lf 7896044219945569435678) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 5973401625) (lf 2105358) (lf 5973401625) (lf 5973401625)) (node (lf 140204310323383) (lf 130849265991694) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 270367) (lf 1135001672419401772) (lf 9002956974950468698186) (lf 270367)) (node (lf 9445588753034933305504) (lf 8855220876281263800364) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853149) (lf 311329) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609204125884) (lf 1125984577425457174) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1433647) (lf 7600896307069098344464) (lf 1433647) (lf 1433647)) (node (lf 128656686547147) (lf 9371909855430677545006) (lf 128656686547147) (lf 128656686547147)) (node (lf 16577847527) (lf 1157562555134066738) (lf 16577847527) (lf 16577847527)) (node (lf 3408153) (lf 127553684439066) (lf 3408153) (lf 3408153)))) (node (node (node (lf 24740957888517) (lf 3162443) (lf 1126007667169984550) (lf 24740957888517)) (node (lf 93696104730989123407855638) (lf 7600896313666168111132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972369477) (lf 8855401038958056620110) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129722695729) (lf 7453286323483111211020) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 32437673615371) (lf 3211639) (lf 137454523727976) (lf 32437673615371)) (node (lf 12685058221) (lf 8043744273325080887326) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 141303619682318) (lf 1794139) (lf 1794139)) (node (lf 113643749955257345633878072) (lf 97861232902158) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10773096719422698307588) (lf 1135020364117164067) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 125908377247941) (lf 7896044227642150830124) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523603999) (lf 141304022384678) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099197104318) (lf 573462) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7583703087) (lf 6420178589958019465240) (lf 7583703087) (lf 7583703087)) (node (lf 121509793849541) (lf 9371864822732938641460) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803241) (lf 141303753916486) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178789) (lf 1071941381092065306) (lf 3178789) (lf 3178789)))) (node (node (node (lf 43432789811215) (lf 3391829) (lf 1108000964973576230) (lf 43432789811215)) (node (lf 3825541145) (lf 8043735265026314502172) (lf 3825541145) (lf 3825541145)) (node (lf 134704470319301) (lf 9372081032898448162936) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329169461) (lf 107756703105038) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286173) (lf 3342715) (lf 9076843017243103920178) (lf 1286173)) (node (lf 12819325111) (lf 8043564134837543878696) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139091) (lf 10805411862) (lf 138003542139091) (lf 138003542139091)) (node (lf 13946306041455445885018) (lf 135247849635854) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1384489) (lf 5829873768000938803216) (lf 1384489) (lf 1384489)) (node (lf 57730333745223) (lf 9298140892434703007788) (lf 57730333745223) (lf 57730333745223)) (node (lf 729121) (lf 14093533217) (lf 729121) (lf 729121)) (node (lf 3252619) (lf 1098986069003108374) (lf 3252619) (lf 3252619))) (node (node (lf 8855234388183685070992) (lf 9372026936926361485336) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232104501263) (lf 7896134305132256542774) (lf 52232104501263) (lf 52232104501263)) (node (lf 13355992209000642732106) (lf 1157562557281550418) (lf 13355992209000642732106) (lf 13355992209000642732106)) (node (lf 3522857) (lf 1107975676205776932) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 2483134469) (lf 3359035) (lf 945846087204782116) (lf 2483134469)) (node (lf 11363464596172608782372) (lf 7527028272577902870556) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5436448785) (lf 8043744288718243676218) (lf 5436448785) (lf 5436448785)) (node (lf 62129856700463) (lf 76968364195852) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295670941) (lf 3309923) (lf 134153572876356) (lf 14295670941)) (node (lf 11585104751533025091610) (lf 9297942726354516951070) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 103367511432038939215052822) (lf 1157559254048997388) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827109511255) (lf 945846087204503566) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 34636696838159) (lf 810734797835231262) (lf 1098989367538040902) (lf 34636696838159)) (node (lf 1564833) (lf 8855364989270316662824) (lf 1564833) (lf 1564833)) (node (lf 6241869901) (lf 1157555956453589018) (lf 6241869901) (lf 6241869901)) (node (lf 68727732019293) (lf 1108016358136594446) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 59927477723173) (lf 7600833256674315042832) (lf 59927477723173) (lf 59927477723173)) (node (lf 58829174300683) (lf 8855337970971087274030) (lf 58829174300683) (lf 58829174300683)) (node (lf 1925349) (lf 16509837430) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 10335076378) (lf 3375377) (lf 3375377)))) (node (node (node (lf 5033271307) (lf 3342661) (lf 15570108454) (lf 5033271307)) (node (lf 1499191) (lf 8043564128240474112028) (lf 1499191) (lf 1499191)) (node (lf 12470404365078758056002) (lf 9298086866831360507980) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 140203773452495) (lf 909804095509151756) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1253401) (lf 3342703) (lf 135253487173706) (lf 1253401)) (node (lf 4094124061) (lf 9297996769550045495326) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 111059332055054) (lf 8120901705) (lf 8120901705)) (node (lf 1144050661371723958) (lf 11945787406) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1319071) (lf 900818886352863267) (lf 9224480049914646020200) (lf 1319071)) (node (lf 680003) (lf 7600869300864496861228) (lf 680003) (lf 680003)) (node (lf 16980353229) (lf 10805100582) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186634747966) (lf 311318) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11142328850567662002190) (lf 8043699229632225706000) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 59928820162635) (lf 9372062977818008420398) (lf 59928820162635) (lf 59928820162635)) (node (lf 66528037642281) (lf 1157559257807093828) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522841) (lf 135250265948186) (lf 3522841) (lf 3522841)))) (node (node (node (lf 81000834017453136196747268) (lf 3293515) (lf 130849266253862) (lf 81000834017453136196747268)) (node (lf 1107989974287311026) (lf 8855274910680699322396) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 64327135158341) (lf 9372026966613175435342) (lf 64327135158341) (lf 64327135158341)) (node (lf 111225898279994892218925104) (lf 76973062275084) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10404224882845128286218) (lf 3342711) (lf 16778215532) (lf 10404224882845128286218)) (node (lf 16980091053) (lf 9150566932148176764958) (lf 16980091053) (lf 16980091053)) (node (lf 67626206978075) (lf 141297579147286) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445854497302812360920) (lf 1107983372787269646) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 125905692598437) (lf 1135039055815114787) (lf 125905692598437) (lf 125905692598437)) (node (lf 125358554316997) (lf 9150503889449974857772) (lf 125358554316997) (lf 125358554316997)) (node (lf 14967070879) (lf 13153894433) (lf 14967070879) (lf 14967070879)) (node (lf 1056893) (lf 884758) (lf 1056893) (lf 1056893))) (node (node (lf 3288670225) (lf 7822131139562495524888) (lf 3288670225) (lf 3288670225)) (node (lf 121509793800333) (lf 8855364995867386429492) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052579048063144) (lf 1044946175029739594) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309861) (lf 8560235090792355086362) (lf 3309861) (lf 3309861)))) (node (node (node (lf 43433863536651) (lf 3473751) (lf 107764085456946) (lf 43433863536651)) (node (lf 12416639145) (lf 9298140883638609985564) (lf 12416639145) (lf 12416639145)) (node (lf 16443449557) (lf 17247862817) (lf 16443449557) (lf 16443449557)) (node (lf 1675407238955171892) (lf 127550328324110) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10478164998020239958042) (lf 3441021) (lf 107759387852868) (lf 10478164998020239958042)) (node (lf 12819292335) (lf 9371756729744811786280) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139035) (lf 134151224066070) (lf 138003542139035) (lf 138003542139035)) (node (lf 13946306040904549089338) (lf 111057922768910) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 57727649128487) (lf 6862891436130552741904) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027399365) (lf 9372062976718496792620) (lf 14027399365) (lf 14027399365)) (node (lf 1827025) (lf 15570108449) (lf 1827025) (lf 1827025)) (node (lf 3318163) (lf 135247849635862) (lf 3318163) (lf 3318163))) (node (node (lf 1378131176279400482) (lf 6420178592157042720796) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 100949364644900102929432590) (lf 9150548930943806783542) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 137454927306954) (lf 1157560359734657128) (lf 137454927306954) (lf 137454927306954)) (node (lf 3359023) (lf 111061680865316) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1253521) (lf 3375425) (lf 909817291930681380) (lf 1253521)) (node (lf 101716973740197) (lf 6641602571436743295004) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448525) (lf 9371927876426256826426) (lf 14027448525) (lf 14027448525)) (node (lf 69826438094895) (lf 945832893064790028) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14228553884) (lf 3260777) (lf 14093533254) (lf 14228553884)) (node (lf 105015911276699) (lf 6863008537417445982238) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060287959250) (lf 90170758299662) (lf 122060287959250) (lf 122060287959250)) (node (lf 1684415537923154006) (lf 311310) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 86441664369572614550798350) (lf 1080956277062393896) (lf 115455969345606) (lf 86441664369572614550798350)) (node (lf 1548449) (lf 9150666016837537234984) (lf 1548449) (lf 1548449)) (node (lf 8389369941) (lf 1125984577896005658) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658288700) (lf 10334978070) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 97318390243469) (lf 7895990169053459496976) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291179273090748661770) (lf 7896134300734210031662) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241477) (lf 16778272890) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 1071941381091803162) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1155085) (lf 3260743) (lf 16509747238) (lf 1155085)) (node (lf 65424767508519) (lf 7600869292068403839004) (lf 65424767508519) (lf 65424767508519)) (node (lf 1522266157846519874) (lf 9298122895628379537484) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9372026984762366017710) (lf 111060070252556) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1261056277933719577) (lf 3457393) (lf 130855977467986) (lf 1261056277933719577)) (node (lf 8389107765) (lf 8043699237328807100446) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 141302814277646) (lf 14564384969) (lf 14564384969)) (node (lf 2039929) (lf 14093533198) (lf 2039929) (lf 2039929))) (node (node (lf 303139) (lf 1144014369366499382) (lf 303139) (lf 303139)) (node (lf 46734143692805) (lf 9150395803058917769260) (lf 46734143692805) (lf 46734143692805)) (node (lf 6376087631) (lf 141302814277670) (lf 6376087631) (lf 6376087631)) (node (lf 140204578889967) (lf 115454224154646) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 15973351599) (lf 9372080975723843518480) (lf 15973351599) (lf 15973351599)) (node (lf 59928551710733) (lf 7600896326860307644468) (lf 59928551710733) (lf 59928551710733)) (node (lf 1621361844068098088) (lf 115459526115398) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3326235) (lf 8560090975604278968346) (lf 3326235) (lf 3326235)))) (node (node (node (lf 112711552966797) (lf 3359055) (lf 1044946171204288550) (lf 112711552966797)) (node (lf 135252682399922) (lf 8043681221830785957916) (lf 135252682399922) (lf 135252682399922)) (node (lf 12544308438262711230546) (lf 9372026969911710318676) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1153054011731804368) (lf 7748542315054057996300) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10404369013426501148682) (lf 3449251) (lf 135256305746036) (lf 10404369013426501148682)) (node (lf 4228341791) (lf 9372080983420424912926) (lf 4228341791) (lf 4228341791)) (node (lf 67626341195803) (lf 2105366) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445854496202495295672) (lf 107759387836430) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1026919682631073957) (lf 1135043453861691459) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1468216364308684866) (lf 8043708252224643252268) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 17114587343) (lf 573473) (lf 17114587343) (lf 17114587343)) (node (lf 2105597) (lf 16778215446) (lf 2105597) (lf 2105597))) (node (node (lf 11879702673) (lf 9297870665461944008728) (lf 11879702673) (lf 11879702673)) (node (lf 990906280989720716) (lf 9371927873127721943092) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9150666052578913616040) (lf 1098989370558283850) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3227943) (lf 9224416956638909235226) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9961593105864873598986) (lf 3318163) (lf 127555295051826) (lf 9961593105864873598986)) (node (lf 12416622745) (lf 6862945487022662680606) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 88520081588236) (lf 1761367) (lf 1761367)) (node (lf 136905641205941) (lf 137447140933646) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12684861595) (lf 3359103) (lf 9076707919149887209540) (lf 12684861595)) (node (lf 17114325167) (lf 7600896320263237877800) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356811) (lf 137449758998550) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067032763) (lf 1126010965704917006) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10920940896786848227364) (lf 7895909104260166680592) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 15638077641) (lf 8043591159733843034158) (lf 15638077641) (lf 15638077641)) (node (lf 1810641) (lf 884769) (lf 1810641) (lf 1810641)) (node (lf 3449251) (lf 1108013059601661974) (lf 3449251) (lf 3449251))) (node (node (lf 102266796671155) (lf 7379409283991684235292) (lf 102266796671155) (lf 102266796671155)) (node (lf 122059751022794) (lf 9150666024534118629430) (lf 122059751022794) (lf 122059751022794)) (node (lf 68727060930637) (lf 141303216980076) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162419) (lf 130852890460196) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1646745) (lf 3506497) (lf 9003056033251550101540) (lf 1646745)) (node (lf 12148170917) (lf 7822194192156302082076) (lf 12148170917) (lf 12148170917)) (node (lf 14027432137) (lf 9150503904843137646664) (lf 14027432137) (lf 14027432137)) (node (lf 132507192090831) (lf 909804095509020684) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 47832447000599) (lf 3178861) (lf 16375513158) (lf 47832447000599)) (node (lf 855787295844221082) (lf 7379535385880762466334) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135254830145746) (lf 8657354766) (lf 135254830145746) (lf 135254830145746)) (node (lf 140204444672215) (lf 111055640772622) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 999903581619609754) (lf 900814488306475052) (lf 137447141638214) (lf 999903581619609754)) (node (lf 2105529) (lf 6641611587432091074604) (lf 2105529) (lf 2105529)) (node (lf 8389369885) (lf 17248321572) (lf 8389369885) (lf 8389369885)) (node (lf 1153060609606975708) (lf 1044919782924828694) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 96768634421388) (lf 8043591143241168617488) (lf 96768634421388) (lf 96768634421388)) (node (lf 129206509478091) (lf 9371873826633658515502) (lf 129206509478091) (lf 129206509478091)) (node (lf 15369543845) (lf 1044932980890206258) (lf 15369543845) (lf 15369543845)) (node (lf 3227927) (lf 107762474844186) (lf 3227927) (lf 3227927)))) (node (node (node (lf 42332338626565) (lf 3424585) (lf 909834881834975270) (lf 42332338626565)) (node (lf 65424633258023) (lf 8043600157037493141532) (lf 65424633258023) (lf 65424633258023)) (node (lf 14363033811) (lf 9298276018015710412876) (lf 14363033811) (lf 14363033811)) (node (lf 9372022478413690945710) (lf 130851279847436) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 17044376608779) (lf 3178869) (lf 15570141288) (lf 17044376608779)) (node (lf 12685107381) (lf 8855364983772758523934) (lf 12685107381) (lf 12685107381)) (node (lf 16711885013) (lf 130849265950734) (lf 16711885013) (lf 16711885013)) (node (lf 66528306077785) (lf 16375513102) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 29140078370853) (lf 1117002666804314179) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953868501719538221060) (lf 7896026213243641315372) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8523604055) (lf 141303619682342) (lf 8523604055) (lf 8523604055)) (node (lf 140204578824383) (lf 134148203528214) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1450033) (lf 6862891440528599253016) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947084) (lf 7822338320538517733428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915945) (lf 17247862854) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473693) (lf 882790196608270362) (lf 3473693) (lf 3473693)))) (node (node (node (lf 112161730035853) (lf 3227987) (lf 1107996566926999590) (lf 112161730035853)) (node (lf 8120639543) (lf 8043699236229295472668) (lf 8120639543) (lf 8120639543)) (node (lf 14564368595) (lf 9372081014206750490710) (lf 14564368595) (lf 14564368595)) (node (lf 2007157) (lf 945832894810177548) (lf 2007157) (lf 2007157))) (node (node (lf 119857371906203) (lf 3187075) (lf 7453367409167124955186) (lf 119857371906203)) (node (lf 8523341879) (lf 8043555127638289121320) (lf 8523341879) (lf 8523341879)) (node (lf 67626072629275) (lf 141300800765974) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827377979451) (lf 127550328717326) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 30239724216359) (lf 6715299469142098378768) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453701) (lf 9150539918246993887276) (lf 44535120453701) (lf 44535120453701)) (node (lf 778321) (lf 13556596769) (lf 778321) (lf 778321)) (node (lf 3187075) (lf 107756837699606) (lf 3187075) (lf 3187075))) (node (node (lf 16174686381) (lf 8043618169236979400728) (lf 16174686381) (lf 16174686381)) (node (lf 61028197556295) (lf 9150422830154240180278) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315742795) (lf 1157555960211685458) (lf 7315742795) (lf 7315742795)) (node (lf 3408169) (lf 9224470999834437779482) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10035389090458612408332) (lf 3473761) (lf 135251876560946) (lf 10035389090458612408332)) (node (lf 1531963) (lf 7895981169550786134046) (lf 1531963) (lf 1531963)) (node (lf 52232641470535) (lf 801729253753634828) (lf 52232641470535) (lf 52232641470535)) (node (lf 139104664330421) (lf 84667093172238) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8117414157133615939724) (lf 3473791) (lf 9076843027138708570180) (lf 8117414157133615939724)) (node (lf 516145) (lf 7600959370658021179432) (lf 516145) (lf 516145)) (node (lf 120410684874907) (lf 17248239642) (lf 120410684874907) (lf 120410684874907)) (node (lf 1144052860663447770) (lf 127550597431310) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 128105521160357) (lf 6862900443329807499280) (lf 128105521160357) (lf 128105521160357)) (node (lf 50033081294923) (lf 9150404811357684154414) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105561) (lf 15972810785) (lf 2105561) (lf 2105561)) (node (lf 3547567) (lf 7231862351899992031258) (lf 3547567) (lf 3547567))) (node (node (lf 12483739827) (lf 7895918118056491204636) (lf 12483739827) (lf 12483739827)) (node (lf 130856783569098) (lf 8043681238323460374586) (lf 130856783569098) (lf 130856783569098)) (node (lf 13429788193594314408012) (lf 141304022384748) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3309875) (lf 7231925407792333471780) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 286731) (lf 3506485) (lf 9076599815166644076580) (lf 286731)) (node (lf 64324987412517) (lf 9371657643955939688476) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465169) (lf 8855364999165921312826) (lf 5436465169) (lf 5436465169)) (node (lf 69826572574827) (lf 1126035157578367094) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12147990681) (lf 3195235) (lf 127556503011396) (lf 12147990681)) (node (lf 67624193450035) (lf 7895990176750040891422) (lf 67624193450035) (lf 67624193450035)) (node (lf 52232641372183) (lf 88520082161676) (lf 52232641372183) (lf 52232641372183)) (node (lf 1135041811574325428) (lf 11006148622) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 34636696870927) (lf 711652308504789016) (lf 945866977925742662) (lf 34636696870927)) (node (lf 1564861) (lf 9371864816135868874792) (lf 1564861) (lf 1564861)) (node (lf 9224371956933029675162) (lf 945844442769276954) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 135247849947150) (lf 2072701) (lf 2072701))) (node (node (lf 1417261) (lf 7527028265980833103888) (lf 1417261) (lf 1417261)) (node (lf 58829040082955) (lf 9371783754641110941742) (lf 58829040082955) (lf 58829040082955)) (node (lf 876611) (lf 16375619700) (lf 876611) (lf 876611)) (node (lf 3244303) (lf 9002749782979330211866) (lf 3244303) (lf 3244303)))) (node (node (node (lf 109962438312080) (lf 3227973) (lf 573478) (lf 109962438312080)) (node (lf 12685058213) (lf 6715398554930970476572) (lf 12685058213) (lf 12685058213)) (node (lf 8855378520966094717072) (lf 9372026963314640552008) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507191861423) (lf 90169349013516) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1252047979033067543) (lf 3244399) (lf 13556875338) (lf 1252047979033067543)) (node (lf 1126004372998078618) (lf 8043618172535514284062) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973385289) (lf 141299189956622) (lf 5973385289) (lf 5973385289)) (node (lf 140204310192311) (lf 134148203528206) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270365) (lf 1144008871808360492) (lf 1044946171472969802) (lf 270365)) (node (lf 565315) (lf 9371729710346070769708) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 1318950) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 11006148630) (lf 2089087) (lf 2089087))) (node (node (lf 26941189316623) (lf 8043618164838932889616) (lf 26941189316623) (lf 26941189316623)) (node (lf 128657491853515) (lf 9150666020136072118318) (lf 128657491853515) (lf 128657491853515)) (node (lf 135255904026855) (lf 1157552660737228868) (lf 135255904026855) (lf 135255904026855)) (node (lf 3424537) (lf 10335649818) (lf 3424537) (lf 3424537)))) (node (node (node (lf 42333143932933) (lf 3195211) (lf 111055641034790) (lf 42333143932933)) (node (lf 135802102669491) (lf 7822257242551085383708) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327403610195) (lf 9371927887421373104206) (lf 64327403610195) (lf 64327403610195)) (node (lf 111225898279995991999184944) (lf 909804095509413900) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 50029859659787) (lf 3252619) (lf 15972810860) (lf 50029859659787)) (node (lf 12685058205) (lf 8855401012569777553438) (lf 12685058205) (lf 12685058205)) (node (lf 67626206978131) (lf 135250735710222) (lf 67626206978131) (lf 67626206978131)) (node (lf 136905775554793) (lf 909824986230177806) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10773132748219717271556) (lf 1117009263874179107) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 116561924391109) (lf 8043618180232095678508) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967070935) (lf 11945787425) (lf 14967070935) (lf 14967070935)) (node (lf 9445881518900173848766) (lf 13556596758) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 3288703017) (lf 6641539518842936737816) (lf 3288703017) (lf 3288703017)) (node (lf 112713566560397) (lf 7822347327737772490804) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789159081) (lf 137449758998598) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195173) (lf 1098962979258941466) (lf 3195173) (lf 3195173)))) (node (node (node (lf 43433863553039) (lf 3424597) (lf 127550597431334) (lf 43433863553039)) (node (lf 8120639529) (lf 8043744272225569259548) (lf 8120639529) (lf 8120639529)) (node (lf 14295916741) (lf 10805583886) (lf 14295916741) (lf 14295916741)) (node (lf 1675407239156768852) (lf 4697800718) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 33537051025421) (lf 3375485) (lf 1098976173398786098) (lf 33537051025421)) (node (lf 12819325103) (lf 8855220874082240544808) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439131) (lf 17247862806) (lf 121510733439131) (lf 121510733439131)) (node (lf 13946306041455445884986) (lf 137447141326862) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 26940786663461) (lf 6198808649475800924176) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101532535098593321030) (lf 9371927868729675431980) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 106390194915959185433296928) (lf 14094180434) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260675) (lf 1107993268392067094) (lf 3260675) (lf 3260675))) (node (node (lf 1466419) (lf 9372080980121890029592) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 9371873831031705026614) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846282987) (lf 141302814310504) (lf 16846282987) (lf 16846282987)) (node (lf 3457325) (lf 97867541135396) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 4630618117) (lf 3391803) (lf 90167201808420) (lf 4630618117)) (node (lf 93091568025198314593337380) (lf 7600815248872875294748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7583965257) (lf 8855419042361449857082) (lf 7583965257) (lf 7583965257)) (node (lf 69826438324303) (lf 9395355660) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12080873624) (lf 3342691) (lf 135253084520516) (lf 12080873624)) (node (lf 103916399648923) (lf 9371729702649489375262) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804250415315) (lf 1107974028415385612) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827109511223) (lf 90167201529870) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 52228882882575) (lf 1116979577059827742) (lf 1107996566926999622) (lf 52228882882575)) (node (lf 2105535) (lf 9150512894450206359592) (lf 2105535) (lf 2105535)) (node (lf 8389369947) (lf 1157559254988521498) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366109) (lf 1126030756914511886) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 59926403915789) (lf 7895981161854204739600) (lf 59926403915789) (lf 59926403915789)) (node (lf 58829979607051) (lf 9150485876150976970798) (lf 58829979607051) (lf 58829979607051)) (node (lf 1925351) (lf 17248993398) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 84667093270554) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1812062219) (lf 3162439) (lf 884774) (lf 1812062219)) (node (lf 31339772796967) (lf 9371729701549977747484) (lf 31339772796967) (lf 31339772796967)) (node (lf 12470404365078758056002) (lf 8043735291414593568844) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 140203773452463) (lf 97865930522636) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1261038684137005078) (lf 3375473) (lf 137452510462026) (lf 1261038684137005078)) (node (lf 8389107771) (lf 9371783745845017919518) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 141300800765966) (lf 5973286937) (lf 5973286937)) (node (lf 1144050661371592886) (lf 13153894414) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1319069) (lf 1116991671687872547) (lf 1099009158747635820) (lf 1319069)) (node (lf 1613893) (lf 7822230229749414133804) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 17247551526) (lf 14832738461) (lf 14832738461)) (node (lf 115457138711704186634616894) (lf 107756703236118) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 91277957943850287122137102) (lf 9371864802941729341456) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551710789) (lf 9372080992216517935150) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129453998121) (lf 1157560357318737988) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195163) (lf 137449289236506) (lf 3195163) (lf 3195163)))) (node (node (node (lf 95118293082253) (lf 3342667) (lf 134148203790374) (lf 95118293082253)) (node (lf 1107989974287311026) (lf 9150422815860589019164) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 64327403610181) (lf 9372062995410194464846) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192074449) (lf 1071933684510670860) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10404368998033204142090) (lf 3375481) (lf 134156391448686) (lf 10404368998033204142090)) (node (lf 16980091037) (lf 9298140884738121613342) (lf 16980091037) (lf 16980091037)) (node (lf 52232909905995) (lf 17247289366) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445854497302812360888) (lf 107756837699598) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 125906229469349) (lf 1144046255204073507) (lf 125906229469349) (lf 125906229469349)) (node (lf 47834058006599) (lf 9371864818334892130348) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038159) (lf 13154656324) (lf 14967038159) (lf 14967038159)) (node (lf 1056889) (lf 15972810774) (lf 1056889) (lf 1056889))) (node (node (lf 7583703081) (lf 7895918115857467949080) (lf 7583703081) (lf 7583703081)) (node (lf 990906280989769924) (lf 9371873829932193398836) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8855486620552901755048) (lf 1157552661139882058) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326245) (lf 9224317877447106904090) (lf 3326245) (lf 3326245)))) (node (node (node (lf 43433863667727) (lf 3539287) (lf 11945951282) (lf 43433863667727)) (node (lf 12416639129) (lf 9371927859933582409756) (lf 12416639129) (lf 12416639129)) (node (lf 14832804037) (lf 137449759055994) (lf 14832804037) (lf 14832804037)) (node (lf 139104933028069) (lf 7247937550) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85837127663781805736280076) (lf 3473789) (lf 1098986069003124804) (lf 85837127663781805736280076)) (node (lf 12819292319) (lf 7896026211044618059816) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066955) (lf 141303619682326) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204713140459) (lf 1071967769371164686) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 57728185999399) (lf 7526974222785304559632) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906181) (lf 9372080991117006307372) (lf 128107668906181) (lf 128107668906181)) (node (lf 2105567) (lf 15570575464) (lf 2105567) (lf 2105567)) (node (lf 3326211) (lf 1044946171204288534) (lf 3326211) (lf 3326211))) (node (node (lf 1378133375302656034) (lf 6641539521041959993372) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 131405666967755) (lf 9298122883533751631926) (lf 131405666967755) (lf 131405666967755)) (node (lf 68726792478797) (lf 1126027460996972648) (lf 68726792478797) (lf 68726792478797)) (node (lf 3457327) (lf 115459727441956) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1384593) (lf 3408193) (lf 9076707901557701165092) (lf 1384593)) (node (lf 12416622771) (lf 6862963500321660567580) (lf 12416622771) (lf 12416622771)) (node (lf 14027448521) (lf 9372026955618059157562) (lf 14027448521) (lf 14027448521)) (node (lf 13503521126143666798638) (lf 1071933684510212108) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 116560313417880) (lf 3309929) (lf 15570108486) (lf 116560313417880)) (node (lf 138001528610995) (lf 7896026205547059920926) (lf 138001528610995) (lf 138001528610995)) (node (lf 1108007568621101266) (lf 141298250317838) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1684415537923153974) (lf 97859890626574) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 86441664369572614550765582) (lf 1116985074618007587) (lf 127550597431366) (lf 86441664369572614550765582)) (node (lf 2105533) (lf 9372026945722454507560) (lf 2105533) (lf 2105533)) (node (lf 6241820701) (lf 11006148641) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672121417788) (lf 801725399422943254) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103915460010125) (lf 8855220860888101011472) (lf 103915460010125) (lf 103915460010125)) (node (lf 99740291233316286277107722) (lf 8855364992568851546158) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15638241445) (lf 17249026170) (lf 15638241445) (lf 15638241445)) (node (lf 3522833) (lf 1098962979258679322) (lf 3522833) (lf 3522833)))) (node (node (node (lf 15944059559947) (lf 3293511) (lf 16778215462) (lf 15944059559947)) (node (lf 65424767508503) (lf 8043591149838238384156) (lf 65424767508503) (lf 65424767508503)) (node (lf 120410953392339) (lf 9150666036628746534988) (lf 120410953392339) (lf 120410953392339)) (node (lf 8855513644349823500462) (lf 115458116829196) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1515673) (lf 3482023) (lf 134154512400466) (lf 1515673)) (node (lf 4094009373) (lf 9298077834343338311710) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 7248027662) (lf 16711885015) (lf 16711885015)) (node (lf 66528440393833) (lf 15570108430) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 319523) (lf 981886979388497978) (lf 319523) (lf 319523)) (node (lf 46734412128261) (lf 9297969755648862617644) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523604059) (lf 17247862822) (lf 8523604059) (lf 8523604059)) (node (lf 140204578889951) (lf 127550328455190) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 130854635831471) (lf 5829873772398985314328) (lf 130854635831471) (lf 130854635831471)) (node (lf 59928820162629) (lf 8043618184630142189620) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621357445551554600) (lf 141301337702470) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3375389) (lf 801725403315453978) (lf 3375389) (lf 3375389)))) (node (node (node (lf 94568470151309) (lf 3457359) (lf 111057922768934) (lf 94568470151309)) (node (lf 1515577) (lf 7600977378459460927516) (lf 1515577) (lf 1515577)) (node (lf 12544308438262711230532) (lf 9150666042126304673878) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1153054011731607728) (lf 8560199054298754662412) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 120409073885339) (lf 3473785) (lf 137455329034356) (lf 120409073885339)) (node (lf 8523341883) (lf 6862963506918730334248) (lf 8523341883) (lf 8523341883)) (node (lf 67626072694859) (lf 141299189956630) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 1098986069003108366) (lf 2056315) (lf 2056315))) (node (node (lf 125355869667493) (lf 5756068777307456864272) (lf 125355869667493) (lf 125355869667493)) (node (lf 1468220762355195970) (lf 8855364991469339918380) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 14966972575) (lf 1318982) (lf 14966972575) (lf 14966972575)) (node (lf 2105593) (lf 882803388063301654) (lf 2105593) (lf 2105593))) (node (node (lf 16174686383) (lf 7527046284777389129752) (lf 16174686383) (lf 16174686383)) (node (lf 1695823) (lf 9372026952319524274228) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 1157559258209747018) (lf 1925227) (lf 1925227)) (node (lf 3260711) (lf 1098962979259252762) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1187857) (lf 3375457) (lf 11946262578) (lf 1187857)) (node (lf 16711622837) (lf 8043537107742221467678) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587207) (lf 9395511308) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641074869) (lf 738675003700232206) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 121506572230797) (lf 3383707) (lf 1044942872938086468) (lf 121506572230797)) (node (lf 17114325151) (lf 8043618178033072422952) (lf 17114325151) (lf 17114325151)) (node (lf 122610245001371) (lf 141304022384662) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578791643) (lf 115455969345550) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 11879653541) (lf 8043483056850111528976) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 9371756733043346669614) (lf 15638143177) (lf 15638143177)) (node (lf 2105565) (lf 1319020) (lf 2105565) (lf 2105565)) (node (lf 3482023) (lf 1126034055449444374) (lf 3482023) (lf 3482023))) (node (node (lf 102266796671155) (lf 7526983236581629083676) (lf 102266796671155) (lf 102266796671155)) (node (lf 130855844045002) (lf 9372026953419035902006) (lf 130855844045002) (lf 130855844045002)) (node (lf 68727060930605) (lf 141303619682412) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195187) (lf 134151425392676) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1646761) (lf 3522881) (lf 1107975676206350372) (lf 1646761)) (node (lf 134702322573477) (lf 7895981168451274506268) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948557) (lf 9298077857433082495048) (lf 16174948557) (lf 16174948557)) (node (lf 132507192090799) (lf 693631310979350540) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47832447049751) (lf 3244397) (lf 16509747270) (lf 47832447049751)) (node (lf 1126004373065261234) (lf 7527109338470707314718) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973401685) (lf 270350) (lf 5973401685) (lf 5973401685)) (node (lf 140204444672183) (lf 115454224154638) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 999903581619609754) (lf 927836086473351212) (lf 1099009158747635782) (lf 999903581619609754)) (node (lf 1450145) (lf 6862972516317008347180) (lf 1450145) (lf 1450145)) (node (lf 14832853205) (lf 1157552658589745188) (lf 14832853205) (lf 14832853205)) (node (lf 1153060609606975676) (lf 84669643309078) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103365905588364) (lf 7896026197850478526480) (lf 103365905588364) (lf 103365905588364)) (node (lf 129207314784459) (lf 8855401021365870575662) (lf 129207314784459) (lf 129207314784459)) (node (lf 1099005867796758692) (lf 141299190431794) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3277079) (lf 10335338522) (lf 3277079) (lf 3277079)))) (node (node (node (lf 24740957921293) (lf 3457353) (lf 945863679390810150) (lf 24740957921293)) (node (lf 65424633258007) (lf 9371765730346996776988) (lf 65424633258007) (lf 65424633258007)) (node (lf 14631469267) (lf 9372062994310682837068) (lf 14631469267) (lf 14631469267)) (node (lf 1974385) (lf 134149814779916) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 3228021) (lf 130857453863016) (lf 32437673631771)) (node (lf 12685107373) (lf 9298086841542593069086) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 130850541649934) (lf 14564368537) (lf 14564368537)) (node (lf 66528306077753) (lf 16509747214) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 24741763391493) (lf 1135017065582231587) (lf 24741763391493) (lf 24741763391493)) (node (lf 11953868503918561476612) (lf 9371765739143089799212) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6376054815) (lf 135250735710246) (lf 6376054815) (lf 6376054815)) (node (lf 140204310388959) (lf 135247849373718) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3288719405) (lf 7526974227183351070744) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114897932) (lf 7896125296833490157620) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803301) (lf 141303216980038) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490077) (lf 9002893898167406329882) (lf 3490077) (lf 3490077)))) (node (node (node (lf 918828892453732493) (lf 3277139) (lf 1044950569250865190) (lf 918828892453732493)) (node (lf 3825639465) (lf 9371864809538799108124) (lf 3825639465) (lf 3825639465)) (node (lf 121510330785989) (lf 9372026973210245202010) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867093) (lf 8781596011980690964492) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 981886983952629915) (lf 3219847) (lf 9002893911361545863218) (lf 981886983952629915)) (node (lf 4228243487) (lf 7379481348182792060968) (lf 4228243487) (lf 4228243487)) (node (lf 104576584825608357357961242) (lf 141301337702422) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727731871803) (lf 7248330766) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1324083581899038754) (lf 7526956208386795044880) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 48933166964805) (lf 9298113870836938735660) (lf 48933166964805) (lf 48933166964805)) (node (lf 761945) (lf 13557309514) (lf 761945) (lf 761945)) (node (lf 3195139) (lf 1044942872669356054) (lf 3195139) (lf 3195139))) (node (node (lf 11879653521) (lf 9371864807339775852568) (lf 11879653521) (lf 11879653521)) (node (lf 43435743043599) (lf 7896107283534492270646) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255299691) (lf 1157559258746617938) (lf 8255299691) (lf 8255299691)) (node (lf 3424553) (lf 11006165028) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11879456909) (lf 3490145) (lf 137450899849266) (lf 11879456909)) (node (lf 33539064487963) (lf 8043555122140730982430) (lf 33539064487963) (lf 33539064487963)) (node (lf 65426781003847) (lf 88520081850380) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043461982748884) (lf 945840589646282766) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1302559) (lf 3506559) (lf 1071964470836559940) (lf 1302559)) (node (lf 1056831) (lf 9371846801737359360040) (lf 1056831) (lf 1056831)) (node (lf 138003407855771) (lf 1157522971104264218) (lf 138003407855771) (lf 138003407855771)) (node (lf 1144052860663447738) (lf 1071984262045827086) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 15637749925) (lf 7526983229984559317008) (lf 15637749925) (lf 15637749925)) (node (lf 58829174317131) (lf 7600896323561772761134) (lf 58829174317131) (lf 58829174317131)) (node (lf 1777825) (lf 15973228654) (lf 1777825) (lf 1777825)) (node (lf 3383707) (lf 738675005982015514) (lf 3383707) (lf 3383707))) (node (node (lf 1482805) (lf 8043492070646436053020) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 7600977394952135344186) (lf 1712209) (lf 1712209)) (node (lf 13429788193594314407980) (lf 1157559260625666158) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3326259) (lf 7748434241857140441124) (lf 3326259) (lf 3326259)))))))
set_option maxRecDepth 524288 in
private def p39125 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46563be88828f3746543cd522d8eea234a915c5670f7223ac43c44538a1614cc229452f825e14bc02a80fc88a7127c215856708a648a643c886591d6219243fc77910fe159a913c56b07e9489640a88f591ee23d2911c7af2443237c3cd521f91d6200290ec0d510ba1ec646387b0a4370a2c83652198b2a0d2a90bc471045548562e486d4a427275433089d2a42317ac1e7520f81e2084c3dd920d91aa200a905c14b24130b1411552078b3a0f3a08cc12d023148166a58d490649480e6938d2906494806172829ca27744ec3cd51ff843a07ea8fec21d011d47ee09682e9023147e689d87d2a3ef212442e51f580ea47ce8f48832a3e30aec8ed51ef8b4a16428f6c07523d71f548f4c8c70f0d479e10e81f8a3cb119c84a51e38e6a1694359480d91ee20328f0c5e90751477e2f385908e671d2c2a08732a3bb1d2c39951db8e9a147418280f1102e476647587b8a3af1d443258305116a22dc40d51d58e9a1d442ff51d388ce10fa8e8c005000203543d9876910960e628e7c8c711c147362b3887111ee21da8e5c18700ad47262cd859090d323dc434489d91ba22728e3c22902b547168cf815e910f221c2c451c38fae1e7e454879e8ec31d643aa875318a2182c62544338eb21d4c190830f0866179c3b081b10c6947068d48354906f21d441b47638ec6002a3b0ccfd0866179c3a9830f06421d643b081b10c7146f68c087d098af45ac3d847618866179c3aa87530dfa13142d08d5b0652315c2bb856f0a0a35cc1eb8d63006646f4423876110620d541ac836108ea354c8dfc467087946f61cc85dd1af5315e6ad8329086616842d285e70eaa1d4c37e84c5026e15f42b784fb092646f48df8d8f08fe10d442d87610fa620c40af83571ae61d643ab8c56a37f1d643a981a50c720f5c8c38d8ea37b10cc2f387550ea61bf427d8d6a8edb002c3b5c76d0ed51dc63b887daa3771f6c1ac91b98ee220e28dbc761065220c41ac51b5865a45b23c2c8df0f092fd619483df17e9463609b918d02c546ce19481370eb21d5c2e585cd06b605941aa91ad82be46a641b88750fb1461e196918698af16bc2d88c56a30f11fc8b6c359086a44f6418913b91be216a5fac5dd22c52126463884888671d543a98bf508661bf258ac33f0ebb208c3ae875b8eb6002a575c0110291222e09b91868ecb17642c444338eca2bac58a84331b011f3e3b887ce886735ac89e84c522760cb409b858911161da442f84331b1211346a9513d898a04dc2c9859b2276354c68e913d00220cb43ab87550b122214445875d0ed21f1442f8147086645760ff84430d052c568ae8bf50b212bae8ae8bf50b222fd43b2915d1ad613143aa87530dfe16546b98d7b062e0c3c14e83210366165418e859d030a166409b87590eae1d4c6c08d89227a44ec3208b150d6e46a46c7916d15d545763b2915d1ad546761e3834ca2bb2fd43aa87530dfe46742c585770ade1d94282875722ba46b28d8c32d086546b66c08d89065a162c26281370eae1d4c2bb8323062e44ec2c4888b111a1da43b6885f0ed646b42198435088611d467e8d53069a0f1c07e8c7b012a00ac0058d5b03e60874006847f0d5e348a8d6c32d235946be8b28858a35b11342195159801645640a45197826e465a8d5c87510c146a619686632349469e8d18588a34b162421991a391164686454885ea33f16243e988df110d46765fa87550ea60c5c187829d0dfd466e196843503e2466643088750ff9465e0d581628ecb13ec3b2519591be1fda8c9c16b02c145de2c4917703e146463ab8753063a0c3c12586aca31f0f743208c2aa31b1f4c3b087f703e1462e8a187f683db07b43fb87610fa605828c4c23b19e5461e11e81f0a30b222c2c451838fea460646e87c4a2ff45fc8bb8588a2ff081c0f7478191ba1e028bec467012945ee19585dd163145268a48848a2f31d5c3aa84690cfd45de445917591521fea8b9c397001621248b5c8c70ec51d966c084c50ec9455e3498bac8ecb44ec8ab88890eca212467e8d63065645aa8abd1412276455a8b8c7570eaa087c3405163a2c60e62426c875109945be19583af072d2c668b18396962b1d643ab875316322c543058ae8a2db07cc3565163a29e21225fac7550ea617ac5fa87011ac6175c8b188890eca212419584c51b0233f48b5c03307320f8c6525169a2a2211a8b3c84522cb23744115163a2c6358a8b0c32b0b11451e1a083ce97eb17ac6b1914722c22fd28b1c32b0bae455a5fac32b0b1e1d4c3ab86ad061e0c840d985d70b1a04dc6c48d8f1b0235ec2c488870ec21f4c8b187590eae05942e68d730c821adc5fa815d174d458e6c0813722aa057a8b0c58d062e0c3c14e915f8eae1d548aec2210d01456e00591598f8a23743ad5157826e16228a3c317061e0a742c7858d03e61d4c3ab831d061e094c3558475045a451a8aac1ab1949451e6b1832b026e1d643ab91470eda1f640b081650b9a056489e5153910e454646f8830a28b45146ad514f8eca4536444858896e71d5c3aa8b73173219845cd514b892a1aaa8a4c8c71111451e6ad883706b236048a2c3dd1ac5450e46f87d2a2830ca41958db2a27f04dc694513d9ae605ac68e513b8bb235ea89cc13702c544de3ab87550ea61abc35581f30b161a0289ac13903d910be196842ea267103c0e785af0c95) (ReplayFast.packedGroup 6 0x20fe2cd91c68c8f1d4c3ab8c3f0eb230ec46985ab184216b45838023135e1d5462086610cbe2f14618814b169e191c41f48d39342234c2cb8321062e067c0ab49a182fe234a49ac24d047a0442469c31706421d4c3ac8c3b0eaa31046f385f7033e2d3a442c8850b1122ce2c49149072920fe0468a5e8d131ddc45a464d86420c5c0cd464781ca061c2fb803f00be32222eac7590eae1d543a98c6518c22db42fa8053187d174e2ea858b0ba504463ac87570eaa1d4c3a48bfb17ee2fe43238be1081e12b42d58a9b13b604a41348111167e072c2fb864d0d1222ca088c7530eb22fdc3ab8bf90c8e2f842d5875517f60c8418b883f0cc22ec40888be30bea379c0cd87590eae05440a585d482231d4c3ab8bf91536276c13481290c8e2f84256875917ee103c469803500aa014c51f89a103a224d43c787910f261dcc3ba87770f721e9c40d887d022202ca469c7530eae2fe43aa8bfb107e19845d88a9b13b609a43ac8bf70c8e2f842d584ad081e16042bb8321062e0f540d1832f0276052c1b48af11086073c0ba87e58efa1f9241fc7530eae2fe454d89db04d249c43ac8bf70c8e2f842d584ad081e1d545fd87490b0215dc6fb86c50bea235c5f18777107e0da4469832f07a92a6e5f487530eb22fdc3ab8bf90c8e2f842d584ad0eaa2fec3a48321062e49fc93b808b01122ec451f82b504c61b1454d88d103461dcc09d9246a4ef2fa43a9875717f21d5493b8bfaa4ff49c45f487530eb22fdc3ab8bf90eaa2fec59f85f71bee49de3309286a4e32fa43a9875917ee1d5c5fc864717c216ac207875517f61d2432e927f0b261a049388b3f039617dc15c864d11621dcc47487190a3a023451f5271a4fe164c3ab87550eb2191c34085d50cba2fa43a98321062e052c0d1927111a700d43a9875917ee1d5c5fc864717c216ac256840f0e9209a436288d30eea2a6c0948791147e013c4d081d100f92a6e01a87530eb22fdc3ab8bf90c8e2f842d584ad0eaa2fec3a49277153617d44d0805317c549fe32e8be90ea61d645fb875717f2191c5f085ab095a1d545fd85810aee379c2fb85f5167e2f8c93f83d5006a014c02a89a1147e2a6c134826313b64a1e0458bb0a4ff11c45f4c7530eb22fdc3ab8bf90c8e2f842d5875517f62fa432f927f25070d2c90c85991bd549fe3aa875317f61d5c5fc8be90cbe1d645fb864717c216ac2c0857725062f8c1ea8035250e31b493f8df6a50f15dc2c087530eaa2fec3ac8bf70c8e2f849418be307aa00d43ab8bf90b56379c93fc5f7167e014c02a89a1147e49fc133826915e2006c4ed4c6d8eae1d5463652838bea0cc46d452818b320d3254dc7550ea62fec15d851d0eb22fdc20981d102561d5c5fc874906462a6a93fc7550ea62fec15d851d0eb22fdc20981d102561d5c5fc87490646197c2548a9b8d8a234446987730eea1ee43c8887b01de01e42b380bb0212493c54d46478ea61d645fb875717f2191c2d6801f15e149f603e87910d131dd43d380b482231d543a98bfb0e9215bc191830f0a3a0aec2b380ef060a044405d811d1535191e3a9875917ee1d545fd85810aee191c2fb85f5167e2f8c93e868924fe0f5401a805300aa268451f812b03a2147415d89350f1e1dcc3dc80f0a4fb1d4c3ab928117f131b62c9867e8d131d4c3ab8bf917d212a43aa8bfb0cbe1d2436288d70eee1f8446987750f221d645fb86470bea2f8c2fb8b3f0b0215dc1908317250624d41ea81a306860dcc09d8deb02ea1a240a58af0926b00d402989a1025649f2323c7530eae2fe43ac8bf70eaa2fec3a492830c8e22cc3ba88d3250224d45f4865f09521b1249ac7530eae2fe49408de706e61d645fb92830c8e22cc3ba87df1b5236f41ad8935088631b425184b113b60094578817500220d5c19e9285a2ca20ba940c26704d22bc401289da98db1d4c3ac8bf72506191c459877511a61e9c636875717f21d545fd87490d8a1b0c3309281176202cc93846478ea61d645fb87490b0215bc3268647080a18141fd8be6a507073c0e88af100462682940c68b0ea615f42b78dbd093612245f8527f8ea61d645fb875517f60d045f185f506e6379a93ec41300f949ee09480b4a4f30ad438c527785761474362871924eb2344939c8eb11d149c604589daa4df1ddc3f0817490cb115443288d0a4db0ce4008882d0f9e0522935c7cd105721d44155269898a11d422052678efa1eb2932c0ed0f721dcc3d280b4a4c7147407848238b12208c31dc8dd110918e631d858f0c71498614d81fca4bf0cac01883949a7b34843ac875306420c740c28d3d02d62c5a8b8c59b22e1497621a885f8016217c4548766a4b716943195259a33e058a92bc7550ea61bf427f84328fb71f6c8dcd1b906ad495692a82af0556288a92aca1705722942929d22d1031494691580f0a45f15bc3a9922ea49f0c3c2b7811ea49b16541a652298ace48a422b52498ace4924397524b8ace4774924c8f510ed48ee09785252475491e4008212a48b4894399524388e2024a920c59d02b148fe2cb8158938b019c03289c4a47b074c0cf523b8a921612918c4170a9248e49188585073612ec1a6465b8eb2196a91cc51f0a420d3291bc39b07e927662a784949397272c03189d8a46b205c18252338c82185a918c41707e948969128304a45f0fd41fd85e90c69)) (q (ReplayFast.packedGroup 6 0x15dc2b78323061e04845698109187e02c404d8c5b07ea12546268c6b191210dc2338c5f079e191c1be8bf91ba232bc9288a3f00ca29c402789b2991304343aa87530eb2318c3ab8c6118aa024432f80f31a1e04046624c6b8b0215dc08791790b320f3a058c7530eae1d64630810d13ca09a42588129006a1d5463187490aee15bc66e80b119161e9432e87730f7223a45fd871514e21b5c0798509199a137462f4c3f8ea61d642b7830f06460484569875718c204344f28269096204a43aa8c630e92339c1e38c6b18b6026c64980b10f4a1e9c3b98775187e206453880f300aa01446668b691366041c0e4830498d71d4c3ac856f0eae318408689e504d212c43a4857d092a126c214868b18d6197423486c110ca3152635c56f0afa1d4c3ac810d13ca126c34584950eae318413484b1025200d43aa8c630e9231ac21f80b518621e943308c8899cf1d4c3ac856f061e0c8c0908ad3021a27940878c8b0136316c6738c6b0745339e2c0856f18d60fec2f483a699171d4c3ab875918c204344f28269096204a401a875518c633bc058865f0cc21e9462a8c8997ae1dcc04687b917f629c2635c7530eb215bc187832302422b4c3aa8c630eae31842be8495086e13f462a865f1a1e33140808cee82131d4c3ac856f061e0c8c0908ad30eaa318c3ab8c610b0215f429c85430a7e317c6268c5b092a0fd421b84fd07363154087865f1a1e04246624b938eaa1d4c3ac8c630eae318432f866118aa022c5eb480991ee2022086c0350eb21d4c3aa8c630eae318400d801d1726005458b85d30f1e2b4c4d9826718d6338c65a81cd021a04048f88d0901e629c2636c5070dae1c52620d22b01dd30fe2c085770f722fec01a83d49877370467787590ea615f42b78ddf092a120462d4c3184d21b04613c0b511b21eae44087aa9843354c6ad83611ae52fee15d80f097f31d643a9840b080231325fbc66124f129ce3bc81290f5602d23c7c7590ea61e3c2d58a728f1f1d643a9878f184d2fa65b7887697c31604191832101091dde3bb8792972715bc191830f02412dbe47b87c0918b237c4624b6d851645da57fc76700152ae63ab8755157107b609b81ec947f1d643aa8753147e2db46314a738b622c5a4efc59b02b11e3e2d68afe8bab1d5c3aa8089010e1a0a087c6470eae1d4c2be856f063a0c3c087858b14e6092c08886ad0baa2bc424d89de8bab1e3c3ac87570ea617542fa8c6094e71d5c3aa87530afa15bc18e830f044207e4341825308d2452a2eac7590eae1d4c2be856f063a0c3c125878f02221ab42fa8af1093629ca087c5d5021d29ce3488c5a93bf1d5c3aa875318ca1a4462e45d58eae1d54340808d0cfd043e4ed865d0c8e1d643ab87550ea617546318c6514e6102c093851b13be2c6c13385ad16de1d543a9856f061e0c8c0908ad50eae31943a485810afa0de465a8da71b72338c614810f06be159c362922d10f52dbe4ef8b3f0eaa1d4c3ac85d518c6191c3ab8321062e174c00c801d00b2023c0d182210f1e2db62fc8b6e93bf2cfc3aa87530baa29cc3ac8c630c8e1d5c2c0856f06420c741878185002e007c2c985cb13be26d42d0804103720fec6458baf0c1a314259fc2290b36023c00d8158957308a454dc59b0d0117562ea8091012a08a4110864706420c5c00a80590f1e068c51f45d58c8e1d5c3a9857d0ade0c8418e8317061e11a42ea808f002a125402c8a9b0b16166c0d18a3f0d561e3c12981f8947f1d643a98a3e95371d5c3aa86808bab11a411482210116191c3ac875306420c7418b8ab90baa06144ef8a9a8bab0c74187824b022215f42b784950646048432385810642009c042805d030e17543c74af19b4646246a045d58eb21d5c2e987530bea175462d8ad3162e309c04f85b119c52ae632387590ea60c8418b801900b22a6e3c781a3147f17d42fd8b6893bf005c02c85930eae1d54636808d0d01276e238928093430c7418b921691a70dcc1a4478f9b3e0c741878d370496339c11d81108efb1df43cb46478c8e19343a9875518821d6461d8b4f0bee35ea323c7530eae30fc3aa8c410eb230ec3c78b070b5a191c5a781570bee165c6f3435186a220068a985888c8f191c11488008c8f1d5c3a98c3f0eb230ec3c78b070b5a35cc3a98757187e1d546208d890cbe30c440081510c8e1d6461d878f160e073c133803506420c7418785cd0b42168c0d98b931af61c4410e808d049a297c088812705b2476a400c7570ea630fc3ac8c3b0f1e2c1c2d6875518822f140ac86610b36165c6f5478f8c8e1d4c3ab8c3f0eaa31043c786610cbe2f14618814b011a01723c7c647006a04ec3ab8753187e1d54620878f135e200452f805d0a3a0aec0a58bc504c6205e093920e9003191c3a9875518821d6461d804f11a51e3e3a9875518821d6461d878f02962d3c2fb82291bed1e3e3ac87531876104c0e8812b0c8e00d409d8757187e1d546208749178a0ad413189a113be084c40088030ee61dd43c788170f7601e418289db24c6297a4edc7570eaa1d4c19180f30112493c3418ab9020e343a4d0c7570ea630fc25882630eaa310415a87591876104c0e8812b0c8e00d409d87490ade0c8c187821310021dcc3c787a5102e01e40588305021a048455c464786420c5c0cf86470ea61d6461d87551882234e5a785f71bee) (q (ReplayFast.packedGroup 6 0x1d4c3ab8c6504d212b405885ab081e1d242be856f116a22e445b888111ae1ea442086c301660d9c354c68b09121aa237dc7550ea631440588baf0c1a1dca202c4050ed2181405887530eaa00644da841303a204ac3ab8c650e920c8c2be856f061e007c00e81211636279c56a85ad04ce12c432588b5116e235c3d486c301661a2c37d47738eaa1d4c6288759175e18e40338cc0880b1d543a98c510ee602c420287530eaa00644da81d102561d5c6328749064615bc187801f02422c6c56a85ad00ca192c03d88b90eeb22043ca47738eaa1d4c0588321061e181430681b9175d1da62c0856f07f51d9e3ac87570032005c2e9471983a2104c03c46fb81361aa624d8c5c85f3164c25140eb825601942a180790f1a1e4c47b88b70f821ef408a82f901d517562cc8c888ac322043df44578b321642087c10f14de294c0648a06821f043c55780c11829115609a926c85430d041ea41eb99fa365c1458d4a823b02c43ab8753183216b457c410f818602fc5684109821225e40248992821301040218a2481631d4c3ab875918c2043c5388109016217544f281290e9212c4618868b0afa15bc18e830f04a6126c64540b1821202c419187530eb216042b78321061e0214662812113662b4c031856082131d4c3ac810f14e21d54631875718c2197c3308108821f1d543a9875918c60aec28e875718c2043c62a811d03d6279425882a083d704740f587550ea61d6463182bb0a3a049c058875718c21d242c0857706420c5c5c9808b17ae03b43dd87bf0eea1de440188f1199a1c6409d81a3147d04760f580b10eb21d4c2c085770ade0c8c18780bb023a2b4c05f80c1182e317c28485050df61aa44f28b9318d6119c6468dad1bae0f441d88646821f07ac3aa87530eb2318c15d851d0eae31843a485770ade0c8c187865f0952043c05d811d15a6030462f85090a0a1b5c214871511da0fa63ba8454821f1d4c3ab875918c212a43aa8c630cbe07ac15d851d024e02c43a485810aee03b43dd87bf0eea1de443388f108ae1c6419783d10c8e043c1dd8c8c8543049c134926483d71d4c3ab875918c20a8462a84a90eaa318c32f81eb01760aec28e812701ca1d2407680910f72006c00e8773162e1e3c46882670d890a860f587590ea60a8462f84fd19aa02c42c0857d0aee0fa423983d5021d0fa63ac87530afa15bc191830f024212545698c5b013627945c9847118750a86262856f061e0c8c0f580e502420372127c31d061e092a0f5c37b0eb21d4c2b78323061e047456981eb18be030412789e50ea61d5c3ac8c6104d212c43aa8c63057614740939264849f1d4c3ac830f0ade0c8c08e8ad30a7203043aa8c630576147409380b10b0215dc18b8b9301da343c3db810f0efe21c427086d70dbe305c1ea82a10b32457a0f5c7550ea61d6463182bb0a3a049c05885810aee07ac12789e5172603b468787bf021e1de44788c6d07a9093e0f587530eb20c3c2b78cd506460474569875518c61d5c63085770136026462d811107d2093c62a84370a0e17ac37f424f84d212c415d851d024e1d5c3aa8749063a0c3c221865f1a1e03b434182210f721d9c12743e999aa1d4c3ac830f0ade0c8c08e8ad30132026c3ab8c61096207ac262875518c60aec28e8127129e09f41f486a918aa197c68780ed0d0608843dd8cff0eea466c22ac86708a91aa63a98759061e15bc66a8323023a2b4c3aa8c630eae31843a4857d0aee12c4134809b0132316c0888437092e141c34586a90dae16443b4865d0cc211cc5eb859d03e626823b4c2bb0a3a1c5493a86c08ecf1dcc34588d10d810fa618b830f0bd60a8a0f5c7530eb20c3c2b78cd5064604745698101016207ac1f4864717c226cc0208c7087d30dec3ac875307360fa462641eb99aa040407281eb17262cfc66241eb8eb21d4c4a8894f19aa02f42c08321064602c404289b3020231c401d800b0ece1da43fd80bf01ca2794047809903fe08740f58ca690ab165c251c5a30b210fa63a98759061e15bc66a8323023a2b4c05f8c17017a04140808b6911ce23a43bf877310aa21e43aa87530eb2318c28e8127016225444a7875718c21d242c08323064202146388c9713660034203800b0ace0fa43b784a3095a46e25b4c7530eb20c3c2b78cd50646047456980b10eaa318c3ab8c610b0215dc190831717ee068c1ea8b6918da339c5eb86611a42063c6464c6d857614743a485770ade19742cc8c8918d9339e3a98759063a0c5c11581f3022202644f2808b1726007490c8d3d25052fde66a87550ea61d6463182bb0a3a1d5c6308749063a0c5c5fb871917ae197411581f31726044404c89e499bb16741a54a3f87a628fc3234ccd8cc2098c1094caf8116009a649c51d024e03c2645cc5b0d2204423f0c8b70fc132263ab875508ca19fa61fc305016620643d3c8d50f4d2eae40c83048ac306c45d54301a4a60c1215cc7590ea616049178638821b0c8418781b081631d4c3ab875918c204344f28269096200d43aa8c63062e02c418082bb057229c45b480f30a5e013c32389b3081a2fe2058c7530eae1d64630810d13ca09a425880350eaa318c05885610a3a1464538864700aa01445b489b303922fe6094927c8f231e9c46a8790821331540468bd681631d4c3ab875918c204344f284b1025200d43a485810afa) (ReplayFast.packedGroup 6 0xc7412687570afa15bc560849b17ba1a34557440f8d1616a4494840f0b4d24a64f28aef00461a2c2be856f1252253e24d8b0e92530c3c18e83170546094c0fe486d8d6e1a62430c857116e21b2418c75910c220c42d885ad184520c63ac8757189216bc61247d3994a2b7c8a080230b1e495c3ab87530b4e36e46f48df11b9e181c36d80310732211c46f88310fa60d648cb8475045a1aba191c56f0b0232941fd8323249e265c4388de912523424546894e932f15bc2c08ca507f60c8c927857d06f200644cb8ae1150a3424546c10119c5265e01185d50646329492787590ea62a341f389971a06336c0808a8e951b0c8c92787551c0634346758dff1bea04043848a8c962f13f41d4468f96f21d5c3a98b9d0d1e2e62577c0230b1e2bae3aa875309f61bf2574c32906b22b9e34c8835119322a44644ae3826a2baa471c8a911c52b863ac875715c22e642d68b9695171d5c3a98b9d0d1a2e62219c501086524a66dc83e71bd1058e116918c8047008c0b18b7a90e31d5c49448618eb21d5c545402382c632942be856f06420c741878493049a008c0dc8b3d10e2363a011caf102c63294190830f0362168418e824d0afa15bc24988611ae62b8c187831d049a1d643ab83230ade2b040908beb17da30242d5802317bd2b8e187831d049a2b04557c7590eae2aba543c58f0eaa1d4c18b830f053e0a744cac5010df921862d087590ea621c431c8dc51a8237b41eb886082c715f42b78495194a058c2d28b3d061e0c840dc856f0b020fec2d1858f0eae1d543a983230d5e08b40908995150e2b9c37f8ae30eb21d5c3aa8753172e2e745cc8b9b16fe1b746e48df10b562f82573cca50b4a168c2b7858107f60c8c18787530eae1abc0908995226e07cc6c48b7315c7356c1f38bd6950f2c6c69749958eb21d5c3a98b95173e2e945d08a870c1201946f4899515c616ac0118b8a95bf30546038dbe82c7058c6c7492995ce2c5c57485ab15bd218609b83290eb21d5c5cf8ba106b216b48d641638afa15bc2498ca506420c3c0d8913f15de2cf45b48162885b1d643aa8b970bee2e6a0b1c871045a15bc2c08ca507f6163c2c587590eae1d543a98b9512522e7c5d28ba31742182469d8dbf1bba058c1ef87d91ba621d41d48861098a10b4221865f0cfe37fa59ecd2903563602577c57d0ade124c18e830f04a62da40fc821d064216843ac87570eaa0c740c2864d18322cf45f58bef17da2bbc2fb85ad1bcd3066694824119a9305e3848404982b0f8c1f38db29813267c0318a96980f0f7c6e941f1827207c23e2c8df10620d5619483548c7705242c4863b0f892fde2ec918491130ca41ac8617114e20ca3b2c5df0e121d9437591cf11112fa619491bb22712f8619491c122712f5e6ee848119d5229e46388a6975f450c4124b9386b605942e946ed8dda23868a788e0971f04e48bb4b8d886a468c3b24b7b8eae1d4c2be856f16f52b9e3ac875715cd2e26194813724b11dae005876b0fb12db66d2823b19ed2d9609c8b6c964b1624005876b11192bc65788b651b892bc65788b2496fb313c5cc860b18912dee12784950d5d2da65788b659b6e120c66d4af188fe122466f4ac19582333c578823f1a552c966f1848119e52c6e66784811a652b8e3ac875715c52c5e2d685af171d2b9e5d38ae70b622e32587c4fd08812b8e5d08ae30b5a2e7a57ec9b30eb21d4c603860b18112b56194835915a7002c41888df0ebd2b468d3843495832bc411e824119ad2af68cf8160926b363c190830f063a0c5c901893524092abe5f58aef0b5a2fb2545cb0d161e16ac57e4a718e521862438c7570ea621c2529c7590eae2e645cb85ab171121c64388a530d1e1a345bd4a538ea61d5c43881110d222e9251fc8470c32229646f88a4911f223c2c44a258b160d224cbc609132e019454549e7964a182459149e58b0215bc3d683f8936b2d1c36e8b649367185430680b0934322248b04979826e47124a8c06500ce2a224a7c7590ea62b0455e860b150923b610e809491d333f46b187530aee15bc6cb850909ba1ca462348e78c8e1d643aa8c2b0c122d2c2fb8c2c8f5b16042b783f5081d1e1e0808075001645ac3c3440f8eb21d4c190830f036218e205ac12704ca02d21b3c0b506ce103c3d648d3839200fc5fc48b58cf21642455c1db010922062f08617072a2134455487196fa455c5d04867816e024a420c2cf0e45200e20a92368ff7107429085848c971d4432547db826204823e0c75504ee19cc36847bf83b6067a3dcc2bb0e2d1e5e2ca88d28f2b15a42b683d28f2712d42a784170b090efe1988409077d1e3e2b38be9022d1e362bc856905d20482078c127056e00fc078477f8016315c066477988d210fa3b9c7db02c11da61e983468ecf099c0ba46fb8b421732354c3c700b112b61b48797081f208442144058eaa1d4c3ab8c6501621d2419185810afa15bc18784051852103c2d584ad02422b5437d8cb51b72338c3b389e7002a006c4da8b1b03a201941338c5107f6181432588b5116e235c35486c28ecf04943aa87530eae319425680b10b561d242be856f04d2026c62e849b0d16309c36146fb8eaa1d4c2b7830f0646048456a812501621d5c6328405185216ac20787590e92160419087670ba626d400d81d113ce1da4325860507f606e437d47698eaa)))) (q (q (ReplayFast.packedGroup 6 0x2bfa604c76d180f1ff489a4bfb852207ea5f7c29317dd2fd62f387050e061cf438d832497df0a641924bed8986024a468c8d124e61c523fad1350cd621f43fa4be1879a0d325efc1ff02a52f76177812097b307fc0f74bd784422dca5d2c47f09063caa560c1a515812e8e16687249743081c89a918302912e7e0068144973b221c5ccc8c50d312e5e15f819e972b21fc47f4b8b8e0e18fc2fe4b7b81e601725bcc59d06992dce14d81fa96db46ac21849cb872a0d6c1d58348938b1d7c8a8835691d747dc1cb48df886246bc19f48dda26a1e6c05348d5876a0e52469c4d90869231e1ef8358918303cc04a48bd8d3610d439384c50e090d9e25783668c7704d431d48b7824e4942454c41111a52206195888081d7101c07548178566205a44fc74f1861226e09391da913327144e54893804648ba43ac023236502d625580b4877f144c1df47b98e9a1ee2410c12717f5204e3ab921486730c9c19c433f864e0cfa362c74f0d891b0e3a786c281df049c07740ed824e03b2397c74b0e5d1cc63a587308e5b1d2c396433d864e0cf219dc32706751b063a786c08e271d343894145826a05121a9c32906a50d5e1948356829304d40a44147826a051a0a1c135028501f6095807c80f304ac03c40af825202ba059c12901651c563a687148e2f1d3438b439586560e521cbc32b072d0e4e195839287230cac1c8439986560e62324c7510c91004e41080128fe720843f947eb90421faa005c81300151ffe40987fe8f6b204c3da47a390261e8a3d0c8750f4121e645b887890af22dc42b4851916e21423f7c8b70fdd1f9e45b87e690d72354435483d91aa20f2405c8d5101521ce4758872901f23ac4074891915223023d9c8a90f652236463889e8f07231c3c1488391be224a43ec8dd117921ee46e88908bcb226c2f24879913217922c4c88d0b11159e441856690ef21f42b3481d90f6159a40dc8790acd1dee43b8566860b2074182476f90360c12009c77b0025002e3b7800a8ebf1d7c0054b698eb2008c3a9863288630cb42184435865a10d2089c12502250456092811480f704ac03d41ef827207ba0b0c13702c1057e09b815e86b30ca41ac4117824a045a1fec5df07f91f6e2a987da9007152440148418eaa2102455c13311551c6609587188573008c15c4b1b84e6482a3b0c9b30ec10216099808481fb04bc07e4aef80464642090c12d024119663ac86588caf1d6432b46558eb21952570c75122651c963aa87248dab1d5c36a47478ea61d1a369c7570da51b463ab86d08d9f1d5c36746cd8eae1b3208dc12d0235047e096811e8e8b1d4c3a247438ea61d0a391c7550e451c863aa87208e3f1d5438f471d8eaa1c72297c2cb0a5d20660b9830510321f7e46a87de958318fc1eb8636903f0c142b39195103d2abe07980e0902b20541824a8f860a208440f4a8d826e464a418c5e30bb6429a1fec5d921990fde194847f106106ee1fe856d07ed06d60da830b03751e1e0178786951700cc543c3af22f529c62f085d91ba1294e0188bf4932f177c538492982022a1247bc329125122be0d688af0fdb23dc3f64995878e068a4a7d1510f8d24a609b877291d319044a648718272466a418c4d722d91f4e01187570ea615f42b7914a8f5b0ca409b85df0fa61eb41ac47d38bbe0ca409b88008ddb177c39486ec8f5b26cc92c478b8e1237aa127c139049d1a3e3aa8753132910b68a887f6881f47b489c424f840e050a126c0230eae1d4c35686ab045a11d45f4411d90ea1e2a088c48906b1008e08e8ca50b0215bc1908317061e06c43e9829f0046093c1fd8b3d150e1d543a98b7f173a2e6c5bc86dd16da3512011c11d0fa60c5c187829f004615f42b785a5081e1eb424d8111161e07aa088c30f063a09343ab857d0ade2b0424d811117b21a345ee411d8d1e2a2c652868f167a15bc2c083fb061e0c840dc8023023a163c2168b1711d2007c529442d994a1a3c59e856f0b020fec3aa830f064206e45cd8753173a0c5c41882a316fe21c436e8b23085a37f2438c317061e20c415181fb023a052c32648318046163c4a7468f823a0c8418e830f0b4216940c2825323cd0c8e4188d72823b0474191868f0fa7008c2c787550ea60c5c18786ff0dfa13fc14e468f994a21c459e856f0b020fec190830f0362008c2c787590eaa1d4c18e8317053e24a458b8adf173a2e6c5cb8b7f0fa61b742d18e09049a1a3a494c317061e0a7c6528871167a15bc2c083fb064206c40f58a8b16fd0c8e08e80230b1e16042b7892907f60c8c58b88e98ade160465283fb0ea60c8418781b1167a2b7c5ce875517361d645cb87d30b4623a46c747d38fa634d2474c56f0b020fec18e830f0d16094c3474323994a24a459e856f0b020fec190830f03621d543a9831711d22bbc19182a30b4607f41168a8b173a2e6c5bf89970dba3822545cca5150f356c1f38d80932f1d543a98b9d17362dfc54586dd1a8a2fa46e448e98046163c474894fa4ae34a2474cca512522b7c59e856f0b020fec190830f03620c8c2d18d8111d2363a494c11d10e316846b9411d86420c3c65281b1023a103c59e88710b52008c2c785810ade0fec5708adf15de2c5c4cb440f8b4a363a08ec68b081e16a4011857d0ade169c3d68aef023a253c0f5411d8b521a2c2d387ad081e2a1c08e868b061e) (q (ReplayFast.packedGroup 6 0x19046b94943928a250c187858d16d20c840db4af19b2e470460b8d88928b16345b48d8092872bf45bf4801878e0e923e2c46908791d262ca8d728d7f17744d0468d8e22207a2eacb7d00461d643a991411ac635ec2ea868d1ab6279431985e71b2e17743aa8709194a0f7c1aa894510011af61ef87c524bd1a362c0856f07e617543468d631af645045be8af11ab636041d983ad0bba1d643ab87550e920c8418b864107ba02c44a18c4918961afc35e85fb0cc21c445ab8bcd229a221c0cd814b114e4544586923319120704170853d18d2207a578c75915e2356c8c78d8095e3356c3ac87570eaa360432083dd1892312c611865f0682310a1a9c47506a517562ea8d888d1b2df46bd85810aee0f3c2be85a906f217546b18d8924fa1d643ab875506420c5c60d8c1f183a308433085ad16921a345dc45d59af6358c5be85a90eb21d5c3aa85810afa15dc1908317186617541e78d5306f20ebc60d8c1d169216b40cd8afb02961a022eacd5b0eae1d542ea8d6b0fa619fc5788c26986716a43ab87550b0215f42b78c4506f2175433f83410fa6124c5788c330bee17e461a4c3380461d643ab87550ea61aac5788c590bf630ca622cd6316fa3114660c471069531ee4418886988b16042bb83cf1aa60ebc610c7590eaa306c2fb8c1e8d1b498c57d43518d1a0d425becc4516fa179c9054b7d86420c3c61085810ade0fcc6c081b716f92e7611f8b9c988335ec68e818f18f530ae0208c409843008c3ab87530afa15bc61086ab185645e424a4c2b9af636246ad85810ade31143a9875524ee131461086fd0bce0fcc01187570d5611d42eb85b10b560d6c1b08d630eb21d541908317198230ac1be8c4b161a19842fd8bcd24c62d5a615c75918560d2493f4cc1875633040188ca499831d6461d8cc107ba250c4d04c45a4ea365a610d2751b2e1d5493b84c50ea61bf46ad85ab0162179c6c7868d0d6e16042b783f30b521d642be8c211ac636046c483dd0baa124c62252779af649e493b527f87ba36aa93ec3af1aa549e62ee8d62a4ef358c195835b0b5244fc8c291a118420d2c22191b108ce35aa93ac0230b221b5c2f69271821a0ae2936ccfd0c0549961eb8638a4c7052c0cd5259847a2fa292bc011067d494e0b5815ea4a346bc21851b9a37207ba58cc32b1631493e11681ff03f1377e0b28ddea38347046c05247826a00448f65237a2ca0cf2917c3ab067548ae60c8358a44b1adc34a5217820201d290ac83706a9483e3e68144a417008c2c852058356057a8f8c02f0ed947b6411833c974f49cc40d4b7d974e1d643ab875316f9476e26b8434975318245d44b83826e45325bfcb7f0eb21d4c5c18b86a38f08ec5c751c5802205126f2cde30e5237928aac321063a0c5c1879155240547066cb87291b1d2e0e3048b828c0f181c2c451bb91ea47728dcd19923612eb63e3914302c12b7e3b5816090eb2b7c43a4b3da3022e7a1cac3950f8b1f144234875967a21d24f3c7590ea6279a539ca7306092e9e4d987590eae1d4c5d386091759279e8dc89e7164d46e64d987590ea62d5c3058b5aa367003c8d6c3610676469e9428354a3470c8418e8184a33718c43a34303825621dc40e87770f4e01ec181927aa32b03f41638092a327147c28451918596067a8c6c64119fa18028c4c4ff087d460e35b85b4a2ef0d6c2e7516d8d6a1a628b5c47f06b110b62169134a2c315541f94ce399c63384192515f8e2a49cc91a515b875e0cfc1cb91578886131421f5153847a05828a7c24102c1452e23a9149888610f289bc5a10b2144ce22184389e5713fc2204e0987ae18f2701c23f03e136fe2448dbe9bff1c1437f85231a6932166428c83064937f6226866c9bef08f489a4df18d6e19a26f5c41f0cb537a61958978843308645fd4de783ba195a6efc1ff02b1377611e8dcf82c205946e74dd782fe05626e9c1590d0a059435a81610d32374646487d69b9f339c0ac4dc981fe02aa6e2c7110a1e207a6e0cc971eb133162628cc4992f120c64b4dbf84821a6a6dcc47f06ad36de91287309b6721241cb4da5888613148d848ab884222aa379c6f30d0d368e23a83589b3f0dcc90c4d4b875e0cfa6a2d17515fd34f68ad81449a771c1437e8d3785861c9269ac2c90e4934ce13886d09a5f34bc02c4d03887e10f41a384f11a05272e1ef89ca84ab0eac1a3425184aa0c2412849cb93960d5223cc35f08f20d5a697c2cb033534ae232834a9a53118c21f4d0f8b3211941a64d0d88ce4862684c35b0691340e25a849a99ff1394278858499fb22744424cf788ce0d1a3aec75d067533ce41b8c8a99df0f7c675c83706b1339e0ff913493430e5442489a099bf0a6c5574cdb8732335e8fb91b099ab20dc1ab4ccf8bce115a666c6410b6d331613e8aae81ef037409780f70b0932d636885d2994f164c2c84c97848202aa646c80119170f741ac4c8987ba0d4a638c241227131b691080aa98d745a41cc4b6d96da232a42bc85710ed31968d584310eda0cd41ab4c6390020d5a630c3ab18bf110c1a648b386560ebc4594c5d898a10d262dc5950b21315e103913498ab0d6c221834a98a31a642d88160989f0d841ab4c4d8d321a543a582dd172a1cc2623cb6d0b1130ee1ef8395186345a41ac4c2986920d341ad8c27888630961ab8c19a27a10c260ac0a70f3e) (ReplayFast.packedGroup 6 0x2c36195916295e3450c8a883570d22058256fc13704762b7a577c6a11a652af625b86d29573179c2d08ca68acb157c2b185650dba0b5c8af481384f2204a55ac2630cc21b0253fc55105e21a9c3a1461f8c3e195a2ddc65b0cae1c8c2dd85e714f3329c3924a7181f2023a4f3c4c30da924d616485910ff7179c39147d389f60e9a3d6c5210a4e10fa3c9c5e907920e92011c02317e903de01180f68f17008c67f476180462fba3acc0230ff51d5e01187928eab008c9184585804648ea192c0230b090a9e0118324854b0a9418382a6821b1a4c30c40b1820208fc54b4023821a008c2f580b08ea713141eb83a88bab0eac22ac3d7074910161fc8ace86430304528431d80521db2011c0231af50c5e5c28b870db62e02187c33f1056230a126c1ff0cd907ae33691b12356230a011c023161902c60f5920a8047365c3a9824d0e121b6c058878b0baa19042fb81eb00461d643ab87551b1235cc33f86810b96110c0ff835b0682354c193845515723472126d1550c0a10148e08321061e06cc3b083d706420c7418b830f240609346ad47618ec21f4a3a9c1eb021a008c49a85910c0a1d4c19083170f5a2bc48e09171016210142ea819b0bee279a3d6c0230eae1d4c190831d062e0c3c35586ad08ea08b49018d970f5a356a4f3c39f16cd24d63028aef238224d24f2c011067a49ac0a349c1878e1e5a4ddc16502b126ce2a282e324912516171873091bf113446f45818b020cfa49fc8871106333249dc9fd01322702496c9f1013626ea473c8f50e61228652e8ab5017e300243ac4ff01b91ef64f58a7f018629e2347c3851649193647880ed8ac203b2323c7770f7917563c586468b0304d44114577826e2af2086c321063a0c5c187810d24050ae609b848904821dca086cd5b03d615dc0868ca5057221d22bbc1eb0baa35ca2b7c23b22690fe660980bf14d90c8e017921683d716343ac875300460c8c31981eb13c90c8e1fc801f06450fe60f58d63064607ac2c085770ade0c8418b830f07f216542cb83cf0336360400b805b07e631040d989e687f335ec347859907f222846d543f98c9a19041fc464d8d1e16644508da687f31a3c2cd858103d615dc2cc83cf0c9a49f41fc48a19b021a3c2cc859b0c9a0ebc2c081eb0aee0f3c4a283f9864207ac3ac85810ade0c3c1fc81b711ce26cc5c8468f96ae2dfc1918b57029e16040f58577240e05342ce8d89114237d46d583af16b224b42d5868e925b1d5c3aa8c3d0bee2d32450cd8906462d5c0a781eb0b3a29c40b288a11b522da419580230eae1d543a9893b0d6e37e43558475125a162441b8c891b7924b64968661127d24ee2dc893b18f52da61b08dbc914336241918b57029e16040f58577240e19044508b598eb21d5c3aa8c39186e19845e14b57a3460c8a5a4c4d9236129c62ee8a711be92c1601983988e93004419d457da45a2072191c1eb1b0245142be83170642066c0f585810ade0fcc6bd8d810eb21d542bb832316b2312c32085f90e9230b2191c57d062e0c840cd81eb0b0215bc1f98d7b1b0215dc58285fb11ce0f3c1a1859506452c162be83170642066c0f585810ade0fcc6bd8d810eb215dc5ab86410bea239c3a4c749079d2bee226833c929b4614474d175226915f66bd857d03d6358a2becd8116fe15f4450c3af0b3a354a2bec6410b0207ac2bb92070b2e16743ac87570afa30dc58285b106f2306a347cc21169107ae2c680230eb21d4c0f5810d0c6907ae0f58d80886746040a441eb886607ac6b544338b1a35ec2ec88e90d1e0cb43ac86410eaa25348a6888d0bfa0eac21983a7098a2282219c4330dae181457d4943898a1baa474c4331af61a3c36b860515f6190405886db0bb222863ab80230ea61aac23a913f065a2b42347c4331af635cc2c98b690866101439485771ae6164c2be81eb0b2a11cc2cb832d0d1e35ec2ec87590eaa305c7028daf1a46113409a801118a622142fc89428fa710143ac875517522e6a347c1eb0fa610cc6bd81eb0dae1a3c3c58de5065a1ca42ec87550afa15dc19083171142381438488e90b2a165c6d78473089a066c5af48e98bb21d643aa8ded0c8217fc4a68cfc914316642c9859b1b5e37b46918135110a46048e2816b1a811e2e05885f508091a3e2ec87590eae1a3c39484050e121e2c2ca85930b2e36b46908327002204d4442918122ca47145c9833a8f1702c432085d90eae1d543c58ddb0b32166c1968da71a3e004409a8885230245940a4915d067d1a3e6f1832d114238142cd8d23026a1a3a450c32d0bb21c2430188a1105623a42ca85971b5e348c008844d067d23a63ac87551bda23a4347478b81621014320878a8d1f1764442918d113a37b430185930e123812219c7530eaa163421986fd1b2d10ce219868f1b2d10ce0f585770ade141c2198321063a0c5c1879202982f1d5c01187530d5607ac2be856f09292f36080802f01aa488c0554bb9826e467c8cb468f8b1a1a3a5bfc5971ae52df68c08ae296d31c246c44b0da4e2360257ec4fd074d224e1ea80f301b907ae2c081eb0eb204344494aeb954a2a5404e89c89287459419f41eb8b1a2bac18b830f162e0a8c2c68b1716d22bac4a180230eae1d4c190831d062e0c3c6c08d9703d607f41168afb0d56356c23a87ad24052bee6bd8d8123822bc40588593128b))) (q (ReplayFast.packedGroup 6 0x20243448a8f0db60d4438680bf0a8614fc082897714c2299c12281c30c621a9c513470d8c0a04cc09689850f22070c565862515111b6e3028133025a1b6405f89850f22101c565862315751b663028133025e25dc3c8840714d2188c53045c98af20c5436b8723025a04bc2e28a6d0e1a35da2e2c0bf0a3a2b3a202c12d025e04c44e880bf13850d463a78269096215f436143178c0a04cc0968123025e04c455389a71826292c4ee8c110e9a147413484b10d86235c46c86890f22303c3118c050a86101c43f43038af20c5436b8723026604b40978583063e04c4087874b080a1b6c55389a71826292c4ee85450a3a48cc1a881c903a207340e189b5181e2bdc18b8de70cb617142e3862718222ff460284b1082201941814351825e292c2bc83150dae1c8c609851d057604b4553854505c604c44ee8133134e1d2c0918583063e17241828a8f1202236c8ee868b2492303c32d85a906a230442e18bfd082212bc40f4351825e292c2bc83150dae1c8c609851d0db204b455385450262277409989a7126e1d2c6108123096221fc3628411080e1c241a88dbaa493048c54788bb0262277409989a70afe0c6c2098791103e16a425886d3182117260968aa70a8a0b8c09889dd0266269c3a5857f0636048c132825b04d2098457b8bdb18222edc91d8c0f0826172436991a50d161a8460591dd181a127c5ca45c98b5217243258bfd117212bc43f523b8b060c7c91bc5c50cb548ce2bc83150dae1c8c096812f021e101436d8583063e181432b8c0f0c160c5c918c31f061a06ca90bc07b0eee1dba202c12d025e1b8436e84048db704b409786db06430c84556520b84d6094a8fed15f10720d520dcc2f50c5e06e28fdc28f03f547de2a38494a3831ec40674c6386520d8463151bd8952197c36051b78a4a03f28d7c74315721d1a8d2c2770cee1b528cdc095011e277c8c6c4bf08e5458e017800aa2bf04dc00545f18be219b26c5c101014134e61d38415075133c629083d299b31674233834c985b213c1cc47f98ff221740f791b103fe2fc6221809497d70f1c1d14be58bd634ea5c6c2e502b630b44ef4b7f882a1eb42208b7f087d0dfe19d837f06a92b2614b824903f916061938580958f168c62d49e3a29a229c91949e1865a4692030c5830af20f3c8ae4007a2be04cc09780070736018224bd1b710b50e7e0c78b9e817b0d6489e842e806f1cd492d400984fa07ba003c0bd074a0eac01b8133025e001c004800123361aa46a78ca1005e33ec6bb8d6f0a02364c2ed888522ca0cec1b08d5681d717648c640bd826604bc1cf806180b2466a01bd163085215fc2b8830d001213148de919b006a362c24b8061006e16843a38b8d090610d442d91512442450c4f180bd02222f941208d2c817b160c18f865709062784099812f0c1234e46388241192e07144cf8a3b017a03aa4f0c12d02622fac563809913c1278e096813117e22b2404c89e2971b001c0048ce519b233a46788b8c806f329c01b406186360c341294037806e0184650519ba33631e201bc4c522c646f48d78133026200dc678843510b645448a1835706b6009c0b2815f18ea00a464d4037861a0c6c12984290afe15c42498133025e31fc6e18cd91a5a120c120803699e311fc2408cf0a35f0e941d58133025e1aa48d751bd874a0eac17c85a318b646be8b184c51a9e36148d1c0011949466e0148ca080c304cc096806900da01844c0518f86b605942e84037933e00dc51d5179a37a05128b1d163194145c6099812f00ad458e8af802f19f613f46b3515f9abe00c4650515d826604bc02c51559abe00cc67d51458d8e1a028a0cc79227f00b46af4e058476176c5c74df98e1249b26fac2bb0e2937b62c986c70ba135166a281f09bcb48dc4174de38886025a6edc1ff012d36f614886fe9b5f087491f496389b610d20d0c9830132258a0cec19d062606826d6c3df15a936ae18c831104d6067c0a94da987ce0d841aa479183a2104c325449d84d212c4059879100f5126624e856b0931369e03182df022d365e13486c098cb20dc6324d8f8ab2048208fc11f23f607f208fc2ef184e047c2a684409b13136c8d84a25878e28926c0c195032e0a9a6bdc431235e0cf26b9c3b11c5d35ae25b86cc9ac717a41d24d5b890210c268fc4430121243e07980da921b243c68f890c9aa70bdc2ac811e9a83110c0494d238a461c8a690c22302a5347e33089109a3b1c8c3434cff827204dc8114cfd8aae037266dc361067532962268c1c9913152c37c874298f718cc634c63d03ae196a62cc59d16f20e9c1a484bb0a92147c20b83248eb3151c3ac4c5389ae336a5d3cba70e29312e111817b02b13126220843f0966126a538c22714e120460ab82c502b11f9e3f38810988b1ab435984b70da9310e2aa919a98831adc5e1cbc30b7130ce26b8c32987b12442204c3986c20cf261bc4fb08811d6625a8758986b0f8c1cc4c33873247dc21a4c2d84da308a613c2ef0aa60482611c1d9057e0a9a610c1351a3204e46a48c1f825e04c48fe4c1d867e46bc8d84c1b890246d260bc29f01b53006097813101212fd619482b897df0d842db8355178720dc44b4ba9884619525c9c55302352e460558359170f1e8c41c4b7f89662da62a7832496b3169439a86aa96af0ba42a680d9023d2d362f184dd0731) (q (ReplayFast.packedGroup 6 0x2a645668a9324762b2c209861f021e1a7c34586a1158a14f439788ff10fe1714386c6730e491a7e096812f017e187c0878133130a104c156857f0636048c3e086d31a66171456787010b521974703871511de23c4344887f0e561e4230fc57f0ae20c6c186869f0da646bc699453f850602fc0968245025e187c16982d105ae2a2454c810f0a7e48c4315870d0ae20c3438187428e1b1cd46c9453f8ae20c6c18a8579063e0c3439187250dde0c5c29f81850e8e1a948e446258b060c7c31286568c3f0a0c05f870b026604b44c28245024604bc18a85830af20c7c38681c303a22a24565861f0cae171c30286270c4a2ac455d810f0e0a10442a087230e6217145ca470f8e2a2b3a386c123050602fc38582ad17561e9c93d84048b8f160c18f85c70cb51c2e09687510e9e2b2c91d8acc8db704bc0988de28917120421a4283825e0c542bc8131050629b4392848b0db319cc33880968a2b0734539448b8af20c54097828314da1c8c392865d025a27fc16a813312ee10142c1831f14d609a4258848b0cb629a40e884130a2a1bbc36c82ab055209fc5108a370db628442d686c51b3a235c10f877703461b7e01a807c8db70c5418f92628db304bc099897703a212c4134874f0cba04b44ff857102460c34547881511b61fb43628d970b5a1a2c50887470db2018c0328a2d1886298236cc605025e06b4516853f86360c7c31791c903091456097831f0b060a0c536840514d609a4258848b0cb629a42bc83150e461c142f384d59afe35bc3208d76891704bc535874f0af20c5439187250cba04b44ff82d5026625dc0918583063e16a455c85930d8a195c46d8a6903a22a3c15582a9144228dc18b87050b1e498c2e643178ae20c3437782f9235d0a0e096812f13fe0b540998977080a160c38382af050629ac13484b1062e1c0424585a909aa07240e181d1144228b453486251bcd13563838701096209a43a6812f026625dc09689ff0ae2048c1868a8f102a236c45d87ed0d861a2c3a386050db2475c53486230c4a298451680650359122e383826909620c5c380874d025e04cc4bb85710246160c18f830d0cb629a40e88413151e0c1446d87ab09161b0c8eb868b0c0a1d1a245c8f3025e0c7c2c1865b14d21c1c122812d0af216ac52a848b0e261c5c32f851914ca22841a092110e05122e097831f0b06196c53485ab14aa04cc4bb8413096209a43a6812d13fe048c2fa88a10916159c266c1050165122e2bf812f0b061454532834106f10c5e3a6812f026625dc09689ff048a15c40918583063e0c346fd83170e86043c2a2848b0b52196c53481d10c8236da245c12d025e27fc2a2874d026625dc091848b14d207442098a8f103e236c38786c4891704b409789ff0a8a1d3409989770246160c18f86570c0a1cc447d88ff120248b454786c503861c3c516887f0c4e101c53043178e9a04bc0998977048a04b409185830d160c5c2d486c3119e236c47a8a8f0392070c0e88a21145a29a46f386250c0a1cb408743178d1609146fd874d025e04cc4bb857f025a048c2c18579063e196c6f78a690c8207442d585ad0bea17dc5478a5514222284510890111b61cb436091bd156a043c32e8a65146e2c6c1a0847303fa1a9c22042838e0e0a0c3808245025e04b44ff83039996040467a42838e0e15c418682830e8e1d0c2f38702850704b409789ff080a1a7c51e809919a509162b8812f061a1b5c1818743048a1a7c34e8283062e101424580bf14ce28f404f8cd2891704b454c8ac5013a334a18bc12d026215e418a86d70e4604cc091812f0b060c7c55389a71826292c4ee8c0d17b61d3428e82bb013e129429f825b05b633943848ced0d8e196c60781d10826207a141c6d70ae20c343a1868b0e8a15e418a8723025a048c09884cd09b6135414182ff06421d3436d80c1062e2bac55284a5103a21ac24546db825a04bc4f98a391492026412d84a5091621bc93380b2850704b409786da848b0c0c2bc83150dae1c8c096812f048a0a0c36dc0c901861b7c50242838dae15c418687430d161d14099812f0c920a0c36d8317018225b42098407149a188c52246db85fe12c41348579062a1b5c39183210e9a13542668133024604bc2c1831f06a221fc2d488d90cb61b04385881f0b9203044b681d114991726099812d12fa074455442838af20c5436b872306420bfc2b8830d0e8a18143a1868b0b920a0a324c12d025e2aac0608a4e864304b409783208b9304cc097831701820b7c4b68a29082618945264317826604b44be8413080e2aa43118aa085ff04b40978131137a03044e4428385fa0bec17f84d5099a04b4091812f0b060c7c258835110fe16a446c88b90cb61b0438486491552030452642458dae15c418683030e8a18143a1868b0af20c543918133025a048c2c1831f0262091432d86db05062a9c4d38c1313ba3044607874d057609a425881d108260c5c9338a8f020602ca141c133025a048c1418289080a02fc5668acf130a172456546db8266048c0978131149629b45358977138629a414182890b931d3413484b103a2104c547831791b622ec36087090c91091636b8571061a0c0c3a1868b0e8a15e418a8723025a04bc2d4831705160a0c14485c9048a29ac05f8acc848b10143458133024604bc3a7826909621b0c46788d711b6) (ReplayFast.packedGroup 6 0x1b4419085a90b461ee42fa85f7153e1ef405f8aa30132042e096812f13e60aec08580351925042e18a85830af20c7c0d183d50b2e052c1a085ce817f04b409789f3062a0c7c3328821152200d40d1813b029629d41328174816b04b409789f3062a15e46fa8aad0e4a19cc04cca9104c249ea03dc0b3025e0c542bc8131017e1c9403d86d90c9101ee09780b3018202645268539025a01ec087874b0af20c5405f87250cba1c8c38285eb05fe09a4258858f0b1a042c05a84d482171ad4099812f12da293420981230b0615e42d485cb0d8a236443f850d0a16290c8a38a46817f01ec1228701060502d6099812f016603044b68099149a104c0e8812d00f6043c3a580b50a720bfc122857f0636048c18a85790c0a1cc447e88ff0d12192c2d481070e460c84287887f0962192405f86d4820f179c38240bf8cba23e493988ff024604bc287871510fe0ad42558a310cee291a04cc12d025e01ec087874b016a04cc05980c10a720bfc1228583063e04c432b865b0c0a16a4073873106421c0447d88ff1202143c6fd922d0132192491d85c3004d0266099812f12da048c13484b10d8a21fc3888407151e29140e18627145101ee05a8133025e02cc060896d0a7209142bf831b0246160c18f807b149a195c32d86250c42188c30d80e71452291408383210386018c2038cb919961d3439a8ab9198e1b4466186490d721aec346407b825e02cc06082ff048a15fc2b8831b061a02fc085807b0c92187c51c809919ea1cd429f407b826604bc060896d1452018c20981d10ea214e417f8123096201ec097857f062a160c2bc850f0a1613245288a470e4a039c6598cb10b5611941bc8a40821702cc060812f017e28a405a813312da14e417f8571062a15e418687470e8a042c345864909620a0c2878a510e4a1bbc32e81071b2e1a8c35288cf149228e45b7809f1b4d02fe05a80b3018215c4097831f061a02fc3a387450d16042c32482830a1e294437781b9020d0a0e05982ff096209a4099812f018225b420981d10ea202d429c8123062a15e418f8351103e21fc2d688d914161b0432e87250642495415a92631461042e2b8830d0e8e04cc09780c112da104c0e887510a720bfc18d8123062a15e418f861f0b8a28e4524809904b633942528ce90c82338c363872519da371419040bf826604bc060896d08261d4429c82ff024618ac3178631148a019408380bf0c92187c2e28a3914920264252878e817f12c405f4107825e0c542bc850f0a1629445238103916a1c9205fc133025e25b420981d10ea2048c03dc5670efa01ea05ac133025e02cc060896d05fe04b417e82e3020e040c16f82db021e28a451c86250c3e29343248413093902ce096812f017e2a9c0598c0f016a0b8c16f810f0c4a2e0205ac12f017e292c0968aa70b060c7c0598c0f0cae196c07383f905761474302813113ba02d460884b104d20a0c09989a7048a048c085810f0a8a1cc447f890110fe2a3c20381c3180a189c5c0410b8b060c7c32b8133134e04b455381230c4a188c5c08c050386150c203881e820b15144a240e991a21b12073c3150af21c8c55c8724816704c405f89dd016a30442588269050604bc5258133134e04b4553812303a2104c07480b301ce2fe2074c13113ba04cc4d3812d154e041c081849c8167041420981d1103e0c1407487750f561c6408080b2820b07440858105187d02d614180bf026227740978a4b0266269c0968aa7048a15fc18d8123062a15e428a80b504ca096c1308af717b62edc91d861f181e043c209854505a21c94368881307f21a2c5fe851d095e26ca168c13113ba04bc525812d154e048c32e86770ce6302c1fc851709562e9a141c0bf025a2a9c122812f062a160c2bc831f0ea21d2c3a68c6f181e043c1fc86ef0cae196c3108a78816b02fc2af8515050604c44ee812f149604cc4d3812d154e09142bf831b02460c542bc831f060a48d45d587750f56101493987df17fa133457b80b518160b4439286d507f216a42e1851d0f7205d4607813b082617dc03e8b47006a068a266c0bf0abe14541418133134e091491d84cd0826303a2afc12d154e04bc17182db021e187c5ed4515825e02fc525812d154e0c542bc82b305762edc38683f8899b04c44ee812f149604b4553857f02460c1491a87ab24e610145fe881305a2302c28b84ab099a207a202c7ab095e49ea168c65d0ce20fe428e8714850704cc4d381cd03a22bdc91d8c0e817f0914099812d024604bc2028283017e0ab44c285150ab6158c2af84ab094a12bc2588ac3158a2ac456682d10b8a043c34f870b151e07340e88a770b8e2b2a385c57f025a09941308a77152619dc409469f8afe0c6c096890111e61cbc34586d10cba19c438745c58afe15c418d830d0d3a14fe36991af0da10b46096812f05a20b5c54c861f021d14560968283017e04cc4c282ad080a048c097853f14ee073413285c5021e1a7c5658751082614541688a990c3e2b342d68bf904ca0734096812f062a0c7c01a803f0f7a49ec0d187a902761f843b3451584ca145234fc133025a26140918583063e195c311862515762a24203895105a6319c90b45c5880a0994099812d017e261415681230e960b5c28a453f825a0a0c05f8133130a10141228123025e0c542bc870b0a7e0bec12d826904c2))))) (q (q (q (ReplayFast.packedGroup 6 0x143c2858a0513f61c8c39286ef1169040e059807b0192030c07480e7017e04bc099812d12ca026450084130ea209142bf831b02460c542bc831f0b52040c34587350e4637ec502850f055e17dc40d881d0f7a49cc91687150cba1b5450185ad156a27a44f7814b0309040e2d4810b025e04b409889b70afe15c418d83150af20c343a186d30bce280c13481b30a1e142c502810313f506ce074812f026604b44b284130ea204c44db81230371042e0978133025a259420981d1026226dc485857f063616842d2862f0c5a1b4c4f689f91406019c6638ca91966326c2d585ad05721272073c12d025e02cc03d80c9018602645008131136e15c418680e70b1e042c0d987470d460be435289fd13e202746748ce50c8233820d9c10b0cba039c2c780bf025e02cc03d80c9026604b406189650132280420981d10ea204c44db890b048a308409183150af2043c38282d70e46281428782af0e2a23c4479887f151e350c6e384a5095e099412d87728217039c2c780bf025e02cc03d80c9026604b406189650132280420981d10ea204c44db82450afe0c6c18a85790e4a042c5028703021e143c1578dfb1c020b5c32081b31bde12c42d186d11405039e05f812f016601ec0648133025a030c4b280991402104c0e88751026226dc12283150b0615e40738725140a143c157810b021e1c0416b8dfb1c0217d4304864113ee27e46f781b3095612bc25889fb13ea280c1a085c1079e0e742c841b3825a04c409789b70afe048c3bd881f11ea096c134872f13e2280c3458d32821704bc059807b019204b40618579062a1c9450282af0a1e02fc09989650132280420981d10ea209142b881230b060c343a280e90e06206c43b85eb24e61ddc38b85f513ee1b7c1e940e9825e04b409889b7094a12c44fe85c51405039e05f812f016601ec0648133025a030c4b280991402104c0e88751026226dc12281230cba039c502850f055e1c54478887f0956129425889fb13fa280c33b85c513de043c130856481cf197405f812f016601ec0648133025a030c4b280991402104c3a88131136e048c07386730cfa280c4fd82690962142c40e922d0d8a16a426a40e7817e04bc059807b019204cc09680c312ca026450081d10ea204c44db824502460c7c18689ef05520984073810f05ae2a3c48087310c1606dc4f640e7825e15e418a872302621bbc45a8096817f02cc03d80c9025e04b406181310ae20c542bc830d0a6614dc29a89fd021e27e405f87470e8a1a8c08585eb0b221c0c39286790cf6025a05fc12f016601ec06180c9025a14d44fc8537021e0c542bc862d017e0abc1548a0513de1c9433d8934817f01ec05980c9018604b40978537021e14d44fc863113da0b4c09889b70a6627f42e28a0304d2156c0998965013228040e88751024629ca04cc0b300f6030c064812d025e160c18f8657013214dc29a810f0c4627e204cc0b300f6032406180e9013204b40978583063e195c32d80e7140a143c3a681330262048c2b39267017e06cc501923b004d06ce0968131025e06cc4db40bf81d204b40978131136e02fc50181b384d249ea074c12d026204bc4db84af096227d405f8a02813301ec09680b30192030c0978583063e195c32d80e7140a0abc3a686050266259409889b7048a048c2ae8407082227e44fa81b30c4e02fc08789ed14060b5c0e182691b6d01ee0598245026604b4091812f062a160c2bc831f05fe01ec4f9897d05060264324826901d21574209840708222aa45508a9d0cae06cc31385bb0c0a043c541832105c2070c15d8db681d302cc17f80990c9212c4091812d025e01ec4f98511050603a40878537054106e60dc856681d30a0c05982ff01321924258812d025e01ec4f98511024603a4150c56704d206e6933927a81d302cc04c8649025a04bc03d89f30a220bfc12283150af20c7c29984d30a6a2a9455081b3155203a40dc86290c5a0a843918dfb1bde0c842fb85ad0f7a164453a814d03350a8639a857f0ae20c542bc84930e06040c21f41b9896204b42b883150af20c343a387450d161a8c08585eb0e061644392865d0cf2365c4328aa2821715c42c183f281d301ec09680b30a6a2a840d98571062a160c2bc830d01d21d1c3a291610bd60be4392870281d316a403d812d155202cc17f80990c9212c4134812f13e61444099897d048a18142d080e70f220c8445c88b10576158493980e90f72197c33085f50bee2a8c5488a9f02161ef20d9c583063e188c32b4099850604b403d80b3025e06e40d980990a6614dc55285c5021d0a0e096807b048a04bc18a85830af20c7c3a8874b0e9a31bc554810f155a196c18b8724836704b403d812f13e602cc17f857f063612ac25284af15462a9454e85c5021e02fc2e4828303661b4c36a91a50d4219c45488a9506420ad413082dd113506ce05f85c9025a2aa40dc813312fa0c7c18685a900fa1dd445c864b0c0a182c0d98a82850704b4099897d025e27cc2c18579006a01041508a9e817f160c18f80be837304b4099897d0b060c7c209841115522a7405fc5c30cb50266059812d025e01ec4f9851105fe048c43f881b0ace23c43f191d924ce0264554923b14ea02d6132927a813302cc096812f00f627cc288813312fa0bfc122857f06360c542bc863f03a202d432e87250daa) (ReplayFast.packedGroup 6 0xd5a082c2410d361c9c3448678815302a423a84890bb639ac61b8e748153176c008858d0c4e1f6446580a9020a20948a8835907ae0ea473584fb1ce904162ed9257075639ac2498e74815318142c6858b048231c434c869b02c2069417086b90d761c9c0b381ad0c7a1fc43f783d70f5623f4088927b020a20d43cf80a887d7004409a83270b1a16242af8627075611d424483a507de16341d383a50a9239ac648843d09c60faa23cc58d198e3c1c77d84790bb61e447894479998e004409a83270b1a16242af8627075611d41d383a5087a138c27783ef07d7117419240bd817a1d4c23f83eb08f23bb40088135064e10c41c1885922ca495a23cc72f1d650fae23f8135064e46142c4855f234220dc21784791b720d64286835d06fa14d41f58cad1956215a3a9cef30e5e3c1a05ec58d1d7e11fc05e83ab24ae2094414915123420d643a9842e817b0e9c1d284c507ae02f23c9cea91d46326c2c6872f1d3a1e4c74f87a70bb61e4475547a78e5e3a7409a83270b1a16242af883707560e941eb81111cc11e4e3978e9d002211fc315430386c20c0a3c8c4fb09261e3e5bf83a88c4f163441b882b0c4d02160428eb08efb12f421e47758d6a2d62347c011026a0c9c2af868f13c11dce8fc84308ecf3bc43978f048e273b6c21e87131ccd1d7691080a68ea313640199172870b0e148d8456f840e15ba3a6ccd7072d1c6601989c48d4f05ac103814683032ebc19e40859d7a0cbc2cf80850e32060474a87471d663ae409a83270bba4614447858922ea1dc441b86a71d5a081c2b78e628d4f110c2c6858b03f208b489c81a51d6a10f423a86a71c120d623a3ceb31d721cbe2ee83af0abd1c4e04984750476081c2f9c0ad11b917be34e85ef0be30cfc41688290f9e22442f881488bdf17cc2f781490e2619b234ec011026a0c9c8c2888f0abe22443e7866d0bf605220c0c3270b1a162c7428e8b192a3a3474781370bba0ebc2c4882b0e5a352c19c800106b645ec2b184c507ae34a421f844108ba1244192864f0c6618dc3a0869d036206042e9472d875e110c21f8095098a03cc8bd80331ced1cae287888e8e333af42268717026a3acc3778eb88e2f3a147458e8f026e1bba1c1c383070e189238ac0110be617bc0a48dfd0e2722443e54711845a11d48f146ef864e17741d7858910560cfc19c80010ac60d3c632469f86c247b2346c68d0bc6176c776468d9dea1774784409789ae178c4f040859d621bbc042869f012e3af2311c16b06c2279204bce8719fe0cbc193858d0b3e19e42c488371d5a081c3118443012e3ad421e84750922123c1ac83d7074a1e4c1e183248c470044193858d0d1a188c1d24097826204bc04b470f8d92174a386c58d0b1618cc2df86ac8e1711d411686b50d61188e1eb858b230a223c2c488910f9e20dc335814706b20d5435a816508ea0d6c35586230ba51bbe3778eb08e031c244488dfc8ddf021437786770e6a19f42628e8700223ab431591b108ea218c8f187ff045a44d41038ebc8ddf021433b8cff1d0e19e4324467d8b1a19f41d346df8516136c43846d987920c92352c4810c55192e14584db237107560ea8056810b192c74a8327010a110c0fd869f04fa19e409b918511c61a8e7608ebd1d6a3ae421f8709128502160fc81fb04923a1c042869f8e6a1a2475a40858b1a1a341d38085054613f475a408586260afc16080848d1b0eac33c855e810b16341d383a5010a017a344c4fb092619f61e48be48c97192c75846799d82176c75c464b8c9619de2268ebc8c973a1c008862b0902398a324c58d0c9118ae2c6862a8c9327842af8647898a0eac1d3463189020044317c44d0c5710c442d885922a24594313c33f0baa0d62312c85f2361188601889ca8c3f04e44a645f58bb2278a2e4c1391739171e1968c468b8b0c9c3ae45c3827249722e0c0311b5916ee09a917e8b0304944d945658bb224fa2b1c5dd11650d9e09483668ac304e48b1455f802216022aec59b1719156e62c83a48a8b00c461d402380f6008a29fc4af11511456094889e8a1f0ca48af44d584da36aa266c5e723dd04461948110850719cc14140e78b46039a05fc5a3017d12ae28e8df4894b166466040378bce00da24ec0331699124e2f587d283730bac0dc4405897a469217bc2f71b1d0fe613d89e687e712dc577439d85d632221a8c59d06910c862988840862f2bc42dc4303889a0bfe6dc847f18310bf6294872285c70d843a442db87ce06ac5f442d186160c6412542b98a260ef2157c48906ad0a8645387d485070b2413b87210ae61b5212dc5230e4109160e981b0838b0714325408588360214401805c83a3163c2c583c10692105c1d241b98df206de2a587448367462c0b0418590fa19b2087c99100822882085c5a118b5041e394869a81bf08840fd407b825a04bc06f807b19f5040e323807c81d305fc0ab40e78b261b1c2e540bf8b261b1c2e640b38bb637e204cc47f24b101ee2bf831b026604b4091812f062a15e40988245016601ec06480c3136e259404c8a010ea2074420980bf01ce1814074810f020e0b5c3918731140a23e447e88f50a1e0abc93986890ef61c5432584b10cba16a436a8a0281d3039c30280bf025e02cc03d80c9026604b4061896501322804209875102460c542bc80e90216040c3c888b910fe)) (q (ReplayFast.packedGroup 6 0x18042d791c484cf099c300487190b621c49108945818a02aa4a1d13d086924fe2268fe8926f11ac48549358516176c2dd48e58ffe2392485c371068d1c3639a870c90431204194882091ff1134312c4d900661892479c48109b246d2478c361234e0b8a477c5d9216523a630b82a124a522a626d85df13c1217e84c88598bb2426a413c58d0b161cd46348036903312041ac481386b60d1a24bc481092e356a3b3c3a9074a13141d58c1c8e2f217c6ad47159b66209a217c4d90fe2218c21746efa50a1b0a36dc3612302459443d91c505c617e42db46c389020d5a352c5690ae61252351c0331cf51a7607980908d1b07740f1805a8a330b140cd42c784560b1c048428984ee1b520f5c5e11919034e07280d2838f0e942a48506810b02140f585191d623af474a81c70511192615181fc85130a24227ceb30bba3ae2144c4431d0e0a248c48137087e131421e8475064e162441b835706623acc73d803316310a260088451089e04dc221843d08ea07fc19783270d1a22148c285892302238c41b8149028e0d641ab816702d20d7475c81870d1a10fc2628429051203cc5bd84e700ae10841e746278e121baa2bec1490c06099e44687c8838f3ac4743832f0b3e3af4221843f09f6113c228867903fe10f421f84c509fa13ec2d48267002204d423a8429064e22148c285892302238c41b8149028e0d641ab81c702d20d7475c8289831a328c64f86a31cf63b041448709103e15043724267802204d41938c99193a3a8c73c8eab0bb61c244429185230221f44718149028e19a4375818d0312099c14488188a333ac404285191d0e07fc3b385ef1d7114660f5808503fe3a1c3248ebd010a07fc197859f0b5216342f78cb9197632dc3c88e6f0cf2004409a83270abe22142c4918122ca21f43138147067a19ac336848908f6121c0b4835d0d8614642be45ef802217ba324c58d19363a9c751879111523aaa0f5c81303d518ae2c586ee83d702140f5871710b21d9c0ff85f11d7107ae0428e8703d63ad22f8c0110d3a1c542f841eb802207fc75886a51ce604d432481eb0db618aa0f5c01103d617c246ecdf711b7466421848599dee1cbc77447179d1a1c5c744462b802210c442c916524ae07ac3158ede91af0c9c56848d181f60172467c83906ad1b661e186d89173178475d48b5875234e45b448b38e6a1bf2458c54d023522a62ed869c85970164165805a913f0f74776489b85e604823e5c46301f602523dec131025e023a3d4c48f06491e9e0a388e90f951d9617a87448e8f148c38e472d8e4e1ab2377c7350d5917ee26c83968867162c35886ad0972154424a41eb8b1a0eac1d384c5236207ac42c85fb08651b6e76f84811cdd1a3e42b8472883709e436a42098e6a19f2042c0850412106c34786db0dde1c4e44f8eba8ddf004409a8443064e1bbc44788c10e263b643f88e7c8e270c9c09a8589106e10f423a8c8b1d651bbe22183271dde3b8421e88c10b1210fc23a8e81106e2134262835700660cc41cb46db8d1e106c7428e8b026e1cb4747468f8836110c193868f0db604d400886ef1de217844608e8300662c92377c13508860c9c2268ee90bc2223c4608e7f1dd2004409a83270fe11b6e749844d1d19106e74388131d2a106c344841b026a110c19386ef1e163c448c28589119220dc21e8ee308521b6c2c6847506b20f5c1d483a509c613bc1e183251ce6123c3d38241020d1bbe221843d064e04d422186db0e8e162441b858d087e138c2778713064a0f0c37783a48e27123c3de46ef88ea106c214813508860c9c2c683d70dde0d6438946ef88ea0f5c2a783fb06b234e476f84c50ddd1d1e2c68ee1087a162421f809308ea20dc27184ef09720d6419283d70f511a3e785844d1df1082610487471d0d082634780851d0e082420d86898d1217642ef8f088d133c3c2ed8f028837163434484fb075234e42aa83fa8413004409a83270b1a08242c4855f111e20dc41583ab0f9e0cf41d383a506b613bc1eb83fb0836226c3b28ee2913716342af83ab074a0f5c0088327026a1624415833d06b6223c3e7883711361d9476f489b8b1a157c1d583a507ae0e9c2628011064e04d42c4882b067a0d6c249888f0f9e20dc34e82070dde1d961ac8475087a016c02c8187011205140b280268ddf3b9c762876504fa07ea104c011026a0c9c65f8cbd1e163b848c285890abe224441b882b0c4e0eac19e84a1069e124c20483611e1e39c47818111090e1a741dc870910fe082433388d90d851a3e0428e9511363a1c75a86ef113e1a3c75948a188fe171a377c1371dde3b843778f02913f1784759489b9d2a3a1c75a8137010a1924437cebb10d7176475c48658e6e0fea42bc51f0a4e0e9a420c3af072120a60b5878e9027204c75e48218fe2218c4694813889a3ad2404c4bd0d991fc6019800a8f1f09040b08dd110d902160428eb08cef081c6fb41058f1e0e9a054c4c5074d02167438085015219dc22181051d691f4e05680928f7b1ef424d47c189f610fa3dec4b901251ee61f787a987860e923d3c443020a3bea3c9c837235611e23a9c7ed035911e61ac83eb87ae31741d44105887a024c21f84b90a8e126a05ed1a7067902a675e87930c0a02f43a3847907d602a477b810508ea30dc33c41058022189c46581051cdd1aee19e86b9a50a) (q (ReplayFast.packedGroup 6 0xd5c19a85c69b9f08ec6e749bb83fe07a44dd48db88fe236c4454f13824a04a405047658aa21d926b7c7a30ee235ba788c1e10cad3c3e1d583d7098a0e8a784c47f0861375e1148dd69e0f175c7764efb906e46ac36183351ab53bb624083270b12171c41b8eec9df300cc26c85c296df17a48f7411796de045a54cc327001e2a62666d027199a3faa77bc6c70cfd189e2ed86269deb32247b54cc1a2ea238c0f78cc10dd52e965d2823f0dbd3bbe2ed90989ddb0cd43614ee7a142178c8494ee1a142177c84d4edb8902135c1ee91b4866f1364019832713c20cdc58c4eab87ba0fda753c4830f1d3036606876c960b13645824e93a32e39ea747d13b08613a3609b8f2c9d1717847a74e898bc241e2741c5e31ea93a060b2917694f30c9c53c41ed83fe05940f64e7f8bc242d2606c4830f4246ac6064e7d851632ca73ac6110d3532e62218cb89ce7120c11f813915fe170c3cf91750156032470141078bbe041a737c63f0c2d1dae3b591969cd708f48cb4e09805238626cec771232d09a61348d9c9b2f120c218823b1b2d0cde19b8b249c0f032c5924e01a356476a6fec033005e3ba26fdd0a30bc642ea6fcc10101a932de2268139196d37d686b85e32155335e41890cc8bf7136466b85fa896312c428a4cb3827232ca6f7c28b21991a8e01886a293ff07fc4ff868490d321a42464de3889a27826e9c5df1ea937465d6814484cf099c0a24dc786021b026e2c5510e8936ce796823f206936b60f7913505163d5411d90369b571ffc2b74c0d981a325a6a2c02f0202351457f4c47805e04046238afe8ee731c424187729b4f120c11f8139230a2e3c3cf91a1192e032421a4d9da4f6499c4804d9790b6218c8a187ff02c2377c6fb4a79801e29e26c7c2291ba535be64b8c7100d2002a6a2c79f0155041e8c288c9020d350e2f583a89a7b15d42b6841d0a0e0e8a699c48311b6380a690c0311d2933d6363868499db1b1c3554ce9875e17ea4ddc9bb02c13396178824a99c704e4666d19f1999338629683d499b700c475a4ccd8476187c6ef816099971a1c33f8277157928b609b8a2c9987179c8544cc18e0e32e265fd16d0d0932f61458ffa997717ac2c84cb983fe1a1a65bc3270c49327609a816b1939253619383bb031e2532604c23b181132ce11d8d44995b15b41e74c5d80223172474c5d911d132ae019907095df17745774c9d8ed648121c2c001105646ac1c2833e99370c2c0cd47158e2a0cfa64cc5e107c62c3264ac5e1218d317609a8c5c992717842c44c918a020e9a646c0111fd5322611d904a98df00ac7094c6d8fb2058233dc67b0dfd31a619383bb00522c52166c2cd0dfd319e226907a98cb08b4315488187c6220262ec327164931661938b14951713645454c478f6603525b6c483047e2db443642ed85da06c25d1cba30e4a0b3c02e45c98d6e120c2e44c43a43a46c2616cc2d067d30fe8cf8c189877166c2cb90c09873495c616c6472361306611d9196982317648184c0f85164282606c0c70869302e81685932065301684e8593212d23ae2ee88ea97fb13145b24bdb806613642ee916e8bf700cc2fd4bb78fe2218c57848eb875e23aa5d7c03307be27a46164ba784e21b525cec16b1a79237e24088de972b0f7c63588c691d319044744b8d89020ca45928589106e46ac40c8b69871610d25b2c7350b1a1c1437e82c30e4a0a74900857306121b543154b4d90a221da5a4cf551e9e478c7a94b1b871210d257bc9f503e12bc624088d295df1764854478786520f7c3c3407d820201d403881a700f92bae05580c903e12b9e1b2836324512b8622685c695a70d843614ad19fe6166c8644acfa17a164c8644acd86522b4c3614acb9fe2164c7fb48eb806613644758ac5889a2d22561c3290ac20f7c427925e90470ca44114abb8b3642aa551caa31f092ad62cd85991ef929260808a4895632b9c1574aab9fde166c85b4aa987ae368a4bec97d21612a9e39a8704954b0f145f24aa38b3a3ef2550cf870b3a3efa54fc16b22f2494a54ec44d1ab52a66015800a8e2f04e4194871695271b0c89e8d5a9523389c0078fe8951f12042268c190d85238609c84db0516176c47086269177176485f47e583ba196a0b9cae102e61f9445d4a898776336a541c44d187129e6015876c94ef052453ad02f031e38a2539c56f14db462c4e84a6b8f0a01c2534c6b7091208fc5744a67a3ea0d5252ac489047e2e42527c32907ce06ac3c34a4d87ae2e42524c4890155291e05680a094831f6489c4a3d8bb22c9251cc5010751208e4118cda94632eb40a34a2d805e2c92514cfaf0bb63e9a513c3ab08aa0d52505c361107220b41aa85d505c528062ed8b6493bb00bc40c810113b927fe35a85b893f70ca48f849f988fe08f43c9816092a3254484447938f261f624e8c16b13a127b611d89ec93eb31b43fb49f180de44e24f6c0ab0f3e488441a885b08f127a619491628f4b21cc3d2417b82f634824f3c3d7103127961d38361245d278e3848dfc93bb47cc03849d184760582377c6ef0e91272e9289256939307fc0a349c59072218c23c49c3847a23da4dec58d0b1631ea4dac22d0155250e24089430d8526ce0b58ccc932341dc2ec90788be3113410385f0930b11342af497d8b2a42124a8c5d9211525362c4914d110a20ac44691810e92) (ReplayFast.packedGroup 6 0x456988350f3e20cc8f4882f10f611141b083a907ae3a54240810113ba01d405181c30a2a2fe420985b283db02c413482132059032e5628ad0818b056c0f6815681631d7481380cb0bd602ec0f38429064e3ac484c80c50932094484f84831b4e02c442c811b11620fc41d440c5818a0044193909902721f8c2c585a510b233323f1c0cb04d20314000800f00220c9c7588feb1c66426408085eb0176079c65d91c9213a11343f1827d10e221643dc873516ca209c37f84e907362e8a438c13913c2223c26287710412306484d47e38176079c8e38c4317fa2162065d027019642823eec2bf05391d7609c916e8e6307fc0f487308c4b00bc75840c5a04e03141938625213d1cc652380928e1705ac6e840c5a04e1c2c06282690176079c09c83271fd6166c84e80cb089a42847038b65098a46c443191631d611c2e81380c5064e3fac06590a1099a217c67146e99812377c56f40cb84760c9c5009098818b409c134832704761ba484b89d102d61f643e88adf0f4246ac8c080c5019602848d88147015a110c0ff80928dd308ec0f88a6d212d192e2118de684d70f5c1d042698b5209ac109864b0dd209a42cb85a9042605fc0ac81ff1b661d7489a4269802204e47f28ba513ea3dac134835f15251ba632585a904d6084c19388712069084e19382130191192e13585a90e16084c32587310b2e05fc0ac822920661ba4814464b84d61c2c09c864b1e0e0be2398c5a904261cc23aecefb0ff9192e2d4826b0e16084c2d187310b2e05fc65d815903fe192c22690328c97192c81b473180223f7a109c011090208ec77d87d90ffa44e40b081f1226a070413f825f02ea1f8c3ee87ab243e084c54e8a8f10b60d7c3ae470b84d604e41938bb7019240a4193826b0e161cc406488e5805e3a52398c5930b461c5c2218cf503fe32ec67240c9890208ec06487310196031c57b40c98476120409c8aff0b86032465947d383fe1f4a385c26b0e1612042268a9d0e2e216c431802f24421ffc472823b1d2923964a281f08e170c9c2409033027208ec6a28ebc84d709ac193870b11ca00442c985a9213e409c7f58da71b2e175c22191468c4b120c09c8c0d1ce61ff47018625019623fe910885b08692396385826b064e427c241823f0dbe428455c909f204e08fc2418139181a39d46d3472d889a3812385d09d089a09ac3858011213e409c7f585971b2d1c2e84e844d04d60c9c84f84831a6610c442d90272442189664b80c51ce509ae385826b00221894396823b1b5a3f82396c5930e5a0ebc2ee8ce90bf6212c221917519ce33d2396c5931bae403a374c8eb205d1896385909d11d64262135c6e90e160c9c39686c70b26168c0f381391df2189423a84430d561ac467a873904d6092a396c70b02720c9c47f8139064e1fc44278bdb21911ba6385872d09b232242c98cb70bc61ba422188e4996f164c6eb9010991342744758ac510c61ffc64481f105164472396c72d0e1523962c9828b11c91cb60088033064e32dc396859309b200cc73e844319ea07fc60490530516178c4724c098272302273ec1390c4932de0088cb68e5b448c73e904e8e171cb477a90928cd71134103866b08621c2c89a4c2d90c620b461651a7801e389a77ac5eb0b46329c77a512f87e24782703d09b204e426411d85d91c0d3bd689785970bd63bd261cc863105a30e2897c5eb09453bd684e844d204e3fac702c56f0ffa20ac8d58c388e5b1cb48504dad8452235e0bf923e915313148f0472d8e5a164c2d4828b09b6235c7408d888e5b0a2c26d88a90b462dbc6d686e9088623942eb85908dd31b1c14584db0b463624325885d10c607fc8e787ff228a07c4383822d0e5a1ba26d6c28b221a11346c488630ffe07c411d904691af217443191cf0ffe07c411d8ef50c4e413a454c8a911ae164c2cb9123202217c488e48a991ae22a42c9828b064e36b4226906b1c0a44ba454c8d70b2622a2740c44d180922a6193828b0bbe471c8d388a891af235c86988d70516136c6d68443089a433c47285d705f136b61458d8910c61ffc0f8823b2061235e46b90a099cb04e457f91751b59235e46b8e8091cb33d477b81ff0e0e07bc47286ea91af0c9c14585df238e110c2d181e711ae11d48d386c719ea1ac4355826b19c9469e226904e91af177c26d813911ad381e09c89e11c0e2e3a740d0a1115304e445441eb864e07aa737ce6f1d01289e41b8a26a34b11fc6bd519f906a20e48ba91998ee2377246dc47f11b53a068a8914306aa3a040af518b889a30926bdc0111af545fe11486868ebb49ec3ae5179890245e41c6838f183545e609c8ad50712170a648c5eb192128e62f58a38a2e70c9c2c48385164945be8498a8b213145861b08ad3128620bc262916513c9379611d902893eb1204193823f10e20cd477d89430d861ff441a8e0301931e7c06480aa8ddf0d843774871890208fc73987310196031c4fa8e028e63120443884348ddf1bbc32389428c1f0d846f28ad284d3125c6ad885b118a48842408d33047e0a1434d8699014e183c2a082690e61419e2ec9066a2bf110c34351478476363e4dd8feb0906363a89ec9bb1b2e3faa73ac7d91196426c73a91389377427c251909691b7236c218885b10c6450c3ff89bb1bed44ee1b0816b11ed3efe35a85d09ed70c9c2c4883708fe)))) (q (q (ReplayFast.packedGroup 6 0x49c092808b087a10fc6688475098a029491180ce839733e409481270256049408f86dd039626da36ecc9f043a345c09a8129024604ac092808d010e03ec21e843f12b2241c23a8547010201441928cd1126e35141f9c0111a9903461c38cf9045a07ec13e80d1087a10fc23a84c519a22f3464f40d1870e047c0fd822d08c611a46c180d108820fcc69b89c681a307ec13e8cf90bf204a40938125098a03443d79221193e362c66843878dba07ec8fd8b73070e1de4220843f1a52360c1f98721184e271e0938125138e02244f78a050cc2280a4e3c129024a484c4e346dd8252049410d822103e6360c42984f309fe096c6c88bdd0dba0234043843d139a27541f9865f13a51b760948127024a26dc4f98a0501161b7421e8a7f140d214e0f9843f0fd7023407045f9805e327a1dec461087d0e1e093812b024a035c06c808f039700544b24039865205ac09a801106c223c45f785f906aa02f441791510a2646040a382b110e200e40e58387110d072e20581cb077a214c3f5819291a345c419286d911a117e647885f917dd30e6196876c982b23148a1915108fe08f46288db8972b091c5ca4bfd8b2611a421f843d19ea151c3d3849a8f3744d43cd80a08a57023c049852b01f9270e23f89c2974b147c2a583248feb08ec3fa486b805e37e242bc85710d52e8e10a824703f12e5610b81f896cb07f490581fa91ff120c47f80aa95ef3e143848f8695d7199432f892e956b18f431c85a10cb52a8606d82ef03f92a26822870920812406154890094db14c407e490184be20523f9c7f31201087e10f855d83f215740fd49df887a166437149bb89821b3234fc011026a0c9c34f48b396b213348f182710b2a1b52082c58f020921ae25988b48fdb179c45946e38dc60d2a3d3cbed0d091dae01683b1072d1d66174829e8e630a7c17480dc8dd30d6481346e3869a1d6421f4613851640da2f9c3c70691170e84581ab2049104e09b80290ed50b7e0d59078842705fc6d74115826e08ec08a82df0bae17a4776821321350b7e16f81150826170c396823b026e17cc2408efb138a1f643fe87a302c244e489a8dcf014e05940d281ff0b16165c0568153032a196c31b83d71a82125a2f9c1c31f3e03cc59f909d0be63bbc8508501147208c406e83f1053204822f9c327171e33146f14413822a003c11d8e3309023bec3ec89c522721e8c2f98e0f082602aa2e1c23b022a170c109c1370426120477682db10d5084e193813704263ac22e1c23b21363aec24089c50f461dc42f980ab2272104e221806f092d0b7e08a8011001e08ec0e182df090227143d187ff014e44d405681ff1c4e09a47bc42df991a04561938137022a0b7c2eb858d111e16243b8883713a22b4c6718fea85bf04548b08327026e0b7c209800b0dd2166c84e8543889a30b2209ceb105be150c0e18f9f047610a419780291c66104c84e844d185a1e8c3b887ff01e644e40b0913503e201a40b281ff0e62215c8cd44138b3647bc84f84830826365a2a1c3271d62426c11d81370427084c8cb44458452277a16fc1150476070c7f58f9f02d6274438587a70ee207fc61c844311820b56719818f2131084e8a1885f110d04561bd821305be0b5408a85d7026e12045708327111e1dc43ff861285ab1204193813711e630246598adf0b86162412f86e308890456240813b0476070c4e287a30ee21ffc05380ab02c244e489a81f104c20b540e080690fda125c2a1811502ea1f7c3e147ed889a184e61d8dce85bf0b7c109858d0bae0c9c67142df8426425c2cb82df089a365c84b859713750b7e84b8597027608ec84e913d0886363a132c4751b91084e10982650bae1204193813714da223a132c2131512120419386130c0a271411d81370f461dc43ff800b014e02ac789913902c244d413282df00d2070410181ad0fda328c40a4a89890208ec4e287a30ee21ffc05380ab1e2644e40b0913503e2099416f81c10552346c937876e8c270c9c3098481047604dc4e287a30ee2002c055913900d23aea309c481026e27143098a6d8be6110c2e34613890208ec3b885f32272110c3098496949f00c464c48e1865a23824fac4171a7927960188b9493bb0cac64949cb826e293a4a2c00f151123ce194876c8fe30cac3f845c3865a170a438c32923f916063a585808ebb1d7485347e3956a2a823c8c5eb0f211f4e2c991448f73164c77b47a58bd6330a3aec5dd19291cb62f487b8893317748ad436780523af2109d0271fd60d9c2f4872d1d62084c241875c86cf04e4193849909063ac41b3872d0ebb30144dd449982720c9c758821306cf175c61f909a842708ec1938499042600a41b3453984ea08aa222c139064e2bfc3cf800b10c608ec05885c3182a10c40558449088a14e427087a524f50d9e22183668be708ec3d187ff0a2b029c3e99134893308ec05882130827110c2094367847604e41b3441384763e7c71980f3118202440ff85f286cf30243e98c1484d303cc04742318a022aba109cc391af6272c3d187ff0812029c89a826106cd07b61ef88f28163070c0588481042607b41b08ad312863bec41a84d90ffa1e7c6f28aea8427070c0588139064e2edc0649028838702c4240813903da0d845698c631526250c547882f106a20e42eb89f5098a45943cf917515322bac118823b13ca) (q (ReplayFast.packedGroup 6 0x15c418a8579061a2a2a54cc12d025e0c541868875182d2a2e151850900f52a1e1ef835494ff0ca41958db0932b15743e641cb862a0c7c4ca40038006072a18ec003063929e60018c3894a7000c54348a180062282527c003176d07ae00181ea947b000c5704a07800645ca501c0031add27ee0018a98820f000c08349f3800630324f7c00314f11cae001872a812f000c04b433780060cda4f4c003151527860018de293bb000c6a249d58006293a4e9c003147926860018c6892a7000c4ee494d80062eba4a3c00317392506001894c925f000c5c6492b8006458a411c0031045245e00191588f0f000c3c34911800627ea486c00313d124260018acc920b000c58a48f3800623ca3a8c0030ea110be001842e8fe3000c3f848218006208238cc0030e31240e0018c628167000c059438380060e0a447c00324d9221e0018b248b83000c2e04885800627822fac0030be920160018b0c8f57000c5fb46bf80061afa2b2c0030ac9171e00185c68f33000c58c40eb800603aa376c0030dd9181e00186068eff000c4d045638006158a3afc0030ebd1d6e001875a8ec7000c3b1476d80062bfa390c003111d1b3600191848d77000c442460f800645322c4c0030b11171600188868abb000c3b6400b8006002a298c00315a911ae001877e856b000c5294257800645ea10cc3e706b108560018c4683a7000c2e2413980c203de18a831f033d0186001832f064e061c1d5812f0272018407b81d309f62cfc6bb8d930166361207bc32f01ee073403d812d025e0c541868875183e0a7207bc07b0afe15c409683150b060c3407b420d800631620e9c32f039b15fc097857902621ef4048822908e504e618a831f033504de262827d00f503de07b82a2826b11ac2378324815f0bac1514063a356356a001ccff0006018c057821d0aba04d436686d102fa48fa09ac4bd17d9018e03180af826a04dc7ef406399fe2e54610821d0aba07ec0fc82e5039a0fe436a84bd0125000e67f8c21026a04dc0578fdf043a04e40fd81f9172a0b9400190250b3a27ba001c137184204d47ef8cff043a04e40fd8b9503f20b940e6902d1d1a15748198063000611343079026839b165c3904139826e04d47ef8cff043a157481990350d6e40b491f817d027227cc129417188e2166434240af99fe04d409b80af125e08747ef40af826a04dc0ff80af1fbe157404a808f02e209bc25f8137206604d47ef8063085233fc61081fb05ca07349208153204a11cc6c08527205e38a41dd8940839b04dc09a8fdf19fe05dc9018219058640dc4e9895282e307fc09cc1f919fd02be0ff8135027204dc7ef855d206614c44a98aeb056a251c044890904c2083440387ab00c604dc057927b095e2a4c813406399fe04d409c81371fbe2754816806304ae08545d181f9206a09c4137826d03a640cc35b892f122e1aec4a982b509aa054c106808f100a013c3f08903039a05c235dc0630f32074c18889cc83a704dc09a8fdf19fe018c10a855c80c704dc09a8fdf19fe479c501825300c6280c4ea8137026a3f7c67f8799184208748ff855d011e024c160844308ce117481286d503a6110406b852b0546360437c815b0b161aaa0e9c13713aa40b40018475204e02961b086ba80c7280c74689d5026e04d47ef8cff0f3208748ff855d07f23a5403187db16ae1102031c1372066280c09a8fdf0f3233fc488920302ee02940a981d3205e273448681011f1a0a6c81b87091256018c4824911826e04d47ef8cff04320b0c14790371f1a04048178709122128161d88714940704dc09a8fdf19fe479c4f9c137026a3f7c67f82e523fd1c86390923e93df1c8492049d5826e04d47ef821319fd274e384902e939b1c7c39284e50a5210fa3bec6d3157a1df24e3c3e70c3122564488894877b1c7c69183bd0e4526ce29486fc920f00fc40b481b85860a8a13ac27503f11ebe25c84bf08791e6e25b82888f3304dc81547219846056a2aeccff18421572298c531059e1c920a6c14b029a1a1a074c59701d11b7616487208bf3206c43984e087db0d3c1f643f38b3a055a1c3c4d9019d077e0bb815683970c74636412383b24642011c02319a102960ed81df02a5008e0528d65045a3494789879f244220d43eb885b0046360c6aa8161153a356c3618d4d08860d6c66e92191a2e05ac6b64023845a3c4c91087f7004607fc11091351a8d008e11680a51aca349409180231a8d048e789879f0fae20d409b832d0246355410f9139193e345c40c86c300da0d6c57f84a507e5008e11680a51aca3c4c910885b0396008c2218d5b1aa9008e0528d65045a349478992210fee07c413e81e705a209443cc887b10ce092c17780e319f202c41458d4d1b221664252802319ea17e41ad8d751afa35b44d98d168397131421a80d189023552052c129024a08b40688d47070e072c66886dd1a2e081c6c18469087a11d4052879f0fae34944e88bfd1ad91b7611680d1070e33442fc858d0b3a35346ba83271a8e334467f822d04a23c4c3cf922117ee46143fb8d7d0bb617740f88d911aba09f439a84fb0e0917e60ac81651a4a3c4c3cf87d702c1072e11680d10396351a1c3c22d01a2351c0ff81cb99a204a4092879a81a308b41c38cf901a2086c0e585f90dba02348db843e8dbb04a40938125023e26da2fcc5f90252) (ReplayFast.packedGroup 6 0xfc5598a7d0396307c35e41a199a601840978133008e1aa421c85eb033215fc2b8849b007632a466383290912002c61b89c51961011e0d08046885f17742a241a1813a45c2023c061163210e4023844314fe066401d8cd30342370c6da8d011b62120c2174439925a33ea0d0c19919a62b3453f803b0eda46842188d66808f334c0cc857f0ae2126c023843914fe00ec46881a11a2237645278de0834306642bf85710936011c21c8cd30f7a2344566858d0b161d7437e87270af2160c03083d30b2a166453f87191a0a37346ea892d0342232c91247198332334c566803b0e32341c68585dd125d1c6601d806110261c62468cdb51a0236c463f8dbb125a136457547bd833215fc2b8849b008e10e46ab915519a629fc0cc803b159a1d7c8a8806106ae0d6c1a5475d80c20c542bc84570e49011e02380608a0b2bbc3ae419980c22c6467d8d670f7a01842bf85710a0a17ac46885a508ae0662496c02b18f1234601d8cd31afe349c6ab89cb194114162b885790a0a357c1968cd300f609f401d84d918c51ef618a830d013e322224ecbcd10310c6e1ee849c834300ec2ae8a79065236d20ccc495116504e658c8506813f2c6403040478ae215e458c8504807701840978133007600f6354809d00ad00ee0cc803d18f2307c0308b1919a615fc2b8831b026604b4097830d0262092c24a8047013e026c496803b12b9027e099812f147600ec4cf404799a604cc096812f0262027c49d803b034100f60cc803d008d0316244878e808f03140308b190afe15c424a8139026204cc0138c1f008e1ef2062c06116320c3418d8315063e3214669857f0ae2125463f848111a100f60308cd306360c5418f830d13fa00f458c8c85090231fa01ec061007a0d046004047829601842ce8cd3008e120469880c51b35011e030859d19a634b40628d98807b04cc096812f008e259401e89f6808f04cc0968047007625fa4fecc79027201842bf857113af2c6424a48d18276334c18d812d061a324c63e824b18ea08ec54b41999a32003463c4139826604b40978983007627f2030c0610332353c09c857f0ae2160c2bc88d107a90f461b081d280c306646a785790b0601841e849b98bb216224adc46904421a1a062c23b0189255e2ed8588920b01244ad41cd826604bc098895f1372010c4ab413799a61db43d981368333353c0cc800f039a241456a8c8118fa334c63a823b064e1ef40ff861f0bba321a482c133025e2e320e6c199001e04cc09781cd00b22b520e6ca7b15320664007801122ba0734639419999a60c5418f890518da00d44eb8a8b020225ec0cc81cd14f6307c54c4a8b94f624146488cfa93af29ec4828c9119f629ec48284931962334c4eb84811aad275e4828a7b0bd60e9c2628c6d005626aa4dfc4810a6124165458cc3064e44fc09781311a3e24124bdcccd12f5257e0978131137e04cc09889d7007e257a09bc101019a04dc64a4ccd826604b40978ccd13ee00fc4bf4ccd826604b4097804900862592661c3b11abd2b560088c9294f729ec6364a8b826604bc5c68c7894f729ec545803514f62b546af8d4f076245040078cc3098a29ec6af8d4f0762364c2f18035228233161cb884f001e0c9c0054cc3887e32de221820c94f7353c0078cd3025a04bc53d8c511ace037426280071aae328e24089aa99130a8c6444649845a1922634c5a30d6529ee67d8d4f001e0c9c6348cd3062a0c341518ca100f6131410a49eb890626aa4bdc133025a04bc53d89eb008225ea4d4c133025e26a45a5803f14ad32660978131137201044eb4c93983e31ca634c12d025e09f463480db183e34646a78011064e15c42bc807b0a1245740fe822d1a4e32641d285e919253266669812d025e09f463480db183e34646a78011064e07ec03d915d03fe001c26283d719f631e46508101192a1d7c48b803f14d5325608091c10ec5324e63c8ca1082635fa644c07b0ae204b4097857901b6141a619c5e3186531a618a830d053e04b409780db18d131b68ae8c7898d304cc0978c6900b231e2634c315061a0a7c6a4807b098a334c6a78d9319f60c9c007828b18c70854650404b80961e0c3b14c59801a245a628c4fd1649311e1ad8cdc9887450c2e248d5805a177446a46bd8d7a34fa4f9c32d13e529062ae8a40987f12044e2414382d6050a58ac031162930e60178a78984f0ca460b815e98430f8c2f08b04982f450c3af4c0d8b42477a603c835119221b25d7c4c513570cb45d7498f92ea263c02489aa97ef46843664bef84fa07f25f6c44324ad2f368a885c4976f00440a34061826604bc8b8806100b12ebe57f843495330c5418684fb00f62a6414e48cf8652233a5cec55d180d2e3604e805e964b04b409780dc963304bc098846701212c561ef88c722d20e4a4cac995028d2c3668f91b095ff002c43148cf8016233a575c3b504ad2b86099812f131a01244b84ad58ae204b409785790a060372566c481091237824c0c86d12c323243664899813614c235ec23b1b4103de1aa800b107102762b8858307ea0c34122831b026604b40978315063e04c46af92031aae32841ef809d1302258407b80591aee0eac2ee85450136334a04ec12d062a0c7c0988899033e0f7c099812f026201646bb83ab0bba1af42a2925f06b6211c8a1802702ca334c04e81609517))) (q (ReplayFast.packedGroup 6 0x2ac635b8489047e2ac2545c3af1515307e1b08db8980311fc9124a3f8bc228fc53547a987be00c43d4834c94db15ec9134621906e21343104a6b8062178461a48ff847e23fa160ca6b0ebd035e16080d714d92fe62068c2a9773152420a811a8da313043684baf865a1d7a28ac79f22ea14520ccc2e502b605641368198975b168c6764aff95fe10c25d2c22911812e361838313036118d62d286348a0f176c36688e30c4d0e762c6858b074a0ea46f585210c660e7439f86f90a0d2dfe2218c46965310fc21e84e3091e046a592c553161d2c66252801d01252c3639a85e7006e31ec3298dea912b1adc6f888950b712b861dd8822858f0b1c0494ad582d608f45d68bb68afb0eec0c7857c959b037417480e0957f11d48a4833c956f0c4c18c822a956717741d7882292a70f7490a8952954f0f742b14aa582d62eda54cc83710560d542ea833a952f1404648873515490b3e27e82cf08812a2e1ef86be94ff139c6944a7d88ce462253dc469231129968ca8090859f163427e82ce8d730d8435c8944949f12e4048467b8b1a07cc33d4a3b83f219d431549fd97d60f1c1eb83a706aa163468447f38a92200c1a3841707ea10f427181308dbb1104167c315087d01ee2f483a70f5a01ea12dc25b0dba0b3c04a42ad8a6e1d2c09382ad0fe5040e078803f020507860f092368c6b1cd42f386348ebb17ac3ae43ed88060fb23f9c6e11b6d06be8ee87f3035d0bd617a874293ef13742f1880493bf12d408d4261882209824ebc541080621fa1b7c36f2431273e01888049353010445b45178b7e196a288c5110a2e29642858a5c8a2f14342898a648a23145c28d8511185d0ba61748120933f149c4c7c41d0235260e261827b0da10fb629d83ec85ab0b547f544afa12e4264320909a84c312bc1308bf892ff3f6c79082411f2925ee0d58ec092cb0af4173809e92bf135c3cc495d88b2046a49dc3a5125b04b41d349058bd20f1c09c48d186522f346dc48b584821224053489988ca0a9a42ec4170235215e7ac847f1eb5214e21b868690633cc479f847f1e69205e15682b705662ca2409c13d102d1ef65e6835487030cac2e291510e560e041aa47a987561dfa3c8c13506951e2e4868ebe8ec30cac443475d89d20e9a3abd077040e43223aacf791c42063c7d343e98a6610ac24f83e910391d3623384388e3313fc930885316e51b8e06e82c1053d1b662a6855308811af689c8583a38602aa2bfc5df177115e62a8849a8ae3179c553455b89ae20122a2c83119ae1774857453f86c20ce221cc31f0879108e0af8391a3520d621a9c417084600da10fc72d09d2046a04ecfeb1fe23fcc2c6858b18b63fa404e83af1fda0eac1d283d71596087c7f78325889a125c793421f9fd63fc47f9858d0b16316c7f4809d075e3fb41d583a507ae13141938acb09f613f47fd8f790bb61c244ab86bb0d9a20dc43e88e30c4e09f465e8fe703f607fc336844306620d4c21e4007800e087a18fc0070dc504d60038134862b001c42b430d800e22d2153c00713bd04160038104846f001c5d241cd800e1e420e5c0070db1070e0038d808343001c5bf4199800e308a09cc0070ab504de003878a8267001c3b04131800e1d5a096c0070ea9046e0038324813f001c153409d9fd613142c6858b1fe2316c7f48ff3013e3fb404e800114a5027e08d8ffb098a16342c58ff118b63fa47f98593159613ec280809f1fde3de422689e1236217647438f271fbe070c42d885d1fea04047f392210f62325c06a8ff904fa1cd46ff81fa8237131408d8fed1fe23fcc2ed858d0b16316c7f48327025a16244268390825f468c226874c823713140978fef09fa3de42778ff10b261b5c3a38acb1fe61c242c6858b18b63fa41938e8702363c9c080812d156e0e6c55f412f95963fc47f985db0b1a162c62d89e11fd104b61eb8ff3159616342c585db0e121aec366889d11c617f4372863f0e4e18243198ff4813f13147f8858d0b16316c7f48acb23463fbc27e8f79005e3a1a04ec4c5013a0f7c743409d9fe60ebc2ee8acb0722211c422915122ca0cfc221844d1fde026e6d1843c80f7001c1d48d3908820fc43d44061864e011e19f803da2ca1aea01dc5e11009001e030812f026600f42bc803b0b060f4c0238c511ace001c6ab406587be497a01dcca100ca027c6418c7f000f334c240800700762ebc0964065808e15fc2b88315063e0274628812d092a13140cf807b000e00ec669897b0136019444c8138813b01842bf85710b0602741fa897b026e01944eb809b99a625ec098809b026604bc4c74131826604c44af8905039904e64af8043193104de09789a915c2010c0208a1a80f701ec003c007025901ee01d807b0016218c030812f02622c645868db4825b2c94023407b846e0182023c061008e15c418a8579061a0a8c09c807a808f33ec030812f0266011c3548439033215fc2b8849b0342072c0968137046f0cb458c8db4826f06642bf85710936011c030812f02661aa421c81a1039604b4669803b1256218c58c8db5090610c42218c00825b334c0808061025e04cc354803b0652122409b88cf13ba08dc0968133130604c44e78315063e14fc0cf8a7c8397334c0d0810100c204bc09980470d5210e40cc857f0ae2126c01d812d1b86323c194813716322b344ee89830082) (q (ReplayFast.packedGroup 6 0x19e5d98af31486241c4d140498e960b5c370873311f223d44078049141a06bc51940439602295c5dd8bff04be0b5c156404180be14440aa868b0082043c033804306fa03c44d28bb5148a01e457a40f186fa14dc3a582d70dc2477447c88f5101e01240fb81af1469012615580c30519010e71a8049008625b44b589670dc204f480c40678422019c16b82e11701019e3a5873311f2019c8ec8a4b01e2269a108c9b114c22f2c58580798086204a033c8fd0eee23d42008079035e28444c4806715c901e62008a37133a2dd4033c04900ce01e20d7c13d1a2e2402087c74b0d16043c5108b4716662b745aa812705ae15048dd8900821f1a2c29b82110d4206bc0878242835f262c5a08b3915ae2c7c03382dd02ba06ba121c53705ae1b848ee88f911f621cc40584e106fa2cb456d8b231676097c0ae81e90485084629b874b04220b5c370810f23ba23e443984e109be0df45a9842b16a108465a2898b142e2d0c24f840d102e26a2087c5370dc2030c50a8a0912d204ac473404180be14440aa868b05460a7c05d81e7087e07e411686a10422010417d8537021e287450f8a1b08560df472a410f8e96049c0878b1d165a2cc459782e10802127c92542fb94422ccc087c2b301dd0106020810f06fa0bea020ca1b0082263217dc5d705f600341f490570e16449a1f4c5d7077617fc45187cf173e40a40b5834d21e10bee80a90130bfe0cb4446860e84230844024804312e625d44bb896b12ce25c4215813d06fa404a108c74b1c6a389c10882fb146e2f445e9899d024e0adc24f853d17f10bee3a5853706fa28d45e48bc71336049c15b849f17f10846158813d01de07de508837d141d03be07787b70f7623d4906821105f6097c8ee87330a7a2c22084c05f0a2207dc350843b02122c1c52f89931789042608483e9135e38d4517837d14de204c58949af97aa2be45e74993935e2d3c483c25f027a241a1f4c99316ce2d8c5b08b5b02561034215837d1b960fa2517ca631622204e12f881283ef07dc0fc829e83ef2bb402f81f7145e2f8c5f98be702122be61be8e34945f017c5178b0715f204240f48e2e945f017c2888a2f18062d3c0f4813d1fcd28be12c8109145e05747158e2516ee07a409e8b46945f2c9c4098a2e96ef38b4712837d027a2d6a576c05f15da2f145ea8bb116ee2f3c084815d06fa38b23fdccd319ae1b4c2b985910cb6195418987fa99af0c6432d48e78e960b5c473890099a719bc28b83190d9d334629687228deb1bd46914425884a078c32d85a10cad12562b6857b092933360168798998f45446454c3198620e4a661c3c1023528ee51d84cc839307248ff4cb182d628c2654c1fd0d621abc2d281b899430cb435d4c9f835617d264cc3e7092d1276196849c9927119c21d4c8f89de15b42b483d507453226232843e990f0ca42c449318cd22244366893112aa0b241de4c838d621ab41758dc498ef16543a64c7584362fea639c45f0235318e2ce81c9843a06660cc81f88207072408148538dea214a55fc58b0d0925661848311042e0a7a458c00f13411e264dc83e719d5190e267853d08690eb62ee8643075a17f2235c4c511090b061b08abf189d04a60118d548137166469540238046318c6ae80d11aca327c014802f18ee33e4025c4fd01e6037436c8acc80473494092804b1a9a04a40088d17193e04ac04d8d5d07be01c43c4879f00462564668412982520b0464f4129813631d46ae409b80963534458832919a2026c23a81288717154c174409b8046012c6a688b1065203446b28127024a2c3c61b8cf91b22026c6a38bef08d504a6094812518e50b06194812b024a0b0204dc127024a0a2c235404b865203446b2809b18ee327c014874d024e04ac2ce8d751a2e063c006804a8137327c1c580d11aca026c6418031005e16346ae8cf9078e2bf2642c5dd13c9320e8ce8c631ab9026e1c5809b07ae31d46ae8c7fa33a0f1c419c58d0749026e1c580d11aca04ac0928c9f00e247a4419809a98eb0f7c64f438b81a2119c6b240d18252334463f81251aaa028c3cf88350d860d6c40c8c8318ea488442d87a301a235346ad843508860e2c1a58d5d0b1a2712641c12919a231fc0928d550146488442d879f106a03446a6832d0d8620641ad8d5b086a110c66e83471a2e1b34006838918ee0f1c6ae4387824e04941c34c818256049403891f306b1156e2f1855a98ff35542408cd098fb120c7478c9698f3178c1ef855a81a333446aa80d11a2e04a4092848101461e7c910883510b62b4c54e8d6d1b5a360a63ac32d025204942408c738ebe488405140d1825204940118d550902028c910885b153a360c0688d251aba04546a38c6d844207e2068c011065a04a40928c630ebe488406880a298c700c464f4c51889a025a4dbc361121122c60948125000200440078d1718ee33446aa8d251162359408a84811a8e028c00392211b06216c54e48b19aaa327c6688023025604944ac879d23d201c41eb83e7116235f24acc129024a028411d91e71a8d22c62f48129024e04ac09291e1162e0e9445884ef039602e44ac8051136d311e408819e885b11fc57483592456198c2164c358bce00dc31e81d705d930be0808c2b90da02ac3d188cc9847193c31a443387f210ca4b2c2e505de036a179c96505e6036a3dec3610f79) (ReplayFast.packedGroup 6 0x7f40fc82b705121ab2510c1fd057a07e250fc18f1c6d287685d8709216d286e85985db217503065568a510182304a4b3c4ef12cd0bd617a8c7a8e87424490d8f9c85eb0bd43a18637061637aa50cc327007a0cea0e9c00f03a5285650a802f11ca3ab475a8a17822a398a50acf9b1e2a3e8c08a8f8c94233d4483d81152065283e70786e11d0d1c6e91e819f03ba18da340c71b0d0128363618c551ab519ee48689c485e3163414b81fd03f60bc433d8dfe941311fc46349d7805e38324e6c0330062382a138c46904e126e613681528f37162c0fe81f90df21e6c35649b1848212246038c4e83c71f3c3b8816b03c62a320fbc3270d761c848c0877103ed26be2f18720935b11348d246f5906e20ac37a8356935316344d386fc8a270cac018855c857320b441c836106aa0d5c171837f101614ec20082b90a26127c5a646f588ea4524405461b80620f7c07b42af855e09045c38a4884e310fc2c981fb0dea09c211bc5e31c6906de21e84410b46164c17c8bad036e1b1c22d861b046e0dd42e549a7939a0b245fd42918ae21fb414889cc9083088442049a588fe321c8d589629347086c8fd499f859e2dba4cec3df07ed266e23f89c4933306ac60c91eb0645264e08088ab890202aa093cb8d247904960928127019d1df621583928d431dc43e781f68d07493c0b04271887a07e434182710d421df2454c5dd075e162441583388d7b20b424c44b987960d1a13ac4b90875014e02988aa80db0f5c454406b84de09d2034c32900d21af40558b910f3e01b43b64069865201a441c835900de01ac52040698ee2143c0349138931b163469d498b8b321654413857b1165258635b89610d2d19d639a91e3099a19d4356498987ba04424c3c10118f925de2f5845692d3120c617466187e2046a32fc65f0cc22d743328b6a8cc3198c3308b5e8cbf2cdc59a865f165d1b061e683468c8b00ac4b443018b7216dc3a786c10c8a0c024bac32d212925ce1e38c90836708f40d948ff820223fa4b8c5dd160925be9299143175d25b64528616836706cc62b496b865617743904969831e3162399c4d70e65170e2e18eae92cf138c08d495f875e352c19d844306b60fa20dbc6c7175a1ac417881b683a70eec01481d2910300c40d58880929f00bc75a431791060c5a37dc6510df524fe29087950a11241e7108e2f0516390a47ec2e503f123ee2a783f4833306640fd48f9844a219a47ac3610a7e452c1ab46758cea1e6a12dc52304b50bce18582f281ef0ca407b489f805e32523d3c46d0f4d172619685c885f7178417d4405865210123c4c3290f1121de2d28b0c90e700c4545426d84da094a2bec00f0af921a61f18a3e90af178c4af48518e96275a064c329019112ae2f18c5285770aec255438780660e1a420c471163120c62ee8840904b0ca44dc421f89ea087a40bc2951541204e61d8aca901f13f48e9480b80220cf20b8c22102e120262c98cf48deb0b0c37a48078a422ee23fdc4bb133d03460688d6487070cac1c1472b86521caa3a8c32b0ea11f5636385930cfe0b2467a47bb8d62154435647b7833a0764697477b8902240a352c32d15fd154e7da823b1f21125635986ad0d4a12542a984b702351dde210834b079d1cce5fb84348dc3063c75c4673913e3c0a338c54f0aa218ca337c4190c7919660c790c68cab12cc527464d9dfe3a447528f0b1ce220a4786461d929e051228ec473058d144629d8510895712ac28e864c8b7b010c7a7456590621594828848120c9159624184892091150611e824110ad14de7cf847f1f45145e09b8440853b0b9c5c6829c8a2312841a7840309c321a43bd44c38b7a164221dc5210a8e046a206c4c106f1101e73c8e971cc202c474c440587ce177c5e6835887d31ee45c580e687a3335464343bf801e0f421bec3731b3e235c0bf8cae85f70f746358c8a85bb07e4220843d19521acc2d18404856f1cd405742b38a8e126c2b9850881eb03d414780da856317ac27d83a0855b107c6f342838c820d6c5d489150ac909ee19383611046289c2c44243813e070c0bb8152825f0ebc0974211845202520b9c5af02e501e62b685e900f1083e41687cf104a450c0fbc16103c7493c5db41e1805a075e1d8877e837b1b1c2d18bad0d621ce412541af81e6015a0aac48904820b6a095c3e7240a06ac3ea88a70c2d043e194888681e31e048b2804d067e03945f8407987e231ea01fc079007d03be1578837190d01e603c80f101de03b6076809282131d2c6db40f18ce22022077c2770ce61b3a076c4c304f61b4a03cc5a50ca9019e28984a710ee21441df40498562207a021c1ab1cc501067f7893f1fed00fe0208313063200fc36a85730e4900fe01f87fb0cde133432a4041807e1fec28b84cd0cb100fe01f865b06261c7a01fc2830ff61a2c383863f0cba19bc338865b03c2164418581bd062607740eb81e319a2055432a83211a46181430d8b6f0c3a04243a58041007e2c845958a1915b22d2c17081270566097c922403f8e96144434580490a6e010c151829f0176079c0fc86a1007e28ac52c896f14ae296c170812b00f100fe09382b701da019c4c3803f01dd03b63a58b71177e2ef44cc8bbb05c201e624f84072495019e15b825f027a083c07688068087010c03340498a2229745e08b03120e26b2021c0490085)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8341c78c1c8c3f3e347d08a310c3e21841718f9c90c33df47c18f7f08fe218230fc00514623e847bc895d11ba3eec7de8fb108fe177411e861f0b8a1b342bb814122a246843958b6906b123764ff88dc92bb3de47ce8c6d12b928de2ee8fa691bb3e7c23f8fab1f36113410388dc85c700447d38fa515663e7a107c16b041e0b8a518cf9d09333e8424c8f7893ff2ae47cf8fa71f52277e1ee86a30ac512660088f9f1f463e9c2ee8c8710562134351849893933ed433b8fd2937717742bb498f848215da4c2c16b0aed25d62ee83af130925760fc81ff1f4e3eac2f7c44d0bdd255622185151069252e23f8a369293001439086bb0b561f3c43d844313fe2eda49fc79706e6168c15685ce804b08a4252802524851fd635a87f4927b001405987090756317c336493998c647fa499c481047623da498c3730949249e24085c6924b31046dc49238b3a467c2ce88db16fe36e2490c9c903f11f4e1f381ab084515de002857685fb202417e87d2923f110c1108808808f00141dd80468def110421e81fd05ba152c0dc8735232506de0db82f90dee2eb248ec0050c3d24668a889189237001464385c5106e24668a18357231e058248ac651013d244e1ba864f0ba515e660685791351242e1108bfc91fb08b46364895800a305c8cb4861920617747c2483388b6161a3f1c3e30ac51f2600285dd0d991d961b88a5c88733df423a8765039a10fc21c8e771f0213146428aa28ecb00147be8d9f08ea3e2c3b2848f09221d34551843f12ae20dc1ab835b068e10ec1e58a51127d1d967be874d000a3e2c7c48f831efa11d42cc87e315462bdc6b586b70bb624c44c081ff045a08f40fc8f7a897b169439a8b59097a0a9a3a3c3a71a7233820c0c16106c20602391c8fd03f50dde36483770b951a9623f84430d490fb625083ec8dc7178c26b8ccc8d57151c4ef46619dde42822d8c6e301c514ee0028978891b08ec1c843ed8a760d3c1f68861091916be3a782070406371a1c8c39102c116b67318f4507be3d1a2d5c005248d14a60ff80f0886f41dc6f78fa6865331b47fb43278e3a1d1c2d74005800a295a153c6ab174e1aca002c975064e0ca484085ab000a358c002852916f20ca42d58c7f05aa06741d18437237e4934687834704b62ea415345ab800a290c19681308b0f2ca4277843e8a53119c52143a18bd20e841f7866085fb0b0c17e44e3851607ba098d1bf08ce04c41a344939d6606ac8144437800a124a196c4e31a510cae22c890a863f17a41d283a707de259a18ac8291de10bd6293895c85930b24369831104ee3472164cabf059219fa002c32b14be0014521409b813641ba164c2c90e45099e162819e800b00144ba8b0f078a0f041e38c9308ce259c3d78a64800b290c1e0832d0652425400283430e99026e6078f9e800b0014196832923c9001690c800506560cb419491070696166421f8529091e10ea002c3c7078a001421f84fd04ea2992002d219078a0f1c66e83ab000a10ec186858d0695001604d832d065212dc88a900d065a0ca400285871c92444c0c785ab0c7e1f94133891d0b62248a04dc09b148625d417a854f062a106c18f839b087d0c7e521897505ea153c18a841b01360c7c25a813112ce34a220dc4b318e50c7e1a38a42862b0bd45218417082a0d1c52182f5082a105c04d8975086e0c542c6834885eb296404d8a4312ea106c2bd856b096a12cc21f831f0b321d1c2c688010b2a162c66e848f06520e9417a8f11033a0b54153c925123e248415385ac863f25d4521841b09660c7a20dc9751486106c304c58d0e99106e04d8a4308360f0421d83a88b5b448488d8709223d14b62c5874c8837290c4ba874d1066026a153ca590c12183449387651235068e0ec8b968137292c04d8a4502ca29641958329221e068c6cf91090a5a0a9c886852906b6009420d88950642376a296c32b0652442c52c91110e0e1c2488685991995106e1958329221a443c1b989bb0b59068e2338a4481372914233832b0652026c5228e4722162964888848f1b3e2264886841b0e121d342ce843f20161d1c0c789551292249433181d903460b14499409b81360cac1948a4514b21244247832721d2119c19583292216444419390e9122644343848165000a161c6cf841b0a5a162c2ce843f201613143a3894912aa198c0a387c9239e1b9439386ad045a28c4823452d8a5a29741a549138b321194687852d131e0d2a04dc09b149516b62d691088b5f117c21f409b86520cac887910b14b24444522809b096a0dcc24d91090ad2151c3bc89bb0b5d026e522809b148a343429446c188be1b022d7d10d0e3a16ba294c32906564424887910b064e43a452c91111ad614a488645af8e1216b635b89548a5b117c5f045298e121adc4aa871d0a5214b41a345ab8b56252c49e85af123116ae2d689130b5624522d6c5b10b5a24e2530c15d153d034e069809494bf0ca48494a5d86da046a42eca5108be0ac442e834894b73d6476281011f6529661968329212a073452bc3290656424a528c3c51985293e2728d2894970cac1939082948b0cac19690a292eb0ca44ba4a4386520c9c8404a418a1617e251fc4fd087d28de2e38c5511a128d62ce874c8ec317743b046bd909e1af2519c82507ce4852517c2f7092928ae27e8104944f3ad44958fa2856f) (ReplayFast.packedGroup 6 0xf743de425d845a2472057c0af1f1908d62cc91ee815f187c7d080af04ba08d47bc8975050e17148a18f9b13a23c52143cf831fa63f547da82070bc624742a98f1c846b0adc05782351f420a1c7bc816b087228dc2e28f9f0de7450c8a887350bce05840af822d034a478c554863c887326bc21c42878c3e3e9212ec2b7015e3e8411a868b0f72187c37985990b22175c32e8fa51ef205ac2e286cd2286220c8d08f9b1f5e135c04b91db0886127c1a58cc106b610dc14082870b720584094825d06011bce2cc85910bae333c7d28f79087317148a891431f3e3e6c4e886f31e4102be15b861f046a3e8421c87231f4a3de40b589750aee08b40fe8a21172a02bc6224723946e3e945768f7902d615dc116867503f110e63dc84390b3211c411080df0e46206c34344398b3210e42c846f39916120478a44398b3211c411086f301bd0ade7d182b70c3e1ee411a8af9100e10e45808fa112ea1eb2580cb011f8110e67bf832f08ce10e421e480795f208d415b861f0f723e847bc8b091602201c2ee8fb71fae29cc78f480788ce474c21e84c509e2139423a848f02361d941a384b90756201c43b85c5199a45446458e2296133f4c7da8fd10bba1b348ba856f1e392c1e3e7872096033ecc7e38a731e312be644c87b8935b45442e242b78f723de44d68fa30c3e08d43dc8fa115f225d415b8b00960706ac29d42b782d604ac7d482b70def08b42bb42b78dee288424782b6825705ac0958fa696033f043d6c5c522a2119c8e9843d08ea12441ab850906b61eb41a34af9846a187c7d08af91f4e17747d08fa91f3e0a442628aff08ea279473d4aff897a10f257ccfa10bc23e9c7d2816b025719047cf812b1cf52bde1cc8af390921d8a30fc61f0f7208d47d08af31f421ccc7d74af587ba1272579c595099a2bb67cf8f1509023e7c7d38fa919e6209230fc61f0f712b9664181fc95bf00c463c4adda3421db256dd1650d751af600586bc95b315743ec4ad7801620b248dc22d12352b2e1af85c4935f17847d44005800a26ba513c005144d1ef600287bc932b00144ca4961800a2582556c005193d191600286449547001462148a9800a22a24c0c005130124d600289348a0f0014283457f800a15fa550c0051739255e0028956913f001444f4003800a000a18ec005063908560028214953f00148bc4a8b800a3022537c005238d104e0028412940700145014107800a041a52ec005196528b60028ce29403001464e49dd800a27724e9c0051459272600289d2928f00144a3492b800a24aa4bfc0051401245e00289168ac300142b040b3800a02ca447c005111d17d600285f492f3001456f47ab800a1eaa4a1c005170503ae00280ea8ddb00143764607800a181a3afc0050ebd1d6e002875a8ec700143b1476d800a1db2390c0050e411b3600286cc8d77001435d460f800a183a2c4c0050b11171600285c48abb00142ae400b800a002a31dc0050c7524660028b8e807b00142ee844d007a352a443c005110d1a567d485e10d291ee67bc8fa71f423e742ee8695800a004435188868d23164c25184690ef21bc43dc435f914a39ba11acf8d1f5a001448c82351f423de452e835f0d2225d44a187210ffe1a5400285c522861c843ff89c902d6453c78b867714963f1a4a1c0051f4225d439087ff0e661a567dc86771fb91a467d089310d2a001426b85e3094a0d6c4a1816b135e3284366877110f646840b085b90d22476a4a1c4a506b63f044a18f1c8d2b00147dc8fcb1faa08f423f8c1502d60e4442d8b1b0b890fde1ad84a486bf246452e8f79046a3e84537817115160d7c00289af0ee2453c2f185c5118a328443d857712f2069478e8f231e32460c35b83f708fe3aac31f869507ae25fc393863886bf00142f186cd234205ac1af8fc095173f747e58fd508fe20a479248f984fa07d20b8c59908e205c411087a711f21b4a537ca5d123208d47d08a6f0e671ccc6cf4a6f9f4225d47e58a638b2a252a52fc3ab0f2d29760028f79046a246430f8fa114b23f3c7e689af02d61dc48a78f1a94b3119c8e982b30879295e0b28fbe949711fc60a885b23b524667d689191ef23e840028a371f4a17140b59143229e3c524d6c8991f4524667d682351f42187c2ca8c5b181a175c00284290b8a14dc7cf8cc71f51236692781468c3f31dc7d142359f3a08d47d64499800a178c2c4884d0d9a4684650916509ae0ebc4188749069e476a11ac61f09323e8411a8f990d8a3e3a397ce01190d08d60028f790c3e12647d082350e5e1b144d787711f8205ac8a78f188e67110c04b472f9faa3f2c0b5836108fe26b44e188f71fba23f47dc4235800a3e8411a85e30d9a468436291db09063c62362c0050bc61cca1afc47f23b508d67d08fcb12ea001423f8d151a2616a42e288d122a223141af835d06b2322c1ed8fd90e5e11342248fdd189a21fc2c986b511b2246411a86c48e6711fc399438186c200441c08822948b0ec40324a43875e0192518c18715c516ee00285ba92eb178c7d7461f92ea187c7bc8fa11f1a08b40028a370b8a450c5468fa493ff0ec401683be92eb187c5188f9d1f5a3e847bc8fa713fe25d47d549ff845a00142c985dd08523e342e288c51f3e14dc4ff4a07889a21824ffd16d123125763838cb891bb3a4c7d4461f8c3e3eb2430ca070706)) (q (ReplayFast.packedGroup 6 0x344cb857998ee38da061c5eb01860be4563908509f63d0c14889cb211511961f381ab16450bd63a690b2818717ac2bc87971b3e042c29383c1018642d427d846505ea11042a8c55117c9030e2878839018515e684284fb088210fc23a84b30a620f9c8458ab90af11a9659580770c4a1ac43528a3b801a383a352cb2b0d6217ac3528ac71d5d1a9659586b11d5e3afc3528d9e8d6317ac3588ac7132e38c4844864503fe07e41168f4309022772358c5eb0d6200344cb8e41021611fc71e87891c751ac62f586b1021638c4011850f10c620e453c88cb0dae18140858ab92112423c846864508fe45ac4d58db91e120f641f284c9094e198c62646b18a1e266c35846f789121bda4f3c2411491230e71b907321723ad4858823d02d6000a052c475088602923c1ceb5216205ac595875f136642d40f2c5a50de501de03b86251656004415880111c6e42cc1dd81e504190ac627d843f0886110423a853105620832381d073217219dc85b42b187ae0eac1584529a0e642e473590b483cb00443ad84430f8238dc8598645143e0eec29440c387ce0d6423a89d3186e23ba03bc0c300ee3adc0b58b3080ef0794061807700221894595875f0e061694379816b20ea02c47a5470380221b6e53c8659217e209485e466b82d61bca0f2c0c30c4a2cac008850f0eb618942f5899b2186432c0b586da818701dc3128b2b0022143c4318a7911861ff42f580c303ca329c3818ead0cd63af2381cb2b03ca329c0088a790ffa3afc75686771d79079659580110b423aec4e48eb8818716a403b862516560044287886314f2230c3fe85eb13ce329c06184a303ca11343358e2f134241da061c0110a1e218c061844d1e121c0c86583bb1c81030e00887630f0629e43fe90c921aa38fc83d818f077626ac11e80c303e1279e3128b2b0022143c41c85a30b421ac423f916b0dee0f9c7a746b1a1a2272c7a9407796562c4c0b580771d6e1ac403b862516562c4c0b580110a1e20e41978b3b0b4a2dbc39a859f147630d44f38f4a96772cac589816b0022143c2f58b3b045a31b42a190c09677225485f4b37953a3d2a358c0770c4a2cac589816b0022143c2f585bf9336430a03bc62516562c4c0b580110a1e01dc2d18cbb0bd60be459580110a860796008875b159e38fc1dd818f0a52245a03bc0770c4a2cac008850f0bd6079455c80110a86266c86a41e58a1e17ac4cd90d080ef06743128b2b16260594008850f10c617ac30281b5166e168c17c8cbb00ee3af454e8e6280ef168c3af87850a1e20e41f3889503560d64116807308ea07f451086b100ee0a5c2df86cb03ca027a59bcb2b002229e459b8b39904a3ae259bc0110a1e20e44e583e722d63d4a59ad08b1d5e26cc8434b33939242f232cc16b136629e471e8659241d2cc60088b2b14f21f345078144965700ac0178e0e9627004459546258c4a004458985eb21021aa61e383a70eba13d43b283470d52020409a46a9878e0d1c354805b01121edc0134b1396421892512c5d90e4118965128b130c4a2cbc8378a790fb22c9e84b8b1d93a23d12096c3c710020e9c2ca812d069128965898a250bd616a465d8c5b0c4a30140058543210128965128b1d164300347194b1d9642289416a8b1d2136168459340c381860132593c947212d2c865128b21163b00ac7194a5b8bb22502512c5eb164e2c4c5128b1d14b62cbe3129097165b05ac595ca79132a1f643414b2983fe245a58ed099163a3ac2512c5eb144a2c9e008892d21012c864e49098944b289452d906f213616943128b1f94f21f6484b816b22a6427a52dc5a121352896512909713663ac2512c5eb125a168c52d492d8b1628941e3892d1001296e58f8429017628543af922114b602c47a24a5ba1c6296c6e04b1f9d9e43b458ec02f139126ce0178a00912b00bc44a4703805e083237ec5eb1a72168c3a383d50e061bf42b482eb235d18b627d85eb05620e8431689b2963743ac86d90ef14e63d7256ccad902c12c6611e84129627073484a4b1196fa1aea587c2070c892c2e0089084932f00440068e308def09044ee469582d61bdc0fe412b9f1a0b8c7d080af0d2a04ac5858b0f1f363e8c51b85c5182a265c7d64b0f82562c2c7d080af0d2a3de40b58fb31f8a16947e4823d0aee17747e1412b82563e32586c2e31f451a5634a8f8c95eb178457a469585c614b40578fa11ef204ac7d28695132f16947d446958b4e28dc0b585c522a2450c44188c5132e3eb47cf8fa31f5611fc0af9183244a0d640d2863f0e4e4992095cf791f4217840958b0a85c73e840578f790a5a0b8c34a4b0b8a5a3e9234ac58b0d29265e2e2914311fa2a3234ac74d1f390b0e4ad877901be0b0c69145378356265a296c0af0b463eb47d080af0b4214b47cf89af1f5214dc391452d815e14b47d080af1ef23e742d08694961300c41ef8394849f063c1274b0187be2ba257cc23f12391cbe240872e872b166423884a5069a0d6c1d5839489cb119c21e91d30922123c27281370eca12e2576c467087a474c23a84c505f52aa623a91be935711fc4d5497599de321a40dc2071239201e103899486ff002c41c875b22ca0d841bf88868fc700c43b047b9a4d220123d6c53124d22bda391c9ad1915187e01888868aa700c43f14439845a2462138c22104e10ade5cc85c4850f) (q (ReplayFast.packedGroup 6 0x20d4803887b0f3e02ac05184b10b6616e431f815d14ce0f5c1f3803720090ca6191862500060ca47f780030bd63fa41e38801074e0f5c2628c1b1e4d0ca6020832300063fbc0018ff106c23c9c240810115a62a3c41a83290f3e26d2020c0031d0e0c8c31280031fde17ac00185a9025a3c9c08085431ff2128c17c809d0082082464c8ff48c5b000c743462580063fbc0018fe700063a1c31686250646000c7f88fe90cd63fd44208ff70d523fe42d28735172a3114793822d186a1204386c10114991aa67f8847f0d5221b446587a114923c9a354c2411e4d19ae4ee8ff28c5b189419180031656389c7f883bf07763fca312c0031fde189419180031d0e17ac0018fe9158e042c7fc8ff508fe0f9c91584431b3d189619180031d0e469c316832f1c4e3fd455c80410c4918b64e58f268c4b26847f9432380063faa061c24109120e42001c1cd0c4a000c06183230c5a0044354462d9d6a253c287870d0bd619ac3168f488e1b17ac0968b0b0bd6253c75a855d0fb21ff438682f9216e15bc7a4470d83ce1b6e3818ab90a510c8e00180c3039a0c8c354d0850cf717ac3544323818607344a783230c4a17ac008850f0cd7282c858462d8dee253c3af85eb210a42c435890b9125a19aa191c0c3000617ac096862d018618940e686db0cf641cc0088c0d18ea3ad401789110ebe1f643c28323034a1bdc85c8b951592245431a4323864631c489c83d7217208b438646db839a004433d86b19d6a272c85a467b839a3d222dfc7750b71150e4cd87a3192d03263ff85be818717ac31280c30a86032411d8481138a1dc43ff81610b7f050489a4543800618942f585bf078e20041d383d7098a461c8da84750bd604b47a585eb10020f5c09685431cc63d345568f4e8b7f16fc31240d3888610ac06945bf8bd61e0c7a58f431cc600444868a0a8a8717ac1e383a709ea24b422b875d0eca0d1c063c4bd1ea5030e00185eb0d52000c31280c70a8616fc00884810bd63abc836908702d6030c3e9908f21162dbc30883d7072208b420d81f88c231cb441345bf8b7e10a405d8611142a26dc83a4611890218443e7892b1d6e44ec9278aa48a87031c31287570db6150c2dfc5bf1d5d150e2f58a0b1e95031e00186250bd61e0c24080c70a860044757908f0202128c17c90890f12271484587a30412087c05586c918c9150e24085eb0a8619ec75745438bd61ac42a1861120f61e2e17c907c8d6317ac3c5892b09460be43588ebc8c2317ac41c882d0a8620641eb83a507520eac1e483c3098a13d492b811b088602e404980910442039444f8ebc818f12044cd82410f461dc452480ab22723abc0d2801113e6143c4658589018e1a6c8c387270c220f5c75d85a10c791e0e2f587570db6266c7a185eb0a863d4c17c8f508eaf00447a146db921a398a2dfc02f0b7e41b2358c543121a021233ac5d91c79196611e8aa08c5b073484245e5a10e41b44e88f428b7f2cb4843441b8b4a19d20c5c4810f262742061c99b0ee2453a03bc8372356261a011c481020227b2001c0c300062cac7078eb7001a05ac2ae87cd073e3ae2001c5e5018601dc31285bf00061e3c0068b2b063a1f34011816b132a0e7c3ab818b0e9a1e0a0c5c8c309f632ec21f85a7083611643164023903a42c2001cb2b0dae0dec011906d132e38c46a890870aba26cc0b587cd00062e7c6138887073e0b6411781bf03161ac22dfc62500ee030c2f286590b7e38bc71c816b0db638f443c85991c7e29cc70c48798bd627e42668e408db70f9c4cc8e188b7f003418e87cd0b7e05ac1cf81470db61d5e2cc87568db7003418e87d90b7e2a343e6816b028e09640a2818b24a606a40d3839f13662cac28780230bd61b5c1bd86db1336363444386b190f21dba2dfd0750b7e16648608b0f217916fe595800d0a1e17ac36d85be8cb32cac8368997210e2cd43af816b182a079484745e5818601dc2f28b2b1d5e383c75b8659103a3ad232cc00d16590e8627a83a08bcb1ac42f286590f1f207471b46598186179471c816b0d6218943c7858b0b3238ec71f86591c822e544ee8e3d0e6a38646228481045a30d41eb839093bb0f9c556478f9c7205ac31288411c7e196472084cd1c7a0f9c0d585f51c75196671c847f0f1e38622f2c6b1018601dc31285e50cb1207627d91d28cb3003418e87cd039a42c4859864582d60e7a2f2c00d16561d7c2f286db0b161964379816b217a3d2c3228481249e277232cc659166642fa36dc00d1656133436d45e5801a143c431883914f2232c3e680230dae0dec58c847f1e1226ac8b58db9130e110c253850b098a134c1ec83e706b616641a38c4d13a60f143a7898d10fe207439385e5107a1a6c0c7839f14c20da258cd0c302d60e7c86549879e1231546dc46b181862cac03b89971c62421c0b580030d4b493c4ca40c380ee17ac06186a516563abc7568e0f0b2a0034251855d1d7e1ff411e8c5712623af2352c0c300ee189435285eb0b2a128c59587971b3e110c3588987083638da4c3c00d0bd61654251810b083641cc85c8b192169106e1e0852708351ac63588e41130e3862358c00d0a1e218c784907d0e2e3d4a352d06d132e38c43528ab9211a2c3c84446a592a2274a061c0770d4a030c7578c771d69106e27d8c89186e154420d40c38d4a2cac03b86250186) (ReplayFast.packedGroup 6 0x3b5439a8ac5175a3c12176c0330e550686759803309b226ac75f4067861a000c017890d0eda1d7c41c884f0f660bb433d862d0b820f7c504861b09b230841c3862508fa25c41ad839307560e0c22183312196019c2d286f302d60d1c87b4067881200bc0d08df300cd1a9e87c86a7220118b600186a90c591bf60b581e48d5300bc3af8323215212362d2848d0de518b636b80d1215a18b4838467b80060c34017890d109e20e433d83df1412186c26c862512e20e4c2eb83830662432c56390888cf70bb4017875f12221b5c0689071214e20943d290a90b4218b485686f302ca19ec56390ab0be2420a33dc7350b421b1c5ac86ad186a244c47d462d9222232c3fe87d9005e11fc4d584d30191189626c894c85db00bc20982ed214a17042408f4a85db18b401a890d109e00bc06882ed0b820f7c30d84d908fa25c458283931af20e0c204806685db24344318911214e0bb485588250f4a42a4085862485db00bc176872a8b5b0f9c1afc1ab06bd0bb62c9802f0bae14142d0810b21062c4c0b285ad215a1b1c39a8b5912261bec35688fb05da2ad22d6c90d107245ac37b85ac8c5b2434427862d0b820f7c24089711e9918b6017875b214e38d40c7891703fe07e4116889521521e940859083077603c2312d0830aab2a747a344138aba104a186c003061a37f400190a30ec242ca209c7d908250c36001830d1d66000c2278033110d0c36001830d212600bc005884f1842426c2f38555165e41bc58f9097046a05ac403909c861b000c18645e58bba1622186c02f0016213c2f290931842165418645e5a1261556017800b109e42645ed9080882705ac20941a18342002c4278c21218d12360b590a488271a940b043d582d6454a191ca0121490c36606909a83430ed40d042b1a1f6437c4e88f64855f178458141a18bba1d42064c23d1cd6454c4458df70d36059c4734037806600bc6374003839a000a011c00f110d000e00180231fdd000e0e680231d6a008c00180c91f4632441e390850046000c0648fa3006e004464883c307920eac51c83d70a0217ac84a91ad21623d2411d8069091242e425182f904120c3201bc0371f45032601182af056203242808a39192206841948eb51c6e00a400690b3031e42547a4823b11e6251c20987d90ffa25f485890b5099a1b6a158c003055e008c7d1881d1f390abe011832f00220abc51c8c910a020ca40d08eb520e638dc7a4823b063a1f643fe8a8d0ade42c419190b6855f000c01182af1f4600447108e7b00520ac2157c0031f3d03262808a391922068401bc32920e5008e0648037004632441e382af1fd10c361fd855517c90abe011832901923f9c08a8f26819300dc01182af19220f1c1d58a3907ae17ac194830d1d5e3d0c8368481047612344e280c900d10c3647880110bd60f5418681151cc63d342f88a1105f22ae47a98f4f03560262186cead1e82120446f8069142209043c542af806e008c64883c72102008c194830c8047008c7bc80370cf6008c15780111f390abe01180371f3e39ec2f28fa91e2a1204034822d04820abc7d645e580463e741f381ab1f4e17644748f151f4a12040aa8a3d084622247d68fab02ca18fc05f45b38d6a1aba2a1c369107a1f0a01bc023006e150c2f285b314720f5c7f38f27090208ec40c8955092d179601b8fea8b67008c01b8f788a870ca47bc44c18bb21272258c481091911e623a822d072110b611e842c87ab41d408a8f4a864717ac37e8ca6861b3d1408a906e806f0c3401b832307aa28e41eb83290bd638bc7078e3b08f238e40c58e1888f317ac2ca84a31c8211fc11e842d0f1238fc55c8e3c87ab0c8c194803707a9105611d848117d10f567178e31022a3862191c0231c4200de186800d064600dc51c83d707aa10540148a0f1d7211e475b870b0476398a23cc5eb0b2a128c75f823d008210b44128ebd15723aea20aca3907ae0034298887108fe12041ad8c91078a28e420a85011ea6129454b886517c90f5601b8c9114721404191830d07aa00a450b8eae87ab00341eb85310902079c1ea8f4b0aba1f6443883610bc90f5600683d70a6211fc20a85eb07aa1d1c2b483fb15721fb486a908f0be2432a01bc00d061a008c73d8029063a1f3401b8f9d001a17ac7d3839f139205ac7d4810b1f4900de0068e7b0052002c4168c5d006e3e9c2ec844d128a3ea47d58ab91f490c8e1868323065211e40148eac8653140451c85eb065111e651c83d70a0200342f5853109020ca47a043238646003418680230bd639ec014800b10723c5440c83e71f521d5408589471f490c8e006830d00463e747cd8e7b00520c7400587cd0fb220b401b87551f4e113457189451f5607fc7d28ab903f208b446e430d86462c8471982d51d623d14014823b128e104c5d0830c864717ac1918a390a0241bc194c29b065215543824329a4c20a6c5ee80e28647008c7cf430da13a426c55c9096806f3e9c73d88b11c41008e214862d0646008c01b42af8bd613348f1862b096e087c1d383c90619008e00185eb00463c9a051cc87008346ac41b847f08f100de0018e8700820c8c31280030bd60ca47ff9001006e3ff41e38801125a0e9c1eb8977200613148c389dd236a401c8028475097a087c5ac84c1068d00de0019001005e0d84794848102022b4c54782af105e)))) (q (q (ReplayFast.packedGroup 6 0x14c6017875f22861db48ba85310ade306484d8ab9213914c60178465110d132e7358f528647040c0f380670006293c1918011001a420c23391d30e9a31dc2cc843d09e2132c3b284e5068e12e424d82750caa1236163809300a209cc0134323820600bc03380030ebe424c2c08323215212342984581805e1db48ba80030a621a441c345319e8e1bdc85643879e8e15bc8554291875630c2098c803026108561d88c31072611d4422843d22ca2fb2081c38700ce000c08182150022134c838421580ce0e1c0818215052241d41f684d3a0da119c8e9843d098a41dc23a8c8487db05ac1ef8361007218745434291805e31dc1f64215800641c4081c38700ce000c5278103002208541ef829109a6119c8e9843d098a13c423a8b1504ab1d9412a44d38176047c0018f430202134c28d908f099a09c42cf429187be31d405d811f18ee242c7a1810109a642242ee851b211e0a4418684c504fa474228dc48904822e42269c1bb036a170c5424215820600340088067000608542694479891211e2269d0831c6a42947a3889908ce139408090ab087a42b423a8479848230aa10acc772105040e033821507be00bc287876d0ebe14c43d6884f0f661e1423a843d08821174262813707260ffc232810110d6227c038827d0a3607ec0818b2888cb17747a6421580ce000c10a802f0826429210acc7512163d1c23286f7215a0c34148827d098a0852232cf47139642a21c3c387002241bc017806700061194527908108ce1d348e9843d21260bc426284f10eca0d1c1d58803212e05ac23c887716ca126c264c6f90af626f223cc505072e211c8a192052135119663b9080870f0e1c017906f0826425a1c3c06718ee000c1c3806687db41b435e9076870f424c840802f0d7a42620b8c23b1375019e0b880671d69095e0088eae80cf05c403380110002000c12b8eaf070e3acc26c844f0f3220142e286cd110a0eac1eb83dd2286220c8d0844315e2234c1a6847f07da162c2c68e6d02d6494c2db81a50c7e18dc73843878f2e367c1d58443070e113c2fd43879b3e110c734844f124d095e0b88eb0848f000c7594235820229520b8c00300ce05c411a8011210a428c12383df04ae42d40d083872172148c23a88c7216620dc2f2425793323d2211ac00300ce05c41238b0b21460f7c12b81a108ca179c00190b920e642c42d28735172a148c11a816b08f23112232c171048e000c0338b0b2146095c0d0838787be42c40b580c31e91095e0b88247000606d40dd825721460f7c05d90b920e642d45648f4903560464494435fa17242d42d1835e84af42d40aa8f48848f42540b8c06704ae05c426c83e107be461c1238003070e46d423a8f4f0a463d4a0b8c00300ce095c1c381710802179c033800301a211948568235158e42ac8528a731e8d11966b0801108fe0e0c21a843109a613242218d9f214a05ac4e181b315cd100685483e713323d1a0b8c00300ce095c1c3840102e21192291c5e7099a08d44598a6d131511962f39071215a2e542d28735046a2b1c2708c451e8e08b43868c3482e31004001806704ae0e1c23f868b0bce000c838810b214a05c485588291e8d1006001806704ae0e1c0dd81b5080242a485684e10fa605940b5813f214a11942ca893e89c312047a34401800642a40aa8f46870f00441c383df09b2306c7a143e187be306a1c1c8630ffe216c8a19153028237da186c7350bce15c4176c6ff0a461c9212bc10d05da0e0c033830d0bce004400090810b021a2c11a906f09b203446ac9097213a426453987c90bba095c8d08885100a10041d988d3088e0f84270458189b241bc84f88ff1e890c36176830d00cd14a6008906c8997391472b84579cb229cc70e43838006019c1c182ed061a115c2d285e7046a1cd45ca8c45186a29b44ec88b288af019c1eac01121010e1e00890828707019c176810d061a427c84b909902d617742bb82411e890c362f3801102164202176c10d2136091e26c8c2103560f8c2f08847109a21a445286070c2d0436001909280cf019c75a8247021a0c340018067214637f41c182ec807f08b489c81a50c6a18f420c803f07ea15243f642ed8ebe1a2c36b907321621bf41764383a14637f42e084750eda45d434586d720e60bb439a91e3175a08b462b90b685db186c2e084a10ebe1e1428788ad07be39fc85a894d158606ac1764247821a0c340018067214637f420990b10b8211d46fe875f2286168c1c185e70e6a478c5d6822d048e092489c81a50c6a18f4327865107ea027c2b48bfb1a6a36f21c1c6b11e9108be3108588821b0434186800300ce428c6fe875f228608bc858907307aa42e2117cdfd045d0bb603a86190812132c2c0422f87be1db48ba822f0bce16843818457210a158c859422f8ebe450c294410d8006019c6fe810d082642c2086c30d0006019c8518dfd021906862f3810a821b143c42788ad0b820f7c85c810d0bce042c8599085022f1774521410d9cfe42d40d5810d112903562d18dec80cf0c3400180671d6600cc3af81a101aa1cac2f085dd1e061bf477e40d580661db43d9838714f21f643e6850f10c613644d58f01199205ac5968a8d24a626540a28ecd045e08e40df820303d22084469881501aa11f408b41a19d6600cc287886303420bb42eb85e10bba234c5638f0308ea) (q (ReplayFast.packedGroup 6 0xf4001806702560d4c018875f2442002c41c81e703260a440ff82070556231c23a8f2b216e09a405b80ad1e9206f445a90b88557081c84a8a7b21390a46018800b10721b5c48b818705562a1c46384751e562dec1d5829104190aae5bd83ab041a110c8c49094832700c428987fd006a1b5c0c981ff1182110c43041938016245c4ca8aa103de25ac0b382390556064c3f3828c86a709840018067025604c41a1d0a3066303cc191c4ff1e5621d41c58aae8263000c098803c857720ac8d59257101610c415d91b0862b23046d28aae85e32a9485242bb8a66143425084090bf10986001826105750b361ef803110c2002c30d85c1109e0cc43be42bb9c6a00c444385dd1c750986014803d0006019c09586d704c201340018067025600f413090890052002c416800302561b5c1d88749041a110c8c4829121310ac64df8f42809b1d6c3c0800b114617741da818f0c06245c026820705750a4606884a70016213c1ef85c106ba0e4c299842b0a16137c6b491cc84c30c743fe82610262428a130ca7b070d04c68498f47018708ec08e403d82623ab40018067025600f40988529002241c4130829120ea05ac0798f4120de0f7c26980c320e641f424083e108460e4426282df045a03742d2873509290a462ca874d20e61e5c7a0906f20ee0eac240842e84c300347174131807a00340018067025604c414d926102e2383a098c00300ce04ac930822d007a04c40b581610ee20a6c930800d04c205c4006896b1c75098614d926102e238d2098c00300ce04ac01e800d02620a6c93081711c7104c601e800300ce04ac930822d001a09842ca8c0d0a0a04c42ca8c0d1c7a1e5c6cf8cdf079613e409a4261853649840b8899684ab3034854417199be243c27c8bdc807b00f412a8ead007a0954001817120e10956001806702562dcc0ff8261089e0952130c00300ce04ac5b981ff24c208b465890a50fc642f212aceb702d62c1c0a3407d8bce1cd4166830c807b00f4756803d00fa05c6018876120ed00f603e800300ce04ac38c817104aa179c0858eb50006019c095829b1d723abc01e80df1d7909560018067025605c4227871904c2095475a426182e23ac212acebb07ba12747314235935a28220b8c1710bce000c033812b05362dcc06f8dff0e7a1cd45b9920b24c105c600185050c3d04c6551919680fb000c033812b00fa1c64838407d80063acc001807d20e1040e120811c80fb043400190a30006019c095926116e607fc03e85e7021604c42c990a70206420a098d261181a01f208ec48100d1040e2f790aa80fb08b485484e105b500ee1ee803a80e30f8c2f0925e80cf01f403880670006040c0008011001a047411a813102e2098423391d315da10f423a82550522123c09b8353068e200c43b4291a3a613c4233843d0e9a293c681849b068615ec3d78655091a1da2130ced31cca3b5c5398ec282e322647698e651d863b540b581708263000c11a8a4f016a3abc23391d30e9a2bb421e858b08ea095413087350f3604c461a426185e213c421e8d0309362d9440184c884ab385c272864c846b39a47758ed11c26119c3a684e5087a1664779847506290476081801100e2019c63b8eae8207000c038807d1d6600cc2ae844f190d0286244882880fb01f40388067014200340088edd1d9e3844233874d09ca10f42cc8ee508ea3b8c4148e668143004463b8ece80fb01c4001807d01423b1476c8edd006605ac4bc8e66816b1de43e2827101be0884429407d814201c4001807d1db102860338071000631dc7678ed900661af476f407d8066104c76e4071805e019c0818323149e01c4008807d01420f7c05a811d08ce474c21e84c509e211d412a8c30823b0f7c08e8101047616045c88475087a1f1411a84bd21f229cc8804235a1fa29cc882411d87be293c7af8f6702d6047423a8491091e1f4c211811b1ec6069410ac5e70e6a16943378634823b10f422087c5097a13144ea8f62816b0f7c017868b046a3d0c23391d3087a340c2628475052102860338103064601c403e800d0022293c01780a1016a119c8e9843d098a13c423a8765068e0eac08e8101047602ac3ce879f10921f5c1cb89d10bba445a08ecf6d09ca386a05acf5d020208ec0f38b1b21d61f144e884750b05028652781e700061a2c1ea846723a61d3421e84f10b321d941a3849b0af61ebc32a848d07a501f60068011005e16a463b80a107be02d410a8101047616045c8840f08ea11ec0d2843d08821f14221845d098a145c1ff826102c21f6441b811d150e12b403e4261802205940a0826118460ad487f4261a20644143fa8912842b31dc7a140b587be08d47a140a198ee0f52038c3230206079c01780670eda1d7c2ae917522861f3405080b507be17043d684750bc210f43e291bf04c201c435382b1097a15bc7b340718b8211d422084c5087a00bc1ef87ad0bc20fb410a80711eea12f47b84261805e1d7c8a1876d22ea08f437b8c57151a3dca05ac06702060c8c050802f0ebe450c59340a1805e1db43cf8561109e16a463b853107be170430d87ad08ea12842ee843d08821174262813707260ffc13083b106d2210c9338f61020208ec05080b512f1098601783df0f5a1194038c61b07be00bc3af87850eda1e7c080823b0f0e02845458071034e09822c0c3e31331) (ReplayFast.packedGroup 6 0xcae195831e89c317a439686dd1066259a022cff1008a3f7a178c967023f11742c34045808a3fbc2f48fe90f7a1754067c589106e20ac47a404589c217a47f78f7911323fdc743811f1286162401787b1106e14345b78f270202221c44c8ff700063fec7f9870905e23a1c01786dd09ca13141ad80cf09e2389c0ce8045150114367438f791ff23c9c23cc10108f113c61e38cf689cb0d5c1aa847507ae10f41a283a489c317a41ff8fee89a73f7c2698ff089bf0eac05944d39fea3fac267c66b1d0d132e2d385908993110c1c24023805a008a25ec3cb026912c6583839e895b0c8c44344a7876a215a250c00f10c1125655d8fec891b3fcc01e90cc88fb05ac4a444778bba41da232c7ff233110be320888088471774859441586b61052083c241020d08de11b8e428833063c7ef44158e421dc4120914f14ae0ada033c00f00cd0c9e19390a486bf0d7c7f64413801e2812177c02b110d04666a9811905de1aca208c0291c41103e0148e288813003c18e43ff89fa1b721fbc1ab0bbe14ea1f6c92b1f350f9610387090af90f56017828b14b90e5627e8778839f00bc75940b5816a073a1c9c23d0aee377c48e43919d0a004474c438f843a26e40fc438da112255c848438b89963d3a19ecadb0679048e0ac812302b50e1e111923e8707178c84843778bc643621afc5e31ff500163f8800486a700b40188e0e8687135412943278bc64312161c5e320fd0a0e22c885c84e316a414141cf84e20b0a0dbc1b70881011e007804682e7073c0b942f386120bca191c99715210bd62d1837685e3269c1934025804a111215dc02d13990ac6138895a807b04ec01e40f1801e03c2157cc5d20490aae11e891d123226044b08577040a080416b853d02da0422148c1010a350a360018fec84f30f8c55642578886125a12ac03d1fdd08364428c610f31080e2f083dd159506f606a864b017d044e2f0872281932a7c4974077805a3862039c187035d019e005884f07621dac8ab820c809b11fc2408f66807b000c01e8073009a113c75b8e6302d608ec2bb404d8006019c095803d009a01cc03b82570f2e367c22783cb08e204d427c8aaf04fa16ec75e407780e628ec026407380e6000c033812b007a013403b80c9022606f4000834307be0cc47a490b1216629cc2ee8395216d06f60068a7d1c6d032636b803d009a0004089800300ee01cc0de80c907be080c0b582af09623d4c7a68f4f0bba07942e24203a17a3d2c2ee849c837b42940b58f470476120453988f707ee42aa089c03d00ee000c8499099164e1dc44b5407380e6013400680110006019c0de812a80e700f40398077009a0044000800300ce04ac36b81132106032484183df210e423c0b580f3055e422c2f385a50e6a080c0d286350c7a10641fa84f919f9080e20a8f4281930f7c23f8a09230e320441a8839099e45d446487710191044e4cb804c80ef013401e800300ce04ac03b8113040600342bc834307be1654000879707561afc17a42038b2a0004101828d07be1e5c6cf83ab0886125c35f8f4c84070e0c23f8987106e080a089c04d0006019c0958113001a00440dece31066242120d9c3d907ca129c520411380060134008807721060f7c0898131893a3d0a089c003021b420c2ee908880ef00f4039800321260dcc2528f45213a36ac0de407387aa01360018067025601340398077021a29f475a410d9d66113c4978e6281870e3c1c6918680ef3ac4039c10d009a00f40018067025601dc03980c3006209e42e084751e5642e429190b1140242d2061ca7d214501ce03b810d009a0cbc01e800300ce04ac0618113026200c41ef861b0a2617043af84a10fb211d423e87851ea6148c039819383563d3a039d25300e5044e23f827904060c740d940778006019c095803d009a043403b85950226064c01883df0b821d7c23a8f2b2172128c26685d706bd064e0018c772145044e0f3868b0226144c2e087d90ffa11d479586da822716540898e6b04a9044e11e87d90fae0c748ba8c57226a07fc3a68e550326449203bc5950b520cbc03b80c3051a00c41ef861b0a261704287875f0fb211dc23e896b0f0a01cc0d590cb099a431a039d13900ea01cc11c81130822150a146c595215a168c25185d70f4a09860d583e7159501de23f8077040708f436b87d90ffa232c8a991391bee222c34d81670352080c3a5828d0252098213cc0310a261f643fe86d7047a19648a9888b2272080c0b3816b03520a340948d7104c32034480410d821a00c400581bd92d642620d9c23d214a38d40b58cb1036607fc855819388e22302026c193037a01347578eb11d6e2acc75c424784f21ab2026c1bd03263abc00180670256013412383311d69091e7078eb5005a0ec465b9188809b00f4001806702562184221844d009a23040ff8ebd089e3ae42c486bb123a20ac44e823d12be3afa026c03d00ce1b5c707802d009a3ae20dec2470327000c033812b04c2064c84180f3037a0c8c84241bd806242041ef82b08327000c033812b04c200f40de82ab0a261f340c98031052207fc10380f31182110c10683ab00ba061c8e2816b216229ec86042ab86861b5c6ae8d61214a0aac0ff88c108860aec3ec82b993a23d1a155d0a502d635846ae803505e22b543e391810f9e42b484986bb03ca2bbc15c41bd84c2))) (q (ReplayFast.packedGroup 6 0xb8a14dc02f0821073e01981ce82fb05f41c3426384c616ba146c58b059109564fd82c082e300fc743407195e601c208cc29b02e2498203dcb93023100fe7f5807b1fde3f7c12a828d007e1d44584803107be08d48048563203d00fe12a828d0ab60dec0f5832507321d7401f439986f6131426c857102560a6c7f34325851a156c1bd875d03d6095401f84c50ae209f44ba8711123100fe39a85a50bce00c41ef837b07322794423847522862d648f18bad007d0a36146832486bf08f460a8c1f0fee216c41a85f911150c961928fed03d617a427880a31ff10c9612a81eb0f3a01142c98324866b162441b8357066a171a192cb6f1fd9018e03187d884ab01ec1af82551fbe148c3c783df1fd20c947fb452386be01ec12a8fdf06be000c36187a50a461d743b3452386be1b0c29187a583d60684022478f851a0d7a361c35f051a0f7c2918ff7085a3fe2291c00303d6148c23a878e8367120441b87a1235620643618993086206cc21a435f80f63fbc7ef835f0f3b13c42c487210f421dc422c8f268e7f113445845a78b4a1cfc03c4459893a08ec4f888aa86bf01ec1af8fef09e216248d58ff71fd22a74793435f83d60d7c2d284590b4e0dec2f48c5b0089169e7f6855b87be00c42ad8ffa88b301ec7f7435f80f60d7c7f78ff909e211fc7f48a3d1fed0d7e03d835f06f601147f78ff909e2298a1b7c3c1078a04d41b7811a86bf01ec1af901b202e2b7c810435f80f60d7c7f7407b9fd601ec2d3881d03d6169c03d879d063f17a42d2859108b2161c2bd83c1063d116622c8345063d169e3ae85a680f701ec7f5409d987a2b3203dc07b013a000c7ef409d8f4a3fa203dc4f11fd207ac3ce85a50f4a17a42c8807b059e3f7c7bc8cbd14de3c9a03dc7a506f601142d4879d03d616942f48591013a01ea3d2c7a51fd9105611e848900d103be244841501dd1e961ef80310ac63fca3cec4f11fbe07ac3548ff91fda321c2f483ff0f423de44f38f268ac31584160479b8bc61aa23c9c5e907fd1e3e3ae897486bf0d7c11a8fec8f171e2c624408d811a10fa3c5c73b13510e264958fa8811b30f40468acc818724bc06189eb071226fa3c3c02f1f391e0e7418f4686ef0ddc85647819eaa176c7a6477da196176486847758a9a0482258d0a11c66426477784b08edb22ec85e476987be1ef23b3c2351ff11d8605e83d70ecd0b064168839058112ae1ef84aa8d630f7c358475f8052043a1d0c3a10ec91d763a88fec8b4f1aa47f644ef94ca119c8e987f30f5e13bc2d347518bba3fca369c48112c51a0636986808a1b42a4856850d21451d2e84485db21211d1e71d85db1c85087e2f5821f074e0ea41f881ca850f3aec75982871d6d17e6464827d0bf11cf601890828e4b41e46d490748c9700bc7cd44238846428a22fd0ab0c9642b2141c45f09f630dc2a882828a27002c2894723845e41c223bc47720e11c3674490708e072cac73d46ff91de42d237eca1f21651bce63390728ddb0f9c83c46dba0fe176c83b45139072144a363caa908091ac62408c328d530f7c01887b912e91a9e32780e68227044c934803a8d371b1c33f87d5077919ee07888448ceb00a471a466f8f761d1217cd0b905f242c2335d0d90bb6432a331c18f016519660798acc8cab13dc89742f185e21b72326cad715f5192e40490a48c83163c496462d89b20ad2312c3df0f5914e634e8539118104b62f4812c8c4311c4252801d0d39187e46084bf04d118760148e368c37140451c80dd0aae2b322f0cdd31e9d177e2f090788b67435c2ef90ce87fb0ff42d9461987ba2352303d0f321e2181c87a46179e9a235470c460788fe21b215bc47f1142247433182b68bf719d471d45f988fe22f22f7cfa90bb23e9a106c4d70419179684f86ed21350b0e16190708bc3177c83f45d5807642022e0c1eb1fd516ee4b685c487d71204366849d23420faa2d9d0c70bb6434a2d3ca510749167e26286dc8b072aa43c442038356080a2c0c44d008d0bee01982fa820f1224083457d8b4616b22bcc23f1491150e2d185ce84ab09547f144ab8956110c3d4453d8ae615ac28145378b6619a2272c02b00150bee26c82fa83d707ac7fa44cf86c20cf20f5c1eb09ca133c7f481cd1fda3a1c0188aa71fe513962678fe909ca3fec79381eb1d0e14dc7fc83e70f7a3fc42d184050b8a11d4220809d0b5a3f7a29bc489080914c6145886a867b17148a8835722960cf2150ce6b0542145a1d1c33f06b20eac1eb83a28a3713f421f84410966126c2a78c8e83d73fd47f784cf0a363c9c24081eb1e4e12042678fe903ce3fb47ef8045000616a42728ffb147a3fdc40985371ff2168c29845378902041a299cefb0b1114c6363891b15c9146e2678fe91fce3c9c24081eb1fda04547ef41eb83d63fa2267c4cf1fe9137e0c384de899f133c28d8fed15da00c4743451b9fde133c7f68af51e4d133e7ef8ff50006139426785950e9a3fbc4a5851b1ff114a611e897e899f133c7f8451b8b46146a269c1f909a62b9228dc5951fbe3fd42e285ad1d0d145e1f385368a1b0f9c8b540459fda3f7c28680448a27218c4c3450d800613c62788ffa814b10fc052844089e3176c7f944e59ff6177c7fa4045808a3faa269c1ff0d6a19a2022c4d31fda0114793806d8b1246ac240849d00da10d2022c0451fcd) (q (ReplayFast.packedGroup 6 0x20041d383d7098a306c3c0412d82d61aec2e286cd130a46048a891a1045a04b471d800d124104b64fe84c509163d32081c0a1213242cc12682350b2a04b471d800d03d20ff45b790cb1e9a040c75c41e98b2a15c2050c259014208d414481e9049e176c36d8747218a00340c7870b04761e02127c6bb0e4246043b887ff04e2093c2cc83f103ea2744858424f84e2093c4e8856f2181093e7a58f511c3205ac1274271a0ea191471741e9846a09340508259078e276c0f485db0db6431486b8a730f0107a611a87210ee20ae411a86cd11c61c843b886bb10fa16241e389db05120b5418082710b1a0e9c1f58041098a3d2c7a88f5303d22612180c3d11e8216341f542d5a0fe114c8624289a14241bc84b85db0e421dc458e4259814208d4126825913820a2450d90731c6e1bf435d800d230205241b98207094a42da144c59506e61e5c6cf84a50756110c14481f51ab6176c36d88631b56435a144c3011ea90966498825881430b5411a80a10512286c8588e370dfa1aec0b58b3c8513028411a824d05aa0d44144858d0826176c650918108d600341cf816b0ebe3ada235c3eb1c31104e8628e431d8205ac006839f063a1f32144c24d046a0b541a880a10512176c65081f523020fc670c839f02d63d2a144d0c51c8605ac1cf85a70f8e2dbc8a18412814308d412682d506a221041e383f1143642ec8588a1d216e1714366816b130a4544471822d13fa131449b86e50a463d248fb87270512028435790b887e309341e3823505aa0d4442082710b1a20041d383d7098a306c3c08f4b1eaa1a547a84271878e46742f9844306b6007c49d8a930bd23d2c7a7816b04e10d4642090a1212a425c84e85db194205ac384918110fa0e7c7198641078e261411686df098a0dbc5f583a7172a134c3148c4485ab210411a824d04b20b5485d90b713821bf452f80b285ab1654420812d0f2e367c1d5844305aa176c0fa83019ea2198c70c42d59d82390c7aa8029001a2b746ad412d8b2a04b48ce83fd088617148a8846b13f9096612690a1213a176c38489c105aa1e5c1d5888e849b16bc2a28235049a1c843b88259217a41dc4e88f4c84b316bc2a2824d0e421dc411a8259057342c483989d11e9109662a285af049a1c843b88235057219742cc84a513b60d6c1d583510a6e09641b5909284b305ac36691a10d7621ec8c0812910ae00040a28147130a025c8ed818d04b20f4411c849f0a820c021a8c599212e0d4485242b98a8a1c843b886750a6e0fc415c907087e31aec36688e30e421ffc3b8887d09ae19dc546872f1e82292c1f88f508cef41bc84e867718ae07a484f4537a0fe114e4e88f54849b151412690cd2166429c84c872f1e9909362d7854510821c843b886bb10fa22741978129046a14dc84a90b1214635a450e90b7151a0eb41168eb5056a25d40fc8453049914de2d7854510821c843b886bb230208d433a816b073e1b0c85790ab1c6a2a340af822d092642a437084c509b63e84079853701ba169451746e197de141a361c2350b5e151442086750b8a454436184d70dbe1cbc15a8e628dbf427434ac50704fa1a52361d0a11d820f7c40c8f548ceb425c85290c509ae0ad475b45f98e463ab22d7c5450b2a16242d7884d0bf207d47a3879707561ccc0328ec08bf3428439990928b5f4254851822f1d69169e1fe86bb0a7646042ad839f173e1b8486683f7218d156e71e81ab1c1d104e7aa914f21b10dbe7a2909d212e4254753909e86d707d47a34351a18a104c75b42db845e3ab209cc59d127216bc09c909920ee42cc7a68923090207d48658c2907fa169c2ad41398b5e24e41a89099219a41dc8598f4d0476120436f8fa709ee04e486382db1d710d461b7835116f20dac09a45af8b3a151484c90b30ae307d47a64037806e0aec7d045379e8e263c85644a786a619d475942359fe606ce0d9823502e10fc60f48f5287a33d040fa906e846b19e411a420d8b3a083209cc5e9027247841f8836e83d308b44ab91ab0e12176c28384350dca07a423a87270a6d08d649c823483eb17140fa86cc846b1674756820d945a398a0fad1a122a228320d9c1b302e207d410685db046a1b6a106c59d0b8a1c8436691512342083451684651ea508d686c90a1124642ea106d07320fa261c83741f58b3a0874920820d03ea007c2f941f582ee08740ad81a3033e07d41838342841b08749208165000e16742a283d1045e08d484a909d09ae148a0d9c4ab02e206cc2ed8025127217149109143041a15c425389dd216a41e422c8f4e894f4274253909a8ae3430425390be89bf429484989dd215108360d9820d1272167426f85a708df156c1a8834d08de1d922adc3c507821d943c844df8bb617148a192212126428c83884591e8d06ce10689390b3a04a48508d95217641fc7aa823b036610463ec87fd1b9d083610685dd0821042e2f4810a87a316742a290ad215e424c85190ab08fe248c1e8907106b608741a484df02b5148e2bb8507045a23e211ac5dd21b242ec11a90a089570df40b844a78b3a1eac1fb889102ca05640ab81ff030e24f2106c5db0b3a08bc1064413806212aa106d0950062176c2ce820c86fb1e5c074805306f910462ce822f21410e660168aea870f00b42534325805a104a138c60504e104be2ee812e85370a6c38142c98006) (ReplayFast.packedGroup 6 0x68c01085050e421ffc15c816502b2055c0ff822303861ce40048dff0b1e097462242b98a0a28b4159c5bd0a7507b61768704834707b411a827d056605940d181e502b61fdc5ec42b382b2055c1338289824e09e60ee863483db14143078849145a07b47a342758b8a14ec0f285c284c308f446d847f08ca110c4668cbe804336b401042598406424a010c0210b42179c2cb8590846b1cd42f38dff00fa056a010c597004217ac25180998132426442c824e8133026443783931d7d04b62f58501192228e469c83fb0aae15a44494099802608d412c8099219e04b48684259a1721bfc1c9409983560f9c08a80991ea508d684583e7210a423c2e18098825b113446d40218b2e004c0108505025a080c1c98ebf21a2423c8658031154d04b628285c504b245442868eb28043141400985a3004204b4101ceb1213642642a99080825b168c2cb812d219e080c75e412d8b46165c2e2860f0b122124092812d1d5e3aec75c844d070a2a9a096d151006216b4543806511e60ccc8454125a10a3ad408b90b28043424c28285971d6609848544013804200f4096881d0e9a167453e8f7918ee474c2628467087a11d4197805f0eba1c842e287b522a204947f58ff11fda346c7f9872b06ae0d643cc839900260d941b183db0766159a096c021007a05c411a8939025a41ba11ac23506fa00942ce812d213e425411e909d212e1194466886d09063d1212cc24f04a342642ee9092849f0e4c84f4235846a0084012825904e108d6010859d099a0df40969093041b426484d8eb104f2425a0f6cf4f07ba185a096c021007a05c40f689390b3a04b44b9820d04ea17e2106c1ed025a008401e817112e60df411a844f041908d62ce82d9099a093a0c5c5dd129504b6010803d02e2009409689391d5a008401e8171004a04b449c818b057226441809072831707b4010803d02e2009409682351272062c12883df20ea41cc83e907b08fe1adc57482411e810946010803d02e200940968288846b008401e8171004a167426682fb004200f40b8859d099a24e4128412d804200f40b882db046a0b6c010803d02e224e412782b3057204b2159c021007a05c415982db804200f40b8859d099a062c0f682fb05b60c4e2538e0f1d663aec75c83b507ba1afa17dcc91078209641fd8a3885b7008401e82d902e109d623b8905132109464c885f8849f093c128827485b31674282822f05ab137c85341ed804207b42f5818b007a05c42ce802504e20ae412c84ca857309c427a8569004a1cec5f242b38b3a0e4c5168f5284e3167423742598ad213d439b8be483db062c010803d02e224e42ce827103da0964266802520ea41ec7cd907d1d5a11e47a04259804200f40b889390e1907b6010803d02e20964159823507be008401e8171004a062c0f690b1217242dc5348f4883db248c7d681ed1ea50ace12c8271004200f40b8859d099a39fc4d788b909b20f84745425984e2008401e81710b3a0964010803d02e2093c7d08021007a05c42ce84cd080109663898ee9099a0962138c2b3004200f40b882711272167416d42b3804200f40b88271051324e48384271804200f40b88271046a09d41274271804200f40b8859d099a09c413a8eb51cf63aec731848105f509d62ce822e84e30dac851425992463bca128c24f0bba108c49190ca849f428c49190ac846b3ad44918ebe8317008401e84aa825b1bfc3be89231321012666c859d02b614bc8be4021809228d40104103945a3d12010c04908ce10fc21e8103025a00842a38467068e12e436082750d3a1422010c171009200843a681030a8a119c21e84750b2a10fc262889906b617148a88357212e426436f90a0825b040c0248467087a1d342ca843f0a8e131409684e70eca0d1c1d581710a8a1aec8c084a70f32429471a8645214d04b6233843d087e151c52c85090aea062a081c049034e0124407832d08ce1824277405f80663fb2010c1030092226411a817108ce00841b6834709720eac8e984c50a8a1aec8c0805f06a61e6202fd0a502d604b41cf90a680430124081824f04a246fc010805e84a32264233824d8d3a14e446080f3002a0c4c28c805680bf040c02491bf049a0122010c89908ce123c24891d30876046c1a385250f96024455b85190042017a127c467031646fc52c824f23a60d1c27386aa849f1e541e985730935093615991d28317119c21e91d3091e1244678811b068e14940c541038092203c44c823502e2119c1268587237e11d40d382511726093c2e286cd22a245d412c810302d612c20d3c467049a18241e38801034e474a12cc475101e0cb4304846706ae0d641ad83d7068e2004532827523a5093e15286db0cf228a43c081010476145454a87d705160b52126c36d07820d1a11acc77009108ce3948dbe83d3397c72d8e5d13ba38520d9c5431969069e2a48937026a16141a3818b803a02420a3c5d11306009a09cd1a9240904b622b8e4482074464870856f1ed101be63e806f0ee5028634181468093012409d81b30271012611a824d014242cc84c8103217a012483b812d0bae062c7a6412da0ee42f44c2823b1e99012611a80a1020642f40b59099216643346bc8129049a04b40f48e3b001a3ae40148f4d12de328c484811d128e265416c81a709a2131c1b18365046601220f4c5d7078e))))) (q (q (q (ReplayFast.packedGroup 6 0x4e483a415f809e00241bd84770b1241dc46b822920f61bcc0af41279d5a045c83b406f809e0024037859b0b2e41d483786f306c22a4c7a0406f809e00240378ead20e241dc83a906f06c2277483c84cd20fa11fc8c586b920f638bc11487a7043d01be02780091d5a41c483b906f0bd6128c83e847f0f1241e455c86f31e8201bc24b404f809e004c093821d16e642048448eaf0c5a3e72093c0090153004c836404f8012049c00980a912a20434836821d23fe07e414b8343043e02e41c7826d0126023c25d804f004d02a613085970b36163409380130b8a2314836821d23fe07e45b98297045a07bc129838f00d6219c04784430a5e02a444241ef8c0e43a2093c013024e2544836821d18ea2e54564809f02ee054c0ca8288824f004c130858d024e07bc10e8c75172a2b2412141efa1b643741f58f56824f165c009906d043a31d45ca8ac9013e05dc0a9812703ba18d40f7908084c3004c0e4906c849f0ebc1d88e3a848f165c75b90bd1c721cfc61d42459cc600bc78a42059c12398a100c38b1cc507c671880291d5d07961d8802d03c9018e11d806302c1079600780f10eb5057e51e88a9070a0d3c2b1413986c21774559890300020aca04cc44d0941008609c8da880130084004859b107e111411481d90132057c128885f16de1e9c0f2415f813200242cd802102be093a0f2c21f033e0c44340415f888a059441f81870452166c84b90990b8a183c441888d02be18fc257863516de06946f4909282bf17fc2da87070d6a2a6a04cc013001208a4010809903ca11140b2859b02be07c410084230dfe42e485991530fb220ac3d38945043e38da100c3610bae0d7c4998f5283e342c40f890c282bf0804102886f0dfe0d84499815e840b0d842d28735040a08b48f186ad08ea1ad45e18c4e840b058447b87d108ea21ec2df42018eda2dbc12541e58b3604344a88b6f210a07c48474099888a05942cd80990dae15dc2e28a2d047a08040f28f52840314ec2bb822d040242fc0d58eb68403171444187bd06c2240c2db84750c1a2d2204cc44502ca02620f8c59b04c1026600985c504ea0912004c0130132002410a8250801302640108009212e427484a909f0b923d120d1c0132101026601080090132175c0f881a3054e04547a9835f1e95068e21185d704960d7c0d141f1813200240108013021a04a48479085211a35448438245047a11fc21687f710b644d40f8886d086210d41eb8201040a232c466850b088e14d451c88370ee23e746dc9153050a0d8c0b6881e813300840048247053a00840048099048e18142e291510dae0a1a159c8a90856294a143c129050e42e485882ab216d0a1e14381a3a186435486590ad06c2068a14ec29d054f42e485890b713623d2214ec5c522a204547a98287847a307c15b90c084f7430c75f87692159091e00985c5048b423c8428c15210d026601080090026183c42481ef02c6091c04c4215a12a420408a8f448413003c1bf83bf0776429a03ece191e9625147a640098042079c004807d04a2425442f8735099a0854009815da13a3ac484c90810e7e38ca03ec0090042079c009807d02ba1cd42668209042b0754396867d0c2218d4122865a841338cc84e9099212a1604840415d801217148a1909b1d6230647a2412d9c663ac4204908080fb008403e85e70b4a1cd412e8b8d061a09f417381b1063210e4622407d8012004c12c40098042079c004858b0b1a04b403e815d0e6a075431a82150c7a097432d8209048b200c34641d5971a0c3414e82e701e609140ea81b084bb1cd410a863d14da0fd42a782a6849742942ee90bc82bb004c28289510dfe04540accf4d0bb23d3a03ec12d0012162c01081e70b8a1c848a187ff02b21cd40f2816502ba44e4116841b0c5631140a983f9061201f413487dc82b30084009800902b207bc123c6cd234208d43de83d71a86091c2628eb513c23af2123c58d0b8a45446d4827b216a14cc7a74235a1822cdc85841598042183c424816302b1068e22688a882c70a1c16a83df022e1ef485e4159802607ba096c0090042004c0ac81a3025a1cd42c581e702c618d410a87e50cb605ec185824b1889058e39a81a5171a48f4186817b04fa058c622412d825a091a0d1c013004200240ac85c50b12068c8a8812d03de07b471c8e0f1b5238f20f6c00f053615720acc13b094e05640d1810d0846113c0f4800f0a1e0b34416849515061134458912683d338ec2ee8e3483471cd42c585c50e42450c0f287ff02ca057489c822d083631140a983190622067a0aec165034a057431a8215226a1f945ef4159894e162c28285c52286229444381ef001e07a419a84750ab644e411686b30e4e141418989c71c7900260108013034617ac266812d046a09744a886ff10de04540af816502b2055c40881ff0446070c39c81ed00121fdc8a882b282bf064c009895102be1f6441b82b38eda36a47a7425d899a08d42f587210ffe09740b2815902ae07fc11181c300121ce46ff425d945a13341594235802608d4123c9510dfe21bc2fd85ef001e27ec41c882d0eda36a454190ce846b004c51681ef0536221c0078e1883df421c757908913ba422a0d1c021034609742d28735046a09f40f787f703ca05940ac81570446070c1728c4483df07bc0f881ff045a05641238c4484bb) (q (ReplayFast.packedGroup 6 0x38ec71f8e4309ae04ba063c02d10ae435c2c090cc817b422484190851c620e1c84840ad876200b4078409983920262053c4d70649026604c80a720f6002483f907118a241ca04cc0a7015a002405e8009013237ec71b802321450266004844d2126026404b8e42815b029c00480ad017b37d486b90b7215638fc1d8802d09ae3312056c009094e02b46fd8e371d6a428c1ef81d6815b129c00480ad1c1e390c56f8e34815b1134004800f0e561c5c3c140a7834600240099083210a4244052cadf1d5d013e10e80c72159002600481cd009d01be10c8e3c809f0024009804f039208748ff8c750e320a5c03780a504a2043405385dd146e090c2278ba307be432c1488f4c814f09442cb813b092a42941218ba304d90296037804f001208748ff829703921c6463a80130b8a450c05280a72102001c84c8f9f075e00cc121879904b22e8c262878a814f0024027806f039217148a180a50b2e004c35482551d5d0296849821d03f208b48ff82970392165c003801302c205940a981c3174642ac852826d210501be027800923fe0a5c10e81f90392165c2c6858b0e3231d452780130a5603f426a87af11da027c221806f04a2141408681e9001e092c1b080a5017a04dc37c83d70ca618ca037c04f0012293c38c81c90b2e001c00985c50b122314415884d014e424c0379080814f002402781c90b1220ac2e291432442293c38c8c7501fa23b4221821d0a5602b401b81f9045a165c009913902c206940b281530212044c0ea824f067201f43bf834f014d075600982352115042685390a51c6a2514841406f849e0aec1cb84c5087e11044c6844308ea1c9c19f800f1ca239347258e11244a10bc72987351c9d013e037906f00260024027806f0212165c12890930422166c2c6858b0dae083430281d50252427c155909c8423165c84b410984a2424c8408e3300cf00b4033406f8422013c2cb800900de042423b86a902df3b2406783af1d95056612780cf20e904260378211009e165c2cd858d0b16002409d825d02b20d844a982610bba2b4422781290bba141436b8a870662075441a8839146e432c8ba88c90ee208f435b9153111621b434b816f02da0a1413f8485021109861b089530dae1aa406787bd12060ebc23a867315fe04a486582ab15a105660ac8eb684bb013c03782110012093c12e89ff03d2033a12ec597049600242cb85c522a2098471c803700cd056612586a880df013c10880090b36165c03781590b1a162c09d90a5092a09b40eac1d504b905662cb84a702b108460f78013021a0024354820980263aba0f7c013210506ce2348210809f013c0d9906f00123034266909f03de427430286d704a2425c09482aa836700240278c0d099a07bc0d9820908ee113c0048c0d099a09d42ee824b06c22a1c41c8771106a45d46ee90ca84eb07bc85290ab04db42b44d88f46841300240278c0d099a07bc0d986050dae082483d907520fa26c47a042619e5611d46278359214a0f7c75b420983de04a410486a91d6e3af4155827a84ab3ae40be8eb68413429485582ab215907be23487c504521a144338abc8367004c8368009009e1334847823d181a421c841908d0d6e06cc795847516023aba0d9c4cd0026423c0098f9d21063abc1ef82911e8505f61d780ce82bf003c12a414da0e228b47a3404f8012004c027825900df14140098589109a17148a8806f1e5611d41ac816321060f74845404f802609642828009009e17148a8817d02be05348c48f2b0266117423a817906ae055c1ad81dd0365057e00488d7029a462427f87ea829b0024037c50500de429c3548eb880df0534009806f02be277c759415f8d5241c42008fa0829b3aec35490a880df3e74841908b0066044a027c4690ef220fc2228229029a1a1437884c28013057c00481c9009e07bc302821d03f208b40e4859723fe0a5c5b98c750276004c8428aab2162425410487d9227205840d2816502a608d401a806f048f3d244d890b8846b47fc14b821d03f231d41a18279033d082600990850b2e42c41b090b3106e20ac1aa894507ae38dc1218319073907be2cb90b32162425485a89dd1d69057e009804f084616244268125a146049484a4009809e002483940f181e21aea0aed0a72156160471a40cb93d2032a037d1ff052e31d45ca809f0386077431a8e3c809f01bc10e8c7523fe07240fc8b73052e08b40278597000e0874009909d1f3e425c758815d1e8a25a484f80c7972a090a027c06f0392165c10e8b73009e04ec063837b02be0cdc4f4824b15a20d845478f4c82bf3e9c09c8fa482b342941048e34818f01bc0e48597009e001c0638eb71d7a0d845478e62818f013c0378007043a2dcc0e4859702b200bc06341599f4a3eac1b08a8f1e29031e027806f043a07e45b991ff052e07242c6859702be08b400381ef02b208d41b08261043e091c1b08f51017211348c5809305fe11d40634261a1562a3c7a34235846a216c91089931e9505663b68159048f2b4c5c3899283df0724003813b048e0d840f78e3f151e38620f7c00f03a61934568415f82be07bc0e7802f07d6398a0afc21d045a15dc0b281530b1207bc53c815f0a66398a0f7cfa50ef63c520afc589105617149108721045a24344c9833508fe01f40e18b951ea501be037800920de0024027815f20ee) (ReplayFast.packedGroup 6 0x31c7738e330046424a063c04d0042002400980c70b2e02b62a285891056042412780670159031e004804d094e031c11b8783001e23cc20840f188d2034611484450036024a063c04d0b120534516884d1cc6291470c40ad819e38e203ec72d05e10136010804d059e166c2c68009018e08ec03e809b21423bbc48c407d80120084026858d0b360b3c03e80c70b2e034433c83fd145202f439682f10cd6279c4d887a1015903460048021009a16342cd82cf018e08ec094813b0e42183c5378577123a1dc4446843702ca07fc154825f2272054c0e082d3030e47545d587df02ea240c067848708f60edc065c3b9103d031e7aa8f511e9a3c54145859f0a0d01f6004801300fa04b48508957213101f6026800900420b3c2cb807d018e19e43a38a29001e057c1ea90c4818f162453781ed120d0136004804d0cc2040a026c0210012013407e83bd018e11a48bf40c78012008407e80c7054a032c2f491ef01a228b420886790cd628a43d089e681a33d347aa8f150a523d4a065c021001203f41de81b507fa28b47318f4d1eaa3d4478a81930e120a2c5c2407d9cc638647a58f15001e1582026c021009a312c00480cb0bd203448f7807d0cf21d1c3c0866b001e105203ec589145a20ac03e40d182fe03a446b85a110aa20443df8267028e1b4437d40cb80120ff439085c50b1228b43b8882b1cc63d3c100857d00f9031e27e810c815b43144ab90bc80c70a6c443404f87be273a026c229024606ca020c00f0ab900860318013210a018c010804f002602b41099081000e0134846908f1e863abc84381550482422c43685e90082232a056c21d0012004c0cc81fb23ce2e542c5858d045a09243a590810b8a450c0b0913902ca170c0a982bf03861c6c1eb813080c7018c0108007042602b41539094815b00840318213043a00248f38b95045a092450d85c50b12450c4159095216242cc0b0894502ca38dc0e1815280c70084027800900c6084c330800700121e0405e8a8f06c2026685e85db2189018e00380090026084c2c491ab00c64274850844d1b1204b40358f9e80c7001c2c491ab0b8a45440318099153a3d4c60f8f4a8133435460f90c080c71624415821d0332479c5ca858d045a09242bb816502a6070c1f5807c8043004c031908500c641cc031909500c6013c75a80990b3611140b2817f21623d241b0802117ea02b485a409980c63ad40048a1b00c6002485d80130e421ffc06390b31e9208ec89a897f03fe02647d140c78b12102471b40ad96de42e2031c0ad088a05941148013018e41b47a1801b2102024c2218062818f002406386db009e002408a8780818f02b422281650b36013c0638f410a76263c83e8b6f05be3ab2063c04f022a00247aa844502ca166c3908e6307ee11947a78b6f1ea502b60048013015a41b437980c723421b6c36640c7a0de356c7a040ad8012004c056804f001204540638f4d1e8a3d547a88f4b0f02255c1b087bd089a27844158f0f0671031e02781150012235c7a68f551ea21e040ff87010d9902f686b85db219102b63a580130d9a1c843cf87711e863abc22c9080809f013c00380ad009e41cc00485450b3604da056c009009e02b42a282290026162405e906d20e241fc83b84d713d2294c0a88f9a817b0024027854501e2166c516814d017a3d347a581391e8902f6027859b018d02b600480bd1bf6032c027883f030e08a40098e37015a421205ec0cb009e20fc0c382290026034426b85e3017a41b40928e2e817b032c02780d10bc6135c41f81870452166c05e812f024b00b4092412f945a386205ec009002602f2092c76b076219ea078cdad009d034641f818704520024009909103ca390a065c0090a8a013c2cd814c80d708740fc81fb05ca01aa04cc8c104d212fc239851f0a4e04340cb8b7a809f002407885450132004c0688125043a07ec13e80090a8a165c009804f025e087409d86cd0b124684065814f09ae27845688fab14a6054626488c0829f08740fc81fb05ca3ebc035c9a304d201ac121412fa112423484884d70a0d013e10e81f903f60b9413e80090a8a004c84190ab215e429c852844d0e121b34283889109b6199c7d086b71346013a068c0d1001203c42a28099002604bc092c94310920492097c0090a8a05740a7859702ba00242a2813b0b1220ac0a890d715a230ec26b8139025d054622689e109ae433486283af0a7e42820a7c597006a002409d80132112421c8468d51212241b4384894309ae0e34470888d239e189c44286e523563e741d6827d0502110c22584470c8603cc557831510fe22dc12d814f02a21fa45118a1302da06420aec0090026420c85590af02ba075e11381d5832e29c400d815281e307240789073001237ec09bca2d1e9103c609b80f103ae0752097d09d025e42620ebc4d70bc603440eb86f31109075e2f185892356183c4248ca122ca1c8426b8885145a27848ed84491b0e43241d78a531062000419d84650a2107560788137013203f4855815da0e211340048545214e23844428fa1098a043209bc09901fa03c400490bb215e435c866812f11d613147d7810d81e61cc455740fd844e065c0ad40f183de031e009800907060724009906d145a3d0a04cc009002602642cb80bd018e38dc85190b32162003c5599094818f15140ae824f018e))) (q (ReplayFast.packedGroup 6 0x56e0e383a682ab073421e858707fa11d4213858907ae20dc374409386b600740ad809302a9056e2f583a7074a13d420b83fa82ab27d420683790ad612d43a286ae812704ec0e683fd01260b1c22185ab2049024e23487c5012611d40ff86bb0b12460441b8ae306ae40ea0a8c7b700b5049e35d91650e924092081c20720c60fac79e40d79e6e206482f407181ae004482583af1d3600c403840d79e5e40ec8228edb207e1e6c74c40cfa086176482040cb9e72176479d40afa0ce41a2052c5a90b262b3c2ec906a805700ac73c80291c3d00ae01589d680e702940c28073015e424c5b785e90e42004c840801102a2078c74040af802602bc2f480cb02b6040c06b80cf02a9040e036875681970fac3ab80cb1e8502be3459083002216240c891ab0206197405785892356356c7a341038aaa42aa06bc191210d032e0a8844d1ea102be221822108bd01ce0528185019601cc849807d212901ce3458013015e17a403984e1210a0be4067c16b0d42282a039c009007a01f484280110e4242cc50e8a27134603cc0ae8b95102e01ca057c013007a1694851908301424294853816d002200f485780092156221c3848b95039e02bc09389a302ba01ce04f83ab00fe01cc44740cb814a06140659093212a38cc4cf800d0205032e05281850d16004c06580cf0bd205e406b82f91c6e42cc1dd820e82f30024191817916561caa0bcc009064605e471b8589063a3ad20bcc03d133e3ebc7d58e211f4e1c241dd818f111d033e01e90a3215e38d405090a5214e0eec0c780b32156164c34d8443008d032e0048323210642144cf80cb110d02960c281790026033c0528011007a281c62e8031032600f4760891f012d064e864909d0932435a052c03d0149033e0098179030a064c004803d019e42140088cdb110d033e067816d8b261a6c0db846108b612440b640cf86f6033c0088c5d00621a8c75c8eb11d823af453f83af0166157c19e8085030e0574221835b0eee06ba067c0cf2101064e009837b094e00242564179830a05e400981930332064484b4199832224bc7a54193807a0044052d091014a42020c8cca12302058a0bcc185002605e484a90b1070242120bcc191212e4204758816b002200c40bc41918322421c75b8011006218920c8c0a1019d0616004817081f3230404a80f9054505e63528ad882ef13f4079809c82eb0eac0ae416f905620dc27e8441087e11d422183a282bb03cc5bd805900fe057206bc0df04420ac4234877901ae02520b6c11b06ea1a9a050c01102d60b043e787710141058e0b588d91309057e1e3832a82bb066c28c82bf03f5053e26b814e82b7164c098407d8bd201f2046c59d01190566719802b1f3d05561f58f4a82a716842cb81790df6194436885ce82a301843238884829f136c7d0414da472140a0a3c0dd0db20ba209bc7090bb6061435d41318bd244da062d081211e3d0c84680c5210d049e1248126825f17b4265412d813e070c0ef4127852a07f2091c17f188e03a2056c0ad0b1104261a6834b06e22942081ce3305de3e7a065ce3100563e72056c72b0259023644c82830f8101de1b38e3e809b01dc7a340218bd216848e44009809a47fc10e81f905ca0024010806b03aa0a8a010c013011a42040098009004201340e4808d0e9647fc10e81f905ca08b42bb816502a60afc15182cf02050236046804d23fe08740fc82e5045a002405682a3057e054c0b286610aed02b6046804d004208740fc84d523fe0b940e4858d0b16002400982cf051e129c2a29093013e093c0bb877f02a60f5c38d8258811b01348ff821d03f20b941168009011a0a8c15f815302ca05843ec857703da1d1a046c04d004207242cb800900260b3c056404d809a068c009804d20da023402680210012004c3a580cb0207033c84140cb8026032a067c6a91d5d032e167874314de3d0a046c013009a41b4026808d0012031e009874a811b28b4026805580263d0a026c04d20de01542cb859b009a008400486db011a031c065816f1d8d032e3549070818f1b6c2c68ead0b8a45447a090750e4a01f4091408d80aa013400486db0b12165c010815920e20084167810280ab0134837804d001201541618589109a032a02ac04d20de01340048021011a1b6c7a087210ee2042406383d7024e1cb42f491e1074a259c1d5845d0172024402a80e902ae05948a780cf21c9049e3768eac8213013400486db16de3ab408485c522a21c92084c5a31d5a17142d69078811b0134046810900121b6a091d07b136241f2084c589020707b4717408d809a41bc046804d20e200241618ead0b1221346b980648197049c83840c78b8a4544088907c811b002401080c706160c1c009819f02b613f4046851a818f13f42d88b250241013602680210012004c06380cb1dce42848498eb10062040c2c5858d0b36183c84e9099040622343848a53075e131426e85fd08823e7c31f86710cb1040e0048ee70205032e01080c702520134004813b0246165c2a287210b12183c3d187710ffe213444681630c0a042411d8a6f02c244d489c827d05a605940ff82a904be07040a98187024a10dc8ea876f0fc21fbc0ba81ad12061ef4067848708f60f640654125921e09a407f8a46821304247a34123809a00242a28021009a28b40a681098d52398a063c04d0012) (q (ReplayFast.packedGroup 6 0x7c0c380a7206e024c81a40a79f2e3e4c0598f98803f162c01f80250696007c1f94093812640ba012c03f004a022402285a5088600fc2d089390aca171c81a90330f021b6c5b6902c811300fc0448025014e1cec13840a7807e09c42b484f517c9022602290270b4a01a482e847f0b42415401f858b1272009481c905b0112216c462886d047e3cca044c93920723c24221834b06b62ac47994069a04e169481a80450b4200fc034902d1d2a11fc504883511920094819886d047e3cb2034c03f1272408a022d02b002600fe0229085008a00fc03480a7007a4242034c0a70dae169401f80450112423c03490810e9617144c28c15045a31b483640a7808a029a044c089008b168402290b1017e00fc0b5803d008a01a42c580af1bf625241b09094815f169401f8045015e02fc84a836102d642e40618aa5062e1f1a061c16b03fe030c3ec8a8d22a608b40fc907281870d8406240bf807e00240228fee815f00240434045807e00240228087802205c2022c045007e00242d28ff9015e011401f80690b4a16842c580c321860d840438443018a1f3444b80be818b163c54c40c3807a0ddc061836108f9030e896912915be3c02057c0450b4a427a022c03f00d216942d08045014600f484b80af20de08f44c282151dcd02be47e8011212e064401e8ee702d6163c658816103fe1dc4616844301da2afa051c0091fd5011601f800900d2168423f80a3015e0d8460f8c25105e20d4221918110f645d446480bf018607fc6fb87510089030e0048abf0d6a1a64116823d03f23f9a05fcaa502d607fc2dc86b5157d02be051803f0b42163c0578009007a3fc2057c009064e3fc4008899b1e96280c75b40a388fe00fc00485a1120605c401e80a3218a1b1485240a38b1e028a04ec09d110d029e01f80091fd102960048feb007a428204ec47f0669021e2c78760807f409c8158069010e027481285a50b42163c7c69035205a11fc74a8c1f106a468421a8f09098a110c8f083a707ae0eac8d988f11c522e9401f409da05601a42d285a1204a40d48168e9506c211fc01788cf00220bfc01f844301a1024e2ed89a4810f40a481590250b4240b409c902e80d301a48158069010e409481985a1205a16941819034810f409c034c069010e02262d09086810f01a40048fe900d205ac2d285a1018901a603490b700d2427400485a50b42021c7fb808906c200f40b5913117ea3dda044c009203a00f48954087a18200241b090d50d8a23442ed808702d63fda043cc1f105e460423f83610012270c47b8045045a2a940ff81f921cd01a62d28069010e11340c2801102d602241b08623124a06040ff8207045a07e483e408982d616942d0836e810f01a42d28247212901a603485a1216102162f180a680d316842d2800902e2163c84b90c3002211fc0348011089a21843178f6e80d311fc12080c300d218bc775407189f611043e084b3093615a42a8406584fa049200cce95204e006403281a723a613140424065a0620f9c796902f098240aa02dcf8d1e5a02c4812401980b60064282806501e601c404e84c5010a3a6c74c8e9d1d4605f475040858a0a16244269029009e29ac8264071827601c40528e9e80e31414049902a80cb141409d8065010e0b8a032d02b0126101a00dc4690b261a4434d401980ca168c02d813b01120cc453f80f30bda0274653859109e6021400c801b209a01c48234019810201fc00c80170236195c387401b81e629fc282813b035e016415683ab079e006c20e8027016e482446084430d52157c81e4089827614b4043c8e520621414813811318ba40f2032c05b010e40ac09d80a501120192052ce9b07223a740648e608113020403f8019002e005432b85d301ce09a434e86c90a3211cc2938b7a80cb03cc09d81af00b20ab41d5801b017e14142c4884d204e019482b903d0be2416a043c505027614b447282ae80b7016c0bb80870276022403f801504d21a7428c844316f60eac05286ff0abe40fa052c0af01f6157c74c408981e606bc02c81870756022407d902a81133a9475180eb1d41021e02d81770112020403f8019002e005432b80870ba6039c34e858d0d921a3a044c13b00b605dc0798059035e0ab41e4801b030e0222042c0851d310226815813b0206163405f80a510be022200dc01b003e060c13480e72411029609d80bf0206163404480cf019618c40524103817e168c2e686cb0205016e02d8081024e035e2c3811f08c6035c08d40878032005c2a1405b810e049c0e6805b0786047c06b81ca80b704ec02d8151037a3e3481b902f126a40ca093d02b080e409c09380cf019602c42f741278b1220dc81883e710323cb2044c089204d040e2d185cf05ea007428e40898d76460408183eb15c63cba043c13b010e05441e18089023e40ac20380fb815e024a043c08707560f0c04480b9004e0d6c25d85872056049c057c5d710be033c05786ef019502261e181cb0112035e4b38c3c811340ac203808907fa024e81380931e76410c3bd906881270f9c06b40898bd613d40b683a8810f04ec02d80590596061c07d819b06160c640ee82d10126009c044808702aa056c2f583a502db0f5c06bd02f1822162441b80d7209a418440c8f3a81af162441b902701ae17d43de85c282b70c840ad858f0b1a1a1c1fc866f1889) (ReplayFast.packedGroup 6 0x40d203dcf2d09120294816821311ca03ac7ef405b972a040c4fd8e2911ca03ac7ef91ff23ce075c17280e0800302ec81281030f6a1e8c0f3805b041e0004008800f1fbe38a479681cd1d2a075c81b8613054a03c42bc81010a621c7c8199035019a131438480e5020a01ec060405b8176016c815420f8206243474a4109913240ca024c0bb09c624d40ff80491fbd02768159033089a0274084853e813b40ac819844d205a01840008011013a3f7c81a859711ae03a42d181ff030e40bc1069037197613348148aa7206108364f18709117e22340934203802a06ba0b1c1ed1d29002e00581628047002c011420180160f92027c00b009d02b600580ac80cf002c03341f78016271a0fac00b0b0107b600586a883d3002c2dd41e580162be20f1c00b07d50786005833c80db002c03641df801626120eec00b131d07560058af6808f002c02341d3801607da0e8c00b1349071e005877a838b002c65041c1801633320dec00b093906de005876a8367002c0f041ad80160fa20d2c00b190d018600580608343002c34f419f801628f20cec00b14dd0666005872a8327002c4f041918016274a0c6c00b0e29062e00589408313002c41141838016223a0c0c00b0abd05f6005891c82f3002c2e341778016250a0b6c00b0efd058600586cc82b7002c3074155801618ea0a8c00b0c0104f600583968273002c2fe4131801617fa093c00b0c05047e00586ea823b002c37340698016246200fd02b02e20674196865d0e3a01a400587210f9e29dc345865d03fe38a48178c7708ce203c00f818f0d9e197a08ac00b03e9043e005881a8213002c56d410380161c82070c21d0485036e070877501b5023e111808e807700ec81840fb81f6411c1f1904c81f70f9c1ef905881ef002c2bb40ef801614ea076c00b171103ae0058c5c813b002c04e40e780160cda06bcb7d108901ce005807281ab409c81a899d206d018e005806281a3002c50c40cf80161712065c0f3118209a425f84730ad213ac56640c3a30202fe00586ba817b002c2c440af8b46164c06f822119760bf2032c1ff00c9026605780991d7902be75c80c318ee002c06185a91d2a02fc00481fb03f205c413e822d017a1c2405786bb0c1e17142bb889d239e450c0b3813d0dce44e405985ff05c2102c30588af0389032601986bc8187030c063c0131d29030e74a80c31d61031600880a681333ac444c800b1d2a00240b88eaf18ba000404c800702e23a540618eb31d5e398c00585930b8a07dc19e915102ca0d6c06a8ebf01de26242d08eba8133000474a80c31d5e164c0988ebb013205bc59c40998016026474a800902e2164c0988ebb1d82000412285c503ee0cf4462816506b603541198ebe818700240b88eaf01423ada05fc1ff015e02f604c8ec0816f002c58840af80163a5400481710e12255c09b86bb0e42183c41b844310fa1dc48e7843f087a19a426284750952141c372827d05ae07f411680af1d9e0d5c0b09139151a0d64201836902ce18543a9883a815f002c09b8443087a10fc26285070e12183c8e786e505ae1aec43e866909521d3c23a918112ae20dc004817108a22b8c5db818d031205a40948eb1060a0d5c4288358814f002c08740a58016240a04cc0251d29024e00584ce8113002c443403f814a409a01ccfaf005e3b02015cd212051007e188802a80070024001400b801600942a283fd0bae00e401f801f001602241ff8a288113002427880110f0202ec33c85d70b42329c05e8089001213c437b89110cd61f643fe80d70ade0fbc32786db24b618dc3a081a5171a192489c4039801600242788099003e024c01f800b07fa1694044816b0022175c1b082c10dea1f3c3b88897238a494c2db8ac10071024e00f800b001213c404480990cd60d840b58bf50f0100fe50d800b001205c42a2801f065e002c053803f015e16cc0498ee0815f004477085e10d12045408e88fd0bbd029e2a2801f0016029c00885d7017a02243c09161194e0262053c545003e002c053808881570eac18740a78022175c31784810f01024e2eb80110c5e12042f040899dde029200fc0c70017024c00f8e95204e002c8128089205640bc2ed903701563e3432a8501014e196471440ab811240ac8138e95001640942eb80bb1e5a016c61f84810202408c3d1890d0156004411691e702e1029e81785db206e074c4588361089a40b455c90328017007c005902b011340bc2ed8079839a40da005d027001640dc2ed902e8017002c00fc0892051002e74a80a7081e10a400f8079199e175c47988cb00160f141e081a1206640b405787270e6a300481a40af8852007c63d839b17c9002e74a8429003e01e4053840f0016218c2eb8937015e0d6c1d080f709d209aa057c3470886356c79640a78bae087c1e3880106e20d1c1eb82571e5901e603c8e29043e0f1c49b4079801a05c41be82710e7601e2049d0310bb240ba022c5d915c100ae05b852a804b00f40c2401f807e004c81385a5206a00fc049801f008a19042c5802b081e0092015c6410b16383400685130056074432a81350211024e81790290b4a00fc02290270b1617740c5822f1d5102262ee902e803f007c7ef4069801a38a2012ce29001a144a00fc069205200fc0449027008a16942d0858b004a0d2c1a6810906e20eac1e2828d0caa)))) (q (q (ReplayFast.packedGroup 6 0x3cc02e80170096015c02c8197021a148402983cf09ee2cfc0e580cd0172052c022869c80a714842b683c30a05012e00b800901e62cfc00a869d04d2110c0ff80e52065005e07980170096016200bc0f3002e15a42908acc802f0eac00b819501e62cfc00490331d2a3cb402e8031019a088c0e1813305e62abc4878231098a200c07f82f7079e40a4015841f027a18e4423884b01f61e148d08075204e170c54e902a8097005c0ca80f300123a5402980151922023c8148133155e1314045401781e606bc5bd809f040605ec00b807f0d3a055c099804b0462481a02ec05d0b3a03f4625812d05322abc27684f90eca0d2c25e834880bb167407e801d021a017427b827080bb00742ce80fd021a00c407980e10a7a053414f856d0a8e15242a5830906162594173837d167e196c36a86390d5e04ba025c5690a3e2b32022c053022d00c6025804500620cc402e8331003a01ac15f875880d703cc06d8065860e326a02ec01d01550116198806b08ba118c00e8203013e09a408d84f300772abc15e810c8063002474a90290062075c198806b08ba118c00e80f3008a017426284f30236020402c8803083e00ec487889b00c900ee17582e7007502ae48782bf19360a7a04fc1af08422dea035c69d00d6080a045d02f056a409a035d189003a2304162810d09ce13cc262869d01e6005405c80590236200c20f805d06160bcc0cd8009205200ac032890f05d600ea032c02b05ee00ee31c803b204d017614f80da803b01ac00e805d00ca40a40098fed2106030434e88c1020607fc3e78a3104050196025805d80ca268c02e4065803a01ac07980652052268c40b8fed214e420c851803d0202004485781ff042e088404f90ab020a278c22680aa80cb01ac079832900ca022c6368221102e036406a822d118209a432a805700b2110c13785c1030e0eac05782528117032c035817101162abc487854d17ba07f2045c21b042e07fc19480c301e609f414a809f020a0eac045908d02061f3c03f91cb15c5022e07a81190116141c84841198a0e42ea07ad0892166022e0088ca480cb0ca40798065121e03d406e829509ee0364065903303fe085c04f81050756022c0c3807f035d036607982211182035423681cb00b10336460918d04d1019606680cb01e6037c06a80d900ca015a066c32900d607fc1109033019a1a74221811916f60eac0b880bf10fa0604544866c8233033434e821b00d6066c032810503b607642a681178ff6009a066c06b043603cc101819b00ca0c2c5ab80da8187131455780c3035e033406a40e5a06e04dc81740d5802a09a2066c1af052a0a3c10b807f013d030e2628aaf051e017407980dd19be00740358187033604141d580c301ca429c8579083214607fc110820d2155030e2628aaf051e01ac0cd810507560c640c3805d052a337c1e48065018623041348443097e11cc0e58c6d0caa08b412985c1015f02bc066801124ae1c2c8b281c5216103368488eaf0afe422a061c4c5155e0a3c02e806b033604141d5818719be07fc110817101862b8c846908901664242032caaf051e01ac0cd810507560c640c3805d052a03cc06e8cdf00ca07fc1109033011740ac81b902f041a4092032c06b02e2230413480cb03f2110c3ed82f704a62eb4812902d0342409a02ec01d00d603cc0099029078e017200ec01d11820334035808b00ca40ba045c01d06f62dcc0668e95005640ac81b90270d623cb2041c639022d007607982170436205c04f8105010602e4066808301160dec06a80f301ba007407980dd155e2b343c68cac803b0eac1bd83cd0796007408d834b2432155c2ac89bd1d2a00ac08bc0fb02d903561bd81190106022c11080cd022e13e42a6890f03e605d400e8d9f1d2a0d2c21980d5205505d61bd8119022e15b40aec521079d045e2908503022e498208cc0830116086c10b81ff019a0dec03580f30f5e10fc53f8817098a13cc04f811b020a080c1e583ab005605c40c3813d108a2df481240838436085c0798119102e027c082869d08c6119c1bd83cf010610740f241198d3a086c10b837b00d603cc0c6811901c20a540ae809f02ea01fc1a081e580ae0764013418d843601ac293814716f505d6110821b042e03cc23988170af6027c1e7810480bb01740a3c10503350336066837b0202268c0798817042e027c082811724c205d42b48521028d05d60798013102e0f3c2b68503028f048406e411783e62abc487854d17b904160798104820303cc40b89a303f209a4137809f0202041602c81db16f50406079801301ca03745b988c10a3e32b428140e583f207ec035878d02ba32b45ee40e181e62abc487854d0a06147c290869d002a0162066c013019a420406bc1ed1d5d033603580cd0d3a230421f81ff098a0574101809902e20eac0c3803101ae04f2066c0f3088603340a38aae819b01ac0b88011013200c4262817503190306025806b08863fb40ba818080cb119c22190271fbe40940088e95009640a46a59167022d01160eb810c803340c4815902702b62234412884d144a1f3c8128011041e3e3400c8e2914ea18641cf8045077605448148165205a034431f82cf145645da00cd02720624094008820f1f1a28943ff87a303ce006481a8f2d1c0608fc03281e481770454796407b82c640a202dc07b00b6) (q (ReplayFast.packedGroup 6 0x4837909b02ee473c84c872903fa09f4021811d098a1c2421f84692139006e016801b000241bc01685a3204e00fc36b909b213242743d58709019e22448a184d3045a465c758402d805a0084000802d20de425c8409027001205c464680c0805b00b40f58a35005a07ac0048039204900b601c804d00aa015c8128e950d8e40dc40e802c80af05ac02b83f70411015e0128ec10106012c1f388e880ab422c0099030809b00e484390bf1d6e160c85e40398072013485f902d001207ac0088055214a3adc7a589cb1f4a05bc05e405590e63ada026c04d018607aa026c03900120d8474a8a33206100e601c8009205d00e619781eb009a42f4817803920ed013685e81eb014240ba020c04d077602bc01a8041098a015c055805909fa01547c64059830a40a202bc3bb0381015600480810eaa02cc7d74041887e003c1dd844300820cfa026c04d0886011a026c00f07760134020833a809b0eec1b080590e0e0154860804d024e061c0c780e91fed015602c870706c20d6c1dd804d024e063c409805506f6019202ac3bb0e0e013409c863f024e063c0c3843d087e02bc02a81ad00ae16442d080e903d5015e05780550a8e163c02b85ca80b3013405781a5109a01647d5843f098a13f40db90aa80b30d841ad83bb015e10fc21e84c50a8e06dc02a8593035a19fc02bc4b70935015685284fd1f490136446815a80970024246404980023d02022c1132105010e2f290a0807304a40b581df01de040c05f82390b861f3c43d801106c206840528aa5028a16e424f81bf014d00b60f690288043004c813401d8012408a00cccab1f35003602d90268003010c01680010476003405180190006011200cc019021e427200cc899210203ac1ca8158801b010c0008019001200340b84019800200b4021801909fa08ec0ce816104fa1e7c071826508810066000802d0006010c11d800902e200e4087805902fa077c7d580c91f4900360658198800300b4021804b000210a47ef8e29001a040c02b8f8d101e0064817400d9c5201e42f48a75205e003481685a1194e40cc00e8201206a2b1c812400d801a062c0aa9025040e0422000c0012062012c813802d146a4094714800f0bd240bc1dd8189205a008442a808b011d00060168001113240cc046880f205e1eac81b8f8d22ea0122000d027009638a40169025205e00040238f8d088628fa025d027005a00540d38f8d000240ba016c02d204e424c02580670345012e0128043008b079c0ce8015013500b603d804300ca08ec0c2810f2156009486b800900b2004c0348161017a05f4095908d04fa1e7c01681ff024a38fa021cf45008601347a38f4f008a17a4793804b1e86004407580610489010e7a280451e5a00947aa860503d6040c0ad8771114e398c02182a10afe101492981f71ea608b423a8f4b0e4e31a2026c0451e5a01541bd8171085203ac02680330171024e8e7815a80cf019c719406581e2024c03288990ef200542628323002a129c3b181d5109204f406683b11d5e0f7c84040cd9c660f7c707409380fe024c05a9070812722648418fed00223d1c84990290476024c0be90a5019307fc5fe406581e203542148b0d02e2226403281e7019a004406481cf0331019606a817108522c3444c80b5019a41c4008806481ab10a45868899000b4204849803f191a0012064d029019240ba066d02520da3d0c01e80592121032e11d817d028203da030c0cf22a22c5c57e84fd07ae0eac1ac806108ea44ca061c0110125030608187cf001502e600a8b0c815f27bc0d240ab802202fc8c0818f0776011c0a486650305029e11e8262813f06e41758dc50881010641581a4805b00b4020408f8b2e048a045c31902a5020e012897a81030024164407f801240a203ad0ad00663eb2035c1092049019601980a680bb000481440598516067202bc00d09c9014e004803d03d5012e0098f2c808b0024796403b805e0222018c44d00c100ae0048fe6803b08fc0874017890205e200ac04500b20114101802b003a00ec022809f002a2dec290811b0a9a243c00b8959057a08ac27b869d08e20f3a00ac02b008a2dec01885730ad6187c01d853d078e005448780530d3a11b4025812080a7011410140158056011430f81af002e00744ac82bd045611b400a869c807700ac00e803a8057011404f802b09f2005c00e8053026a18841264053808a2dec0158501013e0572015c0f301ba0174557829905260114012805300ae005c74a804516f60f1c015805d0756027c0d7801d026a11c41a283410ab2155c55b822b036209cc13b80651bd610942e84065810640a202ec04500b3080c1344053808a014c02bc2030d39014e5578299052603cc06e8045013e2dec00b801d0a4e014c115846d02360f3c2ab8a3880a701145bd852700620894239856b0241012e1848307002e00c400e822b0199011600b8065003a03cc06d82bf053e186c02983ab0062007407980db057e0a7c01286d704fa40a40158045098a037456685590ad2012c310898d1e5a40ac08a803e809703cc00e803101b609f415f829f004a014c1d59029005601142628acd0ad2012c1e74053802e03cc06d82bf028d012e0188017003a03cc06d82bf053e009413e856d159a13142809029005601141d58146808b04f442490230ff240aa00bc031003a) (ReplayFast.packedGroup 6 0x3c01f8088801f40bc00e8001000e006c812902b001e3cb200ec00720523cb4000902b037a0f7c74a401b8002006c714902b0276021c05e80151f1a239453c401b8276021c20c801b0776056c08180b701a222343e78151028a097c0b9401b806a000400383bb14ea0274000902b03ea0eec52d80b7008e060c605895c801f04542c681e2800f409c0008009004242547589081191a02f461c8007011100360bf84452065002e00480130645001e0148f9f002a38ca001c00f000600545eb80070046390a003c0070012000c00a8323001a135c00d815b020621243e781b71c4e002c71c401b801a135c00780df04fa024c08f87070442164c8af80970019003e003800d0006002400a8323001e3fa4718803d2122135c1cc9088801f00245038ff71c7e00f41d8800e800f40940068003002a001c1918e29076200748138bd70442062481b902d010a1b1422188092069001e00a821d16e6001c1d88e28800f001c00d401d80020274813401b9c52003e00786e30062435a006c001210a428c0018001002a38dc0d9909507be3ad2001c0010006003400290a3205642d40048fef02b600f442490bb06364252002c005001a006c814807f1fda420c01e815b017a42bc3d891ab029e10d48d88193088642ac636822101be0b9413e80f9006e034a00dc00d000a000c00d80e72115006e002800d09b200cc07385d4800b0034001801b002640c481484d913aa3a52001c003001a00140099028800b006c002802080370004009902a801b3e34004812a800b136402780c680070004001902b20523e34073902480070024001802502e2004484190911d5e42040009085133a01cc8474003801204ac00281030002002409580730a1e017c0198075007a428c0e890ae8003000c302802b001a009400f802f025200e400e800102b6040c0f6888d0ee200b400d8011016e074c0f081ff02ce05a41ae81f9045a44e40d480b5004e42bc855820b0e12475c0984027805e0034015801b002200040f0835b03a6059419780030f26009c14d80ac805b00ac00681030f9e000400e81df249e050a00dc00d00260004001801b0f26003401781030f4600e47ce8073211e279c7a1401b807200bc0f68042800300340178001005a006c054402d805600bc0818001000600b42f4803902be41b4008806107d900b601c800d005e0094000907f0f3641c200ec039001a00bc0128001007600b400e907f1f36010483883df13ed01060168049007600040168f9b00720034017804120fa040c3d189e68083007c015818f000200b4717807d000500b6016803b005600e4006813b008206440954041801a01140098040808b00b401d802b001a00bc0e981e102ca0d6c0318027817a20dc00185e90e5a1b744b387af004e1ebc00185e9005e117421e809108ea014422a8358808300b401d80390f0e0222016c00d0056000c008802d027e01cc020804302be423c0ee8f42808707bc0064041807207b4017403b8056003401d803f802a00b201dc089002a000c3c984a6807302640008eac805f3ac4015802f21020044000906f003e02d484e80ab1c66005401d8f9e805f004c006401fa1323ae4006802b000607b485387931f4e00bc00980c521110036006801f0006409c0b1810b2051007e81380390006007c74a81ed063e40a201cc0392049007e8138039005604ec0018429206a4094035889902c640a40af8071003d00e6813902d018600ae0b88009146a003601580151f1a40bc8138e95001a408c0f6805c805b004c4cb402b807e409a00ec64b1d59006e717804120ed000e0168c770006006c01c80530056007493081f908520874586800d801a409201cc02d18ee000c02a802b003a28841de8003003600240f58039013206d40dd81ab07ce2e6c021801b07ce007401581f903fe07b405b81e90bee429a021c01b0e7a011201cc02b003642a40f68098800700740158c6d0072000c026804300ae436400d80cf114a00ac0258a250ee202640418789232e1a4c0fb40578056010c025801b0006013400481eb0026424402080111c86015c00a8839013224ac7d74043803600ac001804d001207ac02190c900b2004c8468041002238fc02b8015107202644958faa80b3010c00d802b0006013486a80cf114a145c04c40438036000c0268043017a20dc02b90cb020e3d3202bc01d005607f404f801b05ba11d410c8098809b431c86990cf0087007401581f903fe07f413e813722ae141a01cd031039a40dc00e802b03fa027c7968e95003602f441b802b003a0f9c202847502220b7481a402b80560004811402b803600040159079002641b401c8011002a3e6c75689cb1e810076000801d0086408a00ec01b003a07ac0008043045a00f483c907f0afe3ab2021c01d0086015c00d81eb009a08b407680bd019e040c8a185c3002205bc04c91970711015e0268043003600740f5902500ae026405e810302de24ac7c6405780224092026c01b045a015c02690a9092603b2026c01b0086035c00d8057045a0134863887301310136026809880af010c02ac01b205240bc81288731d2901366ce8102808731dc016401d805a165c0e4801c807f40bc81280411c510076000801c8073006c000907720da0104717401ba13600fc813801b045a15fc758401b8036409c01f86d7213e))) (q (ReplayFast.packedGroup 3 0x5400e812b0322398a001c021003e006400e8002803304ec0758015003a04ac05880188043006c00fc001210a00040088103002a289a00ec00f002a0072002c013001d000e0018011017a001400a8e35063a3aca001c32f0005005e007832f02c2468408187cf007a001c00f8ae303fe03ac10281e3002e2a742c6844300ee1a1c1908094803f006c00880cf22a202f409d80eb040a01b42408a0f063a01ba00ec011017a00f400f8c39003a3b0200fc0cf22a2001c73d8f15090201b410c8fa8803b00440b091a1017a29e400386d30489006e0b091a1001e00f4848801b1f3a001c3698f428037006c00a81f08037) (q (ReplayFast.packedGroup 2 0x67c00640018002002a002c001000a002e0018fef001240aa002c00500063fa40049024800b000c005859d0009002e003800b001202ea005c003000b004c7ef40038006002c253800b001e0014001801703e1003e00080031d6a1874005c00f0006002c0444003801e004c00f801b0276003c00f80110006) (ReplayFast.packedGroup 0 0x302e200240038001000a3cb40e38481205a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39125 : (runProg 6 (evenMask 217) (s39125,get4 s39125 0) p39125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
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
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h50 h51 h57 h67 h68 h74 h85 h118 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u99 := (R u68 (R u67 (R u65 Z118 65) 67) 68)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39125 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,Z7516,(R u1 Z4 1)⟩,⟨Z1311,Z5069,Z1311,Z1311⟩,⟨(R u48 Z2032 48),Z5720,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2757 u50 50),Z6698,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R u68 Z392 68),Z3763,(R (R (R Z7643 u21 21) u85 85) u99 99),(R u68 Z392 68)⟩,⟨Z1473,Z5220,Z1473,Z1473⟩,⟨Z2204,Z6070,Z2204,Z2204⟩,⟨(R Z2994 u121 121),(R Z7078 u71 71),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z735,Z3886,Z7763,Z735⟩,⟨(R u32 Z1633 32),Z5382,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2341,(R Z6314 u99 99),Z2341,Z2341⟩,⟨(R Z3154 u121 121),(R Z7161 u71 71),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u68 Z1034 68),Z4776,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1875,Z5537,Z1875,Z1875⟩,⟨(R u112 Z2484 112),(R (R Z6480 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3372,Z7403,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3620,Z7566,(R u68 Z185 68)⟩,⟨(R u74 Z1343 74),Z5097,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2071 112),Z5760,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2818,(R (R Z6934 u21 21) u85 85),Z2818,Z2818⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3816,(R (R (R Z7659 u21 21) u85 85) u99 99),(R (R Z533 u3 3) u9 9)⟩,⟨Z1515,Z5260,Z1515,Z1515⟩,⟨(R u48 Z2247 48),(R (R (R Z6122 u21 21) u71 71) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3035,(R (R Z7101 u71 71) u83 83),Z3035,Z3035⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z4355,(R Z7793 u99 99),(R (R Z775 u71 71) u75 75)⟩,⟨(R u96 Z1656 96),Z5422,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2376 112),Z6392,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3207,(R Z7303 u75 75),Z3207,Z3207⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z4848,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R Z1918 u97 97),Z5574,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2602 113),Z6526,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3428,(R (R Z7426 u21 21) u85 85),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z262,Z3658,(R (R Z7592 u83 83) u118 118),Z262⟩,⟨Z1380,Z5138,Z1380,Z1380⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5816,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2841,(R (R Z6980 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨Z622,Z3847,(R (R Z7675 u21 21) u85 85),Z622⟩,⟨(R u96 Z1548 96),Z5291,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2285 112),(R Z6156 u71 71),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3075,(R (R (R Z7117 u21 21) u71 71) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z897,Z4609,Z897,Z897⟩,⟨Z1749,Z5456,Z1749,Z1749⟩,⟨(R u48 Z2409 48),(R Z6444 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3255,(R (R (R Z7332 u21 21) u75 75) u85 85),Z3255,Z3255⟩⟩,⟨⟨(R u32 Z1206 32),Z4915,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1951,Z5620,Z1951,Z1951⟩,⟨Z2668,(R Z6592 u99 99),Z2668,Z2668⟩,⟨Z3460,(R Z7455 u99 99),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z303,Z3704,(R Z7614 u83 83),Z303⟩,⟨(R u32 Z1425 32),Z5167,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2168,Z5870,Z2168,Z2168⟩,⟨Z2959,(R (R (R Z7055 u71 71) u75 75) u83 83),Z2959,Z2959⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3869,(R Z7699 u99 99),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1581 32),Z5332,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2319,(R Z6270 u75 75),Z2319,Z2319⟩,⟨Z3121,(R (R Z7141 u71 71) u99 99),Z3121,Z3121⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4743,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1821,Z5493,Z1821,Z1821⟩,⟨(R u48 Z2462 48),(R (R Z6463 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3320,(R (R Z7357 u75 75) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u96 Z1245 96),Z5043,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1992,Z5671,Z1992,Z1992⟩,⟨(R u49 Z2693 49),Z6646,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3512,(R (R Z7492 u83 83) u99 99),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3572,Z7529,(R u1 Z14 1)⟩,⟨Z1322,Z5073,Z1322,Z1322⟩,⟨(R u48 Z2041 48),Z5731,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2795,Z6712,Z2795,Z2795⟩⟩,⟨⟨(R u74 Z498 74),Z3769,(R (R (R Z7647 u21 21) u85 85) u118 118),(R u74 Z498 74)⟩,⟨Z1482,Z5230,Z1482,Z1482⟩,⟨Z2209,(R Z6084 u118 118),Z2209,Z2209⟩,⟨Z2998,(R (R Z7086 u71 71) u99 99),Z2998,Z2998⟩⟩,⟨⟨Z739,Z4109,(R Z7770 u99 99),Z739⟩,⟨(R u96 Z1644 96),Z5391,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2345,Z6328,Z2345,Z2345⟩,⟨Z3163,(R (R Z7166 u71 71) u118 118),Z3163,Z3163⟩⟩,⟨⟨Z1108,Z4794,Z1108,Z1108⟩,⟨Z1885,Z5543,Z1885,Z1885⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z6484 u21 21) u85 85),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3386,Z7409,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3637,(R (R (R Z7570 u21 21) u83 83) u85 85),(R u1 Z195 1)⟩,⟨(R u74 Z1353 74),Z5104,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2083,Z5788,Z2083,Z2083⟩,⟨Z2827,(R (R (R Z6959 u21 21) u83 83) u85 85),Z2827,Z2827⟩⟩,⟨⟨(R Z537 u3 3),Z3823,(R (R Z7663 u21 21) u85 85),(R Z537 u3 3)⟩,⟨(R u32 Z1520 32),Z5264,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2254 48),(R (R Z6134 u71 71) u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3045,(R (R Z7105 u71 71) u83 83),Z3045,Z3045⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4399,Z7806,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5432,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2386 112),(R (R (R Z6404 u21 21) u83 83) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3222,(R Z7309 u75 75),Z3222,Z3222⟩⟩,⟨⟨Z1165,Z4868,Z1165,Z1165⟩,⟨(R (R Z1923 u69 69) u97 97),Z5582,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2628,(R Z6552 u118 118),Z2628,Z2628⟩,⟨Z3436,(R (R Z7430 u21 21) u85 85),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z267,Z3665,(R (R Z7598 u83 83) u99 99),Z267⟩,⟨Z1399,Z5142,Z1399,Z1399⟩,⟨Z2141,Z5832,Z2141,Z2141⟩,⟨Z2864,(R Z7002 u99 99),Z2864,Z2864⟩⟩,⟨⟨Z634,Z3855,(R (R (R Z7679 u21 21) u85 85) u118 118),Z634⟩,⟨(R u96 Z1558 96),Z5302,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2302,(R Z6163 u71 71),Z2302,Z2302⟩,⟨Z3086,(R Z7122 u71 71),Z3086,Z3086⟩⟩,⟨⟨(R Z908 u50 50),Z4667,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5464,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2429 112),(R (R Z6450 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3264,(R (R (R Z7336 u21 21) u75 75) u85 85),Z3264,Z3264⟩⟩,⟨⟨(R u32 Z1215 32),Z4926,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1959,Z5626,Z1959,Z1959⟩,⟨Z2674,(R Z6600 u99 99),Z2674,Z2674⟩,⟨Z3491,(R Z7459 u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z314,Z3716,(R Z7619 u83 83),Z314⟩,⟨(R u32 Z1432 32),Z5183,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2172 74),(R (R Z5906 u21 21) u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7060 u71 71) u75 75),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z680,Z3874,(R Z7733 u99 99),Z680⟩,⟨(R u96 Z1601 96),Z5337,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2329,(R Z6278 u75 75),Z2329,Z2329⟩,⟨(R Z3128 u57 57),(R Z7145 u71 71),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z991,Z4753,Z991,Z991⟩,⟨(R Z1844 u4 4),Z5505,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2472 112),(R (R Z6467 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3324,(R (R Z7364 u75 75) u99 99),Z3324,Z3324⟩⟩,⟨⟨Z1255,Z5057,Z1255,Z1255⟩,⟨Z1999,Z5692,Z1999,Z1999⟩,⟨(R u113 Z2719 113),Z6660,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3533,(R (R Z7502 u21 21) u85 85),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3594,(R Z7538 u99 99),(R u1 Z45 1)⟩,⟨(R Z1330 u10 10),Z5083,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2048 48),Z5744,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2802,(R (R Z6892 u71 71) u99 99),Z2802,Z2802⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3793,(R (R Z7651 u21 21) u85 85),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1499,Z5236,Z1499,Z1499⟩,⟨Z2227,(R (R Z6106 u71 71) u75 75),Z2227,Z2227⟩,⟨Z3009,(R Z7091 u71 71),Z3009,Z3009⟩⟩,⟨⟨Z743,Z4245,(R Z7775 u99 99),Z743⟩,⟨(R u96 Z1648 96),Z5396,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2352 48),Z6342,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3176,(R Z7171 u71 71),Z3176,Z3176⟩⟩,⟨⟨(R Z1116 u21 21),Z4808,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1892,Z5555,Z1892,Z1892⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R Z6489 u21 21) u85 85),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3394,(R Z7417 u83 83),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3644,(R (R (R Z7574 u21 21) u83 83) u85 85),(R u1 Z207 1)⟩,⟨Z1363,Z5116,Z1363,Z1363⟩,⟨(R (R Z2107 u9 9) u57 57),Z5801,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2833,(R (R Z6972 u21 21) u85 85),Z2833,Z2833⟩⟩,⟨⟨(R Z588 u10 10),Z3827,(R (R Z7667 u21 21) u85 85),(R Z588 u10 10)⟩,⟨(R u32 Z1530 32),Z5272,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2261 48),(R Z6142 u71 71),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3049 u121 121),(R (R (R (R Z7109 u21 21) u71 71) u85 85) u99 99),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4459,Z7852,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1723,Z5437,Z1723,Z1723⟩,⟨(R u112 Z2390 112),(R Z6422 u83 83),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3235,(R (R (R Z7323 u75 75) u83 83) u99 99),Z3235,Z3235⟩⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z4878,(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨Z1931,Z5597,Z1931,Z1931⟩,⟨Z2648,(R Z6570 u99 99),Z2648,Z2648⟩,⟨Z3445,Z7434,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z288,Z3675,(R (R Z7603 u83 83) u99 99),Z288⟩,⟨(R (R Z1410 u75 75) u83 83),Z5146,(R (R Z1410 u75 75) u83 83),(R (R Z1410 u75 75) u83 83)⟩,⟨Z2153,Z5837,Z2153,Z2153⟩,⟨Z2873,(R Z7006 u99 99),Z2873,Z2873⟩⟩,⟨⟨Z642,Z3859,(R (R Z7683 u21 21) u85 85),Z642⟩,⟨(R u32 Z1573 32),Z5306,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2307,(R (R (R Z6245 u21 21) u75 75) u85 85),Z2307,Z2307⟩,⟨Z3101,(R Z7129 u71 71),Z3101,Z3101⟩⟩,⟨⟨Z927,Z4719,Z927,Z927⟩,⟨(R Z1786 u51 51),Z5481,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2433 112),(R (R Z6455 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7340 u21 21) u75 75) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u32 Z1221 32),Z4932,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1972,Z5633,Z1972,Z1972⟩,⟨Z2678,(R Z6612 u118 118),Z2678,Z2678⟩,⟨Z3498,(R Z7474 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3733,(R (R Z7635 u21 21) u85 85),(R Z322 u3 3)⟩,⟨(R u96 Z1446 96),Z5189,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2182 74),(R Z6032 u71 71),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2984,(R (R Z7064 u71 71) u75 75),Z2984,Z2984⟩⟩,⟨⟨(R Z697 u10 10),Z3878,Z7742,(R Z697 u10 10)⟩,⟨(R u96 Z1605 96),Z5362,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2333,(R Z6286 u75 75),Z2333,Z2333⟩,⟨Z3139,(R Z7149 u71 71),Z3139,Z3139⟩⟩,⟨⟨(R Z1010 u4 4),Z4760,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u68 Z1859 68),Z5512,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u112 Z2476 112),(R (R Z6471 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3328,(R Z7384 u75 75),Z3328,Z3328⟩⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5061,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2017,Z5697,Z2017,Z2017⟩,⟨Z2743,Z6672,Z2743,Z2743⟩,⟨Z3542,(R (R Z7506 u21 21) u85 85),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z174 67) 68),Z3616,Z7545,(R u68 (R u67 Z174 67) 68)⟩,⟨Z1338,Z5093,Z1338,Z1338⟩,⟨(R u112 Z2064 112),Z5751,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2813 u51 51),(R (R (R Z6920 u21 21) u75 75) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z518,Z3806,(R (R (R (R Z7655 u21 21) u85 85) u99 99) u118 118),Z518⟩,⟨Z1508,Z5253,Z1508,Z1508⟩,⟨(R (R Z2239 u75 75) u99 99),(R (R Z6117 u71 71) u83 83),(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7097 u71 71) u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z4303,(R Z7784 u99 99),(R (R Z771 u71 71) u75 75)⟩,⟨(R u96 Z1652 96),Z5416,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2362 48),(R (R Z6354 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3184,(R (R Z7298 u75 75) u99 99),Z3184,Z3184⟩⟩,⟨⟨(R Z1142 u85 85),Z4829,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1897,Z5563,Z1897,Z1897⟩,⟨(R u113 Z2556 113),(R Z6498 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3422,(R Z7422 u83 83),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z257,Z3651,(R Z7580 u83 83),Z257⟩,⟨Z1371,Z5127,Z1371,Z1371⟩,⟨(R (R Z2130 u97 97) u121 121),Z5812,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2837,(R (R Z6976 u21 21) u85 85),Z2837,Z2837⟩⟩,⟨⟨(R u74 (R u68 Z606 68) 74),Z3831,(R (R Z7671 u21 21) u85 85),(R u74 (R u68 Z606 68) 74)⟩,⟨(R u32 Z1534 32),Z5284,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2275 112),(R (R Z6150 u71 71) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3055,(R (R (R (R Z7113 u21 21) u71 71) u85 85) u118 118),Z3055,Z3055⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4575,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1733 u50 50),Z5443,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2405 48),(R Z6434 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3250,(R (R (R Z7327 u75 75) u83 83) u118 118),Z3250,Z3250⟩⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z4906,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨Z1941,Z5608,Z1941,Z1941⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6580 u99 99),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3452,Z7443,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3697,(R Z7608 u83 83),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1414 32),Z5158,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2164,Z5858,Z2164,Z2164⟩,⟨Z2891,Z7013,Z2891,Z2891⟩⟩,⟨⟨Z660,Z3863,(R (R Z7687 u21 21) u85 85),Z660⟩,⟨(R u32 Z1577 32),Z5318,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2313,(R (R Z6258 u75 75) u99 99),Z2313,Z2313⟩,⟨Z3107,(R (R Z7137 u71 71) u99 99),Z3107,Z3107⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4734,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5486,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2437 112),(R (R (R Z6459 u21 21) u85 85) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7344 u75 75) u99 99),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u96 Z1238 96),Z4971,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1984,Z5657,Z1984,Z1984⟩,⟨(R u49 Z2682 49),Z6622,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3505,(R Z7482 u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z377,Z3759,(R (R Z7639 u21 21) u85 85),Z377⟩,⟨(R u96 Z1457 96),Z5211,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2197,(R (R Z6054 u21 21) u85 85),Z2197,Z2197⟩,⟨Z2989,(R (R Z7069 u71 71) u83 83),Z2989,Z2989⟩⟩,⟨⟨(R u74 Z714 74),Z3882,Z7755,(R u74 Z714 74)⟩,⟨(R u32 Z1627 32),Z5372,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2337,(R (R Z6301 u21 21) u85 85),Z2337,Z2337⟩,⟨Z3147,(R Z7154 u71 71),Z3147,Z3147⟩⟩,⟨⟨Z1028,Z4767,Z1028,Z1028⟩,⟨(R Z1865 u99 99),Z5524,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u112 Z2480 112),(R (R (R Z6475 u21 21) u85 85) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3337,(R (R Z7399 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5065,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R Z2027 u71 71),Z5706,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z2750,(R Z6684 u118 118),Z2750,Z2750⟩,⟨Z3557,(R (R Z7510 u21 21) u85 85),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R Z7517 u118 118),(R u1 Z6 1)⟩,⟨Z1312,Z5070,Z1312,Z1312⟩,⟨(R u48 Z2035 48),Z5724,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2759 u50 50),Z6700,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z395,Z3764,(R (R Z7644 u21 21) u85 85),Z395⟩,⟨Z1476,Z5224,Z1476,Z1476⟩,⟨Z2205,Z6074,Z2205,Z2205⟩,⟨(R Z2995 u121 121),(R Z7079 u71 71),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z736,Z4037,Z7764,Z736⟩,⟨(R u32 Z1636 32),Z5385,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2342,(R Z6316 u99 99),Z2342,Z2342⟩,⟨(R Z3156 u121 121),(R (R Z7163 u71 71) u118 118),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u68 Z1035 68),Z4778,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1879,Z5538,Z1879,Z1879⟩,⟨(R u112 Z2485 112),(R (R Z6481 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3375,Z7405,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3632,(R (R (R Z7567 u21 21) u83 83) u85 85),(R u68 Z186 68)⟩,⟨(R u74 Z1347 74),Z5100,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2073 112),Z5764,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2821,Z6942,Z2821,Z2821⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3817,(R (R Z7660 u21 21) u85 85),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1516 u85 85),Z5261,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2248 48),(R (R (R Z6123 u21 21) u71 71) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3042,(R (R (R Z7102 u71 71) u83 83) u118 118),Z3042,Z3042⟩⟩,⟨⟨Z777,Z4359,(R Z7795 u99 99),Z777⟩,⟨(R u96 Z1657 96),Z5423,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2377 112),Z6396,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3208 u118 118),(R Z7304 u75 75),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z1147 u118 118),Z4850,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5575,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2603 113),Z6528,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3430,(R (R Z7427 u21 21) u85 85),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z263,Z3660,(R Z7593 u83 83),Z263⟩,⟨Z1382,Z5139,Z1382,Z1382⟩,⟨Z2136,Z5819,Z2136,Z2136⟩,⟨Z2852,(R (R Z6981 u21 21) u85 85),Z2852,Z2852⟩⟩,⟨⟨Z628,Z3848,(R (R Z7676 u21 21) u85 85),Z628⟩,⟨(R u96 Z1549 96),Z5293,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),(R Z6158 u71 71),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3077,(R Z7118 u71 71),Z3077,Z3077⟩⟩,⟨⟨(R Z905 u50 50),Z4633,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1750,Z5457,Z1750,Z1750⟩,⟨(R u48 Z2410 48),(R Z6446 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3260,(R (R (R Z7333 u21 21) u75 75) u85 85),Z3260,Z3260⟩⟩,⟨⟨(R u32 Z1209 32),Z4916,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1954,Z5621,Z1954,Z1954⟩,⟨Z2671,(R Z6594 u99 99),Z2671,Z2671⟩,⟨Z3463,(R (R Z7456 u99 99) u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z308,Z3706,(R Z7615 u83 83),Z308⟩,⟨(R u32 Z1426 32),Z5171,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2169 74),Z5871,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2962,(R (R (R (R Z7056 u21 21) u71 71) u75 75) u85 85),Z2962,Z2962⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3870,(R Z7703 u99 99),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1582 32),Z5334,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2326,(R Z6272 u75 75),Z2326,Z2326⟩,⟨Z3125,(R (R Z7142 u71 71) u99 99),Z3125,Z3125⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4745,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1824,Z5498,Z1824,Z1824⟩,⟨(R u48 Z2466 48),(R (R Z6464 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3321,(R Z7358 u75 75),Z3321,Z3321⟩⟩,⟨⟨(R u96 Z1247 96),Z5046,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1993,Z5679,Z1993,Z1993⟩,⟨(R u49 Z2698 49),Z6648,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3514,(R Z7494 u83 83),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3575,(R Z7531 u99 99),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1325,Z5077,Z1325,Z1325⟩,⟨(R u48 Z2044 48),Z5733,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2796,(R Z6886 u71 71),Z2796,Z2796⟩⟩,⟨⟨(R u74 Z501 74),Z3771,(R (R Z7648 u21 21) u85 85),(R u74 Z501 74)⟩,⟨Z1485,Z5231,Z1485,Z1485⟩,⟨Z2212,Z6088,Z2212,Z2212⟩,⟨Z2999,(R Z7087 u71 71),Z2999,Z2999⟩⟩,⟨⟨Z740,Z4123,(R (R Z7771 u99 99) u118 118),Z740⟩,⟨(R u96 Z1645 96),Z5392,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2349 48),(R Z6330 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3165,(R Z7167 u71 71),Z3165,Z3165⟩⟩,⟨⟨Z1112,Z4802,Z1112,Z1112⟩,⟨Z1886,Z5545,Z1886,Z1886⟩,⟨(R u113 Z2506 113),(R (R Z6486 u21 21) u85 85),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3388,Z7410,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3639,(R (R (R Z7571 u21 21) u83 83) u85 85),(R u1 Z199 1)⟩,⟨Z1355,Z5106,Z1355,Z1355⟩,⟨Z2084,Z5792,Z2084,Z2084⟩,⟨Z2828,(R Z6960 u83 83),Z2828,Z2828⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3824,(R (R Z7664 u21 21) u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),Z5265,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2255 48),(R Z6137 u71 71),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3046 u121 121),(R (R Z7106 u71 71) u83 83),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4413,Z7841,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5434,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2387 112),(R Z6408 u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3228,(R (R Z7311 u75 75) u99 99),Z3228,Z3228⟩⟩,⟨⟨Z1167,Z4870,Z1167,Z1167⟩,⟨Z1924,Z5583,Z1924,Z1924⟩,⟨Z2645,Z6556,Z2645,Z2645⟩,⟨Z3437,(R (R Z7431 u21 21) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z268,Z3666,(R (R (R Z7600 u83 83) u99 99) u118 118),Z268⟩,⟨(R (R Z1407 u75 75) u83 83),Z5143,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨Z2142,Z5833,Z2142,Z2142⟩,⟨Z2865,(R Z7003 u99 99),Z2865,Z2865⟩⟩,⟨⟨Z638,Z3856,(R (R (R Z7680 u21 21) u85 85) u118 118),Z638⟩,⟨(R u96 Z1559 96),Z5303,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2304,(R Z6166 u71 71),Z2304,Z2304⟩,⟨Z3087,(R (R Z7123 u71 71) u118 118),Z3087,Z3087⟩⟩,⟨⟨Z920,Z4711,Z920,Z920⟩,⟨(R (R Z1762 u66 66) u97 97),Z5473,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2430 112),(R (R Z6452 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7337 u21 21) u75 75) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u32 Z1216 32),Z4929,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1963,Z5627,Z1963,Z1963⟩,⟨Z2675,Z6603,Z2675,Z2675⟩,⟨Z3493,(R Z7460 u99 99),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z315,Z3719,(R Z7627 u83 83),Z315⟩,⟨(R u96 Z1440 96),Z5184,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2177 74),Z5930,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7061 u71 71) u75 75),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z692 u10 10),Z3875,(R Z7735 u99 99),(R Z692 u10 10)⟩,⟨(R u96 Z1602 96),Z5348,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2330,(R Z6280 u75 75),Z2330,Z2330⟩,⟨(R Z3130 u57 57),(R Z7146 u71 71),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z993,Z4755,Z993,Z993⟩,⟨Z1856,Z5506,Z1856,Z1856⟩,⟨(R u112 Z2473 112),(R (R Z6468 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3325,(R (R (R Z7365 u75 75) u99 99) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R Z1275 u9 9),Z5058,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2001,Z5694,Z2001,Z2001⟩,⟨(R u113 Z2724 113),Z6664,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3534,(R (R (R Z7503 u21 21) u85 85) u99 99),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u4 4) u10 10),Z3613,Z7539,(R (R Z61 u4 4) u10 10)⟩,⟨(R Z1333 u10 10),Z5086,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2050 48),Z5745,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2803,(R Z6893 u71 71),Z2803,Z2803⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3794,(R (R (R Z7652 u21 21) u85 85) u99 99),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1502,Z5242,Z1502,Z1502⟩,⟨(R Z2236 u99 99),(R (R Z6108 u71 71) u75 75),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3018,(R Z7092 u71 71),Z3018,Z3018⟩⟩,⟨⟨Z747,Z4275,(R Z7776 u99 99),Z747⟩,⟨(R u96 Z1649 96),Z5411,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2359 48),Z6345,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3180,(R Z7172 u71 71),Z3180,Z3180⟩⟩,⟨⟨(R Z1119 u21 21),Z4812,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1893,Z5558,Z1893,Z1893⟩,⟨(R u113 Z2550 113),(R (R Z6490 u21 21) u85 85),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3395,(R (R Z7418 u83 83) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3645,(R (R (R Z7575 u21 21) u83 83) u85 85),(R u1 Z212 1)⟩,⟨Z1368,Z5118,Z1368,Z1368⟩,⟨(R (R Z2108 u9 9) u57 57),Z5803,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2834,(R (R (R Z6973 u21 21) u85 85) u99 99),Z2834,Z2834⟩⟩,⟨⟨(R Z590 u4 4),Z3828,(R (R (R Z7668 u21 21) u85 85) u118 118),(R Z590 u4 4)⟩,⟨(R u32 Z1531 32),Z5279,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2269 112),(R Z6146 u71 71),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3051 u121 121),(R (R (R Z7110 u21 21) u71 71) u85 85),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4463,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1725,Z5438,Z1725,Z1725⟩,⟨(R u48 Z2402 48),(R Z6424 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3236,(R (R Z7324 u75 75) u83 83),Z3236,Z3236⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4900,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1932,Z5599,Z1932,Z1932⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6572 u99 99),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3446,(R Z7435 u99 99),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z289,Z3679,(R (R Z7604 u83 83) u99 99),Z289⟩,⟨(R (R Z1411 u75 75) u83 83),Z5147,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R Z2158 u10 10),Z5848,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2876,(R Z7007 u99 99),Z2876,Z2876⟩⟩,⟨⟨(R Z643 u9 9),Z3860,(R (R Z7684 u21 21) u85 85),(R Z643 u9 9)⟩,⟨(R u32 Z1574 32),Z5309,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2308,(R (R (R Z6246 u21 21) u75 75) u85 85),Z2308,Z2308⟩,⟨Z3103,(R Z7131 u71 71),Z3103,Z3103⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4721,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1787 u3 3),Z5482,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2434 112),(R (R Z6456 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7341 u21 21) u75 75) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u96 Z1229 96),Z4934,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1974 u118 118),Z5638,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2679,Z6616,Z2679,Z2679⟩,⟨Z3500,Z7476,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3735,(R (R Z7636 u21 21) u85 85),(R Z323 u3 3)⟩,⟨(R u96 Z1450 96),Z5192,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2183,Z6046,Z2183,Z2183⟩,⟨Z2985,(R (R Z7065 u71 71) u75 75),Z2985,Z2985⟩⟩,⟨⟨(R u74 Z702 74),Z3879,Z7745,(R u74 Z702 74)⟩,⟨(R u96 Z1606 96),Z5364,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2334,(R Z6288 u75 75),Z2334,Z2334⟩,⟨Z3140,(R Z7150 u71 71),Z3140,Z3140⟩⟩,⟨⟨(R Z1014 u4 4),Z4761,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u68 Z1860 68),Z5513,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u112 Z2477 112),(R (R Z6472 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3331,(R Z7385 u75 75),Z3331,Z3331⟩⟩,⟨⟨Z1281,Z5062,Z1281,Z1281⟩,⟨(R Z2024 u99 99),Z5701,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2744,(R Z6675 u118 118),Z2744,Z2744⟩,⟨Z3543,(R (R (R Z7507 u21 21) u85 85) u118 118),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z175 67) 68),Z3617,Z7550,(R u68 (R u67 Z175 67) 68)⟩,⟨(R u74 Z1339 74),Z5094,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2065 112),Z5757,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2815,(R (R Z6923 u75 75) u99 99),Z2815,Z2815⟩⟩,⟨⟨Z519,Z3808,(R (R (R Z7656 u21 21) u85 85) u99 99),Z519⟩,⟨Z1511,Z5257,Z1511,Z1511⟩,⟨(R (R Z2240 u75 75) u99 99),(R (R Z6118 u71 71) u83 83),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7098 u71 71) u83 83) u99 99),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z4315,(R (R Z7787 u99 99) u118 118),(R (R Z772 u71 71) u75 75)⟩,⟨(R u96 Z1653 96),Z5417,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2363 48),(R (R Z6355 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3191,(R Z7300 u75 75),Z3191,Z3191⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z4830,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1899,Z5564,Z1899,Z1899⟩,⟨(R u113 Z2557 113),Z6506,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3424,(R (R Z7423 u21 21) u85 85),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z258,Z3652,(R (R Z7588 u83 83) u99 99),Z258⟩,⟨Z1374,Z5132,Z1374,Z1374⟩,⟨(R (R Z2131 u73 73) u97 97),Z5813,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2838,(R (R (R Z6977 u21 21) u85 85) u118 118),Z2838,Z2838⟩⟩,⟨⟨Z618,Z3832,(R (R Z7672 u21 21) u85 85),Z618⟩,⟨(R u32 Z1535 32),Z5287,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2279 112),(R (R Z6151 u71 71) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3056,(R (R (R Z7114 u21 21) u71 71) u85 85),Z3056,Z3056⟩⟩,⟨⟨Z883,Z4577,Z883,Z883⟩,⟨(R Z1735 u50 50),Z5446,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u48 Z2406 48),(R Z6436 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3251,(R (R Z7328 u75 75) u83 83),Z3251,Z3251⟩⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),Z4909,(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨Z1943,Z5617,Z1943,Z1943⟩,⟨Z2660,(R (R Z6582 u99 99) u118 118),Z2660,Z2660⟩,⟨Z3454,(R Z7444 u99 99),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3699,(R Z7609 u83 83),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1419 32),Z5159,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2165,Z5859,Z2165,Z2165⟩,⟨(R Z2892 u118 118),Z7016,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3864,(R Z7688 u99 99),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1578 32),Z5319,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2314,(R (R Z6260 u75 75) u99 99),Z2314,Z2314⟩,⟨Z3108,(R (R Z7138 u71 71) u99 99),Z3108,Z3108⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4736,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1818,Z5487,Z1818,Z1818⟩,⟨(R u48 Z2457 48),(R (R (R Z6460 u21 21) u85 85) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3317,(R Z7346 u75 75),Z3317,Z3317⟩⟩,⟨⟨(R u96 Z1241 96),Z5001,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1988,Z5658,Z1988,Z1988⟩,⟨(R u49 Z2686 49),Z6632,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3506,Z7484,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z378 u4 4),Z3760,(R (R Z7640 u21 21) u85 85),(R Z378 u4 4)⟩,⟨(R u96 Z1458 96),Z5213,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2198,(R (R Z6056 u21 21) u85 85),Z2198,Z2198⟩,⟨Z2990,(R (R (R Z7070 u21 21) u71 71) u85 85),Z2990,Z2990⟩⟩,⟨⟨(R u74 Z715 74),Z3883,Z7756,(R u74 Z715 74)⟩,⟨(R u32 Z1628 32),Z5373,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2338,(R (R Z6302 u21 21) u85 85),Z2338,Z2338⟩,⟨Z3151,(R Z7156 u71 71),Z3151,Z3151⟩⟩,⟨⟨(R u68 Z1029 68),Z4769,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1871,Z5526,Z1871,Z1871⟩,⟨(R u112 Z2481 112),(R (R (R Z6476 u21 21) u85 85) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3338,Z7400,Z3338,Z3338⟩⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5066,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R (R Z2028 u71 71) u99 99),Z5707,(R (R Z2028 u71 71) u99 99),(R (R Z2028 u71 71) u99 99)⟩,⟨Z2754,(R Z6686 u118 118),Z2754,Z2754⟩,⟨Z3559,(R (R Z7511 u21 21) u85 85),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3568,Z7518,(R u1 Z7 1)⟩,⟨Z1314,Z5071,Z1314,Z1314⟩,⟨(R u48 Z2038 48),Z5727,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2787,Z6704,Z2787,Z2787⟩⟩,⟨⟨(R Z403 u71 71),Z3765,(R (R Z7645 u21 21) u85 85),(R Z403 u71 71)⟩,⟨Z1478,Z5227,Z1478,Z1478⟩,⟨Z2206,Z6076,Z2206,Z2206⟩,⟨(R Z2996 u121 121),(R (R Z7082 u71 71) u83 83),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z737,Z4041,Z7766,Z737⟩,⟨(R u32 Z1642 32),Z5386,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2343,Z6318,Z2343,Z2343⟩,⟨(R Z3157 u121 121),(R (R Z7164 u71 71) u118 118),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R Z1037 u83 83),Z4779,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1880,Z5540,Z1880,Z1880⟩,⟨(R u112 Z2487 112),(R (R Z6482 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3384,(R Z7406 u118 118),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3633,(R (R (R Z7568 u21 21) u83 83) u85 85),(R u68 Z187 68)⟩,⟨(R u74 Z1349 74),Z5101,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2076 112),Z5765,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2822,(R Z6946 u83 83),Z2822,Z2822⟩⟩,⟨⟨(R Z535 u9 9),Z3820,(R (R Z7661 u21 21) u85 85),(R Z535 u9 9)⟩,⟨(R Z1517 u85 85),Z5262,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2249 48),(R (R (R Z6124 u21 21) u71 71) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3043,(R (R Z7103 u71 71) u83 83),Z3043,Z3043⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4363,Z7800,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1658 96),Z5427,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z6401 u21 21) u83 83) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3210 u118 118),(R Z7306 u75 75),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z1148,Z4851,Z1148,Z1148⟩,⟨(R (R Z1920 u69 69) u97 97),Z5576,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2612 113),Z6532,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3433,(R (R Z7428 u21 21) u85 85),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z264,Z3661,(R Z7596 u83 83),Z264⟩,⟨Z1383,Z5140,Z1383,Z1383⟩,⟨Z2138,Z5824,Z2138,Z2138⟩,⟨Z2853,Z6984,Z2853,Z2853⟩⟩,⟨⟨Z632,Z3852,(R (R Z7677 u21 21) u85 85),Z632⟩,⟨(R u96 Z1556 96),Z5298,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2295,(R Z6160 u71 71),Z2295,Z2295⟩,⟨Z3078,(R (R Z7119 u71 71) u99 99),Z3078,Z3078⟩⟩,⟨⟨(R Z906 u50 50),Z4641,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1755,Z5458,Z1755,Z1755⟩,⟨(R u48 Z2411 48),(R Z6448 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3261,(R (R (R (R Z7334 u21 21) u75 75) u85 85) u99 99),Z3261,Z3261⟩⟩,⟨⟨(R u32 Z1210 32),Z4923,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1955,Z5624,Z1955,Z1955⟩,⟨Z2672,(R Z6596 u99 99),Z2672,Z2672⟩,⟨Z3488,(R Z7457 u99 99),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z309,Z3708,(R Z7616 u83 83),Z309⟩,⟨(R u32 Z1430 32),Z5173,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2170,Z5872,Z2170,Z2170⟩,⟨Z2965,(R (R Z7058 u71 71) u75 75),Z2965,Z2965⟩⟩,⟨⟨Z671,Z3872,Z7721,Z671⟩,⟨(R u96 Z1599 96),Z5335,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2327,(R (R Z6274 u75 75) u118 118),Z2327,Z2327⟩,⟨(R Z3126 u57 57),(R (R Z7143 u71 71) u99 99),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z989,Z4751,Z989,Z989⟩,⟨Z1826,Z5501,Z1826,Z1826⟩,⟨(R u48 Z2467 48),(R (R Z6465 u21 21) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3322,(R Z7359 u75 75),Z3322,Z3322⟩⟩,⟨⟨Z1250,Z5053,Z1250,Z1250⟩,⟨Z1995,Z5681,Z1995,Z1995⟩,⟨(R Z2705 u21 21),Z6652,(R Z2705 u21 21),(R Z2705 u21 21)⟩,⟨Z3515,(R Z7499 u83 83),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3589,(R Z7532 u99 99),(R u1 Z41 1)⟩,⟨(R Z1328 u10 10),Z5079,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2045 48),Z5738,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2797,(R (R Z6888 u71 71) u83 83),Z2797,Z2797⟩⟩,⟨⟨(R u74 Z504 74),Z3773,(R (R Z7649 u21 21) u85 85),(R u74 Z504 74)⟩,⟨(R Z1490 u21 21),Z5233,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2214,Z6092,Z2214,Z2214⟩,⟨Z3005,(R Z7088 u71 71),Z3005,Z3005⟩⟩,⟨⟨Z741,Z4201,(R Z7773 u99 99),Z741⟩,⟨(R u96 Z1646 96),Z5393,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2350 48),Z6336,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3166,(R Z7168 u71 71),Z3166,Z3166⟩⟩,⟨⟨Z1113,Z4805,Z1113,Z1113⟩,⟨Z1887,Z5547,Z1887,Z1887⟩,⟨(R u113 Z2507 113),(R (R Z6487 u21 21) u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3392,(R (R (R Z7411 u21 21) u83 83) u85 85),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3641,(R (R (R Z7572 u21 21) u83 83) u85 85),(R u1 Z201 1)⟩,⟨Z1360,Z5110,Z1360,Z1360⟩,⟨(R Z2104 u57 57),Z5794,(R Z2104 u57 57),(R Z2104 u57 57)⟩,⟨Z2830,(R Z6963 u83 83),Z2830,Z2830⟩⟩,⟨⟨Z565,Z3825,(R (R Z7665 u21 21) u85 85),Z565⟩,⟨(R u32 Z1522 32),Z5266,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),(R Z6139 u71 71),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3047 u121 121),(R (R (R Z7107 u21 21) u71 71) u85 85),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4429,Z7842,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5435,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2388 112),(R (R Z6414 u83 83) u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3233,(R (R (R (R Z7320 u21 21) u75 75) u83 83) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R Z1172 u21 21),Z4871,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1927,Z5585,Z1927,Z1927⟩,⟨Z2646,Z6560,Z2646,Z2646⟩,⟨Z3439,(R (R Z7432 u21 21) u85 85),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z272,Z3668,(R (R Z7601 u83 83) u99 99),Z272⟩,⟨(R Z1408 u83 83),Z5144,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2144,Z5834,Z2144,Z2144⟩,⟨Z2866,(R (R Z7004 u99 99) u118 118),Z2866,Z2866⟩⟩,⟨⟨(R Z639 u9 9),Z3857,(R (R (R Z7681 u21 21) u85 85) u118 118),(R Z639 u9 9)⟩,⟨(R u96 Z1560 96),Z5304,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2305,(R Z6236 u75 75),Z2305,Z2305⟩,⟨Z3099,(R Z7126 u71 71),Z3099,Z3099⟩⟩,⟨⟨Z922,Z4713,Z922,Z922⟩,⟨(R (R Z1763 u66 66) u97 97),Z5478,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2431 112),(R (R Z6453 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R (R Z7338 u21 21) u75 75) u85 85) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u32 Z1218 32),Z4930,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1968,Z5628,Z1968,Z1968⟩,⟨Z2676,Z6606,Z2676,Z2676⟩,⟨Z3495,Z7468,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z316,Z3721,(R (R Z7633 u21 21) u85 85),Z316⟩,⟨(R u96 Z1444 96),Z5185,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2178 74),(R Z5934 u118 118),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7062 u71 71) u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z694 u10 10),Z3876,(R (R Z7736 u99 99) u118 118),(R Z694 u10 10)⟩,⟨(R u96 Z1603 96),Z5351,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2331,(R Z6282 u75 75),Z2331,Z2331⟩,⟨(R Z3131 u57 57),(R (R Z7147 u71 71) u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z996,Z4757,Z996,Z996⟩,⟨(R u68 Z1857 68),Z5507,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u112 Z2474 112),(R (R Z6469 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3326,(R (R Z7368 u75 75) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5059,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2002,Z5695,Z2002,Z2002⟩,⟨(R (R Z2731 u85 85) u118 118),Z6668,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3536,(R (R Z7504 u21 21) u85 85),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z172 67) 68),Z3614,(R Z7541 u118 118),(R u68 (R u67 Z172 67) 68)⟩,⟨Z1335,Z5089,Z1335,Z1335⟩,⟨(R u112 Z2058 112),Z5746,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2807,(R Z6894 u71 71),Z2807,Z2807⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3797,(R (R (R Z7653 u21 21) u85 85) u99 99),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1504,Z5247,Z1504,Z1504⟩,⟨(R (R Z2237 u75 75) u99 99),(R Z6114 u71 71),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R (R Z7095 u21 21) u71 71) u83 83) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z748,Z4299,(R (R Z7777 u99 99) u118 118),Z748⟩,⟨(R u96 Z1650 96),Z5412,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2360 48),Z6347,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3181,(R (R (R Z7295 u21 21) u75 75) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z1133,Z4820,Z1133,Z1133⟩,⟨Z1894,Z5560,Z1894,Z1894⟩,⟨(R u113 Z2551 113),(R (R Z6491 u21 21) u85 85),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3397,(R Z7419 u83 83),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z247,Z3647,(R (R (R Z7576 u21 21) u83 83) u85 85),Z247⟩,⟨Z1369,Z5119,Z1369,Z1369⟩,⟨(R (R Z2109 u9 9) u57 57),Z5805,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2835,(R (R Z6974 u21 21) u85 85),Z2835,Z2835⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z3829,(R (R Z7669 u21 21) u85 85),(R (R Z591 u4 4) u10 10)⟩,⟨(R u32 Z1532 32),Z5280,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2273 112),(R Z6148 u71 71),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3052,(R (R (R Z7111 u21 21) u71 71) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4511,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1727,Z5440,Z1727,Z1727⟩,⟨(R u48 Z2403 48),(R Z6428 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3248,(R (R Z7325 u75 75) u83 83),Z3248,Z3248⟩⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),Z4903,(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨Z1934,Z5600,Z1934,Z1934⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6574 u99 99),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3449,Z7438,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z293,Z3680,(R Z7606 u83 83),Z293⟩,⟨(R (R Z1412 u75 75) u83 83),Z5152,(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,⟨(R Z2159 u10 10),Z5849,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z2887 u118 118),Z7009,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R Z644 u9 9),Z3861,(R (R Z7685 u21 21) u85 85),(R Z644 u9 9)⟩,⟨(R u32 Z1575 32),Z5312,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2311,(R (R (R Z6248 u21 21) u75 75) u85 85),Z2311,Z2311⟩,⟨Z3104,(R (R Z7132 u71 71) u118 118),Z3104,Z3104⟩⟩,⟨⟨(R Z931 u81 81),Z4723,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5483,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2435 112),(R (R (R Z6457 u21 21) u85 85) u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7342 u21 21) u75 75) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u96 Z1235 96),Z4935,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z1976 u118 118),Z5646,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2680,Z6618,Z2680,Z2680⟩,⟨Z3501,Z7478,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3756,(R (R Z7637 u21 21) u85 85),(R Z326 u3 3)⟩,⟨(R u96 Z1451 96),Z5197,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,(R Z6050 u83 83),Z2189,Z2189⟩,⟨Z2987,(R (R Z7067 u71 71) u75 75),Z2987,Z2987⟩⟩,⟨⟨(R u74 Z703 74),Z3880,Z7746,(R u74 Z703 74)⟩,⟨(R u96 Z1607 96),Z5365,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2335,(R Z6290 u75 75),Z2335,Z2335⟩,⟨Z3141,(R Z7151 u71 71),Z3141,Z3141⟩⟩,⟨⟨(R Z1015 u4 4),Z4762,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u68 Z1863 68),Z5516,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u112 Z2478 112),(R (R (R Z6473 u21 21) u85 85) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3333,(R Z7386 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5063,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R Z2025 u71 71) u99 99),Z5702,(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,⟨Z2748,(R Z6676 u118 118),Z2748,Z2748⟩,⟨Z3553,(R (R Z7508 u21 21) u85 85),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z176 67) 68),Z3618,Z7554,(R u68 (R u67 Z176 67) 68)⟩,⟨(R u74 Z1341 74),Z5095,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2067 112),Z5758,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2816,(R Z6924 u75 75),Z2816,Z2816⟩⟩,⟨⟨Z522,Z3810,(R (R (R Z7657 u21 21) u85 85) u99 99),Z522⟩,⟨(R Z1513 u85 85),Z5258,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R (R Z2241 u75 75) u99 99),(R (R Z6119 u71 71) u83 83),(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨Z3031,(R (R Z7099 u71 71) u83 83),Z3031,Z3031⟩⟩,⟨⟨(R Z773 u75 75),Z4331,(R (R Z7790 u99 99) u118 118),(R Z773 u75 75)⟩,⟨(R u96 Z1654 96),Z5418,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2364 48),(R (R Z6356 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3205 u118 118),(R Z7301 u75 75),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z4833,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1900,Z5565,Z1900,Z1900⟩,⟨(R u113 Z2558 113),Z6510,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3425,(R (R Z7424 u21 21) u85 85),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z260,Z3654,(R Z7589 u83 83),Z260⟩,⟨Z1375,Z5133,Z1375,Z1375⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5814,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2839,(R (R Z6978 u21 21) u85 85),Z2839,Z2839⟩⟩,⟨⟨Z620,Z3842,(R (R (R Z7673 u21 21) u85 85) u118 118),Z620⟩,⟨(R u96 Z1546 96),Z5288,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2280 112),(R Z6153 u71 71),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3066,(R (R (R Z7115 u21 21) u71 71) u85 85),Z3066,Z3066⟩⟩,⟨⟨Z894,Z4579,Z894,Z894⟩,⟨(R Z1736 u50 50),Z5448,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u48 Z2407 48),(R Z6440 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3252,(R (R Z7329 u75 75) u83 83),Z3252,Z3252⟩⟩,⟨⟨Z1201,Z4910,Z1201,Z1201⟩,⟨Z1948,Z5618,Z1948,Z1948⟩,⟨Z2663,(R (R Z6584 u99 99) u118 118),Z2663,Z2663⟩,⟨Z3455,(R Z7448 u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3701,(R Z7610 u83 83),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1420 32),Z5160,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2166 74),Z5862,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2946,(R Z7017 u118 118),Z2946,Z2946⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3866,Z7689,(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1579 32),Z5322,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2315,(R Z6264 u75 75),Z2315,Z2315⟩,⟨Z3109,(R (R Z7139 u71 71) u99 99),Z3109,Z3109⟩⟩,⟨⟨Z941,Z4739,Z941,Z941⟩,⟨Z1819,Z5491,Z1819,Z1819⟩,⟨(R u48 Z2458 48),(R (R Z6461 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3318,(R (R Z7353 u75 75) u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u96 Z1242 96),Z5007,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1989,Z5660,Z1989,Z1989⟩,⟨(R u49 Z2687 49),Z6640,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3509,Z7487,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z379 u4 4),Z3761,(R (R Z7641 u21 21) u85 85),(R Z379 u4 4)⟩,⟨Z1466,Z5216,Z1466,Z1466⟩,⟨Z2200,Z6058,Z2200,Z2200⟩,⟨Z2991,(R (R Z7073 u71 71) u99 99),Z2991,Z2991⟩⟩,⟨⟨Z721,Z3884,Z7757,Z721⟩,⟨(R u32 Z1629 32),Z5374,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2339,(R (R Z6304 u21 21) u85 85),Z2339,Z2339⟩,⟨(R Z3152 u121 121),(R (R Z7158 u71 71) u118 118),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z1030,Z4773,Z1030,Z1030⟩,⟨Z1873,Z5529,Z1873,Z1873⟩,⟨(R u112 Z2482 112),(R (R Z6477 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3339,Z7401,Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5067,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R (R Z2029 u71 71) u99 99),Z5712,(R (R Z2029 u71 71) u99 99),(R (R Z2029 u71 71) u99 99)⟩,⟨(R Z2755 u50 50),(R Z6688 u118 118),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3560,Z7512,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3569,Z7520,(R u1 Z13 1)⟩,⟨Z1316,Z5072,Z1316,Z1316⟩,⟨(R u48 Z2039 48),Z5728,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2789,Z6710,Z2789,Z2789⟩⟩,⟨⟨(R u74 Z497 74),Z3767,(R (R Z7646 u21 21) u85 85),(R u74 Z497 74)⟩,⟨Z1479,Z5229,Z1479,Z1479⟩,⟨Z2207,(R Z6082 u118 118),Z2207,Z2207⟩,⟨(R Z2997 u121 121),(R (R (R Z7083 u21 21) u71 71) u85 85),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z738,Z4055,(R Z7769 u99 99),Z738⟩,⟨(R u96 Z1643 96),Z5389,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2344,Z6322,Z2344,Z2344⟩,⟨Z3158,(R (R Z7165 u71 71) u118 118),Z3158,Z3158⟩⟩,⟨⟨Z1095,Z4790,Z1095,Z1095⟩,⟨Z1881,Z5541,Z1881,Z1881⟩,⟨(R u49 Z2500 49),(R (R Z6483 u21 21) u85 85),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3385,Z7408,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3635,(R (R (R (R Z7569 u21 21) u83 83) u85 85) u99 99),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u74 Z1350 74),Z5103,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2079,Z5785,Z2079,Z2079⟩,⟨Z2823,(R (R Z6947 u21 21) u85 85),Z2823,Z2823⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3821,(R (R (R Z7662 u21 21) u85 85) u118 118),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1518 u85 85),Z5263,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2253 48),(R Z6128 u71 71),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3044,(R (R Z7104 u71 71) u83 83),Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4367,(R Z7803 u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5430,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2385 112),(R (R (R Z6402 u21 21) u83 83) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3211,(R (R (R Z7308 u21 21) u75 75) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z1154,Z4854,Z1154,Z1154⟩,⟨(R (R Z1922 u69 69) u97 97),Z5581,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R Z2626 u83 83) u99 99),Z6548,(R (R Z2626 u83 83) u99 99),(R (R Z2626 u83 83) u99 99)⟩,⟨Z3434,(R (R (R Z7429 u21 21) u85 85) u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z265,Z3663,(R (R Z7597 u83 83) u99 99),Z265⟩,⟨Z1390,Z5141,Z1390,Z1390⟩,⟨Z2139,Z5831,Z2139,Z2139⟩,⟨Z2862,(R Z7001 u99 99),Z2862,Z2862⟩⟩,⟨⟨Z633,Z3854,(R (R (R Z7678 u21 21) u85 85) u118 118),Z633⟩,⟨(R u96 Z1557 96),Z5299,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2301,(R Z6162 u71 71),Z2301,Z2301⟩,⟨Z3080,(R Z7120 u71 71),Z3080,Z3080⟩⟩,⟨⟨(R Z907 u50 50),Z4661,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5459,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2428 112),(R (R Z6449 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3262,(R (R (R Z7335 u21 21) u75 75) u85 85),Z3262,Z3262⟩⟩,⟨⟨(R u32 Z1212 32),Z4924,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1957,Z5625,Z1957,Z1957⟩,⟨Z2673,(R Z6598 u99 99),Z2673,Z2673⟩,⟨Z3489,(R Z7458 u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z310,Z3710,(R (R Z7618 u83 83) u118 118),Z310⟩,⟨(R u32 Z1431 32),Z5178,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2171 74),(R Z5883 u71 71),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z7059 u71 71) u75 75) u99 99),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z679,Z3873,(R Z7724 u118 118),Z679⟩,⟨(R u96 Z1600 96),Z5336,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2328,(R (R Z6276 u75 75) u118 118),Z2328,Z2328⟩,⟨(R Z3127 u57 57),(R (R Z7144 u71 71) u99 99),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z990,Z4752,Z990,Z990⟩,⟨(R Z1843 u4 4),Z5502,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u48 Z2471 48),(R (R Z6466 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3323,(R Z7360 u75 75),Z3323,Z3323⟩⟩,⟨⟨Z1254,Z5056,Z1254,Z1254⟩,⟨Z1996,Z5686,Z1996,Z1996⟩,⟨(R u113 Z2718 113),(R Z6656 u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3531,(R (R Z7501 u21 21) u85 85),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3591,(R (R Z7534 u99 99) u118 118),(R u1 Z42 1)⟩,⟨Z1329,Z5080,Z1329,Z1329⟩,⟨(R u48 Z2047 48),Z5743,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2801,(R (R (R Z6889 u21 21) u71 71) u85 85),Z2801,Z2801⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3774,(R (R Z7650 u21 21) u85 85),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1498,Z5234,Z1498,Z1498⟩,⟨Z2218,Z6094,Z2218,Z2218⟩,⟨Z3006,(R (R Z7090 u71 71) u118 118),Z3006,Z3006⟩⟩,⟨⟨Z742,Z4241,(R Z7774 u99 99),Z742⟩,⟨(R u96 Z1647 96),Z5394,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2351 48),Z6340,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3175,(R Z7169 u71 71),Z3175,Z3175⟩⟩,⟨⟨Z1114,Z4807,Z1114,Z1114⟩,⟨Z1891,Z5548,Z1891,Z1891⟩,⟨(R u113 Z2511 113),(R (R Z6488 u21 21) u85 85),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3393,(R (R Z7414 u83 83) u99 99),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3642,(R (R (R (R Z7573 u21 21) u83 83) u85 85) u118 118),(R u1 Z205 1)⟩,⟨Z1362,Z5114,Z1362,Z1362⟩,⟨(R Z2105 u9 9),Z5797,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2831,(R (R Z6971 u21 21) u85 85),Z2831,Z2831⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z3826,(R (R Z7666 u21 21) u85 85),(R (R Z586 u4 4) u10 10)⟩,⟨(R u32 Z1523 32),Z5267,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),(R Z6140 u71 71),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3048 u121 121),(R (R (R Z7108 u21 21) u71 71) u85 85),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4457,(R Z7843 u118 118),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1712,Z5436,Z1712,Z1712⟩,⟨(R u112 Z2389 112),(R (R Z6416 u83 83) u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3234,(R (R Z7322 u75 75) u83 83),Z3234,Z3234⟩⟩,⟨⟨Z1173,Z4875,Z1173,Z1173⟩,⟨Z1930,Z5586,Z1930,Z1930⟩,⟨Z2647,Z6564,Z2647,Z2647⟩,⟨Z3443,(R (R Z7433 u21 21) u85 85),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z287,Z3670,(R (R Z7602 u83 83) u99 99),Z287⟩,⟨(R Z1409 u75 75),Z5145,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2150,Z5836,Z2150,Z2150⟩,⟨Z2872,(R Z7005 u99 99),Z2872,Z2872⟩⟩,⟨⟨(R Z640 u9 9),Z3858,(R (R Z7682 u21 21) u85 85),(R Z640 u9 9)⟩,⟨(R u96 Z1561 96),Z5305,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2306,(R (R Z6244 u75 75) u83 83),Z2306,Z2306⟩,⟨Z3100,(R (R Z7128 u71 71) u99 99),Z3100,Z3100⟩⟩,⟨⟨Z924,Z4717,Z924,Z924⟩,⟨Z1770,Z5480,Z1770,Z1770⟩,⟨(R u112 Z2432 112),(R (R Z6454 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7339 u21 21) u75 75) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u32 Z1219 32),Z4931,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1971 u118 118),Z5631,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2677,Z6608,Z2677,Z2677⟩,⟨Z3496,Z7473,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z320,Z3724,(R (R (R Z7634 u21 21) u85 85) u99 99),Z320⟩,⟨(R u96 Z1445 96),Z5186,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2180 74),Z5951,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2983,(R (R (R Z7063 u71 71) u75 75) u118 118),Z2983,Z2983⟩⟩,⟨⟨Z695,Z3877,(R Z7738 u99 99),Z695⟩,⟨(R u96 Z1604 96),Z5357,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2332,(R Z6284 u75 75),Z2332,Z2332⟩,⟨Z3133,(R Z7148 u71 71),Z3133,Z3133⟩⟩,⟨⟨Z998,Z4759,Z998,Z998⟩,⟨Z1858,Z5508,Z1858,Z1858⟩,⟨(R u112 Z2475 112),(R (R Z6470 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3327,(R Z7371 u75 75),Z3327,Z3327⟩⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5060,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2006,Z5696,Z2006,Z2006⟩,⟨Z2742,Z6670,Z2742,Z2742⟩,⟨Z3540,(R (R Z7505 u21 21) u85 85),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z173 67) 68),Z3615,Z7544,(R u68 (R u67 Z173 67) 68)⟩,⟨(R u74 Z1336 74),Z5091,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2061 112),Z5749,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2810 u51 51),(R Z6897 u71 71),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3799,(R (R (R Z7654 u21 21) u85 85) u99 99),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1505,Z5252,Z1505,Z1505⟩,⟨(R Z2238 u75 75),(R Z6116 u71 71),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7096 u71 71) u83 83),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z749,Z4301,(R (R Z7782 u99 99) u118 118),Z749⟩,⟨(R u96 Z1651 96),Z5414,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2361 48),(R (R Z6353 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3182,(R Z7296 u75 75),Z3182,Z3182⟩⟩,⟨⟨Z1138,Z4822,Z1138,Z1138⟩,⟨Z1896,Z5562,Z1896,Z1896⟩,⟨(R u113 Z2552 113),(R (R Z6492 u21 21) u85 85),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3399,(R Z7420 u83 83),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z249,Z3649,(R (R (R Z7577 u21 21) u83 83) u85 85),Z249⟩,⟨Z1370,Z5122,Z1370,Z1370⟩,⟨Z2110,Z5811,Z2110,Z2110⟩,⟨Z2836,(R (R Z6975 u21 21) u85 85),Z2836,Z2836⟩⟩,⟨⟨(R u74 (R u68 Z605 68) 74),Z3830,(R (R Z7670 u21 21) u85 85),(R u74 (R u68 Z605 68) 74)⟩,⟨(R u32 Z1533 32),Z5283,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2274 112),(R (R Z6149 u71 71) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3054,(R (R (R Z7112 u21 21) u71 71) u85 85),Z3054,Z3054⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4535,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1730,Z5441,Z1730,Z1730⟩,⟨(R u48 Z2404 48),(R (R Z6432 u83 83) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3249,(R (R Z7326 u75 75) u83 83),Z3249,Z3249⟩⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z4904,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z1936,Z5603,Z1936,Z1936⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6576 u99 99),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3451,(R Z7439 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3684,(R (R Z7607 u83 83) u118 118),(R (R Z294 u66 66) u69 69)⟩,⟨Z1413,Z5157,Z1413,Z1413⟩,⟨(R Z2162 u10 10),Z5857,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2890 u118 118),Z7010,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z654,Z3862,(R (R Z7686 u21 21) u85 85),Z654⟩,⟨(R u32 Z1576 32),Z5316,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2312,(R Z6252 u75 75),Z2312,Z2312⟩,⟨Z3105,(R Z7134 u71 71),Z3105,Z3105⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4733,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5484,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2436 112),(R (R (R Z6458 u21 21) u85 85) u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7343 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u96 Z1236 96),Z4957,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1977,Z5649,Z1977,Z1977⟩,⟨Z2681,Z6620,Z2681,Z2681⟩,⟨Z3503,(R Z7480 u118 118),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z353,Z3758,(R (R (R Z7638 u21 21) u85 85) u118 118),Z353⟩,⟨(R u96 Z1452 96),Z5203,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2191,(R (R Z6053 u21 21) u85 85),Z2191,Z2191⟩,⟨Z2988,(R Z7068 u71 71),Z2988,Z2988⟩⟩,⟨⟨Z706,Z3881,(R Z7754 u118 118),Z706⟩,⟨(R u96 Z1608 96),Z5368,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2336,(R Z6292 u75 75),Z2336,Z2336⟩,⟨Z3145,(R (R Z7153 u71 71) u118 118),Z3145,Z3145⟩⟩,⟨⟨(R u68 Z1027 68),Z4763,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u68 Z1864 68),Z5520,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u112 Z2479 112),(R (R (R Z6474 u21 21) u85 85) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3335,(R Z7396 u75 75),Z3335,Z3335⟩⟩,⟨⟨(R (R Z1302 u81 81) u121 121),Z5064,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R (R Z2026 u71 71) u99 99),Z5704,(R (R Z2026 u71 71) u99 99),(R (R Z2026 u71 71) u99 99)⟩,⟨Z2749,(R Z6680 u118 118),Z2749,Z2749⟩,⟨Z3555,(R (R Z7509 u21 21) u85 85),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z177 67) 68),Z3619,(R Z7559 u118 118),(R u68 (R u67 Z177 67) 68)⟩,⟨Z1342,Z5096,Z1342,Z1342⟩,⟨(R u112 Z2070 112),Z5759,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2817,(R Z6933 u83 83),Z2817,Z2817⟩⟩,⟨⟨Z531,Z3813,(R (R (R Z7658 u21 21) u85 85) u99 99),Z531⟩,⟨(R Z1514 u85 85),Z5259,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2243 48),(R (R (R Z6121 u21 21) u71 71) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3032,(R (R Z7100 u71 71) u83 83),Z3032,Z3032⟩⟩,⟨⟨(R Z774 u71 71),Z4339,(R Z7791 u99 99),(R Z774 u71 71)⟩,⟨(R u96 Z1655 96),Z5420,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2375 112),Z6380,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3206 u118 118),(R (R Z7302 u75 75) u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4843,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1905,Z5573,Z1905,Z1905⟩,⟨(R Z2574 u118 118),(R Z6516 u118 118),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3427,(R (R (R Z7425 u21 21) u85 85) u99 99),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z261,Z3656,(R Z7590 u83 83),Z261⟩,⟨Z1376,Z5137,Z1376,Z1376⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5815,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2840,(R (R Z6979 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨Z621,Z3845,(R (R Z7674 u21 21) u85 85),Z621⟩,⟨(R u96 Z1547 96),Z5290,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2281 112),(R Z6155 u71 71),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3067,(R (R (R Z7116 u21 21) u71 71) u85 85),Z3067,Z3067⟩⟩,⟨⟨Z895,Z4581,Z895,Z895⟩,⟨(R Z1737 u50 50),Z5453,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u48 Z2408 48),(R Z6442 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3254,(R (R Z7330 u75 75) u83 83),Z3254,Z3254⟩⟩,⟨⟨(R u32 Z1203 32),Z4912,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1950,Z5619,Z1950,Z1950⟩,⟨Z2665,(R Z6588 u99 99),Z2665,Z2665⟩,⟨Z3456,Z7450,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3703,(R Z7612 u83 83),(R Z299 u66 66)⟩,⟨(R u32 Z1424 32),Z5164,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2167,Z5865,Z2167,Z2167⟩,⟨Z2958,Z7018,Z2958,Z2958⟩⟩,⟨⟨(R Z668 u69 69),Z3868,Z7694,(R Z668 u69 69)⟩,⟨(R u32 Z1580 32),Z5330,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2318,(R Z6268 u75 75),Z2318,Z2318⟩,⟨Z3115,(R (R (R Z7140 u71 71) u99 99) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4742,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1820,Z5492,Z1820,Z1820⟩,⟨(R u48 Z2461 48),(R (R Z6462 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3319,(R Z7356 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R u96 Z1244 96),Z5028,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1990,Z5666,Z1990,Z1990⟩,⟨(R u49 Z2692 49),Z6644,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3510,(R (R (R Z7489 u21 21) u83 83) u85 85),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u68 Z391 68),Z3762,(R (R Z7642 u21 21) u85 85),(R u68 Z391 68)⟩,⟨Z1472,Z5217,Z1472,Z1472⟩,⟨Z2203,(R Z6066 u99 99),Z2203,Z2203⟩,⟨(R Z2993 u121 121),(R Z7075 u71 71),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z724,Z3885,(R Z7759 u118 118),Z724⟩,⟨(R u32 Z1631 32),Z5381,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2340,Z6308,Z2340,Z2340⟩,⟨(R Z3153 u121 121),(R Z7159 u71 71),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u68 Z1031 68),Z4775,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1874,Z5534,Z1874,Z1874⟩,⟨(R u112 Z2483 112),(R (R Z6478 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3341,(R Z7402 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z1307,Z5068,Z1307,Z1307⟩,⟨Z2030,Z5717,Z2030,Z2030⟩,⟨(R Z2756 u50 50),Z6692,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3561,Z7515,Z3561,Z3561⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39125 ok39125)
