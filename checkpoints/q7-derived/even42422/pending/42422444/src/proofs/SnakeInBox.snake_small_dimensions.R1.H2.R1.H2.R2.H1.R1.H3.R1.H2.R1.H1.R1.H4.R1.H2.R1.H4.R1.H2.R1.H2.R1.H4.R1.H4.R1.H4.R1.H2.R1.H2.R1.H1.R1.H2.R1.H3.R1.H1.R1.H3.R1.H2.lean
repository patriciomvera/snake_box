import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s30698 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 9372062976718496792620) (lf 1106053) (lf 1106053)) (node (lf 11342766245) (lf 1157540566511796298) (lf 11342766245) (lf 11342766245)) (node (lf 49483258363979) (lf 1107978974740693014) (lf 49483258363979) (lf 49483258363979)) (lf 8523751471)) (node (node (lf 112710479093899) (lf 9371927876426256826426) (lf 112710479093899) (lf 112710479093899)) (node (lf 105015105872015) (lf 7453124193896525578252) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436416017) (lf 9002893904764476096550) (lf 5436416017) (lf 5436416017)) (lf 8456454202)) (node (node (lf 221205) (lf 1157532865501102088) (lf 221205) (lf 221205)) (node (lf 16711622839) (lf 891790796242731022) (lf 16711622839) (lf 16711622839)) (lf 1108007568553951430) (lf 3514795)) (node (node (lf 990895282853224588) (lf 135250735710228) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105521) (lf 1107970178647539732) (lf 2105521) (lf 2105521)) (lf 17114587343) (lf 9372026939125384740892))) (node (node (node (lf 11208351879) (lf 7896134300734210031662) (lf 11208351879) (lf 11208351879)) (node (lf 3087368235) (lf 6272532570977943535624) (lf 3087368235) (lf 3087368235)) (node (lf 1679437) (lf 6125057707475405668378) (lf 1679437) (lf 1679437)) (lf 68177774944340)) (node (node (lf 7527046286980775231620) (lf 9298122895628379537484) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702697) (lf 909804095509020684) (lf 11879702697) (lf 11879702697)) (node (lf 120410953392339) (lf 9076707904856236048426) (lf 120410953392339) (lf 120410953392339)) (lf 2105473)) (node (node (lf 47832447000599) (lf 1157516373094875148) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124077) (lf 7305649321597894688782) (lf 4094124077) (lf 4094124077)) (lf 6241869899) (lf 5756068777307456864272)) (node (node (lf 270365) (lf 115457378631702) (lf 270365) (lf 270365)) (node (lf 117111478853765) (lf 891806189405683732) (lf 117111478853765) (lf 117111478853765)) (lf 1810593) (lf 7896134291938117009438))) (node (node (node (lf 92919001325701) (lf 9372080992216517935150) (lf 92919001325701) (lf 92919001325701)) (node (lf 3020251149) (lf 1107960283042840584) (lf 3020251149) (lf 3020251149)) (node (lf 990906280989769924) (lf 9076563780872066908186) (lf 990906280989769924) (lf 990906280989769924)) (lf 69277286588502)) (node (node (lf 113810124955787) (lf 9298140911126400680014) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987297813) (lf 7305658327697637818380) (lf 64324987297813) (lf 64324987297813)) (lf 119311307530437) (lf 3490065)) (node (node (lf 2080612379) (lf 765690004797399054) (lf 2080612379) (lf 2080612379)) (node (lf 16980091037) (lf 7305793436785970806798) (lf 16980091037) (lf 16980091037)) (lf 999919527894007962) (lf 9372026932528314974224)) (node (node (lf 99517413499013) (lf 882795697723179044) (lf 99517413499013) (lf 99517413499013)) (node (lf 127007486189767) (lf 1107996566926999572) (lf 127007486189767) (lf 127007486189767)) (lf 1876133) (lf 9372080988917983051816))) (node (node (node (lf 11476787339) (lf 7600959380553625829434) (lf 11476787339) (lf 11476787339)) (node (lf 846771849111306380) (lf 9076545756577952743432) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 122609439695047) (lf 7453232293481722200100) (lf 122609439695047) (lf 122609439695047)) (lf 16712130805)) (node (node (lf 82209907429036952849072140) (lf 9298239996915272777818) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639143) (lf 78066802130958) (lf 12416639143) (lf 12416639143)) (lf 65426781003799) (lf 3391797)) (node (node (lf 837756402579759242) (lf 141297579147284) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 9371806279240076607646) (lf 91262015422484) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16980353229) (lf 7896134288639582126104)) (node (node (lf 100617059360903) (lf 1157532867782803498) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502125765) (lf 909817289648668694) (lf 119310502125765) (lf 119310502125765)) (lf 1117024664420122792) (lf 8043699245025388494892)))) (node (node (node (node (lf 1597579) (lf 9150404811357684154414) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 1157559258746617938) (lf 12416524455) (lf 12416524455)) (node (lf 120410416455883) (lf 1098986069003108374) (lf 120410416455883) (lf 120410416455883)) (lf 7516831790)) (node (node (lf 112709673787525) (lf 9298077857433082495048) (lf 112709673787525) (lf 112709673787525)) (node (lf 855780697969082510) (lf 738667307118788620) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 16174948559) (lf 9002956955159259398182) (lf 16174948559) (lf 16174948559)) (lf 139104664395965)) (node (node (lf 679963) (lf 1157559253780561928) (lf 679963) (lf 679963)) (node (lf 16711622825) (lf 1107963581577740302) (lf 16711622825) (lf 16711622825)) (lf 8120901657) (lf 3408249)) (node (node (lf 52228882882575) (lf 91268122460182) (lf 52228882882575) (lf 52228882882575)) (node (lf 1630403) (lf 891802890870751252) (lf 1630403) (lf 1630403)) (lf 778321) (lf 9297933719155262193694))) (node (node (node (lf 1122313) (lf 9298086850338686091310) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 7748272096877392019464) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336231399437) (lf 7748371185964799000602) (lf 42336231399437) (lf 42336231399437)) (lf 136905641074869)) (node (node (lf 43432789811215) (lf 9298239989218691383372) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686289) (lf 7231817308207136849932) (lf 11879686289) (lf 11879686289)) (node (lf 119861130453186) (lf 7453376426261984362564) (lf 119861130453186) (lf 119861130453186)) (lf 2105597)) (node (node (lf 47832447049751) (lf 909815644810723340) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094009373) (lf 9076536752677232869390) (lf 4094009373) (lf 4094009373)) (lf 6107586587) (lf 5829873768000938803216)) (node (node (lf 1319069) (lf 141303753916438) (lf 1319069) (lf 1319069)) (node (lf 8412670172896167502018) (lf 1107978974740693012) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2105553) (lf 9371909846634584522782))) (node (node (node (lf 110512261243017) (lf 9372026952319524274228) (lf 110512261243017) (lf 110512261243017)) (node (lf 90671650296583557193433100) (lf 882780298318888968) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 990904631520952460) (lf 9002893898167406329882) (lf 990904631520952460) (lf 990904631520952460)) (lf 136905775440055)) (node (node (lf 113811198697607) (lf 9372026966613175435342) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416622757) (lf 7231889365801174908940) (lf 12416622757) (lf 12416622757)) (lf 134704470319301) (lf 3424537)) (node (node (lf 6107144219) (lf 1157532865903755278) (lf 6107144219) (lf 6107144219)) (node (lf 4228243487) (lf 7453376396575170412558) (lf 4228243487) (lf 4228243487)) (lf 6241869853) (lf 8043483061248158040088)) (node (node (lf 1026919682631073957) (lf 1157540563961659428) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8486466157489772093634) (lf 747682203089190934) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2023655) (lf 8855220876281263800364))) (node (node (node (lf 13624500363) (lf 8855355991966666555450) (lf 13624500363) (lf 13624500363)) (node (lf 25841409253391) (lf 9002776794681489833992) (lf 25841409253391) (lf 25841409253391)) (node (lf 999913480378728646) (lf 7453250307880231714852) (lf 999913480378728646) (lf 999913480378728646)) (lf 136905775325369)) (node (node (lf 97316511015053) (lf 9372063014101892137072) (lf 97316511015053) (lf 97316511015053)) (node (lf 16577454263) (lf 765690004797292558) (lf 16577454263) (lf 16577454263)) (lf 119311441748167) (lf 3522881)) (node (node (lf 981886983952621706) (lf 141298653020180) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564857) (lf 111055640641556) (lf 1564857) (lf 1564857)) (lf 6376087631) (lf 6862900449926877265948)) (node (node (lf 1035927981128999046) (lf 1157540564364312618) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14564270279) (lf 765703198936973334) (lf 14564270279) (lf 14564270279)) (lf 1117024664285675688) (lf 9371864818334892130348)))) (node (node (node (node (lf 13221568645) (lf 8855274920576303972398) (lf 13221568645) (lf 13221568645)) (node (lf 101716168319113) (lf 5682227753418909384712) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410282221707) (lf 1098987168514752534) (lf 120410282221707) (lf 120410282221707)) (lf 925745)) (node (node (lf 95118293049477) (lf 7822347340931912024140) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719377) (lf 909804095509004300) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 7748515309948968140842) (lf 14027432081) (lf 14027432081)) (lf 140754468700348)) (node (node (lf 29139004497941) (lf 88520081440780) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959775259) (lf 7231817309306648477710) (lf 3959775259) (lf 3959775259)) (lf 14564384921) (lf 3506553)) (node (node (lf 86441664369572614550765582) (lf 141298653020182) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 46734412161093) (lf 765703198936973332) (lf 46734412161093) (lf 46734412161093)) (lf 1827037) (lf 9297942726354516951070))) (node (node (node (lf 39584029343753) (lf 9150548926545760272430) (lf 39584029343753) (lf 39584029343753)) (node (lf 837765199746654346) (lf 693629111150739464) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 100344237589254090412032012) (lf 7231871359099246788634) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1135043461982617780)) (node (node (lf 96216999387275) (lf 9372081008709192351820) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686353) (lf 9076491715581447454732) (lf 16174686353) (lf 16174686353)) (node (lf 64327135158293) (lf 9076707919149887209540) (lf 64327135158293) (lf 64327135158293)) (lf 3449251)) (node (node (lf 84628054252200188107210760) (lf 141296773791758) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107373) (lf 7748380186566983991310) (lf 12685107373) (lf 12685107373)) (lf 122610245066955) (lf 8855220860888101011472)) (node (node (lf 29140078370853) (lf 1157532866709061658) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 1098986069003108372) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1925349) (lf 9372026940224896368670))) (node (node (node (lf 7379454317793297612932) (lf 9371864823832450269238) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 95119232770189) (lf 1107960283042856968) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 9002902905366661087258) (lf 5302214727) (lf 5302214727)) (lf 1144050661371592886)) (node (node (lf 7600842263877932630150) (lf 9298239993616737894484) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443154597) (lf 9002776796880513089548) (lf 16443154597) (lf 16443154597)) (lf 990910679573217476) (lf 3359007)) (node (node (lf 50031738740763) (lf 1157536164438687758) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 7748542316153569624078) (lf 12819325087) (lf 12819325087)) (lf 8389369885) (lf 7895918115857467949080)) (node (node (lf 1368103) (lf 1157518573862993958) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 909811792090447894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16577781927) (lf 9371765739143089799212))) (node (node (node (lf 42334217707533) (lf 8855364999165921312826) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154436111) (lf 7748524298456525225992) (lf 3154436111) (lf 3154436111)) (node (lf 999913480378695822) (lf 9076707901557701165092) (lf 999913480378695822) (lf 999913480378695822)) (lf 9445854497302812229816)) (node (node (lf 114908697043081) (lf 141303619682337) (lf 114908697043081) (lf 114908697043081)) (node (lf 1515577) (lf 945833992576466958) (lf 1515577) (lf 1515577)) (lf 135804653068499) (lf 3539273)) (node (node (lf 85837127663781805736280084) (lf 141300532297748) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548473) (lf 738675003700232212) (lf 1548473) (lf 1548473)) (lf 8523603999) (lf 9371720694350722990108)) (node (node (lf 31338833174565) (lf 1157536168062566468) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455598217) (lf 945847186716147734) (lf 114912455598217) (lf 114912455598217)) (lf 8389533741) (lf 9298113870836938735660)))) (node (node (node (node (lf 882795696314450053) (lf 8043699246124900122670) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 6789194545579406164104) (lf 7453115184498247565320) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8043708269824413548682) (lf 1107996566926999574) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 68727597867093)) (node (node (lf 6346382602072256233604) (lf 9298086866831360507980) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288670225) (lf 693631310174011404) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 7748524317148222898218) (lf 1728595) (lf 1728595)) (lf 140754603131102)) (node (node (lf 2080579607) (lf 725164211797442572) (lf 2080579607) (lf 2080579607)) (node (lf 12819325099) (lf 9076491716680959082510) (lf 12819325099) (lf 12819325099)) (lf 16711885001) (lf 1144021519950659638)) (node (node (lf 999903581619609754) (lf 111061479538710) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 5637767237) (lf 945847186716147732) (lf 5637767237) (lf 5637767237)) (lf 1826977) (lf 8043618172535514284062))) (node (node (node (lf 92919001325703) (lf 9371927869829187059758) (lf 92919001325703) (lf 92919001325703)) (node (lf 1417261) (lf 891787497707831304) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 7231889373497756303386) (lf 112713566560397) (lf 112713566560397)) (lf 69827109511255)) (node (node (lf 113809185431687) (lf 9150548944137946316878) (lf 113809185431687) (lf 113809185431687)) (node (lf 1523892) (lf 7453223273088327909388) (lf 1523892) (lf 1523892)) (node (lf 64327672045589) (lf 9002956972751445442630) (lf 64327672045589) (lf 64327672045589)) (lf 3383707)) (node (node (lf 118759605141657) (lf 1157515273717448718) (lf 118759605141657) (lf 118759605141657)) (node (lf 12685058205) (lf 7453250295785603809294) (lf 12685058205) (lf 12685058205)) (lf 999920078253867210) (lf 9298077826646756917264)) (node (node (lf 99517413531813) (lf 1157559254988521498) (lf 99517413531813) (lf 99517413531813)) (node (lf 5235081287) (lf 1098987168514752532) (lf 5235081287) (lf 5235081287)) (lf 1925315) (lf 9371864816135868874792))) (node (node (node (lf 10403029131) (lf 9371909859828724056118) (lf 10403029131) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 7748326140072920563720) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302181903) (lf 9076897047244492931098) (lf 5302181903) (lf 5302181903)) (lf 66528440393817)) (node (node (lf 1187857) (lf 9371927891819419615318) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 9002902897670079692812) (lf 65424767508519) (lf 65424767508519)) (lf 65426915254343) (lf 3457321)) (node (node (lf 102814874558603) (lf 1157560353694859278) (lf 102814874558603) (lf 102814874558603)) (node (lf 17114325175) (lf 9076743918260092289038) (lf 17114325175) (lf 17114325175)) (lf 14832853149) (lf 9297942723055982067736)) (node (node (lf 3624255527) (lf 1157536166049300518) (lf 3624255527) (lf 3624255527)) (node (lf 40136939708425) (lf 747687700647411734) (lf 40136939708425) (lf 40136939708425)) (lf 15369576617) (lf 8855274919476792344620))) (node (node (node (lf 41784394874893) (lf 9298122885732774887482) (lf 41784394874893) (lf 41784394874893)) (node (lf 97318524477583) (lf 639588114377064460) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448841) (lf 9076563787469136674854) (lf 5436448841) (lf 5436448841)) (lf 8523571259)) (node (node (lf 7674638256168252850316) (lf 141296371154952) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639513) (lf 738668406630432782) (lf 8120639513) (lf 8120639513)) (lf 999917878962176198) (lf 3408225)) (node (node (lf 121506572230797) (lf 115459526115348) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515697) (lf 891797393312530452) (lf 1515697) (lf 1515697)) (lf 14967070879) (lf 9297996768450533867548)) (node (node (lf 10920724719606218129416) (lf 1157536168196784198) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027399305) (lf 891806189405683734) (lf 14027399305) (lf 14027399305)) (lf 8322416684) (lf 9298140892434703007788))))) (node (node (node (node (node (lf 1138821) (lf 9372080991117006307372) (lf 1138821) (lf 1138821)) (node (lf 97318121824393) (lf 1157559258209747018) (lf 97318121824393) (lf 97318121824393)) (node (lf 5235114059) (lf 891820483057057814) (lf 5235114059) (lf 5235114059)) (lf 7583948847)) (node (node (lf 112711552835723) (lf 9298239979323086733370) (lf 112711552835723) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 9076437672385918910476) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7583965201) (lf 9076680881059448520742) (lf 7583965201) (lf 7583965201)) (lf 2072701)) (node (node (lf 679957) (lf 1157533965012746248) (lf 679957) (lf 679957)) (node (lf 12416622761) (lf 909805195020648462) (lf 12416622761) (lf 12416622761)) (lf 8120901719) (lf 3539297)) (node (node (lf 1302559) (lf 141303753916436) (lf 1302559) (lf 1302559)) (node (lf 2105505) (lf 747687700647411732) (lf 2105505) (lf 2105505)) (lf 14966972575) (lf 9372080982320913285148))) (node (node (node (lf 13355835527) (lf 8043708253324154880046) (lf 13355835527) (lf 13355835527)) (node (lf 3892674603) (lf 7231763262812585050120) (lf 3892674603) (lf 3892674603)) (node (lf 44535388921925) (lf 6272631660065350516762) (lf 44535388921925) (lf 44535388921925)) (lf 68177774944308)) (node (node (lf 7527046286980976582788) (lf 8855419052257054507084) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702673) (lf 945832893064855564) (lf 11879702673) (lf 11879702673)) (node (lf 981902380739748034) (lf 9002956957358282653738) (lf 981902380739748034) (lf 981902380739748034)) (lf 1056893)) (node (node (lf 3691241495) (lf 1157518572118163468) (lf 3691241495) (lf 3691241495)) (node (lf 4094124061) (lf 7453223274187839537166) (lf 4094124061) (lf 4094124061)) (lf 6376087627) (lf 6346364587667236257808)) (node (node (lf 270361) (lf 141301337702422) (lf 270361) (lf 270361)) (node (lf 125908377247941) (lf 909820588183601172) (lf 125908377247941) (lf 125908377247941)) (lf 1777873) (lf 8043708244528061857822))) (node (node (node (lf 110511187370117) (lf 9371765743541136310324) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288703013) (lf 693629111150755848) (lf 3288703013) (lf 3288703013)) (node (lf 8117504253868195217548) (lf 7305793443383040573466) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69277286588470)) (node (node (lf 113811198697611) (lf 9371927887421373104206) (lf 113811198697611) (lf 113811198697611)) (node (lf 11363716799950966136868) (lf 7453232280287582666764) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 134704738771155) (lf 3522833)) (node (node (lf 32437673631771) (lf 765690010635943950) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 7453367389375915655182) (lf 4228341807) (lf 4228341807)) (lf 1810525) (lf 9372080975723843518480)) (node (node (lf 125906229502117) (lf 1157532867380150308) (lf 125906229502117) (lf 125906229502117)) (node (lf 113812943986823) (lf 1098993765584617492) (lf 113812943986823) (lf 113812943986823)) (lf 16443547845) (lf 6862972516317008347180))) (node (node (node (lf 13624270987) (lf 8855337977568157040698) (lf 13624270987) (lf 13624270987)) (node (lf 846773498580074636) (lf 7231889363602151653384) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 113813078204559) (lf 7748380198661611896868) (lf 113813078204559) (lf 113813078204559)) (lf 136905775554777)) (node (node (lf 82209907429036952849072136) (lf 9372026973210245202010) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16577405111) (lf 693632409685622798) (lf 16577405111) (lf 16577405111)) (lf 65427317907527) (lf 3359031)) (node (node (lf 981871590655615114) (lf 141298384551956) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 516145) (lf 93461307113492) (lf 516145) (lf 516145)) (lf 14832738461) (lf 9372026936926361485336)) (node (node (lf 819750800968704134) (lf 1157533967294447658) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 13490512069) (lf 945846087204503574) (lf 13490512069) (lf 13490512069)) (lf 1080990369708572840) (lf 8855355984270085161004)))) (node (node (node (node (lf 106661890015364) (lf 9371765740242601426990) (lf 106661890015364) (lf 106661890015364)) (node (lf 11342766217) (lf 1157560358258262098) (lf 11342766217) (lf 11342766217)) (node (lf 129206509478091) (lf 1107993268392067094) (lf 129206509478091) (lf 129206509478091)) (lf 8456355886)) (node (node (lf 95118293082253) (lf 9371864833728054919240) (lf 95118293082253) (lf 95118293082253)) (node (lf 855780697969049742) (lf 747674506507747340) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448465) (lf 9076743931454231822374) (lf 14027448465) (lf 14027448465)) (lf 140754468896988)) (node (node (lf 1234031379621265428) (lf 1157560353292206088) (lf 1234031379621265428) (lf 1234031379621265428)) (node (lf 16711622809) (lf 6051225688587089690638) (lf 16711622809) (lf 16711622809)) (lf 14564384981) (lf 3424633)) (node (node (lf 52231030431767) (lf 141298384551958) (lf 52231030431767) (lf 52231030431767)) (node (lf 1663171) (lf 909817289648668692) (lf 1663171) (lf 1663171)) (lf 761937) (lf 9371720695450234617886))) (node (node (node (lf 22541666230281) (lf 9371873826633658515502) (lf 22541666230281) (lf 22541666230281)) (node (lf 129205167038635) (lf 9002650693891923230728) (lf 129205167038635) (lf 129205167038635)) (node (lf 5167996941) (lf 9002749782979330211866) (lf 5167996941) (lf 5167996941)) (lf 134705544077493)) (node (node (lf 43433863553039) (lf 9372026965513663807564) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686381) (lf 7305604284502109274124) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 7748524331441874059332) (lf 1744981) (lf 1744981)) (lf 2105593)) (node (node (lf 1253401) (lf 1157536164304470028) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 6272640660667535507470) (lf 8389107757) (lf 8389107757)) (lf 6107521051) (lf 6346391609265000529936)) (node (node (lf 1319065) (lf 1157515274522755098) (lf 1319065) (lf 1319065)) (node (lf 7822338331541218279556) (lf 891820483057057812) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1712289) (lf 8855419026968287068190))) (node (node (node (lf 6198790635083801870468) (lf 9372080995515052818484) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318390292645) (lf 891787497707847688) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280989720716) (lf 9076680874462378754074) (lf 990906280989720716) (lf 990906280989720716)) (lf 136905775308983)) (node (node (lf 113811198828687) (lf 9298276019115222040654) (lf 113811198828687) (lf 113811198828687)) (node (lf 16443187381) (lf 7305676342096147333132) (lf 16443187381) (lf 16443187381)) (lf 134704738771141) (lf 3490073)) (node (node (lf 50031738724379) (lf 1157533965415399438) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341855) (lf 7748524301755060109326) (lf 8523341855) (lf 8523341855)) (lf 8389369941) (lf 9297861658262689251352)) (node (node (lf 1026915284316102788) (lf 1157559255659610148) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7896134315035445444742) (lf 765696601867108374) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1892551) (lf 9297942734051098345516))) (node (node (node (lf 1155085) (lf 9298077849736501100602) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 9076563770976462258184) (lf 3154468903) (lf 3154468903)) (node (lf 8191291231262545068174) (lf 9002776810074652622884) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16712114393)) (node (node (lf 114908697059469) (lf 9372081028500401651824) (lf 114908697059469) (lf 114908697059469)) (node (lf 16577388711) (lf 882783596853755918) (lf 16577388711) (lf 16577388711)) (lf 135804250415315) (lf 3547567)) (node (node (lf 1286173) (lf 107762944606228) (lf 1286173) (lf 1286173)) (node (lf 1564849) (lf 115454224023572) (lf 1564849) (lf 1564849)) (lf 6376087583) (lf 7526983236581629083676)) (node (node (lf 1035927981531652230) (lf 1157559256062263338) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125705) (lf 882796790993436694) (lf 119310502125705) (lf 119310502125705)) (lf 15772246187) (lf 8855364991469339918380)))) (node (node (node (node (lf 11074117765) (lf 9297996778346138517550) (lf 11074117765) (lf 11074117765)) (node (lf 12416524453) (lf 6124949611188743929864) (lf 12416524453) (lf 12416524453)) (node (lf 129207314800843) (lf 1107994367903711254) (lf 129207314800843) (lf 129207314800843)) (lf 16174948529)) (node (node (lf 112710479093893) (lf 8043708269816829296716) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583703087) (lf 945832893064839180) (lf 7583703087) (lf 7583703087)) (node (lf 16174948553) (lf 9002893906963499352106) (lf 16174948553) (lf 16174948553)) (lf 1040503)) (node (node (lf 46731190542357) (lf 141296639574028) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107371) (lf 7305604285601620901902) (lf 12685107371) (lf 12685107371)) (lf 14564368585) (lf 3539321)) (node (node (lf 105014032031887) (lf 107762944606230) (lf 105014032031887) (lf 105014032031887)) (node (lf 46184589230149) (lf 882796790993436692) (lf 46184589230149) (lf 46184589230149)) (lf 1827033) (lf 9371729702649489375262))) (node (node (node (lf 39585103151113) (lf 9371909855430677545006) (lf 39585103151113) (lf 39585103151113)) (node (lf 1053937981860438154) (lf 747672307484491784) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912724082885) (lf 7305658335394219212826) (lf 114912724082885) (lf 114912724082885)) (lf 1117027413064843444)) (node (node (lf 113809185431691) (lf 8855392031758801862734) (lf 113809185431691) (lf 113809185431691)) (node (lf 12550856885) (lf 6125057699778824273932) (lf 12550856885) (lf 12550856885)) (node (lf 64327403610181) (lf 9076743947946906239044) (lf 64327403610181) (lf 64327403610181)) (lf 3482023)) (node (node (lf 84628054252200188107194376) (lf 88520215674894) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107357) (lf 9002758783581515202574) (lf 12685107357) (lf 12685107357)) (lf 122610245066907) (lf 9371729694952907980816)) (node (node (lf 2953117733) (lf 1157533966220705818) (lf 2953117733) (lf 2953117733)) (node (lf 1630279) (lf 1107993268392067092) (lf 1630279) (lf 1630279)) (lf 1876163) (lf 9372080983420424912926))) (node (node (node (lf 7379454317793767399558) (lf 7896134305132256542774) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103915460059277) (lf 6272586614173472079880) (lf 103915460059277) (lf 103915460059277)) (node (lf 43435743043599) (lf 9076689881661633511450) (lf 43435743043599) (lf 43435743043599)) (lf 1117028512710705334)) (node (node (lf 7600842271574581174410) (lf 9372026969911710318676) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 134702591025317) (lf 9076563773175485513740) (lf 134702591025317) (lf 134702591025317)) (lf 1098999269854716114) (lf 3440927)) (node (node (lf 6107389979) (lf 1157540562485264398) (lf 6107389979) (lf 6107389979)) (node (lf 17114325179) (lf 9002920913168100835342) (lf 17114325179) (lf 17114325179)) (lf 14832853205) (lf 7527046284777389129752)) (node (node (lf 30239724216359) (lf 1157532867514368038) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 945840589646282774) (lf 1646665) (lf 1646665)) (lf 15503777959) (lf 7527109346167288709164))) (node (node (node (lf 42334217805837) (lf 9298086856935755857978) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243471) (lf 9002920909869565952008) (lf 4228243471) (lf 4228243471)) (node (lf 999912930287337614) (lf 7231889380094826070054) (lf 999912930287337614) (lf 999912930287337614)) (lf 8523849819)) (node (node (lf 114910844559497) (lf 1157502079175065608) (lf 114910844559497) (lf 114910844559497)) (node (lf 8120639543) (lf 1098956382188765198) (lf 8120639543) (lf 8120639543)) (lf 135804116164807) (lf 3391821)) (node (node (lf 85837127663781805736280076) (lf 111061479538708) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548465) (lf 747682203089190932) (lf 1548465) (lf 1548465)) (lf 14967070935) (lf 7600842270470639566876)) (node (node (lf 22542605918217) (lf 1157540566109143108) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270277) (lf 1098969576328445974) (lf 14564270277) (lf 14564270277)) (lf 7583932461) (lf 9371900847131911159852)))) (node (node (node (node (lf 9597689991) (lf 9150503890549486485550) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 639585915219591176) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 1098993765584617494) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68727597867061)) (node (node (lf 7526974222789667537028) (lf 9371873843126332932172) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703081) (lf 738667307118805004) (lf 7583703081) (lf 7583703081)) (node (lf 6107603027) (lf 9076689890457726533674) (lf 6107603027) (lf 6107603027)) (lf 140754603131070)) (node (node (lf 5838675991) (lf 1157509776025010188) (lf 5838675991) (lf 5838675991)) (node (lf 12819325083) (lf 6125057700878335901710) (lf 12819325083) (lf 12819325083)) (lf 14564270233) (lf 1144026468625399884)) (node (node (lf 8191210140627843104910) (lf 141300800765974) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747322053) (lf 1098969576328445972) (lf 117111747322053) (lf 117111747322053)) (lf 1810649) (lf 8855274911780210950174))) (node (node (node (lf 110512261111943) (lf 9298239972726016966702) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941055131685) (lf 909801896485748744) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849485) (lf 7305676349792728727578) (lf 121509793849485) (lf 121509793849485)) (lf 69827109511223)) (node (node (lf 113810124972175) (lf 9298122896727891165262) (lf 113810124972175) (lf 113810124972175)) (node (lf 1523894) (lf 9002749775282748817420) (lf 1523894) (lf 1523894)) (node (lf 64327135043605) (lf 9076743949046417866822) (lf 64327135043605) (lf 64327135043605)) (lf 3408145)) (node (node (lf 972878685320454280) (lf 747675606019481614) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091061) (lf 7748398200965493506062) (lf 16980091061) (lf 16980091061)) (lf 999920078253867162) (lf 9371864802941729341456)) (node (node (lf 95119098552453) (lf 1157560354500165658) (lf 95119098552453) (lf 95119098552453)) (node (lf 5771952199) (lf 1107994367903711252) (lf 5771952199) (lf 5771952199)) (lf 128658297356482) (lf 9371909852132142661672))) (node (node (node (lf 11476770955) (lf 9372026953419035902006) (lf 11476770955) (lf 11476770955)) (node (lf 846773498580123812) (lf 9002704737087451774984) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912858300615) (lf 6272640672762163413028) (lf 114912858300615) (lf 114912858300615)) (lf 113643749955258445950812216)) (node (node (lf 9346855575561) (lf 9298239994716249522262) (lf 9346855575561) (lf 9346855575561)) (node (lf 65425170161703) (lf 9002920912068589207564) (lf 65425170161703) (lf 65425170161703)) (lf 65426915254295) (lf 3506473)) (node (node (lf 120409073885339) (lf 10804707348) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819226783) (lf 9076897040647423164430) (lf 12819226783) (lf 12819226783)) (lf 14832804045) (lf 9371765728147973521432)) (node (node (lf 100617059377319) (lf 1157540564095877158) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101460473106039095304) (lf 765702099425329174) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 16174882985) (lf 9297996777246626889772))) (node (node (node (lf 95117487743115) (lf 9371909862027747311674) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015105904807) (lf 5682236762817187397644) (lf 105015105904807) (lf 105015105904807)) (node (lf 7583965261) (lf 7305793449980110340134) (lf 7583965261) (lf 7583965261)) (lf 8456732762)) (node (node (lf 7674638256168252850312) (lf 1157516372826439688) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639157) (lf 747675606019391502) (lf 12416639157) (lf 12416639157)) (lf 1108007568621101266) (lf 3440993)) (node (node (lf 121508719730843) (lf 115457378631700) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515681) (lf 909811792090447892) (lf 1515681) (lf 1515681)) (lf 14967038159) (lf 9371783744745506291740)) (node (node (lf 97318121824421) (lf 1157540566243360838) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270217) (lf 909820588183601174) (lf 14564270217) (lf 14564270217)) (lf 7516815404) (lf 9371927868729675431980))))) (node (node (node (node (node (lf 1138823) (lf 7600878309163263246382) (lf 1138823) (lf 1138823)) (node (lf 11879653543) (lf 1107996569813041226) (lf 11879653543) (lf 11879653543)) (node (lf 6040420427) (lf 909834881834975254) (lf 6040420427) (lf 6040420427)) (lf 8523472943)) (node (node (lf 86321394720901) (lf 9372026955618059157562) (lf 86321394720901) (lf 86321394720901)) (node (lf 855780697969082534) (lf 76967290503180) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14027448525) (lf 9002920926362240368678) (lf 14027448525) (lf 14027448525)) (lf 1024117)) (node (node (lf 221207) (lf 909815644542287880) (lf 221207) (lf 221207)) (node (lf 12416622745) (lf 945833992576483342) (lf 12416622745) (lf 12416622745)) (lf 8120901717) (lf 3482023)) (node (node (lf 17044242358287) (lf 88521021014038) (lf 17044242358287) (lf 17044242358287)) (node (lf 9445588753034933305504) (lf 765702099425329172) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 17114587295) (lf 6420241643651337650206))) (node (node (node (lf 13356032135) (lf 8855364992568851546158) (lf 13356032135) (lf 13356032135)) (node (lf 3892690987) (lf 7305550239107557474312) (lf 3892690987) (lf 3892690987)) (node (lf 51132458688581) (lf 7231862351899992031258) (lf 51132458688581) (lf 51132458688581)) (lf 65978550091828)) (node (node (lf 1171471) (lf 9298140910026889052236) (lf 1171471) (lf 1171471)) (node (lf 16174686383) (lf 1107962482066112524) (lf 16174686383) (lf 16174686383)) (node (lf 117661972979906) (lf 9076743933653255077930) (lf 117661972979906) (lf 117661972979906)) (lf 1056889)) (node (node (lf 5838725143) (lf 882794047046451212) (lf 5838725143) (lf 5838725143)) (node (lf 8389107771) (lf 7748371179367729233934) (lf 8389107771) (lf 8389107771)) (lf 6376087579) (lf 7526956208386795044880)) (node (node (lf 270353) (lf 141303619682326) (lf 270353) (lf 270353)) (node (lf 117111747289221) (lf 945849385739436052) (lf 117111747289221) (lf 117111747289221)) (lf 2105561) (lf 8855364983772758523934))) (node (node (node (lf 110511187435657) (lf 8855355988668131672116) (lf 110511187435657) (lf 110511187435657)) (node (lf 4094009381) (lf 747672307484508168) (lf 4094009381) (lf 4094009381)) (node (lf 936861435992506508) (lf 7453367395972985421850) (lf 936861435992506508) (lf 936861435992506508)) (lf 65978684325942)) (node (node (lf 96217938911367) (lf 9150666037728258162766) (lf 96217938911367) (lf 96217938911367)) (node (lf 11363716799950966136852) (lf 7748380185467472363532) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 121510330785989) (lf 3424531)) (node (node (lf 50029859676187) (lf 1157518572252381198) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309039) (lf 7748515294555805351950) (lf 4228309039) (lf 4228309039)) (lf 6241869901) (lf 6346382606463792283672)) (node (node (lf 125905692565637) (lf 1157533966891794468) (lf 125905692565637) (lf 125905692565637)) (node (lf 118210990497927) (lf 1108000964973576212) (lf 118210990497927) (lf 118210990497927)) (lf 16443547813) (lf 7527055302971760164908))) (node (node (node (lf 11476885643) (lf 9371846811632964010042) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 7453250292487068925960) (lf 1433647) (lf 1433647)) (node (lf 122609439694991) (lf 7231889378995314442276) (lf 122609439694991) (lf 122609439694991)) (lf 16712130777)) (node (node (lf 82209907429036952849055752) (lf 9372081016405773746266) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135802102669479) (lf 738668406630416398) (lf 135802102669479) (lf 135802102669479)) (lf 65427317907479) (lf 3440961)) (node (node (lf 981886983952629915) (lf 93461307203604) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 96718788214909369626001440) (lf 107756703105044) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16980353181) (lf 9372080980121890029592)) (node (node (lf 1035927981531660455) (lf 909820594022334506) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 110514274869385) (lf 1098968476816801814) (lf 110514274869385) (lf 110514274869385)) (lf 1117019166727536808) (lf 9150503889449974857772)))) (node (node (node (node (lf 9463472261) (lf 7600896323561772761134) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 1157560360539963508) (lf 97318121808009) (lf 97318121808009)) (node (lf 113813212455051) (lf 909835981346619414) (lf 113813212455051) (lf 113813212455051)) (lf 1974385)) (node (node (lf 112710479126669) (lf 9372026963314640552008) (lf 112710479126669) (lf 112710479126669)) (node (lf 855780147877691534) (lf 765688905285664780) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027432137) (lf 7305793452179133595690) (lf 14027432137) (lf 14027432137)) (lf 140754468896956)) (node (node (lf 5704491029) (lf 725157614727577612) (lf 5704491029) (lf 5704491029)) (node (lf 1531963) (lf 6125012664882062114830) (lf 1531963) (lf 1531963)) (lf 14564384969) (lf 3449251)) (node (node (lf 86441664369572614550798358) (lf 93461307203606) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1728707) (lf 945846087204503572) (lf 1728707) (lf 1728707)) (lf 729169) (lf 7600842271570151194654))) (node (node (node (lf 40133852274697) (lf 9298113871936450363438) (lf 40133852274697) (lf 40133852274697)) (node (lf 129204227498123) (lf 9076437670186895654920) (lf 129204227498123) (lf 129204227498123)) (node (lf 6241755205) (lf 9076536759274302636058) (lf 6241755205) (lf 6241755205)) (lf 1135043461982748884)) (node (node (lf 43433863667727) (lf 9298276018015710412876) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879653521) (lf 7748326142271943819276) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158341) (lf 9076689904751377694788) (lf 64327135158341) (lf 64327135158341)) (lf 2105585)) (node (node (lf 13745439023113) (lf 945844441829752844) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107741) (lf 7231871352502177021966) (lf 8389107741) (lf 8389107741)) (lf 121510733439179) (lf 7526983229984559317008)) (node (node (lf 1319057) (lf 1157516374034399258) (lf 1319057) (lf 1319057)) (node (lf 8412634141899923931268) (lf 909834881834975252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9445732885817342951584) (lf 9371927861033094037534))) (node (node (node (lf 7379382255801213173892) (lf 9371846809433940754486) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292621) (lf 909801896485765128) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 7453376403172240179226) (lf 1695823) (lf 1695823)) (lf 1144050661371723990)) (node (node (lf 6420178585566483398790) (lf 9372062995410194464846) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12685058213) (lf 7453250294686092181516) (lf 12685058213) (lf 12685058213)) (lf 134705007206597) (lf 3391773)) (node (node (lf 3959676955) (lf 909805195020738574) (lf 3959676955) (lf 3959676955)) (node (lf 12819325111) (lf 9002902898769591320590) (lf 12819325111) (lf 12819325111)) (lf 6241820701) (lf 9371648634557661675544)) (node (node (lf 1026919682362613892) (lf 1157560355171254308) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486430125394151096454) (lf 882790193923571734) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1892519) (lf 9371729710346070769708))) (node (node (node (lf 24740957921293) (lf 9371864826031473524794) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228243499) (lf 7453367386077380771848) (lf 4228243499) (lf 4228243499)) (node (lf 936862535504150670) (lf 9076563786369625047076) (lf 936862535504150670) (lf 936862535504150670)) (lf 16712114361)) (node (node (lf 114908697059465) (lf 9372081032898448162936) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505322663) (lf 891790796242714638) (lf 135802505322663) (lf 135802505322663)) (lf 135804250415303) (lf 3457353)) (node (node (lf 15944730714125) (lf 141300398063636) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564833) (lf 134148203397140) (lf 1564833) (lf 1564833)) (lf 8523604047) (lf 8043492070646436053020)) (node (node (lf 1384489) (lf 1157560355573907498) (lf 1384489) (lf 1384489)) (node (lf 13490512009) (lf 891803990382395414) (lf 13490512009) (lf 13490512009)) (lf 15772237994) (lf 9298086849239174463532)))) (node (node (node (node (lf 13221601413) (lf 9371783754641110941742) (lf 13221601413) (lf 13221601413)) (node (lf 11342749833) (lf 6272523563778688778248) (lf 11342749833) (lf 11342749833)) (node (lf 120410416439435) (lf 945866977925742614) (lf 120410416439435) (lf 120410416439435)) (lf 140753663295664)) (node (node (lf 112711552835717) (lf 8855365009061525962828) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288703017) (lf 1098955282677137420) (lf 3288703017) (lf 3288703017)) (node (lf 14027399313) (lf 9076680883258471776298) (lf 14027399313) (lf 14027399313)) (lf 1040479)) (node (node (lf 46732801155093) (lf 88520081457164) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107355) (lf 7748326143371455447054) (lf 12685107355) (lf 12685107355)) (lf 16711885013) (lf 3416479)) (node (node (lf 122606218076303) (lf 108862456250390) (lf 122606218076303) (lf 122606218076303)) (node (lf 5100863557) (lf 891803990382395412) (lf 5100863557) (lf 5100863557)) (lf 1827025) (lf 7896026205547059920926))) (node (node (node (lf 92918464454791) (lf 8855419035764380090414) (lf 92918464454791) (lf 92918464454791)) (node (lf 1053944578930204810) (lf 765686706262409224) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 114912724082829) (lf 7748380193164053757978) (lf 114912724082829) (lf 114912724082829)) (lf 1135041811574325428)) (node (node (lf 87420906365063) (lf 8043744299713359953998) (lf 87420906365063) (lf 87420906365063)) (node (lf 12483739828) (lf 6272631652368769122316) (lf 12483739828) (lf 12483739828)) (node (lf 64327672045637) (lf 7748542346939895201862) (lf 64327672045637) (lf 64327672045637)) (lf 3514795)) (node (node (lf 101165808427144) (lf 141296773808142) (lf 101165808427144) (lf 101165808427144)) (node (lf 16980091067) (lf 7231889366900686536718) (lf 16980091067) (lf 16980091067)) (lf 122610245001371) (lf 7896026197850478526480)) (node (node (lf 3489988645) (lf 1157536165243994138) (lf 3489988645) (lf 3489988645)) (node (lf 47834058006599) (lf 909835981346619412) (lf 47834058006599) (lf 47834058006599)) (lf 1925351) (lf 9371765736944066543656))) (node (node (node (lf 7379454317793767399556) (lf 9150512902146787754038) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390243469) (lf 7231817306008113594376) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214671) (lf 9002956948562189631514) (lf 5302214671) (lf 5302214671)) (lf 1144050110474928310)) (node (node (lf 7600842271574581174406) (lf 9372081013107238862932) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1098981675520925860) (lf 7748515293456293724172) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1098999269854716100) (lf 3522847)) (node (node (lf 102815008792731) (lf 1098966829294845966) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292335) (lf 9076707889463073259534) (lf 12819292335) (lf 12819292335)) (lf 14832853197) (lf 9371720692151699734552)) (node (node (lf 3087335463) (lf 1157533967026012198) (lf 3087335463) (lf 3087335463)) (node (lf 44535120453701) (lf 1098962979258581014) (lf 44535120453701) (lf 44535120453701)) (lf 15503794345) (lf 7600896322462261133356))) (node (node (node (lf 41783321034765) (lf 9371873833230728282170) (lf 41783321034765) (lf 41783321034765)) (node (lf 97318524510375) (lf 9002956938666584981512) (lf 97318524510375) (lf 97318524510375)) (node (lf 7583965263) (lf 7305676356389798494246) (lf 7583965263) (lf 7583965263)) (lf 8523849787)) (node (node (lf 6493974569610265067656) (lf 1157503178686709768) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639541) (lf 1107963581577723918) (lf 8120639541) (lf 8120639541)) (lf 135804653068487) (lf 3391829)) (node (node (lf 85837127663781805736230924) (lf 141300800765972) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548449) (lf 765696601867108372) (lf 1548449) (lf 1548449)) (lf 14967070927) (lf 9371765730346996776988)) (node (node (lf 26940786647049) (lf 1157559257807093828) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502109321) (lf 1107976775717404694) (lf 119310502109321) (lf 119310502109321)) (lf 8389238829) (lf 9371909854331165917228)))) (node (node (node (node (lf 11208302727) (lf 9298077843139431333934) (lf 11208302727) (lf 11208302727)) (node (lf 32438747504683) (lf 639585915353808904) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058123378647646346) (lf 1108000964973576214) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 66528305913909)) (node (node (lf 7527046280383705464964) (lf 9371900864724097204300) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703057) (lf 765688905285681164) (lf 7583703057) (lf 7583703057)) (node (lf 6107619411) (lf 7748542331546732412970) (lf 6107619411) (lf 6107619411)) (lf 1153061708849987774)) (node (node (lf 30238650343447) (lf 738678858970333196) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550758555) (lf 6272631653468280750094) (lf 12550758555) (lf 12550758555)) (lf 16711884953) (lf 1144046259834699888)) (node (node (lf 999903581619609742) (lf 115454224113686) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 125907840344261) (lf 1107976775717404692) (lf 125907840344261) (lf 125907840344261)) (lf 1810641) (lf 9371783745845017919518))) (node (node (node (lf 92918464454789) (lf 9372026949020989390894) (lf 92918464454789) (lf 92918464454789)) (node (lf 24741897609229) (lf 945830694041583624) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 7748398207562563272730) (lf 114912724033677) (lf 114912724033677)) (lf 66528440148023)) (node (node (lf 113811198713999) (lf 9371909873022863589454) (lf 113811198713999) (lf 113811198713999)) (node (lf 1482805) (lf 6272640659568023879692) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 9076743951245441122378) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3440913)) (node (node (lf 972878685320454280) (lf 747675612126429198) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12684992669) (lf 9002776797980024717326) (lf 12684992669) (lf 12684992669)) (lf 999920078253801626) (lf 9371873810140984098832)) (node (node (lf 125905692598437) (lf 1157516374705487908) (lf 125905692598437) (lf 125905692598437)) (node (lf 5772001351) (lf 945866977925742612) (lf 5772001351) (lf 5772001351)) (lf 2007269) (lf 9298239969427482083368))) (node (node (node (lf 13624254603) (lf 9372062982216054931510) (lf 13624254603) (lf 13624254603)) (node (lf 792728653582860428) (lf 9076491713382424199176) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858300559) (lf 7231871364596804927524) (lf 114912858300559) (lf 114912858300559)) (lf 13872528070710259286072)) (node (node (lf 44531361882121) (lf 9372026971011221946454) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633159703) (lf 9002956940865608237068) (lf 65424633159703) (lf 65424633159703)) (lf 65426781003847) (lf 3522857)) (node (node (lf 120409073901723) (lf 17247158292) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325167) (lf 84664140349460) (lf 17114325167) (lf 17114325167)) (lf 16980353237) (lf 9298077831044803428376)) (node (node (lf 96218610196615) (lf 1157559255793827878) (lf 96218610196615) (lf 96218610196615)) (node (lf 12101460473106039078920) (lf 882795691481792534) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16711753897) (lf 9371783753541599313964))) (node (node (node (lf 112709673787531) (lf 8855419042361449857082) (lf 112709673787531) (lf 112709673787531)) (node (lf 96218744414351) (lf 6272532573176966791180) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436448785) (lf 7453367402570055188518) (lf 5436448785) (lf 5436448785)) (lf 8456732730)) (node (node (lf 7674638256168252833928) (lf 765686712101060616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639145) (lf 765690004797308942) (lf 12416639145) (lf 12416639145)) (lf 1108004270019068102) (lf 3473761)) (node (node (lf 990895282853224602) (lf 141301337702420) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105529) (lf 945840589646282772) (lf 2105529) (lf 2105529)) (lf 17114587351) (lf 9371864809538799108124)) (node (node (lf 101716168335525) (lf 1157559257941311558) (lf 101716168335525) (lf 101716168335525)) (node (lf 7969930299079227113608) (lf 945849385739436054) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8322121772) (lf 9298239971626505338924))))) (node (node (node (node (node (lf 1597575) (lf 7896026214343152943150) (lf 1597575) (lf 1597575)) (node (lf 101716168335497) (lf 1157560357721391178) (lf 101716168335497) (lf 101716168335497)) (node (lf 6040436811) (lf 945863679390810134) (lf 6040436811) (lf 6040436811)) (lf 8456634446)) (node (node (lf 95117487743109) (lf 9372080998813587701818) (lf 95117487743109) (lf 95117487743109)) (node (lf 792729753094504590) (lf 693631310173995020) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14027448521) (lf 9076707902657212792870) (lf 14027448521) (lf 14027448521)) (lf 8389566525)) (node (node (lf 679959) (lf 1157540562082611208) (lf 679959) (lf 679959)) (node (lf 16711622837) (lf 1098956382188781582) (lf 16711622837) (lf 16711622837)) (lf 8120901705) (lf 3375481)) (node (node (lf 52228882915343) (lf 141298250317846) (lf 52228882915343) (lf 52228882915343)) (node (lf 1614019) (lf 882795691481792532) (lf 1614019) (lf 1614019)) (lf 778329) (lf 7527046288075924013086))) (node (node (node (lf 891803995215036551) (lf 9150512897748741242926) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 102816082665643) (lf 7453124191697502322696) (lf 102816082665643) (lf 102816082665643)) (node (lf 5167996997) (lf 7305649328194964455450) (lf 5167996997) (lf 5167996997)) (lf 68177573347380)) (node (node (lf 25840603766799) (lf 9150666036628746534988) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879686313) (lf 6272586616372495335436) (lf 11879686313) (lf 11879686313)) (node (lf 119860996235458) (lf 9076897056040585953322) (lf 119860996235458) (lf 119860996235458)) (lf 2105599)) (node (node (lf 5838921751) (lf 1157532865769537548) (lf 5838921751) (lf 5838921751)) (node (lf 8389107765) (lf 9002749776382260445198) (lf 8389107765) (lf 8389107765)) (lf 6107586635) (lf 7895891089861657165840)) (node (node (lf 1319071) (lf 135250735710230) (lf 1319071) (lf 1319071)) (node (lf 125907840311429) (lf 1098971775351734292) (lf 125907840311429) (lf 125907840311429)) (lf 1777825) (lf 9371873817837565493278))) (node (node (node (lf 110512261177481) (lf 9371864822732938641460) (lf 110512261177481) (lf 110512261177481)) (node (lf 3020201997) (lf 765686706262425608) (lf 3020201997) (lf 3020201997)) (node (lf 990906280989769868) (lf 7748515301152875118618) (lf 990906280989769868) (lf 990906280989769868)) (lf 69277219209270)) (node (node (lf 113810124955783) (lf 9298239990318203011150) (lf 113810124955783) (lf 113810124955783)) (node (lf 93091568025198314593222676) (lf 9076545758776975998988) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 134705007206611) (lf 3408153)) (node (node (lf 3959660571) (lf 882794047180668942) (lf 3959660571) (lf 3959660571)) (node (lf 4228309023) (lf 9076680867865308987406) (lf 4228309023) (lf 4228309023)) (lf 8389369947) (lf 7526974227183351070744)) (node (node (lf 810742502202318980) (lf 1157536165915082788) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 118211393151111) (lf 738675003700232214) (lf 118211393151111) (lf 118211393151111)) (lf 15369543845) (lf 7600842279266732589100))) (node (node (node (lf 13624369291) (lf 8043699252721969889338) (lf 13624369291) (lf 13624369291)) (node (lf 3288719403) (lf 7748398197666958622728) (lf 3288719403) (lf 3288719403)) (node (lf 122609439662223) (lf 7305676355290286866468) (lf 122609439662223) (lf 122609439662223)) (lf 16712130745)) (node (node (lf 79724190736521) (lf 9298276037806919712880) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819292327) (lf 747675606019375118) (lf 12819292327) (lf 12819292327)) (lf 65426780905495) (lf 3473729)) (node (node (lf 981886983818403978) (lf 93469293232148) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1564861) (lf 108856348950548) (lf 1564861) (lf 1564861)) (lf 6376087639) (lf 6346391615862070296604)) (node (node (lf 1035923583082487942) (lf 1157536166317735978) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027399367) (lf 1107975676205760534) (lf 14027399367) (lf 14027399367)) (lf 1117024664419893416) (lf 9298077842039919706156)))) (node (node (node (node (lf 11074084997) (lf 8043618181331607306286) (lf 11074084997) (lf 11074084997)) (node (lf 11879653541) (lf 630578715964833800) (lf 11879653541) (lf 11879653541)) (node (lf 129207314784459) (lf 945864778902454294) (lf 129207314784459) (lf 129207314784459)) (lf 925777)) (node (node (lf 112711552868493) (lf 9372081006510169096264) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719405) (lf 891789696731086860) (lf 3288719405) (lf 3288719405)) (node (lf 16174948557) (lf 7453367404769078444074) (lf 16174948557) (lf 16174948557)) (lf 1153060609204125884)) (node (node (lf 5704687637) (lf 1157503178955145228) (lf 5704687637) (lf 5704687637)) (node (lf 4228341787) (lf 6272586617472006963214) (lf 4228341787) (lf 4228341787)) (lf 16711885015) (lf 3473785)) (node (node (lf 86441664369572614550798350) (lf 93469293232150) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1613893) (lf 1107975676205760532) (lf 1613893) (lf 1613893)) (lf 106390194915959185433296928) (lf 8855220868584682405918))) (node (node (node (lf 21991843299337) (lf 8855401021365870575662) (lf 21991843299337) (lf 21991843299337)) (node (lf 102816082649227) (lf 74768267247624) (lf 102816082649227) (lf 102816082649227)) (node (lf 5167947789) (lf 6272640667264605274138) (lf 5167947789) (lf 5167947789)) (lf 1135043461982748852)) (node (node (lf 42884040736783) (lf 9372062994310682837068) (lf 42884040736783) (lf 42884040736783)) (node (lf 16174686377) (lf 9002704739286475030540) (lf 16174686377) (lf 16174686377)) (node (lf 46734814781461) (lf 7748542345840383574084) (lf 46734814781461) (lf 46734814781461)) (lf 3416479)) (node (node (lf 84628054252200188107210772) (lf 88520215658510) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107381) (lf 7453232281387094294542) (lf 12685107381) (lf 12685107381)) (lf 121510733439131) (lf 7600842263873569800208)) (node (node (lf 1351717) (lf 1157518573057687578) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 945863679390810132) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1892581) (lf 9298239963929923944478))) (node (node (node (lf 7379454313395251101828) (lf 9298077847537477845046) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915460059301) (lf 945830694041600008) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465223) (lf 7748524308352129875994) (lf 5436465223) (lf 5436465223)) (lf 1144050661371723958)) (node (node (lf 7600770206283894702214) (lf 9372081009808703979598) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443220149) (lf 7748398199865981878284) (lf 16443220149) (lf 16443220149)) (lf 9003002018649834406084) (lf 3522845)) (node (node (lf 6107160603) (lf 909805198712061966) (lf 6107160603) (lf 6107160603)) (node (lf 12819325103) (lf 9076689875064563744782) (lf 12819325103) (lf 12819325103)) (lf 8389369933) (lf 6715326495137909162008)) (node (node (lf 1026919682631049348) (lf 765703206922960934) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8486466154191170060422) (lf 891797393312530454) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577781959) (lf 9371756731943835041836))) (node (node (node (lf 42333143965709) (lf 8043708259921224646714) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154468879) (lf 7748515291257270468616) (lf 3154468879) (lf 3154468879)) (node (lf 999913480378728590) (lf 9076680879959936892964) (lf 999913480378728590) (lf 999913480378728590)) (lf 16711884985)) (node (node (lf 97316510998665) (lf 141296371245064) (lf 97316510998665) (lf 97316510998665)) (node (lf 1107989974287311014) (lf 909805195020632078) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 122609976631495) (lf 3490121)) (node (node (lf 51129237020685) (lf 108862456250388) (lf 51129237020685) (lf 51129237020685)) (node (lf 2105535) (lf 135247849242644) (lf 2105535) (lf 2105535)) (lf 6375989279) (lf 9371657643955939688476)) (node (node (lf 26940786663461) (lf 1157533969039278148) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027399365) (lf 909818389160312854) (lf 14027399365) (lf 14027399365)) (lf 8389533773) (lf 9371873825534146887724)))) (node (node (node (node (lf 13221798021) (lf 7600977388355065577518) (lf 13221798021) (lf 13221798021)) (node (lf 11879653513) (lf 7305541231908302716936) (lf 11879653513) (lf 11879653513)) (node (lf 8634058124478226456770) (lf 1098989367538040854) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 2007157)) (node (node (lf 112711552966797) (lf 9150512914241415659596) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288702993) (lf 1107962482066096140) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 7453376411968333201450) (lf 16174948497) (lf 16174948497)) (lf 1040447)) (node (node (lf 46732801187861) (lf 141296639590412) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399583387) (lf 9002704740385986658318) (lf 103916399583387) (lf 103916399583387)) (lf 14564368537) (lf 927848737299611694)) (node (node (lf 855771900802187406) (lf 141300532297750) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 5637734469) (lf 909818389160312852) (lf 5637734469) (lf 5637734469)) (lf 2105567) (lf 9371765731446508404766))) (node (node (node (lf 110510650499207) (lf 9298140893534214635566) (lf 110510650499207) (lf 110510650499207)) (node (lf 1053944579064422538) (lf 882780298318872584) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 121509793849541) (lf 9076545766473557393434) (lf 121509793849541) (lf 121509793849541)) (lf 2023543)) (node (node (lf 96216999387271) (lf 8855401038958056620110) (lf 96216999387271) (lf 96216999387271)) (node (lf 1491124) (lf 7305649320498383061004) (lf 1491124) (lf 1491124)) (node (lf 51132995510293) (lf 9076707920249398837318) (lf 51132995510293) (lf 51132995510293)) (lf 3547567)) (node (node (lf 118757994471560) (lf 1157509776159227918) (lf 118757994471560) (lf 118757994471560)) (node (lf 12685058221) (lf 7305676343195658960910) (lf 12685058221) (lf 12685058221)) (lf 120410684874907) (lf 9371765723749927010320)) (node (node (lf 3490021413) (lf 1157540563290570778) (lf 3490021413) (lf 3490021413)) (node (lf 47284235075655) (lf 945864778902454292) (lf 47284235075655) (lf 47284235075655)) (lf 1892547) (lf 9298077839840896450600))) (node (node (node (lf 9597722763) (lf 9371900852629469298742) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 7305604282303086018568) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 9076743924857162055706) (lf 6375989319) (lf 6375989319)) (lf 2039929)) (node (node (lf 7600842271574514024582) (lf 9298140915524447191126) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1499191) (lf 7748524300655548481548) (lf 1499191) (lf 1499191)) (lf 1761367) (lf 3424553)) (node (node (lf 120407194837147) (lf 1157559254183215118) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292319) (lf 9002956941965119864846) (lf 12819292319) (lf 12819292319)) (lf 16980353243) (lf 7600842268271616311320)) (node (node (lf 3624206375) (lf 909818394999078950) (lf 3624206375) (lf 3624206375)) (node (lf 48933166964805) (lf 1107970178647539734) (lf 48933166964805) (lf 48933166964805)) (lf 16711983305) (lf 8043618180232095678508))) (node (node (node (lf 41784394776589) (lf 8043744288718243676218) (lf 41784394776589) (lf 41784394776589)) (node (lf 97318524510351) (lf 9076743914961557405704) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436465169) (lf 7748398214159633039398) (lf 5436465169) (lf 5436465169)) (lf 8389353531)) (node (node (lf 7674566190327676371080) (lf 141296371138568) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639529) (lf 693632409685639182) (lf 8120639529) (lf 8120639529)) (lf 9076798002144061571270) (lf 3539285)) (node (node (lf 103914386186381) (lf 115454224113684) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105533) (lf 882790193923571732) (lf 2105533) (lf 2105533)) (lf 17114587355) (lf 8043618171436002656284)) (node (node (lf 10920724719606218145800) (lf 1157560357318737988) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490495625) (lf 882798990016725014) (lf 13490495625) (lf 13490495625)) (lf 8322416716) (lf 8855419034664868462636)))) (node (node (node (node (lf 13355786375) (lf 9371864819434403758126) (lf 13355786375) (lf 13355786375)) (node (lf 31888924573739) (lf 6051171642093026263048) (lf 31888924573739) (lf 31888924573739)) (node (lf 8634058124478159274122) (lf 1108019656671526934) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 68727329169461)) (node (node (lf 7527046286980976582794) (lf 8855401037858544992332) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702701) (lf 891789696731103244) (lf 11879702701) (lf 11879702701)) (node (lf 49483795300435) (lf 9002920928561263624234) (lf 49483795300435) (lf 49483795300435)) (lf 140754602934462)) (node (node (lf 47830836387863) (lf 1157515273583230988) (lf 47830836387863) (lf 47830836387863)) (node (lf 855787295844155546) (lf 7231862345302922264590) (lf 855787295844155546) (lf 855787295844155546)) (lf 1794139) (lf 1144052856904466556)) (node (node (lf 270367) (lf 115459526115350) (lf 270367) (lf 270367)) (node (lf 112713432342661) (lf 882798990016725012) (lf 112713432342661) (lf 112713432342661)) (lf 2105565) (lf 9298077834343338311710))) (node (node (node (lf 110510650499205) (lf 9372062977818008420398) (lf 110510650499205) (lf 110510650499205)) (node (lf 3020251173) (lf 1098953083653881864) (lf 3020251173) (lf 3020251173)) (node (lf 121509793800333) (lf 9002776804577094483994) (lf 121509793800333) (lf 121509793800333)) (lf 69826975031351)) (node (node (lf 96217938911371) (lf 8855419053356566134862) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 7231871351402665394188) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400518164) (lf 9076897078030818508882) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3457297)) (node (node (lf 1269787) (lf 1157516373229092878) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 9076563774274997141518) (lf 16980091053) (lf 16980091053)) (lf 990912328639266970) (lf 9371909838938003128336)) (node (node (lf 99517145063557) (lf 1157518573728776228) (lf 99517145063557) (lf 99517145063557)) (node (lf 118211393167559) (lf 1098989367538040852) (lf 118211393167559) (lf 118211393167559)) (lf 1876165) (lf 9372026945722454507560))) (node (node (node (lf 10403045515) (lf 9372080996614564446262) (lf 10403045515) (lf 10403045515)) (node (lf 846773498580123788) (lf 6272640657369000624136) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912858267791) (lf 7305658340891777351716) (lf 114912858267791) (lf 114912858267791)) (lf 13872528070710125068344)) (node (node (lf 82208726765350394861289480) (lf 9372081014206750490710) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11437260579666835849238) (lf 9076743917160580661260) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 47834326425623) (lf 3391789)) (node (node (lf 120409073868939) (lf 88521021014036) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325151) (lf 90162369576980) (lf 17114325151) (lf 17114325151)) (lf 14832803997) (lf 9371864807339775852568)) (node (node (lf 100616656707719) (lf 1157560355305472038) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455614661) (lf 891802890870751254) (lf 114912455614661) (lf 114912455614661)) (lf 1117024664420122824) (lf 7600977387255553949740))) (node (node (node (lf 95118293049483) (lf 9298140900131284402234) (lf 95118293049483) (lf 95118293049483)) (node (lf 105015105904783) (lf 7305550241306580729868) (lf 105015105904783) (lf 105015105904783)) (node (lf 7583965257) (lf 7748515307749944885286) (lf 7583965257) (lf 7583965257)) (lf 8322236474)) (node (node (lf 188437) (lf 1157518571849728008) (lf 188437) (lf 188437)) (node (lf 12416639129) (lf 882783596853772302) (lf 12416639129) (lf 12416639129)) (lf 1108007568621101254) (lf 3490145)) (node (node (lf 8117414157133615939724) (lf 141303619682324) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1450145) (lf 1098962979258581012) (lf 1450145) (lf 1450145)) (lf 14967038111) (lf 9371927859933582409756)) (node (node (lf 92919941079177) (lf 1157560357452955718) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 1098971775351734294) (lf 1663051) (lf 1663051)) (lf 8523751503) (lf 9372026947921477763116))))))
set_option maxRecDepth 524288 in
private def p30698 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ed242cc021001521464f586a707020dbc14289dd04d6207a426c6ab0d4e22bc35488b106fa0ddc30b861b05aa211a421c6cd0e2a1b1a3e8c81f0156226a3dac13d0ebd1dd601080fa8eb70e041bb875b03820034131475b8b520e0c1c0837700161cdc0dc804f00f603e4030825e8e6f0e041bb826300b6096a36ec6ad0d56272c10a85e88d7717242e6890b11f60b7447c45e98bd216bc2f3454b8cbe0f7438787050dd9061e35686a90d4e217c42d87d10d4e1ab442d86a910be061c6bb418b8d5a1aac0e181b90bd1061e35386ab10ba35843ad82f90346152c42685070d5a216c23f8859030e01ac04b808f0eea1cdc14e8d710d761af435f86af0d621acc36686c90dce1bf40c58130830f216435386ab10ba1aa442f81870c36210c6b0875b05f21ab442d854b109a141c23f85a90b3e0e041bb844b04c60e3c0d781b907ba1ed4378829b03f21adc36e41878d4e1aac42e8d610eb60be4356885b0a962134283847f0d52217c35085a90b3e197c2f7870f10a21acc376885907ba061c1c7844a90b31a9c6b0875b0a962134014802d1ad21cda42bc2150395061e03586a70d5a216c355885d0a962134283847f0d420be432f870b0d62061c0d186bd0eea022c39b829d01c9061e03586a70d5a216c355885d0a96213428386a910be061c2f78737011e21423e8c5f10fa100e601c8d268f2f1aac35485c30c59152e35386ad10b61aa442f8d770d4e1ab442d854b0f6a35ac01486a910be16941be85f10fa235a439b802b1b011c661cd84d48a9735ac01486a70d562174356885b0d52217c38c85a90b4a167c1be85f11afa1f446b487370a96110422583fd00ba01ac04a80970eea1e5c0c3861b108634a469947978d4e1aac42e87190a0621641e2800a830f1aa4353885f065a1544356885b09060a740d286ab10ba1a841c1865f0e121c2c35786b10d9a1af437d817301c2163c09f8187014a352c3cb454b8d4e1ab442d86a910be17c43e88d7d1ad600a4355885d0d4216942cf838306fa0ddc1c7839b10ae1864282854b0cbe1c2435786f5097e04f43ad81131ad9062e35486a710be1a842cb838306de1544196858f02e60d940c5813f03321e5a6b5c6a70d562174356885b0d52217c2d485a50b3e0e0c1be85f10bde1f444288d7d1af635e4225806b011e025c39b8775034a0a742a8832d1ae21aec35786cd02e605d46b58d749afb1a9c355885d0b4a0df417c8d7d1b03349c3ad40838106002a6bdc6a70d56217442b86a910be18646bd89091aff16f43164d7b8d4e1aac42e88570a0a1aa442f86190d42197c38586b10d7a1ab442d85ef10a217c43e885a90b3e35ec6b883f7089535c6035808f0e6e06946b84d7d85ee0be43da80490eb535ee14d829d0f6a011c39b4d798d4e1ab442d86a910be0e6c6bbc5ef10a135d609f86a70d562174356885b0d52217c35085a90b4a167c1c1837709aa05f430b87750cbe05b438585f10bde1ac43e888510d7a112c04787371ae70a746b8c48301c935be2958a009adb1dd404b81809ad7142409c875a9ad316a41c18381011e03f2698c6190a0a152c32f84bd1a621c226b3c5d50b7535962e985ba9ac7154419681729ac316941c1837d0271357e18e82b49abb01940054d5b8b8a338a6acc05f02d1355e02c800a9aab10a42024d5380be002a6a8c2c1036d34ce15381b904310bce28186a505e60d1431e83650cba34cc3724d4f87120f42493c48d124d35362cb84709a970dbc2cb819a82b305640054d4980b202726a3c1a906660d341c24d45853e097a493c39b07f90f861c384870aea35041f085ad0812144c1d84925924a249c1c24d438736156c2214d418aa615541d84d3f881211aa1f0c48707c216b269ec5cd03d50ebe1c383ae9a4b349432743e187c211aa69dc3890786002a69cc5ed0b7534de02c80989a6b1adc3814d338d621c2a698c7150de91bfe35a86ff0b1d27064e189c1070934be2df83ae923b0a9c19b81b9123e24741c24d2d8356349c2d283849a570cdc1538384826b06ac09a49cf939e27441c24d29804a002a4b4c96712d20e12693c1ab0275065e0d38351032d34962db85d10b9e348e013800a9a430e2c2f5841e87930e241e44d1f870e0f8c1e44d1d80b6094404c4d1b8d5a1aa435388cf0c02231a68cc6a90f96207268bc26b04e2251268ac6ad0d521a9c420883d0bde207a689c38106ee005c00a82629a2316a41c18381011e03e2687c2690449260e080898299f7015c67d4d0d801e072a685c453080d342635686ab0bbe0f4c1dc4d0780223362682c38b002a10e41d84d0387c6177a680c26b044133fe13881d899fb11444ff4cfb802a002a67cc11512fd33de215840499eb16bc35686ab0b5216942e583fd0bd133ce2d2859f002e1352678c4c90c5933be073801b00ae034241fc63f107d233631e88cc99c71aac35482d10c5d1f2e35686a919c61f2a676c0570046002a675c427080933a635586a709e61932673c1ed03a9339616b81d899c71ab435485f30bea20ea3e5c7cb0bde1f22670c2dd03ad337e16a82b699bb091c215816d00f1336e02b8cd98036002a66bc05700153356213839899a708fc0db4cd19186180445f4ccf89f21932666c5f30bea2382665c26b132133261358224998f09ac0ec4cc588a2101a661c2eb0ba2193a660c26b13b5) (ReplayFast.packedGroup 6 0x1ab447482f90a12068c35086c90dae1c2c09886b503ee19740e886371b251ad600280010d5a1a9c2cb838306de34ec01188c911ea067405487b0864f1a9c35687410f7e0a646b0876300561aac47482f90a12068c03586a10036007c00e832701ca1af435886c90e161c5409843278d4e1ab42d4859708ee11c446442c78d4e1ab43a0800500021aac4748d610ec60be428481a30d420b1c193847d08ee120401c88c9111a34ec38c87bf005604cc47b86cb003a1ad238cc0010d5a1a9c0028d3b0d5223ac35588e90b4a00ec49385d911a61864316897e858f1a9c35586ad11d235843b182f90a12068c350829105320a5c41e87bf0ffe0774163813311ee1b2c00f86b58d6a257438887159b2618dc32e43278d4e1ab43a0800500021aac4748d610ec60be4284806b0d5223ac2d2859f07020df46ca8029005a00ac44687bf1b2e0864163809d064e185c30c871911a50c9e6ad897e858f00a41be83810d4e1ab401587bf1b2e08640d786ab11d20be428486a911d61a841938d331092186c38a82c69b2f1ab4353859707060dbc01081dd1262067441e80a70f610c9e35486a70d5a23ac2cf838306fa0ddc1968327064a1e04424888502fa34cc0aa802103ba1ec449880a7107936560d1813301ca1b2438686bc9b271ab435385a50b2e0df41b784ff05de237409081869b2314ac4714d8f8d5a1a9c2d4838307020f1c00f83c5119203ec4468741005a02a447a4d8d8b2e0f1c2384d8b8b82177a6c4c6a70d5a16a41c0838301f61d042d2859708ee120423e88c9111a00e4235843907f9361e0a2853d11c536162d2838306fa003409e4d8389be23726c0c9d504d6278a6bec9e104d6274a6bdc90907b227d242cc06310b105d619681749af30bd432f4d7793ba26941be836f05de283416e81869aeb163c07086fd0d661afa6b8c5a50b2e0e0c1be836f1a4e006c0ce4d6d8da2063a6b5c069001535a6099884302e933e602c8d4a9217222c13948ef80f6002a3afc5c50c5d09ce35686a90d4e09cc3af88ea8efb0e041bb826304e61df2457c05d001522ae07e8740913b1ab435486a711d609cc445c7370015211e2e281cc903f27dc2138a068fd31aac35486a711da18f446f47b9851611c43dc47d1816e02e43dcc8410c06233a3bec6a90d4e1ab4475838106ee098c3afc5f3100509ce35686a704e51cee1c0837d06ee0dbc00e8d2c8e371ab435585e884e717bc2fa87fe84531ab435585a90b4a0e041be821907fa17342ef40398072211c30b8d2900d609cc35586a7115e1ab445586a10b52165c1c0837d045235843af81a30a12197c38586b10d7a1c6c3ba873b053a120c07280e10052029410c802503ba11c43e8471b908e16f435686ab06fa0dbc2f085cd0b920bbc1bb8273108e1aac35486ad0d4e22ac3dc829b115e185c01c86a11ac21d7c284865f0e161ac437281a3070222c42f887e904b6167c1c181870576089c18e881f02fa0d143be832d06c908a613986a70d5a22ac35488b10be21fa439b82290e36002a01cc2730d4e1ab445586a9116217c43f4873704521c6c35588af05ee1ee401c800a90db186c67c484784e61a9c35688ab0d5222c42f887e906ee0e0412d86ab115e1a842cf838306fa358416a875f108e0ae428482f9063a21b40be81110ef91dd62d4838307020df401a8775043121b630d8327058a1c5632f86e10e2a1c2201cc6ab0d4e22bc2d2837d05f200e43af485b87ee0eb2426c6ad0d56173410585e08457018466c422984e61a9c35488b10d5a22ac1c08377113a08a413986ab0d4e22bc35488b10d5a22ac35085a507060df4035800d109a23bc09e85f10ebe1fa428482f9010e197c39d8713053a120c07286b70d8508a635386a911621ab44558d2912161aac35388af07060df401485a51a5204f43af82f90a12068c1c0827310b61ee410c85cd0d5222c435688ab053a00b444585d90be21fa4048877d065a08a442387b50c3604444bf422986ee0e04139825b0d4e1c6c35588af0d420df416a86170cbe16ec385822904561ac440f886d0dca0d0c1b24d29870209cc35386a911621ab44558377113b098c44e485b80521a9c2d485a507060e041be8d2901fa216a694c6a700521aa445886ad115616941c1837d027a1d7c015890b8e76021c44e48f1801a002a139c6a70d5222c435688ab113a356c1394851861a088a139c6a70d5222c4342827304a20bcc42847b58d561aa431746d98e12197a161c5a907060e0402380fc84e70b0c35386a911621a1435686ab0d4e22bc3dc82f70bd20bcc0d786a70d5222c41bb859f070606043be832d034216941be86d90e7609cc01487b484e71ab435388ab09060a6c350838106de07e436b86b10d7a1b940718365014a09cc1458d148db31ab435388ab05361aac45786a10b520e0c1c080fd005201140fc875f0db21424359870f0cbd0b0e35382c3108e1aa445886ad115606e444ec5f10fd10bce2e086ad0d56173410085e085871aac35482bd0b8218bc35386a911621aac45782f5064e186c15e85c1035e1a8416186e10d5e1c2432f85050a0e22744458cf3039a175435586a7115e1aa4458861b11e20c9c2e086ad115616a41c183810bc2177c0f6821504020f4c07e89dd0e7607540eb829d072a0bcc4fa83bb07c627f242ecd5b04b1216e39d87b58056)) (q (ReplayFast.packedGroup 6 0xa5c4908249121e086c05a4431807616a42cf8063088d0b1e031800a82eb1ab4353812f0d5e064446986cd02ea0b1c35386ad07060df42d2813d0ec6044442485a9070200ec07e8741111a1c6c21881b900da1ffa0bac6a70d5a16a41c08383007603f43a086a911d615440d0859f02ea01bc694844b0736223423bc6a70d5a16a41c08383007603f43a085a506fa04f447b802d0ec5064635386ad0b520e041c1803b01fa1d0437a86cd0d5223ac2a881a10d5623a42cf86190a0a0d140ba84bf00de0e3c0c843458d5a1a9c2d2838306fa044c1a244318d4e1ab42d48381070600ec07e87410b4a0df4479802d068b04f43b142c78d4e1ab42d48381070600ec07e8741025e1abc37986cd0d5223ac19685510342167c2cb82c7071e0e6c01c806f08fa05cc218813f07fe14f46c842c78d4e1ab42d48381070600ec07e87410b3e245c0378191889634a2097c6a90d4e1ab447581a100761aac47486a10b5216942cf838307021b1c3848191109235843b1850905f204c40978029022603f44698741005600b43df888d068a06e43ff8477058e135223bc39b0bea00e21a2c6a106fa0ddc16a82c78c2e197a0c8c6a70d561ab447486c703220a3e6b0876283230bd40d08509022204ba01dc6a90d4e1ab447586ab11d201ac6b087630346142417c819110920b1c1a2859f07060ddc0be86a70d5a0a3c01d871d1aad0b1e35686a71ac21d8c16387b103222124147803b0e3a167c1c183770016015c02c847702fa1e0223bc11112c2061449844578d561a9c661419183220df41bb82f305aa06442e682f30d561ab435485bd0c5a21342ef845707361a9c356828f00761c742d4859f07060e041bb800b19f6016c02c80fb02fa096c051445783220bcc147803b0d4e1ab438e85a90b3e002c02e889d088200e2192c1a31ad10b7e35586a70c9d0a6635586a919e10a3e35386ab0d5a23a46b087630026005414c861705f2142435084770cbe1c2c35886e50e0e1ae437185bd0f6a0b1c3d8819103a20a3c0c3811d068e0b7a14cc6a90d4e1ab447586ab11d216942cf837d06ee0a62163c2c700761a9c356871d001600540098d610ec61aa447586ab11d216942cf837d06ee0a6422b86170d4e1aac35688e91ac21d8c17c85090d42165c1c1836f08ee197c384870b0d5e1ac436686e5051e0aec0cc86a70d5a35843b181a300d61aa4475813f02aa358c3c0428f83221a9c35586ad11d235843b182f903461aa447586a10566076c442883d064a0d0c1b28291051e1d0404387fe88ef005400686ad0d5616a42d2871b07fa172c2de85e088af1aac35485bd0c5d0d8e6bd89fc8693134431843458f0215440888175108604ba163c38300ae33e20c8c03b0d5a1a9c38e82c70322002a195c27300710b1e35386ad1ac21d8c35488eb0d5623a42d485a50b3e0e041be83770026003400a82190e360ff42e585e10b7a0a6626a82d511a621b442441918d521a9c35688eb0b3e165c1bb836f00b6016402e831f0a7a221433b88e2817316fc2ef40b58d5a1a9c1c0836f014a09a4141883c80771a9c356871d000a00ec06f8023004202dc05c883d119202d44cb898b199611444cd85eb0466023c20d40b58d4e1ab401d8d610ec6037c05a87b1017223242b780b7107a0d240118021014a1aac47482f90a12068c03586a911d61a842cf838306ee364c08e8637030e197438387090d721abc36886cd031e04fc0be87810aa2050c0ba888502220acc42440df8d561ab42d48383070203ec01b80350bd100ee35386ad07020dbc3a0829901be00a400d801f003a00ec446848103220a2c41e41918d4e1ab42cb836f070606743d886ab11d235843b182f90a12068c03586a10522029c07289350d7a364c35886370e16197206fc2990d4e1ab43a08d610ec60c9c06f888d005a064447a89030d5a1a9c2d4859708e2116446441918d5a1aac1c0837d004223e410c8d930b8217242ef40df85320b1c35386ad0e821aac4748d610ec60be428481a30d5223ac350859f07060df41bb8457014a008406f88c908ee0d1441e80c50f6215bc0c88363052e1ffc69988490c36044432f87810e0e05f435c813f1ad9064635386ab0d5a23a46b0876305f214240d1806b0d420df41b780e10d7a0cac358834703210d1635386ab0d5a23a46b0876305f214240d1806b0d420df41b7829101c21af419586b1068a064638581870cba18dc17740df88ae008405282990d4e1ab46b087630e820c9c16386ab11d20be428481a300d61aa447586a10b4a031c06487b1107a0d24148832b01c2037c2c4847d025a00e40c889270da2234c35c86190e0e197a195c6a70d561ab447482f90a12068c35488eb0d420df435e86bf0d621acc38586e70cbe0d9430d832b109234cc3ff44578d4e1ab46b087630e820a6419385a50b520ff46c48d4d05321a9c35687410d5623a46b087630a12068c03586a911d61a844648719107a02ac148894b01c2115c22886bf12a21acc21c86fd0072153c2c7471987020dbc38ac1dd05150c9e00280010d5a1a9c355859707060e041be836f004600940ce82190f62172c2e08d8f0bbe237469d811f119202a449a42998d4e1ab43a08005000235843b181a300d61efc0158299064e1c6c38a86b10d7a039406f8477014a232469d8d888e2b0a6401586a70d56) (ReplayFast.packedGroup 6 0x1a841df84a1119e239423a85690b1e15242a28783012622c22c4c56f0d521a9c35588ed0c2e0e0c1be85a5027a1d9417c86a10a12197c385870d0df6068c2de871f006e167c1bb8589025e0f8c2ea83bf119e11d431684d109422394005856900b2163c0be85490f0517562c4812f0d4e1aa438f85a90b2e0b14005805d00ae11ba2c4c56f0d521a9c35585a50b7a1c7c2d483fd19c618b41cd890b1161161e35586a70b9219322b7c6ab06fa16f435683810bd2177c2e68ce3043115ae27f81208acf180c4204551885e112c458407b801601ec03e854f897e200a2a5c3830b4a0df409c87648a0b11fc283854a897f1aa43538037090317cc458447d80ba016429e44779aae05f2218c65102410f46090885e868b16f414bc5c90b7505ae2d4859708dd04be097816b07120cac1a285c30d561aa414b862c873f0e2400883e507590d162d483278b3e112a14cc5c30531048635486a70fd2048446f42c58712172c1e841738d5a1aac193412f82e605ac1c4812f058a002a193c5cb0bc10b160e087b4824304844d44297874a002a0a8c3a50895052e0a5877f0ef605443b7414b82961e740a2888082e70e041bb85c504c505ae1c0837702d6018442e81728523180c43a42498d6e1b520b9c16b00c605ca0b5c28f07020dbc0b5817300d20cac20682890323167c1bb838302fe00dc35486a703221e0c2f8877083230e0c2d4838101f200dc35486a7032217c43a18841119e01b4055890e832300dc35387ef0c061f320b9c5a90b3e09220b5c38106ee356c131414b8296050c3d6412f87020ddc13140bb8622088a01dc6a90d4e210441c8677102900de35686a70b3e0e0c1bb803b006e06043c0403780761a9c35685a907060e041be837706de00dc05d80fd1a5a1d043b18297007201bc479812d122502ee05d803b0b52167c14881a10d521a9c35688eb0aa20cb4014812f11a605ac0c8817300761c742d4838307020ddc03780730e821ffc07c801b04be098c030800f00150a5e2cf80bb007616a42234291888e34a20c8c1910d4e1ab4354868511d5064636686af0e121a9c3568d610ec61aac474850905f21a8432f4175936a10ac48d416b8d5a1a9c2d2859707060df41b7813f03321ec40a288e3052e05d2097c0bb0d4e1ab42cf859707060dbc097813f0332361c3d8412f8d4e1aac35688e90d5223ac19685510b4a0e0c1be816a81771aa435386ad11d60cb42a886ab11d216941c1837d068a04fc09780290176234c0b5c1750a0a068417c81130266210c0b840bb825e0d1435686a70176238c29b8067006e16942cf84d10d5a1a9c38e85a50b2e0e0c1be836f0022002c00d801f033a13e43d888dd023e05d2097c6ad0d4e05ac09788d282d71a9c35586ad11d20e041b7837706fa34b43b182f90a121aa447586a10c32064435786d8825f1a9c356838106de0ddc1be80371a5a1d8c2d48383007603f43a083450176238c29b80670e3a16942cb812f001605ac148802b0f7e0c9c2ea84f9073e237408f87b085231a9c35685a907020e0c01d80fd0e82169447986b500de249c694416b8d4e1ab41c0836f06ee0df469687630b520e0c01d80fd0e8216942cb888d0e3600b4193890709f2360c481412f8d4e1ab41c0836f06ee0df401b8d2d0ec616a41c1803b01fa1d041a280bb11c614dc06e888d005a041c48340dd8b4a167c1d084d081770d1403386a90d4e1ab4475832d02d61c7435588e90d4216942cb838307020df41bb836f0a3e03742c385890ad215ac2b388c90f6223740ce80a50176032c06384630e8220f427c84ff052218dc0b3800b094e04bc696876305f2172432e864f0e120acc35788490dc2186c08882c4825f068435386ab0d5a23a435085a50b3e0e0c1be80290022038c09c84d50d7a1d8c30b86b105f21c2c32d40dd8a3e0d14033816b02ce147c1a28067027e00dc0b5803b0d5a1a9c38e85a50b2e0e0c1be836f02c6067409c80dd0ec60444089884911a60acc0c3812111ba04bc35586a70b5216942cf85970b6a193c27f8463004610641e6800b0742112a1cfc59706de0e0c0ce86ad0d561a9c2d28d71004600843b184f90c9a364a097c59706de0e0c1a2806702d6058c0ce803b0d5a1a9c38e85a90b3e107420f844b018e04bc00540dd80761ab435385a507060df409c89130ec61a9c35586ad11d20be428486a911d60cb42a881a100761a842d48383070205c436686af0d8e1be4099858f0052037445543458d4e1ab42d2838306fa05d401b86a70d5a0dbc2cb8383033204643d842978d4e1ab41b78597006e0e0c0cc87b10b3e047c46e84a10a7504be35686a700220e7c1d2888d11a60d1423b40b586ee0e0412c832a806f00ec48b86a70d5a00ec1bb8381006e098c3ff8247130d00de05a812f0d5e1bd435486a70d5a23ac2a8803b0d5623a42d485a50b3e0e0c1be803708960e3c1cd88d30c32141425f811302eb04e43b1403782ea02d401c800f0076245c01d86ad0d4e1c742d4838307020ddc03780730e821ffc07c803704be0184005428f8b52167c1c0837700ca019c139c25f0493111c19540b58d4e1ab44ae871b016a2124088828e816b05d400781af025e1abc36f86a70d5a00ec38e81b903fe1ffc05a801b04e634a4218800a816b1aa435386ad11d60cb401d85a907060e0407c874100da))) (q (q (ReplayFast.packedGroup 6 0xe0c1be85a5027a1d9402085a90b3e0ff426a888f11aa00b408988f68103010435486a70b52169400a801307fa05bc1b1888e80ff010c35486a70e3e01fc00580930122153a03fc6a70d5200dc03f80810902200a070c6a90d4e1c7c1c1859f06ee11da06ec0410d521a9c1be83770f06044c08888d510960e6c16a81b9014501ee1c1859f06ee05fc147800a808f010435486a70706167c1be837703020b543c181111095011607081e107ee011435386a9008e1d0c0d2802900f61c0436080e301ca01ac35486a70b52167c095855113dd01ee35386a901c2078401486ab11da1b6c05a81d104161f0417b81f6808f038402186a90d4e1c7c1c185a9070200fc03d80f8808b00a402086a90d4e1aac4768037070616a42d2859f070216342c5848308f61d0c45880f9008e0114047808d00d61f043b288030f060bdc1948325022603720f0c0370d521a9c14d829d0f82011c3a1412b8d521a9c2d4859708b204aa0c4c0410d521a9c2d2859f071e12ec06e40b58b52165c1c0836f016905be02086a90d4e1aac47685a50b3e0df41bb82d509aa04c6425861d11a9038635386a91ac21d9444780290d5a1aac2f4821501c21aa435386ab11da0be402080370d4216942cf837d06ee0b5442581310a0a25fc1c7811501b9038635386a91ac21d942cb836f070606743d9888f0052010436e898701c224e2098c6a90d4e165c1b78383033a1ecc160895d126203860c480e0825f24e402186a90d4e1c7c005888b1006091c11f890f00b62512095c471119d03860cf86a90d4e1aac4768507006e11fc02086a10b4a167c2cb82f9023e237c27f86370cba1c2c38787110e1a1c1438086fb0dda1b2c2c783dd026612e41c780dd89aa2352021c59706de010c00e801f0b520e0405ac471051602b2021c6a90d4e010c44783830b5216942cb838106fa0dbc07d8743016a009409d819d0eca1ecc01688f5014e0a2c42040b58b520e0402186ad0d56165c1b785e908e21c54056c6a90d4e233c2b38036808702d435486a7119e000400286a90d4e00dc35585a50b2e0e041b7860310820a2c39d81e1003a00943b2885f1a4a15aa020c6a90d4e1aac47680370d42185c0208d610eca068c17c85090cbe1c2c38686bd008601ac05680df0e860a7424180e5005a00ac44787c1016a233c38c8566816b16a42cb83c308e102b6021806b0d521a9c35588ed0c2e01046b0876505f21a84284865f0e161c3435e81a3006e029402487d10e85012614e848301c1010e35486a70d5623b430b80411ac21d9417c86a10a12197c385870d0d7a068c01b83830b4a167c1be837703021e0c0218743053a120c02480ad014a008c01080e101c601b4037802d0056200c458888f0f8234cc4938630815b1a9c354804100861d0c6b08765015a02d406d8931025a24d205ac913025a245a056c6a70d5201040218743009200dc24183770b3e0e0c0c087830d5623b430b8d610eca0be435085090cbe1c4438086cb0e161c3437d81a30b2e0dbc47a88f311ee04c40b7858f033a06243d94049806e0a7435086a90d4e1aac4768617008235843b282f90a12197c385870d09061af40d183830b52165c1c0836f0052007c00e801b01c60674238828b0f66233c056884080870e0c2d4838101fa006c07c40418b7a185c35486a70d5623b435686a1070616942cf859706fa0ddc1b780dd109a010402183ed016a06043c180490eca0be4284865f0e161c3435e812b058617842e484ff05de0f42095c1a1005200dc35486a707020ddc3a1804b053a120c10a812e80931aa435383770b3e0e0c05a81810f06068406e804307ee010401485bd0d5623b438f85a90702011402487430f8218b417b800b025601b403788031162350c0348ce304b104ae01b8483053a16a42cf838106ee039436087010db607e40d7826308960caa05ac0dd008601042de884d00521aa435386ab11da1c7c01b838106de01ac05a8765008a01243a187c1034a0a7424182f701ca1b04005870100b6015c36d828303ee345c42040b580d6037401486170d521a9c35588ed006e1a840d182f90a12197c385870d0d7a02d46b98742816b1aa435386ab11da142417c80dd0052068c30b86a10cbe1c4438086cb0262010c1f685bd0d5a0e0c2d2859706de039c023819d0bc21ecc2e4811f09fe237a021c0410b7a037442686a90d4e1aac01b86ad0b52165c1c0836f0bbe172c0218d61009a039c3dc40438d521a9c2a580dd0d5a1aac2f482150d521a9c44780410052185c476871f006e1a841c185a90b3e0e0409582f9009a141407c838f0016018403184430169010606e80290b7a185c35486a70d5623b438f80370d5a1a841c1859f06ee00343da81810f060684021888f0bd211fc2838041007a1d943a182f9053a197c385870d0d7a0394036875b1005010e35486a706ee167c1c1800d03021e0c0d0800f0052185c35588ed006e1a841c08043007e1d943a182f90a120a74241865f0e161c3435e812f81ca01b4131880281bb15bc2d485a50b1203741fe83a10f2d03762c4856f0d521a9c35588ed0c2e0e0c1be85a5027a1d9417c86a10a12197c385870d0dca1bec0d185bd006e0e04097817300261ed410c84570c5a037423a812110be0acc0ed888710820a4c1a1836506460c843c18091100511d601b86a90d4e) (ReplayFast.packedGroup 6 0xe04098837704be015400183830b3e0df41b7814300c6019c4a28289135e05fc0b981910d2627b42e885cf139e278c22c813282e7018c00185b70b5e16a42cb840d08e20f041d6414387020ddc12f89230b6e16bc2d4859f0b2e279c223842b075a050c0b783c108d105be01c86ad0d5204f444a414388a202e44f1413d8bfe1f7c2f8889882630e041be837706de015c14485cd0b92273c09889ec82771a4c4f641338706352c1bb836f1a2e1e343b9831f0286203202ac9e10d4e16a42cb838106fa0ddc1b785cb0b9a172414289e3139e27b409889230266279c031894508e2345c22c805482671ab42d4859f0b2e0ffc228842908d2110c44a80390c02205a098c6a70b52165c02e805713ce11bc4a28d1708aa0156349882a80a701540008052825f0aa407c412b901220fc4184121871a05a4254857f0339044e24b82b101f504462428d3e81cb12342aa85ac816b125407c409183520602046c2271a8901ee154825e808f00442df885a805b0bfc01640458b22165422340438a1a15ec24385ac8083017420c402d8a2204e2015c6a70d52152c01680430056006c048806101ca010435486a70e3e25fc005800f02dd00b607280410d521a9c1c185a50b3e0ddc26a808d03020112015c6a70d5216a41c08383011a03f43a181a501ca1aac47686a10b4a0df409d876505f2142403d870d0e161b2432f802b111e00b44808189026500ae35386a907060df42d2813b0eca01ec38686c90b520e0404680fd0e86039435588ed0a120be40d286ad07fa172c05a87c10bc200ac2e08047026502d635386a90b520e0c04680e506fa169409d876507fa010c01186ab11da1a8428482f900f61c34385865f0122018438f8111016a002a088c0230b520e041c180fd00c2165c1be837706de086413e80cd03320c74071c263046102d602086a90d4e1aac47681bf19e604c203dc6a70d5216a41c08383011a03f43a180e5006e120c14e81a5008602942d2859f0d7a038c024802d0056223c3e0844b07fa22c419580230efa06ec03d409181ca010c35686ab0d521a9c2d485a507020df41b780910036008c01083fd111e17a410c82850b8221042ef8d7d1b0217241ec82ef0d76217a048c1110256010c02b8120811b04ac02180570d521a9c38f8cd90d521a9c02085a501ca167c26a88d50256010c02b871f070616a41be813d0eca02343c18113001625b447b802307fa25c41ec888e811b010435386a90b4a03942cf84d511aa1aac476812f0c3a212c05a812b0086015c035871f0b52002c01183fd111e062c04888030e86023425f412f8d4e1aa41c1837d0b4a04f43b28041121225fc09689a48257039400680130169048635486a70e3e002a088c38106ee044412f832a822316a419380e580860444072805700c2018c08fc5a90b3e0e041bb82728223010435486a70d5623b41c185a90b4a167c1c0837d06ee004400a8017030203f416a813d0f061d0c4258765022225fc47b861d005a23541d0888e81cb1aa4353871f00161a9c354838306fa010c2d2801b02761d9401085bf0d5a1aac1b780e505ae0bbc2e485e103da047c0eb898b025a23ea08fc1d712c5039635386a907060df402185a5003604ec3b280b90d56217c21886ab0d4e16942cb84ff0b92193a06cc27d046d011646a81130f05010e022804301731ab435585cb00ff0f8c05c4043808201fc4ab804302dd01fe02283830b4a0df403f83ed02760362070c05b0015036635486a70eca1a9c35485a907020e0c022807f07da03ec3a1859706fa0dbc0ce87b3014e02a442088cf077e237c2c3811f024223e442f802b05de076c3e040b580821aa435383830b4a167c1be837705aa04f40b784d510961d944bf811511a901fe03f80370d521a9c447847f0d5623b4283804507660f6c37787010e22010c02086ad0d420df41bb85cb0bbe16fc16a816f1af2212a03fc6a90d4e223c1c185a90b4a0e041be802901f61d0c016813b0ec901ee03586a90d4e1c7c2d4859f00f6112c3c1806f1161010e02286a90d4e1aac35683830b520e04021874301f60fb42e58d8a8087011403f83ed00fe003c06c8043042a013a056c5cf19d101fe022804300821aa4353871f0b4a167c2cb807f00d6004c048888f015a25fc1f184d512da2354256897d001611f425340ad8d521a9c0358091111e0e0c1be85a5027a1d9402280430082167c0708783022623541f184d481231a9c354838306fa169409e876500821aac4768037005a0394484818911ed01fe35386a907060df42d2813d0eca06bc02280410b3e0ddc0c0812b0f06044c08888d5109613542e3807f00da200c0dc817280ff0e3c35486a70d5623b401b837d06de23cc072802b111e1f041cd891d06550116048838106de1a9c35485a90706011407d87430b2e11c40568289119e01fc021871f001601940cd87b3015204ba048c2f3016901fe03f86a70d5216a41c08383008a03ec3a185a50b3e0df41bb813d03021d943c18091002e011c095c91311ee036c49840dd88a2252a040c43900ba026a03fc6a90d4e01fc3c1806b0b520e041c1804501f61d0c35588ed006e16941be813d0eca0204048838f01ca223c0fc802b0f820374498812b12e107e602288f50256240a072c50909060a740d2802d01ca0f740f0c6c30dd61bc2048c6a70d52)) (q (ReplayFast.packedGroup 6 0x22da01dc03b0d561a9c2d485a50b2e0e041be836f050a172c23484ff05de0d8c094812b82560e8431d8639100d0e8635386ab0256061c31e883282530df41b782ef0b2e169427f86a90d4e33f44d48805105620a441086730252030c411815d0f190d8e2cb85a509fe1a9c1948d8104d60964349898b09ce22f21a1c44d080d0ca613589de8523015406b815d01850a3e2db82738b4a165c117c4ff095105fe46b867511b1050e33c86770055030e1be836f017d030600981ca8077167c2cb838106ee0dbc18f853d0182050c4f389af0a56030c2e985cf050a00ec4f640c393ce1aa435385a90b2e278c23484510186230c33a88c08287167c2cb853d044a0ddc1b7831f07020c442e685c9050a26ec01dc6930075030606089e7135e14ac08fc259080d03062cf85970a7a0ddc1b7831f0b52030412c80c30b9611a2061c6a90d4e21bc43a867310e50306188826b0b9a26b205fc2ef057502ae354803910d619cc4334055870202fc052836f01560a2406180550d5a16a42cf80c100b2019c495816b04de047c2238d1504820c8208fc0ab01820e0402c827281830e0405f80a506de02ac14480550d5a1aa42d4859706ee0c7c1478291018211c420684150ba60cac08f826f02fe02fc05580550b2e16a4052828f0522030423885d307020dbc144840d082a0ddc18f832b023e09bc0a140c186ee0174052838106de0c7c14486ad0d520ca4208826f045e00ec19080c110190ca61c180a5070216a407c836f1a960a2435686a9065609bc1908323064f20942f88828864717fc39880a90f1d0c863e485ff0f8d0a461bb80ab06de0c7c1c080bf014a0a24061805502d60a42147c0bf014a02ac1c0837706420a3c0b5432186420ddc055836f063e02fc052838105121aa4191803b045e0c964148675101908be01d86ad045e17fc41a4323815602fc1378054864302ac2cf859707020ddc29e828f80ba097a0bfc8110be2204a0a1c6790d5a1aa441a85f1106d047e08f82690f961f1208fc6a9028626b2061c0bf014a02ac02a86a90d4e0e041b780c30512047c190826f105620a4339882282eb1a9c19187ee823f02fc052838102ea01641b780ab07fe0a2406180550d52057c147811f06420c8c0bf80c1843a0302191c6ad0fd618043e3432188aa02fa147c17500b20a3a17cc26f044105d605f80ab018605d402a42c38a3e0a6e22a8406831309bc1124175870202941b7828906ee0c7c0ba845502ff09bc40641758d521a9c13784551056030633a8828817f05d403180570b52167c055837700be02fc06189b5070605fc06086a70b2e0dbc18f853d029611a434985cf140d05d605f80c301560154354838106ee0dbc4a8805d00ce103420a890f126e097c18f832b0482050e18881f9026719cc3ed40c3815601541ff816b00ae017c061828f07fe167c1bb811f0b52111c35686a90b2e0dbc18f853d028604cc0c4817510d20a4e2f8886a82eb0ffc295817483131ab4354829a8267050c2d483ff0b3e111c354821d026619d440e414387fe167c2cb853d0d52050c0ba852b03f1050e1ff859f0b2e14f42d48447058504ce1ff831102e902fe099814300c6017c4da859f06ee0e0c02b817f01560154353859707020dbc18f853d05220a1405f8188852326d4188859f0b2e14f435482910d26281c2e889d904d6203c339881285231a9c01b82910075050e09980ab00aa0e041b7828912a20174033890f0286090449b86a706ee0dbc18f83110f861f7430287d482870ddc02e80ab0702097a099c293028604ca14ec1ff0395050e2cf837700ae017c2d483ff088e02ac02a859706de0c7c29e82f900720c840a186050539050e35485a907fe167c2238142864300e435688a30bfe224a17cc3ff0b3e165c29e86ad0d4e05d4188852b10de21f42ff8880853b0ffc2cf8377023e16a422386a90b2e0dbc18f853d053a0b0c17c86730cf221aa17cc6ad0d52228c2f888a485871f4c33c87e0853b0ffc2cf85970a7a1ab4354822102ea0c44295829b90fa17c443f41f98fae19d43fc413381560154149838107fe0dbc144813300b224dc2cf859706ee07e2099c3ff0b52167c0998447121e09ac120842b0f890a4e147805700b224dc1ff80ab00aa167c2cb837706de07e618f853d03f20c44295886e851f02ac1c0827386ee097a117c22f04b318143018036845f1ab401d85ff0cf22042099c5a90b3e111c2cb890f12a224fc2e9842b08de252c228816e815701a42cf80650b2e14f41c180611a960ddc02d817f070216a407c86a706de11bc09989b512a202ac117828b0313052c2e88693140d02ae35686a7015606244ec82710e621cbc2ff873283131a9c2e985d113f2281c22c86930e7902ae35686a7031202a4055878f0bfe1e4a099c0690b3e01942cb853d00c204cc22a81f98d4e0e041b7893708a214ac4a585d30b9e0a2c4ac8693006e180c41c413380d2165c03085a908de01a42cf80650b2e14f40994191885605ba0c4c173014e1dcc0a2882282e71ab435387a70f4a18043c6413380b601a403281330a56149c4db8173053226e40c4818b8d0a00aa0c4c6a90cf219cc68d8873045e20a20b9c52b12361aa42d4859f088626c42148143807219cc44c41338d5a1aa435388bf1182230c3008675104608bc4374131914a228c2f887e080ab) (ReplayFast.packedGroup 6 0x172c0b981290076029402a85b70b6a16a42cb8471064a1ade1ee85970b5200ec052847107020dbc141865f0b1617240dd83c1140d06ee2cb85a900760294238837d06de18dc17781ba864b00ec0b9865f0b2e16a4052847107020dbc14186a90d4e0ddc18f8325086300ec35b837706de0c7c218831108b226ca35bc45913c510c632f838106de029414186ad0d4e10c20b9c5cd007602941c0836f051605ca05fc31d017d05ce2e5803b02e61ab435585c90bd227fc35ac3d308b20ee2358c383007602946a586ad0d4e116419189b3132e06143c941738b9605ca1eec537083d06ee40286ab0d4e20ac31d882682e705cc31b83dc82e7172c2cb85a90076029423880550b6a08dc1c1831d1a961ac40dd81728d6716a42cf8251089505ce4d68173030a262a358c27100751abe0ea89de8cf30b5c67f41298b9604a232dc01f0015152600e800a88ff1ccc05487928823152445e41298b9a16942cb84f9025106ee22c89d4825300ec0dd81290cbe02941b783810516165c2d484710d561a9c32882d70cf207642084325864a20aa208c41113a904a62cb85a509f200ec2cb85a9014a11c402a859f0b6a0dbc1c0828b046e0c7429d8d210b1604a423f865b04e2275232dc271082111fe2a588228253165c2d480a508e2162c09441bb807602942d4859707020dbc0dd89ff13be11fc141847108b21aa401d89ed04d220a4353882b0cea343a23fc1bb13fe00ec05280550b6a16a42cf859707020dbc238828b046e0c7429d8d2108fd06ee2d2859709ee00ec052838106de06ec141865f02560b5c3578cff0cb50c9e35686a9064d1abe2cb85a90076029423886798d5a1a9c410882f0bfe20ca32fc27104de274232dc9d509ba276a2eac38106ee096a0ddc5a50b2e13dc01d80a500aa16d41c0836f051608dc18e81ba8b17115422c89f88377165c2cf853b014a0dbc1c0828b06fa0bbc0dd8271025515ae34289fc882b10544ea45698e6a029c3ca403b8b9a00ea0a8c1510a7500ee2e5803a8a97152c6b789b68a9714a429389b48377165c2d284fb0d4e26b44ef898b0376276a05bc6ad0d5200dc470867510f900ee01d854b0b9202da2a7c01703951426342867e865709940ec42918d521a9c45d88bd0ce622d20bfc6a90d4e05fc0a1887b0ce621e20ddc6930a52138446c40b7816e054618e80c2816f165c2cf832b0a7606ec02a85b70b6a16bc35586a90b520df41bb836f016e348420e80c9001615a40a8844b05de18b400b8cde816f0cac0dd859f00aa0e0c1bb82910186089c2848569000202dc0be80988a1316a42cf84470ad506ee19580550b6a08dc186831d037627fc4fd89b303a71a4c294868083770cac02a85b5046e0c742cb859f0a7608cc2d284f70b6e0a44284869303761a9c1be836f00360bbc19482b70256061c69981d30f751426353850888ff1ab43538a0714161144293854e85230a444dd432b8b6e167c2cb847f094a12a42ea80c3063a089c29e85af0b6a1ab402a85b70d5616941c0837d0656006c064841b124e17a410c8ce30b161a4c01586851aed0cae02a85b7001615a40a8832b0c7b1a4c2c541518b52167c0a845d586fa0dbc31e85d505de265c4ff89d505ba1a4c0c3463d80aa16d411985b70377002c2b481ba8bab16dc23f84a90b3e165c02a85b5046e0c7429e8233094a1ab435585a506fa0dbc00d82ef056e34cc2f483d3124e106c22683b88b1b1a4c340458b930626ea2c4c31d0a7915be503856b8d260caa0ddc38106ee344c13181bb001e33d22b4c5b700aa002c1c0837d19f60034009821919e9159e1e981ed0bd1154629584068a9717242a5454f99a2208a2a5c94b0d4e16a42cb838106de256423f854b12a6137414584710d2604a412c883282ff1aa4353817f10ed152e23f8959007601542db85b507020dbc254851f051608dc349830d0d0106066c283830b3e0ddc0c0450993b626b434984dd0a52236223dc32908f627fa194c3290a1104a635686a7025220822a4c853090718ec45c447b93f613844cb432989ba139c4d142918212282a01dc38106de00ec194894508f6174c1428291090511ee2e4847a8a8b18040ec44bf889a0ef223dc5cd13da1a4c4f1838106fa0ddc1b789cf08fe151416b847b13d21374323447b86ee0dbc25f847a8a8b061c16e89908653173419445099416137c4d445058d26139c323447f8b4a165c27f43298b960ca2148c5cf00aa16dc2da846300460a4420f43298b920ca2208c98b09be276a194c36f06fa0bbc1c0836f050a11fc01d85a50b2e13fc194812b1352104425fc5b70a6e12a2194c5970b4a13fc2db86a70652360412c826b0d26262c23b84e7117a10242548107198112e612c86ad0d4e21c43008874890701541c1859706de118c011819901ad11fe2e685c908fd1206188822488ff0dbc1bb847b863e0df405f4477806e00ac2f7803888eb1ab4353880d086320542ff8810882b0b744cb4411820e282a01dc03b0b9a17242e589ed07020dbc1be8377139e279c2d485a50b2e278c2348451132213fc17782dd09ce214a01dc03b0b9a17244ec826b07020dbc1428a070b960f762d2859706fa0dbc27f82ef025500ee2e4803a87a3204433a883a87831aa435383a1905620a433984068077173401d43638d26182a095c6ab0d4e04aa094c8bd0c02)))) (q (q (q (ReplayFast.packedGroup 6 0x7ec0f3443f887e0ec2373c357033901de21580db00ed1b961ec83ba8dc707b40d946bf844606dc18686be8dc307b40f346df87a60e5236ec1eb0db7099411046d9836608840f6826503cd1b5e02c80150dab0e1c00546d18212041c5e446cf8d0618342fb46cd8b8e0ec2365c5c7002e0ec2364c017039d1b1e20183d308420eb2026c3e5003e0132362c42b08051b0e0098d568d830bec17746bf857a0ae235ec2b90d770af40db46b988a60ef2191c60506451a8e3518d308d4b00ec68443dd80ce0f7234fc3031a551976352865c82e306840b8469d8dd61b3a085c70d0215163e381858e82171b1408541a5870e33ea0c6c19f0319063e0cf818e822315d4088412f835a04ba05ac1ad0169020600a808080830e2c020408d86620232024c1a500911a6e1c38d408d33004c68e4691870e34ba347c2591a3503f60d680fc81ef06b407b40f5835a03d207dc1ad01f505f60d4817c875b0e1c1d640f9835a03e220dc38b083506760d3819c8333069c0cc46158d5a18521d5c38707550ec61c383b0894b0e3425244a3871a128a1d4c38707510f3e1c483ce87970e241e543cd87120f32253c38d094d105e1c58416883f0e2c20f4137835604da09cc1ab027110661c58418883b0e2c20e46718d5619c20cdc1a703351a36353869e8d171a9c34e45e78d4e1a6a2c4c6a70d3115ae35486908a971aa434744f78d521a32239c6a90d15044e0d68112808f0e1c023402d835600b216fc03b05bd11b60348d2086cb02fc4f141f783ee0d94372870d0dad0a361b2858f1a6a1ba2143c3650dd61ba2114c0231a9d05fe02b80e701390546239859508d90366143836b051902fe06c80bf071a00ec0a8822900d217ac2dd817f09ee115c4ea44f7805600ec35586a70c9e0b5c0ec82650c0208cc11c85f8845302fc22b81510d5602fc01d86a70c9e0b5c35689d5045216c42f0848383da075a23dc4270729054605f845702a1105604a800a82a300ec06c80bf071a10542f585bb0b7e17041a280690b0e135c2d4859707020dbc0b98151045611c4145841f046e147c18683bd08b214244ab415180760e342f585bb0b7e17041a280690b4a167c1c0837d06ee003426a82d504c6129c15c82330a3e0c3413281bb02a1105605f84570d5602fc01d86a70c9e0b5c2c384d70d5a08a42d885e103da075c4ec829988a20ef2139c4ab072d08a606c80bf00760e341a285bb0b8216fc114422f830a1e8a114c38d0b4a167c2cb837d06ee135416a84a70b120ae205fc0bf05e6036401d86ad0d560df41bb82730b6217ac2f0884d045208bc14c80c284e703642cb838d007616942cf85bb0b7e16f427f84d50949030e16a82b8817f03641c6803b018627fc349802b02fe16ec2f580be82ff16f42b540c3817e17ac03480d9071a00ec1c185a90b4a165c1c0837d06de16ec2e085bf0b7a030c0b9830d063a05fc00584ff05de066400d8471051604ac4ac89bb1352120c22c81850f1904ae1928259025505fe2f58069071a16942cf838106fa0ddc00684d505aa098c25382b70466147c16b826503b2054628489dc817f167c2cb837d06de054405f853c82a303641c6827281b310c40a886a7070616a42d2859706de27fc27b8693005600dc20a817f071601a42f580d908e2252c20d85f108f606743fa88bd0f523444054873e81b300ec1c185a90702036220ac15113fe1a4c4ff837d06de0bbc20a818682ff05444ff86930b4a165c27b89fb0d4e167c4fc85390a4e11ec46c415180761aac35385a50b2e333c2a584310bce0bcc2cb85a902a211c41c1859f07020ddc1b7817f071601a420d841f0a760c7411a8263012e06740b045e782a20dbc1c0828b0b2e16a4238859f02fe0e2c034841f0d6208da0a8c03b070616a41c0806102fe0e2c0a880d984fa008406c823303ce1ae4105800b019a021c07e415182fe0e2c03085970b3e179c0a8841e8d730e0c2cb836f063a066206cc06101b11ade0328569863a08da254c4070a3e15a4208c38d09510c9619286ab0d4e1042117c38d0b4a167c2cb831d045d152e2f5817e852309f401081ea82ff16942cb84f70b5211a423d859f0b2e14e4353829102fe114418e8a070a961a4c46c46b1863a14ea357c51f0a1118fe22685688bcf113423d83bc897312e41de45d58c9a15a626b83bc897309640ec422f8a7a08ba23ac06101ad10c601d86ab0d4e16942cb8cce851f12b41cb41bb80761aac3538ce50c9d05ce01d86ad0d5616a42d2838106fa08641fe85e68253139c1de4055897211d201dc5cd0b9604a401d80a500aa16dc2da85a90b2e11c40dd81730b160f742184173807606ec2cb85a9014a11c409480550b6e16d435b803b0376197c2cb85a9014a11c41b78381051605cc19387c682e70ddc0dd836f063e0ae40b981b90ba906ee02a803b014a0dbc1c0828b0b6a08cc2db85970b5211c40dd858b083634441478237063a1ac20ddc28f02e607b40dd85c90d5d06ee147803b014a0dbc1c0828b03750a3e12c803b051e1724241c27113bd0a3e1b7837d0c6e0bbc14740a78f4e029c39e428f80aa00ec052836f07020a2c2da82330b6e165c2d484710b3e08dc18e8637051e14f420d8d110706352c2d284ff064a1aac3538569090622f2147c28f02510c9635586a7064a23340c343258c7218fc42a41738b9a) (ReplayFast.packedGroup 6 0xdbc0ce812102c6024c6c68158814f1a143ed40958b660e041bb836f063e045c1318411012a0f1c44540558b6216cc1bb836f07ba015418f80bf00d211b4056841b0186089c05381178b8e1aca053c59706de06641c0837704c6023c04a80d31116009431e837d06de0bbc0538186818702fc05685b1093216cc01d85a90b3e0df41bb823311da353c00584a1074e112c00980930b7a0b5431e8037005617c435586a700561f3c3b888010fe60bd408b86a280ab0df41bb80550b8e170c061441580d208d202ac5b100aa1cdc05f8069046a219420d86b311da105239bc03b0d561a9c1c0837d06ee0dbc15d82d702e602b4326845706ca135c25c89ce82e716f40c5405580aa165c1b785b10b660f740cc803b07020df41bb821b05720aec0b980ad05de00941e6873711ea0a243f7886291eb16cc03188f48e6f16c42d9803b0b520e041b785d903ce0a2403180cf0836002c0efc08901f905ce2d885b307ba086c39b893111fe1ab435585c102e6077c2f448ff84360e041bb836f11fd218e12d88629263086c2d485a507020ddc1b783fd11ff170400d825b0512218e1908861862208fc4d5473786de16c42d4859f07020ddc39b844b04be106c03182890642170448947378b660df41bb805d0016004c2de82d480ab165c1b785b10b660f740cc85a90b3e0e0402a873704360a14144802100c6033c20d844b0112002a39bc0550b2e0dbc2d885b307ba066435686a70b5216942cf83810e6e02fc1b28285051227840108063019e106c22580e707fa23fc1ec886110c51cde2e08736831704ec0c589ea8e6f015447680ad082a1cdc4f644158b6616c41c0837700d208d420d841504c51cde2d886a70d2600dc01585f10b1a1f7428f8737083d2196034823690c321842ff8864924f017421c841a852717cc149492386ca271411f8220864f108420141918bea1a3a0bac5a90b3e0e041bb825f088e05d4193819104de248a48fc4550805047e08f81430445247622b8a070252266a48dc025079d030612880c0922f015c12f4913922626fc120891e922708fc12389228b1f16a42cb827d08dd0a76007829c823f047c11042498492163a487c03b1a711906349864092170b040da490988a20d92483c2d7057a0ada481c01f11e123ee1c0836f050923e64e9845713ed23de26a84a491eb002c01f80ce91e708f411048ed87020dbc0118025051523ae0568a0911d3041c4d248e5820a269246fc27103a920be256883b105e0e5a41dc4ad093d203e00f83ce87a31ab435483d0816f1aa405b86011076203a23fc1c10571029e053893f12b20b7449a40a78d4e029c23f882a814f1a9c12c80a691bb017c0b08085019920ee30088dc84db17fc41d426784da099c14648dd8cea20da46cc6931415235e1c0837d06ee0dbc68b88cf139d020e04a808291ab009410c48d3802208aa352c0d101aa017c0cc458b8b161a9206ec45501b9233e137826b127d233601081a486431ab435383208fdf07fc46443218fd60c843e647eb84b21ab435387eb0c021fba464c01d03cd230611e81b2917f001400180f901ee0ab402848bd8aa614f245dc017075922e619e825e916f16c42da83e9079e143c2ef48b5854a1852458c02503d522ae289850b079122764a389490b59224e1e985e2911f035c067888d854603f2443c4dd077922165f580ff1725220626e829890ff09ac0ea4815902a08823e8c4ab0fa121f625384110a1613542c884fe90f712ac25248798956189a43bc0fb013921d60828bea90e70e346ab4871871a354a437c19901ad21b619b829f070921ae54984bb15b9219e110823910bf339c0e5485d895a2e6a42dc42b084e2afa42ac3550575214e28b8138909b0aac30a483f8b9a20fa425c2d703ad212626e83ba908712241e6483f8402079a41ec2d1056d04be248812e906b004c66b483389763352418c5c1042a0fb42f1482f87a6135c1e748238abe027a410c02500462c6a40ac4030be61822408c5af079920362e583cc9013147c208880789ae0a623ffc4ab19a91c361fb870c8feb109c37847e9820a2f72051cb8701fe2f7204fc0a30006027a3efc23f0db11f5e105800d00a11f560ed86dc8fa70c0433847d18a3e129a3e4c4c7094d1b1e22986c707711f1e21084048f87109c3e0c4050a3e1efe25387bb89560e623dcc5bf07c60eb23dac0ff17051ece57d80ff15cd1ec65f680ff17291ea626b84a48f4f135c3c147a5861219c23d1c50d09491e5e2df83e3002a0eb23cac4c5094d1e3e26484a48f07147c208478181d202623bfc45108051df624786148ef7122430a47738b4613ea3b7c10715f11d960838b008ec7041c601475b840a079a3a0c163035205e42d6473f8ce217a239ec5bd0b751cee0818a368e6b0094383473382062e4a398c01107ca0eba397c3df07991c762e583e307991c5624584688e1f07cc0d9470d80221a42385c48507591c1e2e58706876f11441db4709847e1afa16dc2dd03b109a613481d885b30b6c16c828c8e0f0f8c1e7470589560ec2381c42708051c062df80150d220eb4285855b0b591bf62f185df06121bee28786708df30e1c2df85ba8deb07cc0ea46f3861a0b5c15d449b8732126c20246f1880611341e683d308f5071e0ff81c68ddf114c20146ed87a60eea364c5c70d911bae24880fa8dd3)) (q (ReplayFast.packedGroup 6 0xd242de85e9074600dc1db83c7114e22541df889f0c72030a1e3c0550d26207a1dbc03b0d5a1aac35385a50b3e193405683bf099e231444a88b3084e18644fa43a38b5201542cf844100761aac35385a50bde00e41db864d015a0efc2678897112218641d143b78bde16a402a859f088200e402a86930ce6207c20043a38d2623ac50641858b7e06121c1c23f0fc506162d480550b3e11041c181730b821ab435585bd0bd20fb41e983a308f606121d3c5f5036d0e8e22a8259089a00ec35686a90b5216942cf85970056070c2ff88ed0f7a22a421389c3113a24040f989d304fa1f7c4f0438384b211340b9805500761ab435483490056070c2ff88ed079a0f4c2df89f10b7a280c13988d1097625d2139c05504e627c21a4c5bf00aa17044e389f10d5a1aac2de8a030bd20f4c1ca85f5036e187c1cb42f5817e24244f34293938e11444e241738b820ddc1c080bf04b601542d4859708d20dbc0b989c713f2279c11f8321050a247402a80bf02e6279c2e089c7047e0ddc1c0825b04da1a142de8a0284db1ab4354826c82e717040b9825908a2248a136c02b0bfe1ff20b9c5c106ee0e0405f825b00aa16a42cb84690b3e05cc3f5868f0bea05bc0fcc441074e0e741d1869082e702fc01d86ad0d561a9c40a817306ca193426b8145076d061e01281e8830b1a144fa414b87020df400f88d4826708fc4e6405580aa061c0998685029504ce0c3813300aa00ac46c85c1139208fc4f48185017d07160348235083a0c3428f867e830f16f40c3868511d1061e01586930b3e16f42d280550b7e133c09986ad0d52061c50689f7095a23442f98398830f0154218818580761a9c355864d026608e402a85b10b3e165c22b8185030e070c47d8069046a1ac423641c380561ab4354826d1051061e2d88133047206142cf85bf0b8216cc35686ab0b520e041be836f08c60f1c1df828b0bd2346410c844b081a23c20c2c2650d1e118c46b8069046504ce02a813300561a140a585bd11d1052e2de8a088267052c09986ab00761a9c32782d708ae06142a285fa830b17f434285bd13b904ce0a580550b62167c2cb8421026614ec033841b030a02fc231838106de115c1458568830b16c4210859f00aa165c099853b00ce106c0a5838106ee061412d825f038a167c2cb853b0d5600ec353864d0b66355c1e38430830b16c4210859f00aa165c099853b00ce106c0a58457086223ec23188d70f9504ce354838106ee0dbc20e806700ba01a418f825f03f2050c099414b80aa16c4354838106ee0dbc0a5842102b21a4c46c8185083a019c02e8069063e26ec12f852903f106160a5815911b21a4c01d86ad0d5216942cf838106ee147c0c28a0d0d0a16fc2e089f7099e12b43f888d104b6180405f882f11da20b20c2c6ab0d5216942cf85c30b8a27340db82bd0691056601b85ef0055052e35686ab02421a4c01586850b7e16f42e089f5139606cc2b38394828b0f4c2f441218bfa16f4061c6851419029e11c86ba812b006c43840558b6216942cf815900a9024e0f981d680ab0614061809500aa1aa42d4859707020ddc1b7831f030e04842388063029618042e0825b012626bc4d585bd047e029c4dc40938b82165c2d48471012616f4472409386ee0e0412d85b30d521a1440987db0a1203244898293028a1de4049800a829702540c2818706de0ddc18f80c3030601543538381005617bc2f8868500721f74204825b04be025c2e2814b137104860c3809500aa02b42318173031204820c3c36f012a0ddc18f82b9057a1cdc18885c110c206dc4d54185812a0154226803b0d561a9c1bb836f006e061c18f81c30812061439b82f50d260c444d985d513750bd61b7809506ee0c7c01b8055070202b423182f4830b1ab4354838106ee220c43485f5030a1f620e1c18703860dbc04a8377030e0c7c01b8055070202b4231813b05eb0a24090826f07a1070e25385b106de02541bb831f00aa16a42d2859f0b2e11c4031841d07460ae431584d4830f16c42d2859f02b314dc08b84a707460bd2061c0550b6216942cf859706de070c0618383012a1ab435487af02b214dc33987aa82b31ab435487af06ee0dbc18f81868187056404a86a907020ddc31e80c3135e16f42e089b904b626ac342823f0f11030e0e186010c7a025402a85b10d5216a42d2859f0b2e019c29b811702c6030c20884a708c613fc1d18457089623ec04b87910be21e1231ec0550b6216942cf859706de0e0e0ce8199018e14dc1c181168387025402a85a50b3e165c1b78037005617bc01c8409038606740cc80c7070721c425383a705eb16f426a41c3806e00ac2f886a707020ddc3c581858b82096a0acc0950d4e165c1c0837706de04fc0cc831f02b200dc01585f10f16061415c415986de02541bb813f063e165c0cc86ad0d5205643d781878cea1e6a0c2c1c304b5056609f860109020dbc1bb831f0e6d025602a80bf08c6030c05681210b2e0dbc0ce86a702b21a4c01b802b0bde17c434285bd007226944dc8409030a1eb43c58143012a1e720acc055017e118c06180ad0242165c1b7819d089a1ab435489a9137606142de8a0d0d0a00ac3d78601015d030e2d880c3022d04864ac869300561a142de8956822f019c29b841c818716a42cf80550812129c1d1844b082210342d983830b2e) (ReplayFast.packedGroup 6 0xec35585df02621aa4350838106de14842958673115222b4300860f0bfe207444c828b01960efc052879f1142067c0c78503049100e623b86ad07020dbc45180390c020a1440c40ab8b52167c05f80b9088211dc34982f30b52167c05f80b908820124356803b0d56177c1e9859707020ddc0ba80ab04b605fc061c6ad0d5205ac3f087f90bde1fda055c1750b52167c05f80b90882060401c8457103d00e63568039018602ac45182270c0220620bac0bf01720124356803b0d56177c1e981310a4e05d4056847b13e505d605f80b900921ab401d86ab0bbe0f4c0ba41818b3e02fc05c80490d5a00ec35585df07a6165c0bfc539015a05d640f816f872a27da0b5c2390d5a1aa466680c28297109c4f940df817e0e2406f837706de355c18f40dd801a21ca05fc0dd029602fc2d480490d5a00ec35585df0b4a178410a83fd0bda1be20a5c0bf06ee0e0412d814b03a20124098803b0d5a1aac2d4859f06fa05ac2f085df04320fdc220812100aa244c1ce416b8296074405f88fa81bb052c05f8131009216a42cb846b01ba05ac1b2858b128905ae05f81d107020dbc14186ad0d52233c0bf40dd81ba04c20a5c5a90b2e11a40a589d506de0e0405f813102d60a0c49f84530cbe0f020b5c14b026205bc21589210d561ab401d80490bc205ac10a85a90bbe16941fe80df034905be0a589d50efe04c20b5c0490d5a00ec35585df07a617841c0837d04320fdc23d89d2829702fc1bb838105e6096c02486ad00761aac2ef83d30bc2037c0a5816b052608fc3ea832082d704c402486ad00761aac2ef83d30296100c2038143044a0644111414b82620d94095c4510771037e098804900761ab4355838106fa0ddc1b78005000205bc095814b017e0d944e780210bc20bcc0b580df128a077412d845302ea0c9c04e414b809200ec35686ab029606042c3414b809200ec35686ab029606061e285de829704ac01289df06fa0dbc1778023127e04c40b58455064904ae098804900761ab435585a90b3e17842ef814b004602e41e183c50e3211042c3812b12b2207c1388455102d04ae1be836f03a2161c177812a82970124356803b0d5617840f6816f017e2644670814b13d905fe41484030bde20920b7c21b000e0124487413182de012409882f3138e1ab401d86ab0bc207b405f89e702e708fc0d9416f817204c417989c70b52167c22080490d5a00ec35585e103da06cc11c84570add04c64ec86ab0d5a00ec02485e103da052c503813103ad052e0eb82d705bd04c616e899a823f01940b440ab8d5200e445286750155030e35686a9026101561c0837d06ee0dbc21584271249012606185d9018607b402a8049023e08e40de81b3138d047e02a85a90b3e07e402a8049018607b408f892b0b82271c09ec2470365047e08f80bf018601542d8803b0b52165c1c0837d00b608cc47683cd08de163c05e8121013a004c10c411f8b820154024811f13cd0486006817e823f015402489c7047e0482024c0c300aa16a42cf859707020ddc1b785bf0b821104024825b023e0014000877502960274234891306420774142411f8b820ddc1c0804904b616a402a859f0b7e11042de80c303da00ec08f8427027a0f340b789cb02e606ca0b7c4270b820ddc1c0825b0b5201542cf85bf08820e8c2d480550b2e11bc2cf85bf088200e42e083770702096c061803b0d561aa4353836f1226015c1398601069217c468c8285019602f40ed879f013e0274327884f030218ec3ae811d135104f601c86ad0d5216a42cb846902de04f4149838305e9047e2e080490b7e27841be837707020dbc4e0823f023d01262e085bf00aa030c0f685b1007616a42cb838106fa02fc0a583cd08de029403083c70466099413e80bd043200a402481d513a501262d8823304ca16f402481d513b901262d480550b3e16fc22084270b6208cc13280bf0766170435482730c1e0d2402481d5137901261db87e711121ce41238507009207841ed43c78b82030c05f814b00760f342d9838106fa08e41e883c704310f461bb838104c6003444543c7889a01542df85bd03da163c1e3870313e90f1e2e085bf07020df41bb836f078e06cc4e043c78b5201542cf85bf0882109c01c82730c020f1a139c5a900aa167c2df84410b8216f41be837705aa09ca1e3c4270d561aa440e881b0c3233521dbc61907310e8e01c86ad0fc617fc201439d80721f1430087e2869707b40da43498d561aa445685f10fc90a1e214840284e71ab435586a91152229c30d8844830b01841194173847e27aa090c6e301871ab435585e9069204842f980c3005605cc2e08185084e16fc1f689c31202109c387869311f106161e98349024217cc061818502e6170402a86ab0d52271c2df85bd13e2280c1398397036e12b430e8a0111960efc2524121818600ac1a486010c2206140b985c100aa00ec35586a90d4e1a842d485970e360e7444c881d0f6e22b423783bf01960bdc32688a10f3e18e4281819f0696273432e8713050e0914090439d80aa16a42cf839d08810d26061818502e600ec35686ab0d521a9c46383490c9a0efc2f443498d521ab40618185118e05cc35686a9069222a42df86a90d561ab4473802b00aa207c2f48639077e236a1a4c0550b52167c0fc40c3830a05cc02a86ad0d5616a42cf85bf0882))) (q (q (ReplayFast.packedGroup 6 0x1a2a356c2d10c691aae007822a8d5314dc208427784fe09dc024443f802a10fa353c2b905f60aea351c43908310bce1a681cf05e6211a0ddc485029610440dd84a68d431304348469f801a336a34bc5c90df11a3e2e583e30b7e178a340c1ad03520dd42d585a106fe110404f825b035a06a4009809a8ceb18542f4465f87a607b42f2463d8046118c06746398582189a315c6610c5d187634285fc8c3703fc4c946198b7a19842f2461181fe244228ec48b0a39035618182fb03d1034e069800501a9183e18a80488c0305842ffc559012117ee1f6801f079917e64eb82dd1331140615b8261865e0aea12ec25d06e6098227ec5010b2613f20cdc5850339065e0cd81970575066e1ab8293033615e420845d58b6a16b60f581e9056e0aec1a782a106060b3c02445a98a26142c1e742578b221674237425584aa095c02445a580c6118c20d459f8b9a178a2cbc5d10b75163e20e848b0b1715d423845878b9a07a22b7c1ff001e00742e085cd107e073414e856983d20d5417d802a8acf171c0e645618aae15aa0dfc001037e079a2a2c23300060014290c1e70b5e072a1cec5cd040217041838301073a0732209c251046608d40b58412830315840c0451d854602f407c45038bd60d741a98864899f17ac1aa834d10c90f6e00b85c700d217ac1ed81cf039608d41978430830306042b584b9866a08d223bc0690bd60e1400b85c70d9a107445d85130aea154c24380be88af17ac1c2846d079a353c072c57301c9104e009825101820f4420981ce8893019411a444584ca08ca20ac005000208d411981cb039e0f6c197841488270cbc20944318bd609b41198415869e104e1508048881b158c04843e18abe02421edc1cf0606072a108c00f042207321e8c2510026030418181ce878f1044253850b09fd06f601281bc8787003c0ff83b68783156c05f43b783960cdc0e643a3840217340e5839d800207a21cdc0251a9d0e16034841a8707121423743818892167422241c7801e071a1bec5810d190dde1ec839486df122c07d43658ba622c2019c12d00650d262ba857b08210ca611b833104650c9e10588c881cb143407242f58ba600940f382f5046d0c96199832182b605f2185c0690bd6174c012886503ce0bd6119834d05e70bf412c42df846e0964119429386ae15fc0ce427386a20672136c5eb082909661538331009109262958680844f12ec1cb421f840217342f241c5804207120f0c1ad0356007400781e083f3069c0d4831d02c107860ff804a83bb06b40d381c584fa03320e1c421073102a60d681a703561d8439380a90ea106f62e983cc8377142c0cfc57b017d06461a8857902ba06620c2c33d02f903de07e80f7054606120c7c64b0fa5062e2f5823704660cc4154826283030cfc2b5417f8a3a0c2c69341758bb2359a0b7c5c1039105ae02d8233069e08d20acc55f094d052e2aa855b094d050e10482e503d100ae015886c827700ac380413380561d02072c02b01c9010e0158042826300ac1f040df80561a7a061c02b1a8d02fe01585ac809300ac1c2403b8842113420d40398bf217dc11c8421038900ae01c838b009200ec01580ad8bd616ea01bc1b9056d00ae01c838b009200ec2dd80ad028600ac3428673006e17c401c84770816056405f80c307020ddc179825b0fd6087a061c04900761ab4355838106ee0dbc142832104b6356c4ee85e104d6339a05fc04900761ab435586a913d618b42ef84ab07a60e6c1c989e0805700e401d86ab0d4e0e041be837706de00ac05f813b0c9a193c26b82d701861a3c22b89cf11ae118c25c8364818700ac05f813b018600ac05f84570275030e1c0837d06ee0dbc0dd89ce817f02b40a1803907020dbc05f80c3050a052c2058d190472087a061c0bf015a050c22b802b0d260bcc099821e817f00ac34980ad0a3e00e435686a90b4a165c135860104de096434780bf08ae256423189ff09fe236c2088328817f00e401d86ab0d4e277c467864d08c6135c1de89d4815b00e41c5804900761ab4354838106de16ec05680df0186115c14280bf1ab604c40a58413106e1804470414b8d1e070a098c6850cea33244ee40bf87020dbc0618457050a1aac01d86a70c9e0b5c0248039071616ec056837704b602fc190823f198e26f2061c04900720e2c01d85bb01be1a4c056838106ee030c12d8133017e1fac0988675043d04c6354826d0fd9030e06f869300721ab4354838106de356c506868502622384209868f0186070a098c0390d520e041b786010bfe0bcc1428829082620da06fc0390d4e0e041bb836f006e00ac23b85f10816103c46187fb04b2096c41c80c385e60a12056c04900720e2c01d85bb0d4e0e041bb80ad031604ec6ad8037005611dc12d85f1018502b601d86ab0d4e0e041be837706de1934327845709ae0b5c4e7899109720d94056810713d1030e20787fa817f00e42058413018502e621c8046816f118c20f40ab8152100a02ac527080900e62d4859f017e02e422080490d5a00ec35585df07da0e041be85e10262165c1b784770d2602ac10c8039103e015405680130a72052c29380c304a20a1406f80b6807302ac2d4859f017e02e422084770d260124356803b0d56177c1e9859702d600e429c80ad02dd05ae05585a90b3e02fc05c844108ee1a5c34a80490d5a) (ReplayFast.packedGroup 6 0xafa3d7caf301fe2c1a3d6c44d07350c863d7823f095a2cf20adc3210fda1eb40ad47f184b621da190c7ad0fda0e3c3f884ab094a0c8425347e18916027a190c2b9056e0b843f0818f0b36168c286832086bb0d7432747e78142124404c47ad8fda1fc42d8805d0f5a009441b87e708761d7420d852d08b602fa21dc43508751f9e23084ef05891eb63f6838f0fe212ac2d882b9056e0b8425282e7005a1f9c3f587e10f5a1434210839507b21f5e432801d0fad219650d84bb1455218e1a6886290c316bc4304863869e0d92370c2650dc206d2430c4e90b5212923d6c5b1022e0ae43d682b9056e0b9c18f484f884e1dfa423c52b0809067e20f86e3033d21166758b22907316442c984d4906316742d184d4904b00740f4481381fe2bb23f9cb3908a22cda06ec01d01b90c8622087f306e608142f4884d05620c8404f47f38c1e1fca3f3c05b0fcd1ff61ad819c8fc31c443f0887c8baf0efc3fe83bf06631dec2f4415b871e175c01285af056e0b840ad873f0296176422084850799056e1c7883710460adc15c834d004a16bc198805b104a06f42ec83e71072079c418815b0512204c2534825871e20dc411802510722092411c4a50822154c26a4331804a0adc15c834d05c220dc1c785b10b5e13bc149883906621f9c41181bd0bb20f9c0f3813305120dcc18f48398b4216ac418483789d20fa43ce483189de13a405f882f926620b607f892e904b095c0ad84d5094d208e19884a704ae13522ebc5af09e61e741cd85d70ca61934176837c903f08e40db481d822617a239fc14b0882168c246848f0e7d20661ae868c90270a7c15188228ffb0a942f444738aae11ca3f9c53d0b2615cc47b415b856e0b9c17082b90b5e0cc402c805b02b60c7c10583730512079a198c2b705ce0b8415c85b30b6216bc005800d0fce056e1988373040a0c7c0f3815b053e0a8c04f43318c1e030c0248331013e03ec2ce85950a791f9e18987e704ea01223f3c3130466093402447e3882215ec23847cf84720c3413647cb847208fc186826d166d1e46081810715c11c4617582b68a0f0afc25585070fda1c445998b530f221f8c5a647918956114414c83b909ae0e443f984a28e231f3c3c884bb0956129426b84f30e221f9a3c8c4bb0956129426b8aed05322bba32ec7cb1645141e28387ed0cba12ac3c887e3894a135c2798b5b0d2a2c1a3c8c4ab0976129426b84f315ea1c4634a8ae08cbb197428346ff8916027232ec4ab0cba12945a6805d0fe216c426b83bd089a107c20d852d0a6210d405f8b0709d61f9c34ac2dd02a5197625584a500ba16c432e857b08e2204c371465d80ba1fc42d8841f083614b42988435017e13ac3c887e68c4316c4222c1f30e1e11140ea45078f9e2cca23cc7e3164d0afe3fe88190f7a10b41cb82bf0d0a141c310442d99aa2d4a15fc399072e11e466a83a7085a1a144a7894d057e188415c8791061a197433e87110d2a1bfa40dcb0b020a2be240cc7fd0b620e64210811710322c5c0828b06903316c41cc84210eba204e28f8812902f0c4466448138a120c3415c480187b20e5a3fec76f0ffa2002407c76516952006582810315c11ff60838b57074e0b04578476f8ede2c923fdc5530ab610723fcc42708011fde584810516311fce28f84008fe3255425d892e8fdb1fb43edc7db16ad1fb625684bb15e11fae5a684bb15d906ee0dd841c8fcf2d6c25d8af4888b08e422247e5820e2c223f1c4bb15c91f862b984fe837706ec20f47df8a2a12923eec01f07da0f3a3edc107160d1f6618e82b88fab2c3c0828afc874f0e641d386268f9f12ec57347cb884e12ac25387c58a3e10123deccd516451ede2138b028f5f08fc59d443b887602fa357cb3d16761abc25347ad86e60cc4199876d80ba16cc2d8875d08361db404f47ab85c60ada307c34d0c1d1dd600088dc8267016409942f38b8a0bca218c0690861062e034818a85eb0bd41b24713890a1dd207bc71301ed0c2e1858364829b17240a641478b92051a38dc0210e351ab62e286ac8d430fcc350463d80c618f2351c05d0d450bfe17f81388f4f0a7c30a41438b92050a1d1c5c10745077603081dc838b01840e2421f8b82087a08fc31d023d1e7e2e5883087bb0e341ee478b8bd61e2a38cc3530ec117ee1ab87188737174c1cd45858b9617ea1afc35f0b09066e1af819a8f3b174c48d456f83c215ba0fcc06503f1063e287818e8f3717ac43247998b8e22ea056c38b01591e4634982b9056e0c3416b858d0f4e191a3c5c06908391e2619f87858aba15aa3bcc3891ac91dde06a82b68eeb16742d18487075a0eac2e184d28a830c4c13b453f8a82164429f477189ce0eea3b6c48b01f603e4006800b0142007c08847698b6a16bc21983ad090e106a3b0c5770d191d7602e841c8ea313cc20841538d26191a0a7c4c9094d05060d381a902ca05044c280ff12bd05362de86610bbd051e2de86610bc105060a381530281051e0a081a70352051c0a48768828f053c0a0c141028e069c0d4814d0ed905060d38799035205043bb47418d3e2be239cc29f04c51cde2ac817c830b15640c24727862a0ae238dc27d03cd1c662bf8198870b17ac1c24713855203f2266c4cb099a02fa380c3cf090e353a371c41d090a107a366c2cd05711ace1f2880e8d630c7413645858b0a)) (q (ReplayFast.packedGroup 6 0x136008804c8fbb172c3ee48c58716008c1634183815e147c186818302d1230e1c58d6a85eb0e2467641dd804a077403082f49177112c20c48b39712003c51c48b189262132456c1c9037e072a2b4c5c10ad10e4e2e68392904b173410588248827016c2094889842a003c0e648658b9216141f6886490b30e2c42c422988c608a2441c883077222240ea48a98c8a229e1e988a58cae17922c3c2010b0d228e0e681cf03fa0952450c48f1139227e2f2889d855e18522b4c5cd0ad12266330862c912f19942f248958b9202b2449c6930cf5224615680fa911715f42c4488983da224a441c60d0c1121f610081ca90ef15f434648698cc22114317855d09a1219e1f4866b0bbd0df61be864c90cb19840a685e5055e1dea430c26b05b50a760f0829c908b1984319481d84d6219a3f8c251039d1fb6330864c8f1318cc3c4862e8fd70c5c1298230853b0f0c3f781ff053a07a40e6829f06aa03540244569907e08040e6856903951f9e06a802a85eb09f417a4039807229e23f0c271015d1f6e07381128def13cc6a7469d8d3a1bda233c46708be02fa3e5c0e701350e4e1c987dc89db16f45dc43eb89da0fac1e7437d8ca60d641be47bd87d213b41e747b786a206623b7c5c10b7a2f923b6c5c10b7a30aa3a0c5bd18d51cfe2de8bbe8dff160c0cc46eb885e091c03c467f848e354232ec33d0469188625784ad152917d61238abc8bb312ec16083a68a3711641de409981ce026223cc2bd0369089e1ec8226885b04d4025436f87b20ee2198c2a300910c3e1ad8198826b04d409c851b009d0a3628584d082b716442cd84f88227026404e856302f900e60ad8039051a00942d780d5061e21841c7842d06e60ce419b836f0956129419884f3072619c408981ed057a06d423c41138e7e044c04f436f86de0c3a25ac57511790dbe1c7842d066e0ce41ba837306ce00942d780d506de218441184ef096a0a240f385d9073206f421087e108dd175e57780ff160512d621d876c885b00942d780d505a90dbe2d8805b0cfe0b52190c4d707350c3e15e876f06de016c190830f0f6d0e4e0128585041623240f4818f0bad0dbe2d7802501aa1f6c3f682d506e60ce419b836f0f3a1c041e980fb013e10841c9436f865e0aec19b833906e61fb43ed818f07321f2c21085d9013e0dbc0de430f8b5e009406a87ed0dd60b52146c03902b60af42d7828d061e12ac253851f0662211425a800500b617d42268585079a0f4c21681b5072a07cc2138a268beb0af42038cd3167112d6146830f0956129c28f8331108a0af43ed842d096a06dc0da81f3047e288225ac28d061e12ac253851f066221143ed842d0c422192216cceb165d0cc625284e909de129c2d8852d06620dd41bd82d48663017421d80bf08b6106a187c2bd061e0af402e87410fb621a40da81f3074e28aa146c7ed051a17d2187c42d074e1ef2146c2bd0ede1f9c146833106420c3c02e86210edd0cc651484ad14550a3632e87e700ba16c42d783310732108420d839707a60f3c00084b50dfe0de4146433180ba16c433f82d506f20c0c18383308cbb01742d886eb07320b54210837906060c1c32e841a8fcf01743edc5b312051ede1cc87b7020e109c5a847d781e211ba37fc25b0dfe1fc2089c11301f60f9c2f4428d8b5e0e3c3ee82d506e60dd419c8337096a0f3c6a7870107d203ec04f828d04ae11023e5c39908420e5c04f83d3103912d6000801f09690cc62d88399072e10841e9833108351bae1b98339066e070c3b646af8b620c6415d8355046d19fe18983370469197622d83bf0ce9107e20f841b0ae6155429d430f966612b4598428d88c210ea0f8c0990dd6028201cc15b00720a3402d81f0851b19740f8c28d061e12ac25284a70ae6135c3f581f109fe144428686e50fad07c62d782eb05760cbc16a836906f208240f8465d861e1fac146830f0956129426b82bd0b6216bc23c81b7036a08e40f68235056607a400e83bb07b2219225ac339066e1f9c25a430f861e21dc3d7456d894e12cc20844b586e60ce419b80fb013112ce28584d4861f0af43a0428d8fda0a3217bc41b0aea14ea15fc2eb03c90a562ce8470851b1f6c15e83a70edd07de19b832f04d907c614481e48073056c15f803903e207dc3e18b5283ef07c432e84bb0956129c28f82bd0b6206dc11c81f7047e2ba20fbc05b048608d20f8c4ab094a129c28f84d7057a14dc43e81f1169a1a140db87cb0cfd07c625584a509ae129c28f853710fa12ac253805d094a15cc26b82bd0b6207c45998955036e0ef411c823f089a2cf420d82330876099458384eb05b62d6a0f8c4ab096612d415e84a5094e147c29b81f709ae12640db81b5077a0eec11c829503e20f5417b8245047e250c4a086af161e0c3c342828d0ada19ea17bc26d04870c3428441f789ae24ec49e8b0d0d0a06dc0da86230cfe0eec122824305ee0c3c1ec81f690fb2c9c5908b0b0d0a19fc1dd830d06220e4458e861d047209b201cc15b007217d63de82bd074e10b201cc15b057a1d042d8887d073206dc11f85f30bea00e459e487d82b621de15e83a690db0c6426782ba90d30e9c5994741964e141e3428626857f1fb415f4321864206da15fc15b057a0afc28383a716ad141e08382bd074e2c1a15fc5b3164a2c8408387411002287a0adc50702b6) (q (ReplayFast.packedGroup 6 0x1684099844280db01b4038806f00e61c8a038c1ad035206ac036874500e21c8208ec141023901b60d481ab0e8e06b40d5875300da1c920a0c1ad034e06a40a0876b00da1cb20a0c1ad034e06a403980710e5102ae4ad80ab03f217e2055c0ab0c3504760d681a703521e1c3b3806f0e5502ae08e878d0156257c10d8323105e06e428f8d5481571e3408e868b043600dc07f8973034e06a421480aa823b047423e8611121a050410d81ad034e0c8c49481b90a3e0894132834301a51e8628f83428c23086c0d681a9013e1e3401b447d823a06220a0c68b020e041449686f91231047634585990b420c340a087c508fa18441868141023a256c37c851f0c3635544af40ab900a1e8405588058d1606b40d381ab0e5a046439247c5861a069c0d4816112b504760a08599034e06a42d0853b023a14e2345c8050d1610843c68037133206b40d4809f08562452345c68b13321e363c6895a8d17202c1ff83230f8a06e4345480b83f2256a402c1f912da26123d0c76b00da1e1a3c6c9610df3069c0d486f88eaf07e401b8d368df314dc03381628d9709c41b1468183e606d20dcc1a7035206e2134c2690de6343a1bdc37b06ea1a0436583b10b860b52340c51f0f8d18ee2e0887c874b0e94253425b8b9a1be20f4c3e30d2104760338160815310ac120861c806f00dc08e80a904b616642d5837f06da11a40f4828904020afa0f4c11d035a069c1ba837f0042245c0674037823a009405485d104b60bac01b81e8815304740d681a7035202a4010832300be033c0b1844d0a3e101c0d381a901520c8c02f8161061a047401081ad019a099411289e48373017c0b140a98c76047405485d3004a096c1bd837506fe0db407f81b912d118ee08e80a90ba6009412d81b9131d088622a81e184de0d8a0dcc2390442088c132830d0372079a054c9610c76169c2cc84ff0822147c05481e109ce1a020f0c9331a162662054c0a912661ae44cc40a984b6169c08e859909fe16ac23581e1034e20b4054875708a604643d04757920a04b44b9468b92ba26620f2c2010b9a0792340c0ff1301047608e82390d020be42fcc5f9131d1a060d681a70b3216ac234837f06da0a14069882e8c7725bc07f8994864716641ba85a106da0c8a2fcc0ff12cd177607f897286470c7c29e8140823b0c8c08e805f12b5047608e882e86470474191837f06da0a140d681a7019a20ba191c023105d047608e85cf0b3216ac052846f0712096c0d381a90b420db4346896109e60f246a786550c9a104400280010a7a0c8c0b085b1056617740e6432384b60dd41bf85bb04be171c340411d8b5621341b685990d1617e42d580a508de0dfc142825b0b4e0dec0d381ab05de0c8c3ab878d1056201408e89a70c76209c41e86708bf30dec1ba837f06da258a191c37b06da0bbc0d681a708aa0c8c50285f91015258e1378271139d257e4b980ff1331186e30d896a92b7258c4ad810512bd25b6080895a92cb074401341b983720ae2163c38b058d258e07f8101130925864b1896112b5258e4b08103133d258608380ff12f1096e1ba837f04b5257648f89329113170444442c780360b1a4acc353063d255e2ad84d292ab0b2415b49538b7e17924a8c57b09f5253e2e88652929b25140f5835b009122b616885c50c650d461a888ac8e971704107874a8273144409c426185d6098438842bf8ba20afa4a5c411094e142c2bd84fe929313fc411494780c6035a4a2c1e9054207aa4a1c20304f223222b0c4f70ac21f242b54941860a0ada288c5110a2e1292290c2a90a4124fe15680fc90af170442b493d8a16157405f493b86aa0d3c15d4529927631342948cb49277149c2958c4e86630d541984939869a0bba2b2c5650a9524de030831d0d6e0ae4015823491d3125c474493580b60944118474d849608340e542f385a20bca153c2a711711d2e15481ca8e930ce4048467386720f820d1c96501fe26320d0c1a303421d243a586730e9916b62db80070b59217e000885e8dd309e437449318b9616ea079c0f3042e0fe4029492b925614a42958cae9257311c2938c44924b0b9c0cc4923891211a42e9871b040a1852490c5eb00d20c6413d82368acf005c2b3491d98fa10bc561491b882213c417748dd8ff62372489c489116910262aa84090a79243e03485eb0465242616487aa9203155429e48ff85a217140e448fb8d0a188a47ac8f50a7d151613a854491f30bac2e886548d830aec36082b891ef1a14615465d80ca19740b0485d90ba31fc64084b11725217647b885d173123de25d84af191113f627e84fb0a1a0f3247ac53b0aaa0e12476c161115b0d5c15d454583f6151237fc0cd0dfe03420bec55f02f9151612585450b6a16c445648eb863a019411848e9856203e22a2c24b04ea1512473c00105a20adc179c2f30571239625280010b860392470c355054a01223d3c2010b8207340e480010f4e20fa0ddc5b503752376285819e91b7154c2858573017d23660828c2e81cb03941d748d785f60c0431740e58762039425345778aee104246ac575017d23462bd846e87830ebc1d6850b0781210e1f388430bbd233e21c83ac919709c463948c783e611e2432c5bd10c9228e00988a2853b007414e48678b96219a315c5bd0c5522662de88988fd701643f543eb8b9e0faa3dec5cb0f79) (ReplayFast.packedGroup 6 0x173c27983c8934f257429980be934b1c4417585d112cd268e2e48654933f15cc27f859b0a79266e032831d0d6e1cb411a42ed85da0b94024499985960b3c02442f5801a0bd237bc0230b9e1bda4cbc46108b602fc28a87e6932b123c4264993808e1c341fb807111120854047899180a6263e1828852931b2f240808b608f570b2c3d5498b871a2fc44c3c10316c1261618e84ce8d231454348498383ae241c0da4981804a174c0f3497f8a6e019c20c846108b6129c208876b0a16157c05f43098b960f8c2df85df10ce199428a830890570f8c415430f819e0c3c068454b8006170c2a54077848e01da258cb6712fe2dba257c4b116da30242578c1a896312c45b584bb180d12c625884ad16c925fe26e8b6a92fb143c27f497986ae01224bacacd047e2ae20efc03f03bd0ac624b82b092e716542d184f892e3010c1d64131802a04c24b7c433017d194615d87190ca125b600080030aea15e406b496b8cc216c42da814d0bca0abc10c4969856e259e06a82ba9177019c29885950b2222ea4b1c5310b2a1644208857b1175020622d808092c3194c327835310ed03564a281eb01aa1c824afc3790df616d42d8868b055e17924aec411094e256e2778811898a02fa0c2c811056d026e04d81850139255626480150b8603920f4c01703d125462d78632929f0ebc0a6848f0645253622e841a905716fc1e783cd0ad216fc4154941879e25441e6493d8b06032c3fe4937891e0f021d2c5c309920ea41d283ae9267341421c805d126316c420d492f8a661c8a496c3b704bd24a615c830d1a1d2466175894e8f03015c3c049179212095248ac04904aa083c0e54911820e2fda486cbb501fe3032481c903120b2ddc07f8bcc920704140848c0691df041c0818b5c91cf04140848c0e91cb1b3402448e182022e7a46ec109020204145b548db979e235607f8b7891470b844aa488f859200aa405c20b101502de03180b690fb0004431c5cf09e6215e20884a51a9e1c042ba85530b5202fa417c4f3104520b628c8670905715ec1e0462f8b7e00443ee870d073e1614285855b0af615a405f45a787c6172c2df84f3079e0f2400081e90b4e10422aec661108a15743174827871224c2408c34d039e073417e81ac8fdb17243f6403387a600ca405c5cd119200741c383f70022011c02784910a9202c403e80f88a2f04e428b82ff1281201621782410bf9133e15c84cf05751f9e25384a50a5a13ac05f47c78a6e10e4219843700ce130405f83330afe1aa2199c16902c60ccc20647c5885e0dda267c2fb0f3609b4267802a8f83174c0c347a3885e0e623c6c247036d1e1e21487c08ed7058c13981668ecf114c254475788aa0d8a377c3bb09ae21ec1cb446b8482088a218c4270ddd00ee1dc803b07290aa629b84110b6214dc033843081eb0aa407a41118aea000408883ab090e11ac3a9c4a50a5a010a3a3c411086310c4253474588561872396c2b90d4e00aa395c0050002028227bc5a30a1e1e7423840f9854603e225cc57508dd0cfe27b833f09711ca620b84190b62000c1d843098b7e07a4681868f00020c2437d870685e70bcc41e469187e61a4219ec55b091a02fa090c00d00ae048419e809a8e4b1c9411f824715951c9655b824118cd1c8e27884108e430cbc1a780488e17149c20346fd85c234f237cc4c1017d1a2e2d885b50df919de33b82228cbb16e4481461b8002001420d811d0839105626484148c230dcc1b3828b0461183e1bc8369050917e61f380be8bbb144c3d145d596be041c5c645ad84822a22158c2b10c290b162ba82c48b57174c1cd87010aea02fa2d3c5750aa613041ba80bf023a1c2a2d0c5790afe10422ccc31d05750c5e18b865c840f093413a82308407080c10380488ad312142a7c3ef075912d625284b50821152e26480e48a83007c1c4800d00e2085447784cc826316fc1d6843d026113361f6801f009d039607284a488fb0aec15b8863065e012201bc037126d0bce01b82f288ef00dc4734467806e16b2072c03701c9115e01b87e6866300dc19843c1806e0f02221c037127910ee01b88e0886300dc46e419f806e067a20ac03711c906ee01b81ba882700dc46d43db806e25321d0c03711450dfe01b856886f700dc2094375806e119a1b6c03708750c8e01b84cc861700dc2a04255806e095216fc0370c1d09de01b8276851300dc2ea4259806e0b7a0fcc037086106b601b8258835700dc20a41a9806e0f6a0d3c03708ed057e01b8456827700dc185402b806e00aa098c0370275010e01b8042823b00dc09840df806e037a05fc037017d012601b8048810310cc04081198006106a040c3df0866106c1d68005102101ce02f8195111d01be01b85cf0aa61344279870111aa353a036c533082100de0d481ad00de256c01b801501021d5a01bc95b006e019c001806f0d1603fc4b0897300da1324253815f06f60ae2036c68b01fe256c01b805f125e019c4b9806512ce16641ba85ab0b420dfc1b6854b0d1a0a24237807304de0e8201bc961034e06a44ad81630a3e1a2c07f803708421be42028972806f202c3c680370d1606b40d580ff1222047408c806c8373172c68f41418b8e153a099c011058d02ae228855080e711544b94071801e215a037c78d0d1617744ad806f0a3e1f1c055406f8156169c2cc81a70b56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80416882f308ee23fc15c8013011a20fa5adc41105761c644d148f985d623e415d4939856e24e415c49b5801e0bca0f2c1e5136a0e8a32fc3bb0cbe075a599c3bd0c0a076244cc8991666129a1bac37507992d3641c88bc8dc31b841b14b338aae14f2598cbd101fe2dea413c5bd104d196e1c4865a87eb115438143f187ea0fc2596c0ff16e12c9e5b880ff178d2c96024820505dd0a36250828c938f15cc4e34b218a4e331256ec451050d0dd627483748b0316042c4497184d63282151c48705450f7e2568624826f144409b408187be116c0408add12e11f9e3f38531094d26e61a789b9063d24c602e809a8f0b0cd43c243ab8b8613243c780430751067e02e84c50756067c4ad809b092a122c49883ac833f13042628411033e1a8c02189718b620eb21d5c537055210444b886a285670eac1d8848705652bce19b82d506f2098a572c3ef0751275e22e89d695bb0004001841b0b6a0f320fcc0670a6e07e420c44d38b22164c2694abb8a5a1e524a8c5c701810cee4a8833b0c591be620884a50a661be2544c0d313fb0d440cc43cb80460f2a4cbc2d71049256e26089cc90231a145dc433b867615aa1bec5cf132e0df2348c70712de000434846d580221b52199c43900ce0cca1e0c00107811ca62858810882f13a4277843712b6105c2d8872892b713a422d895b13f91ca627784e9086e105c2da872907be2a24397472989de13a421b895b139a1ca220bc081139a105a55cc043119d22be00a88ae855f0abc2ed877b101925fe1f38063139a02fc0a58418835b06b426747fb817e1fec3f341f988c625fa0d6c94f06260c640d681f8956f24840244a958d0a305a544c001075928ae05f85bf087f131421f43af87be0ebc1d48001090a1cba4b7c5cb07c616fc44f43f187e202fa4a6c3e3074921be18780fd111a0dac4374437886e25ba34ec063129904661d483b1090e04620b8c69d02e1287e2d28555016d283621080548fdf12ec313419b895603920adc19b02b516a62e984a50b521042380c5cb0e021fbc1e74a0b8ba21d4427985a9094906ee0338537037528260838a46940f040c5b74a05820e040c5b24a03848e08fc5674a018d0a328a4ffc0ff173127f625389cd8a6227324fcca59020228f24eac8dd16f926be07f89ae92af03fc60e485182062e02422c10702122f323f7c3e9017d038e1aa834d06d60d9c07141fb83f607f402446d9847a1b62090c0e702411ede21385fc8ea70b44456883d0572211433689388b5700142d54549875e255c1d644e1863201221d3c4dd0d710ace2d8834908d20a8c3a984a685471fec28980be84a716843db40f7807e03da11ac10911dd088e4a789d4805700ac19341c790a20ae2058c23f044500ae00e825305ae0bac01582b9061a0b9c17080f904ca08945698a9d02a602c42c640f984ea0c4c02440b18a3e135c2708411159d00ae2de85b30162152400885b1003a094c17382e100560acc11a82bd016a071c07c8abb19a62b420e3ca9b19a62a7207cc9f919a62b241d384bb151902c600e825303b60b84028800305fe04d42d180b101f102d600e825305c216bc15187ef03fe003c05a81c7059a0cc409a41c7838e023415c49fb8a220bfa2d4c0250b5127e607f8a88815f049405742fb85720aec36082fb06ce0b524fbc5310a5a1be425249f5803a269247cc4a10e3223e24f9c0690e8d27c633382d4854716cc0078548816b1fbc0ff8051800a000c028804b01620a8c05a49ef882227b62e4835893d7135c0a949e9894e0ae4339816693cf135c37646bf847a1afa4f2c00d115d278e0f68265130127862d880650d5e266a06ac02101a9094e2d78968825f094c02d8610811f023c09749df807e125407e494f85fa0c0c15b421985fa0862464c5b10b6a082433386530afa179427cc50d09f115961b585648407080c46448af871622ba4a2c5af129d1dde01289450eee11f24eec4590251276e170804893b3114409449d788ca02fa4eac2170091274e18881888acb0ab437f4341868215924e8c0ff1805273e11f82f8937705e422045038a061a32450c5e51142177a465c9bb04de232a4e6c52d017d1fb62138cd5072a12ac1e986ce8ec3195c2f443598cc21fb432983590ec1272e07f8ba49393041461e49678b9e253e01287110b570bac4b342198542076c10c429f853e0a8c08945a98aa616a42d541878402061a0c2c185057121a633085bd0b92051c2f2849307f914662de886889ef146427b40738b2a01ca2d5c0250b5523b618d88ec8e8317043a041df891a077a2aec5bd0ab9081e02d82068ad316fc2b446e980421ba2467c015119d10262ba84088e9b003c3a646cd86261b3214ec00f0539219e2de8866908b16f4422433d8a260cf2193c5cd064d0fae00f83ea8dbb08fc36e489d8cc216f4316833b108915f6329857d0c9d20ae0248255041e050232ac5cb105505361d685c9129e05343308595113a254a209c9730825056e32a864f02b625cc2bf89c78a1e02fa4e2c5eb124d270e33680489383036415189bf82d60a2a44fc89f0bbd26f6244846e93772cb41358b3493730dcc142487f83e621fa2d6c23f0b5926de570810115ed26d61a7802a936715d4234471784e21c5a4d8c101179926be0808bd2935b30744d5c10518ad078622c81e08d9f2264367814c9353) (ReplayFast.packedGroup 6 0x30b46148881184d23be2e685c90b9623444778c311896310c24f8c3891df17242e688ef122630dc5e88c40922719dc477c5cb0b9a16dc6198c3b0f0e2dec13488e891a330846118c2d12a6331a45ecc4b188622046234879986e21264408c348c9f03fc57143cf99aa12ac32d4291998e08f44244087919207ac15b850105a9015602a808716b621e20f5c5bf03d508163ab8b12810f01543278879010e08145988291079e226458c8bd718ae137e26f851a9133114444c8298879f0f3c6274899825213745e942918c9e16fc59889f11226130446d82910ee719c43e98307056d0a4622883b9077a0f4c26b889f0822165445e420580aa21e406fc71b052209f40308209040a0b9c02483130572037c11841c58e360a4422f893f0bf60712043c0250e3a1cd42bd8087113211bc1848772810f009438e87350af6248c043830900fd2266012807f0e6a1c7424488d083d719840f5487980aa1e7c43c4653847e0bac329479f85d61e7a43cc8ef10f221445988881079d21e62be88ef00aa21e45938b3111322aa401089ea955325a416b8aa91031290e51880ff14852aa655480ff0a0a2de2554cbcf16ba1b8616086e090f323bc3278879122713244f848ef846a193c02a88ef004a01fc38e8913055e2602477c30910f11d6e27f850f0c591bf601082790eb5193e477864e8727115438541dd84160c9c1c983ed0b0a16f448985e2810f00941c481dd04fa018438d82910dfa002c10282af05ce2c9445b86ff06262504118808713bd25164a287788c9f2aa4327805516b70bac13082bb129a0c643338959809203e410282be8c9f2aa402a82eb0e22098415d8959063e193c1b4866105a92aa643c857d120a2aa45ca48f180b623c2370c4510dc12c5e16b896893d708844f589d916252c4615e82b49553015452ac9730eed28360438313046127ae1108af692e70b5c4f585a8920316a44b488d389ae1b5241dcc27185a27645e346d585ae054a1bac0bf07ce0dd2254c4510951015602a83228a9710542a586d48d1f10f41d6468d8046195202ac23500a912d631783e30d19015602a84b5164e20ec3cf82d70d1e234c1c38b7b01fe2f5433f8cff170d234e1c38b7b19fe28c44698ae28d1f0e1c44c868f16f603fc1348bd50cfe2e1a347cb7f047e2dec347861c91332dd407f8bca907721e4264814f0f1e15cc44c479f856e0aec280879e896b08d425a46f78a4e0a3c20383b5107512d64808055188e309425a8c4316622dec52a838d08a20a6436284d71552104434f851f1a162c4225ac4f316b612d416b86f719fe2c42480cb3100aa25cc61487ed120125364b082ba920331542ec8b7c914b0f4c1cb4893987a2f44627487990f22f4a1acc4f306b21d4243cc0ff16f91e960be84a68d771794249861480ab0c8c02a857c874b170c1d2814f0f1e0f8c4cf440987a62f921a1ca0d008d01561a18409164e2cc45bd810300aa1a3e5188421008d10265938409068517be0f688a4874b13241d2878f075215cc48044099662102434786bb0b7e0e1c5bd87970f4a00441fb870d008e1b1c25584210bde08ac4508ae3162e195c16086248bdf17bc61f8b750c731a1431c47a594b628c433f82c10d0a2844313819b802a066a3cbcb7914ae314434282c110f21c32347c409166216fc1c3868f189e2dec52c8011008e10843638b150bde08ac61e45ef8bde1012347c5bf0992053c3c7870d0ae6135c29e814b07520f4c5bd83bb14ad1026204807f0c1a18bc5bd8a5b14621a1433f85f7142210843cb44098c5e0c245bd8a5886130f8c2df84150992253438e8409075101fe347807f06121e92424c2d70ca520264288c568cb7129c28f8cc486872cc432d8c2518620d0c6258b7b14aa2fb44408c428687196c6258c311662309462383431886311c6258677901210022f7c23f0ced100634984511126181c2f78400893f09ac228836286872f3416e83430a3e27ac2084343979a0b74598809314aa0d0c2c2439182062de429384dd1092127c1c88054988b0d3418f837105dd196e32d8b311857149c6754be597ca0f32604c4290de12fb62c28be5889a1c2a32dc65b0af92f46228881584d6205236fc44d0dbd196e32d89731869197602d865c972b2cc466a84ab13e3129c4cf84a48cb72cc44f889730cb61aee62789d917a5196e35d8bd305ba024c52c85850cb61134006828715592e4e006865a970f2bdc54c869f148527c661489738f862cc236fc0230dbe20324b5c50112d50c8e1918bc892d70c7c1b482d48cef19dc2fe495385ba2f1a474cb1314ae1a7c555481997aa03fc5bf46bb800a1fd21e7c107179d0dd60118375079d194e35d82b68afb2f5c27cc0ff170113d615b82bd19a508de0308236878308fc680435d8c26177a191c0ff16e50bb633085d105d624642be897309f2227a0f5c5d10c9e194c2be881903d625cc27c83c0828719842df85d1004a1cd41ae8843028613d410282ed064622721aec0250e3a2604489868e85db1744176804906ba0d92190c9810f82099416b836302a6113419047bd93320ae2382c61d0d0a108438286268d1b17241c38661068a25ac4a9836905fa15f4346864e8f3f17244b0866113e1150600b82f28167003c10a85850a821e7c26680b311d114663de851896f707cc0eb89070d012dc62e0829688ef)) (q (ReplayFast.packedGroup 6 0x19408f86cd0c0126360808b6e88f311e45fa4837986e04145fa4783863a1f6403280e30d8227a416685ff11d9038e18e859901c61b022abc0250ba61fd20b2c3ff02ca1e640b281870aae19544424735931a03fc0828b728aaf0e3c0b281870e6a061c07f83f515cd09ee2ab84d70f060a6a0c3c5c10b96080441b8025030e079c1bf887d08ee228c5f5827b0bc21e9c166843a8cab17042e586548f33169c4f9465587c6005c3cc8655082a1a843b988a093e721f42e582f30971266e00982f2919310a41ca4655802e1952421c429108d02ce1c4801f001e02cc0054691882e266a0acc59102b115962e68b5a85fb0bf4592419f802a067a19dc5af067512d62d1869085cb0b9446444438542159214fc373053d10ce2c884428287050c25a407f8b9601fa08cc433023109ee2e5884281f309ec07c40f7892a03da3bbc5d30eed0cce29b83328ca3194420844f78b2613da162c573058907762e681dc851b154c14645ab8ba216aa2acc38d001512862f589f28827128420941878b9a061a040c43301010c962ac8324829b16f40a649bd8e5e215c1bac4e906e9266e2d385cb075601fc2778936875716fc2e58415075524de49b8001137a1c7249bc3e30b7e24dc3dc496f8b9601fc4b7877b06f219c23abc7571815209e5ed80ff17091ed657e80ff15d11846123874484af0b5419b861082eb16644cd83550d6d059612b816502ea0ffc3da8205020a0f2457d47b58b4e17e418e80650fb2166436086a706ce038c16a84150dad095e1ff85cb04ae0d661ac84b88f431b9c0b0425782ca05d41ff8257040a14ac6758874879314ac14d425784ae10443d083c884af095c2cc85f997d203fc5c8425789ae0b5c12b815308f303fc5ce425782a62fd20bac3ff1416095c0ba8479040a14ac67587e888f3282c01285cb12d20b5c2d484d708f2054c63644798b9600944b482e70b5213bc41b8a0b00ca266c0ac85f90f6905d61ff8175040a16a426b85cb004a25a416b8105141614ac6758153181505d62e5802512d20b9c17085a909de20dc50583ff02ea06f43da846f0912209c5f5847882eb172c01289690b520a4c277883707fe0e341e983e7017e14bc08f84a7095617b40ba8a0b072e0c8464a4bd982a62c223dac1bd08de1224667868a82cb059438487b517b1155e0a986f30311144e1778cde8793172c25284110792144c299852f0bf105960b283ff19a20812221c5570886129a668ca0b0ba600942d484d712d20b5c295829b02a62e3e58480ff15e905960b285d3004a25a42d48a0b171d333e17382e119a12e3e16b84d702a62f9c4d3c0ff171d25764d3852f12b905962e9802512d20b9c17085a9052613bc2748a0b199e0f341f380bf0a5e129c2af8165061a0c5459281e704ca0892667c5d3004a25a417382e10b5213bc2748a0b07fe0efc2378489199e1f4c668c5bd0b3e2c941678726999f122423cc5e903da2c9423c8726999b04145ec4257804a174c12b4beb8ce21f4c10487c08e6b2bec1fa8bea80db01b405f852f0946157c3b5472f8a5e1f220acc52f02b21daa1d7c123024a054a1d5c7070e3a132427783af08dd095e39a871d09de095c1c1846f09120eac03f445f88be1cba665c69f1471331e564869f14c5309e6138a3c9987017c5714cc182062d9a1bac5cb09de0dd23c0c781009132260838a4c990328f407f8a4e98cf040c0838a2e893b101c24e83bc985330a45494c5798462e92626c10317a930ce07f8c0e985303fc5514c27976e0bd45494c25975e03fc6034c2381fe2ff25eac10716c52f4e00d842c97a3305407f8bbc979b040c5cac10716d12e4e0838c0c964f2994400c8010dc92b8e1c38d069553041460c4a57943618bc57649eb95da2e4c50d495382062ea243dc1031745200626b887b100104ae1ec812a924f1c2457e49238202041457049138e122ba225cc4f30ea220bc25285a3097222aa477c10502022d9a359c10116d101be5b38b6f00de13cc2e786b287d704040828b6480df007c3a884f307d601bc25248e9820204145b448d183da133230cc5c90c31220e07781128faf11641388882899b00342c287dd099a15ec3eb48bd820a305244cc44b0b2211c201dc3d9007521e61358cc70de608923b0c3d30ec121461238a8c90930c340c4480982022d8a3cbc9c10465047600a8439124e1d742df811d075915f654988c11749127e00f89e486470c8c62985d3186d0e4600f88f0864717442e78c32840b01542e685c90b9608141918c3718662124598432380aa17241028b31101217242e589131132172c2e48c53189e0e4443c8c42840b01542e585c90b9a2cc41028c37093e30ca102c79700aa0c8c2be8b310b96172425485b718a62dec52b801104562c4c13882048afb17242be8b310cee2142449c60d0ec121462e585c90b6e314c621878716f623a441dc4550d951e5e02a85cb0b9220ec598449f93b22f22191c0550b9617242e68b3110a20c8c489849f186e2124619449f8b9617243cb8893093e220461e48938b96313c43cc34316f6295a191c0550b9617242e68b31064630dc3cbcc4117a2314a191c0550b9a0c8c02a88510b9a17244688b310b9619dc61d887916f61e5a43cc4c90e1a21fc52b4851966201542e585c90b9a23bc45e892310f2224c44088509247314c1c88c4e9227) (ReplayFast.packedGroup 6 0x4bc0fc8b0d15ee2c3c4308b1883f3061c097813f03f22f241348bca83f3065c09f80ff17022dcc4308b74830f04fc0cb85d3004a16a44b4818709ae0b5c0fc815317ad07e607f8153170104fe09f8197807202040cb85cf09e621f43a884a505e614b41be88ab105d04fe4918039027e133c250830d0a3e0414080858d16dd04fe09f810513a60fa20dcc03900d217ac0cb853703f20aa41ee86e306f611843b58563089504be01c86a900720aa403381bb03f214dc0cb84e909de0db43b58563017e116c24683cd094e0004339812e830f102c01cc5d703720cf40cb818700720eac4f98c0516d20d3454a8c1719fe241c3f743ab832e00e419e89f301fe335c5e0439191d22cc21acc389149a0e44550433d867a065c01c83590f32321a1acc03914161de219ec03914aa1bd212ec25d17c1065e0cb8081032e06e62d381b884bb03fc5c540818102105c4fb841083730eac0dc419786b20cf41ac819704ba191c3fb425d86b2065c12e84cd0c0a20243488b1c8c0b0d640cb825d0c0a2c7a348c817161513360cb825d10421a4458d425d86b2065c12e8793101213323c9c33d06b113361c48b7b0faa21841488817170d09761ac81970c6e20243c9853703f2133412e47938f261f342c6851f0822135c0a982d709e91f361868311057625cc586479394aa2caa0cbc359032e1e4c3e6853703f2129c3a8842109560e6463747cd832e1e4c3df8be70c8e0d623dfc10516591e4e1ac81970f26335c1388cff06c60b5c134844d05762f6c3df846c8f270d640cb879318ba1f343028c208f9b065c666879386b2065c2e980250b5225a420584d705ae054c01289a517ce0414616419786b20e242e58647067a065c2f584cf09421cf4186851f0b1a0f040828509183d0f062848c58832f0d6419e8647032e1e4c3e683c118011f36134827106c62dec2268585148d1e4e66b84b4832f0d6419e81970f262fa44e98bc88f270cf432385cb0b52135c57d83af931a2f5a19ec6470b9614dc0fc80670552102c253841109d213bc3b5833d06da228433989e90ee619b415b831b05dd065e3238197075e20da12ec3590aee14dc0fc840b082203644658c73190613a4277869306da097411f87cc8c8f172c2798751094a14b41be89a91156191a1d7c025134a12d20cbc1970c6e15dc52a80d911b21a4c13783af0f250f9e22d83e7037916260828c408aef222c2bb8588905b14dc03387469013133c25087bf861a147c2c647798eae306237ac7bf17dd19760828bee86b300e432e8b2317c21bd46308cd706b231c237ac0390ba600944d285a912d2234c638465d80721de432e86f516aa2cbc431801f16f6289a37ac65d0ef200e44048c1917de218c138801f0dea2932404c65d00721d5c1acc5cf06b11f8615e87d88cbb1de401c865d16062cbc16e815316f6135c3ee8a268cbb00e432e803919ae1efe07f8b968ef300944d2803914aa306401289a500721d5e07f8bc08d23174c480468b820a2f8232ecbef04e22dec1b18a4d089a16122ebc0390bad195609d815f04ca11341b1440b855207e429b85a90ef2129c277840b067a06f2327c14b017d191e1f389cc8c0b14dc0fc84cd88421efa25cc23d01750f9641685e082cb31144b582b680fb10445a684a4807300e41ff879900fa059401c83e515c212e457f801705e606e225cc1d1069a20cc58344a3820a193a1f2c03907fe1e640b2807d0072195407f84a2869b20f416885c505720d341f244a395ea2bac16e8ceb02a6147c26b87ff09450fa64048bca80fb00e41ff87990072059403e883d05a20ae41a685c503a20f961778371073f158446b407d83720fa2026c389003e0f941cf804d0016124403e88be87d305941fa83e90d2112d607f8489820a2e021f4c83b0ead0a9e4d88b64839f0fa4605412f839a0a9c0e7406d802e2d6a02ac4550fc100e601c87510b9e0ffc2d384b909e627b201cc4b502ca0ffc1c485cb00721cf40978b2915f21a4c16e810502a6075c02a84d703da190c42b865700d904be25a812f171d0b6e46387d8825f0ffc01c83ab0b960e2439e84b502ca04bc57f8b7b0f0e287453c85850cba113440a8afc825f05942e584b512260ffc08282db00aa0994053c7d9014e23aa01cc3ff0b96059425a81d100722ca457c8861020a2c7402a87d9063a0194071812f08df1a9c16a403987fe06e425a816500722d1c3c38b7b13062a0c4688a2c80730ffc0dc85cb096a05941c48b7b099a2bfc50e80390fba16141f685bb09de11bc244868a899b059425a8b7b07fe06e42e581d105ba041467082db00aa07b43028a231196133403280e28c0b335425584a5094e135c28f86470c0a1fe2489c91301fe249a01cc78700711c065c28c00896b05943808c3719b612d46004cdb896a2e1261bc3ff19b62dbc61b8cdf8202081266dc5cb07fe07440828055134e33663ec831d0b320af43608355103e23aa66bc2dd19fd33466368204999f04145f34c6d820a263261bc6790b311d5e22a870307d11c0641d81648d2309c43ab44b588aa20521f4c0ff176506e6348807f096a06e4244896e878b166c2c984e90e0101b600285b10bca0f9c1f483c500d92fd6082820497d703fc5204b8581fe2ea25adc0ff173d2c960808b5e94ab174c52a4afb804a1b544b44ae78a8a1b340244601863a))) (q (q (ReplayFast.packedGroup 6 0xada1a6c003000225b44fe80d686130fbc3944267833e12a413342fb882613fc2bf816285eb269438882610ba20bac20a894d060e0b52133c26704b90b7608182dc85e3170c2d183f30cd6227a111c2b704462532133c267033f067c2ea42dd820e2d7a0cfc103033d0ace3308960854f04b43aa427d88b21b2a133c3b3038a05b2124c459110d061e02e8186838b019c29b81650389088e15e86570c45083608188b2839f2f7c07f8b88838b104425381870f8e27a420c83150af60f843b541658a6e129c208850b00ce13143e38164833f03fc5f14187887200540cf82b31265060e26485c302321f9a0b6c7bf164a2f1a0b2c9d7083104fe084820481c71b5c54940bd853611541378183031102ce214849a80df08f417c406d80be00b46a780cf0073065427e402d8072008c431813f0072008c1c485cb078a215c27783750b3a02f4030802d00da20d40b685c1054d01b601c80230b96215c1ba80bd08be0834102806d18d900b601c80bd00c2083403680b305ea00b407182051552083405980bd00720bd4016806101c6081403683b3020a2f9c0378cdd154902f6106806d0ef202f401c802300da172c42b8389106a0dd42ce83c50492099c0e7816516de2a9460f842902f712ec1cc41658072008c2e5885706ea0c2425a40bd82ca01b405e817b18022f9c43f8a5082f701b44d3806d02ca02f45c2887f17d5059603684790072008c03685cb041a215c1ba896905ce105c0bd8cd0817b00e401185cb10ae0dd410683c500da02cc1f6802d02ca061c05e8aa9040905962ce877302ca0bec0bd831b0446144c2f483790c2902f601c80230b96215c1ba8585089a1f2428f840680db0bc40e8806d0072008c1c480bd106a172c1e285c110ae16ec1ba82670ee6071402f852f02f6129c4f484ab063622944af85e5129e01220e2c0390046172c42b85c10712135c10688350722071413e878702022a6213ecb5d10862a120e2c0ff05ba04141e988c9150d05b6277803907121aac01188350ba609f43bb816d038a249423a42f180da00e401180bd0b960f14106885706ea167412486f505e20c2629787ff094d0bc601c80230b96215c1e283750b3a092439a4267898e1d4a036c03900460e2405e883504ce07442e583c50b8202cc42b84ef06ea16740368061054f1e0c437834d077e1dcc44f406d817a00e40118389106a172c42b837504ce0a9c02f88710a5e27a4186806d19922fda036c86100d90a9e15380ff020a2dda142c3790509099e01c8023017a172c1e2885706ea167444282498b82228c100883f0dd211dc33885e10502012416687a68343228c1738ae682db008c2e988a312d21ba416f82e711c902f601c80bd03420bc426b837508be081418483cd049205b41338b7b0d2a29320b6c68b005204141ac816d16d10f3618480bd03420bc401c837508be08142ce84ef049210cc1e6865c886700e417a802d158631840b68b96849300e4011824882db05b43754309817a0684178803906ea117c102830908661fa40828b7b149110ce05e81a105e200e41ba843308bf172c01c831d0fb2061c0bd846e88670c2405e81a105e200e41ba859d09de081443a83cd8b9600e401180610ab209f43bb871b124a033417382fd141a24fa184c0bd03420bc426b803900c20bd42c2802d01c6113410283090aa21a546024309957e1b1463e42f18072008c20884a510ae154c2da8175058a14f2133c69517c1094e2958cea834300e401180610ab2118c2f5838508da133c0ba853104a60c3c4a3808909220c2444641378b6a05d205ec0bd026e00e401185cb10ae135c0a986f3199102f62e58137017a209c01c802310ae135c5bd8695148d04de52a820d017a117c01c80230b96215c1ba859d0866150c23081370e6a21c40c3852f02f6006417d81790636144c17883cd0072008c42b84d702a60b5c15b82bd05f60c342bb81a101fe2fbc4c48bf30b1a190437887ef044a148c32c84230d0e099a230ca551109117e52a85f882f7017c297831502f6059a22dc5bd098e0b3c31a444381fe2fda20bc5cb004625a417082fd009209e44c0416582ca0bea205c2df0f790df6011827908862602148cb5b17ed02f601c82f5017a08342c2844d0522102c1be886117c20a1c54d440b98ca2ad41438c6885231f7401c8585089a135c17a840b041a0a4443088151541102e106840b082e1e1c34a8bfa882f1a5454e440b8d2a2fda1bec86117b902f6106837c805b0fb42c287dd0b9600e4011896904160c9c01680bc86fb161422680390b960bd41c481dd0bda1cf41be8ac3123a32141d5861c86fb1b141be43cd97221c245c143ab8482091c62d437d957a1c2455942dd85ba33842f78644861300e403083090046118c2f585a5016e287c29883dd089603b4187433d80261fc2184cae300710926381847b089a0f4c406413f8072008c1e285cb027e2574124426984823402124c3090072008c1e285cb027e25bc38e420d8072008c1e285cb08c608a440684ef12fd07e644585811a9d06e63498248832f083468641878072008c4de413f8046117a097c8c113c623ca05ec0bd00a5020625d87a2807304fc0cb8039010204bc26784a103720c3428f81f9030e163458c41f98b1a2f5a0c3c039030e04bc0cb813f010206e439a8cd709f104be0c3813f032e) (ReplayFast.packedGroup 6 0x200c07a87428807273c64c439387262e4a019c025134a00cc0428403081e00cc04282ae881f32bc65982211921100e1578caf19660c8422a829b03da0d8c49581b307f3099411c88ea855f041c1c98c0483bb357c0ed88ea8067259c1f381dd07f2273c01285d3192a298c19081ed055e06d45cf82c11926219c5fb803312810fe603983f9020a04bc60543f9804a174c32a8c4a87cf0f9c01285d30b7e1c741f18967128213dc44f43bf85c203e216ec76319550aa64708c3885132bbc4408af4850f114c362423b802a1b1a112c4530939080e514803b168907e6330862d113a15820fac249183104c62df8130837b11641b74117944e28744ec8a2c81c30e1c07041118a6e0aa4354879515721a8a04dc5eb00ba005421c89c5115e06f43ae81170222256c245809a837b17ac21c89c50eba15d423c412f8ba6009432a40e38b9a038a090c4551695038e1c6873c81bf1a84515403f881e2b944e64039934a3072017c02f0063173406f402f804200c42e98039134a00fc0fc8121171a2e945e28bbd005e081429f81bc805f00fc5de8021134a2f144bb897b0ba60ecc0528b6b025e1b741908c2701c60b5c0f68baf02a606cc08d86f109ca136c11d802f084a108c6ba41218072308c0188039024206520dec52b06221a4c2a88225089a180c13281bd11c6176c4c04121804226944ab806d864207b40b94039806200fc09f803105ba040c5ea803f172a041c29380210712354c4d285d316de0c842c6870b025e1b740ed830d089a2a143ba8039073500fe01f806c806300c424d847b006300c409083bf033f081405588bc824300c401083bf033e26940fa828900be2b8c0108c1d180e1144143840306c62a8c21082650d3e039c09085b7019a064c10141f5982a32f427381df932e054a0cfc3bf0062067c0108bd1134a07d40ef828981fe27645e241df8042077c08a837c83eb23341c380210b9a045414483f908a207d40f681e704ca03fc1b18bc487f330745b586e118350efe01089a50062040c0838b6f11022da21bec28906fa119a16fc0e7001a10b2018c3bf006105b60828c52806300c40b6844f11ce313a018c16d04ba0b7c1fc844f07161a7c03580a5006226b42e68021162e1412227c16d04690fe642c811500420064105882505fe08d412e86150b9a123400c882505ae082c25842df84ba08d42df88cd0042280c4d685cd036606dc0f682bd056e079c16b826505be0fe2205c40b020e113a144c5cd0e7a0df4144440b96ce040c607416d82da102c24dcc0f089f03fc5db440b82da11ea1f9c0ff17890df617382e10815077e0ef8c0685bf139c454877083eb07d41f9837c83eb2ff44608aa282db126c16f825d096a029401089a500d60e2c34f803101fe2f1451e816d175d04562e686fc8063301c5b58bfd1342267460e8a4f047e05cc1ec81b703ea0eec1dc839709b2138c22784b7022a35d401844b590b209742e68021134a0064193820b104a0bfc16b88b5091a12c607f8bc509ce1dc43b08644891b2ff436c8aa285bf00844d2849b07160b7c34f8103020e28bc5b284b10dc90b7e2e6885904ba0064412894305c20b7c081848d0d790f961f285e28937173412e8021134a126c25a8bc5174a2dac27384cb8daa1b7225ac25d184623342e6823f004206cc0f681e704ca03fc1fc449b919a173412e8021020612340db81b3057a07b415b81e705ce0b8413c8727009112362d688508753170c1d4447b820e330222bc9d117550fe655188f317f90bfe2d183f901da0bfc02943a989960ea21f9c90b0af90df607f8bc28453168c33283f3113d077e5278c1b044e2daa061c1690186058a0e2c02d038a0dd20cac25d033e00b40e74085804a174c1f1825b0e0e1c744a0857b126e22da039c0250ba604ec2f589210d62057c13a8457127a357c18b89da80db00944d285d3118a08a42318063037a25a428685fb09f60df431e857303be106201fc025134a017c1c48d530ba608a423181bd00da143401f84fb0a6a0654039808502c5007600e89e487bb019401683dc858b008c2f58463016e0b1447a4479802a27143898470877b14cc3d0425d877a0974051819f0942133c29b851f061a11e423d889489031454326447b88f61424082876e88f714243b64479833e028c267830d0942147c29b84791012333a23cc58d185911d62cc8bf484af019418e87d90d4e095a1eec5eb07b911ce38a80cc887b10d434e418388e617ac0c14131802a03942608131082214cc5158309887a153a098c4f1061204c2070c01501c111ce1d985c308e50f7629b83dd0dc61f8a239c4c9029e1e3c55d80ad0a6213fc287833a88c312b43d1445f8f1611b43718898886723d4236441789ce1a5220ac6b70e721ac21b9c5c90bc50ca62f5806906ce0dcc1458328852b15d414a853a87db14243e7861c8147028c41343cd85d60f1642482ba8147028c1dec4a9033d028e051825c82db139c37240a382da067c0518391103609bc1de81050a36135c2738411094a30b447c80d9184227b449488f708e6263c08d8758877b09bc2408bc68723019c29b84a7082212ac26b839082db028c0cf83bd02d90efe01089a4877b14dc20884d7094e12ac031839187320ef4210844d08310dd629b84a70822142c27f857b1175099e19c81608147099c05143599332)) (q (ReplayFast.packedGroup 6 0xb43298c12810b00b42f5825b180501be0368033005a3034019802d101201dc6018033005a061c0378a9e80ef00b45fc406d806600b4036807719520bd465b4077806601dc042809b020a021a04dc1bb0a6e129c04d871104c20bac4a68307014f18a416a409b8a6e129c033802d195a252c3e38418810f00b43298c52810b00b464682f5193501de08284a10a6e17ac016825b188501b6019806d00e700b407f8bb480db18dc016880900da14dc03383c7129610642d0833302d2323418680b080db20240168039020a310c0c3806f155500e60168105187500ce0368033160a00cc03680f4806701cc036803900660bac60a88dd040a1c442cc85ab017a2ff2019c06d00e600cc60e4073807201b4039803300ee0fcc17585d10766056c4fa808680ef32f417583c508ea3272019c033007201b403b83f5182901de4ee807380da01cc03b8cbb181e0bac0828c4f0b320aec4248c9880ef00944d2806d00e63074012807300da05fa039c06d00e6303c01285d3006600e403680730fea3052039c06d007201cc03b81210442029c64c407780e6155c019407380da00e465a832103da04140d981b5040a08e415e81dd02363272036c79100e62c840398033007201b44fa8107037a2932036c07300da00e426f8c1880e700e403989a5004a0e4a039c06d020e281a036c249139e041c01c803300da0fd45fd406d806600e403683f5181901b6019803907ea01b41b287c1041203e415d406d8c6e0b9c19081ed05fa076c09e81b306262a8411c805b046100e601c807700da1e7c5ac406d80ee00e4582803900ee01b45a5803309ce1dc40a983d905ae2094514406d807201dc012806d134a2d62036c077007200cc039806d167501ce03485eb00e62d2c0cf8b0516b2139c1c78153132e080a039c5eb0ba6009409d815f128a0994226836316b100e603b80730072086c0424039807201cc03b8c1d033e2ff201cc03900e601dc019845917fa0d8c03485eb007609941938a4e807301cc03b809b181e01dc01280388137273c03b8073013601dc5fe409b825e303a039c077006601cc4ee809b079a0fca04dc9dd013607ac0cf89f5037a299a0f5c9851949026e4d5819f139101ce03b809b00e607ac3298cba83d700940bfc9a507e501ce0fa807319763264175817e824b0c1c0924073804a269465280731355026e4e7809a823709bc01285d30236132a04dc09b193224842f58105189e074c35b86b10a6a09d43fe8239062e07aa04dc5d3013601cc4e5409b813600940828655187907d62e985d1197501de01981f5139e01dc2e882eb129a0bac32b82b7057a0f7c0838661160d01de03b803303ea273c0838b0909ba1b945ec8997143907d63c88077006607d40cf89f508b2041c1b78a4683eb01dc0838109020607d428d84dd1751088e1ec8a6a83eb11640fa85eb0d6e09941b18b6e83eb146c26e8b8083d701240db82e1057a357a0e9c5eb0d6e047c49e846c80ef01dc4d280250eca0bac15d830d056e269401280050ba22534183833f024b24842f5812480ef1e4408380771826273c03b810717f217ac0ba84cf179e0c340e94077820e01dc503411b89ae1eb41b14077804a174c019896905ae1a4c190815303da135c0d9839b0f3a11341e986070be60e52019c077184a01dc117803300ee0aba019c0770066046c5a281eb180e067c0578c9083d732cc28d84e7180d046e03b822f006601dc08d819f079a137c5fb419f85d617440bfc069124217ac4a682b705760c1c092c0f904b20afa08dc03300ee040c5d9845902120d8c5bb81e104ca2e7c18e879a80ef202c03b408785d61ae426b81270236049448c817f0e9d01de03b81f50066021c1d985cd033e2d6417581eb04462d5a0cfc5bf0b9a2cec0b981ed160a139c3b888a70c81021e01981f500ee021404385d105d61c444a682bb057a195c186818905d60ecc0f58ca31402188a043c9cf010d02be1378459015e146a043c9dd194902164e78bfc80ef07d401983b3010a01dc5a8808716b2276458240778766021c0cf89e1044a293c60a807704762a8a112c9e113ba29dc65e80770d8e005456f408785d6021c34b41f583ea00cc11282eb07660a2416e85bf134a000417682b7057a041c583823f0e090b7617585d1076616fc1768b3d04471a14111428985d60ecc2df869705ca0adc15d82bd036a07b415f8721054a1ad42cf422583ea08943f28107139e3002112c791049200ca0fac033076607d4175869705ca0aec280831912b107d6019808503ea1f940838225183107d6019808503ea040c14441f58066021408383a703e902162e685bf015900ce019880f00660b744b383e701090b765a2822f820e2bfa07ac0ff15e1026e0828c4e806700cc04d822f01ea32ac65a8c99070e16fc1108cbb0bda165a117c033013605442e680f5196a04840538cbb05d6303c0ad8599040a14fc294822e814f0d8c2038265014e14a204dc03305ba100c019809b05ba0bac15d830d067f041c0c48bf885bb17ac12d82dc813700cc04d840301eb00cc23d409b87161734019892100d217ac2f3873d081e32ac65d8c0f1972202c04d869314e22b5c082833f01b6313c342874301ea1ac2207c0330ec617341c585eb0e7a202c2f58069067e026c49085e7020e304c6088a9f14961a4c06d82470d0a) (q (ReplayFast.packedGroup 6 0xba409a4243805a23ba11dc0130b8206141648914845f1cdc3d24229844a00b44cf807c844b129c41c80bc8443168c2e08013005a075c0f681cb011611a4069409d9a6e05dc195809c81d31cac6a4817701d201220f0c2bb0a020c943c0417d851a120426a4179805a25220abc013071a20d417984a70ada20e40a5855f017a245c395409d82f2015c04e817d0882129c242815701a5077e0ef80ff03c105f6418817d1a6e26ec6a4417d80fa05f4259814b013d08262e38207830a0af407282038956141a0fac02d004e21ca0f5c351063614cc6ac4197809209540cb41e19772204431341df8a0e304209ac31b057501ee0078215125a01c2025c00f042a01c444483b7009601ec182813483bb0854038888907ee011c386808f1321013e007821500e20fdc1db807b009d073e5da80a9151d05361f1814c837b17b40de41c58ece2cd20e1c77b0efa0e12025c1cb076e01ec02541bd871a2dc20cfcb15155a313c1438b30830f00ec62741838496072c150823082ff170419e416d890a11a20afc451191d056e2548c8e82b309540e5414f8bc222c42f2413d83ae075416b826506c1049e0938cfe827717ac20a412f83e6237a092c84b0569048621588468237099442f411980360b7a08bc5c9045103e601682c481bf005406f40f5871e216a026c011009903760168186817b00b41e340af80ae1f2a053c68908b5026e4518ae6812f00b44a5408798c600be017801c810b016c3cb40778942133c28f824280db0b5c15a4041871a170c264814f0b76046455d833b138e1e3a01cc7230ed500ce12e81ce803b06543cf8033015e01b401c8041003a029c03b8b030f0e04ac04d8a7880ef01dc0534041808200cc01c806d015e00740428077010e2d543c3812b15060374516408789ce200414c81170d7e03745404077968619dc5a34041807200cc057804115fa01dc5844041806600b401c806d015e00740208087012e2d5407c8b3e812f139c40081df022d021e0198039015e00b45a78b3700ef1664469807680832d045a18b4708a204a457f401d805a20b429b80670aee104425384ab0a160bec1ba894b003a010428b8421012e021c1cc8b4715fe2bac5118693047e0a9a043c5eb010e2cd44008a20815f00e401980af01ea02f4057806d007200cc0168aff16021afc4008a79003a287205ec033007202bc05e80f5840a029c0558b02817b2bf44048b08810f00b4043409b81ba2872036c03900da2c24019803900da026c05e8677160502f603680390066029e0168b00813701b404d4085806600e4016881280db01b410d80f50bda096a036c06d014e02f401c8afd007200cc0168b01161211441b182650aa21b141028a79010a0c743ec87eb08dd02f601c8b02814f01b404dc039006602f44db406d807200cc053806d0136046c4ec8b3e823700cc07cc80700ed026e016809b166d01b603680a7807200cc05380f516722d54273869302a60b5c15d8599061a0e9433e868516a503d601980af017b00b40c381c4815f00e425140a7805a2d24043cb4f10122cda042c02d0e5e25540a7878f0a6613fc039c5a30bba111c1d4406f8b2a112a01cc085006601cc0378039079a021c28d84d70822147c14d81e11831021e01680a6810b00cc039806f0072021405782eb0b32021c5fd40af80de00e40198073010a146c26b84110a3e01dc5fd8401180101de2088533094a154c18e85990fb2019405782e70dce266403b8160815f0c742cc87d900ca1a9c373826705a901ce05782eb05761c4415e85d104c225341838073069e03e418f40af815e01bc01c89d303c22f5a057c033007201bc05782050ece1aca057c06f006602f426b84110a3e0fa4267830d0b1a0eba037c06f015e00e2053c0670a6e0f1c2d0884902d101be3cf806e810f1c442e882eb129a0c1c13080a70cb501ce1a582be80df00e4019806f00e603d404384a91941021e18e85990fb2019435382e702b2046c26b84110a661b9c043816082371ae43ab40f597ea01ce01c803300e6021629b841109ae146a039c06f007202142c484cf020a11641dc83d900e6297205ec51b0071021603785890066133c18684a10a3e00e40828c4b03060f02039c327077e2092037c9dd007300cc03780bd01ea0e3c01c83ff08aa1544102808500e502f603780f500720ffc0198105040a0e3c04280bc80df00e4019811b00de048207ac03301ea049409782f500e504be0168c02824b03d401c803302360486016827b17f1046e019809b00720ffc1e4820481eb00e41ff803300de041410280f5005a32b4042c7110ba216ac161808481eb00cc17a80bd805a03fc5dd406f807200cc037809b04f600b407f8ba08137019418e85990fb2056435382e7010e0ef40b340878672012403bc2070e9101be01c806d87fe2fd201cc033005a00e4606806d00de01da039c02d182501be0168565182501b60168809139e2fe201cc033005a01cc01c879f196d00e6039806d071e00cc0168039037614dc03384a7095602144a5806e810b1044253850b02b21c44175894d0c52135201cc02d010a00e4329816c810b00b40e884a1099e01a429b81050646314c38882eb024a2532039c06d006601cc4e7802d101218dc01c853700ce129c4a584ab00df070c20c406d806600b4036806f181a00cc042807780ee) (ReplayFast.packedGroup 6 0x2540a28141041e012418c82bb06ae0d5430082310297018409e4145859a001403d85c7002e00e404a8239049608b402488ed18522374598874518a904f61d9812d91ba067a03dc07b020601ec43c8bd480f721e403d40cb801e0b1a063c0b3150902861648210812b17041648213039901f62e585c7002e1a341f181e90f7215242698383115501ee0028c56809f171c027801b03b9017634d8538808b134c02283b080730f8420683b0800b017403e80ad000a0c7430086a706a21684024824b11d609dc0ce400580fa02b402e802d00f6028409e853700ce1044253896313d2158425583e102c609cc1ba8005018e00e464687a3159500e62538517005a15b40a58419019609a456c8a8f153e285c342826b025a1d62002c0ad07c2003c04a8039000a1704025413d80f600b4050805d02b6129c28f813d191a325c6aa8aca827b017403d80a1005a01f4056856102b61ab409e81d108ae073c25d814482b701f4056805d07c215840e8815b05e620f416880030c5623b40bd415b805a01ec255807d00ba07440a2c145057a077a0a2c0ad05720adc18d81bd02f504f60168bb901fe3042050c5c7002e061415e80e505e601ec01684ab03bd01ee03e807b0b8e005c07284c5014214dc03387c708220eb4021c04308310286050807b0aee171c00b80e509820bcc3b98185059201f405684c5028a1be41f783ad091e17a40f6820f00920d4418d813c828b171c00b805d01ca130401684d709fe011437683ac814301ec2f6869680f701f4056805d005a01ec29b8067082215841ba80a1018f20f4168864b0ebd01ee03d805d10f2031c0a2807d015a0174397809105e6000c476883d05a207440bd41459926327c56e8ad0818f21e403d807d015a031c5ff80ff174d031e41e82d10b8a0e342b085ed0ebe19242dd40a1882215b426b814b097e106203dc61700fa02b402e802d0b8201ec29b81bb00ce1044253856d12c6142c255883107c2052c0b1841908e2031c02583fd113e063c0f882b680f707ac03d800f10f2056c217827480f717040c282bd037a01f4056805d03a2081c03d84ab094e12942ff815d038a12ec144407b8c2e1704312865703ea028404a807b00e208540e282ab028a1bba103c5c1103907d64008b9f044e110a0f5c05d03ea003c43c81eb159107d61c685ed16e201742e0807d015a07440fa84ab094e129428f85ff02ba207453e829b1599057629985c1030a0b24056802d00be23b427f86c10092168c0ae820f0e9611a40e58d4501a507d62e081f483d72a341138a1482f70bf4177816f06f2097a056c2cd0e4d01f603e802d11b6090c03ec0ad00fa005c2e38185057a039425582f30a0e2062056c07d0b8e005c07281eb02f601a425080ad0ed2256a0bdc17b00fa005c1798101102e2e9a0fbc017040d07d60c281f1857a141a0f5c07d002e0bcc0bd80ab01bd05ee03e8157802e082206fc101177d01f603e815701be05ec59884a10a3e133c186802d0b8222542c68c5282f701f4016815718860174555842916f2037c2e0817b18a220f416882b90d9a0c64078839f009103c6125820f11fd01f606f80f1136a01f20f0c2c9009103c60ab80df0b8203c40f58b31099e12840d688950d9a0c3418c81e10a3e163462c41eb81e2037c0f8805d02ae07ac56e8aae81e3037c2e081f102ae03c459884cf0942225428f830d0bd601a401d858d14b907c60ab80df03e207ac62441f1895201dc59841578486055c06f810101d220f42e282d105ae0ae436683190ac2235c024824b090623fa0f0c2d103c107ae2e0883d05a20b5c15c86cd03ae0c640f681e191fe092c4e1878882af037c0ab861700fb00b42e088890e9a0b34164804906320aec26782e900fa267c112415780ba037c2e0815703c204044008a3b099e128444a830d0a3e163452041e182022b740958a0e82af037c078810100ee2eb2078c3ff0c2e201c03e40df84f6037c03882391a0103a60828b6c81bf037c074802d11b503a612180df81be03a44008a4281d3241406fc3eb020a04044008a2e8117041446a405d83a2004c02e80590116171c072843f030a130416682c901be065c1a8831b02d214cc1f8868f017d037e00981f50026171c0c282c9059a20ac18481eb01bd027602c801313c20c7436683d10b3224d40c183550091022e00982f300ba027412c82250a6605e42ee85110115027602e801305e6027411285370a6605e40e8801300ba21cc01680270b8203a4166818481d3017402c823b06a223b418d82bb05ae0d54110409d80260bcc0e8805d10e600b40138909049209540ab80e90a6e14bc0f0844105ae03ac04e405d802601742e38185059a0b24117828704a2016c4a880e10d3200d4156804903e20c6413f89348143141c534405d80260744050805d050e05fc2678251121e07dc164831904ee0a7c14540a180260bcc133828702fe094402d82cd022608bc03e822901e2028427584f10c9d0a265d1876715d10a1e43c827b87d203fc0828b7484eb0e641ca84ab0f520f6414c8a6484cf099c00982f3045107160168c8d038a323a137cba101fe2fe2133c879002617040c282cd04760ba415d8319005a0a441338a53100230ea133c10507d109862da86150bc5022e02c8889042a01c4164805304aa022c47642599212092412a80708493))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9c2b540db805a06842e481970f5e06f42de8661129a07e44f784130526047c06d4197834207043d98005032a21e40cf8b7b1442069c386819715d1069e0d081c10f6621e40cf8923161e1a140e98005032a2cd40d38983072206c43db8b38833f248c30b81a103821ecc00281dd03520ae43ec830d040a067c28441dd838216fc12b88950409074e4918617034207043d98879000a00b459b8257162507060c3801c8343074c1ff81c1039a1ecc00281dd040a06843d788470a5610842848047061a06a415c41dd83ba07040e687b3000a068412b41dd83a607040e687b3005a21e42548b3683a707040e687b310f200b40e98b37167e105c57e41d3838207343d981a10f5e01dc0168b551692105c58141cd8ade00720d0c1c1037a26d40ca81cd0342074c5778a81048e04040db87e10409074e0e0854b005a074c2548b4083a707042a5802d039a06841c081510aee1e1c53f8a8308a21a4c213889a834307044da8195034216f40de805b03a60ae436082bd1276207c11841d3801a016c1898319063a15840e7824d1105073e02488d706b107360de84a10a3e133c18683dd0b1a1fda0e0c1cd03821eca0e6c02d003a228c0d085cd040217040e5c3e5038a087c2ee849307fa21340a041c58df61f7c33841c1805a001443c8195038a07045bd8a20838b00140ca8b7b14490706002819516f628b440484a9144d068600e81bd034220f20dec1bd0f6621e43da41bd88ee00720d5c7850c6506a615e81a7805a1ecc34285070956129c252851f09ae142433d830d05760b5c0d38b331681069e28384ab094a129c28f8509061a0aec16b86850cf6135c0168005032a17645998aec833f147c2504197895618e20c3c8a305d61c440f282ba830700c40bfc5450d9a228c55b417b8e8e2734092866905c619420b8c1ad0bba144402940f980221a8421b804681ef261407c40b780c2287c23180b7130a107c29d83cb0af203dc31e4163921e0c2c136415d871a0a5a018c0310039034602f80d082b7041c5224159820e261a0a5c103173905265cc814581fe2fc209ec41d0b16106a096c2f70839049627587fa82371f9c26187fa8233332c576408b81162d9c0808bce822700140ca411182e212f207dc62110d503c608189f881b7128c4db40c78b920aca060c10714a100e611a8038813b0c0c2f440998c321774434409583821e22040c663098618b203fc5c505a6084c0e4407d89ae197a03dc5e90562014a03ac11707c61522036cd050982044455d843913ae1a8c4ad80eb1261017602b8098809b004c0ac404b842a170408c801b009501162e0820f03960aac1f24039935e2752002c00500f603c416885c5107a0ae418c83130092235c3368785115900d618e8448800b01ec0028039006a278403e8044806b01ec02e874d014200d402686cd10da0122022c23511ba020201ac07b00ba0114007825100b60dec06086cd0b72044c01a88f0808b0274022405d807201ec002807d00ba01b403f80750212040c5bf8461150d01d6040810117862a4c51e8af101b610bc03a814907d902065568b7d0102315203fc5eb0c021ac435b835b111e357c373853503a501b603d805d0bd601a401c800500da03e403f80f90bd601a40818109146200ec5bc407f80fe040451e803b176d01fe0c38a5880db01ec4c2805d80f601f4026c039000a013402e810700d9013603d807d009901b602e81030212031c598405d80ba04045de8843152501765988b7d10663152026c07f00b900e601c807b000a171c4f08902807300e403d8005009a17ac1bd8045120601ec05086cd012a09dc0ee404d8072028403d804d01821b340f68197063224d413281d4809b00e403d8005008a01344958045000a211456a8cf7195d0136002807b00da011405080fb0e62214c02640fb846a04b2036c00f00f60e1c11540458e9a01143004039807208d403640958d9a243c3cd824b09c100e603d807d130a00e203ec01304a2016c366807d0b622784357823302fe0a7c0f0407d80b61b34128801307a2030404e8113055a012418c8855126900e6036803900f601f44f0884480fb01b401c807b00fa211403fc07f04ca33942cc407f863a11fc475407d80f6211402ec31d00ca18040c180458d9a0c742cc86a712f100e603d80050b8e005c01c825100b625441e886cd013a0514415820f022603ec18c8277126900e600285c7002e011403e86c900f601741668039029608d203ec5c7002e01ec1278005008a017401c814b0472040c0848a8716fe1d14598406d80f601f42f5806d0b820dea036c07b00fa17ac002807f175e0404623831d0c021ac435b826506b60764447806c80ff01ec03486cd071607442e38017034e06a41258095112a012418c879b04ee265403f8d2280fb0014612807b000a171c00b8125012a051409e80170b8e0e1c03d800500fa32d456b815b19ee08e429488eb023635720adccb519721d1456b414b863a01940b34125802e171c03d8005012a0514092813d867a0304128805b059a20ac04e8319022624d413f8890824b005c04a807b027a159c364820f049e012418c81ed024905162d183ef0a9104f60a2800500f6171c00b8387027a06ac6ae814b001504f60a282cd000a01ec00b80950496012418c8175057604f41aa8236828b0b34002807b002e) (ReplayFast.packedGroup 6 0x18bc5bd8a3c8047008c0188065000a065402d8b2107fe01d45d58343147101d6018800503e6024c0da82d7057a357c09f4023806200140ca80650766149c018829b00b6008c5758b7b14ad008e018805b07fe00140118109040a04dc5f28bed07c62dec51b405b8062149c14d8d5500b62bd454b800916f6290202dc5271aaa0a6c440807500b62a3c5f68a0e80b7016c4f580091472109c36f87f880eb00c42c6830d01261a0416b8b1080cb01d4590806d006200140ca80750b9200c40558b7d00ca03a45d785bf0fae2bc457182db147903a6018829908a20dbc56e8a3d15260024578812716d501d6018806d000a065403a8bb70b922dec51e862f003e039c5d7807798122a4a03ac031000a065403b8527053601d457680e906862dec51c40e98a4e2eac6aa8b7b151e002451c40758b9200c4002819517da01d45bd8a3714360a3c011840880eb172403685bf07c62f94000807480ef01dc0368031000a06545db8bc30b9219844328a3d129a07cc42540778a4e00c414d8005032a01dc1a180e917722bb451c806103e61c3c04981d504720b5c13280c7046103a62e483e302862f9401187ae80ef149c018829b000a065403b8bab15d62ec45f68023146e231c0c9407780ee1fb45dc4077806200140ca8bed00622dec3f68a3e80db03a403b8055005a01b408c8bb909da2eec5da87ff03f10466074807700aa048c08c873f14762efc5e089ef0b9219843d581f909e213ac4a68139098e02fc17480f300920c4c3de4119879e01b6074807700aa01b40168bab17622eb45d9880713dd03a603b812300da00b4074818d175503a6016838d006203a45da8787151e046466b8b6681d300c420b87c316d101de4048055094214dc07485370bd60e341a2848916dd0156091806d005a04c45d5805500ee2ed202ac02d00620e343c38a8f0232015467f413180da04c403b818d89522eb2098c031000a065430b812300ee02e43e18a3b152200240628bf516d102e6123842f0f4606dc30f85fc80db00c4002819500da04c400880b8826301b4018802d071a16fc098802904560fdc023870d0842156c0cf818d0b92111c24785e303da237c06d419f838203e20c6c18d14ae1dfc577418d923e2f0413e8bb4826301b40188005026206520c1c183141d04c601880b98b7e00b405c813102ba2dec5208a3904fa286a098c0310bd62dec0988a1a817300c403080b916f6283a05cc5bf007e00c405c85eb16f6060e51f8611147502e6016803102ba11145208a39082e28ba036c06d007e00c400281950306011c38680b9084212ac48f8bbf0c3a141c0d888de830700c403680a501c200b44b24131805a28e43b38a3a80db036c0188005005a00542df805b071a2b8c0368123023228bc20b8105148204c41024123806200140ca810b96f600c2073c05b01cd03a60748b7e80ab09c422a80550c16154438581230ae20d1c0c6810b0da5026e38c835310ee104201ac5950b4605e2018c031006a026c1738319057500c6018803480e701cc2e082010b9a0f94458819f109901ce2e08073073a22c410f4035806a06f40818035028905b6214816c806b00b401a87b082ff213c37a4035837e060c0bf85eb006907360048ac6835326fc119417f82fe060c0d441c7898618cc28784a4838314c41a4846c82fb14b42d785a302f905fe24c81c102fe00ba039c1fd0b9a01ca0e0c4cf063a1b42022c2010089064e0168518831716c413041178b7e045a0b4c3690381059e00481cc818b007412b40bb8b0615fc1cd40598a3a062a005cc8304361a4c05d8241157e266c00981350d0a19f433d830d0622087428f8c3100b205a40b3835f06821c7c420800b018a036205dcc830d26071c09a868505f202ec3d98c310cfa19ec02f830d0a3e05a40c986c0838f0b440e3406f80d217ac22f8295070a23d42aa806e82fb05f43f341dd997e32cc53b8227178902462c8809083a7008400e41c186ce0d5c1ed41bf89521bd20decb99020e2d82039c39d0bc1010637a8879192d00fe26484a7007e132425384a50ae625542e1802d03f213fc2cd8072807f010401f85b505e100fe2e184c9007e01020d4cbf1020a261461a41a794260ddc55f41a196f6298a0bbc1b5036e03bc43c81f3048e28520b6c4ad0731035606a801c82d723ac4f0843b0bc50556024824d02c5053600487b2806b20b439a400d801a01a42f58035121e09b40b5829f06261f6c1454135973603fc5f940ef847e17d203ac14d00e90026004869e81cf0034004800a815f097462f400980120e3401c4009871a068400480af13160e340d089fe815f0e340d080ae801321e400485b902ea0e241c580e701de115422c8c9681df21e41c4838b0fe5039e2dc817510f200241c683890716039c59c8b37093a2cea073c00901de0e241c581510e2d0026004837901ce003410b8bd2815f041c4c5405d90f23132004c00701de002407380cd0326003405782b90d4e01240bb833700b902be00380ef0012039c0668cef0b060e241c5800d02aa05b405740ef8b7205d41c681a1026a0a1409a85b902ea0e340d0800d01de0a0c024831502ee1cb402e40ef800e003415080ef085904d61aa8134834316cc2db829d005d01162e685c1008a0f9415281be833f168c338821e832f228c17383310a42012208fc62b0aba)) (q (ReplayFast.packedGroup 6 0x31a207cc0a301e2014c3d184bb16e903de253842f0f75028e21787bb085e0e5407b842f00a60f6407c8683014629a42fe8239048e01c463540a381f21a0c1ec83d301ee10bc02985fd048e1d0421786830bee18342fe82470472129425380530d9e040407180a3000a01c452f41018ae600b42da897d0bbd03e607b80f100a603e461f84a700a6147c29b8d55193d03e61e9842f005a129c25285730b7a1b3c3ad40f7885e090403c87a301e21264402832d085e0e541eb810d0a9a0442078c10500a604045b1831108d503a60e68a6081cf0da41b8831f0d4d03860298c731002297a06fc6ef02be0ee2064c5e906e60c043e9806d1271031667f80da816f01d416a40ab805a014c13740a58b42064405e409f934a061c0e9409d8006000406b409385aa24e2047c0050e6901360fd804c811709e41408048810b01cc31d408380a6291c4008bf68103008441a406f80a600b464b8acd0f8a2992036c02d0cd618a425284a70a6613fa020c053005a1bd40208879164d01a62d0819880b70dc419783350c5624e202ac24712e9014e02d80550062009c02983ff000a00b4034806f010200fc049806d040a03146618a4a80db0404036408180a600c400283ff0102081402a802d04a6300a040c031004e074466c406f80d2014c018800507fe0b5c2cc820505760c3402a8053005a06e4609406980d20b5c02a803100a60ffc002802d0b320aec102830d0a5614240638c1080d3009c02a803100a600b40498a4b19fe2c040308ae30012300c3c38a9e80cb1f642cc82bd05ae06dc1fc81d880b712a4029405985fe02fc2ee889680ab03fc0114053801a014c018800504ba016c085806500aa29b451d82c11aa216fc12385070336286202ac06500b22eb407f805480b3015402c8031000a0e34008822b018a2fd202ac10b149a019402d805505823014101870c80cb01942ec805a80cb015402dc03100b2001402d87d9057a1a0453980c500121e3456d405b80b200c400280df04090166018803f00a6008c02c805b1962105c602405b804600c4029800513061bbc0f683d319be04dc18e87d90b321a9c15e82cf036e08e40b5405980620014080820513c20c743ec872f049224bc3de82bd059e15840da808103da02fc309814680a7014c016890c80a717ac0ba8037805a022a013c1130061007e15b8773013900360188005032a003401685eb006200140e88027093e007c46180b7065200da013c023001a00c402c802d00d217ac07b8445004e040c52c4037827600e2006c5eb02ea003404540278062074419485eb000a1ac435b813b049a24ec145400d930a00dc03280230062001412e83b300d217ac0e8808f0652009c267831900a601bc052813d0b22164c0c084d1021603c4006824d06b2266402483010c61014e0138037011e00c40e883290ac21284298852d00620744194822f099e0c641d9808500a6027c21a836d098612944e38d7e80a709342de81ce804f0ecc01b808f00b6019401c808501561284298803103a20ca403485eb071600d40138179027a020c2ee81a900a60de449c40ab894214c40b88178811f00dc0328031000a097403485eb0046002404780ab088a032408185d914e9032639d8a6e815700dc2678319062602ac1bc82cb06b20c042de81ab039d023e2f5843d035a128426789cd015617741bc81c30cde17a202dc03700ca016c01c84a10a62133c189803101360c6403485eb011e04940bd89a300920b5c126832b121d023e2d18435104618fc1c2408580d217ac01881d1010a023c2c7838481570c4c18c815480a701a42f5838b006200140e882d506060de418281a900a6009c041405b899e0c4c18c80370bd600c40e887ab0092093448781631382016c01c40a588e210ca037c59d086a04b202dc4cf06260c643d58049049a01a42f584a1045e14c404f8435023500de2f5838b006e0d1402d84a10a3e133c186858d006217ac0ba84cf061a016c250851f00b20194002825d00de008c625842f0732091c08781b680df163455840598202008a01bc0650766016403780390bd600c400286b7027609fc1b8803680df00c400281d1065204ec0374059899e0c4c250852d0062019403489630a0600142f581d1014a036c02c8019118602ac22589cd070a03244878af304c60de449c817d02b902ae26783130bd620b403489630d3a117401a8491151201d413b40598bd620b4034896300360164076845d061d0166250852d0062001422589cd070a01640b840a5899e0c4c18c8031014a02ac33c82b6815700c400281d105aa2bcc1bc828b121d01960118065020202aa032c9e100ca039a055c0ab0062001412e80e1026600c42df806516f62842070c031000a097405580770bd604740708a7b025e2842070c5eb023a067c55640ab815601dc0118031000a097403580e701c2128429880f9015600c4002825d00d6039c0118101021619fc52d40e182020382073c5eb006200140e8813b06ce0dc401b832881c319fc62a40ab8bd605d401f803880ef040c011406580d217ac4678439138a3414070861b08ca0a8a011c06500462f344c2806d007101d62e482e30cce2532032c02300da2ef402dc9850071008e0368031000a06540328023178a016c5db845102522daa02dc5cb00b62ebc0858a3d003e039c03b405b8062) (ReplayFast.packedGroup 6 0x2fa40a680330002014c22c851b09ae04a44d18c788033014c0198069157a00fc2df813503ee0eac5c88d5104b900560108586800300cc00c801d008621e402882e305d200dc0338001005616f440081f9098e130c00a8139017e03cc3de805b009100ae000804310f2014c01580670066097402c8ad10bb22a3202cc06f00650056029806f1429000602188790002014c0158067006609745648247036607cc53180150002010c43c8053006600ac12e82d700ce2b2412381b303e6298c0f6801900a20b8c00e82e9006e17242de8cff03f2131c02c80da80cf01b4035802b0002010c43c803304ba006416b81d916f6019a036c033100200cc015825d00a20004029804310f20b5c016806d0012075c0f6809914d2176451a406d80860b5c062405180560004029804310f200cc12e801905ae07645bd81d703da014403580670dde017c00480c480bf0f4c02f8a6a80cf014c1c68cc7119501460008053008621e400e802d00a20dd41544051808621e4029803305ae075c0f6801d07221bbc02883d301e22b4c02fc1530d260ed432188930c0d0146019805300de2a9a021c01d000200cc00c8053008631cc5f4805307222362021c0330056028a00ec01900861bd4000801d006600ac12e8709009700cc0298c730256297a021c01d000200cc015825d0032014c43c80410f860682020c05310f20104647401d8032007437a802b0066000412e8709006b014c63980690862053200ec00100a621e4019801d07a6037a00ec38d00a617b400a8345003200b400e8301127218a403689f0803b0b5c0eb81ed13f601ea00ac03305ae00040eb81ed002a00d4171801d027201ea01ac0190056012c000803505de0de41808674802b0f4c2ee83bb09ae208a000c03f0056014c00c85bf0096000443c801502ba17b4021827a806f14c448d4015807e00cc015825d00a60064025800110f20b5c36082ef014a0de44a783010c1e039c0ec8b7b00ce017c3b380db006e005402840678b7e00cc0dd807d0d51017e4b8841717f5014601f805307fe1d9c06d8cc302ee29a4160818280970d9c1b482e901250006019802b04ba00fc00c81350b7e014c000815d0bda03740778d510e122e42021cabb022e16fc0ae82e30b9224bc07b80670d5214dc05f819d0c96030c1f7835c800316fc00c80530d820bbc0528379129e0c0430780e700022aec0dd833300ce1aa429b80430bc900060198019005a1bd43b387b300be00dc0008015012225b4239809c806f16fc00c86a101ca131401b83ef0ad2032415880d2806f00cc30a86f913ce17a2015c0190b820014015803f03ee04d2015c5c1000a006401586f500a200dc0098185059a08ec17482250a3e33140194037803200ac02880050dea1704029807101ea00dc050891f00961eca038c03300d204d40548abe80a3001401986f5133626d422880370d8a2afa01bc03301ea01bc0d3402b8b820064015803705a2014403f893880d3014c639806f1579015e070803280a30b441798095060224e201bc019000a014439a81bb0a6e00dc0c7841080a3253c107805100ce02b429b804906a2030a028c019011d00ae00280190b920b8c174802b003a00dc1078049015a1cd201bc5c1005a17942f0814f0bba124c03883fc8057014c168811f0572016c18f401d831e1994411401980a600b404f82e705c2040400e81d3022a012401b82b9014a00ac01f85bd01c6014405381c70bda216403189d70032033c4a380eb03b60ff40c5402b813e00dc15c80a505ce0b84080801d022a012439381d3006609740e28097011200ac0f6820b043200d402b844d02e600cc029808302520ee41118c948057007408a809f01ae007408a809f005602ac2d880630e8e00d403489cc815703c4102403785ce0b8404f8101003a0454024803304ba0af416781c5012e089401a8615036a07b401b85e907f605e42b98822812f027c17081c50202007408a81d305ce173401685bf1016025a015c1670055022604f82e1038a040400e811503a60b9c2e681050416042a019c03301f202e2019c0b9013e02ac05c8053005a0b84080803302ce0c9c39286da80d318542ee85e880a3082c193880b02ce0b9c17081150092014c2de80e31332029c09c82ff038e17b40288963017d00ce05c82e705c2040400e81150092074c0298033007e16f4071837d1332029c03481c70bda216403189d70032033c0758089139a1062019c0b905c2040400e811503a60b9c2e6802d038a00cc2df809784b60694082821901a203f407b80690dfe015c03189b3012d03de02981650bd903462df859507de02f445085df075a1dec24b80d1069900ce05c82e1038a040400e81150066035e01a8037805a185407b85e8806700b405c82e10202007408a82e7009207b401b8727057a06d4019405781a6035c02b893e821707140828219021600d444f410b805a17741fe8487092a165435241058d760f92080c5cd005a17042b7820108ee072a07cc5cd05760adc06ac0d50592079207bc5dd07f902e60168053017209ba048c02d094e10444f480bd0a160bec18a8090817300b443c87b081471c2412e406f80de0904051842f0c3901be07b80f90a6e147c051842f00a601bc08080050f0e02e46344101880a1bd2037c0f701f214dc051806b00a61e1c05c806f0ade))) (q (q (ReplayFast.packedGroup 5 0x22c0cb81e2802b0004018802f010e081463b84b91589002e000800d10f2002c00a8c9914ce002400c8c91198609ea00cc001159e2b7464e40158016003400c8015003e00045388a7708a204a4527401f800201845718c248033000400c8c3300450066427801580022f42005c00d00ee21e400a887b10f20e3c081800a802b21e4504887903a2042400c8cc31221003600a801f10f200ac43c800d12a500ae000800d1949007e000801f191600ac53b401f803e032c060401f800200bc0a54015803e00b400a8103020e000401780af148a00c40048b910d7e2a2a00ac029002a00d40818032806b0b1c0ad4033801e28ca00ac4dd0daa0052016c001190200040188009058e003c017808718ee1afc562402b8ade00ba014c0010815007e0008879003e003462b401f801a0172005c00b122230ac005401d800211dc0174019985e0014102400b974a000600082bb056e002c2e680d48017002c0298019003a00fc00f8879008601043e18a62803f00cc00082b7003a0b4412e803f0016006437a84f50095007600c801f003a04d200fc03310f212a4014400b80a600642f680010a020adc005803f0d2e011c1fb80110d42007c16a8993009d007e1bc877d003d002e02980190bda000415d8501056e0e340058075018e2dc416a402980a6007464f400b805200ac00082bb061a00cc016800b01620972016c033003205fa015c01900521bd401a8032805300b400085010ac200640198053000a097401480db01b205441388459105200cc22c8001056e0af40db85f10c1100a643c8053000a00cc014838d001200ac663815f0d8a323a015c03304ba000415b82bd00a606dc3e180548033006401580010576031c01b80db00661164138887900a60d8c3804037803200ac021803f00020aec06380370079010e002803316f6097201ec00510f2014c0d1803304ba000415b82bd05760c3447e8a6314d606d437781b70d2616341c881ed03de0f541eb805f048a19f42a38a530a4a0b6201bc06300020aec01580c7007e1404029802d0012006c163837512c626e418f836b06a203344a389df007a03b43bd85e9017a19ac4e6402b803200140008501056e02dc00e803310f2014c653841717fd007600082b7057a0aec18685070fa2142200cc01900020aec1868189003200cc00082b7057a010c019801900020adc15e8135006e00ac00c8001056e0af415d8157003a002a015c7b3003200cc00082b7057a0aec186880100561a4c33e8685026a010e168803799a60972015c001056e0af415d803300de03a400ec5c9129a031c32b88fb0269006600082bb0136014c00c80dd00ae) (ReplayFast.packedGroup 4 0xf641cb80fb095e0e5408380ff0852003c5de4027840205bc04f847700e5001e00380808047027c45182010b820e8c0e482e7059a0114024401f940a0004612401b832a006c0ca800502b1006e0008005173200040028144802721e400940198002319c64040138026005e0138001007201940184015804a174c05d81690339002e000802f0402170400b83b70ace0504451809f0a82002c022825e802731340008c56802305640008148801f00a4031803b002100360008038800f16dc2d98007001a0b9c4b4400d91460e84166804c8017004c2a0809f0109002600a800f002a0064004800b0062013c006800b0dea006400a80090022006c4da81350dee1cca00dcac118f626d40b681348033000400a8009001600c4017801918ea2b0435f8c5e8033005400680110032330c09f401980020034005802f0dea004400c80e90166320a00cc001005e0044006800b11021bd200ac01100160054000802f02b50056008800b02b600440068021035e0054106837e802b03044408c8880230004005800d1902000400480310022003c37a8c77158a31fc2148015010e08f403c8399021a2e6200ac00118fe26d442e8398801f0004004802f016a003c00c4011800200446618009002a171c00c86f5158a048461a40198142006c0ff83c3085a)) (q (ReplayFast.packedGroup 2 0xe00b8001004a20fc1bf8003040217042e988a3013e11dc1f2801500460a9404688b902c200e2003c01b032a007c00788a3000e174c374847c800f006c0ca801f001e001c04f8001005220f400483d9072e1f1407d400f804e0b4401380071146008404f82e7059a022c0fd81e7130216d400080090052) (q (ReplayFast.packedGroup 1 0x40028149000f005c0054003832a006c00f8003000200a42b7809f003a00641ec8397095e041c3b881dc8007065400d8007004a0e2400186c30019) (ReplayFast.packedGroup 0 0x4c0088003000200ba001c1af00060654002800702b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30698 : (runProg 6 (evenMask 217) (s30698,get4 s30698 0) p30698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h55 h57 h61 h74 h75 h89 h116 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u125 := (R u61 Z3105 61)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s30698 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5507,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1019 116),Z6604,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z7341 u75 75),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,(R u55 Z2796 55)⟩,⟨⟨Z282,Z5746,Z282,Z282⟩,⟨Z1191,Z6893,Z1191,Z1191⟩,⟨(R u48 Z2048 48),Z7594,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189)⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5992,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1446 96),(R Z7059 u75 75),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R Z2241 u75 75),Z3763⟩,⟨⟨(R Z723 u74 74),(R Z6226 u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1656 96),(R Z7200 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2435 112),Z5189⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5560,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6736,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1924,Z7398,Z1924,Z1924⟩,(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨⟨Z298,Z5805,Z298,Z298⟩,⟨(R u96 Z1232 96),(R Z6924 u75 75),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2110,Z7665,Z2110,Z2110⟩,Z3264⟩,⟨⟨Z522,Z6052,Z522,Z522⟩,⟨(R u32 Z1521 32),Z7086,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u61 Z2303 61),Z4733⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6267 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1753,(R Z7229 u74 74),Z1753,Z1753⟩,(R u112 Z2480 112),Z5286⟩⟩,⟨⟨⟨Z181,Z5586,Z181,Z181⟩,⟨(R u54 Z1105 54),(R Z6762 u74 74),(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨(R Z1971 u118 118),Z7432,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,⟨⟨Z341,Z5830,Z341,Z341⟩,⟨Z1327,Z6962,Z1327,Z1327⟩,Z2164,Z3397⟩,⟨⟨(R u9 Z619 9),Z6121,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1561 96),Z7128,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R Z2347 u125 125),Z4900⟩,⟨⟨Z926,Z6362,Z926,Z926⟩,⟨Z1797,(R Z7270 u74 74),Z1797,Z1797⟩,(R u116 (R u113 Z2552 113) 116),Z5417⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5709,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1146 u118 118),Z6816,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2014,Z7493,Z2014,Z2014⟩,(R u116 Z3080 116)⟩,⟨⟨Z377,Z5864,Z377,Z377⟩,⟨(R u89 Z1388 89),(R (R Z7037 u74 74) u75 75),(R u89 Z1388 89),(R u89 Z1388 89)⟩,Z2205,Z3564⟩,⟨⟨(R Z665 u73 73),(R Z6176 u74 74),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1624,(R (R Z7175 u74 74) u75 75),Z1624,Z1624⟩,(R u112 Z2388 112),Z5030⟩,⟨⟨Z979,Z6456,Z979,Z979⟩,⟨Z1846,(R Z7312 u75 75),Z1846,Z1846⟩,(R u116 Z2676 116),Z5476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5529,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 Z1024 116),Z6644,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1899,(R Z7359 u75 75),Z1899,Z1899⟩,(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩,⟨⟨Z286,Z5759,Z286,Z286⟩,⟨(R Z1198 u119 119),(R Z6903 u74 74),(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u112 Z2064 112),Z7615,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3203⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z6020,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1457 96),(R Z7066 u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2261 48),Z3859⟩,⟨⟨Z742,(R Z6243 u75 75),Z742,Z742⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7206 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u48 Z2458 48),Z5220⟩⟩,⟨⟨⟨Z141,Z5564,Z141,Z141⟩,⟨Z1072,Z6741,Z1072,Z1072⟩,⟨Z1931,Z7404,Z1931,Z1931⟩,Z2988⟩,⟨⟨Z309,Z5812,Z309,Z309⟩,⟨(R u96 Z1241 96),Z6936,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2135 u73 73) u121 121),Z7733,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z531,Z6070,Z531,Z531⟩,⟨(R u32 Z1533 32),Z7093,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u61 Z2314 61),Z4751⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6288 u75 75),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1759,(R Z7236 u74 74),Z1759,Z1759⟩,(R u112 Z2484 112),Z5302⟩⟩,⟨⟨⟨Z187,Z5649,Z187,Z187⟩,⟨Z1116,(R Z6769 u75 75),Z1116,Z1116⟩,⟨(R Z1975 u118 118),Z7450,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3034⟩,⟨⟨Z345,Z5834,Z345,Z345⟩,⟨(R u89 Z1335 89),Z6972,(R u89 Z1335 89),(R u89 Z1335 89)⟩,Z2170,Z3434⟩,⟨⟨(R u9 Z625 9),Z6132,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1580 32),Z7137,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2352 48),Z4916⟩,⟨⟨(R Z931 u81 81),Z6376,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1812,(R Z7294 u75 75),Z1812,Z1812⟩,(R u116 (R u113 Z2603 113) 116),Z5427⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5721,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1160,Z6826,Z1160,Z1160⟩,⟨(R Z2024 u119 119),Z7504,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3088⟩,⟨⟨Z382,Z5870,Z382,Z382⟩,⟨(R u89 Z1399 89),(R Z7041 u74 74),(R u89 Z1399 89),(R u89 Z1399 89)⟩,Z2217,Z3619⟩,⟨⟨(R Z670 u73 73),(R Z6188 u74 74),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1644 96),(R (R Z7180 u74 74) u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2403 48),Z5062⟩,⟨⟨(R Z986 u81 81),Z6468,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u116 Z1852 116),(R Z7320 u75 75),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u116 Z2680 116),Z5480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5538,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1029,Z6716,Z1029,Z1029⟩,⟨Z1906,(R Z7367 u75 75),Z1906,Z1906⟩,(R u55 (R u54 Z2844 54) 55)⟩,⟨⟨Z290,Z5789,Z290,Z290⟩,⟨(R u32 Z1209 32),(R Z6909 u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2071 112),Z7645,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z3208 u118 118) u125 125)⟩,⟨⟨Z471,(R Z6034 u74 74),Z471,Z471⟩,⟨(R u61 Z1486 61),Z7072,(R u61 Z1486 61),(R u61 Z1486 61)⟩,(R u112 Z2275 112),Z3863⟩,⟨⟨Z749,(R Z6248 u75 75),Z749,Z749⟩,⟨Z1723,(R Z7215 u74 74),Z1723,Z1723⟩,(R u112 Z2472 112),Z5233⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z5574,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R Z1089 u81 81),(R Z6749 u74 74),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1946,Z7413,Z1946,Z1946⟩,(R Z2995 u121 121)⟩,⟨⟨Z329,Z5816,Z329,Z329⟩,⟨(R u96 Z1247 96),Z6944,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2146,Z7746,Z2146,Z2146⟩,Z3333⟩,⟨⟨Z590,(R Z6104 u74 74),Z590,Z590⟩,⟨(R u96 Z1547 96),Z7100,(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2332,Z4822⟩,⟨⟨Z894,Z6312,Z894,Z894⟩,⟨Z1763,(R Z7254 u74 74),Z1763,Z1763⟩,(R u113 Z2507 113),Z5309⟩⟩,⟨⟨⟨Z191,Z5679,Z191,Z191⟩,⟨Z1127,(R Z6777 u75 75),Z1127,Z1127⟩,⟨(R u55 Z1989 55),Z7458,(R u55 Z1989 55),(R u55 Z1989 55)⟩,(R Z3048 u121 121)⟩,⟨⟨Z349,Z5848,Z349,Z349⟩,⟨(R u89 Z1342 89),Z6979,(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R Z2184 u74 74),Z3460⟩,⟨⟨Z634,Z6140,Z634,Z634⟩,⟨(R u96 Z1601 96),Z7145,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2364 48),Z4931⟩,⟨⟨Z936,Z6404,Z936,Z936⟩,⟨Z1817,(R Z7299 u75 75),Z1817,Z1817⟩,(R u113 Z2616 113),Z5453⟩⟩,⟨⟨⟨Z263,Z5728,Z263,Z263⟩,⟨(R u55 Z1167 55),Z6849,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z2028 u119 119),Z7544,(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3101⟩,⟨⟨Z392,Z5942,Z392,Z392⟩,⟨Z1413,(R Z7046 u74 74),Z1413,Z1413⟩,Z2227,Z3660⟩,⟨⟨Z694,(R Z6200 u74 74),Z694,Z694⟩,⟨(R u96 Z1648 96),(R Z7188 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 Z2411 48),Z5101⟩,⟨⟨Z991,Z6540,Z991,Z991⟩,⟨Z1857,(R Z7325 u75 75),Z1857,Z1857⟩,(R u54 Z2749 54),Z5492⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5554,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1036,Z6723,Z1036,Z1036⟩,⟨Z1919,(R Z7375 u75 75),Z1919,Z1919⟩,Z2958⟩,⟨⟨Z294,Z5794,Z294,Z294⟩,⟨(R u32 Z1218 32),(R Z6917 u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2083,Z7653,Z2083,Z2083⟩,(R (R Z3258 u119 119) u125 125)⟩,⟨⟨(R u9 Z513 9),Z6042,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u89 Z1503 89),Z7080,(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u112 Z2285 112),Z4512⟩,⟨⟨(R Z773 u75 75),(R Z6262 u75 75),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z7220 u74 74),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2476 112),Z5263⟩⟩,⟨⟨⟨Z175,Z5580,Z175,Z175⟩,⟨Z1095,(R Z6755 u74 74),Z1095,Z1095⟩,⟨Z1957,Z7424,Z1957,Z1957⟩,Z3005⟩,⟨⟨Z333,Z5825,Z333,Z333⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6951,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2155,Z7779,Z2155,Z2155⟩,Z3341⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z6116,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1557 96),Z7110,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R Z2342 u125 125),Z4874⟩,⟨⟨Z920,Z6340,Z920,Z920⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z7262 u74 74),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,(R u113 Z2516 113),Z5389⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5697,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1142,Z6786,Z1142,Z1142⟩,⟨(R u55 Z1996 55),Z7486,(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z3055⟩,⟨⟨Z353,Z5856,Z353,Z353⟩,⟨Z1369,Z7006,Z1369,Z1369⟩,Z2197,Z3512⟩,⟨⟨Z652,Z6164,Z652,Z652⟩,⟨(R u96 Z1605 96),Z7156,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2378 112),Z4977⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z6420,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1822,(R Z7307 u75 75),Z1822,Z1822⟩,(R u116 Z2670 116),Z5460⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5741,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1180,(R Z6885 u75 75),Z1180,Z1180⟩,⟨(R u48 Z2041 48),Z7576,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u61 Z3121 61)⟩,⟨⟨Z403,(R Z5968 u75 75),Z403,Z403⟩,⟨(R u32 Z1432 32),(R Z7054 u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R Z2237 u75 75),Z3759⟩,⟨⟨Z706,(R Z6206 u74 74),Z706,Z706⟩,⟨(R u96 Z1652 96),(R Z7193 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2431 112),Z5146⟩,⟨⟨(R Z1015 u52 52),Z6572,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1863 116),(R Z7334 u75 75),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z5501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5508,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1021,Z6620,Z1021,Z1021⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7353 u75 75),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R u55 Z2797 55)⟩,⟨⟨Z283,Z5748,Z283,Z283⟩,⟨Z1195,Z6899,Z1195,Z1195⟩,⟨(R u48 Z2050 48),Z7595,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3158⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5996,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1450 96),(R Z7060 u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2248 48),Z3764⟩,⟨⟨Z724,(R Z6228 u74 74),Z724,Z724⟩,⟨(R u96 Z1657 96),(R Z7202 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2436 112),Z5192⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5561,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6738,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1925,Z7399,Z1925,Z1925⟩,(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨⟨Z299,Z5807,Z299,Z299⟩,⟨(R u96 Z1235 96),(R Z6925 u75 75),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2130 u121 121),Z7670,(R Z2130 u121 121),(R Z2130 u121 121)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u9 Z524 9),Z6056,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1522 32),Z7087,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u61 Z2309 61),Z4736⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6268 u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1755,(R Z7230 u74 74),Z1755,Z1755⟩,(R u112 Z2481 112),Z5287⟩⟩,⟨⟨⟨Z182,Z5597,Z182,Z182⟩,⟨(R u54 Z1108 54),(R Z6764 u75 75),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1972,Z7444,Z1972,Z1972⟩,(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,⟨⟨Z342,Z5831,Z342,Z342⟩,⟨(R Z1329 u25 25),Z6963,(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2165,Z3399⟩,⟨⟨Z621,Z6123,Z621,Z621⟩,⟨(R u32 Z1574 32),Z7129,(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2348,Z4903⟩,⟨⟨Z927,Z6364,Z927,Z927⟩,⟨Z1798,(R Z7275 u74 74),Z1798,Z1798⟩,(R u113 Z2556 113),Z5420⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5713,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1147 u118 118),Z6819,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2016,Z7494,Z2016,Z2016⟩,Z3081⟩,⟨⟨Z378,Z5865,Z378,Z378⟩,⟨(R u89 Z1390 89),(R Z7038 u74 74),(R u89 Z1390 89),(R u89 Z1390 89)⟩,Z2206,Z3572⟩,⟨⟨(R Z666 u73 73),(R Z6184 u74 74),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1629 32),(R (R Z7176 u74 74) u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2389 112),Z5053⟩,⟨⟨(R Z983 u81 81),Z6460,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u116 Z1847 116),(R Z7313 u75 75),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u116 Z2677 116),Z5477⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z5531,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u116 Z1025 116),Z6648,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1900,(R Z7360 u75 75),Z1900,Z1900⟩,(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183)⟩,⟨⟨Z287,Z5760,Z287,Z287⟩,⟨(R Z1199 u119 119),(R Z6904 u74 74),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2065 112),Z7616,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3205 u118 118) u125 125)⟩,⟨⟨(R (R u9 Z429 9) u25 25),Z6024,(R (R u9 Z429 9) u25 25),(R (R u9 Z429 9) u25 25)⟩,⟨(R u96 Z1458 96),Z7068,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2269 112),Z3860⟩,⟨⟨Z743,(R Z6244 u75 75),Z743,Z743⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7207 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u48 Z2462 48),Z5221⟩⟩,⟨⟨⟨Z158,Z5565,Z158,Z158⟩,⟨Z1077,Z6745,Z1077,Z1077⟩,⟨(R u54 Z1934 54),Z7408,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2992⟩,⟨⟨Z310,Z5813,Z310,Z310⟩,⟨(R u96 Z1242 96),Z6937,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2136,Z7734,Z2136,Z2136⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z565,Z6072,Z565,Z565⟩,⟨(R u32 Z1534 32),Z7095,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u61 Z2315 61),Z4769⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6296,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1760,(R Z7248 u74 74),Z1760,Z1760⟩,(R u112 Z2485 112),Z5303⟩⟩,⟨⟨⟨Z188,Z5652,Z188,Z188⟩,⟨Z1122,(R Z6770 u75 75),Z1122,Z1122⟩,⟨(R Z1976 u118 118),Z7451,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3035⟩,⟨⟨Z346,Z5835,Z346,Z346⟩,⟨(R u89 Z1337 89),Z6973,(R u89 Z1337 89),(R u89 Z1337 89)⟩,Z2176,Z3437⟩,⟨⟨Z628,Z6136,Z628,Z628⟩,⟨(R u32 Z1582 32),Z7138,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2360 48),Z4919⟩,⟨⟨(R Z932 u81 81),Z6392,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1813,(R Z7295 u75 75),Z1813,Z1813⟩,(R u116 (R u113 Z2604 113) 116),Z5429⟩⟩,⟨⟨⟨Z247,Z5723,Z247,Z247⟩,⟨(R u55 Z1161 55),Z6827,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨Z2025,Z7509,Z2025,Z2025⟩,(R u116 Z3092 116)⟩,⟨⟨Z383,Z5871,Z383,Z383⟩,⟨(R u89 Z1401 89),(R Z7043 u74 74),(R u89 Z1401 89),(R u89 Z1401 89)⟩,Z2218,Z3620⟩,⟨⟨Z671,(R Z6194 u74 74),Z671,Z671⟩,⟨(R u96 Z1645 96),(R (R Z7181 u74 74) u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2405 48),Z5064⟩,⟨⟨(R Z988 u81 81),Z6484,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1853,(R Z7322 u75 75),Z1853,Z1853⟩,(R u113 Z2726 113),Z5484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5540,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1030 116),Z6718,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1911,(R Z7368 u75 75),Z1911,Z1911⟩,(R u116 Z2885 116)⟩,⟨⟨Z291,Z5791,Z291,Z291⟩,⟨(R u32 Z1210 32),(R Z6910 u74 74),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2073 112),Z7649,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u61 (R u55 Z3222 55) 61)⟩,⟨⟨Z472,(R Z6036 u74 74),Z472,Z472⟩,⟨(R u89 Z1497 89),Z7073,(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R u112 Z2279 112),Z3864⟩,⟨⟨Z764,(R Z6254 u75 75),Z764,Z764⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z7217 u74 74),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,(R u112 Z2473 112),Z5234⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5576,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R Z1091 u81 81),(R Z6751 u74 74),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1951,Z7414,Z1951,Z1951⟩,(R Z2996 u121 121)⟩,⟨⟨Z330,Z5819,Z330,Z330⟩,⟨(R u89 Z1281 89),Z6946,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2150,Z7752,Z2150,Z2150⟩,Z3335⟩,⟨⟨Z591,(R Z6106 u75 75),Z591,Z591⟩,⟨(R u96 Z1548 96),Z7104,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2334,Z4825⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z6316,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1765,(R Z7255 u74 74),Z1765,Z1765⟩,(R u113 Z2509 113),Z5312⟩⟩,⟨⟨⟨Z192,Z5681,Z192,Z192⟩,⟨Z1129,Z6781,Z1129,Z1129⟩,⟨Z1990,Z7459,Z1990,Z1990⟩,(R Z3049 u121 121)⟩,⟨⟨Z350,Z5849,Z350,Z350⟩,⟨Z1348,Z6980,Z1348,Z1348⟩,(R Z2185 u74 74),Z3463⟩,⟨⟨(R u9 Z637 9),Z6144,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1602 96),Z7149,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2375 112),Z4957⟩,⟨⟨Z941,Z6412,Z941,Z941⟩,⟨Z1818,(R Z7300 u75 75),Z1818,Z1818⟩,(R u113 Z2617 113),Z5455⟩⟩,⟨⟨⟨Z267,Z5730,Z267,Z267⟩,⟨(R u55 Z1168 55),Z6860,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R Z2029 u119 119),Z7568,(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R u61 Z3108 61)⟩,⟨⟨Z398,Z5956,Z398,Z398⟩,⟨(R u32 Z1420 32),(R Z7050 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2229,Z3672⟩,⟨⟨Z695,(R Z6202 u74 74),Z695,Z695⟩,⟨(R u96 Z1649 96),(R Z7189 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2428 112),Z5107⟩,⟨⟨Z992,Z6544,Z992,Z992⟩,⟨(R u116 Z1858 116),(R Z7329 u75 75),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u54 Z2750 54),Z5493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5556,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,(R Z6731 u74 74),Z1042,Z1042⟩,⟨Z1920,(R Z7380 u75 75),Z1920,Z1920⟩,Z2959⟩,⟨⟨Z295,Z5795,Z295,Z295⟩,⟨(R u32 Z1219 32),(R Z6918 u75 75),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u9 Z2090 9),Z7658,(R u9 Z2090 9),(R u9 Z2090 9)⟩,(R (R Z3259 u119 119) u125 125)⟩,⟨⟨(R u9 Z516 9),Z6044,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u89 Z1504 89),Z7082,(R u89 Z1504 89),(R u89 Z1504 89)⟩,(R u112 Z2286 112),Z4620⟩,⟨⟨Z774,(R Z6264 u75 75),Z774,Z774⟩,⟨Z1749,(R Z7224 u74 74),Z1749,Z1749⟩,(R u112 Z2477 112),Z5264⟩⟩,⟨⟨⟨Z177,Z5582,Z177,Z177⟩,⟨Z1096,(R Z6756 u74 74),Z1096,Z1096⟩,⟨Z1959,Z7425,Z1959,Z1959⟩,Z3006⟩,⟨⟨Z335,Z5826,Z335,Z335⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6956,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2156,Z7780,Z2156,Z2156⟩,Z3393⟩,⟨⟨(R Z616 u75 75),Z6117,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1558 96),Z7111,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z2344 u125 125),Z4875⟩,⟨⟨Z921,Z6344,Z921,Z921⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z7263 u74 74),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,(R (R u113 (R Z2521 u81 81) 113) u121 121),Z5407⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5704,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1143 u118 118),Z6790,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z2004,Z7489,Z2004,Z2004⟩,Z3075⟩,⟨⟨Z354,Z5858,Z354,Z354⟩,⟨Z1378,Z7013,Z1378,Z1378⟩,Z2199,Z3514⟩,⟨⟨Z654,(R (R Z6170 u74 74) u75 75),Z654,Z654⟩,⟨(R u96 Z1606 96),Z7170,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2385 112),Z5001⟩,⟨⟨Z967,Z6424,Z967,Z967⟩,⟨(R Z1843 u52 52),(R Z7308 u75 75),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u116 Z2673 116),Z5462⟩⟩,⟨⟨⟨Z276,Z5742,Z276,Z276⟩,⟨Z1185,Z6886,Z1185,Z1185⟩,⟨(R u48 Z2044 48),Z7588,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189)⟩,⟨⟨Z404,Z5980,Z404,Z404⟩,⟨(R u96 Z1440 96),(R Z7055 u75 75),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R Z2238 u75 75),Z3760⟩,⟨⟨Z707,(R Z6207 u74 74),Z707,Z707⟩,⟨(R u96 Z1653 96),(R Z7194 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2432 112),Z5147⟩,⟨⟨Z1016,Z6576,Z1016,Z1016⟩,⟨(R u116 Z1864 116),(R Z7335 u75 75),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z5502⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5524,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 Z1022 116),Z6622,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7354 u75 75),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R u55 Z2807 55)⟩,⟨⟨Z284,Z5749,Z284,Z284⟩,⟨(R Z1196 u119 119),(R (R Z6901 u74 74) u75 75),(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u112 Z2058 112),Z7609,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u61 (R u54 Z3163 54) 61)⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5998,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1451 96),(R Z7061 u75 75),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2254 48),Z3830⟩,⟨⟨Z735,(R Z6234 u75 75),Z735,Z735⟩,⟨(R u96 Z1658 96),(R Z7203 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2437 112),Z5208⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5562,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6739,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1929,Z7401,Z1929,Z1929⟩,(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨⟨Z300,Z5809,Z300,Z300⟩,⟨(R u96 Z1236 96),(R Z6930 u75 75),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2133 u73 73) u121 121),Z7671,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u9 Z525 9),Z6062,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1523 32),Z7088,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u61 Z2311 61),Z4742⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6284 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1756,(R Z7231 u74 74),Z1756,Z1756⟩,(R u112 Z2482 112),Z5288⟩⟩,⟨⟨⟨Z185,Z5621,Z185,Z185⟩,⟨(R u54 Z1113 54),(R Z6766 u75 75),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R Z1973 u118 118),Z7445,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,⟨⟨Z343,Z5832,Z343,Z343⟩,⟨(R Z1330 u25 25),Z6964,(R Z1330 u25 25),(R Z1330 u25 25)⟩,Z2167,Z3405⟩,⟨⟨Z622,Z6124,Z622,Z622⟩,⟨(R u32 Z1577 32),Z7130,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2350 48),Z4906⟩,⟨⟨Z928,Z6368,Z928,Z928⟩,⟨Z1800,(R Z7276 u74 74),Z1800,Z1800⟩,(R u113 Z2557 113),Z5422⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5716,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1148,Z6821,Z1148,Z1148⟩,⟨Z2018,Z7502,Z2018,Z2018⟩,(R u116 Z3086 116)⟩,⟨⟨Z379,Z5868,Z379,Z379⟩,⟨Z1395,(R Z7039 u74 74),Z1395,Z1395⟩,Z2208,Z3616⟩,⟨⟨(R Z667 u73 73),(R Z6185 u74 74),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1642 32),(R (R Z7178 u74 74) u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2390 112),Z5056⟩,⟨⟨(R Z984 u81 81),Z6462,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1848,(R Z7317 u75 75),Z1848,Z1848⟩,(R u116 Z2678 116),Z5478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5534,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1027,Z6704,Z1027,Z1027⟩,⟨Z1901,(R Z7362 u75 75),Z1901,Z1901⟩,Z2840⟩,⟨⟨Z288,Z5785,Z288,Z288⟩,⟨(R Z1200 u119 119),(R Z6905 u74 74),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u112 Z2067 112),Z7643,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3206 u118 118) u125 125)⟩,⟨⟨(R u9 Z466 9),Z6030,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨Z1466,Z7069,Z1466,Z1466⟩,(R u112 Z2273 112),Z3861⟩,⟨⟨Z747,(R Z6245 u75 75),Z747,Z747⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7208 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u48 Z2465 48),Z5227⟩⟩,⟨⟨⟨Z159,Z5570,Z159,Z159⟩,⟨Z1078,Z6746,Z1078,Z1078⟩,⟨(R u54 Z1941 54),Z7409,(R u54 Z1941 54),(R u54 Z1941 54)⟩,(R Z2993 u121 121)⟩,⟨⟨Z320,Z5814,Z320,Z320⟩,⟨(R u96 Z1244 96),Z6939,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2144,Z7739,Z2144,Z2144⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z567,Z6074,Z567,Z567⟩,⟨(R u32 Z1535 32),Z7097,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2326,Z4775⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6300,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1761,(R Z7249 u74 74),Z1761,Z1761⟩,(R u112 Z2487 112),Z5306⟩⟩,⟨⟨⟨Z189,Z5671,Z189,Z189⟩,⟨Z1124,(R Z6771 u75 75),Z1124,Z1124⟩,⟨Z1977,Z7453,Z1977,Z1977⟩,(R Z3046 u121 121)⟩,⟨⟨Z347,Z5836,Z347,Z347⟩,⟨(R u89 Z1338 89),Z6974,(R u89 Z1338 89),(R u89 Z1338 89)⟩,Z2179,Z3452⟩,⟨⟨(R u9 Z630 9),Z6137,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1599 96),Z7142,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2361 48),Z4920⟩,⟨⟨(R Z933 u81 81),Z6396,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1814,(R Z7297 u75 75),Z1814,Z1814⟩,(R u116 (R u113 Z2605 113) 116),Z5430⟩⟩,⟨⟨⟨Z261,Z5724,Z261,Z261⟩,⟨(R u55 Z1163 55),Z6840,(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨(R Z2026 u119 119),Z7510,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R u116 Z3093 116)⟩,⟨⟨Z386,Z5872,Z386,Z386⟩,⟨Z1404,(R Z7044 u74 74),Z1404,Z1404⟩,Z2223,Z3656⟩,⟨⟨Z676,(R Z6196 u74 74),Z676,Z676⟩,⟨(R u96 Z1646 96),(R (R Z7185 u74 74) u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 Z2409 48),Z5068⟩,⟨⟨Z989,Z6488,Z989,Z989⟩,⟨(R u116 Z1854 116),(R Z7323 u75 75),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R (R Z2731 u118 118) u119 119) u125 125),Z5486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5541,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1031 116),Z6719,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1912,(R Z7370 u75 75),Z1912,Z1912⟩,(R (R Z2890 u118 118) u119 119)⟩,⟨⟨Z292,Z5792,Z292,Z292⟩,⟨(R u32 Z1212 32),(R Z6914 u74 74),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2074 112),Z7650,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u61 (R u55 Z3225 55) 61)⟩,⟨⟨Z475,(R Z6038 u75 75),Z475,Z475⟩,⟨(R u89 Z1498 89),Z7075,(R u89 Z1498 89),(R u89 Z1498 89)⟩,(R u112 Z2280 112),Z3875⟩,⟨⟨Z765,(R Z6258 u75 75),Z765,Z765⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z7218 u74 74),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2474 112),Z5252⟩⟩,⟨⟨⟨Z173,Z5577,Z173,Z173⟩,⟨(R Z1093 u81 81),(R Z6752 u74 74),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1954,Z7416,Z1954,Z1954⟩,(R Z2997 u121 121)⟩,⟨⟨Z331,Z5823,Z331,Z331⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6947,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2153,Z7769,Z2153,Z2153⟩,Z3337⟩,⟨⟨(R (R Z612 u74 74) u75 75),(R Z6108 u75 75),(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1549 96),Z7108,(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2336,Z4843⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z6320,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1770,(R Z7257 u74 74),Z1770,Z1770⟩,(R u113 Z2511 113),Z5362⟩⟩,⟨⟨⟨Z193,Z5684,Z193,Z193⟩,⟨Z1133,Z6783,Z1133,Z1133⟩,⟨(R u55 Z1993 55),Z7471,(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R Z3051 u121 121)⟩,⟨⟨Z351,Z5852,Z351,Z351⟩,⟨(R Z1359 u74 74),Z6994,(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R Z2188 u74 74),Z3467⟩,⟨⟨Z647,Z6158,Z647,Z647⟩,⟨(R u96 Z1603 96),Z7150,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2376 112),Z4965⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z6416,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1819,(R Z7304 u75 75),Z1819,Z1819⟩,(R u116 Z2664 116),Z5456⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5731,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1175,Z6866,Z1175,Z1175⟩,⟨(R u48 Z2038 48),Z7569,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u61 Z3109 61)⟩,⟨⟨Z400,Z5960,Z400,Z400⟩,⟨(R u32 Z1426 32),(R Z7051 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2232,Z3708⟩,⟨⟨Z697,(R Z6204 u74 74),Z697,Z697⟩,⟨(R u96 Z1650 96),(R Z7190 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2429 112),Z5137⟩,⟨⟨Z1001,Z6560,Z1001,Z1001⟩,⟨Z1859,(R Z7330 u75 75),Z1859,Z1859⟩,(R u54 Z2754 54),Z5498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5557,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1044,(R Z6732 u75 75),Z1044,Z1044⟩,⟨Z1922,(R Z7381 u75 75),Z1922,Z1922⟩,Z2962⟩,⟨⟨Z296,Z5801,Z296,Z296⟩,⟨(R u32 Z1221 32),(R Z6920 u75 75),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u9 Z2096 9),Z7660,(R u9 Z2096 9),(R u9 Z2096 9)⟩,(R Z3260 u125 125)⟩,⟨⟨Z518,Z6046,Z518,Z518⟩,⟨(R u89 Z1509 89),Z7083,(R u89 Z1509 89),(R u89 Z1509 89)⟩,(R u112 Z2287 112),Z4720⟩,⟨⟨(R Z775 u75 75),(R Z6265 u75 75),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1750,(R Z7225 u74 74),Z1750,Z1750⟩,(R u112 Z2478 112),Z5267⟩⟩,⟨⟨⟨Z179,Z5583,Z179,Z179⟩,⟨Z1101,(R Z6757 u74 74),Z1101,Z1101⟩,⟨Z1963,Z7427,Z1963,Z1963⟩,Z3009⟩,⟨⟨Z336,Z5827,Z336,Z336⟩,⟨Z1307,Z6959,Z1307,Z1307⟩,⟨Z2159,Z7801,Z2159,Z2159⟩,Z3394⟩,⟨⟨(R Z617 u74 74),Z6119,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1559 96),Z7115,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z2345 u125 125),Z4882⟩,⟨⟨Z922,Z6352,Z922,Z922⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z7265 u74 74),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,(R u116 (R u113 Z2550 113) 116),Z5413⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5706,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1144 u118 118),Z6791,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z2007,Z7491,Z2007,Z2007⟩,(R Z3077 u52 52)⟩,⟨⟨Z366,Z5859,Z366,Z366⟩,⟨Z1380,Z7019,Z1380,Z1380⟩,Z2203,Z3515⟩,⟨⟨Z660,(R (R Z6172 u74 74) u75 75),Z660,Z660⟩,⟨(R u96 Z1607 96),(R (R Z7173 u74 74) u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2386 112),Z5027⟩,⟨⟨Z968,Z6440,Z968,Z968⟩,⟨(R Z1844 u52 52),(R Z7310 u75 75),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u116 Z2674 116),Z5463⟩⟩,⟨⟨⟨Z277,Z5743,Z277,Z277⟩,⟨Z1186,Z6889,Z1186,Z1186⟩,⟨(R u48 Z2045 48),Z7589,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189)⟩,⟨⟨Z405,Z5983,Z405,Z405⟩,⟨(R u96 Z1444 96),(R Z7056 u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R Z2239 u75 75),Z3761⟩,⟨⟨(R Z720 u74 74),(R Z6208 u74 74),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1654 96),(R Z7195 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2433 112),Z5164⟩,⟨⟨Z1017,Z6592,Z1017,Z1017⟩,⟨Z1866,(R Z7336 u75 75),Z1866,Z1866⟩,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z5504⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z5526,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z6624,Z1023,Z1023⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7355 u75 75),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183)⟩,⟨⟨Z285,Z5752,Z285,Z285⟩,⟨(R Z1197 u119 119),(R Z6902 u74 74),(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R u112 Z2061 112),Z7610,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u61 Z3165 61)⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z6004,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1452 96),(R Z7065 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2259 48),Z3858⟩,⟨⟨Z739,(R Z6240 u75 75),Z739,Z739⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7205 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u48 Z2457 48),Z5213⟩⟩,⟨⟨⟨(R Z139 u75 75),Z5563,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1070,Z6740,Z1070,Z1070⟩,⟨(R u54 Z1930 54),Z7402,(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨⟨Z308,Z5811,Z308,Z308⟩,⟨(R u96 Z1238 96),Z6934,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2134 u73 73) u121 121),Z7685,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u9 Z528 9),Z6064,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u32 Z1532 32),Z7092,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u61 Z2312 61),Z4745⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6286 u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1757,(R Z7235 u74 74),Z1757,Z1757⟩,(R u112 Z2483 112),Z5291⟩⟩,⟨⟨⟨Z186,Z5624,Z186,Z186⟩,⟨(R u54 Z1114 54),(R Z6767 u75 75),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R Z1974 u118 118),Z7446,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,⟨⟨Z344,Z5833,Z344,Z344⟩,⟨Z1333,Z6969,Z1333,Z1333⟩,Z2168,Z3433⟩,⟨⟨(R u9 Z624 9),Z6130,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1578 32),Z7135,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2351 48),Z4912⟩,⟨⟨(R Z930 u81 81),Z6372,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1809,(R Z7293 u75 75),Z1809,Z1809⟩,(R u113 Z2558 113),Z5423⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5720,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u55 Z1152 55),Z6822,(R u55 Z1152 55),(R u55 Z1152 55)⟩,⟨Z2021,Z7503,Z2021,Z2021⟩,(R u116 Z3087 116)⟩,⟨⟨Z380,Z5869,Z380,Z380⟩,⟨(R u89 Z1397 89),(R Z7040 u74 74),(R u89 Z1397 89),(R u89 Z1397 89)⟩,Z2209,Z3617⟩,⟨⟨(R Z669 u73 73),(R Z6186 u74 74),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1643 96),(R (R Z7179 u74 74) u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2402 48),Z5058⟩,⟨⟨(R Z985 u81 81),Z6464,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u116 Z1850 116),(R Z7318 u75 75),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u116 Z2679 116),Z5479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5537,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1028 116),(R Z6714 u74 74),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1905,(R Z7363 u75 75),Z1905,Z1905⟩,(R u55 (R u54 Z2843 54) 55)⟩,⟨⟨Z289,Z5788,Z289,Z289⟩,⟨(R u32 Z1203 32),(R Z6908 u74 74),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2070 112),Z7644,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3207 u125 125)⟩,⟨⟨(R u9 Z469 9),Z6032,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u61 Z1482 61),Z7070,(R u61 Z1482 61),(R u61 Z1482 61)⟩,(R u112 Z2274 112),Z3862⟩,⟨⟨Z748,(R Z6246 u75 75),Z748,Z748⟩,⟨Z1712,(R Z7213 u74 74),Z1712,Z1712⟩,(R u48 Z2471 48),Z5231⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5573,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1082,(R (R Z6748 u74 74) u75 75),Z1082,Z1082⟩,⟨(R u54 Z1943 54),Z7411,(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R Z2994 u121 121)⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5815,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1245 96),Z6943,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2145,Z7741,Z2145,Z2145⟩,Z3331⟩,⟨⟨Z588,(R Z6102 u74 74),Z588,Z588⟩,⟨(R u96 Z1546 96),Z7099,(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2328,Z4818⟩,⟨⟨Z883,Z6304,Z883,Z883⟩,⟨Z1762,(R Z7250 u74 74),Z1762,Z1762⟩,(R u113 Z2506 113),Z5308⟩⟩,⟨⟨⟨Z190,Z5678,Z190,Z190⟩,⟨Z1126,(R Z6772 u75 75),Z1126,Z1126⟩,⟨(R u55 Z1983 55),Z7454,(R u55 Z1983 55),(R u55 Z1983 55)⟩,(R Z3047 u121 121)⟩,⟨⟨Z348,Z5837,Z348,Z348⟩,⟨(R u89 Z1340 89),Z6975,(R u89 Z1340 89),(R u89 Z1340 89)⟩,Z2183,Z3458⟩,⟨⟨(R u9 Z631 9),Z6139,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1600 96),Z7143,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2362 48),Z4925⟩,⟨⟨(R Z934 u81 81),Z6402,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1815,(R Z7298 u75 75),Z1815,Z1815⟩,(R u113 Z2615 113),Z5442⟩⟩,⟨⟨⟨Z262,Z5727,Z262,Z262⟩,⟨(R u55 Z1164 55),Z6841,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨(R Z2027 u119 119),Z7529,(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R u116 Z3098 116)⟩,⟨⟨Z391,Z5874,Z391,Z391⟩,⟨(R Z1411 u75 75),(R Z7045 u74 74),(R Z1411 u75 75),(R Z1411 u75 75)⟩,Z2226,Z3658⟩,⟨⟨Z689,(R Z6198 u74 74),Z689,Z689⟩,⟨(R u96 Z1647 96),(R (R Z7186 u74 74) u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u48 Z2410 48),Z5072⟩,⟨⟨Z990,Z6536,Z990,Z990⟩,⟨(R u116 Z1856 116),(R Z7324 u75 75),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u54 Z2748 54),Z5487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5551,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1034 116),Z6722,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1918,(R Z7374 u75 75),Z1918,Z1918⟩,Z2946⟩,⟨⟨Z293,Z5793,Z293,Z293⟩,⟨(R u32 Z1215 32),(R Z6915 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),Z7652,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u61 (R u55 Z3226 55) 61)⟩,⟨⟨Z478,(R Z6040 u75 75),Z478,Z478⟩,⟨Z1500,Z7079,Z1500,Z1500⟩,(R u112 Z2281 112),Z4392⟩,⟨⟨(R Z771 u75 75),(R Z6260 u75 75),(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z7219 u74 74),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2475 112),Z5257⟩⟩,⟨⟨⟨Z174,Z5579,Z174,Z174⟩,⟨(R Z1094 u81 81),(R Z6754 u74 74),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1955,Z7421,Z1955,Z1955⟩,Z2999⟩,⟨⟨Z332,Z5824,Z332,Z332⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6950,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2154,Z7774,Z2154,Z2154⟩,Z3339⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z6112,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1556 96),Z7109,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2339,Z4848⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z6324,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z7258 u74 74),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,(R u113 Z2513 113),Z5388⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5692,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1138,Z6784,Z1138,Z1138⟩,⟨(R u55 Z1994 55),Z7472,(R u55 Z1994 55),(R u55 Z1994 55)⟩,Z3052⟩,⟨⟨Z352,Z5855,Z352,Z352⟩,⟨Z1360,Z7002,Z1360,Z1360⟩,Z2189,Z3510⟩,⟨⟨Z648,Z6160,Z648,Z648⟩,⟨(R u96 Z1604 96),Z7155,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2377 112),Z4971⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z6418,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1820,(R Z7305 u75 75),Z1820,Z1820⟩,(R u116 Z2668 116),Z5459⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5738,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1177,Z6867,Z1177,Z1177⟩,⟨(R u48 Z2039 48),Z7571,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u61 Z3115 61)⟩,⟨⟨Z401,(R Z5964 u74 74),Z401,Z401⟩,⟨(R u32 Z1431 32),(R Z7053 u75 75),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2236,Z3715⟩,⟨⟨Z705,(R Z6205 u74 74),Z705,Z705⟩,⟨(R u96 Z1651 96),(R Z7192 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2430 112),Z5143⟩,⟨⟨(R Z1014 u52 52),Z6564,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1860 116),(R Z7333 u75 75),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z5499⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5558,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z6734,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨Z1923,(R Z7395 u75 75),Z1923,Z1923⟩,Z2965⟩,⟨⟨Z297,Z5803,Z297,Z297⟩,⟨(R u96 Z1229 96),(R Z6923 u75 75),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2104 u33 33) u57 57) u169 169),Z7664,(R (R (R Z2104 u33 33) u57 57) u169 169),(R (R (R Z2104 u33 33) u57 57) u169 169)⟩,(R (R Z3261 u119 119) u125 125)⟩,⟨⟨Z519,Z6048,Z519,Z519⟩,⟨(R Z1516 u125 125),Z7085,(R Z1516 u125 125),(R Z1516 u125 125)⟩,Z2295,Z4732⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6266 u75 75),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1751,(R Z7228 u74 74),Z1751,Z1751⟩,(R u112 Z2479 112),Z5283⟩⟩,⟨⟨⟨Z180,Z5585,Z180,Z180⟩,⟨(R u54 Z1102 54),(R Z6761 u74 74),(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨Z1968,Z7431,Z1968,Z1968⟩,Z3018⟩,⟨⟨Z340,Z5828,Z340,Z340⟩,⟨Z1322,Z6961,Z1322,Z1322⟩,⟨Z2162,Z7830,Z2162,Z2162⟩,Z3395⟩,⟨⟨Z618,Z6120,Z618,Z618⟩,⟨(R u96 Z1560 96),Z7116,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z2346 u125 125),Z4893⟩,⟨⟨Z923,Z6356,Z923,Z923⟩,⟨Z1796,(R Z7269 u74 74),Z1796,Z1796⟩,(R u116 (R u113 Z2551 113) 116),Z5414⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5707,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1145 u118 118),Z6806,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2010,Z7492,Z2010,Z2010⟩,(R Z3078 u52 52)⟩,⟨⟨Z374,Z5862,Z374,Z374⟩,⟨(R Z1381 u25 25),Z7020,(R Z1381 u25 25),(R Z1381 u25 25)⟩,Z2204,Z3528⟩,⟨⟨Z664,(R Z6174 u74 74),Z664,Z664⟩,⟨(R u96 Z1608 96),(R (R Z7174 u74 74) u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2387 112),Z5028⟩,⟨⟨Z970,Z6444,Z970,Z970⟩,⟨Z1845,(R Z7311 u75 75),Z1845,Z1845⟩,(R u116 Z2675 116),Z5473⟩⟩,⟨⟨⟨Z281,Z5745,Z281,Z281⟩,⟨Z1188,Z6892,Z1188,Z1188⟩,⟨(R u48 Z2047 48),Z7590,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189)⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5984,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1445 96),(R Z7058 u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R Z2240 u75 75),Z3762⟩,⟨⟨Z721,(R Z6224 u74 74),Z721,Z721⟩,⟨(R u96 Z1655 96),(R Z7199 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2434 112),Z5186⟩,⟨⟨Z1018,Z6596,Z1018,Z1018⟩,⟨Z1871,(R Z7340 u75 75),Z1871,Z1871⟩,(R u55 Z2795 55),Z5505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30698 ok30698)
