import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s38004 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 810737553325326360) (lf 891797395863027738) (lf 1138821)) (node (lf 12617883788) (lf 6862900449926877265948) (lf 12617883788) (lf 12617883788)) (node (lf 43435743043599) (lf 891820483057057825) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144050111280234678) (lf 891790796242845710) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 112710479093893) (lf 963862690173468712) (lf 1098993765584617508) (lf 112710479093893)) (node (lf 65424633258023) (lf 6862972508620426952734) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748167) (lf 1125974681820758024) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153061709118619886) (lf 84665750994964) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 118208171532435) (lf 918836589504331834) (lf 115454224252970) (lf 118208171532435)) (node (lf 8389107741) (lf 9371927876426256826426) (lf 8389107741) (lf 8389107741)) (node (lf 6241869853) (lf 9002893888271801679880) (lf 6241869853) (lf 6241869853)) (node (lf 3359023) (lf 1099009158747635732) (lf 3359023) (lf 3359023))) (node (node (lf 52228882915351) (lf 6420151563962208682000) (lf 7748524331441874059332) (lf 52228882915351)) (node (lf 46734412161093) (lf 882787998994300950) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826572574799) (lf 1071933684510408716) (lf 69826572574799) (lf 69826572574799)) (node (lf 3285391) (lf 7748524306153106620438) (lf 3285391) (lf 3285391)))) (node (node (node (lf 319497) (lf 878288799225069596) (lf 115454224154660) (lf 319497)) (node (lf 130853696299150) (lf 8043555121041219354652) (lf 130853696299150) (lf 130853696299150)) (node (lf 7583965263) (lf 141300532609094) (lf 7583965263) (lf 7583965263)) (node (lf 69827377979483) (lf 909805195020812302) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 96217938927759) (lf 1080958479508570156) (lf 115454224187430) (lf 96217938927759)) (node (lf 3825655833) (lf 7600896314765679738910) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 7305604282303086018568) (lf 5973401673) (lf 5973401673)) (node (lf 3482023) (lf 137447141048340) (lf 3482023) (lf 3482023))) (node (node (lf 119309428007063) (lf 1144024267454660680) (lf 1098987168514752554) (lf 119309428007063)) (node (lf 8523341883) (lf 1125988426656464904) (lf 8523341883) (lf 8523341883)) (node (lf 8523603999) (lf 9076743914961557405704) (lf 8523603999) (lf 8523603999)) (node (lf 3408193) (lf 9224065673668950442006) (lf 3408193) (lf 3408193))) (node (node (lf 855771900802187406) (lf 7822131135164449013776) (lf 9224317900536851087428) (lf 855771900802187406)) (node (lf 118211393167559) (lf 141297579819034) (lf 118211393167559) (lf 118211393167559)) (node (lf 1144045712696787118) (lf 1125976880844259340) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3539321) (lf 9076870023447705403414) (lf 3539321) (lf 3539321)))) (node (node (node (lf 110510650499205) (lf 1116982328255512604) (lf 107756703334436) (lf 110510650499205)) (node (lf 11879702673) (lf 8855274910680699322396) (lf 11879702673) (lf 11879702673)) (node (lf 8043744303020015894674) (lf 630578715964833800) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372081034554964132026) (lf 8781532962685419290638) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 82209907429036952849072136) (lf 1116988376039227438) (lf 1071964470836232230) (lf 82209907429036952849072136)) (node (lf 16711622825) (lf 9371927861033094037534) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 1098953083654012936) (lf 16711885001) (lf 16711885001)) (node (lf 3408153) (lf 134148203560980) (lf 3408153) (lf 3408153))) (node (node (lf 120407194837147) (lf 1135020366734786638) (lf 909834881834975282) (lf 120407194837147)) (node (lf 17114325151) (lf 88520215789582) (lf 17114325151) (lf 17114325151)) (node (lf 1925283) (lf 9002650696090946486284) (lf 1925283) (lf 1925283)) (node (lf 3293515) (lf 909809593067290646) (lf 3293515) (lf 3293515))) (node (node (lf 30239724216359) (lf 7379400274593406222360) (lf 1098987168515063878) (lf 30239724216359)) (node (lf 14564270277) (lf 115459526115364) (lf 14564270277) (lf 14564270277)) (node (lf 8121131061) (lf 78067741655054) (lf 8121131061) (lf 8121131061)) (node (lf 3473791) (lf 882790193923670042) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13624270987) (lf 981874339568369694) (lf 1126007667169984548) (lf 13624270987)) (node (lf 64325524299827) (lf 6420223629252828135454) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704738771141) (lf 7453124191697502322696) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153060609606975676) (lf 1098956382189486094) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 46732801187861) (lf 1135006073083625524) (lf 1098993765584617510) (lf 46732801187861)) (node (lf 138001528610971) (lf 9298239972726016966702) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072629275) (lf 1107960283043020808) (lf 67626072629275) (lf 67626072629275)) (node (lf 3440927) (lf 945864778902454292) (lf 3440927) (lf 3440927))) (node (node (lf 33537051025429) (lf 1144031966183538774) (lf 1071967769371164722) (lf 33537051025429)) (node (lf 1548473) (lf 2818842644) (lf 1548473) (lf 1548473)) (node (lf 16644964520) (lf 76968364376076) (lf 16644964520) (lf 16644964520)) (node (lf 3473751) (lf 1125982378402332694) (lf 3473751) (lf 3473751))) (node (node (lf 163831125213227) (lf 7379454317788934766616) (lf 9224471046013926146158) (lf 163831125213227)) (node (lf 8634058124478159274122) (lf 17247862822) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69827109511255) (lf 9076473702282449567758) (lf 69827109511255) (lf 69827109511255)) (node (lf 927831143100301328) (lf 891797393312727066) (lf 927831143100301328) (lf 927831143100301328))))) (node (node (node (node (lf 1204363) (lf 900809545872900120) (lf 9224281848650087874586) (lf 1204363)) (node (lf 26941189349391) (lf 7822131141761518780444) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929432590) (lf 1157536168062566468) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13872528070710259515480) (lf 1071934784022020110) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 7527046280383705464964) (lf 783720904101576748) (lf 134148204101668) (lf 7527046280383705464964)) (node (lf 93696104730989123407855638) (lf 8043564129339985739806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 675614714251886600) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056895) (lf 1125984577425457172) (lf 1056895) (lf 1056895))) (node (node (lf 963870386017198226) (lf 963877535123947578) (lf 135247849472042) (lf 963870386017198226)) (node (lf 16980091067) (lf 10805583892) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 7748524298456525225992) (lf 8389369933) (lf 8389369933)) (node (lf 3195187) (lf 693636808403271702) (lf 3195187) (lf 3195187))) (node (node (lf 86440483642843358226989070) (lf 5829873768000938803216) (lf 9076689904751377694788) (lf 86440483642843358226989070)) (node (lf 117111747322053) (lf 1098966829831716886) (lf 117111747322053) (lf 117111747322053)) (node (lf 1648379043718479918) (lf 882782497342308364) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3457393) (lf 9224263832052555104278) (lf 3457393) (lf 3457393)))) (node (node (node (lf 581647) (lf 810737553593761820) (lf 135247849373732) (lf 581647)) (node (lf 3288719405) (lf 6862999529118679597084) (lf 3288719405) (lf 3288719405)) (node (lf 7583965257) (lf 141300801044554) (lf 7583965257) (lf 7583965257)) (node (lf 1702428837122097210) (lf 1098956382188945422) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 113811198828687) (lf 810743601377476654) (lf 108856349179942) (lf 113811198828687)) (node (lf 8120639541) (lf 8855274911780210950174) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 9002704737087451774984) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 111055640772628) (lf 3244301) (lf 3244301))) (node (node (lf 7969822190145161576584) (lf 963882481382768716) (lf 111057922768938) (lf 7969822190145161576584)) (node (lf 4228243487) (lf 76968230133772) (lf 4228243487) (lf 4228243487)) (node (lf 778273) (lf 1125974681821478920) (lf 778273) (lf 778273)) (node (lf 3522881) (lf 882787994900398102) (lf 3522881) (lf 3522881))) (node (node (lf 270365) (lf 6420223621556246741008) (lf 9076870048736472842308) (lf 270365)) (node (lf 117661570228418) (lf 17247289380) (lf 117661570228418) (lf 117661570228418)) (node (lf 16175194289) (lf 9076680866765797359628) (lf 16175194289) (lf 16175194289)) (node (lf 3277179) (lf 84664945770522) (lf 3277179) (lf 3277179)))) (node (node (node (lf 110511187435657) (lf 878296495940796446) (lf 7248166948) (lf 110511187435657)) (node (lf 16174686381) (lf 8043681221830785957916) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 7231754255613330292744) (lf 1744981) (lf 1744981)) (node (lf 68727732084845) (lf 7748524301755060109326) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 97316510998665) (lf 837768497676632116) (lf 909835981346619430) (lf 97316510998665)) (node (lf 33539064487979) (lf 6862999537914772619308) (lf 33539064487979) (lf 33539064487979)) (node (lf 1794139) (lf 882780298319020040) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 115454224252948) (lf 3522841) (lf 3522841))) (node (node (lf 120407060603019) (lf 981901280086278228) (lf 1098986069003108402) (lf 120407060603019)) (node (lf 499769) (lf 882783596853862414) (lf 499769) (lf 499769)) (node (lf 133056612024482) (lf 76968632680460) (lf 133056612024482) (lf 133056612024482)) (node (lf 3359055) (lf 1098960780235423766) (lf 3359055) (lf 3359055))) (node (node (lf 1324087980348211239) (lf 6198817661073102192664) (lf 9076870049835984470086) (lf 1324087980348211239)) (node (lf 972888033719779464) (lf 130852689133604) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104664576213) (lf 78072573493262) (lf 139104664576213) (lf 139104664576213)) (node (lf 878285499884830736) (lf 1071941381091803162) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 42333143965709) (lf 1134996726899245086) (lf 1071965570347876388) (lf 42333143965709)) (node (lf 64324987297813) (lf 7895963155152276619294) (lf 64324987297813) (lf 64324987297813)) (node (lf 134154714497220) (lf 9224011622776840503304) (lf 134154714497220) (lf 134154714497220)) (node (lf 2089087) (lf 82465788182548) (lf 2089087) (lf 2089087))) (node (node (lf 30238650343447) (lf 918834390481076278) (lf 134148204101670) (lf 30238650343447)) (node (lf 137451571470490) (lf 9298113875234985246772) (lf 137451571470490) (lf 137451571470490)) (node (lf 138003407855819) (lf 909801896485994504) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178789) (lf 1126008766681628692) (lf 3178789) (lf 3178789))) (node (node (lf 85837127537679366701088780) (lf 1144034163059310682) (lf 1071972167417741362) (lf 85837127537679366701088780)) (node (lf 1515697) (lf 108862456250388) (lf 1515697) (lf 1515697)) (node (lf 16040943819) (lf 891789696731217932) (lf 16040943819) (lf 16040943819)) (node (lf 3490139) (lf 945838390623223830) (lf 3490139) (lf 3490139))) (node (node (lf 59926672416811) (lf 8043591147639215128600) (lf 59926672416811) (lf 59926672416811)) (node (lf 42336231399437) (lf 10805411882) (lf 42336231399437) (lf 42336231399437)) (node (lf 1684412239320891446) (lf 693632410759413774) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 981874338628845584) (lf 1071941381091901466) (lf 981874338628845584) (lf 981874338628845584))))) (node (node (node (node (lf 1597587) (lf 954870333587488792) (lf 1125984577426128922) (lf 1597587)) (node (lf 61026049810447) (lf 9150296715071022415900) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532684431) (lf 141300398391364) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130805) (lf 882783596853903374) (lf 16712130805) (lf 16712130805))) (node (node (lf 25840603766799) (lf 900814494413422636) (lf 1108016358136594468) (lf 25840603766799)) (node (lf 135252682408119) (lf 7600869293167915466782) (lf 135252682408119) (lf 135252682408119)) (node (lf 135804116164759) (lf 675614718144200712) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105599) (lf 107756703219732) (lf 2105599) (lf 2105599))) (node (node (lf 13745439023113) (lf 1116994973108994106) (lf 107759387836458) (lf 13745439023113)) (node (lf 12684992669) (lf 1157507576733286408) (lf 12684992669) (lf 12684992669)) (node (lf 6376087631) (lf 9224263824355973709832) (lf 6376087631) (lf 6376087631)) (node (lf 3326259) (lf 7231817313704694988822) (lf 3326259) (lf 3326259))) (node (node (lf 86441664369572614550765582) (lf 8043483056850111528976) (lf 8781560013969997512772) (lf 86441664369572614550765582)) (node (lf 918844288368394372) (lf 84664811528218) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 140203907735759) (lf 76973062045708) (lf 140203907735759) (lf 140203907735759)) (node (lf 3211639) (lf 945838392368316438) (lf 3211639) (lf 3211639)))) (node (node (node (lf 1122313) (lf 900809546141335580) (lf 108856349114404) (lf 1122313)) (node (lf 3288703017) (lf 6863008536317934354460) (lf 3288703017) (lf 3288703017)) (node (lf 50033618231379) (lf 141303216980076) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204713140443) (lf 909805195020877838) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 927837191354318991) (lf 918829992434565166) (lf 130849266090022) (lf 927837191354318991)) (node (lf 12416639157) (lf 8043681222930297585694) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 74769609555976) (lf 8120901657) (lf 8120901657)) (node (lf 3440913) (lf 134148203528212) (lf 3440913) (lf 3440913))) (node (node (lf 50029859676187) (lf 1144026466477916236) (lf 1098993765584617514) (lf 50029859676187)) (node (lf 12819325103) (lf 882782497342234636) (lf 12819325103) (lf 12819325103)) (node (lf 729121) (lf 9224479997138087886856) (lf 729121) (lf 729121)) (node (lf 3424585) (lf 82470620135446) (lf 3424585) (lf 3424585))) (node (node (lf 1319069) (lf 7822320286348798918672) (lf 909835983628353606) (lf 1319069)) (node (lf 12101460473106039095304) (lf 107756703219745) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16443662547) (lf 891789699281633292) (lf 16443662547) (lf 16443662547)) (node (lf 3416479) (lf 891797393312612378) (lf 3416479) (lf 3416479)))) (node (node (node (lf 900803498022609028) (lf 819744752982736926) (lf 137447141163044) (lf 900803498022609028)) (node (lf 32439284441139) (lf 8043708243428550230044) (lf 32439284441139) (lf 32439284441139)) (node (lf 46734814781461) (lf 9076428662987640897544) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329366077) (lf 9224263827654508593166) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 792721505079361672) (lf 954862087988478004) (lf 1107994367903711270) (lf 792721505079361672)) (node (lf 67624193450011) (lf 9298113870836938735660) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626206978075) (lf 1107960283042988040) (lf 67626206978075) (lf 67626206978075)) (node (lf 3326235) (lf 135247849472020) (lf 3326235) (lf 3326235))) (node (node (lf 6862900449933387776138) (lf 1144030864524427348) (lf 945864778902454322) (lf 6862900449933387776138)) (node (lf 1056825) (lf 1098966829294845966) (lf 1056825) (lf 1056825)) (node (lf 958533) (lf 1098955282677137420) (lf 958533) (lf 958533)) (node (lf 3227987) (lf 882787994900447254) (lf 3227987) (lf 3227987))) (node (node (lf 89462576903014139050622984) (lf 6862900447727854010392) (lf 1107996566927278154) (lf 89462576903014139050622984)) (node (lf 181425459003467) (lf 135247849357345) (lf 181425459003467) (lf 181425459003467)) (node (lf 136905641074869) (lf 5682272792713718054926) (lf 136905641074869) (lf 136905641074869)) (node (lf 756694357259911184) (lf 882790193923702810) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 1207006484530167821) (lf 878297596123529256) (lf 945866977925742628) (lf 1207006484530167821)) (node (lf 16376070325) (lf 6862963501421172195358) (lf 16376070325) (lf 16376070325)) (node (lf 65426781003847) (lf 74769340989448) (lf 65426781003847) (lf 65426781003847)) (node (lf 115457138711704186634747966) (lf 882787994900283412) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 5838725143) (lf 963877534855512118) (lf 1108016358136594470) (lf 5838725143)) (node (lf 4094124077) (lf 8043681238323460374586) (lf 4094124077) (lf 4094124077)) (node (lf 137453652033738) (lf 1098953083654127624) (lf 137453652033738) (lf 137453652033738)) (node (lf 3522857) (lf 115455969345556) (lf 3522857) (lf 3522857))) (node (node (lf 103914386186381) (lf 1144046257687216240) (lf 134148204101682) (lf 103914386186381)) (node (lf 2105521) (lf 134151224066068) (lf 2105521) (lf 2105521)) (node (lf 7584194637) (lf 1071933684510392332) (lf 7584194637) (lf 7584194637)) (node (lf 3408225) (lf 1107967979624480790) (lf 3408225) (lf 3408225))) (node (node (lf 59927477723179) (lf 7822320290746845429784) (lf 59927477723179) (lf 59927477723179)) (node (lf 112713566560397) (lf 108862456250418) (lf 112713566560397) (lf 112713566560397)) (node (lf 140204444672183) (lf 7748326143371455447054) (lf 140204444672183) (lf 140204444672183)) (node (lf 878287699444989976) (lf 7305793443383040573466) (lf 878287699444989976) (lf 878287699444989976))))) (node (node (node (node (lf 13221601413) (lf 1116982327987077144) (lf 3355754532) (lf 13221601413)) (node (lf 131403519221903) (lf 7379454319987958022172) (lf 131403519221903) (lf 131403519221903)) (node (lf 130855776862350) (lf 1157559257807093828) (lf 130855776862350) (lf 130855776862350)) (node (lf 16712114393) (lf 1098956382188912654) (lf 16712114393) (lf 16712114393))) (node (node (lf 43433863667727) (lf 954870334929666092) (lf 1126035154961088548) (lf 43433863667727)) (node (lf 135252682399894) (lf 6863008537417445982238) (lf 135252682399894) (lf 135252682399894)) (node (lf 1108004270019068054) (lf 9224047651573859532808) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3219847) (lf 7248052244) (lf 3219847) (lf 3219847))) (node (node (lf 84628054252200188107210760) (lf 963880282359513160) (lf 1126007667169984554) (lf 84628054252200188107210760)) (node (lf 1564735) (lf 882794046778015752) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 9224281838754483224584) (lf 8523604055) (lf 8523604055)) (node (lf 3391803) (lf 693636813235109910) (lf 3391803) (lf 3391803))) (node (node (lf 105014031999119) (lf 6641539514444890226704) (lf 945863681135755332) (lf 105014031999119)) (node (lf 47834058006599) (lf 882794047985975322) (lf 47834058006599) (lf 47834058006599)) (node (lf 140203773255855) (lf 891789696731332620) (lf 140203773255855) (lf 140203773255855)) (node (lf 3424633) (lf 1098960780235997206) (lf 3424633) (lf 3424633)))) (node (node (node (lf 40134926016521) (lf 954870333855924252) (lf 130849266024484) (lf 40134926016521)) (node (lf 7583703081) (lf 7600896313666168111132) (lf 7583703081) (lf 7583703081)) (node (lf 185823505596499) (lf 1157559260625666158) (lf 185823505596499) (lf 185823505596499)) (node (lf 138004481663163) (lf 1098956382189010958) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 44533509398537) (lf 963865988708352046) (lf 891820483057057830) (lf 44533509398537)) (node (lf 12416622761) (lf 8043744273325080887326) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 909801896485879816) (lf 14564384921) (lf 14564384921)) (node (lf 3178773) (lf 107756703268884) (lf 3178773) (lf 3178773))) (node (node (lf 1270064576834289691) (lf 963883583041880142) (lf 1108016358136594474) (lf 1270064576834289691)) (node (lf 12819292319) (lf 1098966829160628236) (lf 12819292319) (lf 12819292319)) (node (lf 1777825) (lf 639588116256112652) (lf 1777825) (lf 1777825)) (node (lf 3162443) (lf 1125982378402283542) (lf 3162443) (lf 3162443))) (node (node (lf 3020234789) (lf 6346382606463792283672) (lf 9002956972751445442630) (lf 3020234789)) (node (lf 110514274869385) (lf 108862456250404) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007157) (lf 945832894810177548) (lf 2007157) (lf 2007157)) (node (lf 3539325) (lf 1098962979258662938) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9597722763) (lf 954852741804097566) (lf 107759387836452) (lf 9597722763)) (node (lf 1482805) (lf 8855419025868775440412) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400518164) (lf 639585916695986184) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 114852675792889672121417788) (lf 945833994321805326) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 115459056910483) (lf 981883685752750132) (lf 1071967769371164710) (lf 115459056910483)) (node (lf 67623924883483) (lf 7527109347266800336942) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626341195803) (lf 891787497708011528) (lf 67626341195803) (lf 67626341195803)) (node (lf 3473693) (lf 1071964470836232212) (lf 3473693) (lf 3473693))) (node (node (lf 8043618171440365453450) (lf 1080981571400237142) (lf 1107994367903711282) (lf 8043618171440365453450)) (node (lf 1564857) (lf 2416189460) (lf 1564857) (lf 1564857)) (node (lf 16712081577) (lf 9076473701182937939980) (lf 16712081577) (lf 16712081577)) (node (lf 3375445) (lf 82470620184598) (lf 3375445) (lf 3375445))) (node (node (lf 12416524425) (lf 7822131139562495524888) (lf 9224480037820018114642) (lf 12416524425)) (node (lf 129207314784459) (lf 141300398063654) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117027414004367540) (lf 675618012786769934) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 819744752043212816) (lf 84669643440154) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 112709673787525) (lf 900812295390167080) (lf 1107996566926999588) (lf 112709673787525)) (node (lf 31339772796967) (lf 7822194193255813709854) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 74774038609928) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578889967) (lf 82470620020756) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 100615985504407) (lf 1116992774085738550) (lf 1126035154961088550) (lf 100615985504407)) (node (lf 4094074909) (lf 8043744288718243676218) (lf 4094074909) (lf 4094074909)) (node (lf 1126020317460381850) (lf 7453367386077380771848) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260715) (lf 130849266565140) (lf 3260715) (lf 3260715))) (node (node (lf 103364831715468) (lf 5756068777307456864272) (lf 1108019656671526962) (lf 103364831715468)) (node (lf 1630403) (lf 88520752676886) (lf 1630403) (lf 1630403)) (node (lf 62129722466349) (lf 76969169698828) (lf 62129722466349) (lf 62129722466349)) (node (lf 3514795) (lf 882787997585014806) (lf 3514795) (lf 3514795))) (node (node (lf 103365905588364) (lf 6346391615862070296604) (lf 103365905588364) (lf 103365905588364)) (node (lf 13758922892) (lf 17247862834) (lf 13758922892) (lf 13758922892)) (node (lf 1144050661371822294) (lf 78067876003854) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 774708756306296856) (lf 9076680874462378754074) (lf 774708756306296856) (lf 774708756306296856)))))) (node (node (node (node (node (lf 1204357) (lf 819744752580083736) (lf 9002902905366661087258) (lf 1204357)) (node (lf 103365905588364) (lf 7379409283991684235292) (lf 103365905588364) (lf 103365905588364)) (node (lf 61028197556239) (lf 891820489163980868) (lf 61028197556239) (lf 61028197556239)) (node (lf 2039929) (lf 909805195020763150) (lf 2039929) (lf 2039929))) (node (node (lf 112711552966797) (lf 981891932425502760) (lf 1108000964973576228) (lf 112711552966797)) (node (lf 65424633258007) (lf 7379481342685233922078) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415315) (lf 675614713312362504) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153061709118619838) (lf 891797393312530452) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 118209782210711) (lf 927843788759089210) (lf 7248166954) (lf 118209782210711)) (node (lf 12685107381) (lf 8043735291414593568844) (lf 12685107381) (lf 12685107381)) (node (lf 6241820749) (lf 9076680864566774104072) (lf 6241820749) (lf 6241820749)) (node (lf 3457327) (lf 1108016358136594452) (lf 3457327) (lf 3457327))) (node (node (lf 34636696870927) (lf 6641512492847125954576) (lf 891820485607211076) (lf 34636696870927)) (node (lf 5167980613) (lf 891801246972297238) (lf 5167980613) (lf 5167980613)) (node (lf 69826572574767) (lf 1107962482066243596) (lf 69826572574767) (lf 69826572574767)) (node (lf 3309935) (lf 891795196839772182) (lf 3309935) (lf 3309935)))) (node (node (node (lf 581641) (lf 756694358065217564) (lf 7248068644) (lf 581641)) (node (lf 1071961176731410574) (lf 6715398554930970476572) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465169) (lf 1098987171535028294) (lf 5436465169) (lf 5436465169)) (node (lf 69827377979451) (lf 945833992576647182) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 113810124972175) (lf 1116987276527599660) (lf 7248101414) (lf 113810124972175)) (node (lf 8120639543) (lf 7822257243650597011486) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 7453178234893030866952) (lf 8120901719) (lf 8120901719)) (node (lf 3514795) (lf 3355754516) (lf 3514795) (lf 3514795))) (node (node (lf 119309428007049) (lf 927853684363739212) (lf 1107994367903711274) (lf 119309428007049)) (node (lf 4228309039) (lf 639588115115261964) (lf 4228309039) (lf 4228309039)) (node (lf 778333) (lf 9224317867551502254088) (lf 778333) (lf 778333)) (node (lf 3440961) (lf 82465922514966) (lf 3440961) (lf 3440961))) (node (node (lf 855771900802154638) (lf 7895918111459421437968) (lf 1071964470836559940) (lf 855771900802154638)) (node (lf 963883583378350274) (lf 1098966830100152346) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1974385) (lf 7305793435686459179020) (lf 1974385) (lf 1974385)) (node (lf 3187075) (lf 9076897045045469675542) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92919001325701) (lf 1144003926019784732) (lf 108856349179940) (lf 92919001325701)) (node (lf 16174686383) (lf 9150422815860589019164) (lf 16174686383) (lf 16174686383)) (node (lf 8929188018558074372242) (lf 630578717038575624) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298289549712696230074) (lf 9002893891570336563214) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 82209907429036952849055752) (lf 1135002774548742190) (lf 1098986069003108390) (lf 82209907429036952849055752)) (node (lf 16711622809) (lf 7379481348182792060968) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 1107960283042971656) (lf 14564270233) (lf 14564270233)) (node (lf 3424537) (lf 135247849406484) (lf 3424537) (lf 3424537))) (node (node (lf 102814874558611) (lf 1144027565989544014) (lf 945863679390810162) (lf 102814874558611)) (node (lf 9371806279240076607646) (lf 78073982910478) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1990851) (lf 675616911396077580) (lf 1990851) (lf 1990851)) (node (lf 3342667) (lf 945838390623125526) (lf 3342667) (lf 3342667))) (node (node (lf 3154452519) (lf 7600761203478323494936) (lf 1107994367904022598) (lf 3154452519)) (node (lf 119310502109321) (lf 141301337702436) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528305913909) (lf 78068681179150) (lf 66528305913909) (lf 66528305913909)) (node (lf 3506559) (lf 909811792090546202) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13624369291) (lf 981891931754414110) (lf 909835981346619428) (lf 13624369291)) (node (lf 29140480991253) (lf 6862945487022662680606) (lf 29140480991253) (lf 29140480991253)) (node (lf 118761551708356) (lf 639585921125171208) (lf 118761551708356) (lf 118761551708356)) (node (lf 1153060609606975676) (lf 1125977980356362254) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1243022086335823893) (lf 1144013272338382900) (lf 1108000964973576230) (lf 1243022086335823893)) (node (lf 104466222637210) (lf 7896026217641687826484) (lf 104466222637210) (lf 104466222637210)) (node (lf 104576584825608357357961290) (lf 1125974681820938248) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3473695) (lf 108858899480596) (lf 3473695) (lf 3473695))) (node (node (lf 51129237069845) (lf 1080983768276009050) (lf 1107996566926999602) (lf 51129237069845)) (node (lf 1548465) (lf 10804936724) (lf 1548465) (lf 1548465)) (node (lf 16107765928) (lf 76968632811532) (lf 16107765928) (lf 16107765928)) (node (lf 3539287) (lf 882787994900512790) (lf 3539287) (lf 3539287))) (node (node (lf 163831125229611) (lf 6715425574329711493144) (lf 9224480053213180903534) (lf 163831125229611)) (node (lf 1679437) (lf 3355787297) (lf 1679437) (lf 1679437)) (node (lf 69827109511223) (lf 9224047654872394416142) (lf 69827109511223) (lf 69827109511223)) (node (lf 954852740864573456) (lf 909811792090644506) (lf 954852740864573456) (lf 954852740864573456))))) (node (node (node (node (lf 1335435) (lf 918823944382414872) (lf 945840591391571994) (lf 1335435)) (node (lf 34637770743847) (lf 7895918118056491204636) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405532717255) (lf 945863679390810145) (lf 131405532717255) (lf 131405532717255)) (node (lf 113643749955258445950812216) (lf 1098956382188896270) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7527046286980775231620) (lf 810742501865848876) (lf 135247849947172) (lf 7527046286980775231620)) (node (lf 93696104730989123407757334) (lf 6715425577628246376478) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 7231799291609604079624) (lf 135804250415255) (lf 135804250415255)) (node (lf 1056893) (lf 2550431764) (lf 1056893) (lf 1056893))) (node (node (lf 963870386419859607) (lf 981886984287633466) (lf 891820483057057834) (lf 963870386419859607)) (node (lf 12685058221) (lf 137449759055994) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 891787500258377736) (lf 6241755165) (lf 6241755165)) (node (lf 3227955) (lf 693636808537489430) (lf 3227955) (lf 3227955))) (node (node (lf 86441664234464075638292494) (lf 6641530507245635469328) (lf 9224263857341322543172) (lf 86441664234464075638292494)) (node (lf 117111747289221) (lf 1107967979624341526) (lf 117111747289221) (lf 117111747289221)) (node (lf 1648386740299874350) (lf 891789696731267084) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3482023) (lf 7748542320551616135190) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319511) (lf 819744752848519196) (lf 137447141064740) (lf 319511)) (node (lf 3288719401) (lf 7379508363183486566428) (lf 3288719401) (lf 3288719401)) (node (lf 5436416017) (lf 1157559258209747018) (lf 5436416017) (lf 5436416017)) (node (lf 1702429936633724986) (lf 1125977980355821582) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 783713206245908618) (lf 819750800632234030) (lf 111055640870950) (lf 783713206245908618)) (node (lf 3825541145) (lf 9150422816960100646942) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 9076491713382424199176) (lf 5973385241) (lf 5973385241)) (node (lf 3293453) (lf 115454224154644) (lf 3293453) (lf 3293453))) (node (node (lf 972878685320454280) (lf 1080976071694614604) (lf 1071967769371164714) (lf 972878685320454280)) (node (lf 8523341871) (lf 88520081571852) (lf 8523341871) (lf 8523341871)) (node (lf 761945) (lf 9003083039456151584776) (lf 761945) (lf 761945)) (node (lf 3547567) (lf 891795194289356822) (lf 3547567) (lf 3547567))) (node (node (lf 270361) (lf 7379508356586416799760) (lf 9224444001326417690692) (lf 270361)) (node (lf 1646665) (lf 2818867233) (lf 1646665) (lf 1646665)) (node (lf 140753663541424) (lf 9224254819355742208012) (lf 140753663541424) (lf 140753663541424)) (node (lf 3342715) (lf 84665214205978) (lf 3342715) (lf 3342715)))) (node (node (node (lf 110512261177481) (lf 783715955963707422) (lf 130849266090020) (lf 110512261177481)) (node (lf 11879653521) (lf 7822338307344378200092) (lf 11879653521) (lf 11879653521)) (node (lf 48933972369429) (lf 7305541231908302716936) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727732019293) (lf 891790798793261070) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 720655664502898824) (lf 900818892459933748) (lf 945864778902454310) (lf 720655664502898824)) (node (lf 67624059232299) (lf 7822230229749414133804) (lf 67624059232299) (lf 67624059232299)) (node (lf 51133398278219) (lf 891787497707978760) (lf 51133398278219) (lf 51133398278219)) (node (lf 3244315) (lf 7248166932) (lf 3244315) (lf 3244315))) (node (node (lf 120409073885339) (lf 1080980469741125716) (lf 1107993268392067122) (lf 120409073885339)) (node (lf 499745) (lf 882794047180668942) (lf 499745) (lf 499745)) (node (lf 958573) (lf 76969169551372) (lf 958573) (lf 958573)) (node (lf 3440975) (lf 1107967979624382486) (lf 3440975) (lf 3440975))) (node (node (lf 1384489) (lf 6346391613663047041048) (lf 9076897071433748742214) (lf 1384489)) (node (lf 1663051) (lf 141303216980004) (lf 1663051) (lf 1663051)) (node (lf 139104664576181) (lf 1071934784021889038) (lf 139104664576181) (lf 139104664576181)) (node (lf 734172510832263184) (lf 1107970178647638042) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 42334217707533) (lf 1144003926154002462) (lf 1098987168514752548) (lf 42334217707533)) (node (lf 12617973941) (lf 8043537107742221467678) (lf 12617973941) (lf 12617973941)) (node (lf 134154915848388) (lf 675614712372822024) (lf 134154915848388) (lf 134154915848388)) (node (lf 69827243729007) (lf 82465922400276) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 47830836387863) (lf 927841589735833654) (lf 135247849947174) (lf 47830836387863)) (node (lf 137451705688218) (lf 8043618185729653817398) (lf 137451705688218) (lf 137451705688218)) (node (lf 120410684874907) (lf 945830694041829384) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211559) (lf 111057922768916) (lf 3211559) (lf 3211559))) (node (node (lf 85837127663781805736280084) (lf 1144034165206794330) (lf 1098993765584617522) (lf 85837127663781805736280084)) (node (lf 1515681) (lf 111061479538708) (lf 1515681) (lf 1515681)) (node (lf 16846250187) (lf 909804095509135372) (lf 16846250187) (lf 16846250187)) (node (lf 3539291) (lf 82470620250134) (lf 3539291) (lf 3539291))) (node (node (lf 33538124898341) (lf 7896026202248525037592) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551710733) (lf 17247862826) (lf 59928551710733) (lf 59928551710733)) (node (lf 1684415537855774774) (lf 693632411296284686) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 1116982327450206224) (lf 1098962979258777626) (lf 1116982327450206224) (lf 1116982327450206224))))) (node (node (node (node (lf 873787397950750852) (lf 963859940656201752) (lf 9076870025646728658970) (lf 873787397950750852)) (node (lf 61026049777679) (lf 9297870667660967264284) (lf 61026049777679) (lf 61026049777679)) (node (lf 130855776895174) (lf 1157555959272161348) (lf 130855776895174) (lf 130855776895174)) (node (lf 136905775554777) (lf 891790796242862094) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 43432789811215) (lf 918828892922937388) (lf 1126030756914511908) (lf 43432789811215)) (node (lf 1107989974287310998) (lf 7822230222052832739358) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804116066455) (lf 8781325793804024987656) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105597) (lf 108856349065236) (lf 2105597) (lf 2105597))) (node (node (lf 84626873552489231146975240) (lf 1135009371618508858) (lf 1071964470836232234) (lf 84626873552489231146975240)) (node (lf 16980091053) (lf 88519813136392) (lf 16980091053) (lf 16980091053)) (node (lf 8523604059) (lf 909801898767892488) (lf 8523604059) (lf 8523604059)) (node (lf 3359031) (lf 7305604289999667413014) (lf 3359031) (lf 3359031))) (node (node (lf 87421577519247) (lf 6198817656675055681552) (lf 9002920942854914785348) (lf 87421577519247)) (node (lf 954873085387358340) (lf 88521021095962) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 140203907735727) (lf 1071933684510441484) (lf 140203907735727) (lf 140203907735727)) (node (lf 3252619) (lf 9002956946363166375958) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1677860873) (lf 918823944650850332) (lf 111055640805412) (lf 1677860873)) (node (lf 3288702993) (lf 8043600157037493141532) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157846528083) (lf 141303619682412) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204713140411) (lf 945833992576712718) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 927837191354310794) (lf 927837191689322542) (lf 134148203626534) (lf 927837191354310794)) (node (lf 12416639145) (lf 8043699237328807100446) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 74770146426888) (lf 14564384981) (lf 14564384981)) (node (lf 3457297) (lf 135247849373716) (lf 3457297) (lf 3457297))) (node (node (lf 50031738724379) (lf 954876381639639118) (lf 1108000964973576234) (lf 50031738724379)) (node (lf 12819325087) (lf 882794047046451212) (lf 12819325087) (lf 12819325087)) (node (lf 663585) (lf 5682236762817187397644) (lf 663585) (lf 663585)) (node (lf 3457353) (lf 1071939182068531222) (lf 3457353) (lf 3457353))) (node (node (lf 1319065) (lf 7896107262643771342864) (lf 9002920943954426413126) (lf 1319065)) (node (lf 12101460473106039078920) (lf 107762944606244) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16846348531) (lf 9002902897670079692812) (lf 16846348531) (lf 16846348531)) (node (lf 3441021) (lf 909811792090529818) (lf 3441021) (lf 3441021)))) (node (node (node (lf 900812294115631236) (lf 837759151492251678) (lf 891820483057057828) (lf 900812294115631236)) (node (lf 168228903354419) (lf 8043735265026314502172) (lf 168228903354419) (lf 168228903354419)) (node (lf 64327135158293) (lf 5534662808028219293704) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792889672658419804) (lf 909805197302775822) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10403111059) (lf 954870335466537012) (lf 1126008766681628710) (lf 10403111059)) (node (lf 32439015923739) (lf 9298140892434703007788) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905995) (lf 1125974681820905480) (lf 52232909905995) (lf 52232909905995)) (node (lf 3375389) (lf 891820483057057812) (lf 3375389) (lf 3375389))) (node (node (lf 8043492070650799079562) (lf 981902377450422358) (lf 108858899480626) (lf 8043492070650799079562)) (node (lf 401441) (lf 1098956383061966862) (lf 401441) (lf 401441)) (node (lf 958501) (lf 1107962482066096140) (lf 958501) (lf 958501)) (node (lf 3277139) (lf 891795194289405974) (lf 3277139) (lf 3277139))) (node (node (lf 10920724719606218145800) (lf 7379409281792660979736) (lf 9224480033421971603530) (lf 10920724719606218145800)) (node (lf 181425459019851) (lf 137447141048353) (lf 181425459019851) (lf 181425459019851)) (node (lf 139104664330421) (lf 675618011847245838) (lf 139104664330421) (lf 139104664330421)) (node (lf 774708755769425936) (lf 891797393312661530) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 86321394720907) (lf 810740302842593320) (lf 111057922768932) (lf 86321394720907)) (node (lf 16376103093) (lf 7379472335485979164702) (lf 16376103093) (lf 16376103093)) (node (lf 47834326425623) (lf 74770146295816) (lf 47834326425623) (lf 47834326425623)) (node (lf 115457138711704186634616894) (lf 891795194289242132) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 47832447049751) (lf 981884785264377910) (lf 1126030756914511910) (lf 47832447049751)) (node (lf 4094124061) (lf 8043699252721969889338) (lf 4094124061) (lf 4094124061)) (node (lf 120410617757850) (lf 1107960283043086344) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162411) (lf 1071972167417741332) (lf 3162411) (lf 3162411))) (node (node (lf 87971467575436) (lf 1135043456478969976) (lf 137447141638194) (lf 87971467575436)) (node (lf 2105505) (lf 134149076582420) (lf 2105505) (lf 2105505)) (node (lf 7584194605) (lf 1098955282677268492) (lf 7584194605) (lf 7584194605)) (node (lf 3440993) (lf 7305793441184017317910) (lf 3440993) (lf 3440993))) (node (node (lf 59926403964941) (lf 8043681219631762702360) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758972100) (lf 141300532297778) (lf 13758972100) (lf 13758972100)) (node (lf 136905775308983) (lf 693632415188598798) (lf 136905775308983) (lf 136905775308983)) (node (lf 734173610880778264) (lf 7453367395972985421850) (lf 734173610880778264) (lf 734173610880778264))))) (node (node (node (node (lf 107761535877253) (lf 1134996726496591896) (lf 107756703236132) (lf 107761535877253)) (node (lf 131404458745999) (lf 8043537106642709839900) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071970524325265550) (lf 1107993271278157892) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16711884985) (lf 1125977980355788814) (lf 16711884985) (lf 16711884985))) (node (node (lf 87420906365067) (lf 963864889196724268) (lf 3355787302) (lf 87420906365067)) (node (lf 1515577) (lf 8043600158137004769310) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 693629111821877256) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3318163) (lf 130849265975316) (lf 3318163) (lf 3318163))) (node (node (lf 84628054252200188107194376) (lf 1080973872671359048) (lf 909835981346619434) (lf 84628054252200188107194376)) (node (lf 4228341815) (lf 945844441561317384) (lf 4228341815) (lf 4228341815)) (node (lf 6376054815) (lf 945830695786921992) (lf 6376054815) (lf 6376054815)) (node (lf 3506491) (lf 8781343815899115896854) (lf 3506491) (lf 3506491))) (node (node (lf 7010483411371519295630) (lf 6862900443329807499280) (lf 8781596042767016542276) (lf 7010483411371519295630)) (node (lf 5839069255) (lf 891801247240732698) (lf 5839069255) (lf 5839069255)) (node (lf 1144046262788374734) (lf 76973062111244) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3449251) (lf 1107967979624955926) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40134926082057) (lf 963859940924637212) (lf 134148203560996) (lf 40134926082057)) (node (lf 7583703057) (lf 7822257242551085383708) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 1126030759531855982) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372081034555501134042) (lf 7305793436785970806798) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 82208726765350394861289480) (lf 963877534318641198) (lf 909834881834975270) (lf 82208726765350394861289480)) (node (lf 12416622745) (lf 8855419026968287068190) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 945830694041714696) (lf 14564368585) (lf 14564368585)) (node (lf 3227925) (lf 108856349114388) (lf 3227925) (lf 3227925))) (node (node (lf 87421711769747) (lf 981897979403911246) (lf 1126030756914511914) (lf 87421711769747)) (node (lf 17114325175) (lf 725164211931660302) (lf 17114325175) (lf 17114325175)) (node (lf 17181638816) (lf 7231763265011608305676) (lf 17181638816) (lf 17181638816)) (node (lf 3195211) (lf 82466727837718) (lf 3195211) (lf 3195211))) (node (node (lf 3557105701) (lf 6420169582758764707864) (lf 9076743949046417866822) (lf 3557105701)) (node (lf 14564270279) (lf 108860308766756) (lf 14564270279) (lf 14564270279)) (node (lf 8389599349) (lf 1071933684510982156) (lf 8389599349) (lf 8389599349)) (node (lf 3359103) (lf 1107970178647621658) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10403029131) (lf 954870333990141982) (lf 1071964470836232228) (lf 10403029131)) (node (lf 31339638579237) (lf 9150566931048665137180) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530437) (lf 639585917232857096) (lf 119311307530437) (lf 119311307530437)) (node (lf 114852675792886373586534460) (lf 8781596013080202592270) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 29139004497941) (lf 981891933230809140) (lf 1098989367538040870) (lf 29139004497941)) (node (lf 94905178124558541550665754) (lf 8043618181331607306286) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072694859) (lf 909801896485928968) (lf 67626072694859) (lf 67626072694859)) (node (lf 3490077) (lf 1098986069003108372) (lf 3490077) (lf 3490077))) (node (node (lf 8043618172539877081226) (lf 1117010366271782998) (lf 1126008766681628722) (lf 8043618172539877081226)) (node (lf 1564849) (lf 10804822036) (lf 1564849) (lf 1564849)) (node (lf 16174882985) (lf 693631311247785996) (lf 16174882985) (lf 16174882985)) (node (lf 3391829) (lf 1071939182068580374) (lf 3391829) (lf 3391829))) (node (node (lf 101166882300040) (lf 7895918115857467949080) (lf 1108019656671527020) (lf 101166882300040)) (node (lf 129207314800843) (lf 108862456250406) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135041812513849524) (lf 7231799294908138962958) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 837759150552727568) (lf 1071941381091835930) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 95118293082253) (lf 927833893154439208) (lf 1126010965704917028) (lf 95118293082253)) (node (lf 65424767508519) (lf 7895981169550786134046) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 1071931485487005704) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204578889919) (lf 1071939182068416532) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 118208171548823) (lf 1135007172595253302) (lf 107756703334442) (lf 118208171548823)) (node (lf 8389107765) (lf 8855419042361449857082) (lf 8389107765) (lf 8389107765)) (node (lf 6241869909) (lf 7748515291257270468616) (lf 6241869909) (lf 6241869909)) (node (lf 3309867) (lf 134148204101652) (lf 3309867) (lf 3309867))) (node (node (lf 1302559) (lf 5829855753602429288464) (lf 1126034055449444402) (lf 1302559)) (node (lf 1663171) (lf 88520752709654) (lf 1663171) (lf 1663171)) (node (lf 7315497005) (lf 882782497342275596) (lf 7315497005) (lf 7315497005)) (node (lf 3539297) (lf 9002893895968383074326) (lf 3539297) (lf 3539297))) (node (node (lf 12617908397) (lf 6420178592157042720796) (lf 12617908397) (lf 12617908397)) (node (lf 1695823) (lf 134151224066098) (lf 1695823) (lf 1695823)) (node (lf 1144050661371822262) (lf 78068144439310) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 878296495538143256) (lf 9224254827052323602458) (lf 878296495538143256) (lf 878296495538143256)))))) (node (node (node (node (node (lf 1335429) (lf 837759151089598488) (lf 9076689881661633511450) (lf 1335429)) (node (lf 1433647) (lf 7526983236581629083676) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 1157533969039278148) (lf 61028197523471) (lf 61028197523471)) (node (lf 66528440393817) (lf 945833992576598030) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 6346382602072256233604) (lf 1116985077504344104) (lf 1126015363751493668) (lf 6346382602072256233604)) (node (lf 65425170161703) (lf 7527055295275178770462) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441748119) (lf 675614713446580232) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153061709118554302) (lf 1098962979258581012) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 819742003801809042) (lf 954865386523361338) (lf 130849266090026) (lf 819742003801809042)) (node (lf 12685107373) (lf 9298113888429124780108) (lf 12685107373) (lf 12685107373)) (node (lf 8389369941) (lf 9224254817156718952456) (lf 8389369941) (lf 8389369941)) (node (lf 3522863) (lf 1108019656671526932) (lf 3522863) (lf 3522863))) (node (node (lf 52228882915343) (lf 6862873421732043227152) (lf 8781541999571487998020) (lf 52228882915343)) (node (lf 5704851525) (lf 88520753250326) (lf 5704851525) (lf 5704851525)) (node (lf 62129856700463) (lf 1125976880844161036) (lf 62129856700463) (lf 62129856700463)) (node (lf 3342703) (lf 9002902903167637831702) (lf 3342703) (lf 3342703)))) (node (node (node (lf 188431) (lf 774708756574732316) (lf 130849265991716) (lf 188431)) (node (lf 130854635823246) (lf 6862972507520915324956) (lf 130854635823246) (lf 130854635823246)) (node (lf 5436448841) (lf 1157559257941311558) (lf 5436448841) (lf 5436448841)) (node (lf 68727731871803) (lf 78072573673486) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 113811198713999) (lf 1135001675037114412) (lf 137447141097510) (lf 113811198713999)) (node (lf 3825639465) (lf 7896044219945569435678) (lf 3825639465) (lf 3825639465)) (node (lf 5973401625) (lf 7748326140072920563720) (lf 5973401625) (lf 5973401625)) (node (lf 3547567) (lf 107756703236116) (lf 3547567) (lf 3547567))) (node (node (lf 828750302635278472) (lf 954875282128011340) (lf 1126008766681628714) (lf 828750302635278472)) (node (lf 4228309023) (lf 88520081440780) (lf 4228309023) (lf 4228309023)) (node (lf 778329) (lf 1098953083654602760) (lf 778329) (lf 778329)) (node (lf 3473729) (lf 82466190950422) (lf 3473729) (lf 3473729))) (node (node (lf 1318945) (lf 8043492064049366286352) (lf 1098986069003436100) (lf 1318945)) (node (lf 113263121064130) (lf 2550431777) (lf 113263121064130) (lf 113263121064130)) (node (lf 13577380161132323012656) (lf 7748515293456293724172) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3219847) (lf 9224470997635414523926) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110511187370117) (lf 756694358199435294) (lf 111055640870948) (lf 110511187370117)) (node (lf 11879686313) (lf 9297996768450533867548) (lf 11879686313) (lf 11879686313)) (node (lf 8929206032956583854226) (lf 630578717172793352) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9372076526007534436538) (lf 9076680867865308987406) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 79724190736521) (lf 1144009973803499566) (lf 1107993268392067110) (lf 79724190736521)) (node (lf 9150418326558640242840) (lf 7379508369780556333096) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711884953) (lf 1125974681820889096) (lf 16711884953) (lf 16711884953)) (node (lf 3473689) (lf 107756703334420) (lf 3473689) (lf 3473689))) (node (node (lf 120407060603027) (lf 963886879429279828) (lf 107759387836466) (lf 120407060603027)) (node (lf 516153) (lf 88520215904270) (lf 516153) (lf 516153)) (node (lf 1990819) (lf 76968230027276) (lf 1990819) (lf 1990819)) (node (lf 3391821) (lf 82470620151830) (lf 3391821) (lf 3391821))) (node (node (lf 3691323431) (lf 7895909108658213191704) (lf 1126008766681940038) (lf 3691323431)) (node (lf 13490495625) (lf 7248052257) (lf 13490495625) (lf 13490495625)) (node (lf 8389566517) (lf 882783596853755918) (lf 8389566517) (lf 8389566517)) (node (lf 3539327) (lf 945840589646381082) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1155085) (lf 1080953531370700830) (lf 945864778902454308) (lf 1155085)) (node (lf 64324987412517) (lf 7379454321087469649950) (lf 64324987412517) (lf 64324987412517)) (node (lf 134154915848402) (lf 9002650693891923230728) (lf 134154915848402) (lf 134154915848402)) (node (lf 140754468946108) (lf 9003083042754686468110) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1243039680132513813) (lf 837769597188259894) (lf 1126015363751493670) (lf 1243039680132513813)) (node (lf 137451705696443) (lf 8043618184630142189620) (lf 137451705696443) (lf 137451705696443)) (node (lf 104576584825608357357961242) (lf 882780298319118344) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490079) (lf 1098987168514752532) (lf 3490079) (lf 3490079))) (node (node (lf 51129237069837) (lf 1117012565295038554) (lf 1126010965704917042) (lf 51129237069837)) (node (lf 1548449) (lf 107756703195156) (lf 1548449) (lf 1548449)) (node (lf 16644636840) (lf 76969169682444) (lf 16644636840) (lf 16644636840)) (node (lf 3359067) (lf 891795194289471510) (lf 3359067) (lf 3359067))) (node (node (lf 1417261) (lf 7379508360984463310872) (lf 9224480056511715786868) (lf 1417261)) (node (lf 44535388921869) (lf 10804936746) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528440148023) (lf 693632410356760590) (lf 66528440148023) (lf 66528440148023)) (node (lf 963859940119330832) (lf 945840589646479386) (lf 963859940119330832) (lf 963859940119330832))))) (node (node (node (node (lf 1597579) (lf 927831143637172248) (lf 9224317877447106904090) (lf 1597579)) (node (lf 25841409253391) (lf 8043492070646436053020) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813078204559) (lf 945863684692525124) (lf 113813078204559) (lf 113813078204559)) (node (lf 13872528070710259286072) (lf 1125977980355772430) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1171471) (lf 819749701120606252) (lf 137447141638180) (lf 1171471)) (node (lf 135802102669463) (lf 6862999530218191224862) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 7305586267904576503816) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056889) (lf 2818867220) (lf 1056889) (lf 1056889))) (node (node (lf 963870386419851410) (lf 981891933633462330) (lf 909834881834975274) (lf 963870386419851410)) (node (lf 12685058205) (lf 725156514947497992) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 9002902895471056437256) (lf 8389369885) (lf 8389369885)) (node (lf 3277107) (lf 693636808805924886) (lf 3277107) (lf 3277107))) (node (node (lf 86441664369572614550798358) (lf 6862891436130552741904) (lf 7748542345840383574084) (lf 86441664369572614550798358)) (node (lf 954875284611965122) (lf 1107967980363235350) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 140203907735787) (lf 909804095509184524) (lf 140203907735787) (lf 140203907735787)) (node (lf 3506545) (lf 909809595349286934) (lf 3506545) (lf 3506545)))) (node (node (node (lf 581655) (lf 837759151358033948) (lf 3355787300) (lf 581655)) (node (lf 3288719377) (lf 7822230220953321111580) (lf 3288719377) (lf 3288719377)) (node (lf 7583965201) (lf 1098993765584617505) (lf 7583965201) (lf 7583965201)) (node (lf 140204713140467) (lf 882783596854001678) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 927828394321764490) (lf 837765199141748782) (lf 115454224252966) (lf 927828394321764490)) (node (lf 8120639529) (lf 9297996769550045495326) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 9224065665972369047560) (lf 8120901705) (lf 8120901705)) (node (lf 3326221) (lf 7248068628) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 1117004868713644108) (lf 1126010965704917034) (lf 1269787)) (node (lf 8523341855) (lf 141296639705100) (lf 8523341855) (lf 8523341855)) (node (lf 761889) (lf 9224443968341068857352) (lf 761889) (lf 761889)) (node (lf 3293509) (lf 909809593067274262) (lf 3293509) (lf 3293509))) (node (node (lf 270353) (lf 7822230214356251344912) (lf 9224480030123436720196) (lf 270353)) (node (lf 40136939708425) (lf 3355738145) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577896691) (lf 7453376395475658784780) (lf 16577896691) (lf 16577896691)) (node (lf 3375485) (lf 84665751076890) (lf 3375485) (lf 3375485)))) (node (node (node (lf 110512261243017) (lf 878297595452440606) (lf 134148203626532) (lf 110512261243017)) (node (lf 16174686377) (lf 8043699236229295472668) (lf 16174686377) (lf 16174686377)) (node (lf 51132995624981) (lf 7748263089678137262088) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727732019261) (lf 8781541969884674048014) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 792721505079378060) (lf 918833290969448500) (lf 108858899480614) (lf 792721505079378060)) (node (lf 67624059232283) (lf 9297969755648862617644) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626206978131) (lf 945830694041731080) (lf 67626206978131) (lf 67626206978131)) (node (lf 3277083) (lf 130849266090004) (lf 3277083) (lf 3277083))) (node (node (lf 102815008776331) (lf 1117009266760155220) (lf 1126007667169984562) (lf 102815008776331)) (node (lf 466993) (lf 1157533965415399438) (lf 466993) (lf 466993)) (node (lf 892997) (lf 76973061865484) (lf 892997) (lf 892997)) (node (lf 3457359) (lf 1125982378402299926) (lf 3457359) (lf 3457359))) (node (node (lf 26940786663461) (lf 6420178589958019465240) (lf 9224480031222948347974) (lf 26940786663461)) (node (lf 50033081294923) (lf 134148203511841) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104933028053) (lf 1098956382188765198) (lf 139104933028053) (lf 139104933028053)) (node (lf 734173610343907344) (lf 1125984577425555482) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 42334217805837) (lf 774711505823563816) (lf 1107994367903711268) (lf 42334217805837)) (node (lf 134153036562613) (lf 9297915704756752678942) (lf 134153036562613) (lf 134153036562613)) (node (lf 1761367) (lf 693629111150739464) (lf 1761367) (lf 1761367)) (node (lf 69827243728991) (lf 82466190835732) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 47832447000599) (lf 954863187500105782) (lf 137447141638182) (lf 47832447000599)) (node (lf 1548349) (lf 8855401025763917086774) (lf 1548349) (lf 1548349)) (node (lf 138003407855771) (lf 74774038855688) (lf 138003407855771) (lf 138003407855771)) (node (lf 3424553) (lf 1071967769371164692) (lf 3424553) (lf 3424553))) (node (node (lf 85837127663781805736280076) (lf 1117024659922944112) (lf 1108000964973576242) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 115454224113684) (lf 2105529) (lf 2105529)) (node (lf 137454927306954) (lf 945832893064970252) (lf 137454927306954) (lf 137454927306954)) (node (lf 3318163) (lf 1071939182068645910) (lf 3318163) (lf 3318163))) (node (node (lf 24741897609229) (lf 7379535382582227583000) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344237589254090412032012) (lf 141303619682346) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905775538391) (lf 7305604285601620901902) (lf 136905775538391) (lf 136905775538391)) (node (lf 1144003925214478352) (lf 1107970178647736346) (lf 1144003925214478352) (lf 1144003925214478352))))) (node (node (node (node (lf 9463472261) (lf 981874339165716504) (lf 9224443978236673507354) (lf 9463472261)) (node (lf 91277957943850287122169870) (lf 9371657643955939688476) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 113813011087502) (lf 1098986069003108385) (lf 113813011087502) (lf 113813011087502)) (node (lf 16712130777) (lf 78072573640718) (lf 16712130777) (lf 16712130777))) (node (node (lf 43433863553039) (lf 927836092177694764) (lf 1108019656671526948) (lf 43433863553039)) (node (lf 135252279746710) (lf 7896017198347805163550) (lf 135252279746710) (lf 135252279746710)) (node (lf 1108004270019068102) (lf 9002686722688942260232) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2105593) (lf 111055640756244) (lf 2105593) (lf 2105593))) (node (node (lf 84628054144109948558278664) (lf 1144016570873266234) (lf 1098986069003108394) (lf 84628054144109948558278664)) (node (lf 16980091037) (lf 88519813152776) (lf 16980091037) (lf 16980091037)) (node (lf 6376087583) (lf 8781559980984648679432) (lf 6376087583) (lf 6376087583)) (node (lf 3424567) (lf 7453178242589612261398) (lf 3424567) (lf 3424567))) (node (node (lf 105014032031895) (lf 6346391609265000529936) (lf 9076707919149887209540) (lf 105014032031895)) (node (lf 954875284410613892) (lf 88521021112346) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507191861423) (lf 1125976880844193804) (lf 132507191861423) (lf 132507191861423)) (node (lf 3375481) (lf 9076743922658138800150) (lf 3375481) (lf 3375481)))) (node (node (node (lf 22541666230281) (lf 927831143905607708) (lf 115454224187428) (lf 22541666230281)) (node (lf 7583703085) (lf 7379535384781250838556) (lf 7583703085) (lf 7583703085)) (node (lf 185823237144659) (lf 141303753916524) (lf 185823237144659) (lf 185823237144659)) (node (lf 139105067032763) (lf 78072573739022) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1187857) (lf 927848737299611694) (lf 135247849472038) (lf 1187857)) (node (lf 12416639129) (lf 8043708244528061857822) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 882780298319003656) (lf 14564384969) (lf 14564384969)) (node (lf 3490065) (lf 137447141064724) (lf 3490065) (lf 3490065))) (node (node (lf 50031738740763) (lf 954876383787122766) (lf 1126015363751493674) (lf 50031738740763)) (node (lf 17114325179) (lf 891789696731193356) (lf 17114325179) (lf 17114325179)) (node (lf 106390194915959185433296928) (lf 639588115316588556) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490121) (lf 1098960780235407382) (lf 3490121) (lf 3490121))) (node (node (lf 1319057) (lf 8043681215233716191248) (lf 9224281872839343685702) (lf 1319057)) (node (lf 119310502125765) (lf 141300398063652) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577880275) (lf 9076689873965052117004) (lf 16577880275) (lf 16577880275)) (node (lf 3473789) (lf 945840589646364698) (lf 3473789) (lf 3473789)))) (node (node (node (lf 900812294652502148) (lf 878304192522305566) (lf 909834881834975268) (lf 900812294652502148)) (node (lf 168229171789875) (lf 9298113862040845713436) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327135043605) (lf 639585916293333000) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672658419772) (lf 8781559984283183562766) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161207443) (lf 963869287243235380) (lf 945866977925742630) (lf 14161207443)) (node (lf 67623924949035) (lf 8855256906177794457646) (lf 67623924949035) (lf 67623924949035)) (node (lf 52232909905947) (lf 74770146476040) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391773) (lf 945863679390810132) (lf 3391773) (lf 3391773))) (node (node (lf 8043618172539944263826) (lf 981902379597906006) (lf 1071965570347876402) (lf 8043618172539944263826)) (node (lf 96718788214909369626001440) (lf 1107974028549603342) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 565285) (lf 675616912469835788) (lf 565285) (lf 565285)) (node (lf 3293523) (lf 909809593067323414) (lf 3293523) (lf 3293523))) (node (node (lf 10920724719606218129416) (lf 7526983234382605828120) (lf 9076870056433054236754) (lf 10920724719606218129416)) (node (lf 120410416455883) (lf 107756703236129) (lf 120410416455883) (lf 120410416455883)) (node (lf 1135043461982863572) (lf 675618011981463566) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 783715955024183312) (lf 909811792090578970) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 95117487743115) (lf 819747502097350696) (lf 1071967769371164708) (lf 95117487743115)) (node (lf 134153036562613) (lf 7527046288075924013086) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426781003799) (lf 882780298318872584) (lf 65426781003799) (lf 65426781003799)) (node (lf 115457138711704186097745982) (lf 909809593067159572) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 87421443301523) (lf 981891933365026870) (lf 1108019656671526950) (lf 87421443301523)) (node (lf 8389107771) (lf 8043708259921224646714) (lf 8389107771) (lf 8389107771)) (node (lf 137453652033690) (lf 1125974681821003784) (lf 137453652033690) (lf 137453652033690)) (node (lf 3195179) (lf 1098993765584617492) (lf 3195179) (lf 3195179))) (node (node (lf 103364831715482) (lf 1144050655733727352) (lf 1099009158747635762) (lf 103364831715482)) (node (lf 9445588753034933305504) (lf 82465788272662) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 68727060930637) (lf 1125976880844144652) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473761) (lf 7453367393773962166294) (lf 3473761) (lf 3473761))) (node (node (lf 59926403915789) (lf 9372062965723380514840) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713499443340) (lf 111061479538738) (lf 112713499443340) (lf 112713499443340)) (node (lf 140204310421719) (lf 8781343811501069385742) (lf 140204310421719) (lf 140204310421719)) (node (lf 878288798956634136) (lf 7748515301152875118618) (lf 878288798956634136) (lf 878288798956634136))))) (node (node (node (node (lf 122889) (lf 1144003925751349272) (lf 108856349081636) (lf 122889)) (node (lf 104465417232526) (lf 6641602571436743295004) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436465229) (lf 945864784204152902) (lf 5436465229) (lf 5436465229)) (node (lf 9445854497302812229816) (lf 78068681359374) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 96216999387275) (lf 981879287706239020) (lf 107756703268902) (lf 96216999387275)) (node (lf 3825655861) (lf 7379535385880762466334) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 693629112224530440) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 134148203511828) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462601) (lf 1117002669690388552) (lf 945864778902454314) (lf 101715094462601)) (node (lf 4228341807) (lf 141296371859464) (lf 4228341807) (lf 4228341807)) (node (lf 8523604047) (lf 8781596009781667708936) (lf 8523604047) (lf 8523604047)) (node (lf 3350935) (lf 9002704744784033169430) (lf 3350935) (lf 3350935))) (node (node (lf 720663361889681550) (lf 7379409277394614468624) (lf 9002956971651933814852) (lf 720663361889681550)) (node (lf 5839118407) (lf 1157533966220705818) (lf 5839118407) (lf 5839118407)) (node (lf 1144046262788374702) (lf 1098955282677383180) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3473785) (lf 1125982378402873366) (lf 3473785) (lf 3473785)))) (node (node (node (lf 84122371432581) (lf 981874339434151964) (lf 135247849406500) (lf 84122371432581)) (node (lf 11879702701) (lf 7896044218846057807900) (lf 11879702701) (lf 11879702701)) (node (lf 133605361361107) (lf 1157560360539963508) (lf 133605361361107) (lf 133605361361107)) (node (lf 9372081034555501134010) (lf 7453367389375915655182) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 82209907356971112272592904) (lf 981880387217866798) (lf 945863679390810150) (lf 82209907356971112272592904)) (node (lf 16711622837) (lf 9150566932148176764958) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 74774038741000) (lf 16711885013) (lf 16711885013)) (node (lf 3293461) (lf 115454224187412) (lf 3293461) (lf 3293461))) (node (node (lf 87421711769739) (lf 1080977171206242382) (lf 1108019656671526954) (lf 87421711769739)) (node (lf 12819226783) (lf 693632416597884942) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 639588120148426764) (lf 1990891) (lf 1990891)) (node (lf 3244363) (lf 882787994900414486) (lf 3244363) (lf 3244363))) (node (node (lf 3557138469) (lf 6641530511643681980440) (lf 9224317901636362715206) (lf 3557138469)) (node (lf 119310502125705) (lf 141300532297764) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727597867093) (lf 1125976880844734476) (lf 68727597867093) (lf 68727597867093)) (node (lf 3383707) (lf 1125984577425539098) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13624254603) (lf 963859941058854942) (lf 1098986069003108388) (lf 13624254603)) (node (lf 33538661834789) (lf 9298140883638609985564) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704738771155) (lf 7231763262812585050120) (lf 134704738771155) (lf 134704738771155)) (node (lf 139105067245757) (lf 9002956941965119864846) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 46731190542357) (lf 1080962877555081268) (lf 1126010965704917030) (lf 46731190542357)) (node (lf 94905178124558541550600218) (lf 9297996778346138517550) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 50033349713947) (lf 945830694041763848) (lf 50033349713947) (lf 50033349713947)) (node (lf 3359007) (lf 1126007667169984532) (lf 3359007) (lf 3359007))) (node (node (lf 1286173) (lf 1135024764781297750) (lf 945866977925742642) (lf 1286173)) (node (lf 1564833) (lf 17247272980) (lf 1564833) (lf 1564833)) (node (lf 16711753897) (lf 693631311784656908) (lf 16711753897) (lf 16711753897)) (node (lf 3359063) (lf 1098960780235456534) (lf 3359063) (lf 3359063))) (node (node (lf 32438747504683) (lf 8043492068447412797464) (lf 1126034055449444460) (lf 32438747504683)) (node (lf 8634004080183119200394) (lf 115459526115366) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135043461982617780) (lf 7453160223793056235534) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 900809545336029200) (lf 1125984577425588250) (lf 900809545336029200) (lf 900809545336029200)))) (node (node (node (lf 112710479126669) (lf 954855490918711336) (lf 115455969345572) (lf 112710479126669)) (node (lf 34638307680295) (lf 8043555122140730982430) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511405016791359471638) (lf 1098953083653881864) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204578824383) (lf 1098960780235292692) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 118209782161559) (lf 1144014371850010678) (lf 108856349179946) (lf 118209782161559)) (node (lf 4094009373) (lf 9150566947541339553850) (lf 4094009373) (lf 4094009373)) (node (lf 6241869901) (lf 882780301003620360) (lf 6241869901) (lf 6241869901)) (node (lf 3326251) (lf 135247849947156) (lf 3326251) (lf 3326251))) (node (node (lf 17044242358287) (lf 6198790635077291409424) (lf 1126035154961088562) (lf 17044242358287)) (node (lf 1728707) (lf 882787994900373526) (lf 1728707) (lf 1728707)) (node (lf 68726792233005) (lf 891789696731234316) (lf 68726792233005) (lf 68726792233005)) (node (lf 3211631) (lf 9076680872263355498518) (lf 3211631) (lf 3211631))) (node (node (lf 11812577420) (lf 6641539521041959993372) (lf 11812577420) (lf 11812577420)) (node (lf 52232104534087) (lf 141303619682354) (lf 52232104534087) (lf 52232104534087)) (node (lf 1117028513516011702) (lf 78068681310222) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 783715955561054232) (lf 7453376403172240179226) (lf 783715955561054232) (lf 783715955561054232)))))) (node (node (node (node (node (lf 1597573) (lf 878304192119652376) (lf 9224263834251578359834) (lf 1597573)) (node (lf 26941189349415) (lf 7600770212876601507868) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465358) (lf 909834887673495620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528440393785) (lf 78072573624334) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 7526974222789667537028) (lf 1144006675268616232) (lf 130849266565156) (lf 7526974222789667537028)) (node (lf 65424633159703) (lf 7822203200455068467230) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 675614713715015688) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153061708850118846) (lf 1107970178647539732) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 963857191877664914) (lf 963872585778118714) (lf 134148203626538) (lf 963857191877664914)) (node (lf 12685107357) (lf 88520216551438) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 7453376393276635529224) (lf 6241820701) (lf 6241820701)) (node (lf 3162419) (lf 1126034055449444372) (lf 3162419) (lf 3162419))) (node (node (lf 52231030431771) (lf 7379382255796850196496) (lf 9002902928456405270596) (lf 52231030431771)) (node (lf 1459212463857270853) (lf 141297311383574) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 69826438094895) (lf 76969169731596) (lf 69826438094895) (lf 69826438094895)) (node (lf 3441009) (lf 9076689879462610255894) (lf 3441009) (lf 3441009)))) (node (node (node (lf 319503) (lf 783715955829489692) (lf 134148203528228) (lf 319503)) (node (lf 1450033) (lf 8043564128240474112028) (lf 1450033) (lf 1450033)) (node (lf 5436448785) (lf 945866983227408458) (lf 5436448785) (lf 5436448785)) (node (lf 69827243499579) (lf 1071934784022069262) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 113810124955787) (lf 1144008874291871788) (lf 107756703334438) (lf 113810124955787)) (node (lf 3825639449) (lf 8043618172535514284062) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 693629116653715464) (lf 5973385289) (lf 5973385289)) (node (lf 3178765) (lf 108856349081620) (lf 3178765) (lf 3178765))) (node (node (lf 972878685320454294) (lf 954875284275494988) (lf 945866977925742634) (lf 972878685320454294)) (node (lf 8523341879) (lf 675616918576742412) (lf 8523341879) (lf 8523341879)) (node (lf 778321) (lf 1107960283043561480) (lf 778321) (lf 778321)) (node (lf 3506497) (lf 82466727821334) (lf 3506497) (lf 3506497))) (node (node (lf 270367) (lf 9297870661063897497616) (lf 1126007667170312260) (lf 270367)) (node (lf 117661167575234) (lf 10804838436) (lf 117661167575234) (lf 117661167575234)) (node (lf 13577380161132188794928) (lf 882782500026875916) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3244411) (lf 9224480004834669281302) (lf 3244411) (lf 3244411)))) (node (node (node (lf 92919001391241) (lf 774708756708950046) (lf 115454224252964) (lf 92919001391241)) (node (lf 11879686289) (lf 9371783744745506291740) (lf 11879686289) (lf 11879686289)) (node (lf 8929206034056095482002) (lf 630578717978099720) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2072701) (lf 9224254820455253835790) (lf 2072701) (lf 2072701))) (node (node (lf 97316511015053) (lf 819754099167117364) (lf 1126007667169984550) (lf 97316511015053)) (node (lf 1531963) (lf 8043618178033072422952) (lf 1531963) (lf 1531963)) (node (lf 9150562459341049888920) (lf 74770146443272) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3490073) (lf 108856349179924) (lf 3490073) (lf 3490073))) (node (node (lf 102814874558603) (lf 963886881576763476) (lf 1071964470836232242) (lf 102814874558603)) (node (lf 516145) (lf 78073983025166) (lf 516145) (lf 516145)) (node (lf 1597603) (lf 76968364245004) (lf 1597603) (lf 1597603)) (node (lf 3457357) (lf 1071939182068547606) (lf 3457357) (lf 3457357))) (node (node (lf 3691372583) (lf 8043483061248158040088) (lf 9003083073541012045894) (lf 3691372583)) (node (lf 14564270217) (lf 10805411876) (lf 14564270217) (lf 14564270217)) (node (lf 68727329169461) (lf 945833992576466958) (lf 68727329169461) (lf 68727329169461)) (node (lf 734170311808974864) (lf 84669643407386) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 24740957921293) (lf 1116982328389730334) (lf 108858899480612) (lf 24740957921293)) (node (lf 64324987412501) (lf 7600815249972386922526) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098997070630109380) (lf 9076437670186895654920) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140754468896956) (lf 9224443971639603740686) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1237015) (lf 900819991971561526) (lf 130849266565158) (lf 1237015)) (node (lf 1126004373065261210) (lf 9297996781644673400884) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 104576584825608357357895706) (lf 891787497708077064) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522847) (lf 1107994367903711252) (lf 3522847) (lf 3522847))) (node (node (lf 85835946946058649289785356) (lf 1135026963804553306) (lf 115455969345586) (lf 85835946946058649289785356)) (node (lf 2105533) (lf 107762944606228) (lf 2105533) (lf 2105533)) (node (lf 16846282987) (lf 882782497342259212) (lf 16846282987) (lf 16846282987)) (node (lf 3391835) (lf 909809593067388950) (lf 3391835) (lf 3391835))) (node (node (lf 26941055131685) (lf 7896017195049270280216) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551710789) (lf 141300398063658) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826975031351) (lf 693632410490978318) (lf 69826975031351) (lf 69826975031351)) (node (lf 963877532305375248) (lf 84669643505690) (lf 963877532305375248) (lf 963877532305375248))))) (node (node (node (node (lf 1335443) (lf 954852741401444376) (lf 1098962979259252762) (lf 1335443)) (node (lf 61026049810471) (lf 8855148809891132719132) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532717199) (lf 1157540566109143108) (lf 131405532717199) (lf 131405532717199)) (node (lf 13872528070710125068344) (lf 78068681326606) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 2080514063) (lf 837764099630121004) (lf 1099009158747635748) (lf 2080514063)) (node (lf 104465954168982) (lf 7379508364282998194206) (lf 104465954168982) (lf 104465954168982)) (node (lf 118211661586583) (lf 7748308125674411048968) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056881) (lf 3355738132) (lf 1056881) (lf 1056881))) (node (node (lf 1253401) (lf 1080966176089964602) (lf 945863679390810154) (lf 1253401)) (node (lf 16980091061) (lf 630578723279699976) (lf 16980091061) (lf 16980091061)) (node (lf 6376087639) (lf 9076689871766028861448) (lf 6376087639) (lf 6376087639)) (node (lf 3309875) (lf 693636809342795798) (lf 3309875) (lf 3309875))) (node (node (lf 86441664369572614550798350) (lf 7379400270195359711248) (lf 909834884116725828) (lf 86441664369572614550798350)) (node (lf 7822338331541218279556) (lf 1125988427595989014) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507192090799) (lf 945832893065019404) (lf 132507192090799) (lf 132507192090799)) (node (lf 3539313) (lf 9224281846451064619030) (lf 3539313) (lf 3539313)))) (node (node (node (lf 581671) (lf 878304192388087836) (lf 107756703268900) (lf 581671)) (node (lf 7583703087) (lf 8043591149838238384156) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 1157559258746617938) (lf 1728595) (lf 1728595)) (node (lf 140204713140459) (lf 891790796242960398) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 927837190414786698) (lf 900815593925050414) (lf 7248166950) (lf 927837190414786698)) (node (lf 8120639513) (lf 9371783745845017919518) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 74769341120520) (lf 5973286937) (lf 5973286937)) (node (lf 3375377) (lf 130849265991700) (lf 3375377) (lf 3375377))) (node (node (lf 32437673631771) (lf 1135019267223158860) (lf 115455969345578) (lf 32437673631771)) (node (lf 12819325111) (lf 88520081686540) (lf 12819325111) (lf 12819325111)) (node (lf 1056857) (lf 9224470989938833129480) (lf 1056857) (lf 1056857)) (node (lf 3211591) (lf 945838390623109142) (lf 3211591) (lf 3211591))) (node (node (lf 1319071) (lf 8043618164838932889616) (lf 7748542346939895201862) (lf 1319071)) (node (lf 44535120453641) (lf 10804936740) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846332147) (lf 7748524300655548481548) (lf 16846332147) (lf 16846332147)) (node (lf 3391869) (lf 882790193923653658) (lf 3391869) (lf 3391869)))) (node (node (node (lf 756688309946753156) (lf 810737553727979550) (lf 135247849472036) (lf 756688309946753156)) (node (lf 16174686353) (lf 9298077833243826683932) (lf 16174686353) (lf 16174686353)) (node (lf 64327135158341) (lf 8781280757807751200776) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329366109) (lf 9002902898769591320590) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 792721505079378056) (lf 927840490224205876) (lf 1071965570347876390) (lf 792721505079378056)) (node (lf 34638576115755) (lf 8043618180232095678508) (lf 34638576115755) (lf 34638576115755)) (node (lf 51133398212635) (lf 74774038757384) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293467) (lf 134148203626516) (lf 3293467) (lf 3293467))) (node (node (lf 120409073901723) (lf 1135023665269669972) (lf 909835981346619442) (lf 120409073901723)) (node (lf 466977) (lf 88520216379406) (lf 466977) (lf 466977)) (node (lf 892965) (lf 1071933684510261260) (lf 892965) (lf 892965)) (node (lf 3195219) (lf 82466727870486) (lf 3195219) (lf 3195219))) (node (node (lf 22542605918217) (lf 6641539518842936737816) (lf 1098989367538319434) (lf 22542605918217)) (node (lf 181424653697099) (lf 134151224066084) (lf 181424653697099) (lf 181424653697099)) (node (lf 139104933028021) (lf 1125977980355641358) (lf 139104933028021) (lf 139104933028021)) (node (lf 878288798419763216) (lf 84665751126042) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 1207006484530069517) (lf 783718705078321192) (lf 1126008766681628708) (lf 1207006484530069517)) (node (lf 134153036562613) (lf 6420241643651337650206) (lf 134153036562613) (lf 134153036562613)) (node (lf 52232641470535) (lf 74769206771720) (lf 52232641470535) (lf 52232641470535)) (node (lf 69826975227999) (lf 82466727706644) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3691241495) (lf 963870386754863158) (lf 1099009158747635750) (lf 3691241495)) (node (lf 4094124085) (lf 9298122883533751631926) (lf 4094124085) (lf 4094124085)) (node (lf 138003407790235) (lf 1071931485487251464) (lf 138003407790235) (lf 138003407790235)) (node (lf 3506473) (lf 1107996566926999572) (lf 3506473) (lf 3506473))) (node (node (lf 85837127663781805736230924) (lf 1135039058432458864) (lf 1126015363751493682) (lf 85837127663781805736230924)) (node (lf 1450145) (lf 134148203487252) (lf 1450145) (lf 1450145)) (node (lf 8389533805) (lf 76973061996556) (lf 8389533805) (lf 8389533805)) (node (lf 3375457) (lf 1098960780235522070) (lf 3375457) (lf 3375457))) (node (node (lf 59926403964965) (lf 8043618169236979400728) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114897932) (lf 107762944606258) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140204444672215) (lf 7453178238191565750286) (lf 140204444672215) (lf 140204444672215)) (node (lf 734172511369134104) (lf 1125984577425653786) (lf 734172511369134104) (lf 734172511369134104))))) (node (node (node (node (lf 13221568645) (lf 1080953530968047640) (lf 2818883620) (lf 13221568645)) (node (lf 91277957943850287122137102) (lf 6862945485923151052828) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130855776895118) (lf 1098986072023400516) (lf 130855776895118) (lf 130855776895118)) (node (lf 16712130745) (lf 1071934784022036494) (lf 16712130745) (lf 16712130745))) (node (node (lf 3154370575) (lf 954857689941966892) (lf 1126034055449444388) (lf 3154370575)) (node (lf 1107989974287310998) (lf 8043591150937750011934) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 972895731106496662) (lf 9076473698983914684424) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2105585) (lf 115454224138260) (lf 2105585) (lf 2105585))) (node (node (lf 84628054252200188107210772) (lf 954873083104755784) (lf 1107993268392067114) (lf 84628054252200188107210772)) (node (lf 9298010295745849426076) (lf 88519813251080) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6376054863) (lf 9002920909869565952008) (lf 6376054863) (lf 6376054863)) (node (lf 3359035) (lf 7748326147769501958166) (lf 3359035) (lf 3359035))) (node (node (lf 105014032031887) (lf 6420178585559972954128) (lf 9224281871739832057924) (lf 105014032031887)) (node (lf 1630279) (lf 88521021210650) (lf 1630279) (lf 1630279)) (node (lf 140203773485263) (lf 882782497342373900) (lf 140203773485263) (lf 140203773485263)) (node (lf 3408249) (lf 9224317875248083648534) (lf 3408249) (lf 3408249)))) (node (node (node (lf 40133852274697) (lf 954852741669879836) (lf 7248101412) (lf 40133852274697)) (node (lf 3288670225) (lf 7527109337371195686940) (lf 3288670225) (lf 3288670225)) (node (lf 185823505580115) (lf 137449758998636) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204578660539) (lf 1071934784022134798) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 9346855575561) (lf 954858789453594670) (lf 137447141163046) (lf 9346855575561)) (node (lf 16711622839) (lf 8043735266125826129950) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 891787497707962376) (lf 16711885015) (lf 16711885015)) (node (lf 3522833) (lf 3355787284) (lf 3522833) (lf 3522833))) (node (node (lf 1270064576834273307) (lf 963883580894396494) (lf 137447141638186) (lf 1270064576834273307)) (node (lf 12819292335) (lf 76973061971980) (lf 12819292335) (lf 12819292335)) (node (lf 2105561) (lf 639588115719241740) (lf 2105561) (lf 2105561)) (node (lf 3539273) (lf 1107967979624366102) (lf 3539273) (lf 3539273))) (node (node (lf 29140078370853) (lf 5829873772398985314328) (lf 8781596043866528170054) (lf 29140078370853)) (node (lf 13490512069) (lf 108856349065249) (lf 13490512069) (lf 13490512069)) (node (lf 16846315731) (lf 9224263826554996965388) (lf 16846315731) (lf 16846315731)) (node (lf 3506557) (lf 84669643391002) (lf 3506557) (lf 3506557)))) (node (node (node (lf 900812294652559497) (lf 927831144039825438) (lf 945863679390810148) (lf 900812294652559497)) (node (lf 168229171806259) (lf 8043744272225569259548) (lf 168229171806259) (lf 168229171806259)) (node (lf 102762974726248130400632852) (lf 639585916427550728) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 114852675792889672658288700) (lf 9224281842053018107918) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161240211) (lf 963877534721294388) (lf 111057922768934) (lf 14161240211)) (node (lf 67623924949019) (lf 9371765740242601426990) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232909840411) (lf 882780298319052808) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 107759387836436) (lf 3440925) (lf 3440925))) (node (node (lf 8043618172539944263818) (lf 1080981569252753494) (lf 1098987168514752562) (lf 8043618172539944263818)) (node (lf 1564861) (lf 1125988427059118094) (lf 1564861) (lf 1564861)) (node (lf 16712081609) (lf 7305586270103599759372) (lf 16712081609) (lf 16712081609)) (node (lf 3342675) (lf 945838390623158294) (lf 3342675) (lf 3342675))) (node (node (lf 11879653513) (lf 7600770210677578252312) (lf 9076897078030818508882) (lf 11879653513)) (node (lf 129206509478091) (lf 107762944606246) (lf 129206509478091) (lf 129206509478091)) (node (lf 1135043461982863540) (lf 675618012249899022) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 810737552788455440) (lf 945840589646413850) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 86321394720901) (lf 837761900606865448) (lf 1098989367538040868) (lf 86321394720901)) (node (lf 1499191) (lf 7600833264370896437278) (lf 1499191) (lf 1499191)) (node (lf 65427317907527) (lf 891787497707831304) (lf 65427317907527) (lf 65427317907527)) (node (lf 115457138711701987074490430) (lf 945838390622994452) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 100615582834835) (lf 1080963977066709046) (lf 1126034055449444390) (lf 100615582834835)) (node (lf 4094074925) (lf 8043735281518988918842) (lf 4094074925) (lf 4094074925)) (node (lf 137453651968154) (lf 7305793433487435923464) (lf 137453651968154) (lf 137453651968154)) (node (lf 3244331) (lf 1108000964973576212) (lf 3244331) (lf 3244331))) (node (node (lf 846764701413228684) (lf 1144052854756982908) (lf 1108016358136594482) (lf 846764701413228684)) (node (lf 1614019) (lf 88520752660502) (lf 1614019) (lf 1614019)) (node (lf 68727060930605) (lf 76968632827916) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490145) (lf 7748515298953851863062) (lf 3490145) (lf 3490145))) (node (node (lf 90673421238059478307602444) (lf 6198817663272125448220) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758972044) (lf 10805411890) (lf 13758972044) (lf 13758972044)) (node (lf 140204310192311) (lf 9224065669270903930894) (lf 140204310192311) (lf 140204310192311)) (node (lf 756694357796782104) (lf 882790196608270362) (lf 756694357796782104) (lf 756694357796782104))))) (node (node (node (node (lf 188425) (lf 734173611149213724) (lf 111055640772644) (lf 188425)) (node (lf 130854635831471) (lf 6862963500321660567580) (lf 130854635831471) (lf 130854635831471)) (node (lf 5436465225) (lf 1157540566243360838) (lf 5436465225) (lf 5436465225)) (node (lf 2056315) (lf 882783596853936142) (lf 2056315) (lf 2056315))) (node (node (lf 113809185431691) (lf 981891932693938220) (lf 108856349114406) (lf 113809185431691)) (node (lf 3825655849) (lf 7527109338470707314718) (lf 3825655849) (lf 3825655849)) (node (lf 5973401685) (lf 693629112761401352) (lf 5973401685) (lf 5973401685)) (node (lf 3449251) (lf 135247849357332) (lf 3449251) (lf 3449251))) (node (node (lf 119307280507017) (lf 1135017068199903304) (lf 108858899480618) (lf 119307280507017)) (node (lf 4228341791) (lf 1098966828892192776) (lf 4228341791) (lf 4228341791)) (node (lf 6375989279) (lf 9002956938666584981512) (lf 6375989279) (lf 6375989279)) (node (lf 3375425) (lf 9076491721079005593622) (lf 3375425) (lf 3375425))) (node (node (lf 855771900802187414) (lf 7526983229984559317008) (lf 9076743947946906239044) (lf 855771900802187414)) (node (lf 1468220762757857351) (lf 88521021685786) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1080995317913600174) (lf 1107962482066341900) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3506553) (lf 9003083047152732979222) (lf 3506553) (lf 3506553)))) (node (node (node (lf 92918464454789) (lf 981891931620196380) (lf 137447141097508) (lf 92918464454789)) (node (lf 11879702697) (lf 8043618171436002656284) (lf 11879702697) (lf 11879702697)) (node (lf 8929206034056162730178) (lf 1126035157578367094) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9372081034555501002938) (lf 882783599538503694) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 82209907429036952849072140) (lf 1080959579020197934) (lf 107759387836454) (lf 82209907429036952849072140)) (node (lf 12416524441) (lf 9298140884738121613342) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 1071931485487136776) (lf 14564368537) (lf 14564368537)) (node (lf 3375385) (lf 7248101396) (lf 3375385) (lf 3375385))) (node (node (lf 102815008792731) (lf 1117005968225271886) (lf 891820483057057842) (lf 102815008792731)) (node (lf 17114325167) (lf 78067741761550) (lf 17114325167) (lf 17114325167)) (node (lf 1925315) (lf 8781289767206029213708) (lf 1925315) (lf 1925315)) (node (lf 3260747) (lf 891795194289373206) (lf 3260747) (lf 3260747))) (node (node (lf 1315079681447624741) (lf 6862891440528599253016) (lf 1071965570348187718) (lf 1315079681447624741)) (node (lf 13490512009) (lf 115454224138273) (lf 13490512009) (lf 13490512009)) (node (lf 68727597867061) (lf 9076897039547911536652) (lf 68727597867061) (lf 68727597867061)) (node (lf 3441023) (lf 84665751093274) (lf 3441023) (lf 3441023)))) (node (node (node (lf 10403045515) (lf 963877533244899358) (lf 1107993268392067108) (lf 10403045515)) (node (lf 33538661834773) (lf 9371927859933582409756) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704470319301) (lf 7305550239107557474312) (lf 134704470319301) (lf 134704470319301)) (node (lf 140754468946164) (lf 9224317870850037137422) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 46732801155093) (lf 1116991674574110772) (lf 115455969345574) (lf 46732801155093)) (node (lf 138001394393243) (lf 9371783754641110941742) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072694811) (lf 1098953083654062088) (lf 67626072694811) (lf 67626072694811)) (node (lf 3408159) (lf 909835981346619412) (lf 3408159) (lf 3408159))) (node (node (lf 15944730714125) (lf 1144031964036055126) (lf 111057922768946) (lf 15944730714125)) (node (lf 2105535) (lf 10804838420) (lf 2105535) (lf 2105535)) (node (lf 16644964552) (lf 9224065668171392303116) (lf 16644964552) (lf 16644964552)) (node (lf 3424599) (lf 1107967979624415254) (lf 3424599) (lf 3424599))) (node (node (lf 163830319906859) (lf 6420223625954293252120) (lf 9076897093423981297774) (lf 163830319906859)) (node (lf 8634058123378647646346) (lf 10805411878) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023543) (lf 8781325797102559870990) (lf 2023543) (lf 2023543)) (node (lf 918823943845543952) (lf 882790193923768346) (lf 918823943845543952) (lf 918823943845543952)))) (node (node (node (lf 112711552868493) (lf 954870334661230632) (lf 1071972167417741348) (lf 112711552868493)) (node (lf 30239992635415) (lf 6641611579735509680158) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215052822) (lf 1107960283042840584) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310388927) (lf 1107967979624251412) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 100615985488019) (lf 900822190994817082) (lf 111055640870954) (lf 100615985488019)) (node (lf 8389107757) (lf 9298140900131284402234) (lf 8389107757) (lf 8389107757)) (node (lf 8389369947) (lf 8781532959386884407304) (lf 8389369947) (lf 8389369947)) (node (lf 3457325) (lf 137447141638164) (lf 3457325) (lf 3457325))) (node (node (lf 34636696870935) (lf 6346364587667236257808) (lf 7453376426261984362564) (lf 34636696870935)) (node (lf 1613893) (lf 882794047717539862) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 76973062012940) (lf 1957999) (lf 1957999)) (node (lf 3260783) (lf 9224254824853300346902) (lf 3260783) (lf 3260783))) (node (node (lf 103365905588364) (lf 6715326497336932417564) (lf 103365905588364) (lf 103365905588364)) (node (lf 61028197556295) (lf 135247849472033) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144050661371592886) (lf 882783596853886990) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 878297595049787416) (lf 7748524308352129875994) (lf 878297595049787416) (lf 878297595049787416)))))))
set_option maxRecDepth 524288 in
private def p38004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14142e3865a9d8f09941348ec6a5370abc25886b38a6a1acc08b52998972049a1b9c3b706e54a5e1f8805d010d4a563958736a527035c93b529181ba141c932528f8f1a1ad63bc86b4a51b08ec21680bea517123c0834b0183560abc258811724da183a560c7b70db71de436d4aaf8b5a152252fc3b900a91c863d78720948f2abc52f8a47026a2852557cac1155e04c4580528986f21522943c55516551b9e1c483f88d4b1a943734b4d969a169a560c133025e2b02942c2d903c14a060d49280a50712a40d482af01ba4a0608d86d502d5493e180850d0cae493c305527f8876118a93ec2a9035212c406d8116a4f706ac28680db24d149960d59264a4f3034c93bc05b00251c8e1aa81190e461b0e3cd86c2a4eb1c8c1aa5235a46a0d52939c1ab0236030c938c6c30f361ac2389c7bd0e254806900816ca4df0abc305811b24db1e7c363c7790d8d49ae0308012a4d30c040b752678dba1dba359c6c30f361dca350c6a10d651b763de86dca4cb046c36a816ea4c71e943c85261886a2e84129525f89b6491a92ec5350c1e1a7c3b9525b878a0e4235bc6a50d6d1b5636a87b10d811e263508788a4b316e413a5257802a080a92ac0d700251cce3ce878b0e651bc635286f0a4a715540ea5251847610b42d3524f8f2e1ebe3d887aea49b16f425485050c1e115c3ad8796980b2f640178c048e5b1db4396524b8b621522924c6a50d9101162db8044a48f0b545f3524580be056a921c19302a5011634986910c7613b40225241891e48ca91fc0d700be004a91ec4db086d48ee348853aa4730c8c14e8354a46f128c34682a30646179491152358d3e1c8a919c3790751051e900816e8287051c0a18012a463016c044522f861a05d60d881748f3314d43cc87728eef14d43bb8458a45b1a2427d8627245314d49148672a45714d45fc9229a3f21dba913c1b10a7548961be8496a4470d543cc87228f771eec3de87aca44306c4183832f06e9487e19b828ea43b484c279521b86d20d6410e52198b5e15220abc4bb08c905560ab800902a935e614182871af12d765ae8b5b06e9485e1ea8414a42b1c841aa52138882110c2db84f6a4230f541fb439386ee0e4a8fdd1fb06a9483e1bb8394a41b0de4009520b84fe3aca904c05b0109481e2d985f893eb1a2434689f4a40b0b5412b52038d4a1dea3ccc60d0d3f1a7c3cc52018a6a1b543d887708eef1dc43adc7b10eb51a8e35187770a6947fe836847321051bfe37f878b0f6947f614e85e706aa2fe48fdc71f23f31ef43dd51f587aa13ca842d08509ba41ea8f6c7510d971e4c3654b2d85ae43ea595cb2d16560dd261ec245061607e261cc5b30a9130d6185826c98670c2c1228374824b06cc092419b835e066a618c32f05c530be84b854b211930ae3c086f898530f8c1e74c25879e1bac0f04129836604a2610c3770a91307e1e88c198e7a1d4233bc6890a3219da38bc7bd0e2d304e2b38548982318442fe4c0f8cf218021d1c37907452ff6344851d0ced2fe6344867697d71ec436a4b878d1e16945a6c3550f121e2c3924ae18ea21e9e3c987a68ebb1ef43ae47498f7a1d223d1c6eb07a11bf600a83f88d3b01645a643678d3a1bf21afc3d30dd6078a022c0450ace1a5c348859b06be01142b386930d220d9c3d182e30c811e8e02287a3081e102c57047a386be01142b386930d220d9c27985b717d51cf63c9873c8a6f0a0412b40458a6e01145c385af0f462ff25f9c37b00320fc41ca47a38a962fe235cc7a30d712fb60af8136973b0a042388be6962309545d0843695df1db43aa4aed8f021d4a29bcb9d17da16bc2d98537185e2bb40178c1e95db1a5c34a8551181e0edc2af453797e62c44619835f06da0a4461e86970d2a1a4c29b854d1832157c1db8495184a11c4576856f15dd2c4634b86950a961544608855f076e2c42604c20f03bd2fce1408c3d0a9630d25f6c045170f1a4c3488b8697d70b8c31e4be78872095c5d0c7550eda1c3a5cec0450d261a442db8b87a3f218f25a6c01900252c4601791ec81cb057c0724ae1804e00bc5a64ad98e0e1ba63d186e895af09ac2eb4ad584ca0952353c7a30d4d1d063c0870c8e771a6c1e946eb8df61a6e3b68740808b1a4c348853d0ad647e431f8c0909e613241af8371043e14fc29e804517422fac618820f0dd60f4c3a0869b0df647d41698bf88dd71a5c348836d06be0fec1ff8c210dd60ea461a848f170e0a5c1438ad50b022b5a022c4f30a7a011439d854b17d91cee34a86930baa117c2a68be6808b3024279835f06e2087c29e86950d2601142a58c390baa117c2a68c128dd71a54348848d0bf11a6602c80c5015d011627984c90a8214fc29e86950d26083c34c8045005e2e748f685d508be0fcc60283e717e60b4c56c404589e601141b983bf004200ac58843738d2e1a542af40a787120fca022c53706e60db406a848f074e0ea4084810d082e029c009804502551a66107873b0d321bac34b869504ee47bc0e4473b8dea1cec0ef83d10d2e1a4c2bc857d15c13026279853d18521a54349854b1856175422f854d181147e61af836705c547b68f68c24a3ef07d41f5807182be01c28facbeb23d230c28f9c01523e3016400951ef83961582397c7a50e5d1bde3c986f6a3db152c61051eb8f4a1baa8f4c20f03c5479e21482390b49) (ReplayFast.packedGroup 6 0x11d49828bbd17724c4498a828503e635a400c83930a961cbc83553158df61be457787410a9641ac96c800520860e4c140825708920b1c169843709924b94989c0271c010a16982856703c2077c163854b20d64b640058005001e410c1c982d308c20a12988c46d260a11c42a783c5244f008465b42859f622ef4795820d1c02064c913815084f70a1413d8728a6130f3421c5305876e0e9a1cfc54f26024c242a7901d174e2ea41cf81f31ac2006498783930a96409c397c4610a750e7e98493050a9e40742b3930f0a96409c2d792d900160014007901907260e4422483e3086a00a43a787511bf21cbc37b873d073e07840ef83d107f60b1c169820509923ea4057864302b2197403e8178a61f0f140118caea613153c5d48ba7261e0e9c2a6901b261a4c240f98d60a613159c98485af0a96409a987c3b726014c3600c8393096614ea985c4b70c394c261db837318420e941d392b90016001400783fb07260e4425983e30a7630940d881af172a0b1c0a8530588e24c14983c54f20394c1623683a7076e4c0e2a793018a9a406a97fc1fb114d4bf614882b5020d1a4632281590d22489a1cac4dd07294bee1f18449241d4bd697992f4a5f3112421a52f7832602aa979c2df25e54bd62d785670c8a190c33e865d06e94bce1708374a5e30c540bc52ef8f2e1ebc32b40b7816e01ba976cbcf0a754b3e1e992bb88da0fec91952b989ba0e941d383fb08da0f4c60c924e983f137460f924ea56f114c1339260a56b0fec1d252b385a61d52955c6a30f854a862d78257249b0b1c926529b87f60f3a94ac05f01a6004a1cfc39f079e0eac1f18390a5230de493c528387720142937c4dd05a60f4c12b92698e221d0a927c4dd087149362f584390cd2132432251fd864e47f2364c4af0d91051e0d48146a45b0c84916521f88564aea909c68b249d30ce0d5929a96031a349374a5f8566487a3dec37d24251ec625592908f37141c94147938d1649323c5c063259d1e0625592948ef71a345804779802e297a3bac1ab25410fbe28183ee8edb1a2c9554769835249a2395c2b91865183e346860e8c1b1a3430646098d1a18220b6c1a902d905ae0d4816a82cf06a40b34169835205a20b7c1a902dd19ce34486728ceb1a2433a46718d1219c205dc1ad017502f60d680bc8c171a3430546558d161952061c1ad018502fe0d680be8b4f1a3c2d3411b8356046a08ac1ab0229045e0d58116822706ac08941198356046232bc68b0cad196e345865a8ca71a2c32946598d161962382c72b0e091cd63bc87688e3b1de439a46e58ef21b92388c71d0e211b4638e86d08d5b1c7435646cf8eda1b3a35ec76d0d791aae3b686aa8e9b1e2c3a647478f161d1a381c78b0e051d7e3cd875e8e631e6c39847158f361c523b3c7b10ecd1d163d887448e331ec438c47658f7a1d92366c7810d991aa63c986a88a6b1dec29a47738eea14d23b8c7730a691dbe3b885348e4f1dbc29a43558e4e0d52392c72506a91a761bb869c8317069c0c5418d834e06320c7c1a7031d06260d38188818306b40604191834e0642349c1b12565198e3498662a54b1a4c95a52a3836a4ae294bc019252d4a660d99298a51b06b4946525b8a024a8a928c68f24a130d615c8c3481a306d406840cb836a032a067c1b5019d0e461bb8390819b06d40664173836205ca0bbc1b102ed0f761bd83dc834706bc0d1419f835e067a2d5c6970b550e3e1bb838e88870df4221444186fa110221fc37d087d479e34791e6871b0ddc1c643a786f20e9a1d2c379074911161be8444888f0df422343e186f60f82095c1b30255049e0d9812687bf0dec1ef46678d26199a343c6910d0d187634a861c833b06bc0ce41a1835e0682342c6910d091a0e34886828d031a4434046658d261992330c6930cc1197e349865ea40706d495b47a586ee496a3c8c1b325491bb63cd86ec8eab095c38681e08e530d5429a92030e511c7e38f83548ea710e43a787530eaa1e943c0876d0f221cfc38785eb0bd20f4c129851d0cea0aa48fd52eb86aa1cac3944c2b84ae078c386cc2b0e194ba60c980aca5cf0164062808887530de41d452e59e563ec4971c0d3032649121d4c41107510e561bb83d1086e0f8c2248394a5c3104496052df818a02aa960c05f25814b7626d92db87a6089660c8438844308841ad82248e031ef438052d986ee4862149c0d505254b5e2db8548a5ab005493c52d389be10da968c4df08711d863a6878b0ec14b3e27583e08f531e043d452cd899210e25ecc55517b14b2e27083d2a59307b40f052c78c562b8421c52c581a6064c08652c38cd6162a960c19301651df63d2877ca57f0fac0f987a295a72b3c3118ad28f471e8c0f052bd81260254544529583520374155811a8d93046c1d892950d914aee01b823300ce49ca2e4c5c90a914ae612380cc8f0716241e7869b0f054ade12780cea56b0c5433252b3802a05ca2d2c68f0b494ac60d980fb0345198e2e98662a55f1a4c15e85cf0c3905e60d88178a55b091c0ff52ab86021962954c52d0a4603ac950818d254f1b7435f525b802e496a952c0fd056a4a6294ec4b50a75499e2ab855900a50fbe1c0842507dd48e629a926703211c8617d868b045215f491c872125394a8e0d482f3026605aa950c4a501d6045a94fc1a905fa019c0b7529d8d16)) (q (ReplayFast.packedGroup 6 0x4c8625f8126a63709242d552ed804233da920c65109fe1ca28fdc2d317cd30a68fd8674983f167c12780ae978311b41d3457b852204120f4c3e3241d01162a7854d0af607a4829804507fe15c4107901a83d3152c2bd81e90a9e0114920857107fe100c5dc8bbd20d6117c5e08c2901ae03547d88f2b183e410a614cbbd177230a498d92eca6334c643a1530f805a3c8a920c0450a9e07a42bd820f0a964074813845f261e008c1c98017195d30a6700869d1ad1307e1698283185515ee0f4854f008a15342bd901b041e15c41fd9241074a307c794457b8a9607a42a780450af630a298ec2d318554c6e3a181f3263130a65d48ba7204e0edc22f8393000641fa2bdc20f262e15c20f4c54f008a07a4614906507fe15c410790208ae34c6c2b8857b0b12077c3c2c3670f0930a62a781e92042153c02281e9041e30a40ef854d0af64c7482b4c298df61a6c2a69057076e30a41d2801907f635b41f5931aa5430f14950507f8b6e41fc22152ed8b6e4c8497653238c8a18ec1848666a61b005402a52cd856e18725e4cbc9010d30a61db8c2907492f0e0f087538e1a0952022c54f0ea62f0c98692cd0a9a152c2b38045005e159c2db8bb920a641ac22f8bc118414c8694e8442a61b07a42a78bc30ea60a660179064852b0a641ac8294a6130b4c29b52ed888a0e3426483e307a12f2e2a58f3497930c440fd4bc38a9e409498081e92042159c2db837d174e2ea42a5902708be15245e0c00507260f0429d47538a9a4c242a78bc10a961d4c82d8bc9179641fc98247538ace01145e18bb30ea60e9c83fc4810a752f0e2db83790ace152400283b7074e0e4c240845f25d92f060f4905703d241fc2b38bc117860de41e5854b210248641db9305000a0e4498683f6a613153c81293010ace07a481085b7174e2ea4984531f88be483a984c3b7184200141c9845b0a754b961408c8898530fec6148390a5c3110c001920ea49b16dc2234d61818e021260fc3bf003e32d25ddc5ab0abd2d061e98783983210da348c54b1c1515ce2b392d885c335841e742c998320f4a0f4c1e905920b842a7839f041e1a442a6931b07f60ffc829857307491a4617081e90592153c1cf820f0d2215ec2b881df0dea1bec3be8aef26121622348c3e708da11c482983a70ae70efc219c02119690e7e2a6905a85c34c0c164c1e91776153c926839f25c20b2460f84330df61a6c1e783d107f60ffc2018fb11c0200ac02f8f2b0d22064c96082e1015a090410f4433983e083c0ef81e3058e15cc3c183ff0806380421983d100561a42219c73f15da00ac5a042c9841e0f8c1f5857b0ae2077c37a86fb0efa2bbc2c483ff079a35a41648432a5c30e7c238847525c24c7c37d86f90d361d041e783d10806132426e8e0125ca0b1c29b9042a63f083c238847525c2077c0f181f30ae60b1c6b487830032100c700869107a21cfc5768021086e32dc22483c507254b8623883e30f4a489a1cfc20f073e4b8498ed31726370f3c3c187430ae64c661b381dea62f0edc95a5315802e0ee41c952f9855e1ca2970c3e30af615c40ef86f50df61df45778589079a10cc22483b7071919061db83a48c7f190429e863ea49b153c92692cd805e41a2926c54f0bbe152c847842f260a0edc5e58bc907964c3492684890a75358639f8aed08692eee0f4854f204a358480e83ff08e22eec1e7873f15da4c3c0118435195e1124950c01707252eee9878bba9ac307a42a78ba7204a2ea42ef839f0a96409c1db930525720e947d48bbb254207cc9868d60a5430fec1e7874306ce1cfc57683b7174e2ea421783cb184a077c16382111bf24b3498692e3249b126423083f707192eee1f183eb072200646b0439f88da4c12164c4490032483a0f8c023190907a61cf81e9005607c4164854f177615342bd8f29004e37fc92682c720824a6e1408c2aa49b307c7d792e30992089611283d09777153c23684710a9a2ecc5da9053074e1d4e1dd853a8d23132426e92e483e300ac0f842858dca0d520f8c02f0a9e0b240f8820d040a15342bd8f291bfe414c60f869083e30834236847103e20a12164c02b05911cbe1fd817b01650b26017854f0ace0b2439781df0dea1bec9318aef0a9a152c82e85af20820a0492687548e5f0a1410682050a9a3ca46ff841125823ebc820828125651a469708fae859311b4142802703e10a162a6905283e348cc208854d1bfd07a61cf82c900561cbc142854f005e07c40f981e90ace15fc30f8bbb176e3cac8218d69050200642a5857b20d616bc96c800b001e4a6c61582c705a60b3c0108fb10ea632dc26483c507261184348529b85022edc5dd8205041a082c0ee8e010ea614dc26e870f1f621a6c94d92c08593159c1cf872f050a153c2bf854b25f2039c143802f085e187c2ef8bbb176e410c83592a10eaa4b640ef82c705a60b24167800f041a081c7d887531c02132492281970532126c47752f98ace4be401792a18df21d0437d8aef0dea498c821906b05024a8297cc57f0c3e07840ef820d0416081c01792f8a6231a7c3df52f9858e2eec5db8e0120860a0416482d30ea613249724b419c024b34972472f850a153c2b383b706e64c141d283fb0822009c397471b8dca1c6a397cb41261a34d41f583cf0e7e2bb42a58e0b25b2001497c8392850b153c2b3846d08e2) (q (ReplayFast.packedGroup 6 0x4ae2991d3e106e94c369868e9d08a24172986c44f08a63a42945c1a9035a069c4c4804914052f465ff826517a14a1e34193ab0d0d49fe081819ea487033498680ce978f020c0bc4b7f88c20dd25aec30b04d52cce0fe88929657000c0009242964b15ac9914b19876a0e4a589c5b7249a4ee42224b0d88b60e4a570c451086d2b162b483e0943310dc570862893e70dac0d7835d036604149c2810693cb11d45f349b588e609fc5f349b3839615924d8c1b5035e103405649ab8aaa15345e34007875a001a4c7c26304a9261e0d781b301aa4a2a31cc6110bad001e0da81af036206cc00080031356001c4c78987133a279406e89b113662c340a989b5026218e45cc49b3836a06bc4ce81b3130e041c4d980eb16ee15545bf49f18d8649d24f6c521065a063a4f2c9ab16ce27861b2836b06de0d744f0400793560dac1b2836f06ba001c5b389e18aaa2d7221ec3010cad001e50c89ab13c206cc0d789d30362270400a800300022b14003815113da04bc31c40078002000c00a8ac5036606bc4e981b11382001c002843d02a627cc09886398aaa2e4a21ec1b30362270429c89e501c227c4231843d0a9218e41b2835d05c927961b5836503662792562cb19158a2c4c00f8b7e962706cc0d889c106d606bc1b28107161a27c407089e584d62792562c1b3035e274c0d889c102a627cc0988b9893c3286400a89ab13c200cc58c49e1943200542aa836b03620dbc589803513c22c4c01a836b06de036c562836b06ca09aa586c53924fd28664d58b3306d60d941b7835d250d26ae1b581b503620dbc0d9801700322c344d5898f138200d44f0c1db143126ae00b8019161a27840e589aa93c3005c00c8b2506d60d941b789e101b609ac562c1db1589278600c8b2a935700644f089ab16572c941ae836f06d60d9459581b304d62cbc13189e493572c941b581b506ca036c01a826b13552786592836b06ca06cc4f080db04d62b12100c3bf074907f60fe836304014fde7408054a7eb08ec21685a4a7e7150c2ea85d9061e0ae417553f1867a164c3435271855e12c408c927101814fbe1be8379096a12529f6c091065206429f5c37906f610529f4c4270a061dc29f3c37706f60fca9f2c2af0c154f8e013801d19954f8625d84b3074d4f7e19d85f70d0d198e1878662a2c315a420783dc9c5f38bc8b08403080a453a8b0d161080245529eec341034138c62df8f6e9c5f38dc71783ff1c614f6e12080a501994f6631b8682a6c70cfc9b153d78c7e19142d78666a7ab0cec34153d3874a3a049194b4189b62d029b7d36f0cad1b463688742a7a3136c21c53cf861a022a9e6c4490bb14f2e274924ca793093c2d553c7860e052c0ba53c5876a0dd29e1c3390206068a9e0c245060a0baa9dfc2e502a14ef65f793bb8aaa2eba9dcc4b306e94ede33c85f8a76b13a41ef53b38666053c0cf53b180b2031400a92e7010e4ebe1888174a75b17cc96653ab8ace48629a1c52b0a5e14c4311832126854ea606a84910b6a110a9d3c0db094a045a9d2c31b053a48529d1c50d00da15f40b68ac10cb14e8615485bf0c154e7e19d85f70d054e761898664a7371314161812aa73312d42618108a72f1314093458f8b1e16aa9cac5ab272719942b39391a432199a9c7c01502f14e3624992328b97172c18785490ace19929c5c3c10ac94bd619f859aa5e7022c0438247019d4a767b4844f1ec50db61b692f4a0ff0db483f522186da4bca740c36d25391cae1b6872a8a770db4910437586da14ea175c36d06e90ba616a82d91d0109ce174835705d509c6139836104e14e2600a811f0d294e1e9c18abe95bf04c45224add95ba2b7c3108adaa6d34da42d25229881a0f82602c521065a48a25f0c32d0ce92f6610f80aa95e709dc23692b695672934559812f15e52ef606b84ed02a529c64fc8a7d026629c25dac43b09e52ea6049809126311b662a085450c76053c31e4695818a01421b9c6a10db10db61b6869506e62ea42a78bb49753153434a4b1d855e12c430686978b4a1e243ce469586da1a5c34a855f077e2c740108be086e30b640f1436d97521a5c34a837106da15842af802f03b62ef41e2855518092ea634b86950abe15841b8836d1752076c1e28bd8a5d3017c974538589260a429c1caff025e29729c0c2d51855123e2478446a5cf0054973537f89ba10da9bec69f0ee14dee0bd820501654b1e33592c695332a9454c80ed13a14de602e83f107b94dde3288728a6eb05e40a8520183520bf40369200a6e71c4456a5319a6320f3a9b8c8c50b0222fa9b7c7af0edd1cee39d86faa6db0f54278536b8c42484a112c4db04494da63c487c0a6cf1d343e0536585aa1d529b1c5990d0d0d360d687730ee21a8436180c1069a046a9b0c2430b554d7e19e81a0a6ab00849aa535d8b6e13b406b8444a6b70cdc9acc2b505214d5e12080d0a6ab00ac6455353804233ea9a8c021269f00ac646534d804234229a5c20f26894d260108ce6a68f4d1c016801f19954d1e0f88f3ea68b0b4c94d46ad8d5a1d0a9a1c65726831ebc90a533f812a030299ec33305c54cee27680d724994ce61438dd8a5270df4949523f86fa48fa99bc19f01654cd62d58560a667008468053318502094a997c3f3010d4cb624a8106a6570fac1f38d96a653113c758532784a61c340ef53258576) (ReplayFast.packedGroup 6 0xc7458393fe8adf271c15581b5035e04bc4d28237006a0bcc0d2836f0d120c8432792eb06aa057c3e286b50186149c2168675157615fc2d54345835e0b340978861036a269443189c7017206940d883650c9615bc1a282a1055e0a9c54d8abd152e156455d842d0b1e291c33785df0be62ae428c86730f861a8c4ee87b58b9e199a337c1af036204bc43188610b1e291c0da89a5085a0bcc29c81a5255e4b344ee8abf0c7e16e461f86570f6a1edc3c486a30cde4fd22c7c53906ba17c494392cc8adf0b3409781af10c2218c05c81b10b1e0c7418d832115122a6c52389911576289c55f94010ade0dac1ae82908adf19e42b78c36944f0d943328a2189a2199a4c8c36f0b2616aa2c7c2cd025e192c0da81af134a02e40d281b106ca0dbc4c8822d04762a2455d858f0b56156c2bf85950b262ac455a8a4727ae10ac28e86650cea27749554991859a04bc32581b5035e269417989c7034a49d41aa86c30d6a20fc55889910aba2af250dc657157d2646166812f035e271c0da89a5034a192c17992750d860d5435a883f1562156c55d92eb0f721e841b289910cce28362dc860e93230b34179812f017206bc0d889dd157e1db432b85bf0aee16e454b8c3514e120fe01b842b107b046c37ec15f0185192e0d7868f0d1a2aec2ac8abc859b271c0da81af034a06c41b28a0d13220c7c1668a5d0cce192c2e785cd145e294c17782a701be12ac584864f1436156452c823b24ea1b0c08d80370aba2922327c035046e27c408d464b83620b3452e89c714b60abc25881b114b61a341b286650cce16e40d78a0d063e06d44c8883f107a06941b793ab0c1e16ac3d08a5904764bac17881fb144113461ae862f155e4a1a166c1af0362283418f81b51322271c32382f5059a296c15784b109a218fc3258233045a08ec5108a2714b2164c98d464b89620abc34581b106d606941b292eb0f42183c2dc85bf04de28ba268c1b1035e02e41ae8c3709a21a0c52381af03622834290868b036a26440d2864b14b208ec21692eb0e521e84327860e8c9706bc0d88a0d0a421a2c0da8991034a0dbc2d5857f0cea1efc3e187c50d3e4bac307822d0c9e289c351859508462942268c68b036206d44c880b9035e06942ef860d0f2a1e848fc92eb046608b411d8a21144e296498d85930afe19c452342cd8c8e271c166863f017230dc0d881b5132206bc2688a590aea15dc5598a2109b22c8401b80351492157450d44d9836a06cc26c855d078a1bf402744d9836a0d941b781b324ae0142268c1b1036a26440d985590aae286c1a6c057006a2c82166c6470a720dac1ae82cd0d0e1a0c30e85670b5e190a166c2f50d1606bc0d88a0d063e06d44c889c7017206941b781b30bbe17c42f78a33021603a41508b8f0cf216ac52c8b7b04760b4c38f8713051102e60d781b106ba06cc30f834d0d060b342f885ef021602e426882d9138e13640978a57146603cc5bd44d9835e06cc0858a9b157203b45bd44d1835e06cc08583650c3e19945538aff15f22bac0798b850c9218445c440b98c3e0d7434185df0d0a0d9433281af034a06cc26884df09b2192c5118add0d1602e40988ad315322a94252864d8ee21d7c23d40b98d1606bc0d9810b036a06940d88a01131a28c451e80e905420c94252847b170a1d8c3ae864d24921c7c39380b90231192e0d781b115bd0b361a683650c3e19940d781b1059a192c56fc13502661894509464b8c3e0d7434185df0d0a06d40d88a430c962b4c098898d085a108c52085911471192e3258a22955706d40d7899b04762aa2521c1af03622aac0988a4295bb06bc0d88ade95a706d40d7899b085a108c55485911541288e0d781b1036626fc09889d08c97136426885bb834a1e62168d28d02be045a166c61f06ba0d3434185df0d0a0d9433281af036216ec16b82cd05a2192c5118a5b025e2af2511c9c70bbe06d40d281b10d1a0abc258860d0f2a1e743d087130f124bac569879915ba04bc28f851b030226445288a57051208b42cc85f714452b762bf81b5035e26949fa822d1576164c5444ad38afe06d40d78ad3025e26949fa84231576164455a4ad38afe06d40d8899127ea108c52c859114a1192e16c83650c3e19940d781b113ba29743258be893bb04bc2868abe938f06bc0d881b313ba04bc4e347998d1a0abc25887988b7715fc0da81af034a06c40d98aa7135e2bfc51f89ef15fa1a2c28682af096218343ce879f0f124fd457d859115ea147c21186a2869b0d9430f8665036a06bc0d281b10366291c344938727f22a9c4d78aff147e27bc290850d280616ec119823b046e08b45698afb158e2b7498d85590ab6165457e8af115ea12c401b842b01261dcc1a686a102be02f22ddc1b1147e0d9430f866515fe143418081af154e148419681b313de06d44d78689034a501497587a1280e2bec2dd8afd0aae2bc421584af0e5116ee1b2861f0cca2bfc0d989ef096216ec3075407834a4bac3c781b527ea26baa02c1af154e14840d989ef036a26bc34481a505560abc5638afd0ab22bec216855d0b4a2bc43c684af0d45500e1b2861f0cca06bc0d88a47270e4fe41b7857f0b562bec2c18add28030dbc1ae821ea7ff03049fec6a10e494fee07482a1050a06429c3c1af0362189c3119386a7f306bc0d8862115bf2b7c5565385876e)))) (q (q (ReplayFast.packedGroup 6 0xc040c285b90b7e05fc54642cd86de02c62c885aa814f0d140d7803310a621540b281b101620b34053850f0a262a943278a46868b06bc019885310aa02e40d883650d121a2c5858a4714422ab2166c1af0066214c0d8885502ca288c25584a5095e2a8c5528a9d0c9e291c1018557155606bc55480b1036a266c1b7835d0aba298c01a80c30d6a1e342d2857f0b06087c5404203835e06d44cd81b11402019403486e7153d02c60d781b5133610b42158aa90aae2a72053c165035e06c40198a010a0206d44cd8a23034a1a8c3b785350f6e2fac3ad86b72492029c55485590aae298c54e8237055620fa053c165035e06c40198a010a0206d44cd8a2301720d9411d80a70b72199c56e876d0aea15dc54f8a7101622a8c0bf8a8d054e49ec41f80650dce2a720bfc36b06ca09d2058c1af036228041b2836f01ba080c3b440a7835e06c45008365087a2ab433385cd154603744f084588067059451181b5035e06940d88365026214544c680b1148e1a240bf8a41085a00cc332866727ae16e42b580a7148617342e78a3b145213ec25580df0ede2dac3ad84dd08ad029e0d88165026205fc28a81af0162291c34483650066199c2dc866527ae15ac51182af0962180c0da81b1131a290421681a50abe183c3cf86a309fa13ec51b80a7147500ce0da81b102ca04c44c6817f148210b411d81af0162291c34480330a2a288c05c81a515ba18fc27f8c370aee15d450f8a37059a290c15784b10e521a8c32882d18f3e183a166c1b50362263426c8b21006e00d451a855d142d060e9b4867482ff06bc0d880b1148e1a2401981b502ca04c44c6882f105a145451180b906de06cc2d5857f030219d456e863f0f7e1f0c3e284ff186e1a7c0bf8a430ab2155c1a68a1682ff06d40d8898d034a0abc258860f0d46194421192eb147208b42ca8a24816300cc0da81b102ca04c44c6882f105a145405c853906d606bc0d2836f02fe29042d589910b2216340c08a25147202c40c18add045a02442118b4f16ae1a2c33c93ab16aa18745a88a430c0a181c9bb417f83620594098882f105a288c05c853906d606bc1ae81b3059a05fc521858f0c9e28c408580e9171e19e4325417f8afe06d40d88131131a10b411d868f0a2a288c0d284b102fe06c4417882d09fe060452242cd82ca04c40d8803306ba1a1c34285df059a290c16884ff148a18bc0c142d182ca288c0da81b10262263421685150b750b361ae8687036a06c4098898d085a08ec347882f105a145451181af034a0d940d9858f0c9e28c40858a3d01d20a845c284a50c22199c5c4924115b9060e0d8882f105a0d9427f84fb148a28ec2e4866682ff1a8c3c685a4806706d40d8816502622634417882d144606bc1a3832d030605fc1948325148e289451889910b1e2904521842d006649c20b2c1af03620b34553816515f60b441968329148e264456d42d183620b3451f81af154e2434485836f02ca2bec2d5818127060c04286857f036627bc1a28afd09620abc29281b5135e02e40d282d1148e148433a87c30f8a1a8c9758423045a2bd42ca8ada85a30dbc2d581b5135e06bc55381a51322164456d8af5045a147c2118728830f14845f04185a5de183a0c0c365272505960d982cd13de0d1457e84b1055e14940d88a3f036a26bc0d78aa7034a0d941b7818527061994333818102ca0bf40fd8ace8303242c48681af154e06c419684d1148d05960c0842d04761ca41aa816302ca1ad4363928d02fa045a0c0c23b0301061611d84b1055e0c042978181830e06140c083550d6a1b1c168452f86021434216823b09620abc3948535030605fc35b928d02be30ca1a2c525059a242c48681b313de06c451f81b5135e06bc55380b90a720dac0d283650ade0d1415582a1054e2b1c5758ae50ab2163c57d8a47085a148429786670c3a15749c185df15e214342578c048a5f06cc4f781b1147e06bc55381a50b7217442e78af72706141c255936e8a4b0b34485890d035e2a9c05c81b106ca1a243458b0b148e4e0c3179390868b0b34337856f068a06cc4f781b1147e06d44d781af154e02e40d2836506de0d5490a86b50d8e14ac3d78af10a5e2b1c01a878115ee149433393830aae14343b68afb085a15dc0618acf04070194101452f859a19bc2b783450a5d19be485890d035e2a9c0d8832d064a291c2c78aea8adf06c41668a3f035e2a9c1b282f906022b943da93828a5f06cc4f781b1147e06d44d781a506aa14ac2ae8af08a571b1c35a84af107d14962dc85cd2706143432b4345836a26bc11b823b158e156457d42cd817206d40d781a50362271c166812f05e6218c4d28861068a1494297852b0956129425784b1156e2ae45588abd0ade193c523866f0dfa4bac11b823b14d6156c55d46fd835e0aac2ae8a6a8cdf14e41b581af0f8a1ee433985df0c3a16e42e68a1a8c9f14e41b5835d0bde192e943861c8adf06bc430886303620c6c1908a9b0b1e291a1a2c1af059a04bc43081b5134a218c17989c701720dac0d281b106ca0d145358035046e0aac2b78a470c962aec347842d0c9e0c6c54d858f157a19bc93980c301b61ac454b869f24b2183a337c1af03620d941b7806500ce080c538464f855608dc01a83550c9e1ad437e464b836a06bc4d281a506de16ac2c88991156a02c45448423257a) (ReplayFast.packedGroup 6 0x278633c85fa93bb13741e849c788164f4a4d8c2d923d126be1dd8489074d26462748b12931b0efc1d3483f89260e9a41ec6150bf120be27a80328f330b5c26f8b108f1712e41d14785848608723c0c44f08a237320c1c1ab03051dc60d593fa8edb1a248fe438983560e221b9c1ad06e5015e0d580568ed3142c90046c983561b223adc513245914ae18d852a8e4b06b49f4472385de4e92389c4af243d1bf60d58b008a4f08bc29346e78ace30e235bc2a7274d1ad617f93a28d2b005434a44598962116221ec50d087919be01493e28cb30f04586465189624f92247c0d5091d193e2b593b48c9716cc607463f8b664eda316c37d0f15135619a84d48c0f0ce493f460586222f1a2fac061136117b61a086828bd70d040d145cf896e4eb22e5c2c3272d172619a93d88b77004c02880d30b1f0afc093458b80060e4a2b7c35b06d20a3a29ac4ad0c1914be11e821c8a570bbc14e87248a4f16142d24525847e136619b821c89af0da41b1826a8517046414587130d7d135631b868488b30abc30643d78d8604621c4c4b1055e1c8a1b9c23b085a2d321a6c05d07bd0d163168c20859b16d4246844684eb103c56242038f0a162a0c1c4b125f1060633585ea82ff1d94369416586e6030a047c08f1675055627f862509cd00ce01981af036205545cf854f172502e6308855e814f0a9c3d84057855e12c49114033836a06bc0d880b902ca00cc09a81331312015c507823b085a029c0bf857f0302291c1908182830305fc2bf80a7036205940198135036a06bc099898900ae283c216868f1042207c0d2836503024fd43c686a309fe13ec5098a090cca199c31785c882ff029c0d88165006604d40da81af0266262402b8a0f085a08ec3478821036626dc40f80b90a720dac1b2817f0cce284c27f82f50406291c31f8321186e30ec2ba8581140a281c13a84ab094a12bc2588a091416280c50883890c3a17b41f983d70a9109d60d781b3036226dc29c81a50e4e1ca48fc82a1055e19cc4ff8a110bbe4b32101c1b102ca00cc09a81af02660d943338a1305ea13fc05381b51312015c507842d0d1e02e40d2836f03021dbc3d786590aee07ec5384181836206bc41081b3136e207c25284b11416193c508417f814e06c40b28033026a06d40d781331312015c507842d04761a3c41081b3136e207c05c81a50b7205fc50984ff05ea195c3db86a3095612942588a09141628442e8864f13fa291c153934282ff16e405381b102ca00cc09a81b5035e04cc4c48057141e10b434781b3136e06940bf85cf0ba6284450482af096213ec92e417f86ca199405381b102ca00cc09a81b5035e04cc4c48057141e08ec34781b3136e02e40d2836f06ba27f417782a702fe291c9eb83210ad60d5497586b50f8a19d42c189fb04460234946806507ee07fc502806b14e105fe0d881af06ca19942d78821103e18bc2a440a782ca00cc09a81b1035e04cc410881f06ba143c28984d709aa14445058a47140e0d340d88165006604cc09a81af1042207c1b280a705ea0bbc50989fd0b96199a053c03302ca04d409981af0362144c5238511140e16644fd831d0afe06cc4db8821103e143c505864f14220abc0da898900ae283c216823b034a2e1a02bc165006604cc09a81af03620dbc2d580570a2614445238591140d015e0b28033026a04cc0bf80a7035e06c4410881f06de16ac0c08a1305ea13fc34581b5131206cc4db80b90a720dac0d286a30ee21edc39886570b72080c501803707660dfc13a8a110ab2187402b8b210cf218fa13ac5b9035e06c429c85bd08d62822101c5b9035e06c4410881f06de16ac0c08a1306d60d942ab8a110b7e09d44fe417f835e06cc0d889b7095e12c450185571421029e01981af02ca04d409981b11042207c1b785ab0302284c17a868b0afe06d44c481b3136e02e40d28527084610ac5038a03059a16542ab8a4713f62844190822d055e30a2019c165017206d40d781a503620d941b78a2300662154500899b10a60d140538a43055e05fc293842d08462aa455085ab059a16549ca857f148e2a0456e832b045a0c04614417f82ca288c0538a4309620abc1a281af036200cc5008501036a266c05c81a506de05fc52385130d4614d43e186b72492080c2d5857f0cea0d1c41f8459153a00d42ad8a628407059451180a7148612c40d281af036200cc5008501068a05fc52385130d461e343cf82af036a266c554860f0a9649420bfc1651446029c52181af036200cc5008501034a0d740bf82030d0e177c3cc4203868a059451180a7148612c40d781b10066280428081a502fe14d492486b70d461e7c1578853036a266c42a8525154213644c881811502183c56e822d012a16f441f80bf1546080c54e44d9835e00cc2bf834502ca288c0538a43096206c45008501034a05fc351878d09b114962bf834502ca288c0538a43096206bc0d88033140214040d2817f0d461e3416684d995522aac2d24459a4921adc41e434d8d0e1a142fa834d0ad615221a6c413091a309a0bfc033035e05942888aa1059a2aac2878aa51446029c52184b1055e214c0da899b0362280442a836506ba05fc34386850bbe17d4306879f0a562a741d084130ad62abc333864282ff00cc0d781651446029c52184b1055e06c4500850110a6215405c818115ba)) (q (ReplayFast.packedGroup 6 0x8466c536989ba44b29a1c02b219946d626f91b4a56710bc9595309804232ca826c55520994be626e83d2a5df00ac81152d78496033a966c4db15c14b2e0138dfc98b7009c0108c5aa57b37f400e8cb2a577008467452b3870e49fe2aa925d8a9a41221c3c555070d44660138e04a117008466e4387870e41ce2a6907c8f07153486f43a187c61e0a1c3d25d1d7e0e840158555211649fc2a69119070e1c3c9849036870f15341c39072a2330a0488c8b7b004232c2845c54d21154abe1598290a5570d0434352878a9a381a396c011001e4eaa1d5c21106e10e1e228854d00121cb45778ae125a610d4264846d074e0eac1c383e307be15ac846527f8a9a3cc40698fb6a4bb15342aa8e98a3db47b45f651cf8a9a43aa651c0211945446626e82d324de4aec5f350e78a9a3ab286ec4f30065394e2a68e529dff153483946b98d72094a1d0c3a11dd700ac75fc54d0aaa408a68fc5531a3d398e2aa90709ca7155483e478389ba1e0c4ee4df385ae44da6e4c2bf02512bde1f481ed0f452b6e2c3862a958b0b541af43a18aaa0e8229ec75d08fd0f6e13184510f310e861d08adb107e2b142a68021077e346a1d0cadb271a0fec562854d0022003c1d085490b6616b41ed8b4d0a7915b60138dcc8a7b009c233c5511cc10f6e069854d0f6e44641ed92d30f321d4439e8eff2596099c8e743db8aa247721d0cadb092620fc9c680d3158a15341bf8011001e14f486e856d0ad210341ed8273169e13046f98dc908a2394c16b84df15ee0e842334e53804e398a6e4c0271b9137ce0138df28adb2b1456d90dd107e4e3424980d321ce153429e83fb0ada165c208860104ee3afc5c780271ca53afe775926f1d7d44a60108caca1cf15341df8c329dff3bfc9658eeaa1bb4e341fd8011001e47dc37390e721b944662a8900ea1cf15348739129171e3afa873c54d05a6439c5c79072a1cf3bac77c84dd041e0d7a86ec0d3194f15347db4c338042329a56dc54d1e612b162a69119105e497486f883f271a034c2a68011001e2b142068adb0a9216b4619845121ba1e6413390e8a1bb386c1df801d19a530ce2a88eb095b7102c20683db214643b48738e1504e60884169821109be2b6a562c3fb0022003c61985490b5a2b12619c3fb0a7a2b147568451171e437416b84df0f32184450c8259186520be2a68f4485cf0d741b282e7105d436e26e90dc958b2b142288b8f21ba436c93dc2670f312b1675a8ea91d62137c1e98c19158944662a68011001e47dc92e90df21ae3ab47a29119171d49762a692599e8a495e0698fc6947b091c51e5251a46a182a61ac28318690e861d08aaea49307bc95943a18a7a490430883a1169d490630880b9245b1594911c24d0b55487e16a8cc4a42b007464251e98b5a47a2900c19123fb1a943e251f78ad630e28f4c6110bb145c62fa8e80a2330fec9c64fcb8c2217e27b5c4e107a1060614081809ea311b41d44f19a73a175a784c4630bb137be20882009bdb0b547e64d77881a08025a7c5fd169e17e261fc3350d0d30d678f827f1f95191e3238c3498770b4c16b903e986f15ac96b4c3584b2176a619c6470bad309e73980d51dc1303e133906a980b124c1d44be9867e16643424be1850e3b425e3c08507f12e8613382528e67183439983b09557115475e42579556095a2ddc5bb00a52e7e1ad81fa972713743ab8743259e493a5c7c4dd07a630645704b8989de0f7a5bdc3bf25712dae16991e896af0ef41d34b4d8bea2d325aac2d722492d3e19d8684969b10349e94b3b9ec603548a14b219ed603548b34b1389e61912586c24f049a014a585c3eb23ee1ab635683d096130ccc0cf4b079ec6034c7ef4b019602035c06a8f0896033ed40698f2e95ff415c06a8f2895fb0f8c9734afb81ae034c7bb4af99ce2035476a4af59eba03548984af19ea203548874aeb9fea0354788472f840a1cba571c1ef15c52b96333863c95c70b4c544870d15a91c06380821695bf06a40d580e295bb1164569d26d02310e761ce924e957f2afc06b80d51e312b3e83e80d51e612b1e34f8458958b113c9bf4abf9f22034c8054abd8cf21912383c26922e11ae635c87069577092c0664ab9819a013a556c45115591ede228844f1df51cd639a87b6956f49243dc4ab584c63542559c26504c63b02558d0a303ea35da556c44f1d812aae09c86cf0e1d2aa625d84bf0d29289e1338a26954f13bc1f04aa5856209aa535c02314d52a86014802f1c212a6e88c8ffb05a6453254ccba108712a5e062804e951703140424a8985a60782540c4c917cd1ec617987b094e3122c31f4a6b805a322252ec45118dd1eae38887aa94b70d5c1ad8a5983f6290a2c7c58f00a5295e522804e94a309041754a498012031434c80ad148f0cf40cf4a45824a049c2618052948705d40424a418492093c0444a3f819e021251ec30b03f528ee0d881b5010911ae259846a94730c0c1364a37867e17ea51ac30905c528ce1f9808a94630cbc1754a2fa75e0222514c30702e9289e1698254944b0cf42d049e395c62a2c07589e2944337bc6fa83ff1bd9279e5108a9501d2279a511cdd91bae0b4c6e84a2181e603b44e74a1f810e0c440444a1b867a068a50bc241019d27be4f78dcd04c638e2509c48114070eec1d349ff867e1a124fec6a50f4127be13282691b85) (q (ReplayFast.packedGroup 6 0x4cec0db8bd305aa2eb239ac1a7035a0cdc3e787cd252a08720a4c1a7035a26644d387cf0f9a04b4296834b1342171c4ce8145134a189442a87350cad05160a48145002526760d381ad1332269c4d085c7002e010c54f8993036e2d645e68451177e16c42ed48558a5a14a4312843109c921361c786b9035a069c0bc8311060e26540ee899a871f110415a8791133a267c00a86b9035a069c1c787cd0f9e49e40a18a451336297c0ee8996871f110415a8791133a267c0b886b9034a069c0628049019201f429d82eb066e0e3c42a81dd10990e3e0d386b915062a1402d8015056a0e3c54384bf024e03dc96a8b3f03ba212a1c7c1a708920e041c78b49153a212c93c8a6e953b08345ea4a6f96fa00945a4499f80b600540d681a7132a211c4248a7b009201f496a9293002629cc53a8145264229f453c838f16dd2676220805b002a1e4415a81ad034e020c03d899f0f9a1f3c4d192d5024e130c25f899d071e2db44d0838116fa302c23983a7180111065378441035606b40d38173002a03144bd80ab153a0ad407b8a5f14892a760d681a70f9a1f3c009485b90b621640094a83953a07745414a9f966207b45d84a87954607745434a85950a077454f4b2983de07cc5944a6f888201640b94441a8422d84023803d275e1ae40b98073019229bc220835702e92e46423884900252cfe42988550025110615a853b034a069c175830d167e0774429885514c611045464b3f856a069c4238849002603dc1474a6f96c205cc06493af034e05d41ab830d167e08745374b3f82ea50845b08047007a05cc0648073034e0d5c10e884d14c2212c53f8441802606dc07b8b3f004a2dd2149c441087e16d41494b61835a069c5c88b61133550ae18382e297234ebc35c81a7035a26540ee89970a4a264c0ba830d17222662a10c1ab035a069c4bd942128530c4403d8176a84306b40d381ab12f61ae44e58b6113a20774a1089cca84f090410e4b91836e2e441698baca84b01ec951542380fa05daa10c24109b14c8e0629322a83f0054020803f283b503c2b15329809e0acc56f53238672068292ac9c9185b06dc5e24c1580fa0fda5b7c3810862302a5b6c37d24a92d965b28c0b16da11546164b6596de2d942298c1496df113c2288b6ea58701f41fc46bb861a09aa354c6a90d752f8e19c92ae95bf0c44175824515bd2eae09f8b61860e30c256fc247009d1ae635c8be316c2098c5d546b997c609dc5b086b915bd49ee0d581a9035a069c4db803d131143ce194818e94630ac4518475385a61d4c544508585a61bec3878a89037a09524f3c45324f518ae961866b0c55278e4f389e29feb3fd47fdcffb09ba137c8cb4ffba34213848c64ff59ff63fd426d8ff29f6b42147de8fb509b63eca842d08509c2137c83850e5a3fe3cda86dd32308313f268798fc909c24362861d0c321ca3f1427090d4a187430c26f84db1f85430e86d8fcc8f530f5427b477f9f9205f47a3462b8c561ea43bf4eab9d5642f486184531d493aaea0e93291d55507622a845121c1506e24d8499096a0e92a0cc19f0155505e1779412a82b179479b5413854a1c7aa08c0a303391c1638287c4a81f093c066540d8b621112a05c33704860baaa04c5b108be110a9fdd3fb0ba9501e74083928aef24bc5998577125550161f483d08243047c09094038aca50062af93ff849a076a9fdc30f04d54fe619c8290a147153c85153e98bae17f4552c30d15494f96851854f202d4f8e13982e50666054a9ecc30304d54f5e2e88564a7a70b5c85253b78566076a15ec2b9057a15929dac8cb119e0e6446a53ada7720e4a9d3c3f10721444e889821321394e9645f88890aee230a555c44f15554416106821322094e8e16a8caca72f08046585395a54e063a3b8c3250ee11db628c876c86e71a3c1b94c3786f630da575cafb15d5149e2108526a507005c9414b8980c62e22553c063154d1e2e261878aa70f153465e5383857609b2959c295115549ae2aa9030a4af155480e51f186f247c2920c54d20cd47de1bd91f6a1cf091418981fea1370c14171440b881648ca431c3bf24811eae0be88628c5309543d5862898730dec9354b8f881a48ca0b1c40d074905862a6816102c6495c0b1854d21363d120b1c02f2566426c9c181618a9a4acc0b0816322a5191e2a98f8482c34acc2aa854d20ce00bc95981610c8e155461c854d0aa2419c008800f203e409c5c793ab07fe409261cc5550a9a408c0178555256640742aa92b3206205842b58011001e154483593ab187241a49a5906c8c8f439c0178646971315ac5c44aa78ad62a9a323d2b30c8d1c5e38b82dca4b33f840698f6482c3426c0b093870a9a00bc92c53939f62034c7955391805e3d129c3d09b02c24acc9c1c54d26ff3e0c0699000a68712cc2fe509b805a1534959934282c30584017909a82c305849bbc54d21d9426e0b092b30a9a47124f2c02f2135058e01790ae82c327942dc816326ee155474584510a9a05829bbc1630a9a428a0b1c02f02c518e62d6863894331b740c849e582c61544017854d21d11bfe2d686110ba90dc62d687410f520dc412a4163a566058c323c54d1dc50dc6323862883ef0a0c4f2416388a24acc2aa854d0aa2447c0b0c4df25a60b643a88a190d961bdc5f6813706e207840b181610452196c37f81f6a6df) (ReplayFast.packedGroup 6 0x76c2b245278a9a2f7a220c36506de07ea204caef0d364b3c21c43cd857e4a621d8c353024d0e6e03080b2871f12f42214353897212fc221434f84960342089c1a701d20a844f88112852f0b6416a8fac83ab0d640e9c35704d5050e19c8109033904f6187866081ef04240cf409f8bfa1a0a04ec6330bd9026e28c86230ce61eec32b407580ea3ff48da91ae80eb01d48de84e11ffd01d626e84db200d010e1e684fd0ede1d9c273404180820ad402183390285010e03a8041008606a40d681a7131249ec410881f0136027400980f7066e0ad4147409b8352010c0d38041035a262402389f700ea031440f928b104249ec35c85330a620d4c1a78529006227ec0ea874b027a177c0e9809b140e027c00980f70529074e40f8821011a0ad41d887370de2074c1078409140e027c00980f7052e0d5c19792ad140207744fc41a58732102209ec1a70352010c018804100ea49ec94581ad1312031440f8821056a14cc298834f027a281c04f801301ee4c8450481a507660dfc1c083f91409069607b871d0f3e069209ec1d50e96010c0d481a713f601040d68989008e27dc03a928b011a1ae4299853106a60d3c2948031027a1cdc37881d3041e026c20441d5834e06a40218031008201d493d928b0a6614c439881d5027a281a0eac1a9034e207c41081ad1312027c00980f703aa177c14a41d58d3e06a40d38531069e069630685cb142104f61d8809b856a0e6450580fd253101d602080430d7214cc1a981a9035a069c018809b00ea26249458047281e27dc507813d140e03349ed824713f627e40d286ed0f0e479c2d3821103e62c8a0d2c353069e074c0ea820d03da2c8a09ec1ad034e06a44c485330a6204f450a833b034a149c8f389fb0afe090411141a586760ad43c6871d07620e6450580fd0bee0a5a09ec5330a620d4c1a785810b4a1e343c7871d0de2494c1d9409b808201cc0d48043034e01040d68989008e27dc064928b013600c409e84d9038627ea0a6c05d002504f60d481a713ee14cc2988353069e074c377871d07360ec204dc1a9034e010c02080730f22282a03ac04100e70ce407c81a28083010c0d581a9034e26dc19c80410346010c02081a90356069c4db80730fde06b44bc87f101fe004c04d89b9048e01d4066409b835606a402187ef0fe2069c4db80ff0d7201040398013035a25e404d80cd06c609044dd81dd137e0534618409b835206ac02187ef0fe2069c4db804106724b540d04073835206ac0d6941f12f101060d481ab00861fbc0d68979034e26dc3f886b9018a028c04d89c300e603fc0818013138a01044e083a307322cd45db81ed03fa26e2039c1a90356010c0d689790d7201cc4dc80c5071d01ce0d481ab035a010c4bc80c500e60d842964073835206ac02181a7136e0ce41474043808601cc09e813b02e504f6552807300860ce43d9813d034a05dc0c9828e834b04f43d9865b088201cc02183390d720c1c14781930ff6196c22080430d7206ac050809b0d260a4a09ec65b088201cc35c81ab035a04f41b1830709b2033439a413d80861ecc32d844100e60ce435c81ab034a1f240bb82eb027a4e3c3fa47fb835606b41c7897e8feb05240e882410f9f08fc02747b38cb6110403980430d720da41b082b30f664e3c55c47b382ee1f240c987b28f9304fc0bb47b38f66028404d81ab271e0a4e0a481d183a20a4c00947b3835606b44c1897d12fe06dc5d2802b16e91cd64c0897f03ba261232dc07303f914b61b481f88883010c19c834a871f2ca45e281ed166d01ce021833900e60d2e15a814381f20a3a039c01500860ce40d581ad00e6031402c87c90f8e004c07f813b033d01ce0218339034a050c064807305d605c40d040738d72010c0a180c9175601cc03d8015067206ac991813b02920d2c009821d03a10d2e90d82938ff207743fe41d18ff607743ff4149900a201c0094143802a010c19c86b9035606940d69329009e25fc292898103ba2eac4c240438356010c0d381ad12f6052403d89cb0192031422080150fea1fcc35c814313a2077426c89cc8293069c0d580430fea1fcc22086b902920a4c4e58b2903a205e4183830d13a2273c0ee89cd24aa149494a8a5e85270c440fc41d1834e06ac0d6897b007e272402089d3002e000c00081a5153e4e3c183830d13a2056c4e781dd036e27345ac93db13ae07444ec93b913b60e8c1cc8bb683a3069c0d5838108a227545df84eb07e905260d681a70356010c4bd86b906c6091c12089cb139a07744e8938f0882069c0d580430fea1fcc0a14145866e2942021c38f25e2010c01e838f088205240a282b5034e12fc093817901ee0d8c1888b9100be03320a2c1490086012401e838f08820e4c3c882b5034e05e41ab8311108e21240a2829307f2069c53d8a7314ea29f45b78a7882930ad435d80430092011c1c787910d72069c018834b060e07445478a95151a077453f93db15220e8c0a4434b871e05e20e8cb29034e07446168a6c83a30c1c594852d06a60d3c1a581a704ee1cd453181b716b22eb4133865b0f661bb40e881c318551cd659481dd185a069c5328a6114d24f6c1d18a6702930e6459a81ed176d010e1c78791056a110435c81ad034e268c426899702f20d8c1888307062a0c344ca899b1332052425f81270e6a005c02184631326))))) (q (q (q (ReplayFast.packedGroup 6 0x26761828158933707b46bf499989b222f24cbc5450bb63ac24cac5551d4926064c0903693274c048114991a6d244d24c5cfd509b63f5a4c4c00500162a2a4c3cac108792616007800b06064f8a4c1d14507d2457a4bec97b1b420b4c6af497b85b20b546ae43e792f607bc6c483e71b1925ee6b383e71ad51f2648089310c461f244be81f503e640fa3e4c97b0f9242324c0c54d205d25fe2de81848db70d5436d816a92fb35d40f78d9492f736f46cd82d51b211bbe3778fd692f3244c48885bd1209215641b83811065213602681da9093225c03689249043019c0348892903f00c408c45118aaa3fea021c511083a010a403c595043d1ffe002800b010e28f404547fb8a4e09c23fac555231d1fc62a68d668f9307b489b47bb9cfa3ac413f8ece855b0ab430647b3847603023d1c2bb02491e469cf85a08067041c08684bf00651e3e0c981068f0f054c18382e48edf0c540ba466b8cd632cc660826718dd19ae3358cf104d231ca335c26504c631f22d9c5b30ace2af2101c2110cd6080c0f1474389ee111a39dc2d51fbd1ce62d8873788be1a9a395c4b309291bfe2a78fae8de31ae47d546efa01a0b547f241d183a205243bd891083a31bb40e881dd0ef6228a376c7fd0ef6230235cc5551fa11a9e2218007800e501a0a2c00702891a4e00393ac8cb7001ca0545f5800e4ee22bdc007146114e600390da8a67001c56f4531800e2642296c007138d149e0038b7e89a3001c9f94441800e4fda1e4c00727810e2e00393c486db001c1b64375800e41fa1b7c00724410dae0038e8086cb001c91d435d800e1caa175c00706e909d600382ea836b001c9dc83a28367018413a41af802a49da095c193258a041c019c2b50255001e003801f005606bc0da81b300664a0c58a426f8c46484a0efc017187106c626d83d0811f000c04741af9356001c0158bd6831301848b0410b841a222202dc1ed03bd001e003805b16ed01be953818880b7153c5c240338066001c37840338056001c0178b82800f01bc32d800700660d941ae805b05c606bc0d8873680b7016c5a2810b00b6007458b410b8f0e016c9de40b7958626a401b89de80df001c01981af03620d941ae82e304de1bba003c05b000e01bc1c5836b168901be00380d30792016c1b78bef17ea11045f284c900de006439d810b165d01be02d8baf036a06c49048b2f03da01bc1f58bf680df132402d81b5035e0f4439c87430d4e0d9c03781df040a1ae426483d10e860d9c0ef87390d4e06d40d781b3168a02dc5d48b17012a29d4941921714ed0f2627584ef0dd90dae02d89870a61042e16392bf17ed001e02d81b50362042c299836b00ca017494b8bef0792005458b800717e217d429640078a720e5c00343c9888228ea1b7c05b27750dae02d8b2f021613d45f2836b03e62fda1b5c05b175e016c59785330ad60dec1b2836f03f2016c5cb836b03620d945b1826b02be2874412826924322fea003c3c9000d0e2e02f869285cf08349a2410b81aa042a137c36506ba018c171410b86d606bc1ae81b30216041a02dc05b01aa06bc0d9826f0922041a137c05b01aa0dac0d7835d036615ea085c10509220a42047c38b0889016e085808f00b600bc5ee405b835e06cc0698105020e11b413b87b30002016c03183f70a4e483c224826f005e2d7c1318ba6821706bc0d982e702161bfc26881048dff042c13b82e7011e06bc0d984d1020e11b4017836506ba0b8c01984c917ba2e548fd93e48217023c1cb810a8a4f00bc2938bd6821714e41b581af06ba06cc24a829102151346007876e811f14e404787c9001e004406982e70fe21e3c249879108c61bfc30884d1240d1e3e3f8878f0f92034c047836b035e0d740d98291021611b400787a302c2306c5cc8bd70f764cc43878aef249e301c01385f516951fc63e480d30f1e0584007808f0f46300a3e4c1af036604144f98b69011e1e3c1b581af06ca06cc3e485ad020e17cc1358bb904c64f3413747c98a7206bc0d9932c8f772d9c1318bb28f6706bc0d8815102a60b1c54047a38f220b9a137c1af03660414083827708da4982047c08f16e2154c5ad408f811e034c137826713e6308a137c0d30f1e06d40d781b1036609bc6118105020e09dc23682530e1e2bbc21a843908a2132460b815325061e8c58f801d16a109be06981af036604145798106811f0d941b5826f0a7211943c781b5035e1ecc5cd8ba304ce114c4d68a930a6617d404747b38f1e1ecc1338263179d1ece1b2836b04de14e423281b5036206cc3d9845108a6305c6119283163e1eec4de898b006e0edc51547bb836a06bc0d881b301ba057c4e78b3902624a5c27989e88f6706bc0d88a2d152604c40978b108f1f1e3c60e47a38bea017c29946ed85ce06bc0d8836506ba1bb4172806302a11e4696c856b0a651e3e4f98387181a2f740d981b52506008458d478d876e20fa3c3c1b50366005c1e280508edf47dc32d474b83da098c445473b800600040d781b100660544279458d8bf616342af473780be054a38ec3e30f451bc65ed802d16f11bbe06981528cb7035432d46ed86ca0d7417284f100651ae602f80aa8a670d941ae85328d2706bc0d8836506ba035c5de93be8cb70d941ae80d30a6517de39d81de8b4b076c2b1453385c64372298c02917e114b600e8b448a53) (ReplayFast.packedGroup 6 0xe439a49c199fe31ec22a8d2a937f27044df91309d2f3b24767844f1d89367674b8ef504ca3b2233bc3270ced2f6e5ed847a956b35cc55a8d9ca0030cb43394987930e2ec27fdd189005e431262cc02718b102e630880b927fe15927dec45f28193b2e2fd8ec3866a1a120b2c23302c928be51780869d03155466b4dbd8a4e0e4a6d0c693074d366e1db83bf19ad364600c93a6811f117c2d8838d011e0e4a6c6c0d5090a047c0844be596562f949714d8b897e0baa6c4c40d0c8135ae236898c9acf12041754cc1997a152c6604d6185aa2f0a6afc0591ac1304e2db837d1825357626f84e1224d356e030922899fb110c63fd3e105d531ae131916b08a24522391c2ef04a21c8c38c82da98633aac0e789d086ab08c417b8354985b130c25f839307e9308e15080ed022d307619883c898371a1c60bc419181b121c17542238482166419f82228af70c0c2bd4c0b81b60be435b86d502d5301e31892069807130430e4c01931a17d49504bfb897a4d0a1d0c44907412fde2b592d88e7b011467e43d38ea21cf495a83d297eb0d5c1b1821c97e316d4221848305d52fbe0ad815317cb0c1c0bc4bdfa7c20e4a5eecd471d1607d47564a17814a285a5edc75f0f7d2f5e30d828d0bf92f560a98b7702b12f4e1b1836904d92d5e2448b56979f17d42224bcd8682067a526c51914992db628c8b6c978b0934159827482cb4a7c0338164834b107c0d246b38356141c06e86b28c1f170c3074bbf814617aa382cbf90e0a085a5dcc2bf03b52ede28983270bc62ece33993110c192ec6286830102d92ebe4d782ea96b72aac5ad8e6a975b0cfc341497b9ab625ec6af4bab805e40025d4cfb1174f153c8004ba58a9e403a5d1c55322ad2e6e0108d1097330df41bd84f0972f10ac2578037054e036c9394b9580d2036c62046b1a7ea4a3c3d943518d621a84361877306a204623bbc4a707021dda5c8c31528452e161e083928c1f0aa43074b838c2a0baa5bfd18b05aa442a581c61905d5294e18f818e949b178433945018b9a187227ec50109fa292c27d8a4c89fb13f42818a528a03141c2858501160529fe07482a1023112a62548a7e96fb10c4287864c96f3147c91c45dd84b2180c22485c30bba0e040708eda82530b0c262812896ef0ccc0d14b7581f2067a595cb2b25292dc600a805925ce0c440434b6f898a0b0c30e4b6d8bce19ca0d2c51703492da60d584b10d452d9e2f7930a8f6710b43d94b6396ce2d8c88f81f51b152d9e8338d6903e640c25b1c1ef03da36c25b0c0eb02312d06109820f1c552b6e181833104e91e9e26d82d5168210dc3a886f70f4e2b6c0f14b5f84ca235256fc4c105d524be56f892f0f8d2d6e141920a96b343bc13290b096a319ac4634b4996924b9464b4b4b916624f42c189428527003c002800b05252d2658f828719e52d1647581c111652a46548880296730bbc17d8912966f164c10f4b359bf2154c70c461b8c360baa598c281165f3d942388f6896533dc479b82651f452c8e01b8878963f0a0c13f8cd0925f00e440447c991261f244974b1b91e62364128890a962f098c1408c7e962b0b5c1698ce295e721ec43c839911012b7e01a803b0fb92b0e17c8166895712ac25789168f6321cc465882911a200ec3d84ac1a7ca0b546694abd9962487c6594ab9825e3c3a556c86f036e2222555c27f050239fa552c8750076239a551c87501da220254fca9f11de03a442e4a9f81d603b44284a9d839e31aa41ac83110760e6441a4a9581be036c41b4a939e7e3d2c2388f4295231fdc0e087fc8f6320043d888c8951f0bcc17e82f915912a1e1678521150d29461598a50951b12e41754a8785a60b54542c18d23fa19ca541c68f04721c7a540c51b0a42257a53fc5c30552182a53ec10d14f7041c53cc32f26b129de23991d494eb48cc5394a0f941e3e1a539c02f22b129be01791ba94db003c005827306621e1a533c27f115529165038f368f0b1e142cd4a3ba7ca299c5229117260a28ea533c36b14cd29a68fe8bf8943b15140078a1c94cf4f9451d93e500563d7c532c3a714c7122417547a399c240f48848ec304c64f9414a8f5f04fe044446387a31005298626b81d5043d294619d8290948b155481e4a3d896612149ae819e947700bc8914a3191de0e644734a2d805e4f92515c23f0439287625d84b508852856007810726b60432504cf4b141228460178f86941f00bc7a54a0b8aa63e8a504cf370aaa0edc7be4a078aaa3df2502c0e101be1fba500c973129e170c47049fb8a8a09c415d93fa93f3003c002800b121604c459f49f789860afca0049f3801e04244a68945101e23b4076941493e309140ed49e9927e0e6448e4143828606824efc30905c9276e48a85871159275e2f683410922067a4eac2672091274e74c81f31a89273e14b89ce93a34c3482b908108aa3a5a4e7d05118763ef24e6cac102d5272e2c88684939309a46a549c783ea0fac59949c589c20b6448549c3a20e09a475b49c19556443c2298eb8937f2ab488a49bd8df61b3c09b49bb848a26e618281f8936f0afc002800b0116021c12289ad808e076a4d5c313135309240fd47b79dae1edc77847079352098c38349a99d96099477d49a7800a002c18281fd010e091c0fd49a5801e002c9f149a391c203844a749a1847a087a4cfc3bf107d)) (q (ReplayFast.packedGroup 6 0x3c2a0861f0642219431e8a4d021a23f447790010f861f148fc86e51476239453c91f1264a231c177832d0d12069c16989ed011a4c8414d82bf24364bac10489d494f32a1c7af4a4da4ee003c14a8d8b020d282e48a88ad041e08348f64865a4ee003c53e8321039a49dc30f8655064249dc14a81cd11de47c499288c7005640a41318eb28ebf096c12e83ee8cab2a0414a88fd20021f0c372832d1e963d7c2be8191025a0234106875f11550c860e681a724ee003c13b8325021a21944af80f31e9609e45268a0b025a2e2c453865516520c8447146559ebe3cdc0f781e7171a187c2dc8a7912ee0bfc9a0865497173d7c7a5800b060a426c1ac835b066207e446281c1041a221c6f092df03b529e679b8f5f06120b8c7cd835b03de4bfa505c95f15023c7c0c686df0dc21ebc34f8a0b0b7229e42e68b8b12e929e62a285410c3e18ec4bb814b087a210a505ca0b1e6d29362a285410c7a24541288a4d11c5219654085450a82187c80087bf0d3e29e47a58f5f1e6e219413c8a870c7a241c2a98fa30b9a24445c5c4a30c1529e607480f304fe204c814932517722352432ca8120021f0c37283251e963d7c79b857d032204b4046820d06421d7c5dc88a88ebf0cc45fa82e286430c0c171835904d5073693b861f10ba21ac19088590ebe0a5442883270bce2db43df86c310ca29e40e687f3153e12941508c2302323d2c79b81cf04c6211442782b927b1073693b886b064221643af886514f2217430f829510a20c9c5b687c50bce1a24992884f17a20a54428829d17163d2c79b825d25d63d7c10381e7039a212c4238845057e30725e8c85d052a21442f3827f20522ee61318b5a94f3217414a88510bce3dc454f8d8b0fe5219642e861f10d649dc3af829510a20c9c5b687c50bce0c8442c86890a8a003c002800b0a8218f459f8a79153e1fcc992884f05de0a741288bff216a442482792eb044e079c0e68847108a26ac5dc804710ca08ec3e64a79801e002c0028b3f052a21447b88251109e29362e982708ebf0c8442c886b0d12217428c92770a8a003c002800b0a82187c0738a15021a041c4258277056a12fc19591fd0c7a191459f85010992219c2f084a3149a1efc3e2869f0ebe11ec53c90b52212083c0ee9177108e29ee4d5859c94f310dc3ab871104a60aa4177860b17a209949759029040e40f2190c86b10ba49dc2a2800f0a8211242218a790642191443084311d7629ec14a4ebb90ba003c08688510bce45b4871827f1f2929e6435885d24ee151400785410c7a21a453c861b23fa043442885e71d7616e42e38a39109d3aee22485451d7a4f642ed4a7990d2112442e8545001e175443385bd0bc23aec75e8a7902193af68bc90f5052a3e8c13f88509d77003c08387f3052a2a7c7d14321801e1514224844310ba127c4359277000a002c30f8635167e0c8475d88670bc229343df869f0d8612a44278ebd020e1fcc14a8a9f0ca20abc7ca8453022d3af622489fa9d7721ac007800b000a18d459f85450892110c42e92770c361ed4427923b0bce214414a8291142a041c1ab835b109607ec42381dd27363aec880903504c63af275dc47108922634950910b08a23aea91dc7b5109e003c00580050c6a2cfc2a284490886217493b923b021a21441288f7122da2a7c23987f322b249e64c68128a477003c93b923b052949de5c19206a4e712f417544a7893e129c48c526d8a0e140c4194a858ede210a4eac8a910de275411c8231117e26ac44449d5915a505c437496f88fe1d7c3704727829650aa29ec4a10732107c29e87268afb2a041968a848af315e42be896e8e0f1c1c74c89d521112d2e5a58971a6e2161c2c28970a4ab2b7c2b1525387ba13ca927c28f247744dc08344a7894e12844a249f993f204cc0978860a4531a3c346896ca4430cfc198863ca43f0ccc0a781a0953b39ac54e8e68a41707042c28e16a40301fc95651fd865e0a428fdc341016547c60bd846d153e03cc40151ed8a42480433851e78a421cd28dac475050e23ba8c4cdd51dd638428b0c5551ee5457e79785551eed44de26282ea97b7179c5ed86768b4f08d421485a69e373c8433c8f1aa26311642589127a4da045a891c01523e1445e69a81f31c0d18be55a826704ca35121a2c62f0689445656f83a6a1df16d422350dd89be47b496950dba50a0b644de508d9e8a0ddc2a68f3ca103016406294189f2708fc19b821e9b430edc6d04f7b8aaa3592523c0ad148e02ba000c00900021ce273bd08104ce411a52ace7314aa39fa582cb051cfa3dec2288f92960b2b9c73b84551eed2ba679a8f2704ce39a2573c453089e39c2568c75d0d7d19de2f38676959b028c0d14ac995922b341788ae695930bfc17d82f515912b2e5658ad105ee2ba2565c2ff05f62b2a52ac4711ced293e17c82a72501292e52a8a4b0a0a141c5274a4b94aa292c2868b0494ab140c284850b14a927660d381ab16ca27625cac037172941fe16f863ca0930de41bd80a3082940fe050935ea01f098c1348f6ea01b30c43354ec98d1248aa3dac30f0f6934ae0d3873498f700141c9803b1862245a614c0db01ba23423bbcaab1cdd1dce14a8921122e232c47388091232037c07685e71cfd1d1e1158035267d1cd621285030eed0fbe3448c28816f140c25387730e8e0fba01cc0b70076) (q (ReplayFast.packedGroup 6 0xad48fe8291120e0d5c0e988d505de0b74096812f02ea20ea0e9c2b503a60a4212dc09705b6073454092770a8a003c2a0861f08ae138c14a80e7142a041c15a91fd052218f418c835706b629e427285010f6a07ec35b86f104b622b445482ef05ba04b40978175104d096e073825b1192222c17882dd025a04bc38bc1751051096e07393e504b6097444782dd025a04bc0ba882484b7096c34481a705ee08a43af871f04262862378d03108e240d235bc0e71502245445388e305ee0b74096812f02ea210a280c00f020e29e40738a810b4e14041358a4d05de0b7409681748c6b26ac2b045e1918a178446042dd831a1c6c16e45018b4e003c00581510a0204bc42185e11081169e48a85e1122114067e984711fad139693b84e3001e0a5408382b505220d6c1ab83190a8215148fe863d142a115c04b81cd034e187c99d844306a61404272868d0bc2245446285a70ba629340fd817505de0aa44538843045204bc30ec7170e3d169e93b84e3052a003c50544e5a4ee003c2a2844309c60a5408382b50a8247f431e83530a020a441ab8457039a2444333800f267650240ba8841025e1bc2271c2db012e115c9f28281039a49dc2a2800f0a82043451689750c36139425e861d0a02174431e88c7222a169c271933b076228a48f888031056036c73645a788e211d47a944e58a8a003c22184e308e211d488a8f5289c73d5c23c91f124f2447222bc2db012e073454092770a8a003c2d38295145a25d44268a7d065a179c5b787890b721adc31a85cd088e23cc476849f086213ec271875908ae037c2e5880289c7187c8fc87650cea138c272934b008a437a35bc295145a25d453e85e716de09643c485b90c3615142a0861f0c76176c47d84bd024e4f1c8f88803105610f455b86b696df179c51689750c364f644634a7d852a28b44ba861b0a8a003c47e8281050627544718a390ba2110c88a8a9293ab2ee4791484d812e49dc2d38295145a25d416d85450a8218f43da884d11fa245412888e2909b025c93b85a7052a28b44ba85410a8a445431e87b5039a003c2f387890b9a110c2e5829511da231c8f8880301be29523c4c61b052a1514007800516de187460191f1097a0e4c2218b0511d9169e16d8097039a2a0493b8545001e150430f80e7142a043408382b523fa0a4431e831906ae0d6c0fd8a7d17a21e243da85a711911e265e881a704b2169c456888f04520bdc3c4818707de1f0c15286e510ee4fb40ed80470fb51e26456857f0b0616ac48745a78d12069c169818d0dc61b7437286a10f121f0c33a8bff13aa22240ed884d008e156401888af0faa22fc2d38233085607cc0614bff8afe07742c185ab11412f4648a88c503ba229a53eca7d1742178448a81dd11892e8648881dd11812e2e5c5826304ca3b925c5cc0f1d252a166ce8e7704c63672526c8e30bc2237a505c107056a0a441ab85410a8a47f45724321910e178444242dba4ee025c16d83211416003c083810d056a47f4148835706b6293423881fb14fa2a14816854f22052a1600781070a8a2a140c59166950b003c083854503de062c8234a7d914e17844514a4d8a82151431e8471001e1314280844322ce153c8234a0b88f228ea190c2db012e073493b8a0b052a0c841d38a2d15be25d2516c5e10bca23f24bac9750bce23e2190c2951eca0c848f888fd0bc2172c47c4a0b801e041c53c90a905d6047c9a442db812e49dc2a2800f0a820b6c5058a15021a041c45c82b523fa18f44838a7921fa42a40ee820f113629ec8aa4a0b92be0a5447785e3064244544ad43219eca0a1c85442db839a257c04b9277001e0b6c9e58a0b06422854086810711720ad48fe8291120e0d5c1ad8a2d03f6226a516c1dd14590c864af829511de178c4ad861b064203a451dc02f1e75282e0028719052a23bc2f1895b097a1314260894510260e4c074929d0c323dba38cc545001e001408384bf0986047c26289fb128a0e4c4fb88d50bb2403444046559ec61554793457da672383a190c12710250b6e04b802f215e4f9402290aa81e30ae451c4097839a49dc007809701e204347b880ef24ee073404b80f1001e04347b888ef23e2151453c915908e645b40c5c35305d503c693b8097221242d40e68545001e150430f829501ce285408382b523fa0a4431e831901e204b4505812f142a039c88490b515022a1480087c30dca0644106876f104d03c60078295020e0ad41488357063247f40738a810afa063448a86df04d61c6447182ef05b5025e0e69277001e025c0c58a7d0c3e0a5447780f10ca9062e0e692770642003c13b810d01de062a432c95f12a210c44b447c581e609fc48382d327c9025e93b800f0642073404b8277021a1f1448380f303151f16128818b01d203cc40988d50b9627ea0c5c00514123cdc1c98a06812f49dc19085410a8a19143e2886509920734540861f012e28ec0c5870f04a609645268e9f174242542ec802f222a41b253cc3a714df130c1754a4d950215042a286450992062c387825304c625be2a78efc83172bbc21c84370056009c017849f12de062a51dd2772052153c8754865801e1514221908310ca15548cf4865a1c600141c982eb076a29ba04bca8105a6239448a8295065a40040738a150f8622b4372809703211f1693b8a3a8643073454092770a8a) (ReplayFast.packedGroup 6 0xbac25d8b8511da10c48af44e580161392271c2c90872074c18f800f021a138c17544e5843e088412080ac89c715140078005098212f45c28619074e110c52a8271160a23448078ae8887315145c185fc86932874175431fa3e22a7c3f942c983a6025c007833b05920da430d82b305620ad408382950cf20bac10f831f143a159218fc5452716159425d83c70bb20c7c58288d110fa2ba48078a9c863f0b7418f89d11d5626fc10789c1039e211407587f6863f2164075880e85bb212c07587fc8593025c19d800f051e0a4408385f105d60a26261812084b727dc2b241d38a8a003c0e9810705d60d4c38c42098412096c1648e0e84b7083410890b084130b749f241d390ba025c2a28289041219ec14788ef0bfa096c0e942dda20a3872164c20f1c6d074e1448097041219ec14788ef0cf221740e98907063e0b247a78f271e763db410788b9043e268411f82410486226c44087e512ae07bc0f5829f06e50b261048289012e19ec14788ef03a6241c42e825111aa0b2409786bb10750b261048289012e19ec14781d3120e23bc12888d5001e002c16484e31e190b260e989070a8a082414480970cf60a3c2fe88ef04a223543da85410c86445433c800f0016187c16486bb02a23c6c1078a6111710b262648f0b1e7e3d1c99d84ef1e863d0421c83ff0591082614481d3120e003c005829511de08244ad82dd0692094446a845705a60bec271c6bb02a1115e9f282811ebd0d26104895b05ba445451d8f6485bb0a54271425b81d2115a104c29511de0a240e9890710ba025c007800b05ba096c318895302b6082409a8c3484b7180c14a88ef120e15144ae834911aa175c12885bf04b50d264ae885d052a23bc07488130c06241c2a2800f00164c9435d89450baa054441d85bd025e30d47f542dd8512074c483885d012e003c00583490c62139416e86bb02a22ae441d42dd92ba180c2a282dd11a9139614a88ef120e2174007800b04a2235435d8151107604bc17d4349852a23bc483885d001e002c4a9815b041204d417dcf0b05023c7a144c85d03a6241c18f81a7012e0d641b4829b0c36256c144881305f6235415c888109ca0d2417882f5113618d44ae44e5845608e445c8b3712ad0d26258868d25d61e84506827085f70a24409861b12b61a341b4835910ba074c483831f012e0bbc17d82950566177c33c8881043e22e4115805685f7096414488130c36256c0e98907012e15144778a9f0bfa0944104863112ba0b762eb8e308513186c4ad81d3120e025c2a282b5057623bc2fe88d504a20824318895d0bae16fc7b7825ba1660a1c8bc4209920e2174007800b12a6056c09a8fed1e1e0a1c7df41d3812e18cc4ae81d304120a2454f881305ba186c15d825a85bb074c04b863312ba08241448a9f102616e451c88d50b8e0b6e990894484130b6c42e8097066a18dc4a983490a2a18cc4ae84ff0c3e0b744ad861b051e23bc19293d911aa0bec14e820885bb0b6c0e9885d012e0cd431b895306921454319895d09fe187c27288ef153e0c9415188130a02082417682fb04d62352104c68b034e195c3d687b90dba4bac0c78227011a082416e45018d16069c15d82bf11aa220417d86570f5a1ee436e92eb031e08ac118808d117214bc44d44e58c6625743458335034e0a542b7828f0566177c33c857b043e0a6c15a888111aa22e440982fb065208ac91a865085b7074c04b83350c6e254c319895d09fe187c16d84e512b6139c477856f051e15ec14d82b511aa204c17d84b10309139e9f2854504ee09fc14385fd2211139630d828f09c72a7c22bc5cb10250b6e9f281d3012e18cc4ae8545051223bc54f827f050e204c88491370bf90a2614a856f0be215ec12dc95b0b7e23520e9c85d012e0cd431b8953069218cc4ae800f0a8a111c163800b04b63d5c7a78f251e1a054c14485b903a50a262a28f5d051223bc14a85f127d10a267ae8f4f27ca151413b828118223d7a12dc85d012e0cd431b8953069218cc4ae82db08ae23bc2dc825b05110d26096813105c60c1c41d4289864a145427f861f031a1b7c37087af0ece1c5432b865309ce0d24022828888af025c42e82db11de096c79385531edd0b6e31b89530c66257427f8335034e151430f82950ade0a3c2f886790af6087c14d895b11aa175c45c85bf05f60ca42718f4884b70c9413b863712a618cc4ae84ff066a069c30f825b05b609e422b827111aa2ca417d86790b8a138e34586571f3e1ee410792eb1172089c10f44578a2a257427f82c70b72115c46a830305c604b40c682550dbe1c2c3d786f70cae0bfc0f044578b72257434581a70a8a096417d85d70cae186c3d687b90dba4bac0c88227040e023416ec27517ea22e216dc5451e9617f430d86111e463d2451c8b5e84b70a040e641d384ca2b5446a870f14722bbc30d84350b7a256a0e6c1d31e45025e2a2800f0a8249dc04b82db04b6257c0e6829511de0a0414185e312b6186c16e88d50f6a18f431d82c7147213242e884431e862a6412a42dd852a23bc141828113a9074e2a78f44839b074c0e6825b12be0cb416d8a8124ee151400785410c3e039c50a810d020e22e415a91fd0c7a241c16981dd031a226c37289ab0f86255c2c1867483a7073412d895f065a025c16d8a8124ee003c30f93e5050223bc14a80e7020e)))) (q (q (ReplayFast.packedGroup 6 0x2741b0861b06b2025c0078aa30cce2a743d68bcd01ee2134528856095472b342a2861b0572176454ac2eb058b12ec2af40b18fee21d44408aa309c502761b0861b012e151455a82c505620bac04e8a9d152a199a04ec09d156a0da40588acd8c361582564c0a324852a5656a85d8813b0b141588ab50c36151404e85d913932b54175409d812e0d8404e933d058a0ac455a836903f6186c14d861f0cce0bac24e8565078e0f041a484bb139225fe46f882911c22b24468850712fd27261b0866706d207ec3838b390cd61fec61889d1137e07bc43647fb8c360a6c41b894f129a14342df81848d6b281454a880e813b2ad41b4861b013a481c33c9334813b025c30d82c505d62a9c096800505622ad41b0836903f60d642a2800b0c3e0a540c9821d0ff602742eb8565078e0f040678a3f07e615e44e486b48ff7186c55a83690a822e0a162cab50c360b141b0836903f60d6404b800f000a002c17580f7159a2a9c5b78b9f09760154068808b0ff60fca5cfc00f02120d6404b81a316de028407b8acd156a186c16285450bfa0da42a082710baa02745c1c5a126692dbe04b8359001e03dc5668aa7246604240d1861b156a0d841b481fb000a002c04280af07ee15e42a285fd0ac24fc44ba8d59005a36d2597c61b0ac92b3655a82eb0c360b142a28271159a175456ac4bb0ac92b3655a861b000a003c0848359012e068c051804f00160d841b481fb010a02a407b82eb0a8a17f404e8975159a0fe42bc8d831ab2354c628811115212b3630d938a956b0d6404b800f0566042455a8acd15a92ae62d58ab895ab48cc002836106d207ec0058097001e0ae455a8ad501160acc08485450c3617f41ac82eb01ee068c99d8aa7018a0fcc5c283c10a4e2cbc59b87070a9e2cc25afd00f1cdd2cc65748b31203246d48234b3195d22a1459891b51d152cde46a88c70ba21ada598ce7715d2099c8da9026965f48cc3d18b2f20da00b479b4b2f965e153c3834b2fa466222c9da81ef23852b561b481d901a12ae62a0859f074e15142fe8975169628b255ac005001e0ae415981090a8a186c2fe836106d207ec1ac80970016021455c81a3156a186c1ac854524220fe41fb81b30d0e2c9429385d89573002c002836106d207ec0428359012e2ae41fb8aa7033d2ae6005800506c20da40fd80850a8a186c2fe8097156b15e455a8975156f360c0158d58956b151430f8bcd025a027435a85d7139318bc55a89c91ac92a761b083590a8a150431e863b029e0b8a4e3c54100160f74002839121ce255c1cf87a118523be477689c71a9d1e863d0880c873f0e7c8434a9994761dba549c363043d29f62a285410792091431e831304e929e61ab8b9e8fa735c46c981ef1b7515e62bc87d3112529564108d48947715142a08141027e1912506c33926b125d6506897512b528b68bb909123923c0c50cc26327692836516895f0bc623ba3afc33d0ebd282e1579130940f0a3c4fbc2b30ac11e8640988090f421fe24f9d2f10f5907460078005001607424eac00f001618c4319815893a700d49384833904a222c06d87f88fa715e43e988248af320cc033857890671f2c03588329043274c0f681ef1a991f7e3ec82510fb51eb62a2854102821eb22bcc7d30fbd15d62bc85748fa7208403687d2939b09142b148a183fa22844a049ad8fa600dc3fc49a3849626b20b3c1671762268a4abc825106a2d8a450c95d114a1e8448f484d8a8a2f5a3e6c88110da21ec3d088788f73090c10f47ad827e190a2bac8a10aea22923d0c39916c51e2607684e2813b003c005809d0c62056235ac8e1119a222c35a88288e470c6c391476784fa4ff23b2d15908e645b221ec43d0a1a27323afc23f043d1d666eb8dd5041e377a04ac759109602543e647598132024c3ea450187321cca1ebcf5f1e9608346f042c98d16237c468884f119616f469541d38a0a1424492409783a6025c2a2800f000a0b2408683d70a020e9c17584c506a612fc2fe83930d6e1c5422791b508f21c6e83287198aaa4602227c545001e0d4c35b85d1000a12fc1c984c5089e00bc7c0444f91da151423884311ee623cc22786310baa3e1238ac545098a17f40078353074e1adc00284bf072600ac7b88f371f2a3df452a89fb08a2098c46846f193f6176235bca930d6e434423990e28d6f11d423c90ca8ba30a041438b2e8a0329bc1eb44e395262cc450443d7812e0f5c1d383bb06c90f5e164843903a60c7c007810d07ae17441eb84e30a02157c04b82c90872074c18f800f021a1c5435b8a930de23cfa38ac4e30a02157c04b82c90872074c18f800f021a3dc47b28b2f0de327a49e5859108251ade14084571f0e27a49b185911182083c7d045d18bca283a1ebc2c91006138c47c82af03a61294428851b0a02239c2b2855f049a025c21c831f001e043417584c70ba223ac9b1859111561a1c20c832906b202340ed819100620f5c37045d187323cac2a98f8508c24582280c4e3012e0b2421c81d3063e003c08680050c3e0d2428086310c6e0bac24e84bb170a174440188f911da23ec47282af05ea14144bf45d18a8a175454986530ba215ec94e844f05023df2329cf6f05023e8a280c1d305920c7c21c800f021a0d2428045d1929a27cc2f28a068a032a4c5048b2f05021404479457b9f2a0a047b44501800a) (q (ReplayFast.packedGroup 6 0x87c5a589c6861748cc002800b01161e8402a87cd01a20aac63d85790cd61ec20d4c2eb0c32199a092c0970072065c04e8193051e2a9c99d812d05d61274002861f024a0c2c1b68a3b083a09d46af83f70352256c41d895f126e226c55a8928883b15142a0865d20fd0db618581250b72151404b8039032e02740c9828f0bfa48cc99d82eb093a187c3438a4106de09d41b682ed0cba05042ea84bf097610740ed855f0d2a1e844ab88a127e2143416282af030910760928545012e00e40cb809d03260a3c2fe8687148209d432e89c90ba90c2e0928545012e00e40cb809d03260a3c2fe841d0d0e290413a83130616175a20ec0970072065c04e8a7d12461582092c545012e00e40cb809d03260a3c2fe923326760bac24e85410c3e04944ba841d1126248c2cd89a11696472453b8fa0924715142a089ab04920dbc31e489392ea224a20ec0970072065c04e8193051e04944ba82eb093a187c20e889392b623bc4af893705460c9c28e8bb2883b025c0928a3b0072065c04e8193051e2a9c99d812d05d6001430f81a907e60fdc6af898903b64e2a0d4d2330a8a17f435b8975093a0014005808b168a28142bc80a10352228c420806d125906a6002800b011648cc35b8a05093a1a341518923112a20944448893114e14740d483230b0e1074285922a924748cc5b18923106a130c3c487ee924706a417e806d124622c4498851d0646161c11483ee968b23e447588fd105622344748ab58d1a147420e8768824b09c40924a858ba228166ac827f1b3d1b6e11486da8d6709fc3b242c58a8a17f44ad88f91182244445186b703ba17442738f5e824b049417582c50ca7130c2af42c58072025c0cb809d03260a3c35987ad24664cec17582c5069315142fe8349098d049604b809d0072065c2a28193051e17f434386b30f5a29041b78275062e48cc99d82eb27e207f434c89f10aca049425d83498692194c5024a418016150410c8c1e8d67275418a866680730bac04b80390bd61acc07c8bb08d67025c01c85eb068202740078109052219e43598a4109ae16aa109c21304224f92520c6b304e2003c04b80390bd6042404e8341052217c43598545148217544ea831504d529061a082910be22a52359c039013a025c1a0800f0bd6042414885f1154e0bac2a2800500161acc2ec85270bae197425d83f313aa4bc413a8a410abd1ace01c809d012e0d0400785eb02120a4433c82210be2177c0738aa724664cec175849d168a12ec55a86b3150a24cc45b894b1c5e1614566826504ce3a6a542c221150a24fc40688b30b86037c5668ec104223732542ce2f150a2e2c5dc8acd08a6099474d4bb9880a0ffc4f78e028d6748a446a88df1002234446788dd055e06ac28b84210d6620a40a088d916fb13ec5be4ab5878e156c25d822124060f0455a4b45801e025c01c85eb021202741a082910be2157c0078097007217ac084809d06820a4433c9223001e025c01c85eb021202741a082910be2159201cc2eb00722ae630a92068ba71ad4614880080732d1404b8a3b154e4cec175809d0a8a15049fc8bb103462ddc18c835706b60cf431e8bb900722ae42e9826c95730bac25d84bd0a82168455c403985d62ec42a2826b00721304516c5d9153100e600285410b4248cc175800b0726131c5168773169626ac2ac8b0307e6490c02a887d011615e43d18c51041e00e25dcc49d098612fc38a8919128a20ec4af8937117206a4283841f0a3a161c7644bb1801e2e7e0849399098a04825a2c09714762a9c99d82eb013a15142a085df168a053c31e93f905d62e0c2ef9233001e1504084897503461ed425e835b067a2cdc2d086b5173e2d2c7578e7b236a3bca5cfc2eb097a1ad400284c10726003c084800b1356156458183f32486367443e808b0af246d46a14b838bbe13145068974968b177c007800b02b22f548fe8109098a25d204ec09d14de027415f8b2e964724bc3e88b230fed2ad64e08ab50fc619aa17cc8d1101e20dc35a82f91092499243ed3e51d56241444b81dd116d1f8e407887d006a1f8a566cf0122ea098c8474ab5937e3aac55187f7110a21bc06f85c3041e3c02551cc31078e19aa4e0c4bb10e622a44688c31137e3aac10783c713812a6600781090a8a17f45028a991032200440788030b861ad43dd4a99953223e446388ed0b86037c7824a9981da3d2c3bb8b29185220a2502c00f0212256c477894511aa170c50287ba8ca71e2447c88c711da170c06f8ee51cfa11e47824349801e04242a285fd10262064400880f10061adc2e185e52396475c239865281633e1c59493b4813b186c1b0836906b2025c007800b0c3e07ec04e8aa30b5618fc1a493f10b2202c417582b30572156c24e810901ee17ac096933b028204fc55380af182a2a640d58043153a2b32021c8f911e623a4346804311d52a7691986b70ba203b47c38f371ee228643bb4a99801e042491988131012203440182930732139c7a94349812e2a6454e40b18c360da45518565069216ac31f809d06c2025c2a2800f0c3e4fc42c882eb2466127425d938b156a04b40a087ad154e199c1f985d9056204240588b4516df204c54886b6968b48cc0d58b45159b256c4a98937159a24a25a2c1ab0d6e2d143c488f911e623a4566c68d008502c6007810901612ad61b081749547) (ReplayFast.packedGroup 6 0x190c05192528f630a9c24e81170d8e1e7c30682590a8a17644a688850f134e2c5514717854e12741e381db13e20d8c12581750d6a045c50586c117d6141e4a688410fd6228c283929e8c6b0bac271800f0b6612ec2b2940103ae2eea20ec0970a1e0d0401c8545013a0bac22784e3001e16cc2fe8b750bbe039c24e8635083a12ec38b88df1002232c1578add0e9700c401d803710e61f5c12581da8e2f0bac25d80970072027422784e3001e16cc26b8bba8c1318241578ad2883b10744684635812e143c1a080390a8a0274175844f09c6003c2d985fd16ea177c0738449083a237c26388010c6a0f1c50581db18520d8c38b4635813a003c04b82eb0072113c271850f0b6610741a085450bfa2dd426385d9271615843dc89c08b670d0426285f101ed143e04b809d05d6113c55c84e3801e4fe45cf444f812e0bac01c8b090a8215145e6863d033e0d5c1ad83390c8a059c007844f27961324271941123ea143c3008175000a002c04381f90af22ada287cbcd0a8a1804002800b170625d426084bd0f6a05d451781f90af2143a271cbcd0a8a067c19c8601067a0d6c0ce82eb0016150452383dd172216ac5a584e30b6618d480945b392ea1ed42d94635a1e247247d0913923aa0b4c4da45b38a8a18045c18975166e12f435a84e79d5e00ac73d44e3a2ee3db48b491b52161113e04b8039179a15140cf8541161219141ab863d05d6151c00784f3243a1174333431ba09e15548a5428991d622ac2c388fc82cf15042a2809700722f345848645033a0bac2a3800f27c22d3490e4039812e00e451d8341013a059c1888275048a1eb44d582eb051213042b14289812e00e451d8341013a059c1888275048a18d43d6403982ce0bac04e80970a8a003c144844f098212ec5ae85d9063600e431f93f902122a642f5897480730c6c175844f00720eec20c431b85d6113c25d8545098202740b3828916ba176404b819703260a3c18d84e315320ea43438974889f025c01c83a705120bac22784bd0b66139c051809d02ce0014028861d93e215922d9c039013a025c00781950326042420c863f0521113e1d3828900720bac04e80970a8a003c263844f032a064c0848419082a0a4427786790c262c92227c09d074e025c2738197051e10e40b3809d0512001401c8097074e139c051805113e2065c2b189230b221a1a144c2eb09860e9c262933b0512113a0b3c2eb02ce16cc144c4c5051116ce007809702ce064c01c85b308320654175809d02120a4430a863e8b672ebc0b3c2eb1406059a20ec5450b65059e0b382eb013a151420e84c3098212ec27185b384e209ac32e85d489c7027404b84e7032e0a3c99d82eb0a8a17641a4441d813a025c0b384e7032e0a3c21c84e3001600140b38039012e139c051808526760bac04e800f27f2107425e83930b66056416f826b0a1e0fe42bc450f800a014400580850f62143c0b28b370d6a2d6c6a545b3800a0bac01c809702ce139c051841d097a0e4c04e93f909c601440058085267613bc1fa85790f62143c2d98d7902cb20ac44688e711da1f6421580dd0a0e00dc0b245b39aae00bc6aa44e78072003c005841509de2f5220ec09709ce02749fc897509c60bac263816700724cec002800b010a01443d1841d04d6143c33d85b31e6e3dc43a58e7e8b6716cc30e467b8fde1fe403387c68c3b00ac66845b3822200b4773450f8f62356462881111aa51076007800500160b7c20e815908d248441c844e7812e00e41a085b289c7059c99d82eb098a113e18d818284b7131412d431b813a1514903867b051e17f20c1c2eb097e151426289fb0bb200141c9809d012e4fe418d86b70e2a060c2278b82863715142ec895b11de20ec4a288d501c20b162e187ba82cf0bac04e80970a8a1eb421e8167098a12fc13581a98bb2199a0c1cb3716620a1c8da8d9d04d231ac4764167812e28ec09f814100720bac0c185eb135e059a0c1c2eb035212ec260809714760d0404e843d04ea089c09f814100724cec09685450c3e064c05180a9051e17f434383a90b220b14914830b0306138c4094183855e060c3c4889b120e22e4178831b03ba18720c1c8ef111a239445588f711e61f6447682f1063a143c27d842d0305138e2a285fd10060a4c27384e28f63204c40187a1950a1ada185c1ad061506a604b8a3b0682027421e87ad027e050401c82eb074e059c0c9828f03520d042a284bd17f616ce343836d8b22157a0d4c2eb0352131a185c1ab0f8d059e04e8097001e10642f585b3024b4fe40844039813a025c01c819703260a3c185812504ea290421c8686824b0bac09284c1098a00e404e836306da07f434a81db0ac60d8c04e803905d6049426084c506da2a9c04b8197061610f44ea81fd0d2a076c002800b097a0e4c1f98087014201945ae82ed03260a3c0469233267604b498d84390afe2dbc2a285db0f4230a40b386d30e921ec4477895d128a23542e387ba8f632a7447581a511cd1e8641d8a9d10550db604b836d087b0c543d6436d954e00141758125098212f41c983f305be0bb418584c5246604b4005861f13aa022c18b88a10f42255c13885b9130e10f406e8848861700141758125098212f41c984c5012e00e40cb8aa724664cec005854114761b643da81a906c60c4c32e830907e6022c18585590b36))) (q (ReplayFast.packedGroup 6 0xc3c283c27504961592021c8030356010a27ec0c30146150400582a90c620f84319803905d60d0451e84b5000a1a4c25c84b70966028404e85450bb2138c58d844f13aa2f34073848b0d0e167c4d5887d0a560a0447c8803118e23b42e1877a85f3030c01c82eb096a001434980a30a82002c154863107c20fd43198341147a12e425b84b3093a028404e854506d20d8414d80d1255a00c422082b90bb2138c43e844f13aa13f421e8bcd05f22c6c073848b137e0a4c08a86c117d6141c140852b9d0e3bbc26e8ef68a0f20ac92d88e4887b1c5c74b88968553030c05185410142168401c82eb096a12dc9e4855e853f003c005827506de10f40ac40c380722a3406142498db215142a08bcd161218f2061c03905fa0d2400280510186059615e94028187030c01c854502ca0c5412482fd035109262fa803882cb030c1a480390f5a17d40028051007215142a085db02ea28a41b183610c7a076c14f40c38692001402880390016030c0428165049207ec1758361096e18720b2c9cd02c907fe2a285d504e1030e061827101860d2400280510a5607fc3da856483ff00e42a282fd0bea17520b2c00500a2157c30d85a4818700e42fa80390a8a030c17e85d8818715142a080c306ae0ccc1a08ae481870bac0ff8039033e039c15481e5018602741a48165096e113c15084ab022e1b045f581e50a0e001438b83930e2619ee4ca8e8a8caf0bac31fc4b70ac9174e01c83490b0b0bf42af450f800a0144a0142a983fa030c1a4800500a2224441289ad0a1e14ac13882a901ba4f5c44b450f90660aa663c854f18dd0a7e5b38564818707fc1a4809d1006143c40487c708561fbc00280510616019c154852b0fee24bc14f80c28a570ae426b81da85531f1c3f7806704660794404842b000a01441858801055224bc3fb858503b60d641b0861b03424cf440c808d100a1a3405f86a10a5516161b1823f267a0a4c40282511b0d143e0fe87f883ff143c0ff4523800a0144448888b135a19aa287c03905fb12dc17540c3961e030a154c63f1886098c62041ff86920014028809d0a1e161417e9401049a0d8415c81ff0ba60aa448e880911ce20c43ee88cb00ce036c38b87131a8d0aa604e83490a1e161417e800500a2500415c824d06c207fc2e982a910321fac420852311be08cc5cb42a9813a0d2400280510c3e04b4287858505fa500414d82b9049a0d840ff85d30d6a0c2c34684ad0cae1d2c3e3867b100208cc3918805029e20545db881d13aa0aa42df881a8e9700dc3e587d701b61c5c3898bdc8e2f352c74781ed1d6d1c4e13f828114151ad640187d91056231c06d87128caf195c31f84ad0d1a0c2c31a87c70fde10ac0614657a7ca32bc0f68c448c7f32cc66a81ed188d18d613f828115b9174e0028051111a228c448883311161fe44d68c6f18e231cc132827f0ef50bf600280510616221443a88790fee1f44411868d055e00dc21580c303fa21b2061c2fd0466019c0618c450ece311a2c2c3491365148e3f5884100ce07f4451450f8692157a271c9f302e5042e0fe8d3f1b261f4c0858d80889f1ad42e9882886930dac01c42a99036261c3f74167867a087a04ec03906d600e4081829506720a3c15980978be6159201cc097013a0bac0b384c50072060e19c8615052100e622782a90072025c2a2800f0a82050c0848bcd161211f42078b1282cf025c04e82a90c7e4fe4227803905d6003c27182710306130c25d939901ee059c1ab81750691138e04b809d055218fc9fc844f00720bac2a2800f0a82138c287865d267a09ac2ec84bf028604242078bcd1625143e2a2800f0baa175c25f826b06ae03da0c1c097013a0aa431f93f900720bac0c184e3976211f62a08bcd144a067a0c1c44f055200e404b85450a82060c23e863d0c864f7420784f288fb025c04e82a90c7e4fe401c82eb001e0ccc584812101ed060e01c80970ede060c1998a3483070e9c04b809d055218fc9fc844f05d611f42638121030511f6227803905d6025c2a2800f000a150425f846902120e445e691f50c89113e154803905d6027404b8545001e1504221835308ba12f431f93f9021203dc5e68b0906ae2b92154c2eb093a027404b8545001e187c22780e709c6177c154842f279649342218353143a117422d84bd27c209c42fc8c07082618dc280847d12b6237c4f485099716148c8ab447d84e211f44ae88d5120e4e8417a85bf0f2e1ebc32b850907e624a223ec2af04e2143c2c288cb0e964ed408c8ad108f916162df891f12820e645c585239d8e410a287c6510f2a1e5c3ae87af08fa11ec9da85230a2e2ce432b89408a0309c440988191002202440d880d0b7e0e645c59156883b0abc89386508553025c28783410072151404e82eb089e138c00785b30bfa2dd49ee85df093a107431a881310320aa42c294031012001401880510146203420f85008b0b206412c808d0a8a12ec40785d90952170c3ce8acd0d421c5c7c9855b0ffa205c2c2880d01461f1c3d9928d006201944f881730cf51c5e25d880f04b215142ec87890fed18d604b83410072151404e82eb089e138c00785b30bfa2dd431a84c7078e02741758039089e039c04b84e30bbe4f7400785b3068215142fe8b750c6a131c38b82590bb2002c2a0866b0f621ad406f817502e61dbc18387e300fa) (q (ReplayFast.packedGroup 6 0x183c444884b116622ac28f82511152079c6f4812f245e209a0f3c325034e0bc41698de71bca2cf40c7827903ce0a12307c60f05a6083c6f346c1915a2cd4107860f9c52154c6fd44e79bfa082470e888903de38d21aec36b0b09042e00580430166029c002810b06ba139c5a5833505c60d8c183808b019a14be002800b011602cc04885791a72350469a8d371a7a2b8c69944e7801602cc0028a290116503c04885791a82154c69a435d86ba00e400282eb096612d41c983f286bb010c01c8545001e002c2a0835c8217002c02180390a8a003c2a0810b06bb14c41f08637069b0bac1a4c4b7097217ec082941a8217042c1a4800b008602cc01c800f000a0274048835d05d6025425984b900fa12dc0ff834c86bb002c05983a502de0274273830905c60d6451c835d0591139e014906886bb099401491c6859322a44678099109d042e005804301660d74333800b008602cc1a4854107ba0d74171835914720cd405380390a8a18ec5da8a29000a003c005808b0592042c0828579134650721aec0a7000a002c1b183070116042c066857885934a64164434d820a0b2622784e6814f00e41b580a6848f214447580991155029e01c85850a5e091c05385aa82df38bc10488b2814f07f4297835d018a0d3401c89ab05d612dc2b281d9097201ec25981ff089e15142ec807f149612740188065008629e44d489a714fa0bb42c880a7119e213c46688e10a3e0b22053c0050722029c0b78e911d8a099476d40a7901220c4053891682df21540b786d30dae1b7434f860f10b222dc49989050132147c0978a528c1f0e04307434d844216541a6822086bb00e417584b706b91ad63388ea48c1f183c49646719db2083c75c45dd841e387a297c03905d612d425b8005097201441aec2f90ac90d362a285410a5e488433e89ab0b350be625a84b713e2157c1b089a88553154c89042498aa646ca111cdfb041e37e20d4ce29041e38620c3c1870ce2219c2f18850822b15142a0863b0e4e18f204ac69307e9024604a88570fc2024445940c390a61f6c04888ac813b39942a98e088087030c0028039055213f417580650352010c154809d00721514002800b093a12cc25b84b9096a0e4c111812d09da050417c80e7032a092404592f3006211041ae844f069a27545258169022a202c40c87ef1002203c2ee880882d31b043638beb0f3e05a441488410c1e20da1a6c1d914f90be6a0d85eb0bf5092611180390966001425a839303522a9c1f94223807212d425b81a90552030c2a0903f03424f742d0835b177506a61548043243e030c01c8545000a002c2a082eb09fa06a40ce903f03424f74242848906ae18f40ba91f5083229ec04541a9800a00e406182a909fa0dac34982eb0086002c2a084ef0282105c20a8489177e092450d859d135628ca021c2a9018600e41b582eb096e010c0d492030abd010e002803901860aa402184fd05d60be42a08a3b00fa2efc1a68489082906a6002803901860aa427e80c904460bac25c8441096e12cc17c8545001e002c0ac830906de0ae40d44223800a00e406182a9008613f417584b305f2003c2a28445097212dc24e836b0d26002c2a0861f0db2190c3d685d506822efc111836f03fe122c244844f0d0e10542c883df00fe1ad44df8eab0f6e4e941068dc70f02371235acacb0ff6234227ec2eb097213f2021c04305d50a7e2ba89248087030c15482f900861b641a094270072003c00587ad17aa03ec2a285410c86001424586870b3e480c127844103b20dba021c2a90086030c1a0803925620be400286b52406093c22081d9053d1c4e82691488d6b010c15485eb01860d04a1380390a82167c955861d89160baa021c04305d5169630d855e8087030c15485410a8a1914199942700724ac4002804309fb0334065824b0881010e17c8a3b000a0aa401c85410a8a191419992b1096612d43498b77091612dc24e800b07c204b404e861f0b420fcc979808b008611044d5835d1696113c7668f0305023aba17cc2a90a8a15040d093dd06661912154c03905d60be425c84b50d2a0aa425b84b30a8a15940b294010bb20d8433344e384fe2c14468825112090aa601c82eb096e12e425a82f90d2a500c01c82eb0966151425b85d504e2138c25c84b505520d0451e80050d26127406180a10c3e0d8414d84fd01ce064c0ba82e3089e25fc59c87fb13a226fc74b826503a113f601c82eb096a12dc17c855f0186031c1548341147a028ca0d86790b55138e06182f9018e07ec01c82eb097212dc17c84b50d2a10f61b0940285f307f401c82eb0966151425b82f90baa0aa41a08a3d096a001434984b90186028c005854109fa09c4271844f062e10f4283863707c20fd44108b331122225c45188250bba222a27ec03905d612cc2a284b705f217541548341147a12d400286930972127404e861f09fa07fc21e85a50ff2223445288971146209444582a10b7e3aac14092128b4b00e417584b3096a001434982a9068228f42a284b705f2175425c84fd03fe10f422788210a0d14ae0ec84408a0f3a344df8ab311a113f63d68176887b15142ea81ff08790be601c82eb05520d0451e80c3096a001434984b9096e12cc17c84fd0a56141c18a830f0cba10f6227843c8a570c4c95644fd85f2030c01c82eb096a0aa41a084b709fa) (ReplayFast.packedGroup 6 0x3c005804302a207ac05385f50a1e174c2ee8105069e183c2e784f28c1f010c01c8545001e14c41ea83488bbb4abc1ab86668ba700e425a84b9096e07ac02480a7000a002c2a08a710906079c52f84f30566168420783d503b6022c27e80508b9f003c00285450d4e12dc241848507e60d3e14a8271000a002c04582c50b9e2412162c0050016022c14a8271069e01b444688a3058a222a036c29504e21c5c5ad88c7105601b431745cf912e234447682510e2d171e002800b0116225c41b892500da295218bc03905d612dc25a83170abd14be13885071d6d0c5e01c8043014e01240f5867d0cf20bac25984b7096a003c95784b9020a09c42878317001605442c88593283614c400580b3000a12d4259839303b2033c1f9852e862f012433c867d014e00e42a2800f04ea0c5c2af86310b221706222941a8a1f0da4125850e89cf1a2c346897288d7171c500443da6ba05d20f3c54513c1045618a811480cf0bac24384890529012601c80490b9e019c15981e6882f12d42b24405805e37e204ec55318c9019e01c804927be02741ad80670add027604e85410a8a012413a832f15c90a762908190813b012401c8357051e019e30e82908093029c002800b00920274033808b053a105c5c4803902ea1dbc1ab8c1b02290a7601c806705d612e425b836b0d2a10f4033803906d60bac25c8695096e0a740b28049000a029c005809d00ce022411a800f008600e417584b9020a12dc259808b06d60e44236817517124d7405f89d90d0e0bfc3358405058e0bdc4e883ef04d231aa1f7c00507223aac4e88e971b3a0d3c555826510a2239c5f38b730a2a1cd217bc897116e2164476880f129a254417b8229064a0fba202c02110f90fbe2f1868d00ad0bfe0078105109e231c468880101d22c1214ec06700720dac17584b90d2a12dc1ac9402846b029411040678072029c024809d00ce0a749ed800506d60e44138823508d62a3422742358af208d214ec06700720dac04e80a70086003c17584b3096e12e40828271089e08d40028391053a1ad417f8849069e0e040368890869f09c446688e9058a24b217fc85510610a76444882700da22c211acd510aa63512033c09d007201241b58043001607ac033834f046202ac11a940103b62d9c1ad8363050b199c08a423586c205dc5c48416846308fc0ed8359043d019e01c81eb000a019a111d039041a4092033c36b05d612dc25c806700a10856546844083d700e417e803903cf0dac2b240bf85d6121c209409d807201241b58043001e00140058693017e02740b983f507aa2fba04ec0bf0072012417584b9096e0dac002807d00a2500c021800b06b20da45ec809c83530f541f940bf80720dac175863f000a1a4c05f83f8821700bc43e40bf80720bac25b836b014e001400580670109027601c8545082e305c1ea86871649019e1258bba8093010c2a28541009213941ab8667244101260538043001602cc04e812d0092042c0d48889109622cc45587d5034e0c9428f84230466063c37186dd0d4202fc033882703d6079c45482f7053a1c7c5a98b4704ca2d0a0f5c8ab1096003c08287fd044603a40f68dd683530124021800b016606a20f3c30d2705042e024809d154e002c02180b30072003c085815106d60e940b781eb035306a40f341eb86d622ac456825111520c3415e826c830f1774720410b8016010c059809d009204b400782df02160a6c30d8215030e4e0c082822303d606a62a981a883d7002c02180b3001e041411180a71112212c45988ab046223043fe851f0d1a03a43b881eb1bad088e6fc8dfd03ce299c6e942158216186c00580430166012410a8e0b03ce170446042158216186c024809d0016010c05980a7042a222442588b3115608c44608aad05ee147c34682bf0ee21ff210ac20904ca06a20c3c00b008602cc05388a9119e213c463888b11be079c0d383250a3e08a434690f30dc61b74381871f05fe07ac47082150c66161c471410b80920274096800b008602cc0538a3906de092c127810b030e06a40f3826511ba233c463920b10e5079e1118e08835306a473241879112212c45988ab115221bc45f81a7064a147c14e82f715061b740c7410b9bfa082455688a880930274553800b008602cc01c804903ce05ba024c043048e012412881868093010c1238091013a002c05980a70092212c45988ad064a0fbc118828502160a6c14e8a39059108c60538889044e08c411a836f10de22fc0ec920287df22cc5538039080a100c1b583a50492418a142c88905ee061e13882c88217010c425851f034e00e430f83ef118a30fc31986370bde0dac46188bd118222bc34584ff083e12b439440498086091c04e8aa7014e00e410983230216012442b88470452061c42281c121b2100486781e786d60e920c3c0a70086211c048861f04960dbc14d861b057e0ae443387f305921a340d584b105ee1c7c93a91f90d3e061c4358c3f0c66177c9d088688093084c02182470122027400580b3014e026444a804903ce0dbc30d856103b2033a0f3c2130122092c5e9887b059207040db90248093010c0079203049e0dbc30d81d90aca21ec02481c1020a20340748f468217042c429409d8086174c04e93c90121042e04c8902813b002c02180b3014e139c085800b008602cc053809d0d82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc7fb41f583ea07bc6c747e18d0608742d047d395361cee3e982d90e751f4e5968fd08fa3009c71647cd8a9a152c2a7905c8f9709a473b47b78aa63c723d9d0fb1c5a083485347b18aaa153481b47af886a44ba3d6c3bb05d51e761db85ce8f2f03145b8478f855e046236bc5551db51196232839282d705ac56386d68f1306cc20792c109e91e067758f2c8ef7431c26d90bc8dcf00e4373414d802a05323b8c0fb033d1d9e438886f0025011e1bc9224807f00fc023880100251d2e28f818e80ff01fc951474780be02ca321c2b30c851c7625a8496829b0dec0a64085810a021c0f2871c86bf100c108835e8e6b17b4394c4f102b51c9e63f8bf28e47008c0178cae8e4300ac745471797e6171c6c8470d805e3ec2382d01d0db300ac7954649805a4072314c2d70c92138431446d387e2062235ac6d300561ad2369c6d31baa008462946d3804e009490a46c789721a52360c6c122de13848ae46c189ba137c8b246b5804a007c62b468b9fee034c7bc468796d61c3451343f584fe0fd233ec161157d199e916855e830f199c0c38e108ccf444c1068211218119762d485608c8b25f44bd8d8705ae3652321c23f03b518fe11e82411485127e195870486a306ac1a842f5893e2df2145c2a10515026e17a809a8a5f11a4297416f883605ba17dc63b05f518f606d8a4e86ab14645ed42a5854a0d521dac3b517bd04ae069812a836b10340da463b81ce30d2171c44905c518de21187468c6712945b0429d865a0a72253c449094d18c62d68fca8c5f0ce45ba460f8486201a2eec0d30f1d174e1938b6c8b9f10441d245c789760baa29dc5af1e11148e30885ad0baa0c3c8f4450f81a6041a279c1fd048a2f22025c04b25ad11ae0018da0887b42fc2a7901a87eb0a0c86243ef8c020bf42fd436f84c6382218bc54f1c7d01e61fb83f300f20e4a162c33d066e041214fc00500a208d42ca855e844700c401b803b142e50043e841eb857209aa0e9c1e70fe6202440789f5103a479c405411585420abc47c4113a43609aa021cfdf0aaa3eb201cc03905d6010c25b8545096617642ea865d096a0af413540f185a626f40f140a7a22e07b40f78d3c80db09ac2ec40498426088a021c2eb00da09c40f58049008600e40078005096612e425a844f01e219f433c92af020a044c028824b014e4d8c10e941b018a4d740b940a7814e01b41388039096612e4142804303ce044c018804901e219e40f5867d255e113c00284b5072604540e982ff05da10f2142c88b0ff2037c44b41e7834e06ac3f94113801e010c01c84b9009203c433c81eb0cfa4abc082806d04e212cc22784b5096e50041b0811283a70124078867903d619f49578039097212dc1388043022a213c46388df100222a419280e90d1a08a41c44115801e010c01c84b9009203c433c81eb0cfa4abc082806d04e212cc22784b5096e1274002866b00a20b14298848126ba05cc3b7908100fa139c20a81151006206c407880b0e421ff208ac0df10b223b448b8933116e253c19280e9083e02640e98b7881e301b41388039096612e4227811501e20d6414240f1801e151401c8043096601b413884b9089e04540ba935d01e20d240bc84b5096e07ac024800528020144064855f04ea0dbc2ca834281e303c40f585450a820acc8fe85dd0c7903c60368271007212cc25c844f022a12dc0f580490a8a150453881e70ade0acc29d8ae480db01b4078829f022b0d5c08a429f8cce03c403685450a8218ec9e3863c81e301b40f58049008600e4007867914a20a7c0788361057e0414175836b0966044e0ba935d058903c601c80490cf20a7c07881eb14a219f403680a700861514007854105d612cc25c84b5020a5004138850f006209d42af82ed062a16442c9864309ce506c276811305c63b3c74e8ec11d0a3bec3dd924885c711ac50085bd11bd044e44b885911da203c45b83250452044a14fc61b261503c6024867d00da0c1c171863303d603c439382c70cf2294401c80a7008611b42a2800f000a0c5c15f810505d60dac2598693088a276417f941b0936164429683f30e0e0fbc14f4317807207ac002836f04960daca008a8d00a101b60f58049008600e42a2800f062e13cc03686790c6e0bac52884b3096e12d40828445058b0db4a0d406d862e07ac024803905d612dc291833100da0acc2e792ae80db148c01c8043014e07ac18b80f109e60bac25a80050d2601b41989427014a12dc28784b30a8a003c00583490a622ef4171836103b61a541fa82c50b8d148e01c8043009207ac18b82eb096e13cc2a2800f001615042d085230822174c1ac836105660b8c08285fb177a126a2e9c0490a821684291840f0072010c05381eb062e13cc17584b5000a1a4c25b850f0966076c34a83f50b8e0b148fe832f0b9f29c414742c58a8a003c08285fb0589148e2a080490b4200e402180a703d60c5c07884f305d612d4002869300da12dc28785450016033404585cf06ae199c29145cf800a029c00581eb0072010c024831705d612d427984b70a1e03c4349806d019a022c2a0859d240616842a281d904ea0c24291c1a90c7501b625a84b709661514007800500160214028852328020acc08285fb07f201b4162892489e72a3401c434f866228aa18bc039062e0bac25a84b9096e15042a286450c7a) (ReplayFast.packedGroup 6 0x1fe40c48043007213d42a2800f05960bac1a9800b06d60bf421d80050abe15942d487ff02ca0be4067808902e622723ffc03904e6123c02184f50876003c1658bf105d6121414a82050ff206240ce800b0a820f741b582fd0abe16441a185a90aca1514002835303b2014413a84fd0ffe5094186887112863d3c0128e1c92870a1410281dd052624ce48280df11911ffe3ff889d889e21c675b8ea3041a370a3fcc48f008600e427a82cb05d61214240800b0a820f74102841906ba17342d546c1889e3adc751820f1d991a9e002800b283201443fc45cd80160d6c12794188597173417e82cb007209cc48882eb0d4e010c2e6836b074a00e427a8273059622b42418485175a0a5448a88e50bc629cc85a46a7807209cc16580430b9a13d421d89050a8a003c00286a70f520dac48088ff05d60e0424090a7005e44fa2e6c0390086151400785cd09ea0e3e1c782ea8b9b00e413982cb115a010c2a2800f0b9a27fc2c984f5152a110a2e6c03904e60b2c48388ad0086151400785f90b4e173427a82eb143a0d4c39d45cd94ea42d2165c48f0016150436082cb0c4a0f72165c6c10596010c43880390a8a003c27a8443113a231431188c31266173432f49338d8222e416588710a8a17e42f08fed05b2442244ec0390086003c2a284f50886171c1758353097a1cea413c5e321691cee002855f0aca1654118823500a11b06021893310e2151401c84f5001e001421d86a712850b2e0218039001e13d4360843b05962fc45d642cb8016123c2a080430d8221c42a2803909ea003c002843b0d4e1cec44e83dd13ae0e6c42582cb1f9e38740978091104e01f427e42cb90e21514021803909ea003c00286c108761a9c39d889d0016123c2a083dd06d60e9441088af075a275c1cd88b705b20b2c6f5809109fa0bf403e8a8d1182209c3cd87fc913b00e427a843b0f522fa41b587b5916222dc1c088ae8d83010c01c84f5126621c42a2800f000a110c31285c70722250a312c039008613d400785450886123c1ea85c705d600e40078545088631fc410845d04e20ba49da4043891e21c401c8273124a010c360897d0c4a242c4a9893312ee0b648808471221225fc01c854512d217e43118967273a1ed444e81bd11b125fe438803904e61894485897705b2123c02186c112fa254c492910108e63d3c2a0800b07c2003c1b289a1130e041c2c88653898a194a4bbc03904e618944858933091e150400583e110e23f3c7df8995113a4e744b3862312d20d945f48987117a103c1068dea8c4b00e41398871091e010c360897d124a150400583e1131218944bb8be9122a1884489939d111e25fc7d681ef1fcd25de312848f124a26242a0800b07c221c401c8273115a25dc26f90ad041e08348b4840f1c6526861a093dd081e1a124bbc625007209cc4568043120e123c492898910e21b044be8fe51f7e11cc106820f1e1e37ac3c48fe88c4b123c49289890a82002c1f08871007224cc313862505b23efc4ca897706ca2fa44c3840f1bd60834461939d111125de01c8977273a229a4cac03903de21b24c4c8711f9e137c88049878086249401c8545000a1a043428b4f06ae0d6419d8341098212f430984c504da0e4c17482fe8d8300e42a28b4d08160e9c104822115be22f44568b4f0c4e1a044624043891e21c401c8273008625f45a6852d181a1b02021c36b000a1a4c4928871007209cc021897f12160b644f2497f89be00bc856497d924a21c401c82731fc220848a8897b89be242a492c545001e22565e78446891f00e42a2800f122e123c3a18545001e2f3a360c6810412088446288bd0c4e22b2247c871091e249448b86c106d600e4139890b112a001434989438aaa1cea360c943007209cc48b890b0f5a2082247c94300721b0427b848e928700e42a2800f12861d0c27b8bce92af15548a04943807213e4360802f12ad1b0601c84f904e63f8c4a186c11215255e438803904e63efc4e293e4891f00e41398545001e42ac8a78943091e0b347b3829522c60a1c472494390e23f8c16c90fe926f240c4a186231281248e002800685d324cc43889c305b2248c17449338072273c816492d84e2003c002800b11922cfc483814901d639bc8078f26924b136c2708fe4924709a47f54917807213da452c271007209cc41088a18a12232244ac871007209cc7d6902d138a41120b7c5410b4205ba1e1cd9107860baa449c545001e0d4c24288918286041a438c03910e2453485b8891005e456a448c0051b4121c601c855520a121b643688711be63f62438c2d505a64042436d10322e60b647f3485987c611241e88c19247918a6132862890ab4c14320885388da0fec96e48498662087a02ec05d145d211e16b8254906300e4609403381aa00ca412c017247d1ef617584b7097a1ef2411c45b05d5208641090fd16aa3f4a410c821102e0b648ad48219fc20b54803415f82be436a27fc45f0b6210fa0bfc0a300a105b668781111dcd04ce18084ff026605540bf816c902f0b5c169912483eb07d46dc81ed20f907d60f981f51ad91fe61ac81da8fe742ec9a5910c836b15ac0308d5b081a45c40da84ef26f21fcc98a87f890170edc333480780e23b823fdc3b7011d1fe652380d126ae0d6c99b47f7807248623f9c40d14c60e8a3f1c5eb07dd1eb63d683a68dff)) (q (ReplayFast.packedGroup 6 0xf2c3fc8995117a222428a939d118605543b586a5005606323ffc03904e622b410687f9124a242c1758fc5097212fc3ff4817826a010c01c82731bee0b543fc82eb124a242c25c84bf1be21ffe48384311209189616a820d1bed0d5602180391bda4f920c5c7ff02e504d62a2800f0316010c31282d302e600e4139854509ea242c175849d097212fc26184c5120e24141d38911086210642bf835513f220b491781350bb2170c72e802721c10d56021862505a600e413993dd033a01cc48a80e706a91ffe17584150972130c1d34625808600e4002862518760bac25f84c307261e2e2aa87d28c4b1fe401c827312160bac42b803904e612e425f84c3074e241c48284311c4600a488e41d5805e208209ac8c9109e04d446c411397ea044a0b9c7ff0c4a05cc021803903aa218416982d7225a38ac20088170f160baa430c1730a8a003c0c587ff07aa21840138de890c3010c31280390ffe075416a85a91bee4024200882114c648ca0eac0390ffe13dc31280431276075443083d50c8a0b540138df690c305cc42bc545001e062a0eac93b0ffe18940b9804305a604d432281d510ad1ffe2a0800b0ffd20a6021803904e615140078601021a196c41488ef05f61f1442e4829808600e423984790dde0b4c89946258a82002c31287ff87c205cc3fcc00f007215140c584f48c4b00e427b8173151a05cc01c82731206241c0078545088e242c9198075073229bc47f41d58a8a003c0ce80fb088d05ce01c82730a8205cc0ea87e90f0a16843128903115a276c48b890b1f921fe489d912b09c23f6a3fcc03904e608346fa8e55138a399a3c2c00f0a82088416287848c4b07543f481730a8218942d082cc8fd300e400793dd020e4e7c0824625808600e43f493e50ff20b5c8968e2b168218923fccfd51bd2084c31247e9808600e416982d520123f346fb820f0c4b100c45942cd808600e43fc82d305aa40520eac173007209cc0078005001618940ea8149059a1e4627b890a86ab0d5447242cd801e002c01c8273033a001459f89030fd222b404c82cd1c5637a42708e20859b00e41398903001e002c0ce8005167e1fa445680990a8a13242238791059a239407487ff102b27146ee42cd807209cc481800f001606740028b3f115a02642a284470a820a549cf82cd0b42276c51089c51ca91e4648188ad013200e42a08de31c3603a410788e50f22399a3f4c4c9001e002c01c8273033a001459f8bf50fc2239407487e90fff010c0078f1505f6374420082cd1e251fa64fc817510591dbe01c8f551e1a13847b041d58c4a075400785450992225232dc0430072196c16982d71ec1196e02180391e1a0b5479041d5833a05cc3b78a23122e24ec43080930fd2075404c88bc83ab150411081d525ea509a0ead21b17ea010c01c82730486196c10e81d516351dbe0b9803909ee1dba3fcc04300723f6c16b913a85bb0b7445c47e18ade13623b7c625033a05cc02180390a8a003c2a084471276205443080e911e60a542b7939f059a13644b485a1117a02642c38a2105a6389a312c173033a0f5401c84f904e6003c002800b0c4a242c59f848f0d82138426f802b1f151b0636084dd1cbe05f47cb46c19cae05f47c7448f807209cc27c890b07aa123c360802b1e2d1b0626d802b1e29191601c864513163f72322cd5d00722642312c03909f2010c2d4862505ae44b489a8f611c5613740be88608c4b16a41ea803909f2010c3778fdd1e1a3f546f484db04fe24ec43088f3013215bc4cc45a987aa010c01c82d305aa123e0158f2087ab00e427c804304e6430c9f2890b05a637b20b9c039001615041f0817309e90e1654f827f063e27aa174d189005637820b9c17305d50b2e5918c5282e700e42a2800f02e6117422184b70bb21754187866482e728741d28039112601a441080430a8a003c002827102e6110c9da84bd04a2062414a856f0bf20cec14782b300aa490c591866a831328c4475417384e2150400583e1112601a450e8039000a10ec24184b70d261f4c0b9844f02ea0d5c1b187e1177505ce14a804316b6239c1c288ec80d328741d2854100160f84021803904e6003c00288ff0292240c0348271114a23241cc89070876120c482829501be2d6c4724069808600e41398545001e11742218bf1120a12dc14a85d511ca1dbc5ad805d81ba20b2021c2cb00ba0624021803904e6151400784f505d6110c1a9845d1126050c138892d05d22354400884f01d63cec7a7820d1bb1017602180390a8a003c27a82eb06a60624021803909ea123c1ea82eb001e1514221845d04e2171c3d48273000a002c2d4817f014601740b98069120223fc0a487db11922e5441640698312010c01c84f5091e0f5417587a9000a01740b9800f0a8a110c22e827105d21914466882900d21f5a2d4c189008600e427a848f07aa0bac00785450886117413884bd081e2d3c3408273020e0a54496897505d2278c7b843d58312003c2a28043007213d4221848f0a822d34139800b07ba18942e388ff1206241c175839908ba22920c4c2cb040a010c24780390016150427a843b03120f542d480b3015e275c17585a1151a12140cf835706b2508c13586c08b53123c021818907aa0b2c01c84f5087608140078541041216845468bf10d060d5c1ac826b059605d444e4189891e) (q (ReplayFast.packedGroup 6 0x29c13f88e5052a01742a282eb169e186c262828f0672030a053c05d001e151407380a7017e110c01c8273120e001400582eb06a612f40a48b4f01da0a5447240bf80ce017401c8273120e00145a685450d6e0bac5a784bd0c26130448283931d55029e01c805d0a8a003c3a183d480bb01741754069921e00d42c086b080bb00e4139805d115a12e425b84b50e7600e413980050016003c25c814900ba22b44ff8915014e239419381330a8a12dc2fd84b32836111403484f6814f00e4139805d115a0cdc0a1405d80ce023401c8273001e00140058541040a029c9cf8607122a02cc0558b3f05d60dac24e84b9096612dc0a4890512220abc0a18357017e0a540738a65090a0a7420984f50dc20f7c361942300ba045a05fc0a700ce0814005860701660bac0a1835906ae00e41398005001e12e40a484b712220abc2598905167e069c9cf891506561a240558541090602fc27a83df1216508c90084fb105a223c135813101ba2a3c36d4143896e0dac0a1810b051d050e25b836b091604d69578564814f00e413980a7151a2012053c03904e623941918067001e043c053810503321a1448a82eb0267039c021803904e61274244848b090a12cc25b84b509ea248c48888ff1216178c0998143026a3fe48d684df233d050e80291cd09be46ea09ac2a1075a18d2099c28b218a0eb486840a7807209cc4728043001e001400580a701d209fc1418b3f02660bac25984831246473c8624133979a019c2a283d5169a0fbc24d40a788da010c01c81c71e163d3479180a704aa1c3c2aa855315de3cf47a492d100fe3d0a053cf230086098c735407f8a8a003c002873680cf00e4139800f000a002c09a807f033a050c0a48b3f02aa23940748067044222b43ac821302661dfa033c135007209cc002800b001e050c0a4807f014e067459f815511ca03a40b9836b11fe151417584b700ce22b490d8be9053e088c2fd8b491909019e01c82730286029c0b9806705d612cc48284b706d60014349800b0a5a04d4007814900fe067459f815511ca03a447f804303fa126c1eb892505021ea479e8381120107f6488857f0a8a177c2fd8591121e08bc1744155826a00e413980050016003c0a18149014e0dac47f84af00fe067459f939f0fc20a542f98915115a177c488832b0a420abc0aa857f17f20bac3df84b30d3e241430584a90b7225e409e88c882ab01fc14a8173182e029a0a1c0a700fe019c02180390cb6102c169815506aa09fc01788210a5a303411092b2826708347ad40a780fe04d40b98043007209cc2a2800f000a002c0a181e70266029c2178925088613243d485c7072207f40a48907167e240406188ff094a146c212848f07063c4479e8ddb1702083407882e70851123e03f93e5005e3d4a214c50b0c99102e03f865b00564f920fec039026607f44104155808600e4169815483fb01fc0d0c02d0cb5029e099800f026a050c01c8273014e030c016882081d7010c01c86ef05a60b5c89a40c3801e001400580eb0291029e03f8173026a003c0a1813300ce0bac0d082cf0ade1f842a0800b007213d41ef841904e6196c20583f1019a07f4061888f014e375a205c54505ba17e42c8867f140d0ba62148b1c85bb12f43098b0512090b3e2a286150bf9068601c84f50266003c09a814300fe010c139829502ea196c48588e5120e0bec35b857b0502137c7d34175953e0c7c4094133801e04d40a1807f00ce05cc01c82730a8a0014005840b074e088429c82eb15be2c645a78681052a25d41748133029222b454f83d68267088403f81350cb60b3410982dc80ff04d40078891026605cc09a800f00fe04140d0835b06b20dac1758ac9096e123a099c135001e01fc08281a106b60d641ab836b059e1fa407380670796010c01c82730a8a00140ed80510d260334175826b02ea019444984b3096e176422784f50abe19842838b1b13522f440e8851314020b8c4bc8133106d01fe1b582cf05d6224c244848b096e01fc085c2b30ac901fe0338541001600e427a83df05d612dc259836b000a1a4c139854505220d5c1ad848f00fe09ac2ec810b1149123e09a800500a214a2167c135001e486c16281a105d6041c082848b0521019e033822102e616541ae82cf07aa00e40b9806717d204d4021800f082a194c0a183a7142a0a5456f838512ea2822033c13502e6003c16783d500ce22445318414859f05cc01c8545001e1d0c6b3841480cf123c0b98917008600e4139862504fe1ae42d4841505d6120403382ce8b5300e41398173091e1894021827f0d72245c2a2800f0e8616a432286a511e51ae647286a58ca60a52075c90701d62cfa329c545082a303488a85f88c4b245c01c82730cb622b4485876f041a37746e884e11bc5123e0b98917026a00e41398545001e0014005836527ba1fa420a93e1088a0f54312865b167e22b4485848f0c8a1b0410688148c4b15140b98917001e0d9420a93e1088a0f5409a87e9008600e4139827f0f5a4e7c47282cf91e616a4322418b829223fc01b87da82ab18941aa413582aa4f742a2819d01f601cc3008135000a0bac25f84c317060e4c7fc85551f75055609a818b02aa0bac7d58005097e130c1c986b8831705cc11085950ca60baa0aac18b026a010c01c88170ffe0d54312884b00860b3c01c89cf06aa) (ReplayFast.packedGroup 6 0x1a3401a85df00ba15fc033803904e6103c2c880a3122e243c3ed890b085a0ba417a88ff09762412061c03904e600d405f89150be224449cf89070946019c02e867f001e002c061828f020e03ec05980ab0b22268c2b040fb806a177c02e857f00ce00e4139800b0b32164c48180ad121e268c21088770d2e0ab2061c00f001600e41398005167e00d405f89150be22444346939f120e177c02e857f00ce0234021829b056a0ac40a480c31192030419488ad01df16642c98903121e108458e40c18a36069c0c886e10dba1b0c38f825f0ee902fe01a85df00ba15fc033808d008600e41398545001e001400586690d1201fc456821b014e24442fc8607167e069c290832d17f21efc3e191f90d3e1b9414e80e7051e0a6c15a82b10e3e052446482610ca1029e01a85f30a8a003c1c7806700ba0ea401c827309ea242c0d98075005e430a03fc669006a177c02e857f00ce00e41398541040a0cac2d0840f122e0bac485851317f21efc34f8615007209cc17580350bbe15140078005001624442fc84b908b2052201ac05d00ce010c01c82730a8a003c2a080350bda245403f88ad0b420cac175840f0146127448b87db121606b411680a711ca181c9fc89070e860a6c30d82b11f6a24442d381fd1191029e01c8273006a17b448a805d0a8201fc2d08067081e245c4858513115a0bac24e832b0b3a15fc02180a7050209e40e08bf910ee1efc2ac869f0c1a2442053c03904e600d42f6891500ba150403f85a100ce103c48b890b0a2622b405187db045a15fc046800f093e0f542f187bd122101fe01a833d00fe039c0cf407f807209cc01a80670152240c05087db084602340078005001601fc50693f917c6052430d8877122208dc4e9407f807209cc01a80670152240c05085ed122a01742bf808d001e002c4728a4705d64e6447f807f120e19dc9b381a480ff00e413980350bda2454193800f000a002c07d8133029100d601c8273006a24545d6803904e600d448a800f0016001459f805d00ce010c45680b30156103c2c88365122e4f54341890f093a242c472835906b608bc28a80690c7603a43e284b9100901a601c827311ca22b4194805d0afe019c0468043001e001400581910dc21b8c3618703042e09e40e088771346076c40f8148806b003c005803904e6001459f805d0afe019c04685410cd21484196806900fe239414a80e7053a1b8c37287030f8619d401a88ad01661674207891705d6242c31089131356223c1148217014e241c08384c50b4d029e02e806705d600e4139840f122e242c208848502e500d6007800b007209cc0028b3f00ce0234034807f11ca0a54073829d0dc21b0c372832d0d12069c02e8337142a086414892af01fa0d8430d82b110ee052448888c909621e3c152927d006a223c41687db00f607e203fc03904e6179c2f1890705fa2442034c00f001600e41398005167e0cb4290805d0afe019c0468bf90f861b9414e80e7052a03bc472405d80ce00e4139800f0016017448380a70182240c0348681122a01fc05f80b311ca04342f38fa10b024d84487407f807209cc0348681122a0174483807f0b4e179c30d93f911c901fe0bd806900721a0406082731206019c02182230332097480991e3212244e42aa90850aa646a436791df00fe04e426f91d484bb24544ed85810f72243a111c06900721a0413980c11206029c7d0819f067a276a034c5df007209cc060890300ba019c0468545001e0014005810f122a18042fc80bf0672045c07c8149044640fc7c987b90fb601a443b4223807209cc03380c1021e245402e89071206145c04688ad13b60cac5fc87c102631d340d28adf11fd043e01c800b0d0a27fc8fd40c180ba030421c803904e6017448380c111ca1a0448a85e70262043c175803904e62394053805d0086151400784c5097a042422182fb1f4e3e5427a897a826300e418c83270d0a2452087c03904e60304488810f100a017448388e50bca0a8c25180670086003c098810d0152028c45687db035a088c11681fd05d6232411ac4bf13f5088e8149091041e40f20fec68d04ca09749284131807209cc02e8907018223942f282a307f6029c02182fb1e6e115c7a58fa11f4e26c410786f50df222b43be87410a9e08d42c482550fb609741b9410f807209cc02e890711ca179425180a70086003c087810905f63cdc22b8f4b1f423e9c4d886f90aa61d044c7841c8183029c01c827300ba241c0338043001e001400581310152028c19c8117115a1f6c34280f9045a24540a486890656030414892af0c360ac443b804f1222169c46480350712097466140c1807209cc02e8907000a002c0078131022e03e40a484a500ce02a445683390d0a2454195851901461f6c11680a7011a15142ef8b4f15be23fc215803701821abc1a891f90eba19cc23d842f099a13d44854131807201742a2800f026205545a7861b249d05ce017807482ab003c97e8294826300e4139805d120e003c0058005167e146c0538067011a0c641ab835906760cdc0c888ad01561b7437287c302620a5408389a305d6130c0a1c4c50ac904c648a8689120e146c0d380390a8a177c5a78bf90b06243c2ac863110ee09b4330822b11922ce4a094117852a15145e683390bf2186c14740bf801602cc19b84e4814f039c01c82730086)))) (q (q (ReplayFast.packedGroup 6 0x3da075c545001e13049cc84b50ac24fe42c985f8814f0174033807f0436003c17580a705220a3c2458615020e130c2b240a780ba03bc01a8043014e12dc30a84c5142a0e1432d40a780ba00d401c85610aca164c07e407f80ba00d403380390016043c05382430f72059c1ab8359066e02b4175807f01d6159407ec3bb06d62874414882081d70174077803500ce010c0078231134600c408280c50cb605dc13f81751056200c47c885109660bcc097879b11d9029e01c803500ba03ac07780a7046208040ea40a7814e1582075c05d0ebe49542b0405d806a019c2a0805d01d6167c166810f169503ae01a80670072067c07580fd09ea22f43228117169a208207ec035007203bc0ea8039006a273c00282eb076a1e2a075c03501de019c01c8131006a067c07580fd00ba03bc01c8545059a160c107835d09ea063c56f82eb169e12ec3408864831f063c01c803503221e2a0c7c035008600e40c74191806a00e41d38821005a196c0028393074e00e400782eb0826149c25f82710322041c4d088e2833f00e42a2800f034200d401c80fd000a0bac4928a1d0f520e443e9819f115e0e0c458419f806a019c20782cd05d603bc02180390a8a003c2c1820f033e110c5f884850d02196c14a827f11f9067e033840f124a0bac01c85450876117425e827103222d3c34088e281fb0174077803500ce00e400288bf033e03f40d282eb124a103c50e87a9059a246c4958391041e1f4c1c0894b08ba09c40c888dc834b00e407e8545001e068648b8bcf0e8503f60cf805d117e03bc01a80670072045c4108b4d0822245c16680fd12c5067e02e803500ce15042cf893d059a043c4b84191806a010c01c8ab3031f30ec7d5417b878221b40a4c54d0fa504ce18781fe826310440ea405d80ba02fa092cbe30ac902fe01c803501de1eb40ea405d81de00d402e865b05d600e424481d480bb019c175805d006a00e42a2800f01ce1734092811710422d349f083bb122e1eb42b2844509721a9c05180be824b03bc021827f01ce00d4033800b016611f45e6819f059a0ce41444117805e03be01a804327ca0b4c1aa40bf80ce017400580b3015602fc01a803905d612d400286930fa612e400780ef020a3bac32d40fd841e1912077c06700ba002c05980ab017e00d401c82eb096a03bc127829514ca208407e840f0b5503f601783d481df0bac01a8039181a122c0d08820817f00e42a280bf0b222d3c34040bf85d600d42a2800f0bf202fc1a981070cb6030e14a8174817f15142fc82eb006a019c01c800f27921044410882902aa0a541ac8107098601a64d1856480bb01a401a855900721514007800505d612f425b84c5098201741c98443074e01543e980eb09ea20840618473017e196a061c03500720e9c410804312a6257c48c8627075a2c5465640bf8c36003c17584b7098a02d630a812480d301a4053c2eb00ff00d401c8545001e12f425b84c50c2a1a043d68443020e208414a882880d3156401a80670072003c00580690166103c20885910f7a208417584b7098a20a40838615052901a60338035007200142a082eb097a1314260805507261f4c02e85a101462c8c2aa8abc80bb12dc01c800f0b6617b201ac067007209cc2a2800f0016017401a807f014e19fc05f82eb00d2243c2c880b3179a122c2d9809e80d300e413980350a8a01fc02e8067017e0bac5fd8905093a239445683230bbe0234021800f000a002c2a085a3045e167c2078917121611141ea827f038221dc05a87db0146092c59f8515032201a4370861b05721a7c48884a9119102d601c827300fe2394021805d00ce02fc2a085a30b3e103c2a28035014e0bac5fd800f122e11141ea827f12161a3c482867f0bbe002c05a81ad085a506417a848b120d02fe01c80c3006a0174053854500fe19fc05f809f001e16cc17540c3807209cc02e80a70b32240c05f89070a2e00d42a2807f0cfe027c472857f00ce0234007800500162cfc19280f3032204c437140bf807209cc02e80a70b32240c2c9890f08421a3c01a807f11ca177c2bf8067011a003c002800b0bde244415180bf167e069c28f832506d623fc29a84ad0f2a1e7c3a486dd0d46101c0c783cb099e1e4205fc03904e600d405385ef122201742cc89030b26243c210867f0bbe15fc00780050016030c3b88b1d0291029e03f854507de00d203fc0350bbe01742bf8067011a00e4139800f000a002c05f8347014e2444077939f0c0e245459f807f0a4222b45fc821b0f7e1f0c372829d01ce0a3c15a8ac7029103be05f803500ba00e413985450c0617e40778be90b2222b4117890e81df00d402e85450c0617e433f80bf00ce00e4139800b01de045c14780b30566164c43b8239121d03be01c8273120600d402e85450c0617e448384a3017e177c2bf8067011a003c07380fd11fe03bc06180fb94de041a077c541115a167c115855b10ed030e02e8067007209cc2c980a1121e08ec3ed40bf806a177c02e857f007209cc0078005001602fc48a939f0be2241c48880c30c5e2f340a4828d01de0abc0d58bcd01ce1a34251803500ba19fc2ef857f00ce023401c8273115a0bac07d89031482145c13a82ed01fa23fc50e84bb09ea1e24482890b07aa10c4322847b04164bac3b140fd8a2e0e640d2876108fd03ee0d58bcd01ce) (ReplayFast.packedGroup 6 0x17ec1b68418807f010c0028693006a00e42a38545001e002c3f093c3052a15bc2f980e90566056c0a885df03b600c41758c0d0bea127425c8483242e0144a1292a50baa1aec43e802f0a12232c01f88df119a10941578732808700d400780050016010c2b780e9151a025c15981db051e05fc34a8130812f010c04b82948087001405f8215017e010c01a80390a8a003c002800b0b0a156417585fb097216444e5817f0d2a3b2c098c35726e904be14986fd1742228a05fc2fd017e500a021c0bf05d612dc0219402822f2a9440140eb969203ac663406f82e209d2021c2eb097212dc05f8043040a00e4002817f0abe04bc0378343012b1644340406f86ae0bac25c869500620cd413582eb096612e425b849d011a00d409680390a8a003c002800b0bb205e43308153089e045c21784eb012a05dc08a811b02921afc03786dd13da23f2097c2eb0972001402a80bf03ae1a540bf8031096612dc24e808d006a00e4007800b0d0609d4176812f06060c241838153089e045c21784eb012a292c0988177901e0b8c0e94131806a04b408a8149250201bc415412f817e0bac25c800500aa075c13a80390d061a540bf8031096612dc24e8043040a02343498035025a003c005924502a214cc1868315022e10bc27580950f9204bc08a814900de23e446388ed026223ea0a4c00f000a002c433884f10b621a4098c0df0f2504be002805100aa151c007800b100a2024401880f007e0a4c1c0825121f5045e01c849b169a13c205fc035001e0014005836101f602fc17584b9021f05fc34a937481fb13c492240bf8c360d6401c8545017e17ec4e5855e817f186c54680bf1032200c07d880506b200e42a28683103a0bac2f184b3101e159415c88010bb209442e19178817f186c05f856481d72d2458f8c84817f2a3407d861b06c20d6402180390a8a0ae42af89cb05d617ec24e84b30bb2198405f80eb169203bc06181111e9e0be44a140ef95562f843bb40eb86c200e430d85450bb2198407d829b11f2239446388fd11da23ec17785c30c4614140c240c3807224cc06188c711c6238413f82810c463e9a061c25101be23b205fc0bf01862394464890501be2d6a061c0bf27ca00e456082d51e9a044475a40bf9e76331c0888ea2808700e42a280c3115e010c05f8a8d0ffa03ac455865701de0d6430d82b901f623042af88a9115a272c12888c50bf6209a077c03903b60d6c1b1824b05ca1f5445680371582331a075c2950ade17cc9db856481d303ec197828e817f030c457808d006a04b40028031151a05fc3fe884b095e01bc05f88aa80df0c94074806f14fd010e01780428187010c01780a5008603ac546805d164600b4642405d847e1cec30d81da80870174075804300ba019c061840f169a02945468ccb04622c8a061c4c927ca0fec01c84f11ace42a48698ac52191019e0548035001e03bc922405d808600e4457805d018622ac54687fd00ce0bac2088c0d096e1a0446088c50bc63acc7a5811119a1019e79f8ccb01d200dc42580a30fa90176546804327ca00e4002817f0d2a1ff4175884b0d2601748548f3f21a640746be80e903da4d9202ec4b3007200145a68481012a13c43da88bd0ef642ea021c039000a01740338b4d05d610442408c0d076a010c9f084b709723b0c278829502fe1a5407788ab1096025446087fd118a03a42f187b51ef9019e02e8067000a03ac4568a8d00aa014434a824b13722d8c44440fb807203ea075c005014a01441e6805280bb030c01c82eb097203ac02e8b4d0902010c27880ef115e1ff44558b49007600dc43787d50496076c07dc35906c20b92077c039015229b202ec2eb096612e425b854500b903ae17584b70186019c01c85450bf62fa4456836d1d95030e01c80c3065e0b94068c361051d019e1638067018702fc2b782950be62a3401c939f05d61274259848301861cec14a85df115e23043fe87d5055e10ac01b87328187023401a812d0072003c00580a50146034445788c5109622dc922815100ca01f44f684f111621ed436f83cb084a140c3a283ec817f0a542f98a8d0bbe00e49cf808d006a04b4002817f00aa297c2fa88c10ffa231442584ab055e27b44fe860c80cf2a3403382ea814f410c2aa913e80cf0b1c021807f096e12cc033873b1155019e03380a501461ff4074884a80ff00e47b28f5305aa3e22033c545000a014402ec1650e7622a42ec8508808700d401c800f000a2d341758481181a13c425c8295248a02a4051817f115e1ff445587d5006e2d2201ac039000a010c033803501de017403f80a501d6196c13f80c3017e00bc41082eb181a12e414a80510fb2239c4018037014d030e077803501d6196c02e806700fe02a401c854506d600bc41082eb08222b7c2618b4f018503ae02e806700fe02a400780eb06d603ea075c0ef006a00e453281d4814f00d40218039162a4e8c64e407f85d6029c02e806700fe086c0778035008600e400780eb074a208407b85930ab203f4957810f0312094413f93b50cb608d4084410f807200d443680050d26052207ec5450bf217ec2458a5e81ef00e42a0859b0abe185434140eb807215142a084c10ab60f1c25a859b0c86027a053c0350072029c30d856502f60baa053c07f014e11f4175805d00ce086c00780eb0aca12dc30a84c50522)) (q (ReplayFast.packedGroup 6 0x1adc2538149025223fa0a4c1ad094e109c28186890a321a8c3e185450c020e9c007844908861adc09488e70bce174c0a482d504fe3d7a094c5190d121c9439884270a8a18041c0812912ea062a094c12900620eca0c5c02b1ef90616033803f021e00dc47489310bce05fe38a82ea82d300dc04b82bf00ce05a4990895082d3043c01b8097057e05a40bdd32111d905a6098803f021e00dc04b82bf0bce1c5409341498bce0c6a098c0670a8a00fc0878601006e025c15f89a311de257c48382db0fca24642158929000a0e4400584a70a060e0409884f3113504c634481ad007201ac11982f11b5235ec6d5866d04f5043e01b8067007e1514060c2950b9617e204bc5650b9600da033c03700ce01be0a182ea80cf00dc01f80390a8a0afc1b284c500ce0a3c04f40678072151419d85fd012a157a01bc03f006e01bc03383350261019e03780e90a8a00fc300803700ce025c12581db01820e9c175810f16ee105455d817502ee0f0c4ba8a44821f01bc0748545007e180401b8067012e092c0ed80c1074e00140bf817502ee02964ba8a0e80df00dc03380970496076c060803f000a0bac0a48169052a0294037817f02ee043c333417782d20a540ba8005097a18641c9827102ed01be12581a31576087403741698a8a20f2052c3570292025c175803700ce092c0ed80c1007e0e9c01a80390a8a0a54052829f0abe131c1a18197082a503c1e1866515ae11a2052c29506ae052404b82eb006e019c060803f074e00142ac84bd0c320e4c1368169014a286c0ba817785fe2c14594894511da179c4a84169806a15041a1859d032e10620a4c09705d600dc033824b03b6030401f83a7006a00e4007800500162fa45df815b02a24db41c8813106ae0cec1678175012a1a042af810f097a1864a12826d160a21f417f894511da1744594413180721514147809f02621a0a04bc03700ce00fc002805103b650042b78131006e019c002805103b60d6c01c836305ca15bc126822713e20174060803f0d06025c26b8148812f0014028800f0016025c07580bf0316001402880eb061609441778169135a07749f29101221246d47a741699242246448d85830ed9025e18588ab11ce200c47288fd0fb223dc21582a7063a0bbc2c18b86806f019c01f80390a8a00141ac861b056603ec15c85fd0d0625d42d2860f012e01440a4803701d633cc69888e505aa338201bc0bf02d2239c40180370fb105a6185816910261f1c40c8805045a05da0b4c5450bfa05a401b822d1232247447f817785de48da0b4c7e50fbe03b47b84149800a014446388cb10021f5c01b80ea812f019c01f861b056600e41ac80fb0a8a17f4341897505720da40ec80cf01461e8c0ba8e7f1ee23e9c79b8263012d043e01a8039001e0014005817f081e1ca2060c1490a8a00fc0338169056617f415c80c1001e111c01a84eb08860e9c20a82eb08ba043c0758b50821f03ec1b08035001e0014005810e82d30524007803f0a8a111c01a84eb00ce0e9c00294010abe1054209817f0b2217e414a817512ea3cdc2a78f9a829300fc0a440c1807e0524060411ba7223e0a060c06700620174007803f0a8a110c01c94010abe0d641b082b301f6272c2fe82eb12ea116c22e87a313520a4c060811112de3a7a060cf7d0aa23e8a033c067007e05242b2409785aa2322033c06701d2025c01a800f018249140cb8b2f051d030601f809700ce0a5401c854509e20bac2078615169d019e01f809700ce028c0ba81e7014a02340028055074e00d409680390aca04c408d8117029200ec35b8a910af6174415084a5171a3e1c7af8f711f4e3cdc237827d05aa073c43c886f108a0ebc103923901824aa4266844d162100ee4408813007624620a4c545001e0e3a08dc175191a321408d8a9082631514300861506c9046e6428c87006a04b40758c9710ea22ac477885108ee0aac10593950c65019e04b800500aa00fc1fd80390a8a002c59185650ac6046c0558175040a2fa403385951912321c64c86010992324c16a862b192d046e01a80390a8a065c4e58130812f001402a8097164600fc08d8565029205d4642802718a505262a285eb02630bac300861901d609c45a8411b8ac600fc1d38545052a0bac20c85911079025e01f83a70072150450b80cf24060d6c2b782eb083216741678682807f195c1e6803e808715d42bb403f85d6025c25984b7007e010c0028693006a00e42a2800f001604c4a00803100a20a7c2af84fd012a046c5bb81a306320d5c13585d90cc205a45ea81491352022a0b4c4e70a8a176401a800f0282509403e8445093621f41cb8169050a037c4df88b712a2253440788ed159608a42f1805681bf250c14988b701be22a20b4c52f01de0a4c47388e9022a1094364411b8072025c25b81312802157c04a80050086014427e806503ae0a7c01884b3007e1a4c2a2800f00de05ec1ab826b0bb2198408d93c7284a111417f82f7160a00ac755411b896612dc24e8035025a00e4007800b02a6113c0a48a4b02ee05a408a811a82f700d401c800f000a002c13a83c9060e054c0458149a42e12049b6406f806a003c0058151068601ba098c043000a1a4c01a800f00160d641b4836101f6068c0ad815102f2076406782f90352022205fc8af0ffa00dc3ea4097896e00fc0218545090e) (q (ReplayFast.packedGroup 6 0x28c02a81d905d600dc0518b57000a012c02a809b00ba093c073803500721514007829f024a06540c989cb04ea105455d81711b2205240848d8d096604cc22785d90a5e197c0b4816b85c602dc46841698dda37341068eb0829315149e185f917c5049602e8037000a012c0518055053e0bac5ab80350a8a003c005850f020a1a4c259848b090a4abc8fe835702a209ac2ec817900f621f40988121805e1422051c05d0136012c01b800f2406028c0828565017f0acca00405d85d6012c01b80e70072151400281210d2612e4259848500a2049402e9401057a0d8407d85d90cc20be4098866b016e02fc04b894303a104c646888c91152222c0ee89be824b012c2b241218136012c01b80350a8a003c1d380dd0bba143c08484190b2217e409240dd85d6012c09080368137012c2af40678f0e056a02bc35b06c60b92025c2eb06d600dc0738035025a00e42a2800f000a002c26184bb143a4e642ee850f032a037404d82b3255e012c2ef85f90616272c02b895b10322534098936d029e0504043926d02d2210461e8c0b11bd015e01a803706d6130c2ee809b14061054073850f001e4e641598195255e177c01c85450bf2272c06e805700ce053c1e384bb0986076c4f8814909ae203c2278a0a80af48a425d84c3006a002c2a0813f02820f7c30281691296241445b880f112e08bc18e82f100ad05a61e38149943a12ec26180390a8a076c1e0836309ae176433089bf05c6037c0e84131a452256c4a6896d12ca1fac21682f4813700dc00793990976026c1588129826609aa079c03906060b9204dc36b001e00dc9cc803509861774287819501ba00e42a2809b01f647f42fc89cb0ac1037601c854517d2486c2fc8290813712ec2a285d9006e00d41b584c30a1e065400793990bba00e42b089cb0bf24fe41b08661007e02dc04d8095009a0c8444040b785c628042df894c812b15142fc85d9012e026c02680950bc222e204dc5450bf2176448385a7100a24cc78240979d82441c131903a812b0254859820d1c71025601c82d50376425a026c03922f2479416a913c807f235446488d11152293447188e105c60c74282809a806f00fc14a8545006e0dac56f85f906760a3c01c8b4f0b2227da01fc03706d6151401f8adf0bf900fe01b836b007201340e5803f05d613044ba80950ac100fe01b8adf009a00fc01b836b012e0bac50e8129078e02da04bc09705d60f1c01b4097809a23e401f803706d600d40968039012e200c17584bb143a23b405b831f0bda23f407988e5026223cc9b6814124da20ac06e82f302d504c6313843123b103ce01a80390a8a053c09f8985145902de7a58f37039e325a04bca6f006d0136175803706d602dc43a855d01e625d404b88fd007e23e4261804d10060c7c0d180a301521f64455822d0ab623dc2c1842d163903ce01c8365009a1a0a05bc03f006e0dac01c80b70bda0bac0798097143a04a63d6810f8d661ada079c9750bce157444340b7807e00dc1b5803915be0bac261831f012e25d42f28683009a221204bca09006d01361ac835b009900fe01b836b0072151401f895f06ca2b7c2fe809f012a0d641ad91ef110201361e381da807f00dc1b58669007e2b7c4ba403f806e0dac0268881007e15143348601012e29bc035409792a600d401c800f001605644c289a511aa0c14184889b12ba06dc3109098809b00fc01b836b0cd2019c2ae897500d6130c0268dc880d7254c2a286690c0223bc01c806b120e189c8be90f904fe3e9a035c9530a261514334860111de0c9c01a812d007204fc0ba8a6d10ba3d7c7a5818d1172083c5344067806a00e4007800b02b2269407d836303b60f1c175403f8a8a00dc1b586690c0223bc56f82eb12ea130c25d8813128a00fc41d80dd1da22aac759403f8a8a19a4300803502960504483817510ba3d7c5438f70806f00d40968005007e00dc0338097057e268c0878129026226ec0a4839101e624643f2895f1252226c213868900d6053c0a5885d10762a043b4849d05d501ae15f89a30fca24a40358689084e06b4005854107be254c1f38513016e0b6a079c9bb0a8a180415f89a3074e003c0b488fd126224843f688a7084a128403580f3088e1e82079c035025a053c0a5886b1086146c0798b270ed105a64dd85450c020afc4d183a7006a05ec2f38169029615e45028d8282d31514007844702d105ee28c8689000a0e4401a812d0016150447387d911d222342508425035a01ac3b4882b02f6052c05b83df07cd052604b8037057e05220b4c6b70bce1acc5084131806e025c15f81310293049c0878037012e0afc4d18067007e00e42a2800f093a13141a984bf12ea4db44fd871512321f944af895b128a23544a9842b035a1a2425484fb0a264df2098c129006e025c15f89a3007e0e9c01a8005001615044db9231027e052c60e80ab07be1052094c037012e0afc4d18035000a002c098812909e648c2098c10f006e025c15f89a300ce00fc01c8545001e0014175849d098a0d4c25f897526da0e4c4fd871512a6176448c87e512be241c4a28b6508561d6a094c0670a8a00fc0878601006e025c15f89a3074e003c0028391026205a422484430d6e06140a481290fba1f641c085e70315052635b88fd124217441c0914b04fe3df2094c5450c020e9c00784490886) (ReplayFast.packedGroup 6 0x132402e85f5000e0dac17585d504e205ac03f80a5089e052c075848b090a13c41ee8605012e0cdc09a409784e204c406f809681d71514025805d0bea175413884c9000a0dac175816b00fe029422780370072002c2a082950ade15942418a5f017e13c4059805107ba01f406640a584ee00dc236803500723b047588f071d9e491c0138ef50aca37342428a5f0e8d01fe02e85f5009615142ea827102d60014003807f0dae3a7203fc04b00ba17d41b582eb00fe003c08285450baa0014003827102d600dc01a803900161504227814b01a202942b2848309e20bfc1ee80970c0a037c11f833f043a4b0c05640a584e200dc01c800b175a013405980a501863dbc0128e388187030c138828105aa025c46340c381d64f9203fc00f020a15142ea827102d61274002800709ce00dc01a80390a8217ec1a4862d00fe027c06880c301df4f9487b80eb85aa42ca068c9331009030e02687130502030c40140a5807245ec7d28185212d027e2a285fb0baa09c401c809f01de23e447d88e511fa231c2df86231e0d027e2a285d500724f947588ea31d6a0b544bc407f84e2132401a82c70296113c03f8065013e03bc5ad8ea2813f00dc47588fb11fa239c41583010a1a147420f814680ff01fc390855500563a9203fce751cd239b46a18af71ce1017601b80350a8a48cc287805d00fe05d42fe80a50a8a17f401a8039001e002c2e48151013e0d5c0bc407f806a1514007800b01a10176025805d006a143c2a2800f001601fc07482950ade05442fc81710676171c0858274810709c401b923310e62bcc284407f8096017401a850f006e48cc2a2800f001605d42fe807f02a203ec2e4897505d63e1c73f8f711e6e12ec13193d9276901fe2a285fd02ea012c02e80350a1e00dc9198039029605c404185c7013e0d6413585d7016e01fc45040b7806e06249da8ae916be403c5ad40b1806e48cc05840838a8a17f40ba80350a1e00dc919804b007225d41758f871ebe3e9c7b884bb05aa24dc47f8399120d017601a850f0072151400785d5088609c402e808302ea17f407580b712ea13c47ca8b291f462fcc57388d0816f00d40a58271006e00e4007800b0a821cd45d683dd17e602cc03e82ff012227bc57440838a8a1754138800f088600dc01a80390016150407482950ade05442fc8171067613c413a83dd17e6020c03e80ad2436024409880b713de382a02ec0350a1e1514007800b00ba0346074829502a217e40bc833b01a1017601a850f007215140ba85fd01d605e40a5835706220172075c5450bfa09c401a800f0016054454c85c912e9017602e868312e9032e01b803501964d5c3a34073806e151400784b30b81017601c8fa71ebe3dc479b8d5905aa07b4447404b829204cc17580390d0615140ca8bfb0096069c147404b8072199401c800b006e15040a48133001e063c01a80eb02b20174175868300e605440c881950326012c09e84f107ba4e742dc80e70cc60dfc2ef849d000a0d8c5fa83f9147e00c409787b0832b01740a4813305d600e43418545033e122c42681290329067e02e8149026600e4005800f031e00d407581510d0a00dc0d18a41033e069e1b08664833f00e42a28275061e06520c8c54509720d2c2fe40eb80724a92039c0390292063c01a800f001601cc952815880e703ac01c807309e103ae02e814902660bac01c8683027a197a039c05d029204cc17580390d06064401a854501d60d84187807303260a3c5fd81958bb2197a039c0eb061e0d8c01c8037273a052409986850a5a00d402e82eb0d0606440a085df093a063c2a281a3043a039c24585fd00e6197c2dc85d90b8e149c2b280bf006204bc75c910b21f62864817412f825e0a4c4198609174104f62a2800f143a120c1a9845d098d04ce01b8541027a065417584b9006a01740cf81a7096a04cc0c987850b42199a099c037124615142fd8035001e506c2228141026606ac01b83a50a8a17ec2ec844f01de048446341338aca04cc227867a826704cc0f541ab826609ac15c8564827b067c02e8975034e151417581ab027a06b42ec406b80d6257a0d6c0390266199209ec0390cc204f418a8a98835700e4092865e834f067c00785f5034e362c08441a7833e01742fa8975006e48cc01c85450bf605240c781a71f4e3d7c7b88f8705aa241c4818399141223fa0d3c19f00ba17d44ba8037246600e433185450bf605240c782eb034e12ec0d081a5276a06ac85a902904ca43d20d5c0ef04fe45e4134904e835300dc919803927ca1adc85a90f905aa241a0d3c0372466003c17585270976117425f8109034206949da831b006e48cc5ad825104c6439448341a59f0e434413f9158834300dc91988c703123b9c8ac826320d9067e0ca814900ba068415989c9033d06862a28291051e040c2fc419f807215141b082b10bb219820c8c0390016003c0c88034832b00e4005800f006a05240c8c18f254a05420c7c03913bd06360c5857d05061d62051c037001602cc4638289048e028a0c5c8c51182178c4554185850605ee13188c6829300e41ab8664824b151425f86f081d700e433240dd806a00e4007800b066a1cd2051c36f1b95026e01b83a501d60624646405d9606012e01c865e806f0174025861b006e00d400782eb096e02d4287405da26e012e06e804b000a))))) (q (q (q (ReplayFast.packedGroup 6 0xbac25e84c10092012c05280a314360284530875f00a22c8c04a40a3809600fc024807f006a050417580a5000a12f426080370072028c02a86190c2a156413885ed089e02fe5a58f008147012c01f804905fa01fc01a814105d6002c01b8541007212f402e84f107ba001426083930c36028c0ed89f104962f1a051c4bd0982028c041c5450bb6113c04a80831d62073c74e40a5806e00e42a080a50b4218542f640a5800a12f4260861b006e286c0508a4100a2076c59180950147186413840958a8a176c2278c7c80ff00fc17e80350a1e186c03f828f02ea012401c82eb098212f402e80950d0605da04fc82f1e7901fe01a803700fe1d1c19f8035007e0bf428782eb098212f402e817680ff0d6c01a803f05fa143c0248037007200142a0807f06760cfc1758175098212f402e80950d02167c2ac924300aa02441654095800a130425e83930072184c16e8fa51eba0b547b7407f86b600d401f82fd0a1e00dc919854100fe0cdc110859b007e15642a280050c0205d42ab924300aa2c8c04d407f86b60d5c01a8049007e186c02580370a8a15042d0834300fe09ac16485ab16962b342ed85f50a1e184414a407f809200fc03f8b031c7101fe01f803500fe13ac17584c1096e143c0bb407f868600dc2a085a106b60c64264803f009600d40968039001e0014005807f1c4e385c7338e4d1caa0b5449b83fd167e24543a586e50f862fe42ef8b9d052a396c287843b00b901fe01b803f009600e40028b4b0ab2155c02a9243164631a462f8c6107fe24da024c03f24e60122035d3730ead012601f8005009215442a98e9115be0e4a024c5b9007e012c13892730092253c2e288d0809300fc2dc927300ba09c422a84530f9600fc024805d8a8a003c17e8442809300fc1758037000a130425b83a507264ed48c0403f8096012402e8339007e03a414a828f06c20acc158806b05d601fc56a816a80ff12742a285d70bbe025456a807e812b00e47678ec11d623c1c74e82d51222201443b81cf0df901fe01a8545001e113c068814102f2111404a841700fd02560028a9680ff027c01c8095004201fc6974095806e48cc7b7915722d633c42398111102501fe04f802105aa337a035c2950a8a01069e185eb0bf100fe02e8049009600dc01a8545001615040c98103246600fc14680410baa04a40b5806b00fe113c0a0813f07c2034404a809f807203ba04ac07f006e025404f82630042233c6328d0d0802345a04fc0271c1502568ab80291c7101ae020805d00920bac08183c7098d0106024805d020600fc14685df05d6127401b80e70096139c25d806b04e21aec2dc81650062010404f860910262034404881b012a1fba04fc4e7006e24fc420895b123a25cc04ac5170a1a14f2035c05d007e177c01a804905d6127401b81032466064c19c804b0a8a00142eb8501012a509c2928051164619ac0354095806e017402481032466012c2a285d70a0200e419c8035007e17e434282eb093a064c07380050a82167c04a80550106480c155892f023219ac36288cf11521f5c3508636812b00dc02e8049020648cc02585450bae140401f85df006a0bac24e819301ce0ce40968005017e2f14126803100a20334032817100d6142415388350232036c36a8ac280d700dc9da88cf11be232c157841f0e6500fe01a804905d601740818193009600dc01c85ed17c64fe43c280fb05622b542a285d7006e15042d0800f000a002c01f816b012a2b3443d88870b0e1d9a02ec049009600dc01a80390a8a003c005854100ba039c0c9810905d612cc24584890baa17b4138878502d616840358141027e0f840b7807f01a201340c580c321ee2d048f0407f8ada3ac2035c5450baa09c40b5844f02d23b0202ec049009600d401c854500ba13240a082eb00d6175c03f85fd17f6120c236816b089e3b0478387bb1d9e491c77a407f80d6012402e82eb006a05049d9804b007217b403f85f5089e027a03fc5450bae00dc9198975153212ec28080b1034203b4483895b12ba01ce46a85bf009901ae024805d05d6127401a81412766012c01c854504e207fc2dc852708ba17d49f08bfb0bda25d40358a45035200e4087827f120e25744af862322f901ae40188f911f623f4472882b022a09ba02ec04b006a00e42a2800f0016017413885d505d612ec035898502b101ae15e86ba80bb012403f833d0096151401b80350072003c17580a50bda01cc0519233088e25d409f806b00ba282425d810f0eca47fc0bd809e814b00dc01c85450bf617f434284b50b2603da03fc04b0a8a175c024807f05d6028c5fd816b089e265c0158e7c814712742a285d7006e00e400785ed00e648cc22389751532055c280805d022a256c4ae895f107623544a985bf26d501fe0248035027e012c2a285d7006e002c175807f0bf617f45fd8c0d090617ac0b58923015e01ec04b887d005e3b9203dc31100f64ab203fc035027e00dc01c8545001e17b40399233088e25d4035805d141212ec3b291ff007e098c04f405d806e48cc2a285d70a022a740d04049809600d401c8545001e002c02e815302b629b407d83070d760b942eb8335065e17ec082804905d601cc0ba8a090161012601b85410b42002c059818b0412028c0c68281059201241098b5880bb012c01b803500721514002800b0a82) (ReplayFast.packedGroup 6 0x300401387f70aaa154c7214147881a06d41c583a2828b008462c4125804204920a1c37b0ad61fdc09ec5530a9e470209ac54f1b6104ce2a7802b1f0504c62a780211a1504be1318752825300842a98d0c824f009c7254125804e00e462f411999b24d2c68741178a9e46fa087c555021d04562a791528227009c088c54f1c95043e2a791828217467c8cd934b221d040e9c48a4881f7155407bc0271c7503ce0158f72810715546d1407b8056323a03cc0d50129017600b801280af15547f8403f80ae017401f807900f6020a03cc03f00ba03cc03c8fb881e703bc386407b81de01ea041c0830f1a00ac3db40ef98020edc02540ed8c2216b407685ad00924e3424985970c6103b62498b4e800b001441240eb800a492a074c00517ed039e002912281bf00145f240dd800a15ca068c0051655033e00281ae819700140ef40c3800a30e2060c005186d02fe00291f6817300142dd40b7800a47ca05ac005275502ce00292d48163001491f40af800a3082052c0052529028e00292d881430014948409b800a483204ac0050d39004e002801280ff329c7d7403f807e015e0378fa8807f00fc02e8021195630040179004807f015c02e809500fe00ec04d803f004200bc7f08e831942098c99892a10e1e1124577923c807f3fbc803828108e2008465692a1089200fc744409b98020edc8948021193e31b413193310e1e2bbc5e093d0812f4a8442c87a480ff025402b805d00fe026c041408f89ee023a03fcc01012e01fa04dc09b005e3ffa04dc45f254200840178ca0812f300404b80211949025e1db845f0ff619043d4838c812b01740108c9b18021c3203cc54b1f6d015e02e805700f6300403c40918aa62e92041c553005e400a03fc553004232a203ec54f201501ee2a78baa80f3153c61940579f76015c01d407380562c1a037c54f1f8d01a66b383a680af015c7d5405d8dfe15546534057808a3eda025c00506ee16b43088aaf017215941ac82b3057217ec2c68639068a1a1201fc26324c100ee0258fc3007e300401d403f807e3fca025cca31f8501260029288808700142a4403f8aaa3eca01dc02f1ff900e6002814c806f163c0284035897e12ec028400f8b6e0fe41fb845f08b60d94592400b8c2a0f1c2af4005807601240268057006e010c919803f007600d401c8545001e001400585410b9617f402e80690bd60bac3418353097e130c092804b06ae0cd406e89fb07262cdc0a883dd0a1205e4302807d031221f404882810af901a602180570076172c4ba82eb0097010c2a280570076172c2fe804b097e130c09289fb02d602c40d090f504fe45e202ec0430a8a015c01d85cb0bfa00fc0258039001e001490d8113024e4c841d885d7098605ac5d68143072625d41a781a90342138c8bc4057808600ec2a2805701820124026803a80af00ec15a804906760a3c026c11f05d5012601d8a6f0076096c1754043951a00ea01fc03b151a00ec537803b226e00fc01d8037006a1514007800b008617f42fc82b506760a3c0c992c125d205440a282eb02e2047c0654043806e00d400580490086065c059404380920cdc19f8042809300ec0248043056a4fe40aa404392ea010a024c0390d05010e0258035258a010c01f803b0a8a0124483895b00ae4c942ea89450b7a013202bc95b0a8a175c0394049806a4b140bf803a808700dc919894112ba247c47d805712e500fe024803f0085015e1cc85e50349012607d803b006e002c05789a300dd010e02b80370662059c272403f807e015c07d803b009600dc01a80390a8a00140058541008603a42fe80490b4225d41988adb05ca175c183830500ba053c05083e105d6482425f8c2d02d615e46df405d806e00fc07d803b001601a40564049806e00d401c85ed0b9229b43a34043807e03ec01b803b006a15140c992c1142a4ba42fc89a30b26158a01fd1370077012c01b8035000a00fc30d804900f600ec2ac805703b6157410080790d2a26e417584b7097a18645c286150bba017451c83f923fa010c3838b3723b501e601f82fd007600fc2ae8079006e00fc01d85590a8201ec1a7859f009200d419a8333065e2d2c287817505d618647cf407980f6015c002803f0c3600ec0ed8051019a00dc2ac8541069e00d401c800b05ca0f24183808b00fe053c1f0927300f101fe01b85410b3e00d4007800b0a1e054c07484d502ea2d2c7a380271bbd015e01c8056807701ec024803f009600dc005807f05d612dc25e8095010602cc30a803a810702540028055006a00e41988a6d01e6052c0414095800a015401a8039027e053c4c280828077003c01f82eb096e01ec30d91fd021212f402e800500fe015401b83a516ee05d404d8b230076045c06786b704822a4426b8a9c80ff2b7c01f407b809200fc03f809505d6003c01a800b02b6056401b80390a8a00142a084c1096e12f40288055088e0e4c03d86190c2a15642f6859b0ebe025c05f409585d6003c01a800b00fe056c0ac8049007e012c2a284b7088e025430d86bb000a130425e8393006e0e9425b80390a8a176c30a85ed052a1dcc05185090cd6062405b83ad07ea4522051c295000a0e4c01b83a511a2200459b93b502da2c1204ac00f096e00d4005815b0c3602d203fc03f0c360bf403f82eb012a060c5d84095806a01fc0a08005007e)) (q (ReplayFast.packedGroup 6 0x3c02b804b007e035c02d80b50e320e1c0158afa816b003c02581610056153c345404b801e012c06a80b508d6154c010802b191a3e14072c45f254102d606a802b02ad012e007804b00b60394085846b0022154c8dc80b5236e04940a1410b81ca154c38c8387233a1cb42a98387233a0084085886319f50396072846b0042153c0a48d0a81cb0584008802101ca02d42a9918716f63402072c1912216366c95c405b801e016c015802f022e2cec23580e4822f153459040e5a2a203547b2405b805e016c00780e508d62e8a072c161028d016e017800f0096016c01580e508d604949a440e5802202d40b08b0721f6451c26e820f004244fc8a281ef0bee0fec10092331a06124c645405b805600bc007805b08d6012c87e9259008a0524072405b801e058402590fb008a4512025c02f001e015c0c6846b031d01260178114801f012402584ed06fa003c02f805b030a01747de8117005e4d3c00f8646822f025406f411180563dd2025c05b005e008400780490a9e154c02f805d1a164c143ce8baf02220edc0258499096e202a088c02b1929039e0158f9081cb0084676405b80b6155401780e5009200840078cd719ee00ac64589af0256124c0a540e580ae01a60108cf880b700bc034800f00ae016c2aa854f1b4e039c8c1405b820607b42aa8111022e098c072805b0386071c0df8ad904a5039637986f90dd21d0407281be822f07b4032913f1bde08048a383fb041e4c64995898282233b4c6f782011db219c41fd85711dad03960e2825280d3015c01780310aaa0512024c02f00d201244188057030a00fc0ca80e5022e04a4a04802b0042323467384910231039602b803f00d206141bb800f0f4a4a8405b83e30892117c2848111033e07b407286a900e1067e2a98db2832b4dbc950845f0551063e2a791b08223154c7724049805e015c01f800f009201a40888143004234243ce8d1c828700846848d1f19d63374077934b1a4104461bb8c010f4a02dc88e83e31b5e07b48a88a890df61aac4034069805e04440a185b719fa1234034818d0aaa008466b814b8e7a340a0a1c069009215549a9411180d215549764069831a01240078555021e37bc10083bf01ce0fec034910f233636940f6820f26320fac8cc404980ae00fc08880490a9e00bc0a48021270a342a088c0490222015c01f802f001e015c0a180dd0f3a09220a1c0570286092460080210295050e02b81430a9e46c460080ef031e4d2c8e8414380ae0dfc0108142809300bc02440918a9e15548d14049831a044402b803f001e02440c880490aaa154c8c38def266501262b3854f0b5e01242aa91828323153c2aa918317260d9c5b591a28123063402b803f01222dec0108e80831f008468a418d80ae062e2a787f4822300bc0888057001e00fc0c5818f031a03749c28ba2831b06340c8802119ce311c00c8da0832306440108cee832307b426e820f004217dc98b8ce6831b0ddc60087a5016e45541f18d9913ba07b40c6418fa29e300495d418b92ae062c2aa913f06f202d40a3418b831615540108ce4831713742aa913f228e0804073820f07f6062c6cb418d8dd63022092c3c5002e36f2088c55521f6044401790fc822330040108cd4801f00bc092802700ae003c088418b83da17da0b3c37702cd01761bb805c8313153c771418590460dd20bfc37d0dcd05e62a78d1a8297154c68b41498f4a0e8495041478aa645220a2c54f2362344c600918e8287446c66d8c01221902be2b380ae8267155467d40c18a9e154c73040a38aaa0c5a04ec55522fd003e60080210d6a05146318c610f1a011463340098aa64692003c5b709d20024001864f001e001c21f40578182050c02b80271c0a2d3414c4081805e454202bc02f013a04cc02b8b8909de2a9c1bd80a3081a020436c40a3813a028c01580271ba50276017813300ae2e241f88aa7013a10340874081814a020406841258aaa0522081c5550295028e099805701a62ebc09240918aaa442a02bc10300ae1c345a6810302f2015e081856b00ae028c0484133805e04cc081837b030a05fc0a38fb109de037c36c417f830a04cc1bd817f154e13bc206802b1e56029497180d105be4e3c91341858266009c2b5837b1c0e152c3fb8e0a82ff04cc081856b06f63ebc2a887f71f7105e60138de4826700bc0bf8179013a13bc0a3837b01be04ca0c1c54f223d05fe017809d02f2051c0818ba682f300bc04e8057154e103427780610aaa00ac7b980d303262fba02bc02f013a040c5a68056813b00bc04e4177975e1ad20b3c0d300b9040e081871702cd05ae0158f28820700bc096814302d6059c175810302ee15345a6905282ef008465e410386f602dc081816120a5059e017816702f205ac0bb81470ad62d8c3a980a3171505ee8298eeb1e5505e60b5814302ee051c818417782d62d340a18175a482414a0b5c02f02d505be3488e0682d705ac0a18021004e31546008e0082d705ac0a180271bfd05b6700852d1c1105ae0a18027250d05a60138dfa82cf00bc0b38143169a410a0b3c143259505962a7919882af15540aac54f1ef1053e2aa854f228905362a7912e828700bc0a1400f89d2003a0a5c54f2221052601383168207103401c83bd0205050e0a18b4d013b15ac1bd81490042009c3fb809c8293050c5a6856b06f6) (q (ReplayFast.packedGroup 6 0x4b4052820708d64074104c02b2725081e05280b51b1207fa0edc02103b507fe913901c82a315349778f308287047c24585dc824b41840a18dfe818f031c79440df86fa037a063c02b2035029609280a50a9a00bc81140a5805e406a03bc37b014a064c031839b25d201dc063884902a107f60119387196907d626481e9892243ba0e7cdf92056136c1af41b5805210120d7c149007d05e61e086190ccd04960bc802f0046049465741a787e24b9a0c2c3f1276105e601790270a96408a0b5c54b2075033e2a58d728173038c010807301c6033c00783cb01724c14320846d07f64b740d2416583d20f42099c85500e5039e0f68bc281c7038c2a7801f175e3d12071c54f079602e466740cf8aaa01ec1e580b903fe01ec007807300420a041e580b91a0a335c26d802703fa491c62e8f5119fd01ee2aa814480e7072c1e580b900e632ec01081cb204201ce0678133079602e403981650042072c071807b189a0b540f6875517861e3458b40a185aa098c5e14073819e01cc00c80a102ca072c2a780e682cb072c068c54f21bd01ee0e5807b1999033e06781cb01a104ce0e590a1079602e484540e3999a003c69140d18aaa008485e40cf879602e40e5813280e7059403981cb206a0f2c01f82d3039641f46d0864100320fec6b681f507d63092039c3cb007e0594039846b079602e40e580cf0a9e007472c809503ea1d4c1318ef0819f072c0bc407383960532035d07320ad00ee01d803d208a00f401d85551802450201ecc01007a00ec03580cf01a2058403940d180760342067c06b007600fc01e8379019e0344071927f04020fec8208d97001e07b48a684db0bee1ecc1078def228d038e01d803d00d600fc06880e3131a080423683fb030a0fa42aa822502d641420c2d041001e4b748a640e386f2033c7bd8d9681a3072c1039142807b30040ab803b980202e40718185007641e44c6802b09263cb201dc0b9030a4154035803b01c6069c06881cb06f2009c7018e9508a2177c140802b1e5a00f42368489086a498495b874f0eae096483b92630e2217a490286030a7641ea0d3c0b92066061605c818a81c702e40e740d18396398c8c640b99802034201ac035017100de00b83b908c2069c01b40d1830a034407181af07d215540da41af81c601ac0688185041206ba071c06b042a03440c28209001e082c1f4898d040211b41fd83cf0e7e2bb421a854d01c5082e007854d1add08260e5838706f2033c01f41b5836a35ac11241b59d4211444c6820108da0fec17041af8aaa35d40d783bf09b60f4a0d7cd45259a35d20c2c20901a105ae1bc80cf001e00c40e58d63272e26341f483fb08da0f3c746873f08a2153457687ae81c7114474c40d1842a084c11180d106f206140da82d5041a05ac0718027045e06bc105803c835f391469d8281035d08360e590571b4a26340f6802b03c23ddc37c84930e8214dc8cf41b5839646844c68201004e11b41fd802b1c8e4b6c7bf8def0992124c8d592e3235a083c163929a830b0de4059822f0396089a068c223042a03440b5c16b131a08042368493036905ae0e5898d0926089a068c213044608540b5822b01a2038e106906081a308ac1178379131a080423683fb25ba4b6c8d68dab1dba132426584d30502098c95b80272662498472387090e1e112c06892630d7a1a6c0ae85e9079e038c15783e5030a0b42117c98d040211b40dac3fb25ba06d2115c1cb221d05ae109821506f202cc115854f02d508ae1bc82130166072c1118215044e2634100846d07f64b748d3422984c64cc2113c02b1eed088e10a8223001e0de410083fb044e1b9c82d820f0ae24162113c00f20be011482c4223842a003c817421786e21cfa10acebf0879084e035803e841b2634105c853040101ae600820b00d645042aa904483f30b5c86e41118a9e435a035c20b00d604440fc820d042641e4105899f0f01084e9a582e720ea37bc701420d841640ca0fcc06b04164152088c06b0416407a035c5550426003c106820b025a465c3e9898d08da0444968806b232504461058213001e085471e81111bde03b40fc4215a21a003c01582e71eea03b48ca42138aaa082c85d420d9802082c0e5918d0416072c731420b98022dec0b2c1cb02ca08260e58e5282cb059482b42078aaa411a102d119204107fe0108d0283fb083c9c0403d8326017c05285dd258a047401e8291066e02aa0fcd1950fe646420f5c4e105b24afa0f3c02103b9077e00f8f2483bb00ac64141db803e3c8a0e9c01f1e9907462a790ae839f062c80f41a58a9e34a20d1c1a304c606920e5ca1305d5071e2a88555207507060818980837f007465c41b580563dfa0d9d25d208106be0f68754835b098c75441ab9dfe41520d4cf2d001e3d020d3c0cd06d2092c9908778834b099c81341a39d16099475841a1834238fc2a58e4283431534233419f8056374a004c7cd033e002482c419f8aa2155484441958aa63e620c8c3630c7d063633e868a830b1a345b440eb86fa03aa0abd0a70297153485741479bf6007465841458a9e42fa0a1d05b0406417a094c01d195d00960128f228233363c04a910e81bf13b406f411789ba0b4c98e926f0e5e095a085c1ed0ea502d602f805c80b73b841c38ed48097008463b400f805e003c02d804b005611ac2a7937e80b7) (ReplayFast.packedGroup 6 0x3fc01b86950aba02fc4d085fe8017005406180b1018a016406c8249015604ec113931b00150926123821f06b2026c911800b80160baa123c369047e026a058c0c500b200541be80b1016e03541208a5b210109060c8821f06ae296211dc5530a9e43a211cc54f219908de1318eac846b008c6674201881a14b4100864119fd071e624879d189d059e0b38555038d0216062801500b2138416c8084838f071c3e881c7009200840318ce4838f01246008c5b009230040248d890092059c11a800f0042071c67a42358092072c0108c0119d5059e0b380490a5a00ec984415d804232fa09bc54f0251012602482348267025c6734085810a057409b90db0d9a079439f8132846b00bc8214233805e00ac0f140c7814a414a019d3a90922031c019819309ed08c60138e24845f00bc07b422b866e28da0d8c1b125f648f2113c0591515049e0178126844b00bc8d7404b805e012a111c02f1735085e01791bc842b00bc9a640f3805e03ca102c0210409084e017935084230084625420d805e4dba105c02f25d9017e02f80ab0326295a104c02b1ead001e39c931f000e0fda103c2eb0a4e2e12102c02b1931080e2008403230907e63008615092d07d626480c683d34634296919a807300e401d41dd804e008463141b59ed649a44234169803205a20b7c1dd19810306060816e83030604617409181220e7a0b6c1cb070d04a6094816d036a38020b6c397025237e400d816d004200ec62a4129804e00a480e801b204a14b401d8128812f136c04b404386fa15a42da804283c73cbc0e58f2a83c3006c79940af8b6e02ba0eec55303b9077e2b480ea83bb153c69241db892e17f20e7c6fb0e1e09540de81e080b7016c0b08ed2838f215467441bf87f22e220d9ce4902c238ea0cfc01b073d00d62708034830b072c08741818aa6153c8ee4177814a418a0b4c65905d5059e00d904a82cb1a6c57780030729057e0c7906281bb152c81d80dd0381054600d905a828f006c8494139821e414a099cafd07a104ae001825516221c3c224869b02c9049616a92c8800b029400240f184c6039a070c54f23890336842869b15de0e7497c409b818a005452b4037818a0054027403583da057a012c263108d00160029068803715fc002c0370396029404d80370396029400d901d1d26410c012800520a640c40e5805720c60df40158f2b01aa02dc6b480df1f624d2c169906d03ea00d2002c0370396029480e802520863a4c0028fb12062072c01586871e5641ac06a807e818f03540f44025806e072c01240778a621c5c003403780ee00dc01d801b00ae264c01b8c0100ef02940ba80a50136029403b906320ca00dc0a48fb1203a082405a4077814a006c02b901c806f009401b8caf175e077201bc025175e076a00dc0a50036031c052801b0396410c83780771f6200dc81882d703963a4c1be901d00564d2c5b58f2b20da1bec06a81e90d9e02dc2648bed1ad101de052801b00ee031e0e5809a80ff005c39c4077803602940e5906f208640c40e582d5203a083c0158c2b1e5609dc14092c5092241b201bc0a50036072c0ff4035a80a1b445f6401b803601dc01a80371d1e414480c902d1f5a411c26f89b10df62bbc6008ae1208100de03b8035007601fc06680e1180208140788387007200dc22881f91ac6031c69a40f19d2237fc063902e81c3067c066c07700c600d203fc077006a006c0318de5004e3ea2031cd77007500d601a8176806f37040138e8a806b01dc00d8037006a411c031904510aa06ca031d0471f5a137c659840d205a0a5c919846d258e413c00f938d1e4d00d603b807f006a01cc8384035806e01fc066803500c632c4010901680ff03340358077019a00dc00d807f05ae137c2068061171e11b496881c10ea21b2c37b813926f6078a066c077019a01cc6c49070819b006c01b80771b123ed40668c6f00423a2a066c03f05ae279c982938508da41dc96380ef20f101de00d80a51d26410c83790651f62009403b8e012062031e26f83ab04221bec37c80f115de1d0421b80e1108d01de7d882d720ca3a4c818807720a6058422887a721ba418c01c8d6880ef3ec483280770292418a03bd0651f62137c7498185206200f66b48b6302bd00d665c8021203d006e052801b006a0f2c01e8e93208641bc832903109b60b543d3835f089211442298e0120a641ac02f801702ce483c79583e303ee0f4410b906c806b006c0128035257a01cc01b814709b60b541af81cf0042315201ac025003600d40df8073006e136c0318e8d1962405c8178ae10e9e498c0e381df135e03b4095903d08da0602031c7a700c6008452e8cb480c73a2c228901a806b009400d8035026600de8158021198900d6823885520a1009605281fe8037029400d8077013605dc01a8151004a05a480b4025814a026c0cf802504020efc01b4025818e009c012403787f60b5441f8125250e009c1019028806b018c1bd801702ce0ee439380130b1600d401b80cd08ca092c25f8778837f32cc0109018833f3834013902a82ef02940bb809a82a34b2c80c40c7833e37e204dd313203901de8318e03007606fa00dc0a5040e082c106840d040206cc106801b01a60e1c063401b841a103402f809b003601dc0a880c6841b02940ba4207814a081c105d063203e00ec0108cb8840f)))) (q (q (ReplayFast.packedGroup 6 0x3142a1853f002a167493385f88113017c02c8089044e4faa044c37b00be00fc02c81730afe002c1be837900ca00c424d82950d6e22ec05d808d018a022205dc37906fa1adc24d908d026e05f40ce885e815308249f5408986fa0de424d86b70fce23c411680bb06461c04357408780a60afc028405f86f20dec20a8011010e003409f815902e201640ad80a90016005497b819705d62aa49f38089022e09d4122805e822f09040bd81fb022d04fe054805906ee00341bd801527d602ac0a0932e81530de41bd817e810f0de41bd817f00b200540438379001a0dec0558414810f0034824813f27ce021a02cc05906f20dec054841482ff031420a405986f20dec20a81730b32002c10c821b05d6016413a8241155200442a1812302f6092408285fb022d05de86180da82e705cc1bc837b082505ce00581a502e6003400a80c50d3202b419e821f03224ba412341738aaa08841bc837b083604dc1bb90bb030e080c45a414386fa0dec27c90c3049501d68618074823306b4855411786fa0ddc2a183790bb205fa06dc37d06ee3aac234894880eb04dc846819b0f5501b600a805506fa0ddc0368469097614ea036c00b06fa0ddc2a185d91d56036c469887f036e2262035c11d06d20d64005837d00220ddc1bc80150212125425b84b30882134415c8eab0346234a005c167022e01d4036800b06fa0de41bd84f1028600fc139806b03aa08140b9406b801601b408b807502860dec01f806b0aaa0df4008837706f601948c68119010a4682035c37706fa01aa08bc37d06f2003c0bb8117053105de03a806d0016050e0a182ea822f003c0368379001a0dec01f819304ee05dc08b80dc8327003c03a800b06f21874325800480eb01b4062800b06fa0de41bd8209023a047c0fc822b032612541178075001e06c4831907908e20a044784075847a0df41bd8e63047a0dec01f80751dde474c1ed907880eb0dec1be84f906f20a0447888f508e201d211ec37d06ee0de41bd905522fe46348ca800f08e213e47fa8954845f0df40c9837b007e0ddc1bc822f047a17b427c8ff512aa25ac47a85e71ff508f61be837706f2187c00780dd01fe417c82b82d309ba2e72117c37b007e0df41bc822f001e037414c8379001a00bc08b828120d908be1bd837d06f213e42aa8fb511ea0a04017906c84570df40088379092a0432104c0c5002200dc34a93ef0212019c0fcc23d052101b6094855506ee0de411740418a860104036409b86fa0ddc2314067802204741598108808f0ddc006837b0c720c5451940418a86176418785d480170054005835906c2026c0fd82350c2e011c0208b99046a04a4008800d06f6019c17281f9007d011e30b85430bfa011c091852a8083150c02041fb86fa150c1bc817b049217f424b871d0d8d05ee16082c3006d026e1be837909360a54104809b04120df414a837722be0df41bc849b06ee07ea005c00b02f608260158377148905ee1be800b052a0de424d8377013605ec0fdc1fb22c23caa0fdc37708e223c4140865482f70df41bb915e81370df41bb8379050e23c423c84750e3501661bb837b07e61e5a005c3770a860de4006817b03f6026c09480c50156065c14783ef00b219e400540598022003400a8058813707ec0bd8011001a0054007822b018a02ac0cb8059973208241bb837b04ea026c12280588457003c0fd837d002200341bd822b051e0cbc19c87288457003c0fd80110a8600343f1822b1732019a0a9c37d002200341bd817109e2054a115c37d0a861f8c00781fb002200341bd8729066a0fba0fdc17b044e04a411a81fa844f150c00680c5210202ac11e8bcd07dd07ee1bd837d09f200fc13981f983f207ec48641f986ee1e2a07ec37d00220dec07e81f883f70df41bb837b0a2105ee0bd81f9844200540fc821d019208fc52b41f986fa150c1bc83370cfe07e4115417b86fa00441bd817b03f603f6113824f04ae065c07e4257848e087a127c33115260b92113c37d002200341bd80150432086c2788275041305c44ce822683f7003c05283790db105ee1bb837906f600fc0b381fb05a60824007802f02f508261bd837d06f213e4139817382e624320fdc37b007e0df41bb80dd03f608240eac27306f60df427c837909ba0754486424da4d6442a125c8db110606dc44f4249856a0acc01b424185760ae401b423d801a0cdc19c80aa834314b401d4137826e38520b2cae30091030670c80c103423864600802118c903060178e4e803b08d40e58e13005a37540b28aa1003a315c00b80d50e72030211ac00f0251081616982d7225907ee7aa8eeb221907de16993d283634354007907081eb03d484f401d804600720d2c01b2049068e0d1815682ff126c75586b7128d036e1388015006e013c0949425001e3aac46988111072068c06d8ea281bb003c81b801b01ba40e20a3c17f20bd04ee2968021027600ec662413b828e0594013813b1c8d05962aa8128828f0084296803b1a32081467a8c05017104ee0108c01076e06940a385cf0251040629b81f70e1e05949c9401d803a384a07fd053001e462a07ad031001e449205fc69b15de06c2059c72700f502c62a782348017002c05980b100b102ce2098698816308f410f835703f601661f992e68017031402c801506f6030c00580b3048202ac34c810101ea) (q (ReplayFast.packedGroup 6 0x35403a804f00ee00f403f801100b6414c07f917f006a009c1058da3010a06ca008c07f007a01d403b804f00da418c26e800502520b4c008810120da1b9c8379067004207ac65b80851ad101b6036818e80ff00f403a804f02c201dc16990c921723a9c26e812b04c6407201ec04700ea01dc027803d03123a4a01ec1610272015c03c8129000a41bc36984df007901e6131854f02161d4c09380211b6207940d38d0a80ef01ac0698ba880eb01ac0698ba900ea058409c4075a06208e4818811500ea01e426f807680f3015c070407780ea062416b8263004a1e6438784490d9e2fcc5f6813480eb057c84f903100db003c010806d0266456a036c07509ba01b4131812a80eb003c7748097009501b600782d70292088a035c06d00d601d2036c06d00d701ac03b80010082152c7a2807780d600042178077032a2b3a03bc06b00ee035c01f807f0002072c03c8bcb03de05943a982631cf901e6035807701ae00fc03f8001085e3d5457a80dd1e4a18a47b0406b80f201ac0e680d9025a01dc008854f16023cb40f086e71e72008404b8c8280f3073403f80771f1a3e447ac8f311cf2003c1318f9d09b60b54095406b839a01fc03b80791f1a3cc405c806a80f3073403b8087011201e42a78f2480f3073403f828101b204b403b854f16023ce4796807908e2497a044c54f1e6d021e06e800f0352011479b407f82ce3cea03cc0771e5600ec0f3407780ee01e4296811a80ef152c03b80030a9e081c79a407980ee01e47a28021005e32446008f8280f3153c0f0407780da01d603a81610aaa078a03ac1551e5101b6017809e80d700bc7c1405f9e7a00b485c405d88d642f202ac00104750136810801f8396407200ed0ad02c2429a003c04d0003001c02a80010c3e00741b5808e803b007402a81cb01ae01fc02f805c803b117c9508169039600740358213003e427a035c05f00a9007602a801d00bf1214175401d8396000416a801d003f084c02f401d83961c140e5801d18ee03c4625401d803a098c073801f1aad01761098a6b2151001e0758569000d01562d8845f09fe4b8402a84ff0002187ca0480d709ed01660b38014803b007c739400782f20baa000c00700b200040e590d3003a035402e80678046334a00ec059000e072c869802d1e99001e02c80e5000e00740e5866e800f001c03c81cb268d019675382632151017e01681f0800f072c00380031f7a132403b845f26ba00fc00a805f219a35f47538b0b2039017e058872280b3072c02c800f1062001202cc1cb005e117c9508b9a80ab0f640754053990234c41148cc480a300b4865404f82ce42a2026c54b0081011e98390cc808343a42a79026806f2ac40f7899a802b044480f400b801602da006c029026d002e1be80110a8614fc0b9803700820144046800b0b42166c121821d09b20cf41a6860080170144046804102e6002c33f8679009e0324006801504ea011c026800c808f17ac0a98046802b0df42a18379023a048c30b82b503b500360b980410cf219fc028808d00160df4008800d06f6014c1b082e5002a0a342f58729008f0df41bd803f09f201d200ac04100a6005430b804700aa150c1b585fc80a701040b9867f009e032413a8015008e015402982710b8e148a029c04102e619fc02780c904ea00540238055006e19e4028808d0252002c1be837706f200341bd805327ce022c18983c70c72026c75588d3126a1424200811880a705c4a148142808f013c06481730a7e00dc029859f008219e433f800b06fa0ddc006837b002a07642ac827509e20fcc02f805902e250a4861804701b501661be80110a8600341bd808b1e32016202fcb5d279d013e0b9853f006e014c2cf801500be29bc027405f82e614fc01b80530b3e010433f8377001a0dec00a8b0d010e09d41f98a1e80b30f240ac817680a705cc020867f00a2023400a821d047e02240648a6f00a50146020803702e6002c09b80c500a24ba408b805102e600dc00680c5015a14fc00a859b00b203e402740598a7e05cc01b859b018a01042a1801524ce17ea028c173006e1a6410d800d018a02b4020854303f60a3c1f7867901fa2f32020c03702e615fc005837d06ee0de4032803100820234062869900a2423424d82950d6e24e447887e7084602f435791f900b225842c986b112b101661938bfd0506055a028c041009a0822020c173002a010406481d70cba2b7c029404180be013402c805f00160df4008837706f20dec018805101264f74096806700d6042413a84950e5605c424e84b700820fcc7558271124e234c40888390a1618f2033c0590bda004402f805102520a4415b82b12786019c03640938022016402f8051025204140838291056e0ac49cf81d900d901461a0833b0209013e028855b009d022600a833f043a03243e7405f80b2002c1be8137006e0de424d86b70bd624e442f8099012622ec3f3833f0192087202cc00b006e05cc29f85a10b362fd412184d9043a0cc41ac837d026e04a41bc837b04d6016424d86b7127223c448488d704a2046420090a880b30cf41be801106f20b14086811f092900de0448037009a02a201bc08900be01640b9800b0a86003429f93eb018a02ac0cc81170b3a02ec3b88607006e15642fd411786f600fc1be83770cf213e413990c3121a1f4c0fb814a8177) (ReplayFast.packedGroup 6 0x1e740d240059326002c0029055018e14b40a8400b80160294003852d033d002e77f8005800a00841e5802f000e00ec9c3400580420f2c0088cb480031ec4000800b27c9000600080050002006a002c005207100060818009001a0004008c03b0015000600680010012003c010820d19b62154671400d8012002c1db81630a9e08c4004400180020532005c02f000d0026851854f215e002400580e30029002e2a790af00160b540088553007a01ea005c54f001608dc073400b801202cc2a78d7e8013001c0048015001a004c2aa8029026e00640088023002e3324169800b037e3f0200cc029026e0b5400bc0231992002c75280f11af5004e0a7800d800e002400a854f0052008c09b801d199d0026004800101a100260038555004600a409b854f0796333c00490be800f011c0008013000e0f2c8328129004232dc006800920a5004e0038019002e059c00f800f0025007e0008019003e005c0f68167001e00948de80a11dc1009600c801f002e0084013800f0796009472880091a2100960b381ed1ac200cc1318034802f000488e80f5002e155488580970419006600c8183005900660008047005a00ac00c802502ce00c401380331c92002c10a403385aa02fc0e74031808e00b4007802b004e00dc728402b805600b6094800b03fd00ae023855501ee002c1054025800e011a00fcd7d000e00046be8d69001e36dc6d7801f012e084200fc0831ad1001e0038131244d005e1068007800e009400b8129000e03ea00bc007014e001c0128007049a002c003805100ae05d4009c0830aaa2dfc0788ed2800f00c400b802b0026001c00f8059223600fc831810b04c63b7a015c129022608e2006c5552481002600f81ae800f36b40058d06800b04a42088641205d00060008005000e154c02580c0800f009c003400582520006016800500661534817800102d50016019854f000e059c0158033000a00e402082d5001a07cc3aa80090a9a016c14092bf03ea417a006c039006600343f840418072001c01980050a9a418402b9055008a051a01cc00702ce00cc00681cb000200e416a80cf03e604845e140398002001405781808067001c0e5802d005e419a016c007005e00e2003c007204601ec00380552045001e0039302801b00cc01b800b001a01ec0fe400d805a00cc00a800d039610bc84f90cd21524344026804503de00440328d60806700dc019802f039604e2019c1cb005e0614920402d800a1b4c004400d800a010c002800b005620c40194005800a00340b38005014a00340e84005839600e4002400d814a1554052800d005e008c02a8cc8801b00b4017800c805b00bc052805d014a015400580a5005635ec752826301ce042c16a8fc101be0042015c1cb005a00ac80e802b009e08ea015c02b008100b60168041808215442aa804f1e690106020802f1e46015479e4041885e078c0e5804080bb155402a909c80b7062c0d54051813a418a027c04f0aaa10bc028930f009901462178232809f00040e5805f0002072c079404b8002028a020c5530aaa3e140008f728073072c09e8001021d00d600b804a804b495c85c400983be0022001c0030071007e00180b4803b000c06540138006030a005c003001500460278011000201042a590ec802340ac0278011002a004c8698029026e00dc6c28eb5003a42940f68034803b007c009c011003a013a008c04f00a2000c008837b004600940094051802201840064011a1a60044027d377218d007611d801501de0072024c2351b9d00de0018094806b000c1e580b50f4a3f3486183e30d5a01c2012c01719a5007e03390d2803b02e485b40119802334c5d781d28007007c001801d1b4200943248010803f000c00e8da1004a00da00ec025003a00940088035009200b400f40498aaa012201bc011005a08e201ac04f006e00d4028816d20c90146012805d2195013e82380358aaa00d2024c0350092009402a4049804a01ea01bc02d002100d601290bd002211ac02840258056004603580d5002200d401b804916762bac57c8aff001e4684012870b0dee013c8c0807303d226c4578404f805e00da024c037002201ac06a8555208e05b414c403780d6035400880350f0642f201ac01100d6035401a902100d6035400880d1006b11ac0248037005e00d201bc03700d6035400880d300f900d601b803500d603542358011184e01e488e403780d603542358011053100d6235801100d6035401a8299006a004403580d5204100d6008806b01aa0344008806b01aa11ac040801100d6034c01f846b006a00dc0178c26806f003c235801100d6035410b8263036a0f8c3d28214806b004403580d508d60892008c00300223684008806b003a059c01b803b02c210cc0698161007e03540078ff5006900de0b080110a5a054401b854f031900de008852d038202440358161003a0044296815100ae034c3e9854f16d61be43a0825504c63b5a01ac03b001e058403484090e1e008463a80251a0900760b0901b02c20512008c035002200748514011805e004200ec01100d6034c017803500de00d4008802f006e00540668011005e00dc00a801d00d500de01b8161002200bc01a8717028900de01a8011005e00dc2a790af025e3ab201ec0e9008100d60528010803b035400e80230292331a008c16100d6))) (q (ReplayFast.packedGroup 3 0xc0d082011a7d0036004800d002200bc0038021027634b460091aa802f0034007800b000a00040048011002a00bc003802700424814129805304c606f401d80491812080200ac0010016003c004800d0022004c0178007004e008437a86f923d61d040e49205041e014c09d8e67040200ea009c009000a000400581c5038606e40dd932680231554002400f801200bc0038027001e00ec6008d770021003e004802f000e008400780ef02dd00460518004801f0024002800d005e001c2a980210aaa4d540768d00801b002400780048017059c004c009000b001405280070252006c600879d02ba02940038129000a) (q (ReplayFast.packedGroup 2 0x1c0318003800a002c004800f00020a042a780211a4d00060078009001600040028011002600bc00380b90042005400b870923d60724107800d024a000c00c81c7040200dc67c4019800a0024001854f03b9000e00480050002002c00880150026005c38491eb0392083c0068125005e001c01380210076) (ReplayFast.packedGroup 0 0x24005800f002200bc013800700020a04001800518023912002c009005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38004 : (runProg 6 (evenMask 217) (s38004,get4 s38004 0) p38004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h74 h82 h83 h85 h89 h104 h110 h111 h115 h116 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s38004 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4070,(R Z7456 u118 118),(R u65 Z20 65)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5062,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1990,Z6533,Z1990,Z1990⟩,⟨(R Z3051 u115 115),(R Z7086 u82 82),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z291,Z4290,(R Z7549 u82 82),Z291⟩,⟨Z1375,Z5224,Z1375,Z1375⟩,⟨Z2217,(R Z6763 u74 74),Z2217,Z2217⟩,⟨(R Z3258 u111 111),(R (R Z7191 u74 74) u89 89),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z551,Z4518,(R (R Z7636 u85 85) u89 89),Z551⟩,⟨(R u32 Z1535 32),Z5746,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2352 48),Z6845,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3536,(R Z7287 u74 74),Z3536,Z3536⟩⟩,⟨⟨Z737,Z4737,Z7734,Z737⟩,⟨Z1723,Z6255,Z1723,Z1723⟩,⟨Z2795,(R Z6967 u83 83),Z2795,Z2795⟩,⟨Z3823,Z7363,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4124,(R (R Z7494 u82 82) u83 83),(R u3 (R u1 Z91 1) 3)⟩,⟨(R (R Z1197 u83 83) u85 85),Z5097,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2038 48),(R Z6584 u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3108,(R Z7110 u85 85),Z3108,Z3108⟩⟩,⟨⟨Z334,Z4354,(R (R Z7571 u83 83) u85 85),Z334⟩,⟨(R u32 Z1419 32),Z5260,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2247 48),Z6784,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3335,(R (R Z7214 u74 74) u82 82),Z3335,Z3335⟩⟩,⟨⟨Z601,Z4586,(R Z7657 u85 85),Z601⟩,⟨(R u32 Z1576 32),Z6026,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2411 48),Z6867,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3615,Z7306,Z3615,Z3615⟩⟩,⟨⟨(R Z774 u111 111),Z4777,Z7753,(R Z774 u111 111)⟩,⟨Z1796,(R Z6332 u118 118),Z1796,Z1796⟩,⟨(R Z2839 u115 115),(R Z6991 u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3864,Z7393,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z180,Z4178,(R (R Z7512 u82 82) u89 89),Z180⟩,⟨(R u96 Z1235 96),Z5144,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2131,(R Z6714 u74 74),Z2131,Z2131⟩,⟨Z3155,Z7133,Z3155,Z3155⟩⟩,⟨⟨Z378,Z4410,(R Z7593 u83 83),Z378⟩,⟨(R u96 Z1457 96),Z5306,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),(R Z6803 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3433,(R (R Z7235 u74 74) u85 85),Z3433,Z3433⟩⟩,⟨⟨Z648,Z4642,(R Z7689 u89 89),Z648⟩,⟨(R u96 Z1608 96),(R Z6114 u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2517 113),Z6898,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3668,(R Z7324 u83 83),Z3668,Z3668⟩⟩,⟨⟨Z941,Z4911,(R Z7788 u118 118),Z941⟩,⟨(R u116 Z1858 116),(R Z6374 u82 82),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u50 Z2961 50),(R (R Z7039 u74 74) u82 82),(R u50 Z2961 50),(R u50 Z2961 50)⟩,⟨Z3884,(R Z7413 u83 83),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4234,(R Z7530 u82 82),(R u65 Z233 65)⟩,⟨Z1314,Z5194,Z1314,Z1314⟩,⟨Z2176,Z6740,Z2176,Z2176⟩,⟨(R Z3206 u118 118),(R Z7164 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z478,Z4462,(R Z7615 u83 83),Z478⟩,⟨Z1508,Z5582,Z1508,Z1508⟩,⟨Z2315,(R Z6827 u85 85),Z2315,Z2315⟩,⟨Z3463,(R Z7258 u74 74),Z3463,Z3463⟩⟩,⟨⟨Z677,Z4692,(R Z7708 u89 89),Z677⟩,⟨(R u96 Z1648 96),(R (R Z6185 u74 74) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z6946 u82 82) u83 83),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3721,(R Z7342 u85 85),Z3721,Z3721⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4942,Z7850,(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1923,(R (R Z6432 u83 83) u118 118),Z1923,Z1923⟩,⟨Z3005,Z7066,Z3005,Z3005⟩,⟨Z4018,(R Z7435 u89 89),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4082,Z7467,(R u65 Z28 65)⟩,⟨Z1151,Z5066,Z1151,Z1151⟩,⟨Z2002,Z6540,Z2002,Z2002⟩,⟨(R Z3073 u52 52),(R Z7091 u82 82),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z296,Z4314,(R (R Z7558 u82 82) u118 118),Z296⟩,⟨Z1383,Z5230,Z1383,Z1383⟩,⟨Z2224,(R Z6768 u89 89),Z2224,Z2224⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7201 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z562 u67 67),Z4532,(R (R Z7641 u85 85) u89 89),(R Z562 u67 67)⟩,⟨(R u96 Z1549 96),(R Z5887 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2362 48),Z6849,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3555,(R Z7293 u82 82),Z3555,Z3555⟩⟩,⟨⟨Z745,Z4751,Z7739,Z745⟩,⟨Z1749,Z6282,Z1749,Z1749⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6972 u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3829,Z7369,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4138,(R (R Z7499 u82 82) u83 83),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1203 32),Z5116,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2047 48),(R Z6612 u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7115 u85 85),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z346,Z4370,(R (R Z7579 u83 83) u89 89),Z346⟩,⟨(R u32 Z1426 32),Z5264,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2254 48),Z6790,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3375,(R (R Z7219 u74 74) u83 83),Z3375,Z3375⟩⟩,⟨⟨Z616,Z4598,(R (R Z7662 u85 85) u118 118),Z616⟩,⟨(R u32 Z1580 32),(R Z6045 u82 82),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2460 48),(R Z6877 u118 118),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3619,(R Z7310 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4785,Z7764,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6352 u82 82) u83 83),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u116 Z2873 116),Z6999,(R u116 Z2873 116),(R u116 Z2873 116)⟩,⟨Z3870,(R (R Z7398 u82 82) u83 83),Z3870,Z3870⟩⟩⟩,⟨⟨⟨Z185,Z4196,(R (R (R Z7517 u82 82) u89 89) u118 118),Z185⟩,⟨(R u96 Z1242 96),Z5152,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2136,Z6721,Z2136,Z2136⟩,⟨Z3163,Z7138,Z3163,Z3163⟩⟩,⟨⟨Z391,Z4426,(R Z7597 u83 83),Z391⟩,⟨Z1471,Z5432,Z1471,Z1471⟩,⟨Z2295,(R Z6808 u83 83),Z2295,Z2295⟩,⟨Z3439,(R (R Z7241 u74 74) u89 89),Z3439,Z3439⟩⟩,⟨⟨Z653,Z4656,(R Z7694 u89 89),Z653⟩,⟨(R u32 Z1632 32),Z6129,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R Z6905 u74 74) u85 85),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3680,(R Z7329 u83 83),Z3680,Z3680⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4921,Z7792,(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1866 u104 104),(R Z6386 u82 82),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2978,(R (R Z7048 u74 74) u118 118),Z2978,Z2978⟩,⟨Z3976,(R Z7419 u83 83),Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z262,Z4246,(R Z7535 u82 82),Z262⟩,⟨Z1327,Z5202,Z1327,Z1327⟩,⟨(R (R Z2187 u74 74) u110 110),Z6747,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3211,(R (R Z7174 u74 74) u82 82),Z3211,Z3211⟩⟩,⟨⟨Z518,Z4478,(R (R Z7624 u83 83) u118 118),Z518⟩,⟨(R (R Z1517 u85 85) u89 89),Z5636,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2338,(R Z6831 u89 89),Z2338,Z2338⟩,⟨Z3488,(R Z7264 u74 74),Z3488,Z3488⟩⟩,⟨⟨Z693,Z4706,(R Z7714 u89 89),Z693⟩,⟨(R u96 Z1652 96),(R Z6198 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2719 113),(R Z6950 u82 82),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3739,(R Z7346 u89 89),Z3739,Z3739⟩⟩,⟨⟨Z1099,Z4986,Z1099,Z1099⟩,⟨Z1931,(R (R Z6474 u85 85) u118 118),Z1931,Z1931⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7070 u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z4030,(R Z7440 u89 89),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4096,(R Z7482 u118 118),(R u65 Z32 65)⟩,⟨Z1164,Z5070,Z1164,Z1164⟩,⟨Z2022,(R Z6552 u118 118),Z2022,Z2022⟩,⟨(R u116 Z3080 116),(R Z7097 u83 83),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z308,Z4330,(R Z7562 u82 82),Z308⟩,⟨(R (R Z1408 u83 83) u89 89),Z5239,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2231,(R Z6774 u118 118),Z2231,Z2231⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7205 u74 74) u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z567,Z4542,(R (R Z7647 u85 85) u118 118),Z567⟩,⟨(R u96 Z1559 96),Z5968,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2403 48),Z6855,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3561,Z7297,Z3561,Z3561⟩⟩,⟨⟨Z749,Z4763,Z7744,Z749⟩,⟨(R Z1761 u114 114),(R Z6293 u82 82),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2821,(R (R Z6977 u85 85) u118 118),Z2821,Z2821⟩,⟨Z3852,(R Z7378 u118 118),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z141,Z4150,(R (R Z7503 u82 82) u85 85),Z141⟩,⟨(R u32 Z1212 32),Z5127,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2084,(R Z6676 u118 118),Z2084,Z2084⟩,⟨Z3134,(R Z7120 u89 89),Z3134,Z3134⟩⟩,⟨⟨(R Z351 u67 67),Z4386,(R (R Z7584 u83 83) u89 89),(R Z351 u67 67)⟩,⟨(R u96 Z1440 96),Z5272,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),(R (R Z6794 u82 82) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3394,(R (R Z7224 u74 74) u83 83),Z3394,Z3394⟩⟩,⟨⟨Z622,Z4618,(R Z7670 u85 85),Z622⟩,⟨(R u96 Z1600 96),Z6061,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2467 48),Z6883,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3654,(R (R Z7315 u82 82) u118 118),Z3654,Z3654⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4861,(R Z7771 u118 118),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1843 u52 52),(R Z6361 u82 82),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2927 113),(R Z7004 u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3875,(R Z7402 u82 82),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4206,(R (R Z7521 u82 82) u89 89),(R Z189 u67 67)⟩,⟨Z1255,Z5167,Z1255,Z1255⟩,⟨Z2145,Z6729,Z2145,Z2145⟩,⟨Z3176,Z7144,Z3176,Z3176⟩⟩,⟨⟨(R Z405 u104 104),Z4442,(R Z7603 u83 83),(R Z405 u104 104)⟩,⟨Z1482,Z5492,Z1482,Z1482⟩,⟨Z2305,(R Z6816 u83 83),Z2305,Z2305⟩,⟨Z3449,(R (R Z7246 u74 74) u89 89),Z3449,Z3449⟩⟩,⟨⟨Z665,Z4670,(R Z7698 u89 89),Z665⟩,⟨(R u32 Z1638 32),Z6158,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z6914 u74 74),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3701,(R Z7333 u85 85),Z3701,Z3701⟩⟩,⟨⟨Z1010,Z4926,(R Z7810 u118 118),Z1010⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6393 u82 82),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2988,Z7053,Z2988,Z2988⟩,⟨Z3986,(R Z7424 u85 85),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4260,(R Z7539 u82 82),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5211,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2203,(R (R Z6751 u74 74) u83 83),Z2203,Z2203⟩,⟨Z3233,(R Z7178 u74 74),Z3233,Z3233⟩⟩,⟨⟨(R u3 Z530 3),Z4492,(R Z7628 u83 83),(R u3 Z530 3)⟩,⟨(R u32 Z1521 32),Z5712,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6836 u89 89),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3515,(R (R Z7273 u74 74) u118 118),Z3515,Z3515⟩⟩,⟨⟨Z705,Z4718,(R (R Z7724 u89 89) u118 118),Z705⟩,⟨(R u96 Z1656 96),(R Z6222 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u50 Z2746 50),(R Z6955 u82 82),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3759,(R Z7351 u89 89),Z3759,Z3759⟩⟩,⟨⟨Z1104,Z5014,Z1104,Z1104⟩,⟨Z1957,(R Z6498 u89 89),Z1957,Z1957⟩,⟨Z3032,Z7075,Z3032,Z3032⟩,⟨Z4052,Z7444,Z4052,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4110,(R (R (R Z7490 u82 82) u83 83) u89 89),(R u65 Z68 65)⟩,⟨Z1184,Z5078,Z1184,Z1184⟩,⟨(R (R Z2028 u104 104) u111 111),Z6560,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u116 Z3092 116),(R Z7104 u83 83),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z320,Z4344,(R Z7566 u82 82),Z320⟩,⟨(R (R Z1412 u83 83) u89 89),Z5247,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R Z2238 u111 111),Z6778,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3320,(R (R (R Z7210 u74 74) u82 82) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z590,Z4566,(R Z7651 u85 85),Z590⟩,⟨Z1572,Z5990,Z1572,Z1572⟩,⟨(R u48 Z2407 48),Z6862,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3591,(R Z7302 u118 118),Z3591,Z3591⟩⟩,⟨⟨Z767,Z4771,(R Z7749 u118 118),Z767⟩,⟨Z1770,Z6310,Z1770,Z1770⟩,⟨Z2833,(R Z6983 u89 89),Z2833,Z2833⟩,⟨Z3860,(R Z7389 u118 118),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z160,Z4164,(R (R Z7508 u82 82) u85 85),Z160⟩,⟨(R u32 Z1219 32),Z5140,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6692,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3151,(R Z7125 u89 89),Z3151,Z3151⟩⟩,⟨⟨Z372,Z4398,(R Z7588 u83 83),Z372⟩,⟨(R u96 Z1450 96),Z5298,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),(R Z6798 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3412,(R (R Z7228 u74 74) u85 85),Z3412,Z3412⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4628,(R Z7683 u85 85),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),Z6090,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2483 112),(R Z6890 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3661,(R Z7319 u82 82),Z3661,Z3661⟩⟩,⟨⟨(R u50 Z896 50),Z4906,Z7779,(R u50 Z896 50)⟩,⟨Z1848,(R Z6366 u82 82),Z1848,Z1848⟩,⟨Z2946,(R Z7017 u118 118),Z2946,Z2946⟩,⟨Z3879,(R Z7408 u82 82),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4226,(R (R Z7526 u82 82) u118 118),(R u65 Z221 65)⟩,⟨Z1307,Z5183,Z1307,Z1307⟩,⟨Z2162,(R Z6736 u85 85),Z2162,Z2162⟩,⟨Z3182,(R Z7153 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4450,(R Z7608 u83 83),(R (R Z455 u74 74) u89 89)⟩,⟨Z1486,Z5533,Z1486,Z1486⟩,⟨Z2311,(R Z6820 u85 85),Z2311,Z2311⟩,⟨Z3455,(R Z7253 u74 74),Z3455,Z3455⟩⟩,⟨⟨Z669,Z4680,(R Z7703 u89 89),Z669⟩,⟨(R u96 Z1644 96),(R (R Z6177 u74 74) u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 Z2672 116),Z6930,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3707,(R (R Z7338 u85 85) u118 118),Z3707,Z3707⟩⟩,⟨⟨(R u116 Z1035 116),Z4930,Z7832,(R u116 Z1035 116)⟩,⟨Z1905,(R Z6412 u83 83),Z1905,Z1905⟩,⟨(R Z2996 u114 114),(R Z7057 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z4002,(R (R Z7429 u85 85) u118 118),Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z286,Z4274,(R Z7544 u82 82),Z286⟩,⟨Z1362,Z5215,Z1362,Z1362⟩,⟨Z2209,(R (R Z6759 u74 74) u118 118),Z2209,Z2209⟩,⟨Z3248,(R (R Z7183 u74 74) u118 118),Z3248,Z3248⟩⟩,⟨⟨Z544,Z4502,(R Z7632 u83 83),Z544⟩,⟨(R u32 Z1531 32),Z5738,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2346 u110 110),Z6840,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3522,(R (R Z7283 u74 74) u118 118),Z3522,Z3522⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4733,(R Z7730 u89 89),(R (R Z723 u74 74) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6242 u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,(R (R Z6960 u83 83) u89 89),Z2750,Z2750⟩,⟨Z3763,(R Z7357 u118 118),Z3763,Z3763⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5058,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R Z6516 u89 89) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R Z3046 u115 115),(R (R Z7082 u82 82) u83 83),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z4062,Z7451,Z4062,Z4062⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4074,Z7458,(R u65 Z21 65)⟩,⟨(R (R Z1147 u82 82) u118 118),Z5063,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1993,Z6534,Z1993,Z1993⟩,⟨Z3052,(R Z7087 u82 82),Z3052,Z3052⟩⟩,⟨⟨Z293,Z4296,(R Z7550 u82 82),Z293⟩,⟨Z1376,Z5225,Z1376,Z1376⟩,⟨Z2218,(R Z6765 u82 82),Z2218,Z2218⟩,⟨(R Z3260 u111 111),(R Z7193 u74 74),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z557,Z4522,(R (R (R Z7638 u85 85) u89 89) u118 118),Z557⟩,⟨(R u96 Z1546 96),Z5797,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2359 48),Z6846,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3540,(R Z7288 u74 74),Z3540,Z3540⟩⟩,⟨⟨Z738,Z4738,(R Z7736 u118 118),Z738⟩,⟨(R u50 Z1724 50),Z6258,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z2796,(R Z6969 u83 83),Z2796,Z2796⟩,⟨Z3824,(R Z7365 u118 118),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4126,(R (R (R Z7496 u82 82) u83 83) u118 118),(R u3 (R u1 Z92 1) 3)⟩,⟨(R Z1198 u85 85),Z5103,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2039 48),Z6590,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3109,(R Z7111 u85 85),Z3109,Z3109⟩⟩,⟨⟨Z335,Z4358,(R (R (R Z7573 u83 83) u85 85) u118 118),Z335⟩,⟨(R u32 Z1420 32),Z5261,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2248 48),Z6785,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3337,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3337,Z3337⟩⟩,⟨⟨Z611,Z4590,(R Z7658 u85 85),Z611⟩,⟨(R u32 Z1577 32),Z6029,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2456 48),Z6868,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3616,(R (R Z7307 u82 82) u83 83),Z3616,Z3616⟩⟩,⟨⟨(R Z775 u111 111),Z4778,(R Z7759 u118 118),(R Z775 u111 111)⟩,⟨(R Z1812 u115 115),Z6338,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2840,Z6992,Z2840,Z2840⟩,⟨Z3866,Z7395,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z181,Z4186,(R (R Z7513 u82 82) u89 89),Z181⟩,⟨(R u96 Z1236 96),Z5145,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2133,(R Z6717 u82 82),Z2133,Z2133⟩,⟨Z3156,Z7134,Z3156,Z3156⟩⟩,⟨⟨Z379,Z4414,(R Z7594 u83 83),Z379⟩,⟨(R u96 Z1458 96),Z5330,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2286 112),(R Z6804 u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3434,(R (R Z7236 u74 74) u85 85),Z3434,Z3434⟩⟩,⟨⟨Z650,Z4646,(R Z7690 u89 89),Z650⟩,⟨Z1624,(R Z6115 u82 82),Z1624,Z1624⟩,⟨(R u113 Z2518 113),(R Z6901 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3670,(R Z7325 u83 83),Z3670,Z3670⟩⟩,⟨⟨(R u3 Z942 3),Z4913,(R Z7789 u118 118),(R u3 Z942 3)⟩,⟨Z1859,(R Z6376 u82 82),Z1859,Z1859⟩,⟨Z2962,(R (R Z7042 u74 74) u89 89),Z2962,Z2962⟩,⟨Z3885,(R Z7415 u83 83),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4236,(R Z7531 u82 82),(R u65 Z238 65)⟩,⟨Z1315,Z5197,Z1315,Z1315⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6743 u118 118),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R Z3207 u110 110),(R Z7166 u118 118),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4466,(R Z7616 u83 83),(R (R Z480 u2 2) u9 9)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5592,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2316,(R Z6828 u85 85),Z2316,Z2316⟩,⟨Z3464,(R (R Z7260 u74 74) u118 118),Z3464,Z3464⟩⟩,⟨⟨Z678,Z4694,(R Z7710 u89 89),Z678⟩,⟨(R u96 Z1649 96),(R (R Z6190 u74 74) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z6947 u82 82) u85 85),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3724,(R Z7343 u89 89),Z3724,Z3724⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4979,Z7851,(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1924,(R (R Z6449 u85 85) u89 89),Z1924,Z1924⟩,⟨Z3006,Z7067,Z3006,Z3006⟩,⟨Z4022,(R Z7436 u89 89),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4086,(R Z7469 u118 118),(R u65 Z29 65)⟩,⟨Z1159,Z5067,Z1159,Z1159⟩,⟨Z2015,Z6541,Z2015,Z2015⟩,⟨Z3075,(R Z7092 u82 82),Z3075,Z3075⟩⟩,⟨⟨Z298,Z4318,(R (R Z7559 u82 82) u118 118),Z298⟩,⟨Z1385,Z5235,Z1385,Z1385⟩,⟨Z2225,Z6769,Z2225,Z2225⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7202 u74 74) u82 82) u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z563 u67 67),Z4534,(R Z7643 u85 85),(R Z563 u67 67)⟩,⟨(R u96 Z1556 96),Z5951,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2363 48),(R Z6851 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3557,(R Z7294 u83 83),Z3557,Z3557⟩⟩,⟨⟨Z746,Z4755,Z7740,Z746⟩,⟨Z1756,Z6285,Z1756,Z1756⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6973 u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3830,Z7370,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4142,(R (R Z7500 u82 82) u83 83),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u32 Z1206 32),Z5117,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2048 48),Z6620,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7117 u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z347 u67 67),Z4374,(R (R Z7580 u83 83) u89 89),(R Z347 u67 67)⟩,⟨(R u32 Z1430 32),Z5265,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),Z6791,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3378,(R (R Z7220 u74 74) u83 83),Z3378,Z3378⟩⟩,⟨⟨(R Z617 u74 74),Z4606,(R Z7663 u85 85),(R Z617 u74 74)⟩,⟨(R u32 Z1581 32),(R Z6046 u82 82),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2461 48),Z6878,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3620,(R Z7311 u82 82),Z3620,Z3620⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4828,Z7765,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,(R (R Z6353 u82 82) u85 85),Z1818,Z1818⟩,⟨(R (R Z2890 u104 104) u118 118),Z7000,(R (R Z2890 u104 104) u118 118),(R (R Z2890 u104 104) u118 118)⟩,⟨Z3872,(R (R Z7399 u82 82) u85 85),Z3872,Z3872⟩⟩⟩,⟨⟨⟨Z186,Z4198,(R (R Z7518 u82 82) u89 89),Z186⟩,⟨(R u96 Z1244 96),Z5158,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2140,Z6722,Z2140,Z2140⟩,⟨Z3166,(R Z7140 u118 118),Z3166,Z3166⟩⟩,⟨⟨(R Z401 u104 104),Z4430,(R Z7598 u83 83),(R Z401 u104 104)⟩,⟨Z1475,Z5436,Z1475,Z1475⟩,⟨Z2300,(R Z6809 u83 83),Z2300,Z2300⟩,⟨Z3445,(R (R (R Z7243 u74 74) u89 89) u118 118),Z3445,Z3445⟩⟩,⟨⟨Z654,Z4658,(R Z7695 u89 89),Z654⟩,⟨(R u32 Z1634 32),Z6130,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R Z6906 u74 74) u89 89),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3683,(R Z7330 u83 83),Z3683,Z3683⟩⟩,⟨⟨Z989,Z4922,Z7794,Z989⟩,⟨Z1871,(R Z6388 u82 82),Z1871,Z1871⟩,⟨Z2979,(R Z7049 u74 74),Z2979,Z2979⟩,⟨Z3978,(R Z7421 u83 83),Z3978,Z3978⟩⟩⟩,⟨⟨⟨Z263,Z4250,(R Z7536 u82 82),Z263⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5203,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6748 u74 74),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3222,(R (R Z7175 u74 74) u83 83),Z3222,Z3222⟩⟩,⟨⟨Z519,Z4482,(R (R Z7625 u83 83) u118 118),Z519⟩,⟨(R (R Z1518 u85 85) u89 89),Z5658,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2339,(R Z6832 u89 89),Z2339,Z2339⟩,⟨Z3500,(R (R Z7267 u74 74) u118 118),Z3500,Z3500⟩⟩,⟨⟨Z694,Z4708,(R Z7715 u89 89),Z694⟩,⟨(R u96 Z1653 96),(R Z6202 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2724 113),(R Z6951 u82 82),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3741,(R (R Z7348 u89 89) u118 118),Z3741,Z3741⟩⟩,⟨⟨Z1100,Z4996,Z1100,Z1100⟩,⟨Z1934,(R (R Z6476 u85 85) u118 118),Z1934,Z1934⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7071 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4038,(R Z7441 u89 89),Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4098,Z7484,(R (R u65 Z34 65) u67 67)⟩,⟨Z1167,Z5071,Z1167,Z1167⟩,⟨(R (R Z2024 u104 104) u111 111),Z6556,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3081,(R Z7098 u83 83),Z3081,Z3081⟩⟩,⟨⟨Z309,Z4334,(R Z7563 u82 82),Z309⟩,⟨(R Z1409 u89 89),Z5240,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2235,Z6775,Z2235,Z2235⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7206 u74 74) u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z586,Z4546,(R Z7648 u85 85),Z586⟩,⟨(R u96 Z1560 96),(R Z5974 u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2404 48),(R Z6858 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3572,Z7298,Z3572,Z3572⟩⟩,⟨⟨Z761,Z4768,Z7745,Z761⟩,⟨(R Z1762 u114 114),(R Z6294 u82 82),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2822,(R Z6978 u85 85),Z2822,Z2822⟩,⟨Z3854,Z7380,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z4154,(R (R Z7504 u82 82) u85 85),(R u3 Z146 3)⟩,⟨(R u32 Z1215 32),Z5133,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6680 u118 118),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3135,(R Z7121 u89 89),Z3135,Z3135⟩⟩,⟨⟨(R Z352 u67 67),Z4390,(R (R Z7585 u83 83) u89 89),(R Z352 u67 67)⟩,⟨(R u96 Z1444 96),Z5280,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),(R (R Z6795 u82 82) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3395,(R (R Z7225 u74 74) u83 83),Z3395,Z3395⟩⟩,⟨⟨Z628,Z4622,(R Z7671 u85 85),Z628⟩,⟨(R u96 Z1601 96),Z6062,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2469 48),Z6886,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3656,(R Z7316 u82 82),Z3656,Z3656⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4862,Z7773,(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1844 u52 52),(R Z6362 u82 82),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2930 113),Z7006,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3876,(R Z7403 u82 82),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4210,(R Z7522 u82 82),(R Z190 u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5173,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2146,Z6732,Z2146,Z2146⟩,⟨Z3179,(R Z7147 u118 118),Z3179,Z3179⟩⟩,⟨⟨(R u65 Z443 65),Z4444,(R Z7604 u83 83),(R u65 Z443 65)⟩,⟨Z1483,Z5501,Z1483,Z1483⟩,⟨Z2306,(R Z6817 u83 83),Z2306,Z2306⟩,⟨Z3451,(R Z7248 u74 74),Z3451,Z3451⟩⟩,⟨⟨Z666,Z4674,(R (R Z7700 u89 89) u118 118),Z666⟩,⟨(R u32 Z1639 32),Z6159,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6915 u74 74),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3703,(R Z7334 u85 85),Z3703,Z3703⟩⟩,⟨⟨(R Z1014 u52 52),Z4927,Z7817,(R Z1014 u52 52)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6397 u82 82),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2991,(R Z7054 u82 82),Z2991,Z2991⟩,⟨Z3990,(R Z7425 u85 85),Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z275,Z4262,(R (R Z7541 u82 82) u118 118),Z275⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5212,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2204,(R (R Z6753 u74 74) u89 89),Z2204,Z2204⟩,⟨Z3234,(R Z7179 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z531,Z4494,(R Z7629 u83 83),Z531⟩,⟨(R u32 Z1522 32),Z5720,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z6837 u89 89),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3517,(R Z7274 u74 74),Z3517,Z3517⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4722,(R (R Z7726 u89 89) u118 118),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1657 96),(R Z6223 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u50 Z2747 50),(R Z6956 u82 82),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3760,Z7353,Z3760,Z3760⟩⟩,⟨⟨Z1105,Z5016,Z1105,Z1105⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z6500 u89 89),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨Z3035,(R Z7077 u118 118),Z3035,Z3035⟩,⟨Z4054,Z7445,Z4054,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4114,(R (R Z7491 u82 82) u83 83),(R (R Z87 u74 74) u82 82)⟩,⟨Z1194,Z5083,Z1194,Z1194⟩,⟨(R Z2029 u111 111),Z6562,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u116 Z3098 116),(R Z7106 u83 83),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z328,Z4346,(R (R (R Z7567 u83 83) u85 85) u89 89),Z328⟩,⟨Z1413,Z5253,Z1413,Z1413⟩,⟨(R Z2241 u111 111),(R Z6779 u82 82),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3326,(R (R Z7211 u74 74) u82 82),Z3326,Z3326⟩⟩,⟨⟨Z591,Z4574,(R Z7652 u85 85),Z591⟩,⟨(R u32 Z1573 32),Z6002,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2408 48),(R Z6864 u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3595,Z7303,Z3595,Z3595⟩⟩,⟨⟨Z771,Z4773,Z7750,Z771⟩,⟨(R u3 Z1774 3),Z6314,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R Z2834 u115 115),(R (R Z6987 u89 89) u118 118),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3861,(R Z7390 u118 118),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z161,Z4166,(R (R Z7509 u82 82) u85 85),Z161⟩,⟨(R u32 Z1221 32),Z5141,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,Z6698,Z2110,Z2110⟩,⟨Z3152,Z7128,Z3152,Z3152⟩⟩,⟨⟨Z374,Z4400,(R Z7589 u83 83),Z374⟩,⟨(R u96 Z1451 96),Z5303,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),(R Z6799 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3415,(R (R Z7229 u74 74) u85 85),Z3415,Z3415⟩⟩,⟨⟨Z645,Z4630,(R Z7684 u85 85),Z645⟩,⟨(R u96 Z1605 96),Z6110,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 (R (R (R Z2487 u104 104) u110 110) u111 111) 112),Z6891,(R u112 (R (R (R Z2487 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2487 u104 104) u110 110) u111 111) 112)⟩,⟨Z3663,(R (R Z7321 u83 83) u89 89),Z3663,Z3663⟩⟩,⟨⟨(R u50 Z898 50),Z4907,Z7780,(R u50 Z898 50)⟩,⟨(R u116 Z1852 116),(R Z6367 u82 82),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u50 Z2957 50),(R Z7027 u118 118),(R u50 Z2957 50),(R u50 Z2957 50)⟩,⟨Z3880,(R Z7409 u82 82),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4228,(R Z7527 u82 82),(R u65 Z225 65)⟩,⟨Z1309,Z5184,Z1309,Z1309⟩,⟨Z2164,(R Z6737 u89 89),Z2164,Z2164⟩,⟨Z3184,Z7154,Z3184,Z3184⟩⟩,⟨⟨Z471,Z4452,(R Z7609 u83 83),Z471⟩,⟨Z1489,Z5537,Z1489,Z1489⟩,⟨Z2312,(R Z6821 u85 85),Z2312,Z2312⟩,⟨Z3456,(R Z7254 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z670,Z4682,(R Z7704 u89 89),Z670⟩,⟨(R u96 Z1645 96),(R (R Z6178 u74 74) u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u116 Z2673 116),(R Z6934 u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3708,(R Z7339 u85 85),Z3708,Z3708⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4931,(R Z7846 u118 118),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1911,(R Z6414 u83 83),Z1911,Z1911⟩,⟨(R Z2997 u114 114),Z7058,(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z4006,(R Z7430 u85 85),Z4006,Z4006⟩⟩⟩,⟨⟨⟨Z287,Z4282,(R Z7545 u82 82),Z287⟩,⟨Z1369,Z5216,Z1369,Z1369⟩,⟨Z2212,(R Z6760 u74 74),Z2212,Z2212⟩,⟨Z3250,(R Z7184 u74 74),Z3250,Z3250⟩⟩,⟨⟨Z545,Z4506,(R (R Z7633 u85 85) u89 89),Z545⟩,⟨(R u32 Z1532 32),Z5743,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2349 48),Z6841,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3524,(R (R Z7284 u74 74) u118 118),Z3524,Z3524⟩⟩,⟨⟨Z724,Z4734,(R Z7731 u89 89),Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6246 u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u50 Z2753 50),(R Z6961 u83 83),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3764,Z7359,Z3764,Z3764⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5059,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1977,(R Z6522 u89 89),Z1977,Z1977⟩,⟨(R Z3047 u115 115),(R (R Z7083 u82 82) u85 85),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z4064,Z7452,Z4064,Z4064⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4078,Z7459,(R u65 Z22 65)⟩,⟨Z1148,Z5064,Z1148,Z1148⟩,⟨Z1996,Z6536,Z1996,Z1996⟩,⟨Z3055,(R Z7088 u82 82),Z3055,Z3055⟩⟩,⟨⟨Z294,Z4302,(R Z7551 u82 82),Z294⟩,⟨Z1378,Z5226,Z1378,Z1378⟩,⟨Z2219,(R Z6766 u83 83),Z2219,Z2219⟩,⟨(R Z3261 u111 111),(R Z7199 u74 74),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z559 u67 67),Z4526,(R (R Z7639 u85 85) u89 89),(R Z559 u67 67)⟩,⟨(R u96 Z1547 96),Z5800,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2360 48),Z6847,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3543,(R Z7290 u74 74),Z3543,Z3543⟩⟩,⟨⟨Z739,Z4740,Z7737,Z739⟩,⟨(R u50 Z1726 50),(R Z6274 u118 118),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z2797,(R Z6970 u83 83),Z2797,Z2797⟩,⟨Z3825,Z7367,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4130,(R (R Z7497 u82 82) u83 83),(R u3 (R u1 Z99 1) 3)⟩,⟨(R (R Z1200 u83 83) u85 85),Z5104,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2041 48),Z6592,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3115,(R (R Z7113 u85 85) u118 118),Z3115,Z3115⟩⟩,⟨⟨Z336,Z4362,(R (R Z7577 u83 83) u85 85),Z336⟩,⟨(R u32 Z1424 32),Z5262,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2249 48),Z6786,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3339,(R (R Z7217 u74 74) u83 83),Z3339,Z3339⟩⟩,⟨⟨(R Z612 u74 74),Z4594,(R Z7659 u85 85),(R Z612 u74 74)⟩,⟨(R u32 Z1578 32),(R Z6034 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2457 48),(R Z6875 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3617,(R (R Z7308 u82 82) u85 85),Z3617,Z3617⟩⟩,⟨⟨Z777,Z4779,(R Z7760 u118 118),Z777⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z6349 u82 82) u83 83),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R Z2865 u52 52),Z6994,(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3868,Z7396,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z182,Z4190,(R (R Z7514 u82 82) u89 89),Z182⟩,⟨(R u96 Z1238 96),Z5146,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2134,(R Z6718 u83 83),Z2134,Z2134⟩,⟨Z3157,Z7135,Z3157,Z3157⟩⟩,⟨⟨Z380,Z4418,(R Z7595 u83 83),Z380⟩,⟨Z1463,Z5342,Z1463,Z1463⟩,⟨(R u112 Z2287 112),(R Z6805 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3436,(R (R Z7238 u74 74) u89 89),Z3436,Z3436⟩⟩,⟨⟨Z651,Z4650,(R (R Z7692 u89 89) u118 118),Z651⟩,⟨(R u32 Z1628 32),(R Z6126 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2519 113),(R (R Z6903 u74 74) u82 82),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3672,(R (R Z7327 u83 83) u118 118),Z3672,Z3672⟩⟩,⟨⟨(R u3 Z944 3),Z4915,(R Z7790 u118 118),(R u3 Z944 3)⟩,⟨(R u116 Z1860 116),(R (R Z6381 u82 82) u118 118),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u50 Z2964 50),(R Z7043 u74 74),(R u50 Z2964 50),(R u50 Z2964 50)⟩,⟨Z3886,(R Z7416 u83 83),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z247,Z4238,(R Z7532 u82 82),Z247⟩,⟨Z1316,Z5198,Z1316,Z1316⟩,⟨(R (R Z2185 u74 74) u110 110),Z6745,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R (R Z3208 u110 110) u118 118),Z7167,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4470,(R Z7617 u83 83),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5603,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2318,(R Z6829 u89 89),Z2318,Z2318⟩,⟨Z3465,(R Z7262 u74 74),Z3465,Z3465⟩⟩,⟨⟨Z680,Z4698,(R Z7711 u89 89),Z680⟩,⟨(R u96 Z1650 96),(R Z6193 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R Z6948 u82 82) u89 89),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3733,(R Z7344 u89 89),Z3733,Z3733⟩⟩,⟨⟨Z1095,Z4981,Z7852,Z1095⟩,⟨Z1928,(R (R Z6450 u85 85) u89 89),Z1928,Z1928⟩,⟨Z3009,(R Z7068 u82 82),Z3009,Z3009⟩,⟨Z4026,(R Z7437 u89 89),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4090,Z7473,(R u65 Z30 65)⟩,⟨Z1160,Z5068,Z1160,Z1160⟩,⟨Z2016,Z6542,Z2016,Z2016⟩,⟨(R Z3077 u52 52),(R Z7094 u82 82),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z300,Z4322,(R (R Z7560 u82 82) u118 118),Z300⟩,⟨Z1396,Z5236,Z1396,Z1396⟩,⟨Z2229,Z6770,Z2229,Z2229⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7203 u74 74) u82 82) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z564 u67 67),Z4536,(R Z7644 u85 85),(R Z564 u67 67)⟩,⟨(R u96 Z1557 96),Z5954,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2364 48),Z6853,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3559,(R Z7295 u85 85),Z3559,Z3559⟩⟩,⟨⟨Z747,Z4757,Z7741,Z747⟩,⟨(R Z1759 u114 114),Z6287,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2815,(R Z6974 u85 85),Z2815,Z2815⟩,⟨Z3831,(R Z7372 u118 118),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4146,(R (R (R Z7501 u82 82) u85 85) u89 89),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u32 Z1209 32),Z5120,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2050 48),Z6641,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3132,(R Z7118 u89 89),Z3132,Z3132⟩⟩,⟨⟨(R Z348 u67 67),Z4378,(R (R Z7581 u83 83) u89 89),(R Z348 u67 67)⟩,⟨(R u32 Z1431 32),Z5266,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2259 48),Z6792,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3380,(R (R (R Z7222 u74 74) u83 83) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z618,Z4610,(R Z7666 u85 85),Z618⟩,⟨(R u32 Z1582 32),(R Z6048 u82 82),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2464 48),Z6880,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3639,(R Z7312 u82 82),Z3639,Z3639⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4831,Z7768,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1822,(R (R Z6357 u82 82) u89 89),Z1822,Z1822⟩,⟨(R u113 Z2921 113),Z7001,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3873,(R (R Z7400 u82 82) u89 89),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z187,Z4200,(R (R Z7519 u82 82) u89 89),Z187⟩,⟨(R u96 Z1245 96),Z5160,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2143,Z6724,Z2143,Z2143⟩,⟨Z3167,Z7141,Z3167,Z3167⟩⟩,⟨⟨(R Z403 u104 104),Z4434,(R (R Z7600 u83 83) u118 118),(R Z403 u104 104)⟩,⟨Z1476,Z5441,Z1476,Z1476⟩,⟨Z2301,(R Z6811 u83 83),Z2301,Z2301⟩,⟨Z3446,(R (R Z7244 u74 74) u89 89),Z3446,Z3446⟩⟩,⟨⟨Z658,Z4662,(R Z7696 u89 89),Z658⟩,⟨(R u32 Z1636 32),Z6136,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R (R Z6912 u74 74) u118 118),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3684,(R Z7331 u83 83),Z3684,Z3684⟩⟩,⟨⟨Z990,Z4923,Z7796,Z990⟩,⟨Z1873,(R Z6389 u82 82),Z1873,Z1873⟩,⟨Z2984,(R Z7050 u74 74),Z2984,Z2984⟩,⟨Z3982,(R Z7422 u83 83),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z267,Z4254,(R Z7537 u82 82),Z267⟩,⟨(R (R Z1355 u82 82) u89 89),Z5206,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2189,(R Z6749 u74 74),Z2189,Z2189⟩,⟨Z3223,(R (R Z7176 u74 74) u85 85),Z3223,Z3223⟩⟩,⟨⟨Z522,Z4486,(R (R Z7626 u83 83) u118 118),Z522⟩,⟨Z1519,Z5694,Z1519,Z1519⟩,⟨Z2340,(R (R Z6834 u89 89) u118 118),Z2340,Z2340⟩,⟨Z3510,(R Z7268 u74 74),Z3510,Z3510⟩⟩,⟨⟨Z695,Z4710,(R Z7716 u89 89),Z695⟩,⟨(R u96 Z1654 96),(R Z6205 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z6952 u82 82),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3756,(R Z7349 u89 89),Z3756,Z3756⟩⟩,⟨⟨Z1101,Z5002,Z1101,Z1101⟩,⟨Z1946,(R Z6484 u85 85),Z1946,Z1946⟩,⟨Z3028,Z7073,Z3028,Z3028⟩,⟨Z4046,(R Z7442 u89 89),Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4102,Z7485,(R u65 Z62 65)⟩,⟨Z1172,Z5072,Z1172,Z1172⟩,⟨(R (R Z2025 u104 104) u111 111),Z6557,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u116 Z3086 116),(R (R Z7102 u83 83) u118 118),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z310,Z4338,(R Z7564 u82 82),Z310⟩,⟨(R (R Z1410 u83 83) u89 89),Z5241,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R Z2236 u111 111),Z6776,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7207 u74 74) u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z587,Z4550,(R Z7649 u85 85),Z587⟩,⟨(R u96 Z1561 96),(R Z5978 u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2405 48),Z6859,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3575,Z7299,Z3575,Z3575⟩⟩,⟨⟨Z762,Z4769,Z7746,Z762⟩,⟨(R Z1763 u114 114),(R Z6298 u83 83),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2823,(R Z6981 u85 85),Z2823,Z2823⟩,⟨Z3858,Z7381,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z158,Z4158,(R (R Z7505 u82 82) u85 85),Z158⟩,⟨(R u32 Z1216 32),Z5138,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6684 u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3141,(R (R Z7123 u89 89) u118 118),Z3141,Z3141⟩⟩,⟨⟨Z353,Z4392,(R (R Z7586 u83 83) u89 89),Z353⟩,⟨(R u96 Z1445 96),Z5287,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),(R Z6796 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3397,(R (R Z7226 u74 74) u83 83),Z3397,Z3397⟩⟩,⟨⟨Z634,Z4624,(R Z7672 u85 85),Z634⟩,⟨(R u96 Z1602 96),Z6065,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2471 48),(R Z6887 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3658,(R Z7317 u82 82),Z3658,Z3658⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4863,Z7775,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1846,(R Z6364 u82 82),Z1846,Z1846⟩,⟨(R u113 Z2933 113),Z7007,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3877,(R Z7404 u82 82),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4212,(R Z7523 u82 82),(R Z191 u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5176,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2156,(R Z6734 u82 82),Z2156,Z2156⟩,⟨Z3180,Z7148,Z3180,Z3180⟩⟩,⟨⟨(R u65 Z447 65),Z4446,(R Z7605 u83 83),(R u65 Z447 65)⟩,⟨Z1484,Z5528,Z1484,Z1484⟩,⟨Z2308,(R (R Z6818 u85 85) u89 89),Z2308,Z2308⟩,⟨Z3452,(R Z7250 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z667,Z4676,(R Z7701 u89 89),Z667⟩,⟨(R u32 Z1642 32),Z6162,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z6919 u83 83),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3704,(R Z7335 u85 85),Z3704,Z3704⟩⟩,⟨⟨(R Z1015 u52 52),Z4928,Z7828,(R Z1015 u52 52)⟩,⟨Z1899,(R Z6409 u83 83),Z1899,Z1899⟩,⟨(R Z2993 u114 114),(R Z7055 u83 83),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3994,(R Z7426 u85 85),Z3994,Z3994⟩⟩⟩,⟨⟨⟨Z276,Z4266,(R Z7542 u82 82),Z276⟩,⟨(R (R Z1359 u74 74) u82 82),Z5213,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2205,(R Z6754 u74 74),Z2205,Z2205⟩,⟨Z3235,(R Z7180 u74 74),Z3235,Z3235⟩⟩,⟨⟨Z539,Z4496,(R Z7630 u83 83),Z539⟩,⟨(R u32 Z1523 32),Z5727,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6838 u89 89),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3519,(R Z7275 u74 74),Z3519,Z3519⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4726,(R Z7727 u89 89),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1658 96),(R Z6237 u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2748,(R Z6958 u82 82),Z2748,Z2748⟩,⟨Z3761,Z7354,Z3761,Z3761⟩⟩,⟨⟨Z1114,Z5055,Z1114,Z1114⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6502 u89 89),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3037,Z7078,Z3037,Z3037⟩,⟨Z4056,Z7446,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4118,(R (R Z7492 u82 82) u83 83),(R u3 (R u1 Z89 1) 3)⟩,⟨(R (R Z1195 u83 83) u85 85),Z5089,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2032 48),Z6574,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3101,(R (R Z7107 u85 85) u89 89),Z3101,Z3101⟩⟩,⟨⟨Z329,Z4350,(R (R Z7568 u83 83) u85 85),Z329⟩,⟨(R u32 Z1414 32),Z5258,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2242,(R Z6781 u85 85),Z2242,Z2242⟩,⟨Z3328,(R (R Z7212 u74 74) u82 82),Z3328,Z3328⟩⟩,⟨⟨Z599,Z4578,(R Z7653 u85 85),Z599⟩,⟨(R u32 Z1574 32),(R Z6012 u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2409 48),Z6865,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3613,Z7304,Z3613,Z3613⟩⟩,⟨⟨(R Z772 u111 111),Z4774,Z7751,(R Z772 u111 111)⟩,⟨(R u3 Z1783 3),Z6316,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R Z2835 u115 115),(R Z6989 u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3862,(R Z7391 u118 118),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z178,Z4170,(R (R Z7510 u82 82) u85 85),Z178⟩,⟨(R u96 Z1229 96),Z5142,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2115,Z6704,Z2115,Z2115⟩,⟨Z3153,Z7129,Z3153,Z3153⟩⟩,⟨⟨Z375,Z4402,(R Z7590 u83 83),Z375⟩,⟨(R u96 Z1452 96),Z5304,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),(R (R Z6801 u82 82) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3418,(R (R Z7231 u74 74) u85 85),Z3418,Z3418⟩⟩,⟨⟨Z646,Z4634,(R Z7685 u85 85),Z646⟩,⟨(R u96 Z1606 96),Z6111,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2515 113),(R Z6896 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3665,(R Z7322 u83 83),Z3665,Z3665⟩⟩,⟨⟨(R u50 Z901 50),Z4908,Z7781,(R u50 Z901 50)⟩,⟨Z1853,(R Z6368 u82 82),Z1853,Z1853⟩,⟨Z2958,(R Z7030 u118 118),Z2958,Z2958⟩,⟨Z3881,(R Z7410 u82 82),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4230,(R Z7528 u82 82),(R u65 Z227 65)⟩,⟨Z1312,Z5185,Z1312,Z1312⟩,⟨Z2165,Z6738,Z2165,Z2165⟩,⟨Z3191,Z7155,Z3191,Z3191⟩⟩,⟨⟨Z472,Z4454,(R Z7611 u83 83),Z472⟩,⟨Z1490,Z5540,Z1490,Z1490⟩,⟨Z2313,(R Z6822 u85 85),Z2313,Z2313⟩,⟨Z3460,(R Z7256 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z671,Z4686,(R Z7705 u89 89),Z671⟩,⟨(R u96 Z1646 96),(R (R Z6180 u74 74) u82 82),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u116 Z2674 116),(R Z6935 u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3716,(R Z7340 u85 85),Z3716,Z3716⟩⟩,⟨⟨Z1044,Z4932,(R Z7847 u118 118),Z1044⟩,⟨Z1920,(R Z6422 u83 83),Z1920,Z1920⟩,⟨(R Z2998 u114 114),Z7060,(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z4010,(R Z7433 u85 85),Z4010,Z4010⟩⟩⟩,⟨⟨⟨Z288,Z4286,(R (R Z7547 u82 82) u118 118),Z288⟩,⟨Z1371,Z5217,Z1371,Z1371⟩,⟨Z2213,(R Z6761 u74 74),Z2213,Z2213⟩,⟨Z3252,(R Z7185 u74 74),Z3252,Z3252⟩⟩,⟨⟨Z548,Z4510,(R (R Z7634 u85 85) u89 89),Z548⟩,⟨(R u32 Z1533 32),Z5744,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2350 48),(R Z6843 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3525,(R (R Z7285 u74 74) u118 118),Z3525,Z3525⟩⟩,⟨⟨Z735,Z4735,(R Z7732 u89 89),Z735⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6253,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2754,(R Z6962 u83 83),Z2754,Z2754⟩,⟨Z3820,Z7360,Z3820,Z3820⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5060,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1988,(R Z6524 u89 89),Z1988,Z1988⟩,⟨(R Z3049 u115 115),(R (R Z7084 u82 82) u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z4066,Z7453,Z4066,Z4066⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4080,Z7460,(R u65 Z23 65)⟩,⟨Z1149,Z5065,Z1149,Z1149⟩,⟨Z2001,Z6538,Z2001,Z2001⟩,⟨Z3056,(R (R Z7090 u82 82) u118 118),Z3056,Z3056⟩⟩,⟨⟨Z295,Z4310,(R (R Z7557 u82 82) u118 118),Z295⟩,⟨Z1380,Z5228,Z1380,Z1380⟩,⟨Z2223,(R Z6767 u85 85),Z2223,Z2223⟩,⟨(R Z3262 u111 111),(R Z7200 u74 74),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R Z560 u67 67),Z4530,(R (R Z7640 u85 85) u89 89),(R Z560 u67 67)⟩,⟨(R u96 Z1548 96),Z5883,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2361 48),Z6848,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3553,(R Z7291 u74 74),Z3553,Z3553⟩⟩,⟨⟨Z740,Z4741,Z7738,Z740⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6276 u118 118),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2807,(R (R Z6971 u85 85) u89 89),Z2807,Z2807⟩,⟨Z3828,Z7368,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4134,(R (R Z7498 u82 82) u83 83),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1201,Z5110,Z1201,Z1201⟩,⟨(R u48 Z2045 48),Z6602,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3121,(R Z7114 u85 85),Z3121,Z3121⟩⟩,⟨⟨Z341,Z4366,(R (R Z7578 u83 83) u89 89),Z341⟩,⟨(R u32 Z1425 32),Z5263,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2253 48),(R Z6788 u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3372,(R (R Z7218 u74 74) u83 83),Z3372,Z3372⟩⟩,⟨⟨(R Z614 u74 74),Z4596,(R Z7660 u85 85),(R Z614 u74 74)⟩,⟨(R u32 Z1579 32),Z6039,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2458 48),(R Z6876 u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3618,(R (R Z7309 u82 82) u89 89),Z3618,Z3618⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4782,(R Z7762 u118 118),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6350 u82 82) u83 83),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R Z2866 u52 52),(R Z6996 u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3869,Z7397,Z3869,Z3869⟩⟩⟩,⟨⟨⟨Z184,Z4194,(R (R Z7515 u82 82) u89 89),Z184⟩,⟨(R u96 Z1241 96),Z5147,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2135,(R Z6720 u89 89),Z2135,Z2135⟩,⟨Z3158,Z7136,Z3158,Z3158⟩⟩,⟨⟨Z382,Z4422,(R Z7596 u83 83),Z382⟩,⟨Z1466,Z5368,Z1466,Z1466⟩,⟨Z2292,(R (R Z6807 u83 83) u89 89),Z2292,Z2292⟩,⟨Z3437,(R (R Z7239 u74 74) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z652,Z4652,(R Z7693 u89 89),Z652⟩,⟨(R u32 Z1629 32),(R Z6127 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2520 113),(R (R Z6904 u74 74) u83 83),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3675,(R Z7328 u83 83),Z3675,Z3675⟩⟩,⟨⟨(R u3 Z953 3),Z4916,Z7791,(R u3 Z953 3)⟩,⟨(R u116 Z1864 116),(R (R Z6382 u82 82) u118 118),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2965,(R Z7046 u74 74),Z2965,Z2965⟩,⟨Z3974,(R (R Z7418 u83 83) u118 118),Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z261,Z4242,(R (R Z7534 u82 82) u118 118),Z261⟩,⟨Z1317,Z5200,Z1317,Z1317⟩,⟨(R Z2186 u74 74),Z6746,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R (R Z3210 u110 110) u118 118),Z7169,(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z512,Z4474,(R (R Z7623 u83 83) u118 118),Z512⟩,⟨(R Z1515 u89 89),Z5606,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2319,(R Z6830 u89 89),Z2319,Z2319⟩,⟨Z3467,(R Z7263 u74 74),Z3467,Z3467⟩⟩,⟨⟨Z692,Z4702,(R (R Z7713 u89 89) u118 118),Z692⟩,⟨(R u96 Z1651 96),(R Z6194 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2718 113),(R Z6949 u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3735,(R Z7345 u89 89),Z3735,Z3735⟩⟩,⟨⟨Z1096,Z4985,Z1096,Z1096⟩,⟨Z1930,(R Z6456 u85 85),Z1930,Z1930⟩,⟨Z3018,(R Z7069 u83 83),Z3018,Z3018⟩,⟨Z4028,(R (R Z7439 u89 89) u118 118),Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4094,(R Z7480 u118 118),(R u65 Z31 65)⟩,⟨Z1161,Z5069,Z1161,Z1161⟩,⟨Z2019,Z6544,Z2019,Z2019⟩,⟨(R Z3078 u52 52),(R (R Z7096 u83 83) u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u3 Z305 3),Z4326,(R Z7561 u82 82),(R u3 Z305 3)⟩,⟨(R (R Z1407 u83 83) u89 89),Z5237,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2230,Z6772,Z2230,Z2230⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z565,Z4538,(R Z7645 u85 85),Z565⟩,⟨(R u96 Z1558 96),Z5955,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2402 48),Z6854,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3560,(R Z7296 u89 89),Z3560,Z3560⟩⟩,⟨⟨Z748,Z4758,(R Z7743 u118 118),Z748⟩,⟨Z1760,Z6290,Z1760,Z1760⟩,⟨Z2817,(R Z6975 u85 85),Z2817,Z2817⟩,⟨Z3832,Z7376,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4148,(R (R Z7502 u82 82) u85 85),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1210 32),Z5122,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2083,Z6644,Z2083,Z2083⟩,⟨Z3133,(R Z7119 u89 89),Z3133,Z3133⟩⟩,⟨⟨(R Z349 u67 67),Z4382,(R (R (R Z7583 u83 83) u89 89) u118 118),(R Z349 u67 67)⟩,⟨(R u32 Z1432 32),Z5267,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2260 48),(R (R Z6793 u82 82) u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3392,(R (R Z7223 u74 74) u83 83),Z3392,Z3392⟩⟩,⟨⟨Z621,Z4614,(R (R Z7668 u85 85) u118 118),Z621⟩,⟨(R u96 Z1599 96),(R Z6058 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2466 48),Z6882,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3644,(R Z7313 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4854,Z7769,(R u112 (R u96 Z813 96) 112)⟩,⟨Z1825,(R (R Z6358 u82 82) u89 89),Z1825,Z1825⟩,⟨(R u113 Z2924 113),Z7002,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3874,(R Z7401 u82 82),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4202,(R (R Z7520 u82 82) u89 89),(R Z188 u67 67)⟩,⟨(R u96 Z1247 96),Z5163,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2144,Z6727,Z2144,Z2144⟩,⟨Z3175,Z7142,Z3175,Z3175⟩⟩,⟨⟨(R Z404 u104 104),Z4438,(R Z7601 u83 83),(R Z404 u104 104)⟩,⟨Z1477,Z5459,Z1477,Z1477⟩,⟨Z2304,(R (R Z6813 u83 83) u118 118),Z2304,Z2304⟩,⟨Z3447,(R (R Z7245 u74 74) u89 89),Z3447,Z3447⟩⟩,⟨⟨Z660,Z4666,(R Z7697 u89 89),Z660⟩,⟨(R u32 Z1637 32),(R Z6150 u118 118),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6913 u74 74),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3699,(R (R Z7332 u85 85) u89 89),Z3699,Z3699⟩⟩,⟨⟨Z992,Z4924,(R Z7809 u118 118),Z992⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6390 u82 82),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2985,(R Z7052 u74 74),Z2985,Z2985⟩,⟨Z3984,(R (R Z7423 u85 85) u89 89),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4258,(R Z7538 u82 82),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5208,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2200,(R (R Z6750 u74 74) u82 82),Z2200,Z2200⟩,⟨Z3228,(R (R Z7177 u74 74) u89 89),Z3228,Z3228⟩⟩,⟨⟨(R u3 Z529 3),Z4490,(R Z7627 u83 83),(R u3 Z529 3)⟩,⟨(R u32 Z1520 32),Z5696,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2341,(R Z6835 u89 89),Z2341,Z2341⟩,⟨Z3514,(R Z7270 u74 74),Z3514,Z3514⟩⟩,⟨⟨Z697,Z4714,(R Z7717 u89 89),Z697⟩,⟨(R u96 Z1655 96),(R Z6221 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u50 Z2745 50),(R (R Z6954 u82 82) u118 118),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3758,(R Z7350 u89 89),Z3758,Z3758⟩⟩,⟨⟨Z1102,Z5007,Z1102,Z1102⟩,⟨Z1950,(R Z6494 u89 89),Z1950,Z1950⟩,⟨Z3031,Z7074,Z3031,Z3031⟩,⟨Z4050,(R Z7443 u89 89),Z4050,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4106,(R (R (R Z7489 u82 82) u83 83) u85 85),(R u65 Z65 65)⟩,⟨Z1173,Z5077,Z1173,Z1173⟩,⟨(R (R Z2027 u104 104) u111 111),Z6558,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u116 Z3087 116),(R Z7103 u83 83),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u3 Z317 3),Z4342,(R Z7565 u82 82),(R u3 Z317 3)⟩,⟨(R Z1411 u83 83),Z5242,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R Z2237 u111 111),Z6777,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7208 u74 74) u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z588,Z4562,(R Z7650 u85 85),Z588⟩,⟨Z1570,(R Z5986 u89 89),Z1570,Z1570⟩,⟨(R u48 Z2406 48),Z6860,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3589,Z7300,Z3589,Z3589⟩⟩,⟨⟨Z764,Z4770,Z7747,Z764⟩,⟨Z1765,(R Z6306 u89 89),Z1765,Z1765⟩,⟨Z2827,(R Z6982 u89 89),Z2827,Z2827⟩,⟨Z3859,Z7382,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z159,Z4162,(R (R (R Z7507 u82 82) u85 85) u118 118),Z159⟩,⟨(R u32 Z1218 32),Z5139,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6686 u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3147,(R Z7124 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z354,Z4394,(R (R Z7587 u83 83) u89 89),Z354⟩,⟨(R u96 Z1446 96),Z5293,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),(R Z6797 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3399,(R (R (R Z7227 u74 74) u85 85) u89 89),Z3399,Z3399⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4626,(R (R Z7681 u85 85) u118 118),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),(R Z6081 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2482 112),(R Z6889 u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3660,(R Z7318 u82 82),Z3660,Z3660⟩⟩,⟨⟨Z894,Z4904,Z7778,Z894⟩,⟨(R u116 Z1847 116),(R Z6365 u82 82),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2936 113),Z7008,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3878,(R (R Z7406 u82 82) u118 118),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4222,(R Z7524 u82 82),(R Z192 u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5178,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2159,(R Z6735 u83 83),Z2159,Z2159⟩,⟨Z3181,Z7151,Z3181,Z3181⟩⟩,⟨⟨(R u65 Z450 65),Z4448,(R (R Z7607 u83 83) u118 118),(R u65 Z450 65)⟩,⟨Z1485,Z5531,Z1485,Z1485⟩,⟨Z2310,(R Z6819 u85 85),Z2310,Z2310⟩,⟨Z3454,(R (R Z7252 u74 74) u118 118),Z3454,Z3454⟩⟩,⟨⟨Z668,Z4678,(R Z7702 u89 89),Z668⟩,⟨(R u96 Z1643 96),Z6166,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 Z2671 116),Z6923,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3706,(R Z7336 u85 85),Z3706,Z3706⟩⟩,⟨⟨(R u116 Z1034 116),Z4929,Z7830,(R u116 Z1034 116)⟩,⟨Z1900,(R Z6410 u83 83),Z1900,Z1900⟩,⟨(R Z2994 u114 114),(R Z7056 u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3998,(R Z7427 u85 85),Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z284,Z4270,(R Z7543 u82 82),Z284⟩,⟨Z1360,Z5214,Z1360,Z1360⟩,⟨Z2206,(R Z6755 u74 74),Z2206,Z2206⟩,⟨Z3236,(R Z7181 u74 74),Z3236,Z3236⟩⟩,⟨⟨Z541,Z4498,(R Z7631 u83 83),Z541⟩,⟨(R u32 Z1530 32),Z5733,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6839,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3521,(R Z7276 u74 74),Z3521,Z3521⟩⟩,⟨⟨(R Z721 u110 110),Z4730,(R Z7728 u89 89),(R Z721 u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6238 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2749,(R (R Z6959 u83 83) u85 85),Z2749,Z2749⟩,⟨Z3762,Z7355,Z3762,Z3762⟩⟩,⟨⟨Z1121,Z5057,Z1121,Z1121⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R Z6514 u89 89) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z3044,Z7081,Z3044,Z3044⟩,⟨Z4058,(R Z7448 u118 118),Z4058,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4122,(R (R Z7493 u82 82) u83 83),(R u3 (R u1 Z90 1) 3)⟩,⟨(R (R Z1196 u83 83) u85 85),Z5091,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2035 48),Z6576,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3105,(R Z7108 u85 85),Z3105,Z3105⟩⟩,⟨⟨Z330,Z4352,(R (R Z7569 u83 83) u85 85),Z330⟩,⟨(R u32 Z1418 32),Z5259,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2243 48),(R Z6782 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3333,(R (R Z7213 u74 74) u82 82),Z3333,Z3333⟩⟩,⟨⟨Z600,Z4582,(R (R Z7655 u85 85) u118 118),Z600⟩,⟨(R u32 Z1575 32),Z6018,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2410 48),Z6866,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3614,Z7305,Z3614,Z3614⟩⟩,⟨⟨(R Z773 u111 111),Z4775,Z7752,(R Z773 u111 111)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6330 u118 118),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R Z2836 u115 115),(R Z6990 u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3863,Z7392,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z179,Z4172,(R (R Z7511 u82 82) u85 85),Z179⟩,⟨(R u96 Z1232 96),Z5143,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2130,Z6710,Z2130,Z2130⟩,⟨Z3154,(R Z7132 u118 118),Z3154,Z3154⟩⟩,⟨⟨Z377,Z4406,(R (R Z7592 u83 83) u118 118),Z377⟩,⟨(R u96 Z1456 96),Z5305,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),(R Z6802 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3432,(R (R (R Z7233 u74 74) u85 85) u118 118),Z3432,Z3432⟩⟩,⟨⟨Z647,Z4638,(R Z7688 u89 89),Z647⟩,⟨(R u96 Z1607 96),(R Z6113 u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2516 113),Z6897,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3666,(R Z7323 u83 83),Z3666,Z3666⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4910,(R Z7787 u118 118),(R (R Z904 u2 2) u17 17)⟩,⟨(R u116 Z1854 116),(R Z6373 u82 82),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2959,Z7034,Z2959,Z2959⟩,⟨Z3883,(R (R Z7412 u83 83) u89 89),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4232,(R Z7529 u82 82),(R u65 Z231 65)⟩,⟨Z1313,Z5186,Z1313,Z1313⟩,⟨Z2170,Z6739,Z2170,Z2170⟩,⟨(R (R Z3205 u110 110) u118 118),Z7157,(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z475,Z4458,(R (R Z7613 u83 83) u118 118),Z475⟩,⟨Z1502,Z5541,Z1502,Z1502⟩,⟨Z2314,(R Z6826 u85 85),Z2314,Z2314⟩,⟨Z3462,(R Z7257 u74 74),Z3462,Z3462⟩⟩,⟨⟨Z676,Z4690,(R (R Z7707 u89 89) u118 118),Z676⟩,⟨(R u96 Z1647 96),(R (R Z6182 u74 74) u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z6945,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3719,(R Z7341 u85 85),Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4938,Z7849,(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1922,(R (R Z6430 u83 83) u118 118),Z1922,Z1922⟩,⟨Z2999,Z7064,Z2999,Z2999⟩,⟨Z4014,(R Z7434 u89 89),Z4014,Z4014⟩⟩⟩,⟨⟨⟨Z289,Z4288,(R Z7548 u82 82),Z289⟩,⟨Z1374,Z5222,Z1374,Z1374⟩,⟨Z2214,(R Z6762 u74 74),Z2214,Z2214⟩,⟨Z3255,(R Z7186 u74 74),Z3255,Z3255⟩⟩,⟨⟨Z550,Z4514,(R (R Z7635 u85 85) u89 89),Z550⟩,⟨(R u32 Z1534 32),Z5745,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2351 48),Z6844,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3531,(R (R Z7286 u74 74) u118 118),Z3531,Z3531⟩⟩,⟨⟨Z736,Z4736,Z7733,Z736⟩,⟨Z1712,Z6254,Z1712,Z1712⟩,⟨Z2787,(R (R Z6966 u83 83) u118 118),Z2787,Z2787⟩,⟨Z3822,Z7361,Z3822,Z3822⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5061,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1989,(R Z6525 u89 89),Z1989,Z1989⟩,⟨(R Z3050 u115 115),(R Z7085 u82 82),(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z4068,Z7454,Z4068,Z4068⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38004 ok38004)
