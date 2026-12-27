import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s18694 : Store4 := (node (node (node (node (node (node (lf 110511187435657) (lf 17248632906) (lf 110511187435657) (lf 110511187435657)) (node (lf 1564857) (lf 135256305746036) (lf 1564857) (lf 1564857)) (lf 1925323) (lf 3449251)) (node (node (lf 999903581619609742) (lf 1062942981353209898) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8707854109071898132676) (lf 127556503011354) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 138554908508340) (lf 9297870667660967264284)) (node (node (lf 8707709976289488486564) (lf 9127018518) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5973385241) (lf 9002902914162754109482) (lf 5973385241) (lf 5973385241)) (lf 139105067180253) (lf 8043708244528061857822)) (node (node (lf 16711622837) (lf 11408850970) (lf 16711622837) (lf 16711622837)) (lf 778333) (lf 3522861) (lf 8043699252721969889338))) (node (node (node (lf 927837191354318991) (lf 1157533965415399438) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 13691846853) (lf 9224434964440348983310) (lf 13691846853) (lf 13691846853)) (lf 139104127639757) (lf 3408255)) (node (node (lf 161631296618535) (lf 1157536168196784198) (lf 161631296618535) (lf 161631296618535)) (node (lf 14966972559) (lf 1107976778805067814) (lf 14966972559) (lf 14966972559)) (lf 135805189939383) (lf 7379535384781250838556)) (node (node (lf 11745419407) (lf 1062940780652232742) (lf 11745419407) (lf 11745419407)) (node (lf 67626206978075) (lf 137452107808850) (lf 67626206978075) (lf 67626206978075)) (lf 1056895) (lf 9371864816135868874792)) (node (node (lf 1126004373065261226) (lf 16510124150) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 2105561) (lf 3342663) (lf 9371864833728054919240))) (node (node (node (lf 696349) (lf 134151224066070) (lf 696349) (lf 696349)) (node (lf 1477237858288402505) (lf 1107976775717404694) (lf 1477237858288402505) (lf 1477237858288402505)) (lf 17114685647) (lf 6862891440528599253016)) (node (node (lf 101716168319113) (lf 141303753916498) (lf 101716168319113) (lf 101716168319113)) (node (lf 1522266157846528083) (lf 108862657675334) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 69827377979451) (lf 8855419025868775440412)) (node (node (lf 12550856885) (lf 909835985507401798) (lf 12550856885) (lf 12550856885)) (node (lf 8389369947) (lf 9224434997425697816650) (lf 8389369947) (lf 8389369947)) (lf 3547567) (lf 9297996778346138517550)) (node (node (lf 16980091053) (lf 129753781469226) (lf 16980091053) (lf 16980091053)) (lf 16577781927) (lf 3375457) (lf 9371927891819419615318))) (node (node (node (lf 4093878299) (lf 141303754293366) (lf 4093878299) (lf 4093878299)) (node (lf 1486246157188956235) (lf 1126010965704917014) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 16175177905) (lf 9372062965723380514840)) (node (node (lf 129205167055019) (lf 1605768) (lf 129205167055019) (lf 129205167055019)) (node (lf 65426781003847) (lf 8707755006783841157158) (lf 65426781003847) (lf 65426781003847)) (lf 1144052860663316666) (lf 8043591150937750011934)) (node (node (lf 11437512784544570728470) (lf 9530130446) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 8523604059) (lf 3277083) (lf 9371864823832450269238)) (node (node (lf 12819292335) (lf 135253218738246) (lf 12819292335) (lf 12819292335)) (lf 1117024664621465800) (lf 3285391) (lf 141303082975340)))) (node (node (node (node (lf 109961364504713) (lf 2105426) (lf 109961364504713) (lf 109961364504713)) (node (lf 1548473) (lf 1107963581577740302) (lf 1548473) (lf 1548473)) (lf 15772246187) (lf 3187075)) (node (node (lf 270361) (lf 1125993376136511530) (lf 270361) (lf 270361)) (node (lf 44535523139655) (lf 909835981346619418) (lf 44535523139655) (lf 44535523139655)) (lf 69827109511223) (lf 6862963500321660567580)) (node (node (lf 25841409253391) (lf 9127477270) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564384981) (lf 8707773023381373927466) (lf 14564384981) (lf 14564384981)) (lf 9445872510601273245884) (lf 8855419026968287068190)) (node (node (lf 1531963) (lf 671770) (lf 1531963) (lf 1531963)) (lf 761937) (lf 3350935) (lf 8043744288718243676218))) (node (node (node (lf 10035389090458612408334) (lf 1157552657113350158) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1468220762757857351) (lf 134148203429910) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 132507057627309) (lf 3539327)) (node (node (lf 100067236446375) (lf 1157554859894734918) (lf 100067236446375) (lf 100067236446375)) (node (lf 7583965257) (lf 93469494886442) (lf 7583965257) (lf 7583965257)) (lf 66528440393833) (lf 7896044218846057807900)) (node (node (lf 3288702993) (lf 107763549143082) (lf 3288702993) (lf 3288702993)) (node (lf 67626072694811) (lf 909835981883523142) (lf 67626072694811) (lf 67626072694811)) (lf 2105599) (lf 9371765739143089799212)) (node (node (lf 8389107771) (lf 108862791794726) (lf 8389107771) (lf 8389107771)) (lf 9445732885817342951584) (lf 3293515) (lf 9150566957436944203852))) (node (node (node (lf 47832447000599) (lf 141298384551962) (lf 47832447000599) (lf 47832447000599)) (node (lf 110514274869385) (lf 909820588183601174) (lf 110514274869385) (lf 110514274869385)) (lf 15503843503) (lf 8043492068447412797464)) (node (node (lf 8560118009301034123400) (lf 1157560359734657128) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1744981) (lf 1126010968523882570) (lf 1744981) (lf 1744981)) (lf 69827243630683) (lf 9372026939125384740892)) (node (node (lf 12483739828) (lf 1107994369112064070) (lf 12483739828) (lf 12483739828)) (lf 8389369933) (lf 3457297) (lf 9371909855430677545006)) (node (node (lf 4228341807) (lf 13289160774) (lf 4228341807) (lf 4228341807)) (lf 66528037642281) (lf 3490145) (lf 9298239996915272777818))) (node (node (node (lf 120958896832669) (lf 1157536166049300518) (lf 120958896832669) (lf 120958896832669)) (node (lf 1053962173398221003) (lf 111061680865306) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 68727597867061) (lf 6420178592157042720796)) (node (node (lf 128655344107691) (lf 15838806124) (lf 128655344107691) (lf 128655344107691)) (node (lf 103367511432038939215151126) (lf 9002920926362240368678) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 68727732084845) (lf 7379535385880762466334)) (node (node (lf 1107989974287311014) (lf 137448483930126) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 8523604047) (lf 3211559) (lf 8855401025763917086774)) (node (node (lf 17114325167) (lf 134153975529546) (lf 17114325167) (lf 17114325167)) (lf 1925227) (lf 3482023) (lf 141304022499450)))) (node (node (node (node (lf 1171471) (lf 16510099574) (lf 1171471) (lf 1171471)) (node (lf 1515681) (lf 90169483608078) (lf 1515681) (lf 1515681)) (lf 68727060930605) (lf 3391869)) (node (node (lf 1319065) (lf 141300533329990) (lf 1319065) (lf 1319065)) (node (lf 14027448523) (lf 1126008766681628698) (lf 14027448523) (lf 14027448523)) (lf 1684412239320891446) (lf 6862972507520915324956)) (node (node (lf 11879702699) (lf 127552476479514) (lf 11879702699) (lf 11879702699)) (node (lf 16711885013) (lf 9076897056040585953322) (lf 16711885013) (lf 16711885013)) (lf 14093889002893577273406) (lf 7379517376979811090472)) (node (node (lf 67623924883483) (lf 16778215450) (lf 67623924883483) (lf 67623924883483)) (lf 1827033) (lf 3473729) (lf 9150566947541339553850))) (node (node (node (lf 936845490254913678) (lf 1157562552718147598) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 179226167328839) (lf 108862657576982) (lf 179226167328839) (lf 179226167328839)) (lf 1080994218401956012) (lf 6862900443329807499280)) (node (node (lf 1384489) (lf 141300800831562) (lf 1384489) (lf 1384489)) (node (lf 14027448521) (lf 108864805830726) (lf 14027448521) (lf 14027448521)) (lf 136905775554793) (lf 9297996768450533867548)) (node (node (lf 7583703057) (lf 1098971776694517802) (lf 7583703057) (lf 7583703057)) (node (lf 1126021967399051466) (lf 1126008766681727046) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3219847) (lf 9371864818334892130348)) (node (node (lf 8389107757) (lf 134151559610406) (lf 8389107757) (lf 8389107757)) (lf 1908967) (lf 3195219) (lf 8043744299713359953998))) (node (node (node (lf 118759605141657) (lf 17247649818) (lf 118759605141657) (lf 118759605141657)) (node (lf 119310502109321) (lf 13154009110) (lf 119310502109321) (lf 119310502109321)) (lf 1080992568866095278) (lf 7896026202248525037592)) (node (node (lf 58827831894059) (lf 1126029660020228204) (lf 58827831894059) (lf 58827831894059)) (node (lf 120960776315076) (lf 1126029660221554796) (lf 120960776315076) (lf 120960776315076)) (lf 13946297033705294348346) (lf 7895963155152276619294)) (node (node (lf 12685058213) (lf 134149546344530) (lf 12685058213) (lf 12685058213)) (lf 16980353243) (lf 3277079) (lf 7527172400960118521908)) (node (node (lf 8523341879) (lf 15839297644) (lf 8523341879) (lf 8523341879)) (lf 1621361843598065704) (lf 3195235) (lf 9372081028500401651824))) (node (node (node (lf 34636696870935) (lf 1157559255793827878) (lf 34636696870935) (lf 34636696870935)) (node (lf 1679437) (lf 891803990382395418) (lf 1679437) (lf 1679437)) (lf 1675405039931916340) (lf 7379409283991684235292)) (node (node (lf 11068532865974057410602) (lf 78074452590606) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 122060287959238) (lf 909834888277475370) (lf 122060287959238) (lf 122060287959238)) (lf 68727329366077) (lf 7896044219945569435678)) (node (node (lf 3825541145) (lf 11408850966) (lf 3825541145) (lf 3825541145)) (lf 14967070927) (lf 3424553) (lf 9150566945342316298294)) (node (node (lf 516145) (lf 15838576722) (lf 516145) (lf 516145)) (lf 8255266891) (lf 3277173) (lf 1343649)))) (node (node (node (node (lf 43433863667727) (lf 141296773840910) (lf 43433863667727) (lf 43433863667727)) (node (lf 2105505) (lf 9002758783581515202574) (lf 2105505) (lf 2105505)) (lf 13429734148749316948012) (lf 3506557)) (node (node (lf 11544101029) (lf 141303083466860) (lf 11544101029) (lf 11544101029)) (node (lf 14966972619) (lf 765703207124287526) (lf 14966972619) (lf 14966972619)) (lf 140204444672183) (lf 6863008536317934354460)) (node (node (lf 11745452199) (lf 13154680968) (lf 11745452199) (lf 11745452199)) (node (lf 16711884953) (lf 111063828414538) (lf 16711884953) (lf 16711884953)) (lf 17114816735) (lf 9150404808059149271080)) (node (node (lf 12819325099) (lf 13288898630) (lf 12819325099) (lf 12819325099)) (lf 1810649) (lf 3211591) (lf 9372080998813587701818))) (node (node (node (lf 5704491033) (lf 141300532297750) (lf 5704491033) (lf 5704491033)) (node (lf 126458200129735) (lf 137449960325142) (lf 126458200129735) (lf 126458200129735)) (lf 16175128783) (lf 9371765723749927010320)) (node (node (lf 92919941079177) (lf 1157560357721391178) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027432081) (lf 129755526758508) (lf 14027432081) (lf 14027432081)) (lf 9445854496202495295672) (lf 9371864809538799108124)) (node (node (lf 11879686289) (lf 13154451538) (lf 11879686289) (lf 11879686289)) (node (lf 137453719216330) (lf 9224471024023693590598) (lf 137453719216330) (lf 137453719216330)) (lf 3416479) (lf 9372080991117006307372)) (node (node (lf 12685107357) (lf 108863060230186) (lf 12685107357) (lf 12685107357)) (lf 2023655) (lf 3342675) (lf 9372081013107238862932))) (node (node (node (lf 50031738724379) (lf 141298385584166) (lf 50031738724379) (lf 50031738724379)) (node (lf 1663051) (lf 135253084520470) (lf 1663051) (lf 1663051)) (lf 13577380161132188794928) (lf 7896161310237346398232)) (node (node (lf 1342130966965354539) (lf 1114134) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1098999269854716100) (lf 8707628905994274553894) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 140204578660539) (lf 6862972508620426952734)) (node (node (lf 134702859460773) (lf 1126034056389017716) (lf 134702859460773) (lf 134702859460773)) (lf 16980353229) (lf 3424537) (lf 9297996782744185028662)) (node (node (lf 12819325111) (lf 111063962566726) (lf 12819325111) (lf 12819325111)) (lf 136905372803273) (lf 3342691) (lf 1319048))) (node (node (node (lf 52231030431771) (lf 1157533967294447658) (lf 52231030431771) (lf 52231030431771)) (node (lf 114912724082885) (lf 1098971775351734298) (lf 114912724082885) (lf 114912724082885)) (lf 139104664330421) (lf 7895918118056491204636)) (node (node (lf 130303739125925) (lf 78074453049358) (lf 130303739125925) (lf 130303739125925)) (node (lf 135254830145734) (lf 1107993271882137642) (lf 135254830145734) (lf 135254830145734)) (lf 114852675792889672121417788) (lf 9297996769550045495326)) (node (node (lf 12416639145) (lf 16509747222) (lf 12416639145) (lf 12416639145)) (lf 17114587351) (lf 3244331) (lf 9298276005921082507318)) (node (node (lf 466993) (lf 129757942218856) (lf 466993) (lf 466993)) (lf 16846266603) (lf 3277175) (lf 1605793))))) (node (node (node (node (node (lf 110512261177481) (lf 671777) (lf 110512261177481) (lf 110512261177481)) (node (lf 1564849) (lf 137455463252086) (lf 1564849) (lf 1564849)) (lf 1925291) (lf 3473785)) (node (node (lf 999903581619609742) (lf 1157554858015686698) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1062970472298815690) (lf 134153572876314) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1135043461982617780) (lf 9371657643955939688476)) (node (node (lf 1062952877965025450) (lf 93467615510550) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 8120901705) (lf 9076689890457726533674) (lf 8120901705) (lf 8120901705)) (lf 139105067180221) (lf 7896161313535881281566)) (node (node (lf 12416524441) (lf 1605658) (lf 12416524441) (lf 12416524441)) (lf 778329) (lf 3359023) (lf 9298077849736501100602))) (node (node (node (lf 113261375897743) (lf 88520216166414) (lf 113261375897743) (lf 113261375897743)) (node (lf 14228717765) (lf 11006066710) (lf 14228717765) (lf 14228717765)) (lf 139104127639725) (lf 3441023)) (node (node (lf 161631833489447) (lf 141300532396102) (lf 161631833489447) (lf 161631833489447)) (node (lf 8191291231262545068174) (lf 1125991177314582566) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1144050661371723990) (lf 7527109337371195686940)) (node (node (lf 12819226767) (lf 1098969577671262246) (lf 12819226767) (lf 12819226767)) (node (lf 67626341195803) (lf 1126029662369038444) (lf 67626341195803) (lf 67626341195803)) (lf 1056893) (lf 9371909852132142661672)) (node (node (lf 4094124085) (lf 16778559610) (lf 4094124085) (lf 4094124085)) (lf 1777825) (lf 3424585) (lf 9150548940839411433544))) (node (node (node (lf 696373) (lf 141303753916438) (lf 696373) (lf 696373)) (node (lf 114912455614661) (lf 1125991174495322134) (lf 114912455614661) (lf 114912455614661)) (lf 17114685615) (lf 8043483061248158040088)) (node (node (lf 128105521160357) (lf 141304022384722) (lf 128105521160357) (lf 128105521160357)) (node (lf 185823237144659) (lf 1126008769500627014) (lf 185823237144659) (lf 185823237144659)) (lf 68727732002907) (lf 9150566931048665137180)) (node (node (lf 1499317) (lf 108860778627142) (lf 1499317) (lf 1499317)) (node (lf 6241869853) (lf 9224480033421971603530) (lf 6241869853) (lf 6241869853)) (lf 3375377) (lf 9371783754641110941742)) (node (node (lf 16980091037) (lf 134151828045866) (lf 16980091037) (lf 16980091037)) (lf 15503777959) (lf 3408225) (lf 9150666042126304673878))) (node (node (node (lf 6241361947) (lf 765703206922960934) (lf 6241361947) (lf 6241361947)) (node (lf 1486246157188972619) (lf 1126029657402867734) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 9445818463007429755056) (lf 9372080980121890029592)) (node (node (lf 102266259734699) (lf 13288669254) (lf 102266259734699) (lf 102266259734699)) (node (lf 47834326425623) (lf 9076689888258703278118) (lf 47834326425623) (lf 47834326425623)) (lf 1135045110511911098) (lf 6863008537417445982238)) (node (node (lf 12819292327) (lf 127552879132686) (lf 12819292327) (lf 12819292327)) (lf 6376087583) (lf 3293467) (lf 7896161326730020814902)) (node (node (lf 12819292319) (lf 137452242026566) (lf 12819292319) (lf 12819292319)) (lf 1117024664621465768) (lf 3408241) (lf 134151224230004)))) (node (node (node (node (lf 109962438246537) (lf 17248878696) (lf 109962438246537) (lf 109962438246537)) (node (lf 1548465) (lf 78070828711950) (lf 1548465) (lf 1548465)) (lf 1941613) (lf 3219847)) (node (node (lf 270353) (lf 1157562554597195818) (lf 270353) (lf 270353)) (node (lf 52232104534087) (lf 108857154650138) (lf 52232104534087) (lf 52232104534087)) (lf 66528440148023) (lf 8043555121041219354652)) (node (node (lf 11142112670088899674126) (lf 135249057988630) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 14564384969) (lf 9224281857446180896810) (lf 14564384969) (lf 14564384969)) (lf 2089087) (lf 9150566932148176764958)) (node (node (lf 67624059232283) (lf 15838576666) (lf 67624059232283) (lf 67624059232283)) (lf 1056857) (lf 3375425) (lf 9298122885732774887482))) (node (node (node (lf 1225023082331373585) (lf 1107974028549603342) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 1468220762757857351) (lf 135247849275414) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 139104127393965) (lf 5829873768000938803216)) (node (node (lf 126455515512999) (lf 1157559257941311558) (lf 126455515512999) (lf 126455515512999)) (node (lf 5436416017) (lf 1062942981554536490) (lf 5436416017) (lf 5436416017)) (lf 113643749955258445950812216) (lf 8043618171436002656284)) (node (node (lf 7583703085) (lf 909820592344612906) (lf 7583703085) (lf 7583703085)) (node (lf 67626072629275) (lf 8707773038774536716358) (lf 67626072629275) (lf 67626072629275)) (lf 2105597) (lf 8043618180232095678508)) (node (node (lf 4094074909) (lf 111061815083046) (lf 4094074909) (lf 4094074909)) (lf 2900074) (lf 3391821) (lf 9372026965513663807564))) (node (node (node (lf 47832447049751) (lf 141298653020186) (lf 47832447049751) (lf 47832447049751)) (node (lf 128107132035269) (lf 1098971775351734294) (lf 128107132035269) (lf 128107132035269)) (lf 17114456239) (lf 6715371531134182948888)) (node (node (lf 8560118009301034107016) (lf 1126027460996972648) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7852433491) (lf 135250937036882) (lf 7852433491) (lf 7852433491)) (lf 69827243630651) (lf 9372080982320913285148)) (node (node (lf 1482805) (lf 1062960571861532746) (lf 1482805) (lf 1482805)) (lf 8389369885) (lf 3490065) (lf 9372062977818008420398)) (node (node (lf 4228341791) (lf 13557596234) (lf 4228341791) (lf 4228341791)) (lf 62129453998121) (lf 3514795) (lf 9298276025712291807322))) (node (node (node (lf 120958896832669) (lf 141298384912422) (lf 120958896832669) (lf 120958896832669)) (node (lf 128656686547147) (lf 11006525466) (lf 128656686547147) (lf 128656686547147)) (lf 68727329169461) (lf 6641539521041959993372)) (node (node (lf 128655344124075) (lf 16509894774) (lf 128655344124075) (lf 128655344124075)) (node (lf 135804250415303) (lf 9076707902657212792870) (lf 135804250415303) (lf 135804250415303)) (lf 68727732084797) (lf 7527109338470707314718)) (node (node (lf 3825655833) (lf 213014) (lf 3825655833) (lf 3825655833)) (lf 6375989279) (lf 3260711) (lf 9150548930943806783542)) (node (node (lf 9371806279240076607646) (lf 135253487173706) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 8255283307) (lf 3506545) (lf 1318934)))) (node (node (node (node (lf 25840603766799) (lf 16778535034) (lf 25840603766799) (lf 25840603766799)) (node (lf 2105529) (lf 1062939681543258126) (lf 2105529) (lf 2105529)) (lf 62129722466349) (lf 3416479)) (node (node (lf 1319057) (lf 141300801765450) (lf 1319057) (lf 1319057)) (node (lf 14027448519) (lf 1099005860212703258) (lf 14027448519) (lf 14027448519)) (lf 1684415537855774774) (lf 8043564128240474112028)) (node (node (lf 11879702695) (lf 134149546344474) (lf 11879702695) (lf 11879702695)) (node (lf 14564368537) (lf 9224471008630530801706) (lf 14564368537) (lf 14564368537)) (lf 14093889002893308837950) (lf 7896026211044618059816)) (node (node (lf 11585104751533025091626) (lf 11141414950) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 1827025) (lf 3506497) (lf 9298140900131284402234))) (node (node (node (lf 936845490254913672) (lf 17247191062) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 118211393167559) (lf 111061680865302) (lf 118211393167559) (lf 118211393167559)) (lf 1135037413930401964) (lf 7895918111459421437968)) (node (node (lf 1333122668064800809) (lf 1157552661139882058) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 16174948559) (lf 111063829086282) (lf 16174948559) (lf 16174948559)) (lf 9445854497302812360888) (lf 9371783744745506291740)) (node (node (lf 11879702701) (lf 1107978975949275178) (lf 11879702701) (lf 11879702701)) (node (lf 122060556427466) (lf 8707908146763358076998) (lf 122060556427466) (lf 122060556427466)) (lf 3252619) (lf 9150566939844758159404)) (node (node (lf 8389107741) (lf 135251071254566) (lf 8389107741) (lf 8389107741)) (lf 16577798375) (lf 3227987) (lf 9298122896727891165262))) (node (node (node (lf 972878685320454280) (lf 141302814277658) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 128106595131529) (lf 127556503011350) (lf 128106595131529) (lf 128106595131529)) (lf 1144046262452601006) (lf 9371765728147973521432)) (node (node (lf 1342104577880981547) (lf 1157562559026380908) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 134155184308437) (lf 1126035157779693686) (lf 134155184308437) (lf 134155184308437)) (lf 140204713140459) (lf 8043537107742221467678)) (node (node (lf 16443220149) (lf 135249057988690) (lf 16443220149) (lf 16443220149)) (lf 14832853149) (lf 3326231) (lf 9371864822732938641460)) (node (node (lf 4228243487) (lf 16376168564) (lf 4228243487) (lf 4228243487)) (lf 136905372803303) (lf 3228003) (lf 88520216551438))) (node (node (node (lf 52228882915351) (lf 1157560355305472038) (lf 52228882915351) (lf 52228882915351)) (node (lf 59928820162635) (lf 1062940778772611098) (lf 59928820162635) (lf 59928820162635)) (lf 139104933028053) (lf 7526983236581629083676)) (node (node (lf 97318390292645) (lf 90169484050446) (lf 97318390292645) (lf 97318390292645)) (node (lf 135254830153943) (lf 107763548700714) (lf 135254830153943) (lf 135254830153943)) (lf 114852675792889672658419804) (lf 8043618172535514284062)) (node (node (lf 8120639529) (lf 1605654) (lf 8120639529) (lf 8120639529)) (lf 17114587355) (lf 3457321) (lf 9298140897932261146678)) (node (node (lf 1056831) (lf 16375513170) (lf 1056831) (lf 1056831)) (lf 8255266859) (lf 3309941) (lf 2105508)))) (node (node (node (node (lf 95668115996815) (lf 747686058359308302) (lf 95668115996815) (lf 95668115996815)) (node (lf 9445588753034933305504) (lf 891790797048430606) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 13429788191944845393964) (lf 3539325)) (node (node (lf 12080971941) (lf 141303620337780) (lf 12080971941) (lf 12080971941)) (node (lf 13893197967) (lf 107763280936998) (lf 13893197967) (lf 13893197967)) (lf 136905775440055) (lf 7896026204447548293148)) (node (node (lf 12819226795) (lf 111061681373258) (lf 12819226795) (lf 12819226795)) (node (lf 1794139) (lf 1062960575888064586) (lf 1794139) (lf 1794139)) (lf 17114816703) (lf 9371765736944066543656)) (node (node (lf 16845889723) (lf 13557334090) (lf 16845889723) (lf 16845889723)) (lf 2105565) (lf 3227975) (lf 8855355999663247949896))) (node (node (node (lf 434201) (lf 17247649814) (lf 434201) (lf 434201)) (node (lf 126458200178887) (lf 891803990382395414) (lf 126458200178887) (lf 126458200178887)) (lf 17114734799) (lf 8043618164838932889616)) (node (node (lf 128104447402149) (lf 1126010968322555978) (lf 128104447402149) (lf 128104447402149)) (node (lf 16174948553) (lf 135253084897398) (lf 16174948553) (lf 16174948553)) (lf 2056315) (lf 8043708243428550230044)) (node (node (lf 16174686381) (lf 134153573040244) (lf 16174686381) (lf 16174686381)) (node (lf 137453853434058) (lf 9224480031222948347974) (lf 137453853434058) (lf 137453853434058)) (lf 3449251) (lf 7896026214343152943150)) (node (node (lf 16980091067) (lf 111062083518506) (lf 16980091067) (lf 16980091067)) (lf 1892551) (lf 3424599) (lf 8855419057754612645974))) (node (node (node (lf 50031738740763) (lf 141300533067846) (lf 50031738740763) (lf 50031738740763)) (node (lf 50033081294923) (lf 137452107808790) (lf 50033081294923) (lf 50033081294923)) (lf 13577380161131920359472) (lf 9150548914451132366872)) (node (node (lf 1342130966965370923) (lf 1343624) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1761367) (lf 9224137740059081523238) (lf 1761367) (lf 1761367)) (lf 138004481663163) (lf 7895990176750040891422)) (node (node (lf 1098981675520925860) (lf 1126035155900645494) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 16980353181) (lf 3473689) (lf 8855337975369133785142)) (node (node (lf 12819325103) (lf 13288226886) (lf 12819325103) (lf 12819325103)) (lf 136905372803241) (lf 3211625) (lf 17248092182))) (node (node (node (lf 86441664369572614550765582) (lf 1157536166317735978) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 121509793849541) (lf 1107978974740693018) (lf 121509793849541) (lf 121509793849541)) (lf 138555110105300) (lf 8043492070646436053020)) (node (node (lf 130304007577765) (lf 1044913188003184654) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973401685) (lf 7453376411968333201450) (lf 5973401685) (lf 5973401685)) (lf 114852675792886373586534460) (lf 9371783745845017919518)) (node (node (lf 16711622839) (lf 16778215446) (lf 16711622839) (lf 16711622839)) (lf 14967038111) (lf 3260715) (lf 9372062982216054931510)) (node (node (lf 1056817) (lf 134156257230956) (lf 1056817) (lf 1056817)) (lf 15906726091) (lf 3375481) (lf 2105540))))) (node (node (node (node (node (lf 110512261243017) (lf 1318994) (lf 110512261243017) (lf 110512261243017)) (node (lf 1564833) (lf 90169483116558) (lf 1564833) (lf 1564833)) (lf 16846250187) (lf 3506553)) (node (node (lf 1318945) (lf 1157559256062263338) (lf 1318945) (lf 1318945)) (node (lf 1062970472298815684) (lf 135253084520474) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 2023543) (lf 6862945485923151052828)) (node (node (lf 1062952877965025444) (lf 13154451478) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5973286937) (lf 9224263843047671382058) (lf 5973286937) (lf 5973286937)) (lf 9445872513900345000124) (lf 8043735266125826129950)) (node (node (lf 16711622825) (lf 13288128538) (lf 16711622825) (lf 16711622825)) (lf 778321) (lf 3359031) (lf 8043708259921224646714))) (node (node (node (lf 1225023081257508878) (lf 141296774299662) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 14228750533) (lf 91262015455254) (lf 14228750533) (lf 14228750533)) (lf 139104396091597) (lf 3473791)) (node (node (lf 161631833538599) (lf 1157552660871446598) (lf 161631833538599) (lf 161631833538599)) (node (lf 5436465169) (lf 891806195714146346) (lf 5436465169) (lf 5436465169)) (lf 1144050661371723958) (lf 7600896313666168111132)) (node (node (lf 7010555477762724118670) (lf 1107976776926019622) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 67626072694859) (lf 1108019661906034804) (lf 67626072694859) (lf 67626072694859)) (lf 1056889) (lf 9371927866530652176424)) (node (node (lf 4094124077) (lf 93469628776486) (lf 4094124077) (lf 4094124077)) (lf 2105553) (lf 3195211) (lf 9371909869724328706120))) (node (node (node (lf 30238650343447) (lf 137449758998550) (lf 30238650343447) (lf 30238650343447)) (node (lf 119310502125765) (lf 107763548373014) (lf 119310502125765) (lf 119310502125765)) (lf 17114652879) (lf 6198817661073102192664)) (node (node (lf 128104447385737) (lf 1157554862176436328) (lf 128104447385737) (lf 128104447385737)) (node (lf 185823505580115) (lf 111061680930890) (lf 185823505580115) (lf 185823505580115)) (lf 68727732002875) (lf 9298140883638609985564)) (node (node (lf 1532085) (lf 1044943974328762438) (lf 1532085) (lf 1532085)) (node (lf 8389369941) (lf 9224480052113669275756) (lf 8389369941) (lf 8389369941)) (lf 3408145) (lf 8855401021365870575662)) (node (node (lf 9298010295745849426076) (lf 135251339690026) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1908841) (lf 3440993) (lf 9372062999808240975958))) (node (node (node (lf 12617777309) (lf 1157518573862993958) (lf 12617777309) (lf 12617777309)) (node (lf 120410416455883) (lf 13154680858) (lf 120410416455883) (lf 120410416455883)) (lf 2007157) (lf 6198817663272125448220)) (node (node (lf 1053944579064430763) (lf 13557104714) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 65426781003799) (lf 8560199068592405823526) (lf 65426781003799) (lf 65426781003799)) (lf 1144052309766652090) (lf 7896026205547059920926)) (node (node (lf 16577454263) (lf 134149948997646) (lf 16577454263) (lf 16577454263)) (lf 8523604055) (lf 3359007) (lf 9371900852629469298742)) (node (node (lf 17114325175) (lf 13556662346) (lf 17114325175) (lf 17114325175)) (lf 1080992019110232232) (lf 3441009) (lf 141303619846260)))) (node (node (node (node (lf 109962438312073) (lf 17248911468) (lf 109962438312073) (lf 109962438312073)) (node (lf 1548449) (lf 891802895702867982) (lf 1548449) (lf 1548449)) (lf 68727060930667) (lf 3244411)) (node (node (lf 1319071) (lf 108864805060641) (lf 1319071) (lf 1319071)) (node (lf 43435743043599) (lf 1044943972181000218) (lf 43435743043599) (lf 43435743043599)) (lf 69826975031351) (lf 9297933718055750565916)) (node (node (lf 11142112670088899641358) (lf 93467615510554) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16711885015) (lf 1062942977796227114) (lf 16711885015) (lf 16711885015)) (lf 14093889002893577470014) (lf 9298140884738121613342)) (node (node (lf 34638576050203) (lf 16375513114) (lf 34638576050203) (lf 34638576050203)) (lf 106390194915959185433296928) (lf 3408193) (lf 9371909862027747311674))) (node (node (node (lf 97316511015049) (lf 1157560353694859278) (lf 97316511015049) (lf 97316511015049)) (node (lf 179225630408775) (lf 93469494558742) (lf 179225630408775) (lf 179225630408775)) (lf 1135039063399416012) (lf 6862891436130552741904)) (node (node (lf 126456052383911) (lf 1157560357452955718) (lf 126456052383911) (lf 126456052383911)) (node (lf 7583965201) (lf 1107978977828323370) (lf 7583965201) (lf 7583965201)) (lf 113643749955258445145505848) (lf 8855274910680699322396)) (node (node (lf 3288670225) (lf 93467615838250) (lf 3288670225) (lf 3288670225)) (node (lf 138003542139083) (lf 9002920943954426413126) (lf 138003542139083) (lf 138003542139083)) (lf 2105593) (lf 9297996777246626889772)) (node (node (lf 8389107765) (lf 11140743206) (lf 8389107765) (lf 8389107765)) (lf 1925351) (lf 3457359) (lf 9372062994310682837068))) (node (node (node (lf 1252047979033116695) (lf 141300532297754) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 114912455598217) (lf 1107978974740693014) (lf 114912455598217) (lf 114912455598217)) (lf 1144046262452797646) (lf 7895963151853741735960)) (node (node (lf 1400875) (lf 1157562558757945448) (lf 1400875) (lf 1400875)) (node (lf 134704738771141) (lf 137449960325202) (lf 134704738771141) (lf 134704738771141)) (lf 69827243499579) (lf 6715371534432717832222)) (node (node (lf 12416622757) (lf 1107996568135319626) (lf 12416622757) (lf 12416622757)) (lf 14832853205) (lf 3522833) (lf 9371765743541136310324)) (node (node (lf 8523341883) (lf 1605714) (lf 8523341883) (lf 8523341883)) (lf 66527500509225) (lf 3539297) (lf 9372063002007264231514))) (node (node (node (lf 1302559) (lf 1157552658723962918) (lf 1302559) (lf 1302559)) (node (lf 128657491853515) (lf 137449960325146) (lf 128657491853515) (lf 128657491853515)) (lf 1675407239156768852) (lf 6715326497336932417564)) (node (node (lf 1417261) (lf 16778330234) (lf 1417261) (lf 1417261)) (node (lf 135804653068487) (lf 1107976775717765158) (lf 135804653068487) (lf 135804653068487)) (lf 68727732019293) (lf 7600896314765679738910)) (node (node (lf 3825639449) (lf 1343510) (lf 3825639449) (lf 3825639449)) (lf 8523603999) (lf 3309863) (lf 9298122883533751631926)) (node (node (lf 516157) (lf 137452510462026) (lf 516157) (lf 516157)) (lf 7315742795) (lf 3539313) (lf 1318938)))) (node (node (node (node (lf 43432789811215) (lf 17249026170) (lf 43432789811215) (lf 43432789811215)) (node (lf 1450145) (lf 1107975677817045006) (lf 1450145) (lf 1450145)) (lf 68726792233005) (lf 3441021)) (node (node (lf 99517413531813) (lf 17248583762) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893198023) (lf 1126029657402867738) (lf 13893198023) (lf 13893198023)) (lf 140204444672231) (lf 6862999529118679597084)) (node (node (lf 105015105904807) (lf 135249057988634) (lf 105015105904807) (lf 105015105904807)) (node (lf 16711885001) (lf 1098987173883838534) (lf 16711885001) (lf 16711885001)) (lf 17114816759) (lf 8043600163634562908200)) (node (node (lf 12685107371) (lf 11409850410) (lf 12685107371) (lf 12685107371)) (lf 2105567) (lf 3522881) (lf 9371927876426256826426))) (node (node (node (lf 237593) (lf 93469293232150) (lf 237593) (lf 237593)) (node (lf 117661570236615) (lf 11006525462) (lf 117661570236615) (lf 117661570236615)) (lf 16175161519) (lf 8043492064049366286352)) (node (node (lf 97318121824421) (lf 1157554860163170378) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027432137) (lf 13154680914) (lf 14027432137) (lf 14027432137)) (lf 9445854497302812229816) (lf 8043681221830785957916)) (node (node (lf 11879702697) (lf 1125993374458789930) (lf 11879702697) (lf 11879702697)) (node (lf 137453853442267) (lf 9003074066341757288518) (lf 137453853442267) (lf 137453853442267)) (lf 3318163) (lf 9372026947921477763116)) (node (node (lf 12685107381) (lf 137450094542886) (lf 12685107381) (lf 12685107381)) (lf 15638257863) (lf 3277139) (lf 9371909873022863589454))) (node (node (node (lf 32437673631771) (lf 141303753916442) (lf 32437673631771) (lf 32437673631771)) (node (lf 8560262142083443769540) (lf 129755526299670) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1144046262184165550) (lf 8043618169236979400728)) (node (node (lf 10994736881380318609451) (lf 1157560360539963508) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 134154915848388) (lf 7305676356389798494246) (lf 134154915848388) (lf 134154915848388)) (lf 140204713140411) (lf 6862963501421172195358)) (node (node (lf 16443154597) (lf 1099005861554978920) (lf 16443154597) (lf 16443154597)) (lf 14832804045) (lf 3375385) (lf 9150548929844295155764)) (node (node (lf 8523341871) (lf 16510386294) (lf 8523341871) (lf 8523341871)) (lf 132506789404873) (lf 3260771) (lf 134151224172660))) (node (node (node (lf 34636696870927) (lf 1157562554328760358) (lf 34636696870927) (lf 34636696870927)) (node (lf 59929625469003) (lf 1098969576328445978) (lf 59929625469003) (lf 59929625469003)) (lf 139104933028021) (lf 7600770212876601507868)) (node (node (lf 130304007577771) (lf 107761670094862) (lf 130304007577771) (lf 130304007577771)) (node (lf 135254427492550) (lf 1062957275608350762) (lf 135254427492550) (lf 135254427492550)) (lf 114852675792889672658419772) (lf 8855274911780210950174)) (node (node (lf 8120639513) (lf 13556596758) (lf 8120639513) (lf 8120639513)) (lf 14967070879) (lf 3506473) (lf 9150666024534118629430)) (node (node (lf 499769) (lf 16509747282) (lf 499769) (lf 499769)) (lf 7181262891) (lf 3211639) (lf 11141390374)))) (node (node (node (node (lf 113260302041231) (lf 1157516373229092878) (lf 113260302041231) (lf 113260302041231)) (node (lf 117111747322053) (lf 8707773007988211138574) (lf 117111747322053) (lf 117111747322053)) (lf 132507057873101) (lf 3359103)) (node (node (lf 12081004709) (lf 141303754555510) (lf 12081004709) (lf 12081004709)) (node (lf 14966972615) (lf 91270471630886) (lf 14966972615) (lf 14966972615)) (lf 136905775308983) (lf 8043600157037493141532)) (node (node (lf 11745452175) (lf 765703205245239334) (lf 11745452175) (lf 11745452175)) (node (lf 51133398278171) (lf 1098989372907094090) (lf 51133398278171) (lf 51133398278171)) (lf 9445881521099733975230) (lf 8043618178033072422952)) (node (node (lf 138001528610987) (lf 1343570) (lf 138001528610987) (lf 138001528610987)) (lf 1810593) (lf 3260743) (lf 9150503904843137646664))) (node (node (node (lf 5704687641) (lf 141302814277654) (lf 5704687641) (lf 5704687641)) (node (lf 1646665) (lf 91264968343574) (lf 1646665) (lf 1646665)) (lf 17114734767) (lf 8043744265628499492880)) (node (node (lf 97318121808009) (lf 1157562556744679498) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027399313) (lf 137452108152954) (lf 14027399313) (lf 14027399313)) (lf 69827377979499) (lf 8043735265026314502172)) (node (node (lf 11879653521) (lf 135253084668022) (lf 11879653521) (lf 11879653521)) (node (lf 6241869909) (lf 1062960569982271562) (lf 6241869909) (lf 6241869909)) (lf 3482023) (lf 9150404811357684154414)) (node (node (lf 12685058221) (lf 11409178666) (lf 12685058221) (lf 12685058221)) (lf 1892519) (lf 3539287) (lf 9150566962934502342742))) (node (node (node (lf 1270064576834273307) (lf 141300801503306) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1486237360290627659) (lf 111056177938454) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 111225898279994892218925104) (lf 9371909843336049639448)) (node (node (lf 102816082665643) (lf 11141185574) (lf 102816082665643) (lf 102816082665643)) (node (lf 65426915254355) (lf 891820489499525158) (lf 65426915254355) (lf 65426915254355)) (lf 1144052860663447770) (lf 8043564129339985739806)) (node (node (lf 1499191) (lf 11007016974) (lf 1499191) (lf 1499191)) (lf 6376087639) (lf 3522841) (lf 9150485880549023481910)) (node (node (lf 12819325087) (lf 129755660517446) (lf 12819325087) (lf 12819325087)) (lf 132506789159081) (lf 3178861) (lf 141298385354790))) (node (node (node (lf 122056529404046) (lf 141298653347882) (lf 122056529404046) (lf 122056529404046)) (node (lf 130305886871749) (lf 111063828348954) (lf 130305886871749) (lf 130305886871749)) (lf 138555110105268) (lf 8855148809891132719132)) (node (node (lf 130304812884133) (lf 1098956383531728910) (lf 130304812884133) (lf 130304812884133)) (node (lf 5973401625) (lf 891806190211219498) (lf 5973401625) (lf 5973401625)) (lf 139105067245805) (lf 8043681222930297585694)) (node (node (lf 12416622761) (lf 1343514) (lf 12416622761) (lf 12416622761)) (lf 14966972575) (lf 3309867) (lf 9372080996614564446262)) (node (node (lf 96718788214909369626001440) (lf 135255768875116) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 15906726059) (lf 3408249) (lf 13288874054))))) (node (node (node (node (node (lf 92369178460297) (lf 1056850) (lf 92369178460297) (lf 92369178460297)) (node (lf 2105535) (lf 78070828679182) (lf 2105535) (lf 2105535)) (lf 16846250155) (lf 3539321)) (node (node (lf 270367) (lf 1157560355573907498) (lf 270367) (lf 270367)) (node (lf 1695823) (lf 137452107808794) (lf 1695823) (lf 1695823)) (lf 69827109511255) (lf 8043537106642709839900)) (node (node (lf 1433647) (lf 108860778528790) (lf 1433647) (lf 1433647)) (node (lf 8120901657) (lf 909820588720734250) (lf 8120901657) (lf 8120901657)) (lf 9445872513899808129212) (lf 8043744273325080887326)) (node (node (lf 16711622809) (lf 13556596762) (lf 16711622809) (lf 16711622809)) (lf 761945) (lf 3359035) (lf 8043735281518988918842))) (node (node (node (lf 10035389090458612408334) (lf 1044923633766301710) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1630279) (lf 127550328356886) (lf 1630279) (lf 1630279)) (lf 139104396091565) (lf 3506559)) (node (node (lf 100617059377319) (lf 1062958374515998790) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436448785) (lf 909820594223661098) (lf 5436448785) (lf 5436448785)) (lf 1144050110474928310) (lf 7822257242551085383708)) (node (node (lf 3288719377) (lf 1125991175435534374) (lf 3288719377) (lf 3288719377)) (node (lf 50033349713947) (lf 1126034060415549556) (lf 50033349713947) (lf 50033349713947)) (lf 1056881) (lf 7896026213243641315372)) (node (node (lf 4094124061) (lf 13154697254) (lf 4094124061) (lf 4094124061)) (lf 1712289) (lf 3244363) (lf 9298239987019668127816))) (node (node (node (lf 47830836387863) (lf 141304022384662) (lf 47830836387863) (lf 47830836387863)) (node (lf 128106595147973) (lf 891806189405683734) (lf 128106595147973) (lf 128106595147973)) (lf 17114652847) (lf 6862900447727854010392)) (node (node (lf 8560118009301034123428) (lf 1157559260223012968) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 185823505596499) (lf 1107996570014367818) (lf 185823505596499) (lf 185823505596499)) (lf 68727731871803) (lf 9371927859933582409756)) (node (node (lf 1532087) (lf 1098987169857306694) (lf 1532087) (lf 1532087)) (lf 6241820701) (lf 3440913) (lf 9150548926545760272430)) (node (node (lf 4228341815) (lf 137450362978346) (lf 4228341815) (lf 4228341815)) (lf 66528037642313) (lf 3473761) (lf 9150666044325327929434))) (node (node (node (lf 14765260957) (lf 1157533967026012198) (lf 14765260957) (lf 14765260957)) (node (lf 129207314800843) (lf 108862657576986) (lf 129207314800843) (lf 129207314800843)) (lf 68727597867093) (lf 6346391615862070296604)) (node (node (lf 128654538801323) (lf 1114194) (lf 128654538801323) (lf 128654538801323)) (node (lf 65426780905495) (lf 8707773021182350671910) (lf 65426780905495) (lf 65426780905495)) (lf 2072701) (lf 8043600158137004769310)) (node (node (lf 16577388711) (lf 135249460641806) (lf 16577388711) (lf 16577388711)) (lf 6376054815) (lf 3490079) (lf 8043744286519220420662)) (node (node (lf 12819226783) (lf 129755928952906) (lf 12819226783) (lf 12819226783)) (lf 1117024664621220008) (lf 3457393) (lf 137449759113338)))) (node (node (node (node (lf 900812294652559497) (lf 17248977012) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 2105533) (lf 909817294212382734) (lf 2105533) (lf 2105533)) (lf 68727060930637) (lf 3375485)) (node (node (lf 1319069) (lf 108864805544006) (lf 1319069) (lf 1319069)) (node (lf 12322848423588720590862) (lf 1107994367903711258) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 1684415537923154006) (lf 6715398554930970476572)) (node (node (lf 97318524510375) (lf 13154451482) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564368585) (lf 9224434979833511772202) (lf 14564368585) (lf 14564368585)) (lf 115457138711704186634616894) (lf 9371927861033094037534)) (node (node (lf 67624193450011) (lf 16509747226) (lf 67624193450011) (lf 67624193450011)) (lf 1827037) (lf 3440961) (lf 8855419042361449857082))) (node (node (node (lf 792721505079378056) (lf 1125988427059118094) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 179226167279687) (lf 13154680854) (lf 179226167279687) (lf 179226167279687)) (lf 1135039063399415980) (lf 8043483056850111528976)) (node (node (lf 126456052433063) (lf 1157562556476244038) (lf 126456052433063) (lf 126456052433063)) (node (lf 14027448525) (lf 1125993376337838122) (lf 14027448525) (lf 14027448525)) (lf 113643749955257345633878072) (lf 9150422815860589019164)) (node (node (lf 7583703081) (lf 1062942979675488298) (lf 7583703081) (lf 7583703081)) (node (lf 138003676356811) (lf 9224281872839343685702) (lf 138003676356811) (lf 138003676356811)) (lf 2105585) (lf 7527172396562072010796)) (node (node (lf 4094009373) (lf 129753513033766) (lf 4094009373) (lf 4094009373)) (lf 1917158) (lf 3162451) (lf 9372081008709192351820))) (node (node (node (lf 10330573028833030774806) (lf 141300800765978) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 128107668906181) (lf 108864805060630) (lf 128107668906181) (lf 128107668906181)) (lf 1144046262452797614) (lf 8043591147639215128600)) (node (node (lf 32438747504683) (lf 1157560360003092588) (lf 32438747504683) (lf 32438747504683)) (node (lf 134705007206597) (lf 1108013062688784488) (lf 134705007206597) (lf 134705007206597)) (lf 67627146502203) (lf 6862945487022662680606)) (node (node (lf 16443187381) (lf 127552476479570) (lf 16443187381) (lf 16443187381)) (lf 14832853197) (lf 3211543) (lf 8043618184630142189620)) (node (node (lf 4228309023) (lf 15570862184) (lf 4228309023) (lf 4228309023)) (lf 1621357445551554600) (lf 3162467) (lf 9372081016405773746266))) (node (node (node (lf 17044242358287) (lf 1157554857747251238) (lf 17044242358287) (lf 17044242358287)) (node (lf 128657491869899) (lf 107763279904794) (lf 128657491869899) (lf 128657491869899)) (lf 1675407239156768820) (lf 6862900449926877265948)) (node (node (lf 59927477723179) (lf 78074452557838) (lf 59927477723179) (lf 59927477723179)) (node (lf 1108007568621101254) (lf 9224434977634488516646) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 68727329366109) (lf 7822257243650597011486)) (node (node (lf 8120639541) (lf 11140382742) (lf 8120639541) (lf 8120639541)) (lf 14967070935) (lf 3326247) (lf 8855419040162426601526)) (node (node (lf 516153) (lf 15570108498) (lf 516153) (lf 516153)) (lf 7315742763) (lf 3178869) (lf 2105370)))) (node (node (node (node (lf 43433863553039) (lf 141296773808142) (lf 43433863553039) (lf 43433863553039)) (node (lf 2105521) (lf 1125990076326559758) (lf 2105521) (lf 2105521)) (lf 13429788193594314408012) (lf 3473789)) (node (node (lf 98967590600869) (lf 141302815031400) (lf 98967590600869) (lf 98967590600869)) (node (lf 113813078204559) (lf 1126035154961088538) (lf 113813078204559) (lf 113813078204559)) (lf 140204444672215) (lf 8043591149838238384156)) (node (node (lf 96218744414351) (lf 137448081276954) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564270233) (lf 1107994373138595910) (lf 14564270233) (lf 14564270233)) (lf 140204578889919) (lf 8855256902879259574312)) (node (node (lf 16845873339) (lf 1605796) (lf 16845873339) (lf 16845873339)) (lf 1826977) (lf 3547567) (lf 9298239979323086733370))) (node (node (node (lf 3557007385) (lf 141298653020182) (lf 3557007385) (lf 3557007385)) (node (lf 126457663258823) (lf 135250937036822) (lf 126457663258823) (lf 126457663258823)) (lf 17114734823) (lf 7896026197850478526480)) (node (node (lf 101716168335525) (lf 1157559258209747018) (lf 101716168335525) (lf 101716168335525)) (node (lf 16174948557) (lf 127556503502952) (lf 16174948557) (lf 16174948557)) (lf 9445854497302006923448) (lf 8043699236229295472668)) (node (node (lf 11879686313) (lf 111063828856906) (lf 11879686313) (lf 11879686313)) (node (lf 1126021967399051466) (lf 9224434995226674561094) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3350935) (lf 9372062976718496792620)) (node (node (lf 12685107373) (lf 13154730026) (lf 12685107373) (lf 12685107373)) (lf 15638257831) (lf 3293523) (lf 9150548947436481200212))) (node (node (node (lf 50029859676187) (lf 141304022384666) (lf 50029859676187) (lf 50029859676187)) (node (lf 8560262142083443769480) (lf 134153572876310) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1144042963649282222) (lf 9371864807339775852568)) (node (node (lf 1342130966160048171) (lf 1157562559697469558) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 134155184283844) (lf 7453250308979743342630) (lf 134155184283844) (lf 134155184283844)) (lf 140204578791611) (lf 8043555122140730982430)) (node (node (lf 134702591025317) (lf 1108015259832991852) (lf 134702591025317) (lf 134702591025317)) (lf 16980353237) (lf 3408153) (lf 8043618185729653817398)) (node (node (lf 8523341855) (lf 16778821754) (lf 8523341855) (lf 8523341855)) (lf 136904835915977) (lf 3309923) (lf 137449759055994))) (node (node (node (lf 52228882915343) (lf 141300398899242) (lf 52228882915343) (lf 52228882915343)) (node (lf 12249124504285802504266) (lf 1044928579017981978) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 136905641074869) (lf 7822131141761518780444)) (node (node (lf 103915460059301) (lf 891790800672309262) (lf 103915460059301) (lf 103915460059301)) (node (lf 1108007568621101254) (lf 1098986072627380266) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 114852675792889672658288700) (lf 9150422816960100646942)) (node (node (lf 12416639157) (lf 671766) (lf 12416639157) (lf 12416639157)) (lf 14967038159) (lf 3195179) (lf 9372026953419035902006)) (node (node (lf 499761) (lf 16778215506) (lf 499761) (lf 499761)) (lf 1941739) (lf 3252619) (lf 17248370730)))) (node (node (node (node (lf 113261375783055) (lf 891801246435426318) (lf 113261375783055) (lf 113261375783055)) (node (lf 116561924391109) (lf 9224281842053018107918) (lf 116561924391109) (lf 116561924391109)) (lf 132507057873069) (lf 3383707)) (node (node (lf 1368103) (lf 141304022990970) (lf 1368103) (lf 1368103)) (node (lf 13893165199) (lf 1062940782531280934) (lf 13893165199) (lf 13893165199)) (lf 140204310192311) (lf 9371765730346996776988)) (node (node (lf 12819226791) (lf 1044926382142717990) (lf 12819226791) (lf 12819226791)) (node (lf 51133398212635) (lf 1126010970671366218) (lf 51133398212635) (lf 51133398212635)) (lf 2105473) (lf 7527172394363048755240)) (node (node (lf 16845856939) (lf 15839035500) (lf 16845856939) (lf 16845856939)) (lf 1777873) (lf 3293511) (lf 9298077857433082495048))) (node (node (node (lf 434205) (lf 129753177489430) (lf 434205) (lf 434205)) (node (lf 57730333745223) (lf 1062940778772611094) (lf 57730333745223) (lf 57730333745223)) (lf 16174932143) (lf 5829873772398985314328)) (node (node (lf 128104984289445) (lf 141303082745938) (lf 128104984289445) (lf 128104984289445)) (node (lf 16174948497) (lf 909835987386449990) (lf 16174948497) (lf 16174948497)) (lf 69827377979483) (lf 8043744272225569259548)) (node (node (lf 16174686377) (lf 137452107923578) (lf 16174686377) (lf 16174686377)) (node (lf 6241869901) (lf 9076861044835752968266) (lf 6241869901) (lf 6241869901)) (lf 3514795) (lf 8043618181331607306286)) (node (node (lf 16980091061) (lf 127554758180906) (lf 16980091061) (lf 16980091061)) (lf 16577781959) (lf 3318163) (lf 9298140915524447191126))) (node (node (node (lf 1270064576834289691) (lf 17248321618) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1486246156383649867) (lf 1062960569982205974) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 16175177961) (lf 9372026936926361485336)) (node (node (lf 129205167038635) (lf 11409621034) (lf 129205167038635) (lf 129205167038635)) (node (lf 65427317907539) (lf 891803991187963942) (lf 65427317907539) (lf 65427317907539)) (lf 1144052860663447738) (lf 6862999530218191224862)) (node (node (lf 65424633159703) (lf 108861181181966) (lf 65424633159703) (lf 65424633159703)) (lf 6376087631) (lf 3244315) (lf 9371846809433940754486)) (node (node (lf 17114325179) (lf 134153707094086) (lf 17114325179) (lf 17114325179)) (lf 136904835670185) (lf 3244397) (lf 17248583816))) (node (node (node (lf 122058542678175) (lf 1157552658992398378) (lf 122058542678175) (lf 122058542678175)) (node (lf 130306960629957) (lf 13154009114) (lf 130306960629957) (lf 130306960629957)) (lf 136355885252788) (lf 9150296715071022415900)) (node (node (lf 846773498580123812) (lf 1107963582786486286) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8120901717) (lf 8560181056392919564330) (lf 8120901717) (lf 8120901717)) (lf 139105067245757) (lf 8043699237328807100446)) (node (node (lf 12416622745) (lf 11140382746) (lf 12416622745) (lf 12416622745)) (lf 17114587295) (lf 3326251) (lf 8043681238323460374586)) (node (node (lf 1564861) (lf 137454792163436) (lf 1564861) (lf 1564861)) (lf 2056427) (lf 3424633) (lf 17248600134))))))
set_option maxRecDepth 524288 in
private def p18694 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ca42b9c095020904be18185290a5e1ddc295877d074a0e6c329840f0ec215cc09785fd050915ce294852d0ef60e8410c821302ea18e43e3412f8a5214b43bd87650a561df4233812f08f61f92097c5290a5a1dec3b282ff0a561df4233851f095e180c29e85730a5e1ddc329840f0ec210443948303074a0e6c10b820f025e0a140828253118e02cc24180950e35194e18187e1118a094c44c463982e605d438d80050ca504be09781310e36000c31c45fd860614a429787770a561df410e8761081e1f8412988c486070fdc294852d0ef614bc29583a1073610b42fe82ff06061d943af821d05a12fce19588b097e304c4156845c8e9b06b427d45fd8a520e6c10c820f17161a7c3a6840b0a5214b43bd852f0eee14ac3be851f07420864109834b036613ec2fe861103f205cc0ba85390e36194c2f1805308ba0014154875e971714a4296877b0a561df41d0839b08ca119c5c545fd83660d2c25784fb0bfa179630986108a77179429d857101651f1e02986528e9b14a429787770a5a1dec1e3875f07ee14ac3e3842f085a1d3410e852b0a521df4296877b0eca119c407474d8a5214bc3bb852d0ef60f2438d8213041e1d340adc09502b515762a0855c8e9b14a4296877b0a561df43a6846911351f1e294852f0eee14b43bd83c70ebe0f2438d83c507ee14ac1d283a1085e1f1c12a852d0a56085c10983af08fa0f0c5f7c095018d1f1e297852b07ee10b429487770a5a1dec1e3875f08ab087423d445388aa0eb4229469f80d61a7a3d4c52f0a5a1ea420787c697db14bc29583f708592fae295852907fe137a5f4c3bb04752e7e5ad85b28adf15bc5cf822e96a303b45a84be787b612e2346cbe7035206943464be78d1206c43584081840e0e540404be5871a143c5e885c097c7023c0344be18266040a5efc30f05a52f56158837117b22f541d4826508c70c3c11242bb8a5e0aec2314bdd8ff21fec10d4bdb8a5e118a5ecc34d069e08922c6c58d03f92d461d58b5101ad2f561588bd507512f4e5e981fc97af02540654bd5848a0a8a2ffc5410b99172629d85fe8a7f14fc2e4838c97a7162c5e8c61f0c39153e305854e979f1224246865a979b2b341938ac897970c5425b4bc982a202725e3c05f0b66157e2fb855e978b066c0b1814897870f7c25c47f18fe61fc410d4bc1826e06f404a80fe90cb0fe41d7486390c6219410d4b8f858e2e3c2a745618ac217842bd4bbf87ea097c5b9cb7301b12ef61ff8bbb877a0eba5dccb8f0ad12ede5c685b297270b8c5c9822e976b0eec1d74bb388120eba5d8c403075d2ebe2018894975b100444a4bab881209ba5d4c401075d161e30f8586974f100c0cf80ea97030ffc1d745138a42144a5b6c1fd0bce17a42c84b5f8bee183244ac3b9075d177630485dc8f9f05540a4479982122db406b45a782aa02722bfcb81014115462e883aa899f15ac2f0855089970e6c1ca833489930ca45cb44c5874a086410b8030898714ac29484c3098a132c26787ce898714ac29484c90f2a130c3cc44c9899212f43c94531813e14bc295852907360e5410b820707fe137426f819f0a621134227812505360cca29ac5bf0b3d14ce2e9853316bd14c61ff852b0a52137c0c485310a5e15fc22981070b4e22542bc85330ba614d41d54b9d89160f3411748958a5e14ac06d80d307ea0fbc076842f1169169e1ff852b0a52137c0cf87f68aff0ffc295852909be067c2bf87f684bb14bc295826304ba0fb4138842d110515fe298828707fe14ac29484dd063615fc29985a70a6a098c40045358a6214d2448c217041e03fa2bfc5d3075614d61fa88008a6322441d883bb07720ffc295852909be067c26e831b07420e541778895174e14d417082c70b6214c42b48599014a0284117815f0afe20f25ccc06d00bd15fe297852d173114d618d8ba70312221c29a857f045e227617188428aff14b429583a1073608f444e8223028a11f416945358b32167c29885350aee15b406980a101da2e7229bc5370afd2e9e2978529020e114c143829b172e221c084882c912b0ffc295852909be067c0c4852f10fa2254083810908a60a6c412489590fa2e9c1f788bf16fe22525d3cb5d10f922461ff852b0a52137c0cf83bb10f2062426e831b174e2d741fa83ef114222a45bf8890974f0eec2978529020e04242298821050e0a6c45083f516e92e965b4822c974714dc2b74ba18ade08c45cfc5370b412e76058809910c11dd6050859f0b7e15b21e5c52f0a5a0f2c1e6877497372e441184b9987960f343e14b9785c22e561188b93858e2e462cc8b8f8c1616c25c6c5f70b4d2e2e169876496ff14bc2958b7e970714bc2958b8297130b6c16345b78b7e16da2eac5d507552e1e1d582c50bab17545c2c5e10b692e0e07c842e97030eac2b4860b0ba12dfe13e842c96fb2de42164b7b8baa0eaa5a7cb4f0b4d2d4e5a980d896f309c45b7474b891a1d2a5bbc52d0a56055423e4b7596d6098a5b9c57d16e316fc2d44b6f96d609825b6c5770a6215a40504b6b96b2169a5b4cb610b492d9e0af80a296cb0eac1188b638ba22d86305859896bf15e406c4b5d87562d4406d4b5b8bee15e25acc53316af174c1d54b5585e2128a5a9c3ab16a315e45a7c5f70ba52d362bb8b4b8c1615a25a4c52f0a520464227486f885e21ba5a3c3c10949) (q (ReplayFast.packedGroup 6 0x14b41d2839b042e083c1418105044a026c12a80b10cb2028c2448bcf0f6e00f43aa473b90d61324424473991ae230c42b88bd064e2e5a396c84f07e20eaa391c85311660fc419582628ad30ee44108723105a2094170881d106214bc296852907360e541d8882910320cd419487c10f761ef42448568860714ac29483030f111c8e1d0839505ed18365ac860c8e070ca438840d38af21c8a067c0cf01a60ef410b82070426083c298886281a70ee41de80d28cb314b4294865d0f8a0f1c3d245d38a5e14b43e184890ed116d616584a90f6d16a61d0839b05a608641098051072a0bbc45688c11086235416582e30e061d8c02286588af715e445182e5107115e617082e71075034e067872d0a520eb429584dd0636137c0c4852f077614c443988670af20a6c435845305c2041c16385b50bc215ec06d80d307de03b443745798a520eb429584df0a62137418d818910d20fd41d583f50a5e14a42eb85d30b7e17dc2d4857904c6036c35cc2870d711cb6067853110391c8e44e88c08e3314b4294865d0f8a0f2439145d986520b8c16340cf819e0eb42ec829b0e2f132c13747118baa0b1a1e5c52f0a5a1c441e5875b07921d722ecc3bd0772084c103816907760ee41de881d0762176441447118a5e14b438b8719078e1c422ecc821105a14bc29683a1072a205c17b815f05ce1dac3b4856987920f1c2b7448b8e260f243b5434f8a5a14a41a7848b0912121c39d448b8a5214b41a7812b09161d22261cba101490c0e3df84c10f8109762ec83aa84af14ac0958757097e1d62034c4cd098e01a2067c39b072a083c10381a1066e033c12b888b10f6212c261832b075a14bc29582170426083c10383b1077a0ee41dd887f10c6221c43c825d16fa220a12ec52d0a560eac2e885d70c1616fc2cc85690b5202940508261173a09c43d487ca84af0e6c1ca8337041e081c0d08257117a213c261819116b9095e40a83f507720ef45ae8191109221541d585d10c1615a4052815f1065033e1cd8395066e083c10381a1020e033c445887b1096130c19583ad0a5e14a4229828716d60972068c3f50605033e083852f0a52114c143839b072a0cdc107820703420eb429580cf085a10bc13880ed01a22efc3a588bc81a30eb4297852b020e14a422980cf085a09c414380d10756175c2df85a904be22f40c8884e819f0e6c1078395066e081c0d0852f0a560e9410b81030506095c39680cf102a1ce425f873d0f2e1e0c20988b48e7314bc3c7878108262032396c39b072a0cdc29587390e561cb439e84bf11791d2e2618b528e7b1fbc19588148e731fbc0c888148e6b005400b86dc8e630cac1f88b6e8c3b14bc2948217040e114c22683bd0249155629085550c3e1874288434f8e7a1d2c3a340d5969a035215ac2b5069e0ea222dc52708b51ca615e80308e4311e41ab85048e3714ac0c0847509691c3e06e8be08df704e408146cb836613e2364c38f07260a0a363c30b06ee0ac41d4466387ee115a12bc3a50736085c107810304ad15be2b780a280d7045c07540698a5214ac034821907420e6c107863900d6198c365803905a61ee20b9c1730165152e2e5854a804f04c415680268d670924110468380921f6a2e7c52d0a52173a034c52d0a5601a40a2847c8cc3198436386b300b61a0a330c6610df6015c3ca406980d20e6c2958529072a132c26f8405066501a61cd820f043201a429486c90fde1c3c3ca86b300ae194c37d470f841e0e6c10c80690a521c3c36386530cc11c3e295852900b21b2c26388148d9314ac29484e0850b087414246b9820e114a12bc28304ae06c234fcb6d08b9198602c80550e1d197e0c880d88cbb14bc294839b0432083c32e806b0d911976294852f0c7200d432f44a189420eba32bc3b3075d095e12b880c8b1f07f4027858f0ab318042ac4653872a0864103807e8c23163c0fe45fd8ab218042a345858c3e16122fac4690e9915261c685590c02171229ec53d0a91159630f85648bcf182c2fa45e38172026a2a6c8a9117e0b8446742578a5e14ac29482570a9a1f422e7c661091619722a6c4130e71095e2978529081e105439a41b18a522fb429787ab0a561ebc107821704ae04140d845418a821532114c2290a732d8c1d5453387560624299425797da14b429487ad0a5e1eac1d283a10736086410b8213041e14e41e283c707921e8439085cf020602543a9806b0d72179c12b80c90786178a2f3c005006e195a2f1c4031691173e294852f0f562fb429581b10f5d14e6405852d0a5e14e41d883e28a7314a429c875317da14ac3d7852f0f5602540d8c1b10e6115ce297852d076e02ec1f1453996ee14b429487ad0a561ebc234880e8a3f173c1d5430387562d3c12f42a98a7a179a0d8c411101904ae0958b8b101d04be0628098825714a429787770a5a1dec097875f078e0aa4295877d0a3e0e6c10c820f08ca0c0c394812b082206c422e85e30a72184427d834b0d3d0c0e2fe852d0a5614bc097847d07ce0c0c10b820f0ae518e61d08219042601422fec5290a5e1ddc296877b025e1d7c1e3880a8907087416c412f8a5204bc3b085290a5e1ddc295877d081e0c0c406412f8a5214bc3bb852d0ef604bc1e4871b06060e941cd8285043a14ac294877d0a5a1dec3b28467060614bc3bb8217041e203440784110906) (ReplayFast.packedGroup 6 0x1b2e2db8b71064e162c162868384e20b2411243cf81da0f3c0588098879f09c42098221047a0f3a32cc3270ca70b2c1624471895211c231ec5e9075518e61108225047a0b24117863797220b0a319c2c90585187e0ab80b7013518761de8113016a02aa309c23d045d182e17082e5146118262e9826305b60a1c11d460184c62edc2e945f9864e174c5db858a8bc3048405545d78382142212dc25b0bae178453945f18bce124212dc993075616dc5b8855116c20ffc2f8825b0bf20b0a2ffc1b7020517e61d585b70ba62d5c2e682c90bf2055424084e70bea106a12dc5d304e229bc11283af05920eec1608a7104b608aa2f8c3ab0b6e2dc417085ef14e20c9c2f845f9859629d22fbc53f0c4d17d6076809c8be3098416282710592089456e45ef87fe2ed22f4c5b7058517862ea85d2845708ac2efc25f047a09c411045db849200222ebc3ff05c22ed457045d3864e0b1a2e5c28d046116fe22c82a90b85165e29186ca8b1314942fa45118a5a2f9a287c52d178512be29284ae895b1494256450d8a42143a27ac5210a21022e290850c804b022c01244ab8a4a12aa22ec52309e900ae045802a8113149c22e404f8112013a27bc52309ed13ee29184fa89e7148c27944f98a4613e222cc52708b116062cb85808acf172c2b345538b12154a2b1c5bf0ac516b62f485ac8b7718042dd45a38c02168a2d5c6130b5517462f085f08b9b17dc2ef45c78c16176a2e2c6090bdd0eae2eb83aa871b17341c645c38b8e0e322e0c5c50719164e2e1838c8b2317041c641fd8b2607f2043c59103f900a6045802880f7021c03d45cf8a561c822d2c52d1795167e04987288b3306dc38740278116009a2cac52717e100ce0498032805f024c0174031812600c2033c08f00cd0196047806480ff023403f458b87ea0982029c09100a5014604880508a1314ac28444b98a5a12e225bc52d096d12d629684b4896714b4259407d811a01f228ec5290a39141e29585068a0b14ac2824583825621e22b8c6010ae115ee0fe838d0bfe16522bcc32704c5132e2c581fc899307f42cb8594898b0ffc27244c387760a7c11d448d87e20fcc1f58b0887970b841e5448b8c3e160a244c8b905c222c21e5c32517290d3e1718b6486070044296852907420e545aa425796d2098a10cc329058d04ae0088bb0824b12a424840d390ba2ddc45b40cf8bc217e2008c3bb077a004200cc017003218ca041c0b10afd00461dc80108103083c1038531034100461d0839505de04ac4568081019e21cc4438109042e081c0088125075a0ec430e88c9050e034c297852d0e8a1d1c11883c90ee9020609588ad01a604ac45683a1072a0bbc04085d111ae033c1d68083089208641468717117108661cd8395066a1692041c843019e00441ca8219040e020c36d806f10a902062e888d711820e841ca82ef019e004410c839b066a020442a8329098a1c1c009863c825704ac1d0839505de084c1038169042e081c0678011024a0d3c2bd83b10a5a0c0c5bb83cb0212095c43f859911090f2e1d0839b05a614b4436886b0b6a21c2181c217040e033c0088125069e0eb41d8852f0a5a14ac10980c7112210bc18187270ed21db43b5871308220f244624303819e216412bc10902be20da095c12b08920ec42e8830307420e541778213040e05a42bd83ad17060f2c0748149012a095a1e5c52f0a560e6c1ca80dd066a2eac1e587270ed21db43b384110e2a234a1e5c39507360cd4294859f09121c543e0412b8a5e14a4109820708a60a1c0b48219019e00441d68217074a0c0c0188ba716ee2e0c1d0839505de0d3c10c80cf002202041d0839505de14b4295848b02560f2c24385790a9a1de445784e91155122e2cf848b0e76057c41d84c91065122e433815f10710f2e31b80130dc90c0e1ca83ad0736084c10383cb020e112418180e9033e0cd45d58169072a085c10983b1018e0e84177857b019e122c436883d1166057c452828d0985122e29687190ba6122c244c39507360cd4296859f09121c543de4303842e084c10383cb0762031c22483a1072a0bbc06e8beb02d2095e2658bab0606095c46688c310ae22f419386588607167c38a83030af2123432988a48b3f21d40af884687970f2c109820702d10f2e1cd83ad01d6039c296852b0742051431c847d05a60ec41d0839505de033c008852f0a520e9410b8213018e114c1518723098a0954005859f0b9e0f2c44b45cf8a5a14a439287a50d06173a392c489091a1e8a067c3bd019d1c8e1d68217041e2dfc08240cf8776033a38ac71517e6214238ac329064a213a32cc52f0a5a1dc43b783c90e29194e29685290cba1f341e4872484af095c034852b0256095c26087728ad314bc295865d0f9213043c740cf819e15a42e8c529075a14ac0cf84de8b3312a43b54569819e15a41dc85988b530c6c16345a58a5614a43d987b5097e1ec22cfc23d044600243ef43038a5614a418180690f1a12fc3c545998426081c0b4865309960e841ca82ef075a14bc296852b0a520ec408e845301ce03ac143829b028a11f42d48599115e219c451883911420c940af82e50ecd166639c873b01a60e841cd852b0a5a11f4169839505de0eb429782310b32167c30585bf0b4a17442b687230cb210b4138872d099222c41f8825e8cb308641d0821300a2))) (q (q (ReplayFast.packedGroup 6 0x81e40083f10e2a0e5410b8213041e081c1444395900201a40088b5707562e342db812b84c60a1c5c4823a81032d7c5ad80d9082a1342034c06910160f3c008852f0a5a14a41f180b10256041c0408287089a0fa42bf42578322036a095c52f0a52147c040c0811002104c29780110a5a0f8411e825707ea22bc42b822d0b362e3413183271185020640083cf082614bc008852d07c208f412b839b072a0cdc22a859b07ea04ac040852b0a5212240c8832b0c651226116884c88ab2004209852f002214b41f0823d04ae0fd45c6873d04c5095e095876b0b06220c445884b045a0fb41958256882714c41e7c3cf00d2202a1e7c3cf0a5a14bc00883e310b203143ee43cf8ae61fca1d0c2e702be15ba181c79300aa1b12140c4e90c1a134212fc5c90b8106c603681070045034e37886e30092191a034c1b108aa122409580d300d20a1c3ff83ed0ec2004429785290fee097c40a83ff0a6e113a12fc7f707da097a034c3ed02560044297852908a6113408383ff00d220543fb825f8aa21d8c2e383cf0fe501a61f6812b0fee20545ab8b6f16b601a406d41b18912115418180d311360e941cd876b05020e841e28255025606c4209887707da14ac2948b5704be2d6c18d80d9031201a4270889e882714bc295841283631dac297852d0a56085c107879b0f3e1e7435c846907921cbc0d8875088ab122406984a302561dac44183f50e2e22a2181c76b0cba22a438f830308aa128e3b580110a5a14a416d84a30a9911563b588bf0a5a14ac22a863886071dac32e871f091204ac44183f504460b243b588bf06060eac2a685e88e3f1dac32e88988827104c20a87a68d7314bc295879b08221e7a32ec303091214b4295847b05920fb45bb885b10c2217c29cc2e10c7906c60d8871e8913034c29c876b116a04ac43d83ef0aa22d844508489045d14e645080d30a72004429685290e8a128a29cc12b10f61dac45a83ef0a7108a6243822881a7034c1ff852b0a520e6c1ca876c8bbb00445c04537820e0fd4295852904ba0eac29b8b7101b61d54131456983ae13d220dc4850a19034e069823d0ed60e941cd889f05060882198c0b90019097e12e83ab0a6e2dc435c40d384be034c32e84bf09760e6c1ca820f040e0cdc2b4812b0341097e06984bb0a5e14ac1cd839506621c543e440d381a608f420d812b0ed61c94441825f04e2177212fc3f107562dc412e853704bd1c961e3841109d21cdc25f872509761dac296839b072a085c1078b7702020cc439947378ed614b42948217041e1cdc0808b770e4b1d8c442441b81a60fc41e384bb047a0044296852b07360e5420d876f08260cc43e5832504ba2d5c29b8b8d04be2ec443e425f87e214bc294825f0b160a1c034872508a51dbe3b5880c8bbb088444c441b8ed620341f8876f0bba106a3b7c27104421fea3b1c3f104ba2d5c29b8b8d0ec61ae6297852901ae1ae4131451f850e114a20cc5c50a3d06c604a810081a7224c3b588b5047a0e941cd80d3081e106414181b081a71dac45a83eb078e08f45bd85d104460b2423680d288331dac45a83eb097e22c45bd8b850832088a3b6c33309b91dae008876987ee0eba244c48911411d7e3af84588c671e5431987928ecf17942c94765864a1c423b1c06901b10f462a885c707a107465a581d08ec32e9412f475f855218923aac31b0312138238cc0b9015518ce25f8b7482f70fec135405382f612da002c0050306014a309c5e50b1917d617282c28107042404145df802e00a22e6c3b1075d15ae1de89a688df17d406c431f826e040a16fc1bd0266086a16ec0b90131096e1dd823681df124412d80ef01050ade27284df06a21d2212dc25b17020a3e1de89ac85132024402821a84eb12a42374083810609d212dc25b01de0a22145c755027e088415b8bda8513020c248827596a2026212dc40b177a096a139c31300a108fe5ab83ab171a14d42ef40cf819e15aa115c2e10e3103be39085ef04e603bc4e641d182ba028a077c5ef04e612ec5ab83ab171a14d44ed827504560a2c144822f047a088413889ef047e2d5c5c6858b0aa2179c2e689891006201c18f81d10a7e12a41e3861901dd09d6173897684e718cc2058bbd04b604241d585b704e6174c4c1427396ae2e3417082dd05be2614193826104c609d4139888d111e0a3a2fcc5f90ba609c42d8822116c2184a319c3ab0a6a16dc365875f0c6608f43ae89848ebf0b844c2441785ca105a3aec2e1045d0ace15982368eb72f4c27a475982fa0322304c32716ae0eac5c685b70c111d5615d813f027602623a9c0c30e9b055c04d4725820e036a149c2930e491d2e27284dd037614223a4c1bf0a111d1e0bd84b48bbf0a342ef822c892312444ce474585b608ba2eec5dd0a3d1cee5db82c48e730b2c541472d85960b0a300c3270c01106616482c4882f057c02640ef8832105c07784f68e530924111472782ea15ea392c243046d1c8e0af80a48acf159c0fe45ad8ba625f2147c28f0b5a170a390c3b117011c6629c861304460b2431e47178a7208ba387c22304420c241aa83a88dcb08f436dc2c9044512461d585b709221b6c2e98a64892315441ff83ab0b6e2d8436d85d3075e0eec2488a668db70b842f78998892308bc11e8632891f042406b41d18922123c29081d10bee13d2319c6330445) (ReplayFast.packedGroup 6 0x1a020c7c4bb072e081428e84850126023c276818f046608a402b862d055a0a94356843b0d4908ce0f9830702ea0e7410684bb0a0e01a429183230642024c042808f074e0854119853f078a18145ed84ab09d615ec1d280570c5a04c435643a58126023431881310de9063e1ce820d0976141c03481f3072e081428e8485074a063a276c08d011e1bdc02b86ae80d302340478068874b024c047822900ae074c3168691055a10f435642298126023431882ad054a1bd421d86ec83e7023404780910c82015c323418f83e207bc0f9832306420234042808f074e085418382330a7e0f1430285eb17b612ac27484590dea015c356416189760e5c10280250a3a12141ce820d0a0e024c0468085074e0854048816117b613b40c786f30c761e4c32a87910f1e148c0d98175060e04c415682290a82132403a8026831f024c04680850316063c12f80550e161c3431a83a50e1113b60498085011e024435586c50d8618bc32186c10316063c1d2c52302ea0c1c09882ad099208a630385ed095613a422c416189760e5c10280250a3a12141ce820d0a0e023404783c50452062c0c783a502c212f636180550e15058612f848501260214047852502ea0c1c25685fb0c06181c2c282a9099212f411984ed00aa0dac1b380730c5e1aec35f8161024e112c24f868e89db024c04686350bfa049c384843d0db912f6049808d097a015431a85fd054a1c2421d8700897b024c047862f0bfa0a94360843b0d750e960c8839d041a12ec283808d011e0bec36284ed1102100c32b42fb80aa0d2c386425f811a023c048864900aa190a119c52502ea0c1c12f84ac8453024c0468085011e0244379863b0f261aac32a87910a460d2c0ba8307095a180c30282a90bfa1e3c21d878506d60a9429f4025873a083425d850701260234042808f074e085404886610a421dcc3b886f30c761e4c355865506da0d2c1148131025a049c3c7871d074a2f6c1ed83dd087e1e443bf8785060e0aac00a85c30a7a0092114c08f0d560e7410684bb0a0e1e4c1a581b3011a1bcc1b681d701221954049863b0a4202141d3821505f607f426486290c0e144c24287750f1e2f6c1e282290f220f643bf82ab060a15ea114c08f0d560e7410684bb0a0e1e4c1a584bd011a1bcc1b680910caa024c31d8521010a121c18387890a7e12bc15582a509d21dfc11487850466229a3bac085099217b40488655012618ec1d18211055a17f42bd83c5060e12dc3c842fb811a1bcc1b681d701221954049863b0a420e8c108808502e205ac0ba816d0e3a1d5c3c8874f0ace1e3c1568775096e1dac242849d0f0e144c3c482fb0bed1dd61e283df08b61dfc2f583050a7d159e1d3821507b62f6a043c0290a7a021a03dc04502d6159c03d4773811a023c26684c1079d1dc6046808f097e01a603486f88edf0b8439644678266041217fc2ff08ce12aa3b6c7210a390dee1bd807e8ed7060423b84b88ec704e40194761859a0b3c1d4475584fa09b23a0c4030e8115365f4854d04b51d461fc84e48e9708641948bc68e8b0fe427e84e28e87092411c430f82aa1202133c4050e9509961338265061d1d0608e80ea8e7b10041374449875a09ac22480ea8e6f05ec1b8826c8e67055404d4451877a0464228472f8b160fd45b94725836613da38fc17d02ee02b2298c0f70a6203a238bc177013517f609882ad08b50be60ba8307009e17f401442f585f20e4417a47158026074c03d45cf82ea12aa162c32905890bae25384a505d612e220ac0fd01f6086a15dc1bf0b9d08ee119841504420d5411141e58476114422983ff03c90ace15d82b317b517861de85e08e1f100414d826a8dff0b8c16146d7827202620bfc3bd01720b7438c861d0136047c0bf80108b3f0edc056417f8b3e05fc04d459f800e167c19844d986e6136428e46d583d2077c07546c7862a0c4411146b9881207840ec80ea8a5f1024306809d013203a40da852e8ccf1024187826a882b10541bb822306120ea2187c22504da08841878371069a0ac41d4454d86de153232ec76709ed18ce07480e70132027430681b50c6518e620180e68a5f102429780e70c67076c09a821a8c1b02740be80988bd3030404d45dd8172160a2e3c3bd024202ba2c1c099037a026a298c1b501390c5e25284a7061a12e2131c3c3015d045e1928262800b0c5c002406b822e100c1de853100d515fe0e0821a8ae703ac0db80e68adf043c09f80aa8a9b0c2c15a426384c614de5db82c68a6302ac07381d902f214b21bfc37d06fe115a297c40901d114b609b81b7043514ae04980910172001a294c093011a045c00d4431885e10c40df83590a09147e1e182368a1f013411885530b41126e3a3849b10c9134618684b689470614287416f82de11a425541e586f2079424f851c82f709f40bd4489838210ac283445582a605221eacbdb0a0e0f545c042df837e0ebc1ff85068023004416f444d80221c3a15ac0110569105600886c6882700445ea43a980220ea210dc01104350f861648b86879f0c0c386406980ae1ac2008c06900222ea21d2c7410e8612fc39f439b817202b2034c76b074a0e6c14185dd00d10e561658b8685130db40eb8be4842f2f4427a42138d6e1bfc02a878081df0fb407742078cce1b5c02c86d480d3081c03487e90d66227a107c2e50c79)) (q (ReplayFast.packedGroup 6 0x6ac013c07900ee07f42a58026835706cc1a582ad02620c1c0ba857b071a01d42a08026819b042c04580910caa023c35580930c760234379802507460844042820d073a06ac066817102d605b438e87570e9e159c190878f0cc20ab41b683470a1212d42518303090a1dfc1a5830505110d1e0488655011e1aac04686f3010a119423b84750f0e0c0c1a383010cb9042e045808d0de6009404785270a42148c3eb878f0cc20c0c2698437075d03360458345035603340488655011e1aac04686f3004a0e8c10880850b1a18442f2857106ca1c7401c8787021612e41e280b286cb022c1a281ab019a00941b24345811a1bcc04781d7039e198419087568357023c04586ab011a1bcc106839d035606cc3a7834506050d960488655011e1aac049863b011a1bcc1d1808503fa16342f281930efe128c08581a780721e1a0c9c54b0465042e232847306060d2c27b40cd812618ec09681310e3a159c3c7408b804a024c0468085011e097c0458055034e18d4066838307160e1c18082fd060a0c1c38287070dfa1c2c08581ef0cc2064c1b284c9025a04c4369825d0e110d961d1808d02e205b436986e108ee128a0c9c3a304220234314861b0a1a121425a846508e6064a0f7c3a3072e084410284970201042e046808f038e073437383210cc10336046808b00aa024c31a81a704be0094042808f019a1b4c0968171021619840f787090a4e0ab41b281c70dce0c8438583c90056151c2b8817286cb05c4096832383fa0bee2a5802a83df024c0468635010a10ec21e870100421b74152873503921f4c043410b84be05c4049808d00aa18d409681a7010a14840e684c903fa18a42a5802b070a13d2066c08d01160154049863504be0094042808f041a0e7408580cd03de05ac0ba816d0dce1c2c37085670e120ab419086610646121424e870706ca1434313853f05f60d1623a85088647023402a80930c6a069c1d182110e3612dc3a382fb0e1a0f1423284f70c2e0aa42fe432187460e5c1088205093204063b684b6819b022c02a808d004a023c06681c9039a063436e8661087a1c24080870d0896110c1908397040a138c28e43218a2a2344444840d081e2eac5b788ba820308341ce850709a60bfa066c08b00aa042c049808d0c6a0094042808f041a0e74066812702621b74384843504ba10fc21e86fd0e02198427282ab06d2141c27a82fb0bed033604580550216024c0468635034e00941d18085099207f430d854b04661bf408086e1019a1c2c251846508ea0bec0c9c4f70e1903360458055011a0404370825f012618d4042810b034e07f42a582330dfa097438484cb0b0e132430d820d073a0334284847900721c12080c08b006e097a066c08b034e0154012808d011e083410a82fb0e1a165c27b846908221b841038095020203340c9425d874e08541ee8bda84670aac015410b811a149c29287090ace1c2a045c25f011e08341ce808b0d8a1424085810d88ea11cc34b803d0d79042e1ce820d011e022c36285070a12023433d81cb04be0e9c10a86c302c22f6c360823309a6042c0d281a30d161a5c0aa81048217023c049862f055a04c418381750a4a1194046867b010a132426581fd0c0e17b42b2848b0a9612bc2e783c908b20974086810b00260054349844b0d75042e047810b05fe1a4a12ec08f012618bc046867b00ee00a2086c3ef021a097217fc447075d043604780930c5e04c4046867b17460434349844b0d760054013410d8e2a004c5b3810c8467023c04586c5073a0834262850682c30e7410687210a0d034e1cb820509a6195c3b6408b811a023c33d81cb04be06a406986c302ea0c1c04584e702c1022e291808f012618bc046867b004a0e5c04283a7042a0814468808b0a3a19841b68233078a2f6c36081310eb508ce046808f0cf60db429180930c5e021411986c102620ab4264857b0c0e13bc2574233811a023c33d836d0a46024c317808509ea188c31386290b921324257812709de1a4c29f843f054a1aea045c523011e024c3178025011a02142428233078a12b42fd860717a2132409381310d261b0421e808b0cc108ce242802511a2148c04780930c5e0e8c0468085074e0e7410a8bdb11961b0409883c7081e132435a82130c0e12ac17f846509061af2069c1a90a46139c046808f0cf6072c049862f04be00941d18211010a0e9c10a80d309c219841198bdb096e12e4360848508ca04c404586210c52179426484f702da0d1434b82e988ee1af2119c0250fce024c048823307be001a119c093012200220c7c00f0fcd034e2738397040a034c28e816187fe138a069c08d011e19ec12f802509321a740228515108900961cb808f040a12ec012851d0772058424c849701a6063c0c8825f05d2015435f869d009608ca174c08d0dce1c1c0248233976220d20c7c08d01220e7410684bb0a0e024c042808f074e0854379863b0f261aac32a87890eae148c1a581b300960bf41b3816b039e20fc274884109622f6c3c78131055a15ea069c4bb072e081428e8485073a0834283808d010a024419083290646063c0f980690a4608cc02b822901a61bc417e85c10b760ba2119c08d011e19bc34c86a9008a05ac17e82e90b7a1574027418f811a023c1194161804a0e7410684bb0a0e02340478161031e08ce02d8059098e) (ReplayFast.packedGroup 6 0x73e0468091011e18fc23984750cee00f4335410d811a023c3f680170e8a06b4330825f021a1dca02ac08d011e1b0402a8708838f034c1d18211096e117c00b41ad872e081428e84950ed105863f681610f2105ce3f6808d011e0f3a0b7c0f901c90586046808f097904063f6808d011e1d5c37180570d31034e1fb8894819b0fdc2e640b385361cf204ac13108b101d609882ad0b7d018e1838726802f005c3f640258a6e0982010c32516dd005e1d1821101260234042808f041a0e74048802500c601d402d80590c7e18ac059867d0a4e04c415680cd002e198426281cd0a0e13d434086210c4a2f441a081a90bca0aa42c884f708b60c1c23283c5097219fa00bc0cd011e018c03a805b0126023402c862b016619f41568527010a08341ce80d3002e00842fe85eb0a7e0d04340850709a60eba010c06300ea016c02c80d3019a023c049808d0c5602cc33e82ad0262149c048863f004a0e8c1088085041a0e7410a83c50042121428a850711a21a041a081a90822164c2e0853f040e17942e484f708ca12e433f8175079205bc0fe86650cd6071c04a866d02ce031a010c017072e08145c0851c802f023c049808d0c560ab409880910c7e0e8c10883b107760ef41dc8447088a12dc33480210cea19fc00b882b103e209c40d83c707920e8417c40d3811e0234048863f05fa0c1c33c81ef0cfd0336047806300ea016402d808d06be19d41b08661073a111406681a903461a0416f866a819b01d4031805b00b2023404783610cc20d7c33a844b0cd20724048863f06ba19e40f7867f02ea024c31580b30cfa0ab40988527010a0c8a059c06300ea016402d808d011e02cc1b0835f0cc210ec33a40b380c601d402d805901a602cc046808f074e08545ed81610d020d0429183c5010a14fc2e085750b4603341208670819b023404783a7042a2f6c1e280930c56033412e867f0cca04b40b940d3811a0244047863f060a0c1c33880cd0cfd02ce03a808d00c6016c02c808f074e08545ed81610d0206a429180930c56024431f8025010a0e1415282ab0cea19c421d843f019a1984334867f039a049c0ba875a80eb018c0128093011a0214047820d074e0e7410a81f300ea19bc31880d3016613b40ba8101070a0ab415282ab0dea1bb4374843b087e0f5433086d900d2075409381b30eb5040603181f3016613b418380d3011a023c03a866f0686024c3188025010a040433083610a7e0e3431384f503e2063a080c0d300c607cc05984ed060e023404780750cde0d0c0428101071a15040498631039e1bb40d6843d0db2049c2ef41ad811a01d4069806303e602cc2768307011e19bc1a1808502020e3404981ad0c61073e069806303e602cc2768307011a023c03a866f06860214080838d012618c421d81ad874a063e2a0802a8203018c046807506be1bb42208445075d02ce069808d00ea018c0478101031e02cc1ae83610de207bc33040d3811a01d4012808f074e085429385210a461f5c37a86610df2034c5ed418f811a01d4047866f00c607cc1d18301060a1bbc374818f0ed600de01b86de831f03341d2808d0dea04040498631078a00ac2a585eb08b503361d382150199040604680930c620e9c10a82ad05561bd437480cd87b22f6a059c063011a023c03a866f0686024c3188085074e085429f838d0c3215d42a080b30dea2f6c2b383d90d9e1ba409682328167018c046808f00ea19bc1a180930c6207cc01283a3042208341d3839d026203342328509097201a41e28597081e1044375820701661bbc11982850dd102ce046820d042a11ac36f8105012a1b3c0b880b2819b0234047866f041a0e7439286f90a12022e23980390ddd01d6049808f00c6015c31680cd0d5a0ab4098808d01161984290807506c607cc01283a304220214106839d09ea189431382a908b60f14262850700d20d0429f830709da12e423286210bca189c042808f068213dc29f81ad06021a5423b86a6819b0234047808b0cc2148403a809300c6015c1b181f3004a0e9c10a809117b60f140b084f500d2138431186270c520d0446885c9019a13b42b383d9031d0336049808f0c5a02140ba8307095e14fc27882a509921a94093843f0d21022e049808f00c6015c3168025011a0e9c10a808b0d5a2f6c21e843b0d2200840098721105d022e047806300ae07cc01283a3072e0844102808b019a13b41908699008a211428a8100819b024c04780570c5a1a4400982ad0262149c1b181f3010a0c1c066810b871a150401440cd811e024c046820d073a0d0418e86b10a0e134c1d784450042208a045c44305fd01d6049808f00c6015c31681f3011a07c40eb807500e2074c0e786610d221a6421e83210d5a13b415682f880c70234047808b0de6018c3c780cd03ae074c330843d0e7d0336047808b0d56023437983a7042a018c3c78bdb02c20c0c0d9834b012219540668791060e05d408580930c76009404282890cc20db427a86270c5214fc26482a5024e1e1421f873e8513024c31d808d0de6021421e843b0e7e1e14093836b054a15ea0d5c36d0ad1018e048808b0caa03343c8830702ea042c04786ab012618ec04686f3010a04c4156806300c2009a031c0910caa024c31d808d0de601d403882f8804f009c156813100c615ea013c131004d01e609881750366)))) (q (q (q (ReplayFast.packedGroup 6 0x5c02a803d004e018c0f98093011e18b4342812d02e208441d184b9078a102c22f86ad0a76165203bc3050481018e10883a3002600f425c83c50fda005c046808f00b61994031845f0cf9018e046808f0fda004c02d80930c5604b400b840b00c5009e3f6801300aa08441d1803d09720f1400b840b004e01e4049808f0c5a01dc356407984220e8c009803d09720f143f680170816024c046808f00b618ac33e80778262018e156828880ab023404784ed00b619fa013c0130746084404780270d5e00f4288402780261fb41d18211011a023c02d867f039e1442009c7ed002e0e8c1088093011e009c355862f002604b4098868700aa018c0b083db00e7034c25b4063802e009c00987ed011e1aac049862f02620154094868b083e04b434381270d2607e4046867b0122190c1088205060e018c0278045008e1a7435f80a7094205a2031c027002608cc0b9808f012618bc094868b002e1fb4355813100aa10a435b8349054e07dc0fd808d0cf6102c04285570ab217942e084f906d6097435d401580de01dc2a4804e8027023404780270cf6024432180930c5e1aac3f6806300e601bc00980150d261aec225807b03ea068c34b807902c20c1c027808f004e01cc046867b012618bc0098693002a1aec22586ab0fda198408680770396155203dc08d011e1fb4013806300e619ec049862f00261a4c00a86bb08961984290810d00ee01bc35581cb0122190c1d18211010a05ac0b0807b099618445e885590a1a013c2428301096a11cc35e410d811e009c046867b00e61fb403780630d56072c0488643002e0214106839d0976062c28282170cc21484086816102d70c1c0ba858e810f1564027407380c6069c04780270d561fb4046867b0396024432180930c5e005c042820d073a01cc25d818b0a0a085c3308521021a021a039c063034e023c01386ab011a19ec0e580930c5e005c1d18211010a00a42a5807302d6058425a807b0e361d1434b87d7034607f20b5c08f0126009c31781a7011a19ec048864307460e5c17c804705e61afa039c08f0126009c31781a70052150c5e8854b0d56023433d81cb0122190c3f6848502d6058417c8045008e01cc34e86bf0a1a127c330416b80c6023c01386ab011a19ec0e58017010a01ec0b681fd034a068c3458697084605ac03c416d811e1fb400b808d0a421f5c33083f902d712541d7407b8122023c013864302d605b434e8697064201e2031c1a7011e009c35587ed011a19ec0e580930c5e018c1c081ef00f619840d580290a86084c5e8841a842707bc04780270d5605cc0d48523011a19ec0e580910c86005c20583a3042202142a2854b0bca07f422e817508ca12d40b041ab804e023c046867b012618bc00a86bb00261a4c3f6807b0cc207bc0d386ab002e102c21f81ab0ebe015203dc08f011a009c33d80930c5e084c35d807b0026112c349407b804e023c0b98063011a0e0435581a90a46069c33d81cb0122190c049862f010a01ea109c08f004e05cc031808d07021aac0d48523034e19ec0e580910c86024c3178085002a01ee03d869d0642021e0b08175010d07be0b9808d011e009c35587ed002e0e5c10284bb098207bc3304063811e009c35581730352148c0d3808d0cf6072c0488643012618bc3f6808504261304330825d0d7600541b5807b00c61a74190816084bb12ec1cb8205011a023c3f68173004e1aac26086610a3a0ee422083ae8427023c01386ab0352148c0d3808d0cf6072c04886430fda005c20583a30422021427c860f0c32186c5e884c902d605d40b6869d02c21a5c190866106da143429f848506020ba425a41a7811e009c355808d012618bc3f68017054e0ab4152821300aa1aec20e81c6820310ec33040278fda009c01a825e80f3005c106839d08ea01863a88504804f1fb400b8093011a021404780910de6195431d806100f204040b08525060e09dc3a282170cc2075c013878f07ee069c3c281c788720eba0d3c0850fda023437980930c76024432a810102c21494183807900c2023c00b82770e8a085c33081d7004e1e3c1b682a908160a9400a808702521cac2138173069614fc30c84fa820301e41548061012618ec04887ed002e102c1d18211010a0d1408087d509720f1412e878f0a220f6400787e282031fb41a2807905520184049863b0122195404686f3002e102c042808f0e8a085c330852102021e3c098802709920e1c180861b0f0e13ec23987928203071c00b4079812219540ba816d02c21d3c03c8477034d01e6048865502ea05840b5810102e21c740fc801707460844106839d0a22126c3c7850500f205ca154c46504ed01e629180930c76024432a808d0de61fb400b840b074608440428079055a058425c83c505131654142c2fb0bd509de048865500721e1c1ce83a305a5018603087ec84c313ec153876684bb04c4156869e8467023c049862f0d561fb400b812902621a2c2138054842f0e5c10281ef81a614720e9c4250ee106b615385930b5609da045c08d0fda073c01e8057011607ca01ec7ed039e07cc00b874508ca102c046808f035a19840e9847308ea1a9c01e869483a70234047866f03ae0d8c03487710682074c27941cf802e1d1423287ed08160234047805900b606b433084cd06c207340e78681035211740e9c2170c1d) (ReplayFast.packedGroup 6 0xb8431b405182aa1f3c0c4846e809f03e404e403d8306014201cc1c106ae141a01bc45f07c500ae158822080530cec1c78338804f044c057401785ce08ba00ac3ad04f20884158826a8027023404787ed00561984009801500b6016400b8029004e0d7c33a844510ca085a014c4bb042d009e046808f0fda00ac33080270026005402c809100b618fc18380930c56149400b840b010a00dc0f681c90cd200e4014868109f2186429f82ad087a19f2014c017004e14943f68013002a016402d808d0122023c31f8307006e07b40158661039219a401c80290b0206340f880930c56102c04280f1007a081a01cc08d011e0d0419f86810ce6108417f4037811a023c3f680270026005402c809100b618fc18380930c56149400b840b006e17b401c8207034a04a4014838906820cfc3408673084a116433e40298c36102c0468085011e0e3427c80290d0100e60478093011a18ac0428039071a0a9c1568673085219f201cc08d011e013a01bc0270fda004c00a8059011a0244047805b0c7e05d4049862b0a4a005c0428039040e00dc027c341067e1a042158672806f1fb4047808d0026005402d8085004e149402c80930c56024431f81750072081c1838017081600dc340803d884e01d433e4039834a04a42644037804e1fb4009801500b20234048808f00b618fc0ba8307012618ac2928017081602140d484f90992186409881290a7e19f410382a7085219ca015c0270fda004c00a8059011a0244047805b0c7e05d418380930c56149400b840b010a13341b081cd00561a041a081a909f2186430d853f09920a9c15681290ce619f42148206805700540e6801306c2133401387ed00b20234048808f00b618fc0ba80930c56149400b808500560cfc3398425085619f41038131034a1d6a015c0170fda004c00a805900b600a40e68361099a009c0468091011e18fc1838525010a16445e8850d090a121c33c83a3072e0bca014c08f0126023431582a7055a19cc212867c802b009c29280130fda005c2058093011a021404781f3060e00a42328745002a015c1a18631042e19841b0802b0556015401b853f03ee04a430c84fb040e109c034402b8026023404787ed002e00a43a2801500ae085c3308361012618c41a1802703e60c1c292840b010a00ac0d6832b102500ae00987ed002a015c04686e900561baa01bc08d012618c404286f5074a0ab401e402b811a1fb4009801500ae07cc108820d042a081401c86ef043a2f7200ac08d011e1fb400b80290e8a085c33080130cde0d8c049862d08ca009c0f98175060e14942058085005600dc356801503ee04a43448429084e1a8c1308068802b023c04281f3012618b4046866f06c600dc35681d7002a0a9c03081d30d4500de09882ad002900ae04787ed0052004c0f98341067a01a4353847900761a52014c0170fda004c038803700ae023c19f86a3067a1a9c049862d00c61ab41568131004e07cc0ba8307081600a4037804f0ab614f401540298126023c31682ad02620e8c1ce80290a9617ac2ca83c705b2087435040718126023c00987ed006e015c31680630d5a0ab40988363004e07cc0ba83070a4a021400a4063811e004c3f6803700ae0d8c01381f3060e149400b808500ee01c43428063071a14fc2a0861900f201cc344407980ee023c2058211041a109c034858902b61a52039c093011e18b4094802a80c7004c3f6803700ae023c049862d004e07cc0ba8525002e023415382a50d461a942148689087604a433081d700c60182038c0170fda004c02b80770126023c3168363004e07cc0ba83070a4a02340428073054e0a9435186a5084a01a403884bf020101c602b808f012618b404281f306c601dc03982a70d46109403484290d1a04b4205806109f201c4043861480ef023c1a0833f00d210943514073825a005600a810a80c3024c047862d081602141c482a70d4610a4212868d00d2132430d84f8806f023404986310fda005c0478037074a04a409382070db210a437582a7087a018201bc013011a023c3378343012618c401387ed03e605d429280170816021401b866100c6018415382ad054a1bac37a86ed0852109421f820700d21b640d784f903aa184a030c7ed00260234047866100c60d843378343004e07cc1838525002e102c042820d073a14fc30c859700c201a2031c20d073a12ec282877080ab0aac01e403780260234047866f0686009c3f681f3060e149401b808d012618c40428229007b063c1c64037811a004c00b840b070a0d7c376843b0dea02340498631050a0252013c0130fda005c20583a30422024c046802700ae016431886f7006e00f425184b90a221ba41e286f5074a16540c985ea807b004c3f6802700ae023402c86f70686005c205808f08ca1d1410b808b0cc201a41b08771036613ec3078bd1007a07c427a403d88ca009c3f6801300b2015c04686f7011601a40d98343002e102c27d8619006e02340498631074608440c986e907be01ca01bc0130fda009c02b808d00b21bdc04886470d9e00f401c86ef08ee00da01ec7ed0026009c02c808d00ae024c318812d0dee005c20583a3042212e401e802b011a024c3188211074612e401e83c50122191c09685470a96168c2f580890dea0f6403b86e8807b0ab415586f507b21ba2013c0130fda)) (q (ReplayFast.packedGroup 6 0x10dc217415384a2088c1898008829f053c0a9820c80bb09f4231833a808f0a240c8805c8067011c01982bd044103ee062825301f5062e123824a803f00740c5801e8633295c1658a508247048c01141878632061c25b42ef85de2bda152c2a5065e1b221b7c393073e0bc21b6c40504d10dae13c821084c30fe41304369883211c2125c239046e092c1b0417582ea08f436d86fe83e70fc414681f286cf044c49583ef1295044e1fa83ed125d034614380d0814f029c0f48303022608340db821b0139029e0f48303022608340a88149014e160a1b2c14d002105b60da816c86c703cc36a820c862b0c5425a436186ee0ad2121c02b0486096a025c3b900950d7e1eb85a486bb12a41e8435b801a09cc1114359878602b215cc09d0c1a04d410d417b82f60abe13e870e8477147c03482af0475093e0bc820c809714541ff844e8093093c111404785721d8a022c049008a1934025864a808b0114023871280931b4432280490d99086e0da81db041905860b0834483a70f0c0e9417b82f601d410d833a83f70ec40fd434d86ee0de422b434b947629041708a3c85df0b2c579405d8afa158c02e40a5814a133c02641c386b6070c5f141af87fe06ba125c2af04960882140c30905dd07ce1928b7483e307c424681f307da2c2a009c01305010c06009830082db004c0b64171802605c20f7c01303dd04c600981308693004c3b0434780261052132c01304c908ee009823a868b004c2964343802614ba17bc0130ccd00460098010856b004c22642a580260ad210dc0130825084600983a8841b004c10d4205848609e411041b1802608d4152826e804b0fc41928024827f105c0d8872281f7026404d8221044610a41f283e707660c4423b81810969024e07d813f013102461e083ae811f09f41fd842c80271fe4049809100261ff42ed87d8802708343ec852b011e0ee45d783af0802004a047c7f5044e1fac1d183970422023c102809102d2204417b82e702be1a6c01a8650868302c43cc411787e2045a19fc1190c710cf607c8098842b100c2e6420d8422083410a82050fe10cee13e82208673136c1d7401380f2004a19bc3bd0ed1004e1cb820d073a08140d0833700250c8e1df83ae825716dc5b8812a864304dc064431d83be0682183c249048e0322182c35505a50c0e05b814d01350c0604d809d016a15fa17fc6c7096d0bf60aa847e85f702f436b800e82e3026c296809c804f0f040b38026827b2d1c158830d02e100ce09e803285f3034c5ed421785e62a2410b8b2885e70bac598832b15150bae1938325152103fe09c80fe85d303cc0bbc0bd013105b60bb816c85bf13f41fc874509be0dcc1a683328503046c14042d985b20b7c1938329163d0b7e590832b16310b665438a7f064a29f216bc403077a15bc22742d585aa29b4535832514d10b565e6832b06522b12168c16301510ace20480e68563059c1e084a6855b2e3c0264095869a025416942ab97b20cd2154c45708a60ec45ed41b381ee2f2200dc01b0366007a153c48108f60c540c084b6854b0d34184836f075102ae1dd80aa852b100c5dd41e5876e07920d1c3c103450a261f9865e83e30fbc0f8415b8806056a12bc3f304ad03a620380e880f70fec03d406b8a5201aa142c3c303a90a06088821a84ef04fc159426d826e0704081426189fa137212fc31b0e7907b620281ec817702ec2cf40d58136027405880ed01aa028212ec23d02e9090617082c284670fdc219422984522cbc1fa8b0484530fcc1f88afa843b0ee45d9421786522cba094c2e50251084e0b287ce840f01bc3a541fd87761da20fdc45f07c907b627e81ec83ef11f42f481f683db120423e812d03d902ae055845f011507e627e848083ef0c4425b41f5958a0fc4566405f80de017a0f7c3fd03dd07ce0f8848d161d07c61f983f5168107be07c863283db0c4416841e7880a09ba0eac52b03a9079605d81d283b3027401cc47f007211f20ebc405075d07562ee871901720b74056809b0266078438f821a83a7026c0a180ac81170a7c090808b0b8d073e0ac809c839b06042684131880204c20dcc5f308e101960dc806481570a7c09085e1039a02ac00f41cd853e04842f0801f000608da038c4c30242171c14f8071004506760ce80ea823b0474075802303122e620e5c2e30ba50726146860083670df403f41af8a2a13920d6c3ef13a106ae1f58280835304ec5ed40978192025a0d3c3ef07e62b420d2c3eb075502ae09e80aa8347059c1cd419381721782055c0ab015e05e4065418f859624ea074c19f01d100f601e800a831b0b8c5cd86fe8317079c03f4183864e0e520bfc2cb0c7905d6171822e82e71cec2c54171830212e20b7c2990a3905b60ec821a82d707640ed826282c3076c057415b823215ca098c29504de1534135412d869a0d54136412982be028c0678124824f08c4086c2870b5209ba085c2d707320b52080c10107e20fac50e4101943e0fb451040f1864a0fc45c3409587220cd2040c3ef010102361df82ea81170eec0f240898a5605fa043c3ed092100de1d8803680570abc015408582f21c5a03dc27d0e6d01e61ff889480ef0ff40b7407587f61d52039c40308a101ae03585c680e3078c1bd4069878608e2031c315094501860ef84d880b70d642444059881203aa02bc75d00ab) (ReplayFast.packedGroup 6 0xb2412e822282430b145cf8288804704841de85c705361004011837f03250d3e15a8a2c821b0b8c5bd834f170a0432163c15909010ab617182ac810302042d941c997be08920bec249030e1ca410283ad02f905d617181c881d30b8c0bf405585c209f402a40ab84460d7c23f407b96b605d2006c999133602ac0068a9b153a0fa41638a9901d22a8c1f5807a858f2a741f7807b953e09f45d68aa105c2015619d8225047a0b2402a822e801b02ac03d899707d600341f48075133d01ee00689a280eb09f403a807b066a04b411240ab9332266c4ce8bad08020eac0558127146d06d6194839481570eac2db82e3069e06d4163408b8156022a1a8c14b009d0d2e1fa83ed161907a60f489c686730bc4553432194c20fac52f431d87d62c6a0d5c32b03550c5e1f683f515e90c2e04d832101390c161f683f116450be61dd8bb085e30fd41f88aae851b0fb41f88a6283f30fb41f88b4483970fd41f88ada810f28540438a12811b059c04641c787ee071a08ac407075d043e08a810e81170f0c045406786a6019a07ac06f01e9031e063800d1335031e2f7899d1332031c5118327145e01e451b82e1172e174c2fc8287051a16cc516855f023a2812063c99d133225f417c832705c6057c06385d303f22e4a0e0c2e516ce2ee42e941af864e098a0a2c1450b62072a09fc2e50ba618042d882870a9e2d2c09f41a594aa03bc52c419d85c20b8c52c41118776061a07ac2e702be143a063c1cb17722d9a03fc013033a0832016c51507fe06bc00fc4df06a2142200ac3f9033e03d408880e4801b25f44ce82f1034a027c20281c1075e265c00a88db0e1e0a6c059807904f60cbc12b8211049a007c189802d001a02c4063820100fe008c08380a10ada2684093c5b70a6a0b8409341c1880a17320d2c99d12ba0bc40e0807912da268417181a4838307044ca42f980f22682178c13113310afe29a85b70575070620280e983ae067c0748ba70892070415f4297865e0a5a176c5b90b420aee15d824085bf0cbc5d542d78a32099a15fc44709bd0af61de83bb14e1018e0b380ad00c6087a15ac2e30ec9024607f8090846f0b2c1b4408b8276022c11b85e084c7098c5c342a7864a03c4131c2c916f20892010c0210d0603c211dc3f107da2a52046c263014e0232065c23b044102460b383c106b2009c0c580910196082438f8185054e05220dec36f037a0ad211cc3bf049208e2149c3bf047308e414982ed05690a0e1cf828285771b943ae42a7894a135c201831c84b70fb45bd4257865e0cb4111824d84a20932025c19f01d2012c0a44231847a005a01ec9ab04b626ca004c03d001105161728b610a9e2d2c1188287027d03864878905028e051449f8329077a02bc1d7810701c224a412b85c711e905160a28bc5032e246405b809a853f0544106429d853a2fa214bc40104d206c614881b084ef0e3c1c882d2837f11fc23d81bf0a0d098609b85fe849b093410841a582be069212fc27b06d5095e0c882570ac2017a0e3c1c70859096e4d689b104b626d41f8824a84b7264c4d6825f04b60b842f789a884bf0fb41fa89af03de269212dc3ab0b6e174c4bf424b864a0e52123c3690dca0d7211bc3dd04ed033e0af8723019e124a05bc0b5016e0832119c4ff08f9087e11183050441086e0cc820c82eb166c2d98174834b01bc08480a48257275c4c189cd12e606942db821905c60b944e489d5077e07f409889d10256272a0d2c1a513a20eac1f989b703de265a0cac2e10b95043e0878195041907e62d883cd0be107a61f983f11375077e170870283bb0a341e5404d80de0b8c02641cd885609b20e0c1c10856119a0dec30b05e106d6143825e835706440d541b185320842095c3ed064e04aa047c287011d014e23e84810622014a0c9c1e300fd062e1e181878e8609241498361046d003e16f800e830303dc1b1402187e200820bec297036104f60b3813c827304e404e408983260222025c17d009505b608782d682770a7c12d411d8806047209cc225057608ca07fc3b50315023e0908022808b145418b40118696004457182e315d9004617282e715bd003e008800f08722192007c1f9036a004409d84fd08f606040de820d01fe05b40ee8045001e0afc43283d305f2061c1de8bef001a1d8a022c1f9036a06f427e847b0302004409d820d01fe077c1fc808f07b20a9c1dc8662801f06d40088429043e07e40de84fd08f6060409d820d01fe077c1fc808f001e04e433183b9077a061c0e68bef008a25ca09cc1f9036a06f427e847b0302004409d820d01fe077c13083d3067103fe1fc84fd0495023e0f481db09bd003e05884fd08f6004422f81f9036a06f40c0813b041a146c33183b9030e003c214821f11c100460668010809704dc5eb401183f2051427e83f9036a07e4187847b0096060409c8011096e0e441cc82a7030e06f42718333011e01645e080ff048d04e627e826108f607e40c0804b096e0e441cc82a7030e06d410d81370272003c199808f11c1086e27e83f909be07e40da81bd08f606040cd820c809707e427e847b036a06f40c083f9057a083428b84df0436012a15ec1b50266012a008c1e90021092e28d84de848f003c47041b587f20ebc1fc84fd036a091c26f41b583f206d427e847b07f210bc0c0819b08c20832123c3f909fa))) (q (q (ReplayFast.packedGroup 6 0x2365d6808d07e6025c0418964812f0b2c1f980830c7a257c1708966811b2eb41f980b306360e541d589df057e2802042c08502620012042c08511d9021e0e48220810b002c0028bad07e6010a023c965059607e2021c8e111d608ac471404187320c44283830e801727dc0058155000a1ccc04e80b101da27344c4817b04a60a243e781d10aed002e002825911ce002c0ba8205049205f4394821f02a60c4c17d8030801727dc47389cd07e60014005804107f60cec13e82af047a089409c808d012a03b41348287045a166c5ad848f020901065d683f316f617444f989f113de010c4fa4005800a04aa01fc14d0bd100a60a680c30135001604f8005005200fc4dc873302aa027409b8046807f00a4002803f15f60444495403f8082044401f8029126a0fc4192807b872a24c2020c03f00520014114804080b70e545804041960a092c580403f8052001457e8111125900a6002809f005200fc3998155013a03b409b807b0082011e07f808508fa016c35980348083261c597821702420104023407b82aa02743998087018a01ec3998087018203144f18155013a1ccc0648155013a03b406982ff012e0bf2064c13701da040c13682c7012f0b240908984810f027c04380ff0069021e0aa8733013e0bcc04380cd0069021e04e8039030a0c2c1ef822304420b241388172806b055401a830a807f00fc08888e5007e00a404382490d661ca410f82710612034411a408791da0fd4153403f80520014114803f165a085c1ca403f854e2ce417583948053001401f8028810b061407f830705260bfa01fc155013a00fc00589db00f708e4359872900b607da01fc73302aa027409b809f13b603fc06480358402021404b87ce805327940fa81ab13c9001600289bb000a26f44e3816d12e100160438155013a03b4002898713ca27b44ba807b051100160438029000a055404e80ed04ba25ac4bd82890d9615f2002c155013a03b439989f713120cac0c3804704e200d401f8221000a193a043c0871376021c4de81e91386060c4c04087810e27944c389e9023206d44f6408783e207d40ee80d3131a021c50041dd87ea09d424285d503b909d61fa822b04b7060c4c741f587ea27dc0fa898883bb19640ee80d3152d07c60f8825b130e27944f681b513d1096e0d581af131a262c12d81af170a07744c8425d85c605b42fc8990835727dc4f989f103562622129c09d04c2026a105c2770d920892021c4e90085081e53b836914f507ee1f789e683f3258c1b4896683eb2d5c3988b5b04e20a24076813883e708341a38176834310042e64097834208240d08151012d03ee112822304a2097a005c0fb001501ae25d806a825f01e44fa400b818a04bc12985830df6002a0eec3250ca5076e13f82cf044904661f98118812f082c0db8096800f02642c186fb000d00de06280368377261c1f88916834f0c1418e8b1e832b27dc1f589f081b707e406d419381e6026409a80e2831704c4523418783220cac397403783f60c5401b417582622c62022c3b90089007e00f84e482df0fb44e0414f8026115a051c0a30142057408381ea812302441f683f1166d04264a98b671211036e5a183eb167d024659583eb165d02360418a1a810f0b842fc407f8532004c2294073813a026c076834080cf0c0c04640218042009a02fc95d00be26641dd8997030e236a02fc99d004e019c02f89a105c206542ce8b850b59017e03c805e80cf089c006405f844e009c033805f00fe018c039407f953a2b34554810907e62d740c88a6a80cf2ebc0334073957a07cc5594067804e089c031805f156a019c02f8ab303ba2af2033cac703e62b4a02fc027044e017c031c2590019017e02f899a808712a413a804308d9017e11f83f113450156203807e804f25744cb805501222ef45d78027154a2eb412e4027932e01545d78337177a069c0b383c1004e02b405783af175a041c08f844305aa25f425282b1061a061416d8063041a053c22a81890376036c240857d0592158c2db805f058228d202ac0551422019c5078073142e021c5068a0502db0fc415a408780aa062c4794073877a2194043405582da01545608067158a2ef40fa823e80ab26840b68055177a01cc5188a3903ba28ca039c073066e069c5188a2303be28e202ac16d177a0a5402a897d032605bc0ba829700ea2b2202ac16f045601540d3416f94ce2a9403a8ac282db062c46d415b851a0c82087c1db021e068203ac19100e904661fa89ec820b0a24505407585ca081a039c119080603ac0cc833f02b60ef403a81050ade05b40b78072852f064c5538aaf069e2aa212ecaa7155e07cc55441c3852e09320d3c1a7155e0fac555419385e20ce41f98ac8828f045c4e083eb138d045e1f983ef13fd023e1a58b0707de2cf2045c31715e20fbc58d406d92b60fac4ab406b93d601e44f64067877a2ea2032c1c300ca019c2714021977a0082011c2e3075618f429a8192804301ac04580210046171c0a3816715520bd4010897d00da06440148ac1146a0b5456582e70f1101b65668021811601ac0108ab10042008c559806d15790086035808f0042045a036c325004600a44be85c702ba051c0b382f500da28b451b81910c161e2208bc0231335023e0118ac9077a25f4193876903e2098a036c2e3022e0ab4036808e8327) (ReplayFast.packedGroup 6 0x5c004800702622eb417a81a1007e12cc08589cd1392274c4e789d5033a16d2004c005002e00fc0008009003600da004c017000e001400081fd07f2019400e82030336146c27284df0a020ccc1c9839106ea0dc412a8009024600c200dc3f90cad005e4708007800a05ec002801f002e006c00083f903fa019400e819b0a36139426f8bd90666021c1b8842b084a026422980b1020e02842b680071379007e46f8017802e007c000800507f207f4032801d0336146c27284df06362f64199827706e20894138842b084a026422980b1020e02842b68ba316e2162c03582ed13b1007e00281fd002e006c02183f511c9005e000800507f207f44738065003a066c28d84e509be0c6c5ec8333072209dc1ba821f044a08f4138842b013202c44ed80a30ada04bc29a8b71002e162c52e401d807e07cc1a3819702a2140c0e24005800200742028005033e14c40c9801f0f9e1ccc35c824e800b00740008005013e00a63908405112a055404e809b005a00aa002c029136e00a40d6802f000200740988029080a0012017c029139900ae04e809b0616082418f4029805200740008bad0e4204c404f802b0066052c017804507de26e44e189bf00822712022c9f913f627f44ee804185960afc0dc402f813e000400e8bad02621c84014802b0066052c098802b075600bc0038083008d00be059831b07c2095a015c04311be0fbc4744029803a000404f802b0e422eb420289bd11ce04bc019814b056e146407d82c9005227bc1b489f2805700040c4819b032e094c0a6820d137a239c0bb80ed16a600a61f789f0803b000400e8407033e14c401487cf174e07840c9824f0e6500a6000801d003f0454203819f0a62007c2238ba6803b00743908000803b00740aa8001013e2e041dc802f005224ac00e8029005600045c083b90e6602c4499890d0382240a015c01d005200040aa809f17020ee4017892c8053007400d80290116010401589368083006c00e8155013e00be01f8733005e0272015c73301620554000809f061605e40d280510aee2d2c5b3893c805300a400d802b003a055404d809d0002027c2f7802d003a055404d809f061605e41b380510aee15f45b085b7129a0aec4a0402b803a055404d809d0052006c04f802d000205541fa807301360a2c04f830b030a05e417e847d0f9e01440c484d50afa03545b8810708a60a1c015857906920a844784029803600740aa809b013a023c04f8029005b00fc017402982aa026c058809f061605e402885771696042200ec09f003a006c019802d125a24ac1b38028805b006c00e809f00660d9c00e802c806700fc04e809b005f0c7c13081ff02d20522016c09f013a026c18580ed02f214cc0a4401d805e05340a8814b000217bc00e8033137605bc4e28041005a0c9c02d4033800205440a6801d0bde00bc0a5803313d607ec02089d8806700cc1fa804101de2ccc11b8b34808308ac29c82cb13a500ce1fa825b140100be0a68151000200744de800113ea279407789f0805b29e4165820680532434193807a803b00b40a08044803701e4000400382aa002a000c01b0006000400e8155009e0ba401f809d01ee00e410680410332084c25b401d80060554000804f013e002e04e809b0616061401c40038002000c005801981f200fc04e815103e6066408d80768017000c00083fd01f2027c02780990862024c22f8758800b25cc08689c88007000c000803f000a00740d98012800b000c00281a705b227341ca89d2800b0064002800a803309243598729043e0d54141400b80022ebc005801902b6036c080809105da057c2a9804d0476261a00cc019042e098c4ec4019875616dc2a88b610031002e00589da80330aec0118978800b00040d982e90e82066400285e90419000e00188e70032238200ec1b305660164079821a803300040d9834301e60064014820d0332004c02c40198032000408d80010686006406e80f303660d94106809b02f2052200cc001068603cc0d98059033208340a6809b0162087400e81310812006403681270ada2d9c46c401d8262000402c834301e606cc0cc820d029a026c10e80b108120064086802e8033251c4a2890702522522001c8e711c200040018099013a18340a88019017e0834009819901c50066001809d013e02643ac8001026a0072001c01b0002027c00c809b061600cc145820102f2000c06e81488007082c0428baf0a3a113c1dd80028033000407b814d0026006447182f9000100660a6800101e603dc10682270332082c0de807d02ca078c00c402f8456242a00cc15d0e8200bc04680db0202056c0dd82e101ea01bc00c80a480fb089c10581bd03322ebc3a0807d005e07ac285808d01b604040ad81bb05c203d400c80ce811b008c46c408581be052200ec403000a039200dc2150001000e229801b0005002e4f28195047e2582002c14d02a2004c2018199041a03cc073400380560a8a000c001000a000c0bd89b6800700044db8005000604c40008bad000e051c1d54007938a0afc4dc4003937a0006095800102aa001404f809d013604dc0bd810304a607fc1048455175a05a2000c005026204ac002800b010a02345d680010006045c19d827d047a089416489e300ae280a001c08312d1000615780b305360254155822306ea00740018001000d)) (q (ReplayFast.packedGroup 6 0xe4003c00b135a0084002801b0052026c0a180068053008405c89528037006c4de400f80421ccc05a8155013a001418181e5001e08341a2826d00a6115200dc01b127200842f182dd017200ea012c0ed0051006e01081e50012006c02080b101720092020c0210132026c01dc0ed028600a601480a8804b253c01a89508037008400281e506060bfc004823d0446032c164827304ee0a04198894f1286254448484a9006e0b9c01d865a800b00140b3801a8017002c012402b85c600661948018805300ac0838b5b0051007e0ff820902a205c2005c00b003d00fe0058246807b002c0864039801606ba01bc00b06d100d6005835c8067002c028403180160e52017c00b0c7900b60058b7a8057002c5ab40298016035a011c00b00450046008872c803b002c107401980161c42000c001003223e2002c3030782059c04d814902c20272000c00512be000400c801c804f079418182ff03b211f45e28300803b0b8c00583ab0c7a14d4164822f047a088c47a401b817605541e0813d014e02ba00cc089004d001e00180ac800300144af802711de02e40d18a0714120b8404d800b02aa05fc0004005804e003400383c3000a075400c800111ea002c01380cb03a603fc11e80b1003623fa00cc007060605540f281d909a2169403440078606001c0f28066802f058c3e7400782aa001c04e4005800a009c1de81d511ee002c00b8001004e0ef40ea88f901d223ba00bc0270012005a002c00b004e005c0e980b1000a0004065823d03ca0ef40ea801900370d7447d4017804e0ef400b4019804e0ef40ea83f7064623fa00bc1d511e9005600585388027002c115401180161752000c8fd00be00040448a18801f026c04e80fd016d00360018b8080170fa400183ae800f059c1e080068013055404e81e50c3e0ef45de876900720bfc0b380078f9e02bc0db810e800b076c30f83f7077a032c12182450c3a084414e834d023e0d1c0e7820c800700140018001003600c41dd83b9077a00340048007155a0b84000897d0bf22652004c0030002017c3a083bd0776003400b800500360ee40cf897d05aa0024569816d146d0026000805f05c22e5c2e982870b66157c08e400787ea0072002c003077600044cc4003877a264c001802f077a237401880050446002400d83b9044a09f41de80fb053208f41d6801304de0c6c5c98a3f144a29040168a42800b00c41d6800f000e0b34002825f04d5001600785a7072600c41d883b9001e001417f8007077a00241d6817b001600e40d4815917c2114c1b9826e801f09dc004801b0592004c1de83ad025a0cd41378287031a25ba004c03107720ef41d68015001200440078bd9065e03ec126822104f2097c1a4831300560bec28d844700c203ac01f829f0065003e0188011077a003c00c8028801f00c400883ad006a003c00382cd06da097c28c84dd09ca11e41294035805611140f3402b8062004401483ad005609945ec808705a62f7c13c831305f60aa401a84df0b320ae404c40358bae1d2404e402b875a13741ab82668053088c11280fb04a20a9413d82d68033003c014400785220a640034009802a004c001803100360ee41d883bd15d600243b78ae9000a0bfc00c400980620ec41dc8015077a000c00d8aeb15ca004c170802b15d2001417f8b85001205543998ae7046602f45bd805507de2b5a015c5af0b8a16c42f382cb024a11c40ae814b007e026c04e802b0291006612082c905fa1dbc5744015877a2372009c3bb077a26a2008c27d067601740e1832d0a02071c1b64003877a0eec018801b0762004c0018011006e2b8400a8ad507ea006200ac04f067a00543ac401180260ef41dc83bb00360ec400883bd07620ee448f892512460b2c3b785390b5e0fd41f685c5123a24841a884708023000c00481550e660274185801101da05e40c287cf00960bf40c482c9058616cc5ad811301b22472001c00312460b2c07889268007000c0f7803480270ef41dd8013135100de1f68019835e0af2009c3bd075a00dc1fa83ed003200f456c803f0a62004c5d3403d877a00dc00c82590772002401e401987e20fb40e5801915dd00de018801b04560ef41dc89b28037006c1474031806215ac0008ab480630ee42b58001157600c401b856b0002031c55e40318ad60eec020856b000200c4559404187e2000455881df12f900de2b5800107622ada018c56b00020eec1de8062805f0ef44d5402d87d6077a015c19b068900960008994803f0074098800100be007409d801b003e2acc124891a803f00041dd860912f90076000805f0002027c00f8ab1001a000455a8a2f05c629941938145157600740698abd157206442ec80810049007e00b800112fa007c5608abf146204fc00e82a71585007e000897d0036008c0d78a32803b000406380790e422b3a00dc0011339005e12c8001013e0032007c34301ee03cc17b827b04f201540ab874d030a11fc166834903620b7a005c34301ee0bdc13d82790812002c3a9801680170d0c17b82790352003c07b827b0812002c0ab82ff030201fc1a481be802f060420483b1029e0a640d883490091003e1a180f705ee09e42048005030201fc003c34901f50016060874c80030004002800903de001a004c155001205ec0f6400982aa13f423e800f0336026c0c28170800f) (ReplayFast.packedGroup 5 0x40018bb08003002c01081e5000200342f189110012001c00882e500160084006809b0162178c0008005001e004c1648223047a00d44894013800e002400e8010801f1ce401740058016008400685e30002243c005800f02c6008418181ff001a2f1400b810f015e00a4008809b013a002400281e5000e0bfc055847d059207342fa82210b6608f45ad8057006626e2008c00b004200342f18001120100360048001001600840f28007029605540068a27002228a2006c00b0042055400480010606079400382e5001a2a04549872d0b622d84488828501720d6c1188a8c801b002c0108155029600240008007002600345418739006d004e53c8011859600da006c00b0042050c006802501310036005802102aa052c0048001016202e401f8912801300040058021000a001c5428a2b00462a3c142891480030034000800b004200240a185e311b1002601083030012054400f8148801b00040058021001a0b4405c88d8801b047c0054009816e083404c81330151000600a800b00420024009828503a6032c058823d0032004401a8001001a2562000c0190016004c00d800700ea0002008c00b0042004c003801905ca0a1400481e500222552000c0710001004600880068033004c0058021050a00144754013801a001c01382e50012004c00c80111671004e00380130029009e00a801b001600840028007001a009c4f085d90b662d6c14480ed05ba23aa013c02316750026005802100120056005802106060054007815503fe058c00b8bc5021e000c05740158016008400281e5000e009c52c8a5714a60c6401b80150062052c52783270652178c1e1893703ae296a013c00b004200140038027164a0b2c0158285162e0674017402b80160084002893c804f001c172800b004200b40178b850432174c165818f164e2c741428405007a2c5200dc00b00420014003801b15f22914172802705de00ba013c007001600840078155002e178c070401b800e006c015802702f6008c5244027801600840028007004e008c5268a4b05c20042013c155004d00ae005802103ca00ac57f828511bd00ae00d802b0016008400281e506060bfc003803916060b94008802f16020b2417e403980160084002828503a6032c058823d007200d449940398052002c010800503ca0c0c17f800716220b9401c4029801600a4010403980160084003802d005e2e14164821905fa0034589402b83162922014c00f02d6005a005c00b12fe003400589b50052001c005802b12dd00a6014800b135100a6014800b134d00a6005896f000e002c46e82390e520b2400e89b28037)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18694 : (runProg 6 (evenMask 217) (s18694,get4 s18694 0) p18694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h57 h70 h73 h74 h89 h114 h119 h121
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u4 := (R u10 (R u2 (R u1 Z37 1) 2) 10)
  have u6 := (R u10 (R u2 (R u1 Z40 1) 2) 10)
  have u18 := (R u10 (R u2 (R u1 Z43 1) 2) 10)
  have u34 := (R u10 (R u2 (R u1 Z44 1) 2) 10)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s18694 := ⟨⟨⟨⟨⟨⟨Z185,(R (R Z6072 u6 6) u70 70),Z185,Z185⟩,⟨(R u96 Z1644 96),(R (R Z7034 u6 6) u70 70),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u119 (R u113 Z2719 113) 119),Z3861⟩,⟨⟨(R Z774 u77 77),Z6474,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1971,(R (R Z7447 u34 34) u77 77),Z1971,Z1971⟩,(R (R Z2997 u114 114) u121 121),Z5071⟩,⟨⟨Z1143,(R (R (R Z6764 u4 4) u75 75) u77 77),Z1143,Z1143⟩,⟨(R u48 Z2255 48),Z7657,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3192,Z5287⟩,⟨⟨(R u96 Z1452 96),(R (R (R Z6934 u6 6) u70 70) u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2456 48),Z3534,Z5720⟩⟩,⟨⟨⟨(R Z350 u69 69),Z6136,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z7166,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,Z2768,Z3882⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6572,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u119 Z2023 119),(R Z7499 u18 18),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3045,Z5138⟩,⟨⟨(R u119 Z1193 119),(R Z6813 u4 4),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2305,(R (R Z7753 u34 34) u105 105),Z2305,Z2305⟩,(R u48 (R u32 Z3274 32) 48),Z5389⟩,⟨⟨(R Z1516 u77 77),(R (R (R Z6957 u6 6) u18 18) u70 70),(R Z1516 u77 77),(R Z1516 u77 77)⟩,(R u112 Z2482 112),Z3651,Z5760⟩⟩,⟨⟨⟨(R u10 (R u2 Z477 2) 10),(R Z6282 u75 75),(R u10 (R u2 Z477 2) 10),(R u10 (R u2 Z477 2) 10)⟩,⟨(R (R Z1844 u4 4) u34 34),(R Z7330 u75 75),(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,(R u119 Z2827 119),Z4910⟩,⟨⟨Z1029,(R Z6648 u105 105),Z1029,Z1029⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7532 u18 18) u105 105),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3109,Z5183⟩,⟨⟨(R u89 Z1281 89),(R Z6848 u4 4),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2351 48),Z7811,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3339,Z5540⟩,⟨⟨(R u96 Z1560 96),(R (R Z6977 u6 6) u70 70),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u113 Z2616 113),Z3758,Z5856⟩⟩,⟨⟨⟨(R u10 Z677 10),(R Z6396 u18 18),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7376 u75 75),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u119 Z2870 119),Z5055⟩,⟨⟨Z1083,(R (R (R (R Z6721 u4 4) u6 6) u34 34) u70 70),Z1083,Z1083⟩,⟨Z2203,Z7600,Z2203,Z2203⟩,(R Z3154 u121 121),Z5242⟩,⟨⟨(R Z1383 u25 25),(R (R (R Z6894 u6 6) u70 70) u105 105),(R Z1383 u25 25),(R Z1383 u25 25)⟩,(R u48 Z2404 48),Z3446,Z5679⟩,⟨⟨(R u96 Z1603 96),(R (R Z7007 u6 6) u70 70),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z2675 u114 114),Z3823,(R Z6012 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R (R Z6076 u6 6) u70 70) u105 105),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1648 96),(R Z7066 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2726 113),Z3866⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6490,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1978,(R Z7453 u77 77),Z1978,Z1978⟩,Z3006,Z5091⟩,⟨⟨Z1160,(R (R (R Z6772 u4 4) u75 75) u105 105),Z1160,Z1160⟩,⟨(R u112 Z2269 112),Z7662,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3210,Z5303⟩,⟨⟨Z1466,(R (R (R (R Z6939 u6 6) u70 70) u77 77) u105 105),Z1466,Z1466⟩,(R u48 Z2462 48),Z3613,Z5738⟩⟩,⟨⟨⟨(R Z378 u4 4),Z6148,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7304 u75 75) u77 77),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2776,Z3886⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6584,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u48 Z2047 48),(R (R Z7505 u18 18) u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3054,Z5142⟩,⟨⟨(R u32 Z1215 32),(R (R Z6819 u4 4) u34 34),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2314,(R Z7769 u105 105),Z2314,Z2314⟩,(R u112 (R u96 Z3300 96) 112),Z5453⟩,⟨⟨(R u32 Z1523 32),(R (R Z6962 u6 6) u70 70),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2487 112),Z3668,Z5808⟩⟩,⟨⟨⟨Z522,(R Z6300 u77 77),Z522,Z522⟩,⟨Z1848,(R Z7335 u75 75),Z1848,Z1848⟩,(R u119 Z2832 119),Z4932⟩,⟨⟨Z1040,Z6668,Z1040,Z1040⟩,⟨Z2136,(R Z7545 u18 18),Z2136,Z2136⟩,Z3119,Z5189⟩,⟨⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R Z6854 u4 4),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,(R u48 Z2362 48),Z3395,Z5576⟩,⟨⟨(R u32 Z1574 32),(R (R (R Z6992 u6 6) u34 34) u70 70),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2646,Z3762,Z5864⟩⟩,⟨⟨⟨(R (R Z721 u70 70) u77 77),Z6420,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R Z1918 u97 97),(R (R Z7403 u18 18) u77 77),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2959,Z5059⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R (R (R Z6726 u4 4) u6 6) u70 70),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z2212,Z7609,Z2212,Z2212⟩,Z3163,Z5258⟩,⟨⟨(R Z1411 u75 75),(R (R Z6900 u6 6) u70 70),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u48 Z2409 48),Z3500,Z5694⟩,⟨⟨(R u96 Z1607 96),(R (R Z7013 u6 6) u70 70),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2681,Z3830,(R Z6028 u4 4)⟩⟩⟩,⟨⟨⟨⟨Z300,(R (R Z6094 u6 6) u70 70),Z300,Z300⟩,⟨(R u96 Z1653 96),(R (R Z7088 u18 18) u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2749,Z3874⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6536 u34 34),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u119 Z2006 119),(R Z7460 u77 77),(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R (R Z3023 u51 51) u57 57),Z5104⟩,⟨⟨(R u119 Z1178 119),(R (R Z6787 u4 4) u77 77),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u112 Z2280 112),Z7685,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R Z3235 u55 55),Z5353⟩,⟨⟨Z1486,(R (R (R Z6945 u6 6) u70 70) u77 77),Z1486,Z1486⟩,(R u112 Z2473 112),Z3617,Z5744⟩⟩,⟨⟨⟨(R Z403 u70 70),Z6168,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7311 u18 18) u75 75),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R Z2783 u114 114),Z4773⟩,⟨⟨Z989,(R Z6604 u105 105),Z989,Z989⟩,⟨(R u112 Z2061 112),(R (R Z7522 u18 18) u34 34),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3080,Z5146⟩,⟨⟨(R u32 Z1221 32),(R Z6826 u4 4),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2342 u105 105),(R Z7781 u105 105),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3320,Z5480⟩,⟨⟨(R u32 Z1534 32),(R (R Z6968 u6 6) u70 70),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u119 (R u113 Z2602 113) 119),Z3699,Z5823⟩⟩,⟨⟨⟨(R (R Z614 u74 74) u75 75),(R (R Z6324 u77 77) u105 105),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨Z1859,(R (R (R Z7355 u34 34) u75 75) u105 105),Z1859,Z1859⟩,(R u119 Z2836 119),Z4996⟩,⟨⟨Z1057,Z6686,Z1057,Z1057⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z7560 u18 18),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,(R Z3130 u57 57),Z5202⟩,⟨⟨(R u89 Z1338 89),(R (R Z6866 u4 4) u105 105),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u112 Z2377 112),Z3427,Z5608⟩,⟨⟨(R u32 Z1579 32),(R (R (R Z6996 u6 6) u34 34) u70 70),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2652 u50 50) u51 51),Z3767,Z5871⟩⟩,⟨⟨⟨Z736,Z6440,Z736,Z736⟩,⟨Z1924,(R Z7414 u77 77),Z1924,Z1924⟩,(R (R Z2970 u50 50) u57 57),Z5063⟩,⟨⟨(R Z1119 u6 6),(R (R Z6733 u4 4) u77 77),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z7644 u34 34),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,Z3176,Z5262⟩,⟨⟨(R u32 Z1430 32),(R (R (R Z6920 u6 6) u70 70) u75 75),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2429 112),Z3510,Z5699⟩,⟨⟨(R u32 Z1629 32),(R (R (R Z7017 u6 6) u70 70) u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u49 Z2698 49),Z3847,(R (R (R Z6046 u6 6) u18 18) u70 70)⟩⟩⟩,⟨⟨⟨⟨Z320,(R Z6112 u77 77),Z320,Z320⟩,⟨(R u96 Z1657 96),Z7104,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R Z2757 u50 50),Z3878⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6552 u34 34),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u119 Z2017 119),(R Z7489 u18 18),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3032,Z5127⟩,⟨⟨(R u119 Z1187 119),(R (R (R Z6796 u4 4) u18 18) u34 34),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u112 Z2287 112),(R (R Z7741 u34 34) u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u119 Z3251 119),Z5360⟩,⟨⟨(R u89 Z1503 89),(R (R (R Z6950 u6 6) u18 18) u70 70),(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u112 Z2477 112),Z3644,Z5752⟩⟩,⟨⟨⟨(R u10 Z472 10),(R Z6260 u75 75),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z7319 u18 18) u75 75),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,(R u119 Z2819 119),Z4848⟩,⟨⟨Z1018,Z6624,Z1018,Z1018⟩,⟨(R u112 Z2071 112),(R (R Z7526 u18 18) u34 34),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3104,Z5164⟩,⟨⟨(R u96 Z1241 96),(R (R (R Z6841 u4 4) u34 34) u105 105),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2346 u77 77) u105 105),Z7795,(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,Z3331,Z5508⟩,⟨⟨(R u96 Z1548 96),(R (R Z6973 u6 6) u70 70),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u119 (R u113 Z2612 113) 119),Z3706,Z5852⟩⟩,⟨⟨⟨Z628,(R Z6352 u18 18),Z628,Z628⟩,⟨Z1871,(R (R Z7360 u34 34) u75 75),Z1871,Z1871⟩,(R Z2864 u55 55),Z5036⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R (R (R Z6715 u4 4) u6 6) u70 70) u75 75),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R Z2188 u74 74),Z7573,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3147,Z5224⟩,⟨⟨Z1351,(R Z6882 u4 4),Z1351,Z1351⟩,(R u112 Z2388 112),Z3434,Z5661⟩,⟨⟨(R u96 Z1599 96),(R (R Z7001 u6 6) u70 70),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2671,Z3774,(R (R (R Z5954 u4 4) u6 6) u70 70)⟩⟩,⟨⟨⟨Z740,Z6460,Z740,Z740⟩,⟨Z1951,(R Z7431 u77 77),Z1951,Z1951⟩,Z2991,Z5067⟩,⟨⟨Z1128,(R (R Z6741 u4 4) u105 105),Z1128,Z1128⟩,⟨(R (R Z2241 u75 75) u105 105),(R Z7650 u34 34),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,Z3182,Z5266⟩,⟨⟨(R u96 Z1444 96),(R (R (R Z6930 u6 6) u70 70) u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2433 112),Z3521,Z5705⟩,⟨⟨(R u32 Z1636 32),(R (R Z7022 u6 6) u70 70),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u113 Z2712 113),Z3855,(R (R (R Z6062 u6 6) u34 34) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z186,(R (R (R Z6073 u6 6) u70 70) u105 105),Z186,Z186⟩,⟨(R u96 Z1645 96),(R (R Z7036 u6 6) u70 70),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u119 (R u113 Z2720 113) 119),Z3862⟩,⟨⟨(R Z775 u75 75),Z6476,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z1974 u70 70),(R (R Z7450 u34 34) u77 77),(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R Z2998 u114 114),Z5072⟩,⟨⟨(R Z1145 u70 70),(R (R Z6767 u4 4) u75 75),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u48 Z2259 48),Z7658,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3193,Z5292⟩,⟨⟨(R u96 Z1456 96),(R (R (R (R Z6936 u6 6) u34 34) u70 70) u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2457 48),Z3536,Z5723⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6142 u105 105),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z7293 u18 18) u75 75) u77 77),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,Z2769,Z3883⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6576 u105 105),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2025,(R Z7500 u18 18),Z2025,Z2025⟩,(R Z3046 u121 121),Z5139⟩,⟨⟨(R u119 Z1194 119),(R Z6815 u4 4),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2311,(R Z7762 u34 34),Z2311,Z2311⟩,(R u48 (R u32 Z3280 32) 48),Z5407⟩,⟨⟨(R u32 Z1520 32),(R (R (R Z6958 u6 6) u18 18) u70 70),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2483 112),Z3654,Z5776⟩⟩,⟨⟨⟨(R u10 (R u2 Z479 2) 10),(R Z6288 u75 75),(R u10 (R u2 Z479 2) 10),(R u10 (R u2 Z479 2) 10)⟩,⟨Z1845,(R Z7331 u75 75),Z1845,Z1845⟩,(R u119 Z2828 119),Z4916⟩,⟨⟨Z1030,(R Z6652 u105 105),Z1030,Z1030⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7538 u18 18),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3113,Z5184⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),(R (R Z6849 u4 4) u105 105),(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨(R u48 Z2352 48),Z7817,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3392,Z5541⟩,⟨⟨(R u96 Z1561 96),(R (R Z6979 u6 6) u70 70),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u113 Z2617 113),Z3759,Z5857⟩⟩,⟨⟨⟨(R u10 Z678 10),Z6402,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7391 u75 75),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2892,Z5056⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R (R (R Z6722 u4 4) u6 6) u70 70),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z2204,Z7603,Z2204,Z2204⟩,(R Z3156 u121 121),Z5247⟩,⟨⟨(R u89 Z1397 89),(R (R Z6895 u6 6) u70 70),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u48 Z2405 48),Z3447,Z5687⟩,⟨⟨(R u96 Z1604 96),(R (R Z7008 u6 6) u70 70),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z2676 u114 114),Z3827,(R Z6018 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z6080 u6 6) u70 70),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1649 96),(R (R Z7075 u77 77) u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2734,Z3868⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6492,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1988,(R (R Z7454 u77 77) u105 105),Z1988,Z1988⟩,Z3009,Z5097⟩,⟨⟨(R Z1172 u55 55),(R (R Z6777 u4 4) u75 75),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u112 Z2273 112),Z7666,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3211,Z5304⟩,⟨⟨Z1476,(R (R (R Z6941 u6 6) u70 70) u77 77),Z1476,Z1476⟩,(R u48 Z2466 48),Z3614,Z5741⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u6 6),Z6162,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z7305 u75 75) u77 77),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2780,Z4751⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z6592,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u48 Z2048 48),(R Z7507 u18 18),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3075,Z5143⟩,⟨⟨(R u32 Z1216 32),(R Z6821 u4 4),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2315,Z7771,Z2315,Z2315⟩,(R u112 (R u96 Z3306 96) 112),Z5459⟩,⟨⟨(R u32 Z1531 32),(R (R Z6963 u6 6) u70 70),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3672,Z5813⟩⟩,⟨⟨⟨Z531,(R Z6304 u77 77),Z531,Z531⟩,⟨Z1856,(R Z7340 u75 75),Z1856,Z1856⟩,(R u119 Z2833 119),Z4940⟩,⟨⟨Z1041,Z6670,Z1041,Z1041⟩,⟨(R u10 Z2146 10),(R (R Z7550 u18 18) u105 105),(R u10 Z2146 10),(R u10 Z2146 10)⟩,Z3120,Z5192⟩,⟨⟨Z1307,(R Z6858 u4 4),Z1307,Z1307⟩,(R u48 Z2364 48),Z3397,Z5585⟩,⟨⟨(R u32 Z1575 32),(R (R (R Z6993 u6 6) u34 34) u70 70),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2647,Z3763,Z5866⟩⟩,⟨⟨⟨(R (R Z723 u70 70) u74 74),(R Z6424 u105 105),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R (R Z7404 u18 18) u77 77) u105 105),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2965,Z5060⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R (R (R Z6729 u4 4) u6 6) u70 70),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z2223,Z7610,Z2223,Z2223⟩,Z3165,Z5259⟩,⟨⟨(R u32 Z1419 32),(R (R (R (R Z6917 u6 6) u70 70) u75 75) u77 77),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2410 48),Z3503,Z5695⟩,⟨⟨Z1624,(R (R Z7014 u6 6) u70 70),Z1624,Z1624⟩,(R u49 Z2686 49),Z3831,(R (R (R Z6038 u6 6) u70 70) u75 75)⟩⟩⟩,⟨⟨⟨⟨Z308,(R (R Z6098 u6 6) u70 70),Z308,Z308⟩,⟨(R u96 Z1654 96),(R Z7090 u18 18),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2750,Z3875⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6540 u34 34),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u119 Z2009 119),(R Z7476 u77 77),(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R (R Z3025 u51 51) u57 57),Z5110⟩,⟨⟨(R u119 Z1181 119),(R (R Z6790 u4 4) u77 77),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u112 Z2281 112),Z7686,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R Z3236 u55 55),Z5357⟩,⟨⟨(R Z1488 u25 25),(R (R (R Z6946 u6 6) u18 18) u70 70),(R Z1488 u25 25),(R Z1488 u25 25)⟩,(R u112 Z2474 112),Z3618,Z5745⟩⟩,⟨⟨⟨(R Z405 u70 70),(R (R Z6236 u75 75) u77 77),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1796,(R (R Z7312 u18 18) u75 75),Z1796,Z1796⟩,(R Z2785 u114 114),Z4778⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z6608,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨(R u112 Z2064 112),(R (R Z7523 u18 18) u34 34),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3100,Z5147⟩,⟨⟨(R u96 Z1229 96),(R Z6827 u4 4),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2343 u77 77) u105 105),Z7782,(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3322,Z5500⟩,⟨⟨(R u32 Z1535 32),(R (R Z6969 u6 6) u70 70),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2603 113),Z3701,Z5826⟩⟩,⟨⟨⟨(R Z617 u74 74),(R Z6328 u77 77),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1860,(R (R Z7356 u34 34) u75 75),Z1860,Z1860⟩,(R u119 Z2837 119),Z5001⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z6688,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z7566 u18 18),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,Z3133,Z5203⟩,⟨⟨(R u89 Z1340 89),(R (R Z6867 u4 4) u105 105),(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u112 Z2378 112),Z3430,Z5624⟩,⟨⟨(R u32 Z1580 32),(R (R (R Z6998 u6 6) u34 34) u70 70),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2659,Z3769,Z5883⟩⟩,⟨⟨⟨Z737,Z6444,Z737,Z737⟩,⟨Z1927,(R Z7418 u77 77),Z1927,Z1927⟩,Z2984,Z5064⟩,⟨⟨Z1122,(R (R Z6734 u4 4) u18 18),Z1122,Z1122⟩,⟨(R (R Z2238 u75 75) u105 105),(R (R Z7645 u34 34) u105 105),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,Z3179,Z5263⟩,⟨⟨(R u32 Z1431 32),(R (R (R (R Z6922 u6 6) u34 34) u70 70) u75 75),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2430 112),Z3512,Z5700⟩,⟨⟨(R u32 Z1631 32),(R (R (R Z7019 u6 6) u70 70) u105 105),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R u49 Z2699 49),Z3848,(R (R (R Z6048 u6 6) u18 18) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R Z347 u67 67) u69 69),Z6118,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1658 96),(R Z7138 u105 105),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R Z2759 u50 50),Z3879⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6560 u34 34),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u119 Z2019 119),(R (R Z7491 u18 18) u34 34),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3034,Z5132⟩,⟨⟨(R u119 Z1189 119),(R (R Z6798 u4 4) u18 18),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z2295,(R Z7743 u34 34),Z2295,Z2295⟩,(R u119 Z3252 119),Z5362⟩,⟨⟨(R u89 Z1505 89),(R (R (R Z6951 u6 6) u18 18) u70 70),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2479 112),Z3645,Z5757⟩⟩,⟨⟨⟨(R u10 (R u2 Z473 2) 10),(R (R Z6268 u75 75) u105 105),(R u10 (R u2 Z473 2) 10),(R u10 (R u2 Z473 2) 10)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7323 u75 75),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R u119 Z2821 119),Z4854⟩,⟨⟨Z1019,Z6626,Z1019,Z1019⟩,⟨(R u112 Z2073 112),(R (R Z7529 u18 18) u34 34),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3105,Z5167⟩,⟨⟨(R u96 Z1242 96),(R (R Z6845 u4 4) u34 34),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2347 u77 77) u105 105),Z7796,(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,Z3333,Z5526⟩,⟨⟨(R u96 Z1549 96),(R (R Z6974 u6 6) u70 70),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u119 (R u113 Z2613 113) 119),Z3719,Z5853⟩⟩,⟨⟨⟨Z634,(R Z6368 u18 18),Z634,Z634⟩,⟨Z1873,(R (R Z7361 u34 34) u75 75),Z1873,Z1873⟩,(R Z2865 u55 55),Z5044⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R (R (R Z6717 u4 4) u6 6) u18 18) u70 70),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2189,Z7577,Z2189,Z2189⟩,Z3151,Z5229⟩,⟨⟨(R Z1359 u74 74),(R Z6883 u4 4),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u112 Z2390 112),Z3436,Z5668⟩,⟨⟨(R u96 Z1600 96),(R (R (R Z7002 u6 6) u70 70) u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2672,Z3794,(R (R Z5968 u4 4) u75 75)⟩⟩,⟨⟨⟨Z749,Z6464,Z749,Z749⟩,⟨Z1955,(R Z7432 u77 77),Z1955,Z1955⟩,(R (R Z2993 u114 114) u121 121),Z5068⟩,⟨⟨Z1134,(R Z6742 u4 4),Z1134,Z1134⟩,⟨(R u48 Z2243 48),Z7652,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3184,Z5267⟩,⟨⟨(R u96 Z1446 96),(R (R (R Z6931 u6 6) u70 70) u75 75),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2434 112),Z3522,Z5706⟩,⟨⟨(R u32 Z1640 32),(R (R Z7028 u6 6) u70 70),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u113 Z2713 113),Z3858,(R (R (R Z6064 u6 6) u34 34) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z187,(R (R (R Z6074 u6 6) u70 70) u105 105),Z187,Z187⟩,⟨(R u96 Z1646 96),(R (R Z7054 u18 18) u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2724 113),Z3863⟩,⟨⟨Z777,Z6484,Z777,Z777⟩,⟨(R Z1976 u70 70),(R (R Z7451 u34 34) u77 77),(R Z1976 u70 70),(R Z1976 u70 70)⟩,Z2999,Z5077⟩,⟨⟨(R Z1147 u70 70),(R (R (R Z6769 u4 4) u34 34) u75 75),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u48 Z2260 48),Z7659,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3207,Z5293⟩,⟨⟨(R u96 Z1457 96),(R (R (R Z6937 u6 6) u70 70) u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2458 48),Z3572,Z5727⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u6 6),(R Z6144 u105 105),(R (R Z375 u4 4) u6 6),(R (R Z375 u4 4) u6 6)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z7294 u75 75) u77 77),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,Z2774,Z3884⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6580,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2039 48),(R Z7503 u18 18),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3047 u121 121),Z5140⟩,⟨⟨Z1195,(R Z6816 u4 4),Z1195,Z1195⟩,⟨Z2312,(R Z7766 u34 34),Z2312,Z2312⟩,(R u48 (R u32 Z3283 32) 48),Z5411⟩,⟨⟨(R u32 Z1521 32),(R (R Z6959 u6 6) u70 70),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2484 112),Z3663,Z5778⟩⟩,⟨⟨⟨Z518,(R Z6290 u75 75),Z518,Z518⟩,⟨Z1846,(R (R Z7333 u34 34) u75 75),Z1846,Z1846⟩,(R u119 Z2830 119),Z4921⟩,⟨⟨Z1031,Z6656,Z1031,Z1031⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7539 u18 18) u105 105),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3114,Z5185⟩,⟨⟨(R u89 (R u73 Z1286 73) 89),(R Z6850 u4 4),(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R u48 Z2360 48),Z7848,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3393,Z5573⟩,⟨⟨Z1570,(R (R Z6980 u6 6) u70 70),Z1570,Z1570⟩,Z2628,Z3760,Z5861⟩⟩,⟨⟨⟨(R (R (R Z718 u70 70) u74 74) u77 77),Z6404,(R (R (R Z718 u70 70) u74 74) u77 77),(R (R (R Z718 u70 70) u74 74) u77 77)⟩,⟨Z1899,(R (R (R Z7401 u18 18) u34 34) u77 77),Z1899,Z1899⟩,Z2946,Z5057⟩,⟨⟨(R Z1090 u81 81),(R (R (R Z6723 u4 4) u6 6) u70 70),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z2205,Z7606,Z2205,Z2205⟩,(R Z3157 u121 121),Z5252⟩,⟨⟨(R u89 Z1399 89),(R (R Z6898 u6 6) u70 70),(R u89 Z1399 89),(R u89 Z1399 89)⟩,(R u48 Z2407 48),Z3460,Z5692⟩,⟨⟨(R u96 Z1605 96),(R (R (R Z7009 u6 6) u70 70) u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z2677 u114 114),Z3828,(R Z6020 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z6084 u6 6) u70 70),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1650 96),(R Z7086 u18 18),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2736,Z3869⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6533 u34 34),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1990,(R Z7455 u77 77),Z1990,Z1990⟩,Z3018,Z5100⟩,⟨⟨(R Z1173 u55 55),(R (R Z6781 u4 4) u77 77),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2274 112),(R Z7668 u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3233 u55 55),Z5305⟩,⟨⟨Z1480,(R (R (R Z6943 u6 6) u70 70) u77 77),Z1480,Z1480⟩,(R u48 Z2471 48),Z3615,Z5742⟩⟩,⟨⟨⟨Z385,Z6164,Z385,Z385⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7308 u18 18) u75 75),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R Z2781 u114 114),Z4757⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z6596,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u48 Z2050 48),(R Z7510 u18 18),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3077,Z5144⟩,⟨⟨(R u32 Z1218 32),(R (R Z6822 u4 4) u105 105),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2329,Z7773,Z2329,Z2329⟩,(R u112 (R u96 Z3309 96) 112),Z5462⟩,⟨⟨(R u32 Z1532 32),(R (R (R Z6964 u6 6) u70 70) u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2511 113),Z3684,Z5815⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),(R Z6316 u77 77),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1857,(R Z7341 u75 75),Z1857,Z1857⟩,(R u119 Z2834 119),Z4946⟩,⟨⟨Z1042,Z6672,Z1042,Z1042⟩,⟨Z2176,(R (R Z7551 u18 18) u105 105),Z2176,Z2176⟩,Z3121,Z5196⟩,⟨⟨(R u89 Z1335 89),(R Z6861 u4 4),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u112 Z2375 112),Z3399,Z5597⟩,⟨⟨(R u32 Z1576 32),(R (R (R (R Z6994 u6 6) u34 34) u70 70) u105 105),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2648,Z3764,Z5867⟩⟩,⟨⟨⟨Z724,Z6428,Z724,Z724⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7410 u18 18) u77 77),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R (R Z2967 u50 50) u57 57),Z5061⟩,⟨⟨Z1095,(R (R (R Z6730 u4 4) u6 6) u70 70),Z1095,Z1095⟩,⟨Z2232,(R Z7616 u105 105),Z2232,Z2232⟩,Z3166,Z5260⟩,⟨⟨(R u32 Z1425 32),(R (R (R (R Z6918 u6 6) u18 18) u70 70) u75 75),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2411 48),Z3505,Z5696⟩,⟨⟨(R u32 Z1627 32),(R (R Z7015 u6 6) u70 70),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u49 Z2687 49),Z3832,(R (R (R Z6042 u6 6) u70 70) u77 77)⟩⟩⟩,⟨⟨⟨⟨Z309,(R (R Z6100 u6 6) u70 70),Z309,Z309⟩,⟨(R u96 Z1655 96),(R Z7093 u18 18),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2754,Z3876⟩,⟨⟨Z920,(R (R Z6544 u34 34) u105 105),Z920,Z920⟩,⟨(R u119 Z2015 119),(R Z7482 u77 77),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3030,Z5116⟩,⟨⟨Z1185,(R (R Z6791 u4 4) u77 77),Z1185,Z1185⟩,⟨(R u112 Z2285 112),(R Z7738 u34 34),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u119 Z3248 119),Z5358⟩,⟨⟨(R u89 Z1497 89),(R (R (R Z6947 u6 6) u18 18) u70 70),(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R u112 Z2475 112),Z3619,Z5746⟩⟩,⟨⟨⟨(R u10 (R u2 Z470 2) 10),(R Z6246 u75 75),(R u10 (R u2 Z470 2) 10),(R u10 (R u2 Z470 2) 10)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R (R Z7313 u18 18) u75 75) u105 105),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R u119 Z2817 119),Z4779⟩,⟨⟨Z1016,Z6612,Z1016,Z1016⟩,⟨(R u112 Z2067 112),(R (R (R Z7524 u18 18) u34 34) u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3101,Z5152⟩,⟨⟨(R u96 Z1232 96),(R Z6828 u4 4),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2344 u77 77) u105 105),Z7788,(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3326,Z5505⟩,⟨⟨(R u96 Z1546 96),(R (R Z6970 u6 6) u70 70),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2604 113),Z3703,Z5827⟩⟩,⟨⟨⟨Z621,(R Z6344 u77 77),Z621,Z621⟩,⟨Z1865,(R (R Z7357 u34 34) u75 75),Z1865,Z1865⟩,(R u119 Z2838 119),Z5007⟩,⟨⟨(R Z1064 u17 17),Z6704,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R (R Z2186 u74 74) u105 105),Z7569,(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,Z3135,Z5211⟩,⟨⟨(R u89 Z1342 89),(R Z6871 u4 4),(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u112 Z2385 112),Z3432,Z5640⟩,⟨⟨(R u32 Z1581 32),(R (R (R Z6999 u6 6) u34 34) u70 70),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2660,Z3771,Z5943⟩⟩,⟨⟨⟨Z738,Z6448,Z738,Z738⟩,⟨Z1932,(R Z7420 u77 77),Z1932,Z1932⟩,Z2985,Z5065⟩,⟨⟨Z1125,(R (R Z6738 u4 4) u34 34),Z1125,Z1125⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z7647 u34 34),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,Z3180,Z5264⟩,⟨⟨(R u32 Z1432 32),(R (R (R Z6924 u6 6) u70 70) u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2431 112),Z3514,Z5702⟩,⟨⟨(R u32 Z1632 32),(R (R (R Z7020 u6 6) u70 70) u105 105),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u49 Z2700 49),Z3852,(R (R Z6050 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R Z348 u67 67) u69 69),Z6120,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1749,Z7147,Z1749,Z1749⟩,Z2763,Z3880⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z6564 u34 34),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u119 Z2020 119),(R (R Z7494 u18 18) u105 105),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3035,Z5133⟩,⟨⟨(R u119 Z1190 119),(R Z6806 u4 4),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2302,(R Z7745 u34 34),Z2302,Z2302⟩,Z3260,Z5368⟩,⟨⟨Z1507,(R (R (R (R Z6952 u6 6) u18 18) u70 70) u105 105),Z1507,Z1507⟩,(R u112 Z2480 112),Z3647,Z5758⟩⟩,⟨⟨⟨(R u10 Z475 10),(R Z6272 u75 75),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1818,(R (R Z7325 u75 75) u105 105),Z1818,Z1818⟩,(R u119 Z2822 119),Z4889⟩,⟨⟨Z1027,Z6628,Z1027,Z1027⟩,⟨(R u112 Z2074 112),(R (R Z7530 u18 18) u34 34),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3107,Z5173⟩,⟨⟨(R u96 Z1244 96),(R (R Z6846 u4 4) u34 34),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2349 48),(R Z7798 u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3335,Z5529⟩,⟨⟨(R u96 Z1556 96),(R (R (R Z6975 u6 6) u70 70) u105 105),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u119 (R u113 Z2614 113) 119),Z3724,Z5854⟩⟩,⟨⟨⟨(R (R Z643 u5 5) u9 9),(R Z6372 u18 18),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z7370 u75 75) u105 105),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,Z2866,Z5046⟩,⟨⟨Z1070,(R (R (R Z6718 u4 4) u6 6) u70 70),Z1070,Z1070⟩,⟨Z2192,(R Z7588 u34 34),Z2192,Z2192⟩,(R Z3152 u121 121),Z5230⟩,⟨⟨Z1360,(R (R (R Z6887 u6 6) u18 18) u70 70),Z1360,Z1360⟩,(R u48 Z2402 48),Z3439,Z5669⟩,⟨⟨(R u96 Z1601 96),(R (R Z7004 u6 6) u70 70),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2673,Z3810,(R Z5980 u4 4)⟩⟩,⟨⟨⟨(R (R Z772 u75 75) u77 77),(R Z6468 u105 105),(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1956,(R (R Z7445 u34 34) u77 77),Z1956,Z1956⟩,(R (R Z2994 u114 114) u121 121),Z5069⟩,⟨⟨Z1139,(R Z6745 u4 4),Z1139,Z1139⟩,⟨(R u48 Z2249 48),(R Z7653 u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3189,Z5272⟩,⟨⟨(R u96 Z1450 96),(R (R (R (R Z6932 u6 6) u18 18) u70 70) u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2436 112),Z3524,Z5707⟩,⟨⟨(R u32 Z1642 32),(R (R Z7029 u6 6) u70 70),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2714 113),Z3859,(R (R Z6066 u6 6) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R Z6075 u6 6) u70 70) u105 105),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1647 96),(R (R Z7061 u75 75) u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2725 113),Z3864⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6488,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1977,(R (R Z7452 u34 34) u77 77),Z1977,Z1977⟩,Z3005,Z5083⟩,⟨⟨Z1148,(R (R Z6770 u4 4) u75 75),Z1148,Z1148⟩,⟨(R u48 Z2261 48),(R Z7660 u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3208,Z5298⟩,⟨⟨(R u96 Z1458 96),(R (R (R Z6938 u6 6) u70 70) u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2461 48),Z3589,Z5733⟩⟩,⟨⟨⟨(R Z377 u6 6),Z6146,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1765,(R (R Z7301 u75 75) u77 77),Z1765,Z1765⟩,Z2775,Z3885⟩,⟨⟨Z967,Z6582,Z967,Z967⟩,⟨(R u48 Z2045 48),(R Z7504 u18 18),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3051 u121 121),Z5141⟩,⟨⟨(R u32 Z1209 32),(R Z6817 u4 4),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2313,(R Z7767 u34 34),Z2313,Z2313⟩,(R u48 (R u32 Z3284 32) 48),Z5448⟩,⟨⟨(R u32 Z1522 32),(R (R (R Z6961 u6 6) u34 34) u70 70),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2485 112),Z3665,Z5784⟩⟩,⟨⟨⟨Z519,(R Z6292 u75 75),Z519,Z519⟩,⟨Z1847,(R Z7334 u75 75),Z1847,Z1847⟩,(R u119 Z2831 119),Z4926⟩,⟨⟨Z1037,Z6664,Z1037,Z1037⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7544 u18 18),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3115,Z5186⟩,⟨⟨(R u89 (R u73 Z1292 73) 89),(R Z6853 u4 4),(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,(R u48 Z2361 48),Z3394,Z5574⟩,⟨⟨(R u32 Z1573 32),(R (R Z6981 u6 6) u70 70),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2645,Z3761,Z5863⟩⟩,⟨⟨⟨(R (R (R Z719 u70 70) u74 74) u77 77),Z6416,(R (R (R Z719 u70 70) u74 74) u77 77),(R (R (R Z719 u70 70) u74 74) u77 77)⟩,⟨Z1911,(R (R Z7402 u18 18) u77 77),Z1911,Z1911⟩,Z2958,Z5058⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R (R (R (R Z6724 u4 4) u6 6) u70 70) u105 105),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z2209,Z7607,Z2209,Z2209⟩,Z3158,Z5253⟩,⟨⟨(R u89 Z1401 89),(R (R Z6899 u6 6) u70 70),(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u48 Z2408 48),Z3465,Z5693⟩,⟨⟨(R u96 Z1606 96),(R (R Z7011 u6 6) u70 70),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R Z2680 u114 114),Z3829,(R Z6026 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),(R (R Z6092 u6 6) u70 70),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1651 96),(R Z7087 u18 18),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2748,Z3873⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6535 u34 34),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z2002 u55 55),(R Z7459 u77 77),(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R (R Z3020 u51 51) u57 57),Z5103⟩,⟨⟨Z1175,(R (R (R Z6783 u4 4) u34 34) u77 77),Z1175,Z1175⟩,⟨(R u112 Z2279 112),Z7681,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3234,Z5306⟩,⟨⟨Z1482,(R (R (R Z6944 u6 6) u70 70) u77 77),Z1482,Z1482⟩,(R u112 Z2472 112),Z3616,Z5743⟩⟩,⟨⟨⟨(R Z400 u70 70),Z6166,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z7310 u18 18) u34 34) u75 75),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R Z2782 u114 114),Z4763⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z6600,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u112 Z2058 112),(R Z7511 u18 18),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3078,Z5145⟩,⟨⟨(R u32 Z1219 32),(R Z6824 u4 4),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2335,Z7775,Z2335,Z2335⟩,(R u112 (R u96 Z3310 96) 112),Z5464⟩,⟨⟨(R u32 Z1533 32),(R (R Z6966 u6 6) u70 70),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z3697,Z5816⟩⟩,⟨⟨⟨(R Z590 u4 4),(R Z6320 u77 77),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1858,(R (R Z7353 u34 34) u75 75),Z1858,Z1858⟩,(R u119 Z2835 119),Z4986⟩,⟨⟨Z1044,Z6684,Z1044,Z1044⟩,⟨Z2179,(R Z7555 u18 18),Z2179,Z2179⟩,Z3125,Z5197⟩,⟨⟨(R u89 Z1337 89),(R (R Z6863 u4 4) u105 105),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u112 Z2376 112),Z3424,Z5603⟩,⟨⟨(R u32 Z1578 32),(R (R (R Z6995 u6 6) u34 34) u70 70),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R (R Z2651 u50 50) u51 51),Z3765,Z5868⟩⟩,⟨⟨⟨Z735,Z6432,Z735,Z735⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7413 u34 34) u77 77),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R (R Z2968 u50 50) u57 57),Z5062⟩,⟨⟨Z1104,(R (R Z6732 u4 4) u75 75),Z1104,Z1104⟩,⟨(R Z2236 u105 105),Z7626,(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3175,Z5261⟩,⟨⟨(R u32 Z1426 32),(R (R (R Z6919 u6 6) u70 70) u75 75),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2428 112),Z3506,Z5698⟩,⟨⟨(R u32 Z1628 32),(R (R (R Z7016 u6 6) u70 70) u105 105),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u49 Z2688 49),Z3842,(R (R (R Z6044 u6 6) u70 70) u77 77)⟩⟩⟩,⟨⟨⟨⟨Z310,(R Z6108 u75 75),Z310,Z310⟩,⟨(R u96 Z1656 96),(R Z7094 u18 18),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R Z2755 u50 50),Z3877⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6548 u34 34),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z2016,(R Z7488 u77 77),Z2016,Z2016⟩,Z3031,Z5122⟩,⟨⟨Z1186,(R (R Z6792 u4 4) u77 77),Z1186,Z1186⟩,⟨(R u112 Z2286 112),(R Z7739 u34 34),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3250,Z5359⟩,⟨⟨(R u89 Z1499 89),(R (R (R (R Z6949 u6 6) u18 18) u34 34) u70 70),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u112 Z2476 112),Z3620,Z5748⟩⟩,⟨⟨⟨(R u10 Z471 10),(R Z6248 u75 75),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z7318 u18 18) u75 75),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R u119 Z2818 119),Z4843⟩,⟨⟨Z1017,Z6620,Z1017,Z1017⟩,⟨(R u112 Z2070 112),(R (R Z7525 u18 18) u34 34),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3103,Z5160⟩,⟨⟨(R u96 Z1238 96),(R (R Z6840 u4 4) u34 34),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2345 u77 77),Z7790,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3328,Z5507⟩,⟨⟨(R u96 Z1547 96),(R (R (R Z6972 u6 6) u34 34) u70 70),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2605 113),Z3704,Z5840⟩⟩,⟨⟨⟨Z622,(R Z6348 u77 77),Z622,Z622⟩,⟨Z1869,(R (R Z7359 u34 34) u75 75),Z1869,Z1869⟩,(R u119 Z2839 119),Z5028⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z6712,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z2187 u74 74) u105 105),Z7570,(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,Z3146,Z5217⟩,⟨⟨Z1348,(R Z6876 u4 4),Z1348,Z1348⟩,(R u112 Z2386 112),Z3433,Z5658⟩,⟨⟨(R u32 Z1582 32),(R (R (R Z7000 u6 6) u34 34) u70 70),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2662,Z3773,Z5951⟩⟩,⟨⟨⟨Z739,(R Z6456 u34 34),Z739,Z739⟩,⟨(R Z1948 u6 6),(R Z7428 u77 77),(R Z1948 u6 6),(R Z1948 u6 6)⟩,Z2988,Z5066⟩,⟨⟨Z1126,(R Z6739 u4 4),Z1126,Z1126⟩,⟨(R Z2240 u75 75),(R Z7649 u34 34),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3181,Z5265⟩,⟨⟨(R u96 Z1440 96),(R (R (R (R Z6925 u6 6) u70 70) u75 75) u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2432 112),Z3519,Z5704⟩,⟨⟨(R u32 Z1633 32),(R (R (R Z7021 u6 6) u70 70) u105 105),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u119 (R u113 Z2708 113) 119),Z3854,(R (R Z6056 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R Z349 u67 67) u69 69),Z6134,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1759 u97 97) u114 114),Z7151,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2764,Z3881⟩,⟨⟨Z936,(R Z6568 u34 34),Z936,Z936⟩,⟨(R u119 Z2022 119),(R Z7496 u18 18),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3044,Z5137⟩,⟨⟨(R u119 Z1192 119),(R Z6812 u4 4),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2304,(R Z7747 u34 34),Z2304,Z2304⟩,Z3264,Z5373⟩,⟨⟨(R u89 Z1510 89),(R (R (R Z6954 u6 6) u18 18) u70 70),(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R u112 Z2481 112),Z3649,Z5759⟩⟩,⟨⟨⟨(R u10 (R u2 Z476 2) 10),(R Z6274 u75 75),(R u10 (R u2 Z476 2) 10),(R u10 (R u2 Z476 2) 10)⟩,⟨Z1826,(R Z7327 u75 75),Z1826,Z1826⟩,(R u119 Z2823 119),Z4904⟩,⟨⟨Z1028,(R Z6636 u105 105),Z1028,Z1028⟩,⟨(R u112 Z2076 112),(R Z7531 u18 18),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3108,Z5178⟩,⟨⟨(R u96 Z1245 96),(R (R Z6847 u4 4) u34 34),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2350 48),Z7810,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3337,Z5537⟩,⟨⟨(R u96 Z1558 96),(R (R Z6976 u6 6) u70 70),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2615 113),Z3756,Z5855⟩⟩,⟨⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z6376 u18 18) u105 105),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7372 u75 75),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u119 Z2867 119),Z5053⟩,⟨⟨Z1077,(R (R (R Z6719 u4 4) u6 6) u70 70),Z1077,Z1077⟩,⟨Z2201,(R Z7598 u105 105),Z2201,Z2201⟩,(R Z3153 u121 121),Z5236⟩,⟨⟨Z1380,(R (R Z6892 u6 6) u70 70),Z1380,Z1380⟩,(R u48 Z2403 48),Z3445,Z5671⟩,⟨⟨(R u96 Z1602 96),(R (R Z7006 u6 6) u70 70),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2674,Z3813,(R (R Z5992 u4 4) u34 34)⟩⟩,⟨⟨⟨(R (R Z773 u75 75) u77 77),Z6472,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1967,(R (R (R Z7446 u34 34) u77 77) u105 105),Z1967,Z1967⟩,(R (R Z2996 u114 114) u121 121),Z5070⟩,⟨⟨(R Z1142 u70 70),(R Z6746 u4 4),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u48 Z2254 48),Z7654,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3191,Z5280⟩,⟨⟨(R u96 Z1451 96),(R (R (R Z6933 u6 6) u70 70) u77 77),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2437 112),Z3525,Z5712⟩,⟨⟨(R u96 Z1643 96),(R (R Z7030 u6 6) u70 70),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u119 (R u113 Z2718 113) 119),Z3860,(R (R Z6068 u6 6) u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18694 ok18694)
