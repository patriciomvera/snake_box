import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s36478 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 7748371183765775745046) (lf 57349)) (node (lf 1319057) (lf 1144030864524427348) (lf 1319057) (lf 1319057)) (node (lf 42336097181701) (lf 9371783745845017919518) (lf 42336097181701) (lf 42336097181701)) (node (lf 8389533805) (lf 88520753250326) (lf 8389533805) (lf 8389533805))) (node (node (lf 15944059559941) (lf 3539321) (lf 7453367395972985421850) (lf 15944059559941)) (node (lf 11142328850567662002190) (lf 7379400274593406222360) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 13758972100) (lf 8855419034664868462636) (lf 13758972100) (lf 13758972100)) (node (lf 1684415537855774774) (lf 17248698450) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 97316510998665) (lf 734173611149213724) (lf 891803990382493734) (lf 97316510998665)) (node (lf 65424633258007) (lf 9371765728147973521432) (lf 65424633258007) (lf 65424633258007)) (node (lf 52232641470487) (lf 9298086856935755857978) (lf 52232641470487) (lf 52232641470487)) (node (lf 139105067245757) (lf 76974940848136) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 50031738707979) (lf 954858789453594670) (lf 107759387836466) (lf 50031738707979)) (node (lf 12685107381) (lf 7896044218846057807900) (lf 12685107381) (lf 12685107381)) (node (lf 120410617757850) (lf 1157559253780561928) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211543) (lf 108861046964236) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1006706695) (lf 3359055) (lf 882787994900512790) (lf 1006706695)) (node (lf 1368103) (lf 1144052854756982908) (lf 1368103) (lf 1368103)) (node (lf 1468220762757849094) (lf 9371873817837565493278) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 132507192090799) (lf 909815645750247450) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112710479126669) (lf 3408255) (lf 747687705345048612) (lf 112710479126669)) (node (lf 3288719401) (lf 7895918115857467949080) (lf 3288719401) (lf 3288719401)) (node (lf 130855776895174) (lf 9150485876150976970798) (lf 130855776895174) (lf 130855776895174)) (node (lf 66528305946681) (lf 141300800766002) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14228357272) (lf 756694358199435294) (lf 9224471006431507546150) (lf 14228357272)) (node (lf 1107989974220062870) (lf 9298086838244058185752) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804116164807) (lf 9372026963314640552008) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153061709118619886) (lf 90169080578056) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 981886983952629915) (lf 900819991971561526) (lf 909834884116725828) (lf 981886983952629915)) (node (lf 4228309039) (lf 9298113862040845713436) (lf 4228309039) (lf 4228309039)) (node (lf 6376087631) (lf 17248124940) (lf 6376087631) (lf 6376087631)) (node (lf 3391773) (lf 9002956940865608237068) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666230281) (lf 3359067) (lf 9076897045045469675542) (lf 22541666230281)) (node (lf 10920724719606218145800) (lf 8043483056850111528976) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14564270279) (lf 7379535391378320605224) (lf 14564270279) (lf 14564270279)) (node (lf 16175194289) (lf 945846092506480676) (lf 16175194289) (lf 16175194289))) (node (node (lf 81604190059559036492267526) (lf 900809545336029200) (lf 90167201644580) (lf 81604190059559036492267526)) (node (lf 11879653521) (lf 8043537104443686584344) (lf 11879653521) (lf 11879653521)) (node (lf 12470404365078758055954) (lf 7379535399074901999670) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 68727731871803) (lf 909835987185123398) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 84023517546408279848181778) (lf 1080953531370700830) (lf 134153572876356) (lf 84023517546408279848181778)) (node (lf 12416622745) (lf 7526983236581629083676) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 9372081009808703979598) (lf 8120901705) (lf 8120901705)) (node (lf 3219847) (lf 137448081276936) (lf 3219847) (lf 3219847))) (node (node (lf 846764701413228684) (lf 954865386523361338) (lf 1107994367904022598) (lf 846764701413228684)) (node (lf 9371806279240076607646) (lf 8043537107742221467678) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1056857) (lf 1157509776159227918) (lf 1056857) (lf 1056857)) (node (lf 3408169) (lf 107761669537806) (lf 3408169) (lf 3408169)))) (node (node (node (lf 900812294652559497) (lf 3408241) (lf 107762474844186) (lf 900812294652559497)) (node (lf 1417261) (lf 7379481334988652527632) (lf 1417261) (lf 1417261)) (node (lf 120410282221707) (lf 9371765739143089799212) (lf 120410282221707) (lf 120410282221707)) (node (lf 134706483601589) (lf 1157562554328760358) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 927837190414786698) (lf 878300893584719896) (lf 9002920925262728740900) (lf 927837190414786698)) (node (lf 11363716799950966136882) (lf 8043564126041450856472) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12544308438262711230532) (lf 9371909859828724056118) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 138004481663163) (lf 1071972170840522834) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10330573028833030774792) (lf 837764099630121004) (lf 14093746258) (lf 10330573028833030774792)) (node (lf 137451705696443) (lf 8043555121041219354652) (lf 137451705696443) (lf 137451705696443)) (node (lf 51133398212635) (lf 137449759055994) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211529) (lf 693631311784656908) (lf 3211529) (lf 3211529))) (node (node (lf 105014032031895) (lf 963882481382768716) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548449) (lf 7379508364282998194206) (lf 1548449) (lf 1548449)) (node (lf 958533) (lf 141296774512654) (lf 958533) (lf 958533)) (node (lf 3391797) (lf 891790798793261070) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155655) (lf 3342663) (lf 7748380190965030502422) (lf 155655)) (node (lf 29140078370853) (lf 1135024764781297750) (lf 29140078370853) (lf 29140078370853)) (node (lf 5704884293) (lf 7896107270340352737310) (lf 5704884293) (lf 5704884293)) (node (lf 62129722466349) (lf 1157560354231730198) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42334217805837) (lf 3244411) (lf 7453376403172240179226) (lf 42334217805837)) (node (lf 131403519221903) (lf 8043483061248158040088) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 9372080991117006307372) (lf 1695823) (lf 1695823)) (node (lf 136905775308983) (lf 15972810785) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 792721505079361672) (lf 837759151358033948) (lf 9224254833649393369126) (lf 792721505079361672)) (node (lf 93696104730989123407855638) (lf 8043618169236979400728) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65427317907479) (lf 8855419042361449857082) (lf 65427317907479) (lf 65427317907479)) (node (lf 140754468896956) (lf 9224002615577585745928) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 85232590957989897410068490) (lf 1116988376039227438) (lf 115455969345586) (lf 85232590957989897410068490)) (node (lf 12685058221) (lf 9297996768450533867548) (lf 12685058221) (lf 12685058221)) (node (lf 1126020317460381850) (lf 1157562552315494408) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326231) (lf 130851279847436) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1543626759) (lf 3277139) (lf 1098960780235522070) (lf 1543626759)) (node (lf 1324083581899038726) (lf 6346364587667236257808) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 113263121064130) (lf 9150566932148176764958) (lf 113263121064130) (lf 113263121064130)) (node (lf 140203773485263) (lf 141297579819034) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 918820095555379338) (lf 3539327) (lf 107763145932836) (lf 918820095555379338)) (node (lf 3288702993) (lf 9297870665461944008728) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 9298239972726016966702) (lf 5436465229) (lf 5436465229)) (node (lf 13872528070710125068344) (lf 130852689133618) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 116560313417880) (lf 819744752982736926) (lf 13556596786) (lf 116560313417880)) (node (lf 8120639543) (lf 9150548914451132366872) (lf 8120639543) (lf 8120639543)) (node (lf 1108004270019068102) (lf 8043735291414593568844) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153061708850118846) (lf 747672308289945608) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 33537051025421) (lf 954863187500105782) (lf 9224317900536851087428) (lf 33537051025421)) (node (lf 8523341871) (lf 9298140883638609985564) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 1157532865769537548) (lf 8523604055) (lf 8523604055)) (node (lf 3359007) (lf 675618012786769934) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79790579942186610048679940) (lf 3375457) (lf 7231862351899992031258) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 6862900443329807499280) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490495625) (lf 7822320299542938452008) (lf 13490495625) (lf 13490495625)) (node (lf 16443662547) (lf 11140382753) (lf 16443662547) (lf 16443662547))) (node (node (lf 87420906365067) (lf 981874338628845584) (lf 7748515306650433257508) (lf 87420906365067)) (node (lf 32439284441139) (lf 9371702677753190219800) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953392339) (lf 7822320307239519846454) (lf 120410953392339) (lf 120410953392339)) (node (lf 13946306041455445753914) (lf 1157555959406379078) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 118208171548823) (lf 774711505823563816) (lf 115462009143366) (lf 118208171548823)) (node (lf 16711622809) (lf 8043492070646436053020) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 9372081013107238862932) (lf 14564384969) (lf 14564384969)) (node (lf 3285391) (lf 9224254817156718952456) (lf 3285391) (lf 3285391))) (node (node (lf 52228882915351) (lf 1080966176089964602) (lf 1107996566927278154) (lf 52228882915351)) (node (lf 499769) (lf 6862963501421172195358) (lf 499769) (lf 499769)) (node (lf 1777825) (lf 10805690382) (lf 1777825) (lf 1777825)) (node (lf 3391789) (lf 9530343438) (lf 3391789) (lf 3391789)))) (node (node (node (lf 5033271307) (lf 3506545) (lf 10335649818) (lf 5033271307)) (node (lf 97318390243469) (lf 8043618164838932889616) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634004080183119200394) (lf 7527172396562072010796) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104664330421) (lf 2105394) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9346855575561) (lf 878304192119652376) (lf 9224317882944665042980) (lf 9346855575561)) (node (lf 12685058213) (lf 6715425574329711493144) (lf 12685058213) (lf 12685058213)) (node (lf 14295916741) (lf 9298276005921082507318) (lf 14295916741) (lf 14295916741)) (node (lf 9372081034554964132026) (lf 1157560358258262098) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 119307280507017) (lf 963864889196724268) (lf 137453047332946) (lf 119307280507017)) (node (lf 137451705688218) (lf 7600842270470639566876) (lf 137451705688218) (lf 137451705688218)) (node (lf 67626341195803) (lf 1157507576733286408) (lf 67626341195803) (lf 67626341195803)) (node (lf 3293453) (lf 7231862344203410636812) (lf 3293453) (lf 3293453))) (node (node (lf 720663361889681550) (lf 1144026466477916236) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 2105529) (lf 7600878300367170224158) (lf 2105529) (lf 2105529)) (node (lf 16712081577) (lf 1107974028549603342) (lf 16712081577) (lf 16712081577)) (node (lf 3506487) (lf 9002956941965119864846) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597579) (lf 3195211) (lf 108861718052886) (lf 1597579)) (node (lf 2751766533) (lf 1117012565295038554) (lf 2751766533) (lf 2751766533)) (node (lf 112163609419970) (lf 7896125284738862252062) (lf 112163609419970) (lf 112163609419970)) (node (lf 13429788193594314162220) (lf 10335035418) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 81000834017453136398098436) (lf 3391869) (lf 7748542322750639390746) (lf 81000834017453136398098436)) (node (lf 855780697969049742) (lf 6420178589958019465240) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197523471) (lf 8855274920576303972398) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144050661371822294) (lf 16375619700) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 3422773267) (lf 918823944650850332) (lf 9076689888258703278118) (lf 3422773267)) (node (lf 105015642742935) (lf 8043681219631762702360) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 9298239979323086733370) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 115457138711704186634747966) (lf 6124994647185017716744) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 102814874558603) (lf 900818892459933748) (lf 1108019656671526962) (lf 102814874558603)) (node (lf 16980091053) (lf 9150485866255372320796) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 725164211797442572) (lf 6241869853) (lf 6241869853)) (node (lf 3473689) (lf 882782497342373900) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764917767) (lf 3424597) (lf 882787997585014806) (lf 4764917767)) (node (lf 95668787273890) (lf 7822104113566684741648) (lf 95668787273890) (lf 95668787273890)) (node (lf 44535120453701) (lf 9372080983420424912926) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144046262788374702) (lf 1157560354500165658) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1171471) (lf 878287698908119056) (lf 11006738468) (lf 1171471)) (node (lf 7583703057) (lf 6641584554839210524696) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 9371765743541136310324) (lf 5436448841) (lf 5436448841)) (node (lf 16712130777) (lf 141304022384690) (lf 16712130777) (lf 16712130777))) (node (node (lf 30238650343447) (lf 900827138461597726) (lf 16375513138) (lf 30238650343447)) (node (lf 3825541145) (lf 9372080980121890029592) (lf 3825541145) (lf 3825541145)) (node (lf 1108003719927611542) (lf 9298140910026889052236) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1056889) (lf 107761266884616) (lf 1056889) (lf 1056889))) (node (node (lf 10478164982626875817996) (lf 1080963977066709046) (lf 9224480030123436720196) (lf 10478164982626875817996)) (node (lf 12819325087) (lf 6346436652957855711262) (lf 12819325087) (lf 12819325087)) (node (lf 8523603999) (lf 1157540562351046668) (lf 8523603999) (lf 8523603999)) (node (lf 3490079) (lf 84671925010446) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92919001391241) (lf 3490145) (lf 9224110711864247484442) (lf 92919001391241)) (node (lf 97318121808009) (lf 8043492064049366286352) (lf 97318121808009) (lf 97318121808009)) (node (lf 50033081294923) (lf 9298059825442386935848) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007157) (lf 1157532867514368038) (lf 2007157) (lf 2007157))) (node (node (lf 113810124972175) (lf 734173610880778264) (lf 7748524313849688014884) (lf 113810124972175)) (node (lf 1378133375302656018) (lf 7895981166252251250712) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 1089988771796639938) (lf 7896125297933001785398) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 140204713140459) (lf 945866983227408458) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 117658348617879) (lf 837761900606865448) (lf 135253218738246) (lf 117658348617879)) (node (lf 67624193450011) (lf 9371657643955939688476) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885013) (lf 9372026973210245202010) (lf 16711885013) (lf 16711885013)) (node (lf 3350935) (lf 1125974681821478920) (lf 3350935) (lf 3350935))) (node (node (lf 52228882882575) (lf 954873083104755784) (lf 1108019656671527020) (lf 52228882882575)) (node (lf 96718788214909369626001440) (lf 8043555122140730982430) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1925283) (lf 1157532865903755278) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 137448483930126) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597722763) (lf 3309943) (lf 137449289236506) (lf 9597722763)) (node (lf 96768634421388) (lf 9371864802941729341456) (lf 96768634421388) (lf 96768634421388)) (node (lf 59928551710789) (lf 7600977387255553949740) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135041812513849524) (lf 13288128545) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 44531361898505) (lf 927831143637172248) (lf 9224480012531250675748) (lf 44531361898505)) (node (lf 1499191) (lf 7379517368183718068248) (lf 1499191) (lf 1499191)) (node (lf 16443449557) (lf 7896107285733515526202) (lf 16443449557) (lf 16443449557)) (node (lf 68727732084845) (lf 137449758998636) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269787) (lf 1144008874291871788) (lf 16778215532) (lf 1269787)) (node (lf 4094124061) (lf 7379517370382741323804) (lf 4094124061) (lf 4094124061)) (node (lf 67626072629275) (lf 88519813251080) (lf 67626072629275) (lf 67626072629275)) (node (lf 3293455) (lf 9224110704167666089996) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 1080977171206242382) (lf 1318945) (lf 1318945)) (node (lf 9445588753034933305504) (lf 7527109338470707314718) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16644964520) (lf 1157515274254319638) (lf 16644964520) (lf 16644964520)) (node (lf 3375425) (lf 1107963581578444814) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 4630585349) (lf 3342667) (lf 130851950936086) (lf 4630585349)) (node (lf 810742502202319010) (lf 1144046257687216240) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 47834058006599) (lf 7896134291938117009438) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856700463) (lf 141297579343898) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 95118293049483) (lf 3506557) (lf 945840591391571994) (lf 95118293049483)) (node (lf 8781505959783715618958) (lf 7379409281792660979736) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532717255) (lf 7600959373956556062766) (lf 131405532717255) (lf 131405532717255)) (node (lf 1144050111280234678) (lf 16778215457) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14295474329) (lf 981891931620196380) (lf 9224281855247157641254) (lf 14295474329)) (node (lf 1107989974287311014) (lf 9371864807339775852568) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311441748119) (lf 9298077857433082495048) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204578889967) (lf 84671522357256) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 120407194820747) (lf 1116991674574110772) (lf 8781541999571487998020) (lf 120407194820747)) (node (lf 4228341815) (lf 8855355975473992138780) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 1157515273583230988) (lf 8389369933) (lf 8389369933)) (node (lf 3244315) (lf 7305793435686459179020) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13745036271621) (lf 3408215) (lf 9002902903167637831702) (lf 13745036271621)) (node (lf 26940786663461) (lf 6862891436130552741904) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101460473106039078920) (lf 9150368779262130241576) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1974385) (lf 17248321572) (lf 1974385) (lf 1974385))) (node (node (lf 25840603750411) (lf 783715955024183312) (lf 137449960325156) (lf 25840603750411)) (node (lf 16174686383) (lf 7527028270378879615000) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 8043681235024925491252) (lf 5436416017) (lf 5436416017)) (node (lf 9445854497302812229816) (lf 141300398391364) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 47830836371463) (lf 954870333990141982) (lf 111063828348996) (lf 47830836371463)) (node (lf 12416639145) (lf 6641539521041959993372) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 9372062994310682837068) (lf 5973401625) (lf 5973401625)) (node (lf 2105593) (lf 9127690248) (lf 2105593) (lf 2105593))) (node (node (lf 10537361549) (lf 1144021519950659638) (lf 9224281872839343685702) (lf 10537361549)) (node (lf 17114325175) (lf 6862945487022662680606) (lf 17114325175) (lf 17114325175)) (node (lf 761945) (lf 1157560353560641548) (lf 761945) (lf 761945)) (node (lf 3227943) (lf 7231871352502177021966) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92369178460297) (lf 3211631) (lf 7748380193164053757978) (lf 92369178460297)) (node (lf 11342749833) (lf 7527046280379342618640) (lf 11342749833) (lf 11342749833)) (node (lf 120410416455883) (lf 7600842279266732589100) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528305913909) (lf 1071947981584711718) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113811198697611) (lf 774708756306296856) (lf 9224263839749136498724) (lf 113811198697611)) (node (lf 33538661834789) (lf 7527055291976643887128) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132995625029) (lf 9371873831031705026614) (lf 51132995625029) (lf 51132995625029)) (node (lf 139105067032763) (lf 1107996569813041226) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1253401) (lf 1144006675268616232) (lf 130855440597066) (lf 1253401)) (node (lf 11585104751533025091610) (lf 8043537106642709839900) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711884953) (lf 9372081032898448162936) (lf 16711884953) (lf 16711884953)) (node (lf 3514795) (lf 9076473701182937939980) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550798358) (lf 1117002669690388552) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564833) (lf 7379481342685233922078) (lf 1564833) (lf 1564833)) (node (lf 133056612024482) (lf 1157536164438687758) (lf 133056612024482) (lf 133056612024482)) (node (lf 3227955) (lf 882783599538503694) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13624270987) (lf 3424633) (lf 945840589646479386) (lf 13624270987)) (node (lf 1433647) (lf 5829873772398985314328) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 9298077842039919706156) (lf 59928551661581) (lf 59928551661581)) (node (lf 69827109511223) (lf 13557309514) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 82209907429036952849055752) (lf 963877532842246168) (lf 11140956198) (lf 82209907429036952849055752)) (node (lf 65424767508503) (lf 7896026202248525037592) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106587207) (lf 8855355991966666555450) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329366077) (lf 1157562559563251828) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 50029859659795) (lf 900815593925050414) (lf 135256305746036) (lf 50029859659795)) (node (lf 8389107765) (lf 7379535384781250838556) (lf 8389107765) (lf 8389107765)) (node (lf 120410684874907) (lf 909815644542287880) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457297) (lf 9076545758776975998988) (lf 3457297) (lf 3457297))) (node (node (lf 270353) (lf 963886879429279828) (lf 270353) (lf 270353)) (node (lf 1728707) (lf 8043618172535514284062) (lf 1728707) (lf 1728707)) (node (lf 16846282987) (lf 10067386390) (lf 16846282987) (lf 16846282987)) (node (lf 3506497) (lf 9076491721079005593622) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 9076536757075279380502) (lf 90117)) (node (lf 1351843) (lf 981902377450422358) (lf 1351843) (lf 1351843)) (node (lf 5704851525) (lf 7527172388865490616350) (lf 5704851525) (lf 5704851525)) (node (lf 7584194637) (lf 141297311383574) (lf 7584194637) (lf 7584194637))) (node (node (lf 24740957921293) (lf 3187075) (lf 7748515301152875118618) (lf 24740957921293)) (node (lf 91277957943850287122137102) (lf 7526974227183351070744) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 112713499443340) (lf 9298140892434703007788) (lf 112713499443340) (lf 112713499443340)) (node (lf 136905775538391) (lf 884769) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 720655664502898824) (lf 878288799225069596) (lf 1098969576328544294) (lf 720655664502898824)) (node (lf 34638307581975) (lf 7379535382582227583000) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426781003847) (lf 9371873833230728282170) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153060609606975676) (lf 630578717978099720) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85231410240267290920763402) (lf 963865988708352046) (lf 945864778902454322) (lf 85231410240267290920763402)) (node (lf 12685107373) (lf 8043618171436002656284) (lf 12685107373) (lf 12685107373)) (node (lf 137453652033690) (lf 1107974028146950152) (lf 137453652033690) (lf 137453652033690)) (node (lf 3227927) (lf 111060070252556) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1543577607) (lf 3457359) (lf 891795194289471510) (lf 1543577607)) (node (lf 30239724216359) (lf 1144052856904466556) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393167559) (lf 8043735266125826129950) (lf 118211393167559) (lf 118211393167559)) (node (lf 140203907735759) (lf 1157536165243994138) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112711552868493) (lf 3441023) (lf 9076545771971115532324) (lf 112711552868493)) (node (lf 3288719377) (lf 8043492068447412797464) (lf 3288719377) (lf 3288719377)) (node (lf 113813011087502) (lf 8855355985369596788782) (lf 113813011087502) (lf 113813011087502)) (node (lf 13872528070710259515480) (lf 115459526115378) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 116560313417880) (lf 774708756708950046) (lf 9224480013630762303526) (lf 116560313417880)) (node (lf 1515577) (lf 9371873814539030609944) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 9372062992111659581512) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099734106302) (lf 7231862342004387381256) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 981886983818403978) (lf 918834390481076278) (lf 9224281871739832057924) (lf 981886983818403978)) (node (lf 4228309023) (lf 8043744272225569259548) (lf 4228309023) (lf 4228309023)) (node (lf 8523604059) (lf 88520081686540) (lf 8523604059) (lf 8523604059)) (node (lf 3440925) (lf 9076897039547911536652) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133852274697) (lf 3391835) (lf 9224480004834669281302) (lf 40133852274697)) (node (lf 10920724719606218129416) (lf 9371648630159615164432) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13490512009) (lf 8043618178033072422952) (lf 13490512009) (lf 13490512009)) (node (lf 140753663541424) (lf 141298250907684) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 81605370651179753903570950) (lf 918823943845543952) (lf 1107975676205875236) (lf 81605370651179753903570950)) (node (lf 16174686377) (lf 8855193843688383250456) (lf 16174686377) (lf 16174686377)) (node (lf 1522263958689046546) (lf 8043618185729653817398) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 69827243499579) (lf 1157536168196784198) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 84023517546404981246148614) (lf 1116982328389730334) (lf 135253084520516) (lf 84023517546404981246148614)) (node (lf 16711622837) (lf 7600770212876601507868) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 9298140914424935563348) (lf 5973286937) (lf 5973286937)) (node (lf 3227907) (lf 882780298319118344) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 963872585778118714) (lf 9076870049835984470086) (lf 1302559)) (node (lf 516157) (lf 9150341752166807830558) (lf 516157) (lf 516157)) (node (lf 729121) (lf 747686058359308302) (lf 729121) (lf 729121)) (node (lf 3424553) (lf 108861181181966) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1138699) (lf 3441009) (lf 108861986488346) (lf 1138699)) (node (lf 59926403915789) (lf 7527055287578597376016) (lf 59926403915789) (lf 59926403915789)) (node (lf 129206375243915) (lf 7379535393577343860780) (lf 129206375243915) (lf 129206375243915)) (node (lf 139104933028053) (lf 409633) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 927837191354318991) (lf 819744752580083736) (lf 9224281854147646013476) (lf 927837191354318991)) (node (lf 11363716799950966136868) (lf 9150368770466037219352) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 119311307530437) (lf 9150566945342316298294) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372081034555501134042) (lf 1098993768604794962) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 10268893321) (lf 900814494413422636) (lf 130855977467986) (lf 10268893321)) (node (lf 1126004373065261210) (lf 9371720694350722990108) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626206978075) (lf 725156514947497992) (lf 67626206978075) (lf 67626206978075)) (node (lf 3293449) (lf 7231817308207136849932) (lf 3293449) (lf 3293449))) (node (node (lf 105014032031887) (lf 1080976071694614604) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105533) (lf 8043591150937750011934) (lf 2105533) (lf 2105533)) (node (lf 958501) (lf 1157555955648282638) (lf 958501) (lf 958501)) (node (lf 3424565) (lf 909805197302775822) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3424585) (lf 9076545764274534137878) (lf 155659)) (node (lf 24741763391493) (lf 1144031964036055126) (lf 24741763391493) (lf 24741763391493)) (node (lf 5167947781) (lf 8043681222930297585694) (lf 5167947781) (lf 5167947781)) (node (lf 8389501005) (lf 1125988427595989014) (lf 8389501005) (lf 8389501005))) (node (node (lf 80999653353768227677749252) (lf 3277179) (lf 7748524308352129875994) (lf 80999653353768227677749252)) (node (lf 131404458746023) (lf 9297861658262689251352) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197556295) (lf 7379508373079091216430) (lf 61028197556295) (lf 61028197556295)) (node (lf 140204310421719) (lf 15973228654) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1812127763) (lf 878304192388087836) (lf 7748524314949199642662) (lf 1812127763)) (node (lf 93696104730989123407757334) (lf 7600959361861928157208) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 9150566947541339553850) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 78074452492296) (lf 2089087) (lf 2089087))) (node (node (lf 87421711769739) (lf 1144009973803499566) (lf 1098993765584617522) (lf 87421711769739)) (node (lf 12685058205) (lf 9371783744745506291740) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 725157614727577612) (lf 6241869909) (lf 6241869909)) (node (lf 3375385) (lf 134149814779916) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617368583) (lf 3293523) (lf 1107967979624480790) (lf 2617368583)) (node (lf 1324087979945549830) (lf 6641512492847125954576) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 117661167575234) (lf 9298140884738121613342) (lf 117661167575234) (lf 117661167575234)) (node (lf 131407411798191) (lf 1157555956453589018) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 918828891648401546) (lf 734170311808974864) (lf 108862657576996) (lf 918828891648401546)) (node (lf 7583703085) (lf 9371657641756916432920) (lf 7583703085) (lf 7583703085)) (node (lf 5436465225) (lf 9372026949020989390894) (lf 5436465225) (lf 5436465225)) (node (lf 16712130805) (lf 141303619682354) (lf 16712130805) (lf 16712130805))) (node (node (lf 1237015) (lf 837759151492251678) (lf 14093533234) (lf 1237015)) (node (lf 3825639465) (lf 9371909843336049639448) (lf 3825639465) (lf 3825639465)) (node (lf 972895731106496662) (lf 9298113888429124780108) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2105473) (lf 747672312182259720) (lf 2105473) (lf 2105473))) (node (node (lf 51129237069837) (lf 963870386754863158) (lf 1071964470836559940) (lf 51129237069837)) (node (lf 8523341855) (lf 9371927859933582409756) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 891801246301208588) (lf 6376054815) (lf 6376054815)) (node (lf 3408159) (lf 9076473702282449567758) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760533807327459983364) (lf 3408225) (lf 7453223280784909303834) (lf 79791760533807327459983364)) (node (lf 11342766245) (lf 7379409277394614468624) (lf 11342766245) (lf 11342766245)) (node (lf 14564270217) (lf 7896107275837910876200) (lf 14564270217) (lf 14564270217)) (node (lf 16846348531) (lf 11141390374) (lf 16846348531) (lf 16846348531))) (node (node (lf 96216999387275) (lf 1116982327450206224) (lf 9002893903664964468772) (lf 96216999387275)) (node (lf 32439150206995) (lf 7379472332187444281368) (lf 32439150206995) (lf 32439150206995)) (node (lf 133605092925651) (lf 7896107283534492270646) (lf 133605092925651) (lf 133605092925651)) (node (lf 1702428837122097210) (lf 1157559257941311558) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 118209782161559) (lf 783718705078321192) (lf 13288439878) (lf 118209782161559)) (node (lf 1531963) (lf 8855148809891132719132) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 9372026971011221946454) (lf 16711885015) (lf 16711885015)) (node (lf 3293443) (lf 891787500258377736) (lf 3293443) (lf 3293443))) (node (node (lf 34636696870927) (lf 1116994973108994106) (lf 9003083080138081812562) (lf 34636696870927)) (node (lf 1056829) (lf 7379472335485979164702) (lf 1056829) (lf 1056829)) (node (lf 17181638816) (lf 17248141326) (lf 17181638816) (lf 17181638816)) (node (lf 3440941) (lf 130851414065166) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1812062219) (lf 3539313) (lf 130852219371546) (lf 1812062219)) (node (lf 103915460010125) (lf 7600959357463881646096) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634058123378647646346) (lf 7822320301741961707564) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1135043461982863572) (lf 13153894433) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 26939175854093) (lf 900809545872900120) (lf 1107975676206350372) (lf 26939175854093)) (node (lf 16443220149) (lf 7379508360984463310872) (lf 16443220149) (lf 16443220149)) (node (lf 16443416787) (lf 9372062982216054931510) (lf 16443416787) (lf 16443416787)) (node (lf 9298289549712696230074) (lf 1157562557281550418) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 119309428007063) (lf 981879287706239020) (lf 15972810860) (lf 119309428007063)) (node (lf 1548349) (lf 8043564128240474112028) (lf 1548349) (lf 1548349)) (node (lf 67626072694859) (lf 738678858701897736) (lf 67626072694859) (lf 67626072694859)) (node (lf 3211535) (lf 7748371178268217606156) (lf 3211535) (lf 3211535))) (node (node (lf 855771900802187414) (lf 1144026468625399884) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1450145) (lf 8043600158137004769310) (lf 1450145) (lf 1450145)) (node (lf 16174882985) (lf 1157560353694859278) (lf 16174882985) (lf 16174882985)) (node (lf 3359035) (lf 9076743918260092289038) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 13020446858) (lf 3244363) (lf 111060741341206) (lf 13020446858)) (node (lf 3557138469) (lf 1135026963804553306) (lf 3557138469) (lf 3557138469)) (node (lf 116561655931074) (lf 8855355976573503766558) (lf 116561655931074) (lf 116561655931074)) (node (lf 1957999) (lf 10805788698) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720907) (lf 3416479) (lf 909811794372542490) (lf 86321394720907)) (node (lf 1071961176731410598) (lf 6641539518842936737816) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 100948774286038799349235726) (lf 9297996778346138517550) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144050661371822262) (lf 17248977012) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 5570256915) (lf 927831143905607708) (lf 9224263840848648126502) (lf 5570256915)) (node (lf 135802505322647) (lf 9150485864056349065240) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215052822) (lf 9372026955618059157562) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 115457138711704186634616894) (lf 82472499068936) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120407060603019) (lf 927840490224205876) (lf 1126035154961088562) (lf 120407060603019)) (node (lf 16980091037) (lf 9371846795140289593372) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 693631317086257164) (lf 6241820749) (lf 6241820749)) (node (lf 3490073) (lf 76973062111244) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4765048839) (lf 3473749) (lf 8781532967083465801750) (lf 4765048839)) (node (lf 100066833784994) (lf 7895891089861657165840) (lf 100066833784994) (lf 100066833784994)) (node (lf 48933166964805) (lf 7379472340983537303592) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080995317913600174) (lf 11006148641) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 25840603766799) (lf 734173610343907344) (lf 130852890460196) (lf 25840603766799)) (node (lf 11879702701) (lf 6715371531134182948888) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 8043618184630142189620) (lf 7583965261) (lf 7583965261)) (node (lf 16712114393) (lf 1157533969039278148) (lf 16712114393) (lf 16712114393))) (node (node (lf 47830836387863) (lf 918823944785068062) (lf 16509747250) (lf 47830836387863)) (node (lf 8120639529) (lf 6198817663272125448220) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 9298239989218691383372) (lf 1777753) (lf 1777753)) (node (lf 1056881) (lf 108860778528776) (lf 1056881) (lf 1056881))) (node (node (lf 10478164998020239958042) (lf 1116992774085738550) (lf 7748542346939895201862) (lf 10478164998020239958042)) (node (lf 17114325179) (lf 6420223629252828135454) (lf 17114325179) (lf 17114325179)) (node (lf 778333) (lf 141296640294924) (lf 778333) (lf 778333)) (node (lf 3522847) (lf 6125057700878335901710) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110511187435657) (lf 3514795) (lf 747682203894595610) (lf 110511187435657)) (node (lf 11879653541) (lf 6715371526736136437776) (lf 11879653541) (lf 11879653541)) (node (lf 1486230763086635018) (lf 9372026945722454507560) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 8389599349) (lf 945847192018108454) (lf 8389599349) (lf 8389599349))) (node (node (lf 113811198713999) (lf 878288798956634136) (lf 891802893421166628) (lf 113811198713999)) (node (lf 1378133375436873746) (lf 6641611576436974796824) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1089990970819895490) (lf 9298077847537477845046) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 140204713140443) (lf 1157555959674814538) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 963870386419859607) (lf 900812295390167080) (lf 137452242026566) (lf 963870386419859607)) (node (lf 67623924949019) (lf 6420223628153316507676) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368537) (lf 9372081016405773746266) (lf 14564368537) (lf 14564368537)) (node (lf 3416479) (lf 6051171644292049518604) (lf 3416479) (lf 3416479))) (node (node (lf 52231030431759) (lf 963880282359513160) (lf 52231030431759) (lf 52231030431759)) (node (lf 1564861) (lf 9371720695450234617886) (lf 1564861) (lf 1564861)) (node (lf 1990851) (lf 891801246435426318) (lf 1990851) (lf 1990851)) (node (lf 3457327) (lf 1107963581577969678) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10403029131) (lf 3342711) (lf 882790193923768346) (lf 10403029131)) (node (lf 103365905588364) (lf 8855364976076177129488) (lf 103365905588364) (lf 103365905588364)) (node (lf 42336231399437) (lf 8043699245025388494892) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135043461982617780) (lf 13288874054) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 44533509398537) (lf 927848735823216664) (lf 11140481062) (lf 44533509398537)) (node (lf 31339772796967) (lf 7527091320773662916632) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443416773) (lf 8043681238323460374586) (lf 16443416773) (lf 16443416773)) (node (lf 68727732019293) (lf 141304022384748) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 32437673631771) (lf 810743601377476654) (lf 134156391448686) (lf 32437673631771)) (node (lf 8389107771) (lf 7896026204447548293148) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357961290) (lf 882794046778015752) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3375377) (lf 91268860657676) (lf 3375377) (lf 3375377))) (node (node (lf 270367) (lf 1117005968225271886) (lf 270367) (lf 270367)) (node (lf 1614019) (lf 7600896314765679738910) (lf 1614019) (lf 1614019)) (node (lf 16107765928) (lf 1157516373765963798) (lf 16107765928) (lf 16107765928)) (node (lf 3408193) (lf 6125012669280108625942) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 2483134469) (lf 3391821) (lf 134150485868566) (lf 2483134469)) (node (lf 94569275629730) (lf 1144046259834699888) (lf 94569275629730) (lf 94569275629730)) (node (lf 47834057990151) (lf 8043708244528061857822) (lf 47834057990151) (lf 47834057990151)) (node (lf 69826438094895) (lf 882794047985975322) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112710479093899) (lf 3539325) (lf 1098962979259252762) (lf 112710479093899)) (node (lf 1071961176664227982) (lf 7526983234382605828120) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 113813078204559) (lf 7822320302841473335342) (lf 113813078204559) (lf 113813078204559)) (node (lf 2039929) (lf 17249026170) (lf 2039929) (lf 2039929))) (node (node (lf 14295670937) (lf 1080953531236483100) (lf 9076743931454231822374) (lf 14295670937)) (node (lf 1107989974287310998) (lf 7822347312344609701912) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415303) (lf 9371864833728054919240) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578889919) (lf 7453178234893030866952) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 120409073901723) (lf 1135006073083625524) (lf 9002902928456405270596) (lf 120409073901723)) (node (lf 4228341807) (lf 9298077833243826683932) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 1157516373094875148) (lf 6241755165) (lf 6241755165)) (node (lf 3277083) (lf 7453367388276404027404) (lf 3277083) (lf 3277083)))) (node (node (node (lf 22541129293829) (lf 3424599) (lf 9076743922658138800150) (lf 22541129293829)) (node (lf 22542605918217) (lf 7379400270195359711248) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125765) (lf 7379508369780556333096) (lf 119310502125765) (lf 119310502125765)) (node (lf 13577380161132323242032) (lf 882795697723179044) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 43432789794827) (lf 810737552788455440) (lf 882795691481907236) (lf 43432789794827)) (node (lf 11879686313) (lf 7600815246673852039192) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 9371864822732938641460) (lf 7583965201) (lf 7583965201)) (node (lf 2056315) (lf 1157559257807093828) (lf 2056315) (lf 2056315))) (node (node (lf 47832447049751) (lf 963859941058854942) (lf 115461874925636) (lf 47832447049751)) (node (lf 12416639129) (lf 6715326497336932417564) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 9372081008709192351820) (lf 5973385289) (lf 5973385289)) (node (lf 2105585) (lf 130851011411976) (lf 2105585) (lf 2105585))) (node (node (lf 12684861595) (lf 900822190994817082) (lf 9002956972751445442630) (lf 12684861595)) (node (lf 12819226783) (lf 7379454321087469649950) (lf 12819226783) (lf 12819226783)) (node (lf 761937) (lf 1157562552583929868) (lf 761937) (lf 761937)) (node (lf 3260711) (lf 7748380186566983991310) (lf 3260711) (lf 3260711)))) (node (node (node (lf 109961364504713) (lf 3285391) (lf 9076545766473557393434) (lf 109961364504713)) (node (lf 11879653513) (lf 7600833256674315042832) (lf 11879653513) (lf 11879653513)) (node (lf 129206509478091) (lf 8855220876281263800364) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727329169461) (lf 1107976778603741222) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113811198828687) (lf 783715955561054232) (lf 7748542328248197529636) (lf 113811198828687)) (node (lf 64325524299827) (lf 7600842268271616311320) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158341) (lf 9371900852629469298742) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204578791643) (lf 1157560357721391178) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 10330573015638421454856) (lf 783720904101576748) (lf 134153975529546) (lf 10330573015638421454856)) (node (lf 138001394393243) (lf 7379472334386467536924) (lf 138001394393243) (lf 138001394393243)) (node (lf 9150562459341049888920) (lf 88520216551438) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3547567) (lf 6051225687487578062860) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550798350) (lf 1135017068199903304) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105535) (lf 7600842271570151194654) (lf 2105535) (lf 2105535)) (node (lf 958573) (lf 945844441963970574) (lf 958573) (lf 958573)) (node (lf 3277107) (lf 8781532962685419290638) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13624369291) (lf 3449251) (lf 1098962979258777626) (lf 13624369291)) (node (lf 61026184060967) (lf 6198808653873847435288) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344237589254090412032012) (lf 9371864818334892130348) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528440148023) (lf 17248632906) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 79724190736521) (lf 981874339165716504) (lf 134151559610406) (lf 79724190736521)) (node (lf 34638307680295) (lf 8043600154838469885976) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106587159) (lf 9298077849736501100602) (lf 48934106587159) (lf 48934106587159)) (node (lf 114852675792889672658288700) (lf 1126035157578367094) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 32437673615371) (lf 900827139535339566) (lf 137455329034356) (lf 32437673615371)) (node (lf 4094009373) (lf 7527109337371195686940) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855771) (lf 945844441561317384) (lf 138003407855771) (lf 138003407855771)) (node (lf 3490065) (lf 9224119711366920847372) (lf 3490065) (lf 3490065))) (node (node (lf 1319071) (lf 1080980469741125716) (lf 1319071) (lf 1319071)) (node (lf 1613893) (lf 8855274911780210950174) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 17248206870) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 90170020102166) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 7231871356900223533078) (lf 155653)) (node (lf 1368227) (lf 1080981569252753494) (lf 1368227) (lf 1368227)) (node (lf 46734143692805) (lf 7600959365160463040542) (lf 46734143692805) (lf 46734143692805)) (node (lf 68727060930637) (lf 1098966829831716886) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42333143965709) (lf 3195259) (lf 9076680874462378754074) (lf 42333143965709)) (node (lf 11142328850567594819598) (lf 7600761203478323494936) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758972044) (lf 9371927868729675431980) (lf 13758972044) (lf 13758972044)) (node (lf 140204444672215) (lf 1319020) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 792721505079378060) (lf 774708756574732316) (lf 7748515307749944885286) (lf 792721505079378060)) (node (lf 65425170161687) (lf 7600896311467144855576) (lf 65425170161687) (lf 65425170161687)) (node (lf 47834326425623) (lf 8043735281518988918842) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153060609606975676) (lf 7231754255613330292744) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85232590831888008332066826) (lf 981880387217866798) (lf 1107994367903711282) (lf 85232590831888008332066826)) (node (lf 12685107357) (lf 8855274910680699322396) (lf 12685107357) (lf 12685107357)) (node (lf 137453651968154) (lf 1157560353292206088) (lf 137453651968154) (lf 137453651968154)) (node (lf 3277079) (lf 115458116829196) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617319431) (lf 3195219) (lf 945838390623223830) (lf 2617319431)) (node (lf 25841275035655) (lf 5756068777307456864272) (lf 25841275035655) (lf 25841275035655)) (node (lf 963883583378350274) (lf 8043744273325080887326) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 140203907735727) (lf 945844442769276954) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112711552966797) (lf 3473791) (lf 9224119724561060380708) (lf 112711552966797)) (node (lf 7583703087) (lf 8855148807692109463576) (lf 7583703087) (lf 7583703087)) (node (lf 130855776895118) (lf 8855364992568851546158) (lf 130855776895118) (lf 130855776895118)) (node (lf 113643749955258445950812216) (lf 141301337702450) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14228553880) (lf 783715955963707422) (lf 13153894450) (lf 14228553880)) (node (lf 3825655861) (lf 7896161310237346398232) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164759) (lf 8855365009061525962828) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153061709118619838) (lf 738665112927502344) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 981886983952621706) (lf 927841589735833654) (lf 945863681135755332) (lf 981886983952621706)) (node (lf 8523341879) (lf 8855419025868775440412) (lf 8523341879) (lf 8523341879)) (node (lf 6376087583) (lf 141296639819788) (lf 6376087583) (lf 6376087583)) (node (lf 3473693) (lf 6124994650483552600078) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134926016521) (lf 3490139) (lf 90170288537626) (lf 40134926016521)) (node (lf 97318121824421) (lf 6346391609265000529936) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270277) (lf 7527172394363048755240) (lf 14564270277) (lf 14564270277)) (node (lf 16577896691) (lf 1125990077601628196) (lf 16577896691) (lf 16577896691))) (node (node (lf 81605370723237347941498886) (lf 927831143100301328) (lf 1125990074983792676) (lf 81605370723237347941498886)) (node (lf 16174686353) (lf 9150341748868272947224) (lf 16174686353) (lf 16174686353)) (node (lf 1522266157712302098) (lf 9297996782744185028662) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 1702429936701104218) (lf 945864784204152902) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 84023517546408279781031942) (lf 1134996726899245086) (lf 137452107808836) (lf 84023517546408279781031942)) (node (lf 12416524441) (lf 7822131141761518780444) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 9371927890719907987540) (lf 8120901657) (lf 8120901657)) (node (lf 3252619) (lf 1107960283043086344) (lf 3252619) (lf 3252619))) (node (node (lf 17044242358287) (lf 981886984287633466) (lf 9224480031222948347974) (lf 17044242358287)) (node (lf 516153) (lf 9297915704756752678942) (lf 516153) (lf 516153)) (node (lf 106390194915959185433296928) (lf 1157516373229092878) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457321) (lf 111060204470286) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1006739467) (lf 3457393) (lf 111061009776666) (lf 1006739467)) (node (lf 11068316686594672459788) (lf 7896026197850478526480) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 120410416439435) (lf 7527109346167288709164) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104933028021) (lf 1318962) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 927837191354310794) (lf 878301993096364056) (lf 945846088949710884) (lf 927837191354310794)) (node (lf 12416622757) (lf 9297942723055982067736) (lf 12416622757) (lf 12416622757)) (node (lf 14564368595) (lf 9298140897932261146678) (lf 14564368595) (lf 14564368595)) (node (lf 9372081034555501134010) (lf 1157559258746617938) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 12416393367) (lf 918828892922937388) (lf 134154512400466) (lf 12416393367)) (node (lf 1126004373065261210) (lf 6715398554930970476572) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 52232909905947) (lf 1157502079175065608) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178765) (lf 90169349013516) (lf 3178765) (lf 3178765))) (node (node (lf 105014031999119) (lf 1117004868713644108) (lf 105014031999119) (lf 105014031999119)) (node (lf 1515697) (lf 6863008537417445982238) (lf 1515697) (lf 1515697)) (node (lf 565285) (lf 1098966829294845966) (lf 565285) (lf 565285)) (node (lf 3359031) (lf 9002920913168100835342) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1161938600137375748) (lf 3457353) (lf 10066739222) (lf 1161938600137375748)) (node (lf 29139809902597) (lf 1144031966183538774) (lf 29139809902597) (lf 29139809902597)) (node (lf 5704818693) (lf 9150485867354883948574) (lf 5704818693) (lf 5704818693)) (node (lf 8389500973) (lf 738678859909857306) (lf 8389500973) (lf 8389500973))) (node (node (lf 81000833945388945089052676) (lf 3309947) (lf 9076689881661633511450) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 6198817661073102192664) (lf 131403384938639) (lf 131403384938639)) (node (lf 43435743043599) (lf 7600896323561772761134) (lf 43435743043599) (lf 43435743043599)) (node (lf 135805995245751) (lf 17248927854) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3422740499) (lf 900809546141335580) (lf 891803992932794406) (lf 3422740499)) (node (lf 101717107859607) (lf 7822320290746845429784) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 9298140900131284402234) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827243729007) (lf 7231763262812585050120) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 102815008792731) (lf 819754099167117364) (lf 1108000964973576242) (lf 102815008792731)) (node (lf 16980091061) (lf 7896107269240841109532) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 1157503178955145228) (lf 6241869901) (lf 6241869901)) (node (lf 3408153) (lf 135249326424076) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764852231) (lf 3342675) (lf 7305793441184017317910) (lf 4764852231)) (node (lf 1324087980348203014) (lf 6715299469142098378768) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 117661570228418) (lf 9371927861033094037534) (lf 117661570228418) (lf 117661570228418)) (node (lf 140203773255855) (lf 1157559254988521498) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 918828892453707914) (lf 878285499884830736) (lf 111061680865316) (lf 918828892453707914)) (node (lf 3288670225) (lf 6346436649659320827928) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 9372080992216517935150) (lf 7583965263) (lf 7583965263)) (node (lf 136905775554777) (lf 135250735710258) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 17044108140563) (lf 878304192522305566) (lf 884786) (lf 17044108140563)) (node (lf 3825639449) (lf 9372026936926361485336) (lf 3825639449) (lf 3825639449)) (node (lf 1108004270019068054) (lf 9371900864724097204300) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1056895) (lf 9076545756577952743432) (lf 1056895) (lf 1056895))) (node (node (lf 51131384569883) (lf 963877534855512118) (lf 1098986069003436100) (lf 51131384569883)) (node (lf 12819325111) (lf 9372026939125384740892) (lf 12819325111) (lf 12819325111)) (node (lf 8523604047) (lf 909815644810723340) (lf 8523604047) (lf 8523604047)) (node (lf 3440927) (lf 6051225688587089690638) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760605864921497911300) (lf 3440993) (lf 7748371185964799000602) (lf 79791760605864921497911300)) (node (lf 97318121824393) (lf 7526983229984559317008) (lf 97318121824393) (lf 97318121824393)) (node (lf 972888033719779464) (lf 8043681228427855724584) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577880275) (lf 17248337958) (lf 16577880275) (lf 16577880275))) (node (node (lf 113809185431691) (lf 734172511369134104) (lf 9076680879959936892964) (lf 113809185431691)) (node (lf 11289668611578937106450) (lf 7527046284777389129752) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 8929206034056162730178) (lf 8043681236124437119030) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1702429936633724986) (lf 1107994370789785670) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 118209782210711) (lf 810740302842593320) (lf 130855172161606) (lf 118209782210711)) (node (lf 33539064487963) (lf 9150296715071022415900) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384921) (lf 9372081014206750490710) (lf 14564384921) (lf 14564384921)) (node (lf 3318163) (lf 909801898767892488) (lf 3318163) (lf 3318163))) (node (node (lf 52231030431771) (lf 1135009371618508858) (lf 9076870056433054236754) (lf 52231030431771)) (node (lf 466993) (lf 7527046288075924013086) (lf 466993) (lf 466993)) (node (lf 1990891) (lf 88520215904270) (lf 1990891) (lf 1990891)) (node (lf 3457325) (lf 134149948997646) (lf 3457325) (lf 3457325)))) (node (node (node (lf 5033287691) (lf 3252619) (lf 134150754304026) (lf 5033287691)) (node (lf 846773498580074636) (lf 7600977371862391160848) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8634058124478159274122) (lf 7896107278036934131756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135043461982863540) (lf 13154656324) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 44531361898509) (lf 900827138058944536) (lf 1125990074984267812) (lf 44531361898509)) (node (lf 16443154597) (lf 7600869289869380583448) (lf 16443154597) (lf 16443154597)) (node (lf 134704738771141) (lf 9372080996614564446262) (lf 134704738771141) (lf 134704738771141)) (node (lf 9372076526007534436538) (lf 141303619682412) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 14563877001) (lf 1116987276527599660) (lf 16375513196) (lf 14563877001)) (node (lf 4094124085) (lf 8043591149838238384156) (lf 4094124085) (lf 4094124085)) (node (lf 50033349713947) (lf 9127075848) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 8781388846397831544844) (lf 3244303) (lf 3244303))) (node (node (lf 855771900802187406) (lf 963883580894396494) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 2105521) (lf 9371765731446508404766) (lf 2105521) (lf 2105521)) (node (lf 16711753897) (lf 1125988427059118094) (lf 16711753897) (lf 16711753897)) (node (lf 3506491) (lf 1071934784022609934) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 872488965) (lf 3260747) (lf 115458787917846) (lf 872488965)) (node (lf 99517413531813) (lf 1144034163059310682) (lf 99517413531813) (lf 99517413531813)) (node (lf 116561924366530) (lf 9298077834343338311710) (lf 116561924366530) (lf 116561924366530)) (node (lf 69826572574799) (lf 10335821850) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 95117487743115) (lf 3441021) (lf 9002920919765170602010) (lf 95117487743115)) (node (lf 1071953480082833550) (lf 6715326495137909162008) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 100949364644900102929465358) (lf 9371783754641110941742) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117028513516011702) (lf 16509747233) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 5570453523) (lf 963859940924637212) (lf 7748542329347709157414) (lf 5570453523)) (node (lf 135801968320663) (lf 9298059816646293913624) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748167) (lf 9372080998813587701818) (lf 119311441748167) (lf 119311441748167)) (node (lf 115457138711704186097745982) (lf 675614714251886600) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 120409073885339) (lf 963869287243235380) (lf 7453376426261984362564) (lf 120409073885339)) (node (lf 9298010295745849426076) (lf 7600977378459460927516) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8389369941) (lf 1157509776025010188) (lf 8389369941) (lf 8389369941)) (node (lf 3522841) (lf 1098955282677383180) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1122313) (lf 3490133) (lf 9002893895968383074326) (lf 1122313)) (node (lf 100067236438178) (lf 5829873768000938803216) (lf 100067236438178) (lf 100067236438178)) (node (lf 40136939708425) (lf 6641611585233067819048) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144046262788145326) (lf 11007172644) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 43432789811215) (lf 756694357259911184) (lf 134151425392676) (lf 43432789811215)) (node (lf 11879702697) (lf 6862945483724127797272) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 7822320306140008218676) (lf 5436448785) (lf 5436448785)) (node (lf 136905641107641) (lf 945863684692525124) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 47832447000599) (lf 927831144039825438) (lf 16778215474) (lf 47832447000599)) (node (lf 8120639513) (lf 6346391615862070296604) (lf 8120639513) (lf 8120639513)) (node (lf 5973401685) (lf 9372026965513663807564) (lf 5973401685) (lf 5973401685)) (node (lf 2105599) (lf 111059801817096) (lf 2105599) (lf 2105599))) (node (node (lf 85837127663781805736280076) (lf 1135007172595253302) (lf 909835983628353606) (lf 85837127663781805736280076)) (node (lf 12819292335) (lf 6641584558137745408030) (lf 12819292335) (lf 12819292335)) (node (lf 778329) (lf 1157559254048997388) (lf 778329) (lf 778329)) (node (lf 3162407) (lf 90169483231246) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110512261177481) (lf 3539297) (lf 7231871359099246788634) (lf 110512261177481)) (node (lf 101716168319113) (lf 6420241635954756255760) (lf 101716168319113) (lf 101716168319113)) (node (lf 1486237360156401674) (lf 9372080988917983051816) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 68727597867093) (lf 1157540564095877158) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 96217938911371) (lf 756694357796782104) (lf 9002902910864219226148) (lf 96217938911371)) (node (lf 1482805) (lf 6715398552731947221016) (lf 1482805) (lf 1482805)) (node (lf 1089990970954113218) (lf 9371864823832450269238) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140204713140411) (lf 1098989370558283850) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 117659959230615) (lf 963862690173468712) (lf 115462277578826) (lf 117659959230615)) (node (lf 11585104751533025091634) (lf 6862945485923151052828) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711885001) (lf 9372063014101892137072) (lf 16711885001) (lf 16711885001)) (node (lf 3449251) (lf 78074720927756) (lf 3449251) (lf 3449251))) (node (node (lf 86440483642843358226989070) (lf 981894680869027912) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564857) (lf 6715398556030482104350) (lf 1564857) (lf 1564857)) (node (lf 1990819) (lf 1157533965415399438) (lf 1990819) (lf 1990819)) (node (lf 3506479) (lf 7305793436785970806798) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13624254603) (lf 3375481) (lf 891797393312727066) (lf 13624254603)) (node (lf 103365704188044) (lf 9372026932528314974224) (lf 103365704188044) (lf 103365704188044)) (node (lf 59928551710733) (lf 8855355984270085161004) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023543) (lf 17248600134) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429036952849072140) (lf 954852741401444376) (lf 107763280150566) (lf 82209907429036952849072140)) (node (lf 31339772796951) (lf 7600878297068635340824) (lf 31339772796951) (lf 31339772796951)) (node (lf 1098997070630109380) (lf 9150485882748046737466) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727732019261) (lf 1126030759531855982) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 50029859676187) (lf 819750800632234030) (lf 135255903092846) (lf 50029859676187)) (node (lf 4094074925) (lf 8043600157037493141532) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608357357895706) (lf 1157532865501102088) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3408145) (lf 7231871351402665394188) (lf 3408145) (lf 3408145))) (node (node (lf 270365) (lf 1135020366734786638) (lf 270365) (lf 270365)) (node (lf 1630403) (lf 7822257243650597011486) (lf 1630403) (lf 1630403)) (node (lf 16644636840) (lf 10066599958) (lf 16644636840) (lf 16644636840)) (node (lf 3440961) (lf 84672461881366) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 4630618117) (lf 3457357) (lf 135249997512726) (lf 4630618117)) (node (lf 98967322140834) (lf 1135043456478969976) (lf 98967322140834) (lf 98967322140834)) (node (lf 1468216364308684806) (lf 8855364983772758523934) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1648379043718479918) (lf 1157532866709061658) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 112711552835723) (lf 3359103) (lf 91270471270436) (lf 112711552835723)) (node (lf 1450033) (lf 7600770210677578252312) (lf 1450033) (lf 1450033)) (node (lf 131405532717199) (lf 7896107279136445759534) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528440393817) (lf 141300398063666) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14295670941) (lf 1116982328255512604) (lf 9224317884044176670758) (lf 14295670941)) (node (lf 1107986675685179542) (lf 7896134288639582126104) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 119311441649815) (lf 9150539933640156676168) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204578824383) (lf 9076491713382424199176) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 837756402579759242) (lf 1144013272338382900) (lf 9076689904751377694788) (lf 837756402579759242)) (node (lf 4228341791) (lf 9371864809538799108124) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 9395511308) (lf 8389369885) (lf 8389369885)) (node (lf 3293467) (lf 9076680866765797359628) (lf 3293467) (lf 3293467)))) (node (node (node (lf 40133315338245) (lf 3473751) (lf 1107967979624955926) (lf 40133315338245)) (node (lf 26940786663433) (lf 7600761199080276983824) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512069) (lf 7379517376979811090472) (lf 13490512069) (lf 13490512069)) (node (lf 13577380161132323012656) (lf 1157532867380150308) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 43433863536651) (lf 819744752043212816) (lf 909817289648783396) (lf 43433863536651)) (node (lf 11879686289) (lf 7822176175558769311768) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 9372026952319524274228) (lf 1728595) (lf 1728595)) (node (lf 69827377979483) (lf 1157560357318737988) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84022336846697872777953286) (lf 981874339568369694) (lf 13154222148) (lf 84022336846697872777953286)) (node (lf 16711622839) (lf 6862900449926877265948) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 9298239990318203011150) (lf 8120901717) (lf 8120901717)) (node (lf 3187075) (lf 134149546344456) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186381) (lf 918836589504331834) (lf 9076743949046417866822) (lf 103914386186381)) (node (lf 17114325167) (lf 7527028273677414498334) (lf 17114325167) (lf 17114325167)) (node (lf 1056861) (lf 725162012908371982) (lf 1056861) (lf 1056861)) (node (lf 3309863) (lf 9076545759876487626766) (lf 3309863) (lf 3309863)))) (node (node (node (lf 109962438246537) (lf 3309935) (lf 9224119719063502241818) (lf 109962438246537)) (node (lf 12416524425) (lf 7895981161854204739600) (lf 12416524425) (lf 12416524425)) (node (lf 113813212455051) (lf 9297942734051098345516) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104664576213) (lf 1157560355305472038) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 783713206245908618) (lf 878297595049787416) (lf 909817291930681380) (lf 783713206245908618)) (node (lf 64324987412517) (lf 7822203197156533583896) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544200349672429731908) (lf 8855401025763917086774) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204578660539) (lf 115459526328402) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10330573028833030774806) (lf 810742501865848876) (lf 135253487173706) (lf 10330573028833030774806)) (node (lf 138001528610971) (lf 7527046286976412385308) (lf 138001528610971) (lf 138001528610971)) (node (lf 1794139) (lf 88521021857818) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 6125012663782550487052) (lf 3383707) (lf 3383707))) (node (node (lf 86441664369572614550765582) (lf 1144024267454660680) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 8043564129339985739806) (lf 1548473) (lf 1548473)) (node (lf 892997) (lf 945833995731091470) (lf 892997) (lf 892997)) (node (lf 3309875) (lf 9002893891570336563214) (lf 3309875) (lf 3309875)))) (node (node (node (lf 909811796654784651) (lf 3473785) (lf 1107970178647736346) (lf 909811796654784651)) (node (lf 34637770711055) (lf 6346382606463792283672) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114897932) (lf 8855364991469339918380) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826975031351) (lf 14093533217) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 97316511015053) (lf 1116982327987077144) (lf 135251071254566) (lf 97316511015053)) (node (lf 30239992635415) (lf 9150404799263056248856) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 8043708259921224646714) (lf 48934106488855) (lf 48934106488855)) (node (lf 114852675792889672121417788) (lf 1157562559697469558) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 50029859659787) (lf 918829992434565166) (lf 137455463252086) (lf 50029859659787)) (node (lf 8389107757) (lf 7600896313666168111132) (lf 8389107757) (lf 8389107757)) (node (lf 138003407790235) (lf 141296371859464) (lf 138003407790235) (lf 138003407790235)) (node (lf 3522833) (lf 9395650572) (lf 3522833) (lf 3522833))) (node (node (lf 1319069) (lf 1117009266760155220) (lf 1319069) (lf 1319069)) (node (lf 46734412161093) (lf 9150422816960100646942) (lf 46734412161093) (lf 46734412161093)) (node (lf 16846250187) (lf 141297310908438) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 738672805616582678) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 7305658333195195957270) (lf 90119)) (node (lf 1351717) (lf 1117010366271782998) (lf 1351717) (lf 1351717)) (node (lf 4899512325) (lf 7822320294045380313118) (lf 4899512325) (lf 4899512325)) (node (lf 68727060930605) (lf 1157559254720086038) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42334217707533) (lf 3219847) (lf 9224254827052323602458) (lf 42334217707533)) (node (lf 131403519221927) (lf 7895909108658213191704) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758922892) (lf 9372026947921477763116) (lf 13758922892) (lf 13758922892)) (node (lf 140204444672183) (lf 2105452) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 792721505079378056) (lf 819744752848519196) (lf 9076680881059448520742) (lf 792721505079378056)) (node (lf 65424633159703) (lf 7896044216647034552344) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 8043744288718243676218) (lf 65426781003799) (lf 65426781003799)) (node (lf 140754468946108) (lf 630578721870413832) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 85232590957988797898440714) (lf 1080959579020197934) (lf 111057922768946) (lf 85232590957988797898440714)) (node (lf 16980091067) (lf 9150422815860589019164) (lf 16980091067) (lf 16980091067)) (node (lf 1126020317460381850) (lf 1125988426656464904) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293463) (lf 9396125708) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4764803079) (lf 3227987) (lf 82470620250134) (lf 4764803079)) (node (lf 10846928735012546469894) (lf 5829855753602429288464) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 963883583378350274) (lf 8855419026968287068190) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 132507191861423) (lf 1157540563290570778) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 774704907479523466) (lf 3506559) (lf 11006263332) (lf 774704907479523466)) (node (lf 3288703017) (lf 9150296712871999160344) (lf 3288703017) (lf 3288703017)) (node (lf 130855776862350) (lf 9298086850338686091310) (lf 130855776862350) (lf 130855776862350)) (node (lf 13872528070710259286072) (lf 17247862834) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14228553884) (lf 810737553727979550) (lf 13288128562) (lf 14228553884)) (node (lf 3825655833) (lf 8043744270026546003992) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 9298086866831360507980) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061709118554302) (lf 9076536749378697986056) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1286173) (lf 927848737836482614) (lf 9076743947946906239044) (lf 1286173)) (node (lf 4228243487) (lf 9150566931048665137180) (lf 4228243487) (lf 4228243487)) (node (lf 6376054863) (lf 882794047046451212) (lf 6376054863) (lf 6376054863)) (node (lf 3490077) (lf 82472901722126) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 738675004639838234) (lf 40134926082057)) (node (lf 101716168335525) (lf 6420178585559972954128) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502109321) (lf 7600959370658021179432) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846332147) (lf 1157562554194542628) (lf 16846332147) (lf 16846332147))) (node (node (lf 81605370723245044522893318) (lf 963859940119330832) (lf 7453367401470543560740) (lf 81605370723245044522893318)) (node (lf 8855234388183685070992) (lf 9297915701458217795608) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1522266157846519826) (lf 7527172402059630149686) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1702429936701104186) (lf 141300532609094) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 100615985504407) (lf 1144003926154002462) (lf 111063962566726) (lf 100615985504407)) (node (lf 16711622825) (lf 7895918118056491204636) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 9372026969911710318676) (lf 14564384981) (lf 14564384981)) (node (lf 3260675) (lf 882780301003620360) (lf 3260675) (lf 3260675))) (node (node (lf 34636696870935) (lf 981891933633462330) (lf 1098989367538319434) (lf 34636696870935)) (node (lf 516145) (lf 6420241643651337650206) (lf 516145) (lf 516145)) (node (lf 2105561) (lf 9529729038) (lf 2105561) (lf 2105561)) (node (lf 3506473) (lf 115458251046926) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1812045835) (lf 3482023) (lf 115459056353306) (lf 1812045835)) (node (lf 90673421238059478307602444) (lf 9371765723749927010320) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 129207314768011) (lf 8043618180232095678508) (lf 129207314768011) (lf 129207314768011)) (node (lf 136905641074869) (lf 1056818) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1187857) (lf 837759151089598488) (lf 9076743930354720194596) (lf 1187857)) (node (lf 16443187381) (lf 9371729699350954491928) (lf 16443187381) (lf 16443187381)) (node (lf 134704470319301) (lf 9372026953419035902006) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372081034555501002938) (lf 1108000967859552338) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 14563877015) (lf 927836092177694764) (lf 135254024044626) (lf 14563877015)) (node (lf 137451571470490) (lf 6862972507520915324956) (lf 137451571470490) (lf 137451571470490)) (node (lf 52232909840411) (lf 725157614459142152) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 738667308058443788) (lf 3244301) (lf 3244301))) (node (node (lf 7010483411371519295630) (lf 1135019267223158860) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1515681) (lf 7379517371482252951582) (lf 1515681) (lf 1515681)) (node (lf 16712081609) (lf 1157559254183215118) (lf 16712081609) (lf 16712081609)) (node (lf 3408183) (lf 945833994321805326) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335435) (lf 3162443) (lf 107762206408726) (lf 1335435)) (node (lf 3557105701) (lf 1080983768276009050) (lf 3557105701) (lf 3557105701)) (node (lf 117111747322053) (lf 9298059819944828796958) (lf 117111747322053) (lf 117111747322053)) (node (lf 68726792233005) (lf 1157515274522755098) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81000834017446539126980612) (lf 3342715) (lf 9224263834251578359834) (lf 81000834017446539126980612)) (node (lf 131404458745999) (lf 6346391613663047041048) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197556239) (lf 8043618181331607306286) (lf 61028197556239) (lf 61028197556239)) (node (lf 140204310192311) (lf 16375513121) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5570224147) (lf 900827138327379996) (lf 9002902911963730853926) (lf 5570224147)) (node (lf 135802102669463) (lf 7896107267041817853976) (lf 135802102669463) (lf 135802102669463)) (node (lf 103366625961301253300994070) (lf 9371927876426256826426) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975227999) (lf 639585921125171208) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 120407194837147) (lf 837768497676632116) (lf 137447141638194) (lf 120407194837147)) (node (lf 12684992669) (lf 8043681221830785957916) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 1157507577001721868) (lf 8389369947) (lf 8389369947)) (node (lf 3424537) (lf 137448349712396) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617434119) (lf 3391829) (lf 7748515298953851863062) (lf 2617434119)) (node (lf 100617059377319) (lf 7526956208386795044880) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 9372026940224896368670) (lf 1646665) (lf 1646665)) (node (lf 1144046262788374734) (lf 1107974029354909722) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 918828892453732493) (lf 734172510832263184) (lf 115459727441956) (lf 918828892453732493)) (node (lf 7583703081) (lf 6420223625954293252120) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 7379517383576880857140) (lf 5436465169) (lf 5436465169)) (node (lf 136905775554745) (lf 141303753916466) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 17044108140551) (lf 900809546275553310) (lf 15972810802) (lf 17044108140551)) (node (lf 8120639541) (lf 9372062965723380514840) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270018969750) (lf 8855419052257054507084) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1056893) (lf 9127215112) (lf 1056893) (lf 1056893))) (node (node (lf 10478020867438799962124) (lf 981884785264377910) (lf 1107993268392394820) (lf 10478020867438799962124)) (node (lf 12819325103) (lf 9372080982320913285148) (lf 12819325103) (lf 12819325103)) (node (lf 6375989279) (lf 945844441829752844) (lf 6375989279) (lf 6375989279)) (node (lf 3473695) (lf 6125012664882062114830) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79791760605869320014209030) (lf 3473761) (lf 9076536759274302636058) (lf 79791760605869320014209030)) (node (lf 11342766217) (lf 7895918111459421437968) (lf 11342766217) (lf 11342766217)) (node (lf 1663051) (lf 9150485872852442087464) (lf 1663051) (lf 1663051)) (node (lf 16846315731) (lf 141298384650278) (lf 16846315731) (lf 16846315731))) (node (node (lf 96217938927759) (lf 878287699444989976) (lf 9224254832549881741348) (lf 96217938927759)) (node (lf 1378131176279400466) (lf 7600833261072361553944) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 981902380739748034) (lf 9150485880549023481910) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 140204713140467) (lf 1157562556476244038) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 100066162573463) (lf 819747502097350696) (lf 134153707094086) (lf 100066162573463)) (node (lf 67624059232283) (lf 9297870667660967264284) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368585) (lf 9298239996915272777818) (lf 14564368585) (lf 14564368585)) (node (lf 3326211) (lf 1098953083654602760) (lf 3326211) (lf 3326211))) (node (node (lf 34636696838159) (lf 1144016570873266234) (lf 9224480037820018114642) (lf 34636696838159)) (node (lf 1056825) (lf 7895981169550786134046) (lf 1056825) (lf 1056825)) (node (lf 1925315) (lf 882794047180668942) (lf 1925315) (lf 1925315)) (node (lf 3506477) (lf 135249460641806) (lf 3506477) (lf 3506477)))) (node (node (node (lf 5033385995) (lf 3277175) (lf 135250265948186) (lf 5033385995)) (node (lf 103365905588388) (lf 7896125277042280857616) (lf 103365905588388) (lf 103365905588388)) (node (lf 1679437) (lf 9150485875051465343020) (lf 1679437) (lf 1679437)) (node (lf 1117027414004367540) (lf 17248583748) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 26939175854089) (lf 918823944382414872) (lf 9076897052742051069988) (lf 26939175854089)) (node (lf 1098981675520925860) (lf 7896017195049270280216) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564368581) (lf 7822320309438543102010) (lf 14564368581) (lf 14564368581)) (node (lf 2072701) (lf 141303753916524) (lf 2072701) (lf 2072701))) (node (node (lf 7969822190145161576584) (lf 1135001675037114412) (lf 16509747308) (lf 7969822190145161576584)) (node (lf 4094124077) (lf 6863008536317934354460) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694811) (lf 10805641224) (lf 67626072694811) (lf 67626072694811)) (node (lf 3260687) (lf 9002749775282748817420) (lf 3260687) (lf 3260687))) (node (node (lf 855771900802154638) (lf 981897979403911246) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 2105505) (lf 7379535385880762466334) (lf 2105505) (lf 2105505)) (node (lf 16644964552) (lf 1157562552718147598) (lf 16644964552) (lf 16644964552)) (node (lf 3350935) (lf 1098956382189486094) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 2483101701) (lf 3293515) (lf 10067214358) (lf 2483101701)) (node (lf 810742502202319010) (lf 1117024659922944112) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1630279) (lf 9371864810638310735902) (lf 1630279) (lf 1630279)) (node (lf 69826572574767) (lf 17248239642) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112709673787531) (lf 3473789) (lf 9076707896060143026202) (lf 112709673787531)) (node (lf 1071961176731410574) (lf 6862900447727854010392) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 100949364644900102929432590) (lf 7527172397661583638574) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144050661371592886) (lf 17248993398) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 12147990681) (lf 981874339434151964) (lf 909818391442309158) (lf 12147990681)) (node (lf 855785096552431766) (lf 9371846792941266337816) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804250415315) (lf 8855355999663247949896) (lf 135804250415315) (lf 135804250415315)) (node (lf 115457138711701987074490430) (lf 9076473698983914684424) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 102815008776331) (lf 981883685752750132) (lf 891820485607211076) (lf 102815008776331)) (node (lf 1564735) (lf 7822338307344378200092) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 738678858970333196) (lf 6241820701) (lf 6241820701)) (node (lf 3195163) (lf 1107962482066341900) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13745036271623) (lf 3359063) (lf 9076680872263355498518) (lf 13745036271623)) (node (lf 1384489) (lf 6420169578360718196752) (lf 1384489) (lf 1384489)) (node (lf 12101460473106039095304) (lf 7379481348182792060968) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1144045712696787118) (lf 11006910500) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 43433863553039) (lf 774708755769425936) (lf 135250937036836) (lf 43433863553039)) (node (lf 11879702673) (lf 7379454317788934766616) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 7896107282434980642868) (lf 7583965257) (lf 7583965257)) (node (lf 16711884985) (lf 1157540566109143108) (lf 16711884985) (lf 16711884985))) (node (node (lf 30238650327047) (lf 954852741804097566) (lf 108864805060676) (lf 30238650327047)) (node (lf 12416639157) (lf 6420178592157042720796) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 9298276018015710412876) (lf 8120901719) (lf 8120901719)) (node (lf 2105597) (lf 115457848393736) (lf 2105597) (lf 2105597))) (node (node (lf 10478164998020239958028) (lf 1144014371850010678) (lf 9076707920249398837318) (lf 10478164998020239958028)) (node (lf 12819292319) (lf 6715371534432717832222) (lf 12819292319) (lf 12819292319)) (node (lf 778321) (lf 1107974028415385612) (lf 778321) (lf 778321)) (node (lf 3211559) (lf 747675606824828942) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110512261243017) (lf 3178861) (lf 7453232287984164061210) (lf 110512261243017)) (node (lf 12416524453) (lf 7379472327789397770256) (lf 12416524453) (lf 12416524453)) (node (lf 1486237360290619402) (lf 7527055302971760164908) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 68727597867061) (lf 141298385125414) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113810124955787) (lf 878294296514854936) (lf 9076689887159191650340) (lf 113810124955787)) (node (lf 31339638579237) (lf 7379481339386699038744) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 7896134305132256542774) (lf 1744981) (lf 1744981)) (node (lf 139105067163867) (lf 1157559258209747018) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 117659959279767) (lf 1116985077504344104) (lf 13556875338) (lf 117659959279767)) (node (lf 94905178124558541550665754) (lf 7379454319987958022172) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564270233) (lf 9372081028500401651824) (lf 14564270233) (lf 14564270233)) (node (lf 3482023) (lf 82472767504396) (lf 3482023) (lf 3482023))) (node (node (lf 86441664234464075638292494) (lf 1080973872671359048) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564849) (lf 6862972508620426952734) (lf 1564849) (lf 1564849)) (node (lf 1597603) (lf 909815644944941070) (lf 1597603) (lf 1597603)) (node (lf 3195187) (lf 7453367389375915655182) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10403045515) (lf 3408249) (lf 909811792090644506) (lf 10403045515)) (node (lf 846773498580074636) (lf 9372080975723843518480) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535388872717) (lf 9150503889449974857772) (lf 44535388872717) (lf 44535388872717)) (node (lf 69827109511255) (lf 13556596769) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82209907429036952849072136) (lf 963859940656201752) (lf 108862791794726) (lf 82209907429036952849072136)) (node (lf 31339772698647) (lf 7822239225953552613400) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 8043699252721969889338) (lf 1761367) (lf 1761367)) (node (lf 68727329366109) (lf 1157560360539963508) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 50031738724379) (lf 837765199141748782) (lf 137454926381166) (lf 50031738724379)) (node (lf 4094074909) (lf 9371765730346996776988) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 891801246032773128) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440913) (lf 747674511205515276) (lf 3440913) (lf 3440913))) (node (node (lf 270361) (lf 1144027565989544014) (lf 270361) (lf 270361)) (node (lf 1663171) (lf 7896044219945569435678) (lf 1663171) (lf 1663171)) (node (lf 136355549610152) (lf 10805755926) (lf 136355549610152) (lf 136355549610152)) (node (lf 3473729) (lf 693636809342795798) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 4630814725) (lf 3490125) (lf 137449020801046) (lf 4630814725)) (node (lf 98967590576290) (lf 1144050655733727352) (lf 98967590576290) (lf 98967590576290)) (node (lf 1468220762355195910) (lf 9298086841542593069086) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 140203907735787) (lf 891801247240732698) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 95118293082253) (lf 3383707) (lf 7305658340891777351716) (lf 95118293082253)) (node (lf 3288719405) (lf 7822131139562495524888) (lf 3288719405) (lf 3288719405)) (node (lf 131405532684431) (lf 8043681231726390607918) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528440393785) (lf 108862456250418) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12080873624) (lf 1144003926019784732) (lf 9076897053841562697766) (lf 12080873624)) (node (lf 9076653869361651826838) (lf 9150512885654113337368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415255) (lf 9150548940839411433544) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310388927) (lf 9224065665972369047560) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 981871590655615114) (lf 837769597188259894) (lf 7748542345840383574084) (lf 981871590655615114)) (node (lf 8523341883) (lf 8043708243428550230044) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 10805673996) (lf 6376087639) (lf 6376087639)) (node (lf 3375389) (lf 9224254819355742208012) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541666164741) (lf 3539287) (lf 9076870023447705403414) (lf 22541666164741)) (node (lf 31338833174537) (lf 7895909104260166680592) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 9371765736944066543656) (lf 110514274869385) (lf 110514274869385)) (node (lf 13577380161132188794928) (lf 1157533966891794468) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 43433863667727) (lf 837759150552727568) (lf 945846087204618276) (lf 43433863667727)) (node (lf 16174686381) (lf 7895963151853741735960) (lf 16174686381) (lf 16174686381)) (node (lf 50033618231379) (lf 9372080995515052818484) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979451) (lf 1157562556342026308) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 84023517438318590189256710) (lf 981891931754414110) (lf 130855037943876) (lf 84023517438318590189256710)) (node (lf 12416622761) (lf 7379409283991684235292) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 9372026966613175435342) (lf 5973385241) (lf 5973385241)) (node (lf 3195139) (lf 135249057988616) (lf 3195139) (lf 3195139))) (node (node (lf 12684861581) (lf 927843788759089210) (lf 9224317901636362715206) (lf 12684861581)) (node (lf 17114325151) (lf 7822176178857304195102) (lf 17114325151) (lf 17114325151)) (node (lf 729169) (lf 725164211931660302) (lf 729169) (lf 729169)) (node (lf 3326247) (lf 9529868302) (lf 3326247) (lf 3326247)))) (node (node (node (lf 109962438312073) (lf 3375473) (lf 10335174682) (lf 109962438312073)) (node (lf 6789194545579406164104) (lf 9371720687753653223440) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 129207314784459) (lf 9371729710346070769708) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104664576181) (lf 1125991177113255974) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 927828394321764490) (lf 810737553325326360) (lf 8781559996377811468324) (lf 927828394321764490)) (node (lf 11363464596172608782372) (lf 7895990173451506008088) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12544308438262711230546) (lf 9298122883533751631926) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 138005018534075) (lf 141301337915474) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 84628054252200188107210760) (lf 819749701120606252) (lf 137452510462026) (lf 84628054252200188107210760)) (node (lf 104466222637210) (lf 7600833263271384809500) (lf 104466222637210) (lf 104466222637210)) (node (lf 67626206978131) (lf 17247862817) (lf 67626206978131) (lf 67626206978131)) (node (lf 3178761) (lf 84671790792716) (lf 3178761) (lf 3178761))) (node (node (lf 87421577519247) (lf 927853684363739212) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548465) (lf 6862999530218191224862) (lf 1548465) (lf 1548465)) (node (lf 892965) (lf 88520216379406) (lf 892965) (lf 892965)) (node (lf 3326259) (lf 9076680867865308987406) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1155085) (lf 3506553) (lf 7305793443383040573466) (lf 1155085)) (node (lf 61026049777679) (lf 6862891440528599253016) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 9371873825534146887724) (lf 112713566560397) (lf 112713566560397)) (node (lf 1684412239320891446) (lf 14094180434) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 97316511015049) (lf 1144003925751349272) (lf 137450094542886) (lf 97316511015049)) (node (lf 65424633258023) (lf 9297978751853001097240) (lf 65424633258023) (lf 65424633258023)) (node (lf 52232641470535) (lf 8855364999165921312826) (lf 52232641470535) (lf 52232641470535)) (node (lf 114852675792886373586534460) (lf 6051162634893771505672) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 50031738740763) (lf 927837191689322542) (lf 945863679390810162) (lf 50031738740763)) (node (lf 8389107741) (lf 7822257242551085383708) (lf 8389107741) (lf 8389107741)) (node (lf 137453652033738) (lf 1098966828892192776) (lf 137453652033738) (lf 137453652033738)) (node (lf 3162391) (lf 107761535320076) (lf 3162391) (lf 3162391))) (node (node (lf 1319065) (lf 1135023665269669972) (lf 1319065) (lf 1319065)) (node (lf 5167980613) (lf 9297996769550045495326) (lf 5167980613) (lf 5167980613)) (node (lf 137454927306954) (lf 1157532866440626198) (lf 137454927306954) (lf 137454927306954)) (node (lf 3162439) (lf 7305649325995941199894) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p36478 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ac0b881c504d60d541b8826903f200548f482ed042a49441ed870924a61cbc2ce81b70f4e1d6444c86fd0bb61bea929cac71f263142928d25103ce0fc454685c70f0949460fd81ff1519493e7348e6507e149362ed90f8a497392c72683f0a49317f42ec52438d3208d41de8719052d0d561aa924307aa0f9c17281e7023e0d145dc435586be0d541ea91e9042a491e5dd8f93151949161d6835ea48747a410a8ab51f263102920c20305ca091c10e51e9823e47a4093523f97b23e4c54846c587e61b128eed1dd0f0148ee87092378bb643728f4c5530f09461e12283f09f2707fc2ab816e8f0b07fc0b7435583f60ec40f341ad87e61762094c1ad007600e40e2801506aa1e1400c8017006a04ac0d38f9302513e5640988269f2700542ed8f929ccf031c6d1c71710050d56002800106a933768ed8810911347842634885818e1ee63dc871790da1db2280c72d0b521c5a27dc50109f6171242bc3f50a4213523dbc89f0fd51e160028001060e368a3a4c5f90bb11cf635586948d8f1c6434c45bd87e6004a212c3f5084916ce39685ad0e2d15ce39687168a1b224c3d042f78e6618f41e8886510ce1fda0d6c1c5007200ec0778005000216f40d6827f04fa02dc17b835585fa368a17bc1a7007a00e401d81f901ce0064002800105ee0dc41bf83550a1a15742b68da30032039c8968355007a00e40018001060e16cc20e86c7015211bc229880f0e7a215c2b946c780224494899912b0c9a1b1627484d28b6700140018001100220143a0874910221e14229813f08de13dc0548011226644ac32684d48a1b001400181890f361d2440a845686ab0d54054912508fe44a21aac07522510bde733800500020bdc6d143039126218217bc015060e0bdc3f887f30eba1d4c3f58837113a1e840db85b30b7216442cb859d0e2e0014001800106061074286835503121e5c3cc87410e8a1e04413923b027d143600280010d8e143409f87810e82221436246c7800a13143628611904e13f643688888607001400188010e821e5c44281890d8a0d520d6c1c50b7a069c01c803b000a000c91b82fd1cce3e541b8837f035a47a40c4912d007600e491b82fd06060c1c000822901ce00e407881f90032001400180010f6a1edc3dc87bb0e7a1d043a2874910ae22143b68785018e04fc27b84891cce13f48c380a908de15ce30886390bb64494899912722621aac66e44fd8b4e1244282848d09fa1714424875d108222742b987170d8d47a601d800123d21e5a8c3c011085a449a7cac03b0072071491b830305fa16f40d380ef03f2005400082f70fe21fcc3fb875d0ea61d5c3f587a110ca06dc2c8859b0b3a08a407780f101ce0064002800300021ed43db87b90e7a1d043a288570f2e2044442876d0312031c1aa8f95247e11548c34f958c221b1430a863c8b7b00e401d80ef03f2005400b800500020dec13287c90f9a1d4c3ab87f30f4a06dc2de82f71b4704f43c287490f7608aa17bc2f706060f42410c89f106d1abe44f882082533e5c6d18f951ece3e4432284f305da19bc09486ad0d5e05ba91fc075015211fc8c0523d85da087a91dc4c50a1948e63f087e30ea61d543f987a307a216f40db5237800a0004113813d246b1eec919c85b0f0948c639d87370e6a350430b8d3ca41f1934907522fa44e1072403c847100d1d36006874b8e9a1d2a8f6d1ed08391d463a887bea45b1efc210922b8ea220223b5c8870ed54836906822ca45300cc39d87390bde17c42178237083a08a4913c807108e1ef2912c8010e82204422b5223898e48868f08420a43f17e490ec73b0e6a18ba90dc02b23ef140c21091d723c320048eec8871049204e43688128fb71cdc39a91f70fb6479c3744e6f85fe0b4a3edc7db23ee486c3238e6e9d970fdc23f84149d5738e42ef8e869cdf3aac2ed8ea69c4f0b4490b84c49057211c4154cdf90b620a23edce6f243a191c32587db23b9337621e85ee8fb7487c3ed8eed04420f6c1f483191dee1cec39c87370b8e177475d85ef087a14a4765850319ba180466f47db9c4e487c11083db07d20c642ae873b0e721f6c3a487bb0bb6178475c85ef0be210f411b91e099d300cc11547db8e721cdc3ed8829059e33a4262521f85fe3bdc2ed8eeea43b47dc90dc7370e6a0f8c1ed835f0dc9389e08a8e26a433131c16992179056211c3ee5215805609fc11652139dee136c75e4e6f8c9e39ba908c8870fad483e39c873507d20f6c34886930a4a0c5a674c6590cb633a2906c7b70e821f5c16951e1845600cc8f042cd85fa0b343eb8887005e1edc115520b85fa3822904c2d505a1481e16e82d08ecb220c3b252058e721cdc275866aa407216c3ed520188aa47fe006881310da1d0a8fec0fb00e203828f4d1db045139be7378e8698bb1cec39b91e918b9205e4238816a3f711c422a51f980de115a8fbc7370e6a17342fe91e70dce3a1c2c085cd1cdf39bc8fac5db1d2547ce24591f188ae47be21091eda3c62042737c7390e6e19ac27385dd1cdd47ae2078480a3d31cec39b86090c1e32a262ecc5d0c0a316a8f0d1e11d95479e1f183db06bd47960388012a3c7221c40051e18bb63b1a8efc5cf0b9a148c26a4d4f8c12183c6a751dd9dca176c76f51db910e1eda8ecc48b0841475e08984c69c4f044471351d5806608b28e9c2050521) (ReplayFast.packedGroup 6 0xde419791878cae14228bfc171025602c4874c1fb03d13dce56b80b71615303e33c867d1651300e874856d21c50d561f9881d0136105216fc36d064a0b241e8835505bd2f9e44987e095cf2b9c05b8b2297972b5405b8af4903b080c2de4587825602c40ff87850a66171c2a985570ab215340f48bbb1812301c6068b3f0e62045c5f08659065e079c10b85930b2a300c607839307e207041cb80a517960dd4284c2e307a20d563f088930fe5085e39884e1105e1d4c42588770b8a142435241e785762f2c1ba82e30fc61d543e58264825307140b8812b007200ec07781f90162005400b82170d7604a419183d507ba490c0f38a8d067e0ce45498a9517ce0d9492c41e787ba0f541a2918706ca2ee2094c21702520714095803d007200ec07881f90032005400b803503ce0d54546858710393d9e1a98a96903b2a6435d81a70032005400b8f671ee63da440e81209ee71aec0d38121103a49927b3c015002e49b47b9838105d22a5c1a98f669edf1314723c189104e1e6643687988b0f00d401c812b03ce071401e8017002a00640fc80f10076085c1aa8a99151a161c93683d307b6391c35d81a7024242a440ec3db07a613cc40e870506fe2aa2723c6bb034e05c410a8a8f06ce0dec54b8121103a2f122c3c0350072079c01e8a990076069c07380b10032005c08f8e470b0e0e0454b8353214d161e35d81a70242161c8544e3b9c7a38ec1f84587834e05c420784e9015201d41b28587152e05dc5514e4795322a340d38215015e05c4174812124aa103c5e2c35322490d5635d81a702561e1429985c70aa6155c2ac854d22fe049c4988c09180e30341e985970e620d542098bc50ca213844178753109621dc2e285090d452f1638290cb0caa303a1aacc0712621aec17684130e0a303c32a9140842f07140b8812b007200ec0588019002a005c1aa8e4707aa490c0d3924707d20f941ee81a706820d141a4892117862ed40939263042e3da42798f6f0cae1c245e25263843a09b2930c53d09c1207620784f31536166c0db87a50eae207423e8709155218147bbc5eb1549391e01a8017002a00640fc80f1007600e401e812906aa04ac0f3926307a607147238a8d153249840d3811f02423ddc7b4927189e60bba7bbc24b1eed49be3848aa89eef2a3c7ba840f0bd62a6c55286091eed498601c80350256079c0e2803b002e005400c81f901e200f41aa8e47151a069c93782151ed204842799260a4df00d409581e7038a005c00a801903f203c401d803d06aa391c936c1a7023d391e0d3812b0f0a14cc2a985570ab215340938931177630246038c0d0b2e1cc49368bcb06f6391a936c21524d7104c7b45263838a498a934c5ed154d499e5548657154d498e0d3917f151a498c08f526584963dd2931cf7305d23d927b9cda11ee6367c1f882451ec9497e15d8389042a36646cb83f0a4bb0854136517f834e04ac3c2917f0a66154c2ab85590a9a2f2c6048c07181a0dec2cb87311c8f06dc3d087a30ea61d54425883109f613725f3c37717cd39167228e4707e1496e0ff87850b8e0fc2884c21504dd433e0db82e30f4621ec3f145d38c9617620f3c171016207ec86781e686ab07140b8812b007200ec07781f90162005400b835506460f541ee924306be49641b89187151a0cfc19c8a9317ce2a521aac3550252069c0e28171025600f401c803b01ce02c400c8017006a497c1e983d90ba6433c5468a990242047c330854f24c20bbc057840f09ea092c3279108a19f05c492d45d38ba6069c3c285530aae07a40938bbb0826433c057925d014d433e10a92610c8e433a92fc1a702e204ac921925f151a2a64090811f0cc2153c93080af081e13d4326864f099617b418d91b115422a9c33d8a94a4c308541c482eea4bf174c0d3878522fe154c2ab80af014e104c92ec07509010d560d381c502e204ac01c803b01de07e40588015002e0d541ea83dd24860d7c92c9187248f2a3491cc33f023d461e1b8832306820d1419d8bb5176e2f9e164839924720b7a1aac355034e0714095803d007200ec07380b10032005c01a9247015e029c007801100ea49741e98be70242047c17784f321512f9e1ec83d707a6069c0b8812b0f0a154c2ab81e9024e2eec8c3825f02ee2f9a92ec1a702e2490c92e81712486069c3c285530aae049c8c3817724aa0e045f7524782e202c4923925187a60f5c1375247a48645fc08f8a8d07120aec137517f83fe1e142e385530aae049c5dd910587120aec1f843558252069c01e80390076006401a835524a2069c07380a700ea004405781a7038a05c409580b123d245fc0bb910524b6461c0908a99081e43d41258a8ca30f046c3c2854d09a2155c2c08c0aa20b05c4921924723d205c488281211532103c12590f4a20b0ba40ff8785220a171c8c3524383f6079a8bfc12b23d20ba40e281710162495492d9247025647a4125925e97cf0f5c095811b0f0a153426885570b02104c6048bef180e302c1b383ad097e490c5f3917f0602469a92fd10524bb04848f58a98a20b046c3c2854d09a2155c2c084131812301c60584bf2209496e1ec80b103d149561af925503ce2a5c7c98beea4b32ee41a28a96a4af1e9c1e887590ff149560fd81ff152d0d560d3835524a3080c172811f068a08721aac1a7006a02c401d8039007a)) (q (ReplayFast.packedGroup 6 0x154c2e381ff03d204a401e803b01ce02c400c8015002e48440939105196a301415a8bd924de06741a582cd24870fd41fb84a2859b006400a8017059a49aa7bac45909090b3616a8019002a001412284131f220b347ba4c058f0a154c093855724b60e041748c04a4231e142ab85530b8e07fc07380b124aa049c9088bd8993304ac3c2854d0aae039c0588c9924ae0ecc921926f0339490e3c2854d0aae154c827927d0022490c5c8527d8f0a155c2a99273a3d22e4410a80a6a4af1e142a6855724aa495c937c01100f6332292bc7850aa6049c0cf819d0dba0e041b052558f0a15342ab85530b8e07fc09391051722029c008924380ea332621584a2993304ac3c285570aa6171c0ff80e717b20ad41de925b1992049c882838105d232d4602c19d1ed200442094bd9980a02dc05a8bd8980b30140598c98a09f41241f9904ea42344145c882b5014e00449084cc982561e142ab85530b8e07fc09391051722029c0088cc8a4231e142ab855324b60ba4827c41320913326209906097233d8c573c3f3082507a609580b103f62e440f443578e26099693e83d083d309940fd812b007200ec058835715ce235446b81e91797062c0094ae786ae33241eb81fb025602c401a917f15ce07a40c58bca9ee722743ae885f0c792f2e67a84a307ee004a1aad08506aa413a573c03904ca33241dd83b717960efc573803d1ee60d5c1ed81fb025602c400a81e90b9615242aa8c0f0d2e06e47c6517f8406081412f4c6b823a06e47ce87eb87e610521abccc9077e0edc1d883db07a60e5c13281fb025200f401c80ef03f20054635917f05eb2a0458b8b0315e21cb41b881af0f3e1e843ae87530fd61fcc1e8832905ea2c4c1ab86bb0d7e2c543328704a2ff172c7bbc54f0241348e3228692977f2efc58b4d1d8876128a67ac3f5002533be25184a7199b17ec3184cc983f604ac05881ee9973235446b8012996b01cc0534c6f8c961a42597c72d0e622cba636c75b10a931ae132811e98c7092c1484bbf8e5a2e4a5d8c22f062d2e4e5788aeb177a2c0a132c1fb025204ac01e803b01de03c40fc80b10032005400b803504ca2e461ea81ee971b08cc1484781a4221e025b8c6a7121f1d5443c47cd83620f2e2e287a11126212a132c1fb02561e1429985530aae15642a681e903de0e5c1d883b707760efc132818f022e1f343e783cb0e5a1cc469143cb921e162c1e58cb705be332a487ccb905be33323e7cd1d196a332439882de8f9b33d43988cef19e233cc3cbc58b079509961cb82651882313c61e8b5706e21cc419483c9a4ae06ba132c127072e0f244878b7117262e345c88b790cf61cb41948797042a2d6c1b783d104ca1fcc44987c88f2f104c34b90cc87930f5c1e481af0f421e8c3d287530eaa1d5c42588310f9a1d0410a87970b2e13741328c6d18de1cc427d479784ca31aa3a0c25f046b081411a43c987a60f241b8837b19de33c467a8c630b2e085c10a865105dd0f2e2cf928c825307e407880ef007600e40e28129079602c4095817107aa490c3e78a8d068e2a9c00080050006005c19f8a9306722a543988bbd03061e5c3a08781027e14dc1f483dd06462ec418286510cae49ba5dec39905bd2ec60fc80f101de00ec01c81c502520f2c058812b02e20f5492187cf151a0cfc5498a7907ce0f741ba9287151d1f3e1ee832302e2006400b8005000600041a0834506760d245998bb7176a2f0c08c8bbf0cb214f4182837506da2ec40c192910f2e2ef43a085930f02085c09f43058e620b8c3f087530fe621dc1e883050d490f2e939925507a6071401c8035002e005400c81f901e203bc01d803d02e204a42c3917f14f207f454c8a8d023a2a7c9498a8f24fe2a6c3e783cb03811f3e3e78f768797039c93f8035002e005400c8039007a07e407880ef007605c40e281290b0e45fc53c8a8d24aa0f4c9399293015601d408e8a9f1536164c5478005000600041e5836f06fa2a5c0c18aa907661e5c55587410f0204fc2d4928d15461b642c2527f838a00e401a8017002a00640fc80f101de00ec01e81710252161c8bf8a7924aa0f4c0fe88d111a649fa949c11d038a23444698171042a4a4420a92851ed14a460fe80a503814a3e2a485caa51b14d425f85c509ba4a2e4259289912620ba428c75910a21712941c3af25062a5a943c8d111a60704942c09900254a0e1cb83b5077a2a5455592818e5a0b7a873d0d70a0a439a92ac1c5007200d400b8015003207e407880ef007600f40b881290b0e45fc53c9273071607f454688d111a602c408e8a9f24f22a3c3e583f105862a9492a87cf153649fe93f81c08f9f164c30487cea4ff026c0095255806a00e401e812b00762a3453c838b002e005400c88d3023a49e4547817106de49523e5c7370e721cec5548aa7154a16541be86550a7a181c2708267106221ec3e5527987160aec92f8215014a105471d481f8b32183c3e7c26708fa1f3c429881ea4e707e40778039038a04a401a8017002a0064078803b007a05c42c3917f152649cc53c8a9903fa49e293ec7f124f7227c44e52798b9649de2a78124a4eb11642c05273802e001400180010e561cd439b873915562aa455383790cae0cbc17187e10ea61fcc1e8839f074a060c09e879724db221c3c052658e561cd439b873915562aa455383a9248f) (ReplayFast.packedGroup 6 0x1f3a315c4230a5614bc253864d0c56176240fc0b303fa04ac0fc80b11c3a236c569881f0a66171c2a485550a9e2b7c5718add0e620cbc32c8797042e2b842c98ad9113b116464c84830136386a40fc0b3039e07e42f68ae30e620cbc16f873715ca1db61bc91868e8b0f445b887f486af0cbc39883568b67108c16f84a3094e1cd439d8ccc879300d400b8015003203c4077803b007200f40f4824503ce07e40588a93079209e415a92830f9e2a54934824503fa07a401c80ef03f2005c002800300021cc41978bbd0b662a5c06383850eda0fc43a287370f062aa409f83790cae14dc18247cf856a1f3611782908b670cbc39881fd177a2a5c1c283f10e6a1cdc39d8aab15522a941d2867906f2185413285b2879304ac0fc923f24ee0f222c3d29115350d5e1b686c306ad0f2654981fd24ca172a16fc1fd0b95079e09581f90f0a3e4c08b81190a6615642a681e70166073c1e482b50f9e1f342c382df064a0cbc66747cd876a2ec216fc5870f9a0b7c3988d1f0276333a3e7c385075e496a16fc2df0f9e0db466786590a111f36660813b19e1161e657813b196d0f260fc8bd9193632744bd8c8b194219641978731042e1e5c2c98c9f192e116417a81b90826120a17ad04f0b01079e09587850a9a156408c81171f26069c6048c070b0e2f84606865903760cbc39881e70f2e496c6058397032a2fbc1b68508848b07a4094803d007200ec07781f9002a091419182f507922adc5dd8b5706820d240e78c3b0f9a313a1e4c323067e0d141a38aeb15322a0440f8b1285eb09141f283d5064607a40948039007603bc0fc80b1002a0bd444e8a8d11aa29ec05981cf155e2ad41e4837715620cdc5c64ab58e621ccc56285e71585227619180b106820cec1a4889d155a0f941ea8b8c955b0f941ea91d295230f741ea835e913b07e444e80b3039e30d45a987cd187122765998bb517862edc5d983770e620e841e4481f839e1f361bb873107911a8605b80b515210bd61228345247109160f48129025600f401c803b01e207e400a8035048a0bd455b8bbb16ae1e140e885330aa615646248c4f0b2e1cc43e642f5848a07a4094812b007200ec07780f103f2039c0588019002a005c01a8f93151a02cc0e781d1016a2abc17a8aba89f70ebc1f844278c8e176217ac12b1f2629ec46a8a8d05ea109c08f8121197201ec8248ab90d423da417484fb04351a86090811f14f613cc35083e107c63e62350c8d509f62ab410d837b103e36643848ac689f70acc139442791aa36446ca8f5b1ec6364c10e821b19ae0ba41598ac107e23d842c883bd075e0ed40d88ac9156a2acc3cf86c306021d7444e871285eb04ac7c988d509f6109c03982f5024113ee1ec83db076a2acc09d928f157d109e0958f9314f6047c5658ab506e206bc3d087530fe6212c0958f9314f6235408f8acb156a0dc409082f500ea318c1598427013a13ec2798ab90e561ce4716859b07a22b1435085c498c747ac05744fb80ea0acc2138389013a0fc42748ab9094638946ae859b084613ec55f4acb87020d7a17ac54f19ea02a4166c40f089909160f48129007a00e407781f90162005400b82cd048a318c54c80b3039e074405a8ad716162a0447588ed023e3e6c56583d307b60ef41d783b505e92b2e664925f15953e6e03980129a3b200420f4c63859a048468e8c629c3b387456d4f998702068466bc3f31932172c22c854f0829318e66b8245059a07a401e803901ce006400a8017006a04847cc8f9b0242153c0588c631b32365c2e54c63856a318a602c3f3056a30127cdc0e702423e6409580b11c3a2b6c7cd819d00f64414129907ea20b36646cb9210a0ff0ba483f4f9b81ce04847cc80b11f3601ec88283eb07da094c908cc991ed144161c0907f894610f46d3cda71b520fc2824c40f09053e6e2a78f9b07d60fb42e54f9b8702153c8bf8cf5089a13cc40e82ee9f3301cc65a80a9057608541c4840f1c753d761ed83d908b2172c22084a29c3b02dc05a923e9c3733d4707c45909452efe1de83af076a2efa56dca9d01662b6a706c7f307a1109e70e90491ec6386c2134245859a07a4094803d007203bc0fc8015002e09141cb83d307b6383454c80b315ae0ef41d783b505ea2efa706c2cd048a048468ec54f07b60f642e54cd7859a047a665c5cd0d212e4609d8af4848b0b340f48129007a00e407781f90162005400b824515322a0405981cf03a202d456b8b0b023e332456582151c1e2e42664c2b506f606bc3cf87a10eba1d4c44e87f305220a5c11786130c5a2bc458b872d0ae60be41e84245859a07a409480390032005400b8245023d326668e85ca848b04ac0738121193236446ca8f5b05d20fc47b082b5048a3d7418b82fd15ab2a540598ad4993332646648e0e99332e4464c80ae9993387410a840f015d326620790491c360ba412983f0972308547069104884f09ac1f842cd83d204a4095803d0162006400a8017006a1e142a985570ab2153464c82cd07ae2e44213924324de30168bf8012884f2f641d783b5033a1a5c008807300f6109c2098f911f3a3e6c7cc83010a16123466b4b918162332c0088b9100ea104c839904f21063324602504f899e134432785849997413c09580e724e530165ec8427076a41fc34b8505210a0c0466542cd806a04ac3c2854d0aae))) (q (q (ReplayFast.packedGroup 6 0x28c08447cf8caa14f42ca86a909be4a2443b47cd8c9248123e5c7e310f622523cac75b0f291efe10a85f08f6b16740db479780da114a3afc11524311a8603b81a48c57131c2d9c00d1052216c3a345878e761ce439a8ccb0c5d13ee026842d8f6a0f26441875e86ab1efc915841e868f148c0f3430580ee004a143c7390e6e0bb433642478e6a172a122c1930381085e29b873106520e8433d874483d3243c3fa41e787ea10b20e8c73519dd04a61ed81ec807b00f401c803b01de03c40fc80b10032005c0f4824503fa04a419183e903a2091c5468ab711aa02d455d8ab503ce2af416f85330a92155455f8ac502761e5c5598ac1066e2ac432c82170b26227455c424783a207e4058833f06720d1c1438aad079202d412388ed16261cc41aa8b92848f2ab41a38339067e0fa4191812b03ce161c27d85b315ca2be45778b290a7a1964182837515a20d1c594833915f223e41f283dd07aa0a4414b82470c5a09b434b8b2b014a19e420a90cc8b67152431544fb955a0d1c19c833f07ca0f741ea832311e62bb457a8b1f163614f432c830506ea13ec567458783fa13dc09d8ae515ea2ba457e853d0cb2085c398859315a6227457943c9868e0ce419f81f915262a545538731177a0f2492c44fb8522091c942826c8793234c0588aad06ab2a44145c19100250a1e19c81d101621a8456a8adb050e02cc09d8ad715be15242d9428783a20ce456a8347067e0fa41ee832303f22a645498aa70e622ef492c81e7153e14f432c830506ea2a3c16f854915421e5c10b8aa30b2606542c341e787d20a2a0e8c3e907ca0f7419181f901620d041a2833b0692079c55681d1187630f46278731177a310408c8c490a7a19641828375050e30ca0e8c3e903a10a1e54881b924c5079e0e88bbb016630da0e8c55705bd04a612281e9025600f401c803b01de03c40fc80e70162006400b803502520a1c5468ab70166073c0e880b5155e2aec0f383550e561cdc39c9253158a04743e78abc86ab0e2c46b88d503fa2ad408e8abd05be152455f813b0f2e2acc56083b507e20acc3e581fd05ea070423284590155079e0958ab103ce1cac39b873924a6491c56241e795622adc0fe812b156a0d5455e82df0a6615242aa8abf158a04ec3cb832f0cb22acc5608217076a16542c98ac703ce2ae21aacab70517153c16f428783fa04ac0fc80b10f0a3e4c08b81190a66171c2ac854d177630ec6248c4f189602cc05a86590e620cbc09d8797186e311c10b8c3d189a16542c983b518a231140f3c39308b20fc42528287062d04a612281fd03d204a401e8039007603bc07881f90162006400a8017006a079c1aa88ed153223ac05981cf03a202d456b8b0b056a0f241c584fb07e20b7c1de83af076a14cc58b8b0315e204ec58785470a962c34589867915362c4414587cb8326004a145c547082641cc84282fd0a36415414584a689f71cac39b8739162a2c4c08e87cf16190f2615a81fd15d62efc1e483f10e561cdc39c8b15248e2c4a1e4cbbf056a0e141c98b150e5e1f345c94355806a005c00a801901e203bc01d8039007a07a412281e703fa04a409581f901620f241c584fb039e074405a83550a66171c2a485550a9e1f2c15a88e107e20ef41d783b50d2e2b9447288f915f22cac5838c0f15362c9c7ae88dc91cb0ef41da8697165e0e2c09d8ad311ca2c0457e8f5d0cee23766358aa48f9702cc09581f91c3a237446d8adf15c62b7439887970f962b821aac0b503a204ac0fc80b115960ad48bf82df0e561cdc39c811d06aa18ac58f8b2116361f3e29e8aaa86ab1f3c39c87350d2e0d5457c8b2b181e2b221aac7390e6a04ec5808afd0cee2b0c1aa4ae595ee04ec5924ad98b8a2dc44264ad382762bdc3cb8afa95970744059812b03f202c470e85b315be047456e853505be1cac39b873915ca2b8c555c6550b2a1db62e2928b09c113ee1c581fd03f202c4469876d056a1f3c54a84fb0b8e15242aa854f07e22a845538a9f077a1cc433d87970d2e2a8c5528193180a06e47ce4aa583fa070417a908500ea301227dc7cf152a23445528a9d0c562a842f68aa70cf613ec16f4aa58f9e2a5416f872b0e6a1ce439d8aab154e2a942d683a50cf218547b9857295371cb42c586c3103f171440f871286ab0e2c0fe8355038125ee2e28573103f49ec424476d91a2234c0fc8e1d0eda15242aa854f15422a9c54f87310f2e2a8c3e5c0130326119417a476d91a6047454f82df07b61f2c93c8a8e89f71cd434b8ac8879300d400b8015003203c4077803b007200f40f4824503ce04a40fc80b10792073c05a881f0eda14cc2e385490aaa153c4bd88e10f9e0ad40fe8a9b15f22ca459283250e6219645de8305160e0dac27d4a9b856a07f409d8afd15ee1cc41978a9b0cb21e5c1f8821715f6164c7ae8af291c32c743e78b908edb0ad48bf812b11c21db42f6862b0f9e2b2a315c4230c560fe42954acb83fa2b2c57c8b290e622ef45838385075e0fc439a8697165619e45644acb82762bf416f873516021a5c33b8ac99c622b0e0dc8db895370cbc398836b07260f4457f87f30cae29ee3a987e105c51db615a81fd0f9e2bd41928a7b0bda2c7c3988bbd160a0e141f887370eda2c8253dc3bd075e2c8c9408b0491c30ad48bf812b11c22bb4315897b95de04ec57487cf876a) (ReplayFast.packedGroup 6 0x1ce42f747e1839e1cec39c873707da0fa41ed83f50be245fc55d87e114e219b43228ebd15722a3418c88ed1ca12ae675c8a7b91061f22538c73b0e7217c41f483ed0fc23ae41f183db05da177c71d47c98e761cdc39a87c914f6355a3f0c1cf0e721cdc55c866d154a0bb444187e1156e0fb41f182770f9229c255cc6450bba2ae255dc1cf1d4e3a7423c84711b4a23847504ab994ce092c55bc5e51c85299e7538eef07d20f6c533421d8406087255acebd08e23b6a558c7390e6e046408b8672955f2a9c3028d55155719ec6a54aa78e721cdc39a8d590cf63532552c7390e6e2a7e3368a9b823a19aa54cc5c50d52243c4264a7b8c123222538c7370e6a1cec6ab83ef07da0f8c084827714ee322404386091b651f2639d87350f9127ae757920b1cb9218e39d87390bed1f26302860f190d105639d87390b8e11342f742ab89e610520e7c73b0e6a34d439b8d3b0c02073c721873513d61f2420a82aa8f93073c72182ab039e1ce439a8d390e6e34ec3da8cbb0cae13cc77647b587d20f8c938477d8892104231fc73b0e72093c2f843038eb61df2155c5e51d71099e1f681cf0e6a1cdc69d873b1a6a0f8c13b8c7b0c0e3a1a0e7ca9110c601fc10387350e7234e439b8d3b0e7634d439581cf1a36150425b826718f6085465d865706f20cbc3548a7b10ed099e155860706fa099c31f83030f91073e431807f040e1cd439b8d3b0e7634d43da803500aa29c40fc82b1097603e43ba87530f92073c65d821518f6181c1be8266839f1cd43da80571632015453887391a721cdc69d8657039d1ed643187350e7234e439b8d3b0f6a195c32a8cbb1a5a085408e87e187de0fb405780ad00e2041a3dac86300fe081c39c87351a721cdc69d83ef07da1ed4538810700e21f845ce80ad0b3a0dfc10a8cbb065e2a560fa90ce8fc3218c39a89e90e6e34ec39d8d35013e31ec303923d1dd91ed639a87371a761cec69a87b5042a31ec30382ed1dd91ed639d87351a6a12ec15881f910c601fc10387391a721cdc69d872b19760de419781cf16320b8c3f087e30ea61d543ba87f30f4603d41e88a950f6a2e7254ac0b10e721cdc39a83ef037204640948673182e072c7164a8f8e5621dc35441cf8e721cd469c8545065e1cdc69d83790e7634d425d82b103f2218c03f82070e560fbc1ed82e30fc21d4c3ba878d0fe603d40ae83d1016204ac0e781ef182d26e61f783ed00aa0422431c7390e6a34e439b8d3b0e7634d44dc8cbb151e2a4410a886318f62e743038eed023a19546964a918e761ce42f84a8f8e6a26e41768cba90c71cd44dc8cbb0e6e34ec39d8d3507de0fb410a825918f604244318a70951b1cec39c824b0be126e639c87351a721cdc69d873b07d20f6c16a865713723bb43368ea70c8a17c4777824b14cf23e472b49b98e6a1cdc69d873b0c0234d247cc31911db0bfc23e48e58f42224c3c648dd8eae2192441c3ed07c609ba431c1a704c2181c04180af1b65203639d87390be2015c2f7463b90fa219c406447d8e761ce42f7863b006a23741fd87350e76339c4418cd509661cdc67686050b3226dc4dc872b07de0fb4431807f08fa206c3a988610c7e0ac453391e5020d218e39a888319aa18ec01a83ef07da218a46ec7351106335431d803507de0fb446e88638212218c53348dd8c7600d42e3844d11ba1cd439d8ce70e6e33b44418cd50c0a18ec01a83ef07da01cc03881291c52041c6f08bed14ce071405a8e0319b2108c0ab48839106239477688f9081e23b424348f98e6a1ce439b85c70ce619ac32286491dde3b7c47c8eb9087a3b1c294850319c123e62f282ed1c8523b6207848100ea2372472c7350e7233ac39b8ced136e26e432a8cdb081e2392441c735136e26e444188e58902121c470c0750025237639a89b71372004a441c7350e6e33b4441873919d61cac1fd840f19b6195429e85950d5221dc3a9882f09c1218e39a873b19ce1cdc676860507da0f8c6d9808704e63182414c07b002518ee39a873b19ce1cdc676863b0c0e18146308cd5110620a4470848700fe028c0528a6716ee07e4158859d06fe218c3ba87530f4206da441c7350e76339c39b8ced0c0a33543038c610e7233ac4db89b907da0f8c199832f187e32c410a827710f3027400948298e6a1ce46758cdb0a7a1cdc67686550e76339c31d860519aa181c630872b07da0f8c35488790eaa1ddc44188291b02299c158867310c61efc13b48838e6a1ce46758cdb0a7a1cdc67686550e561aa443c87550eee1cec673863b0c0a33543038c6111da218c224848690c701fc0518a6703f2237231dc7350e7233ac39d8ce70e6e33b43958d7d08861124476863b10c61d5443c88e51106336c32a88f38a7a1aa2441c7350e7233ac6be88e50886112439d8ce711da18ec43187550f863ae444185451602015c61f85e5048523961998335187e015c58048839afa110c22487350e76339c476863b10c61d5443c878f1abe1ce4675873719da1cac35486a70cae2394658815f110518ee39a873b19ce1cac31f863b096612b425d861319aa3364533848701f6129a476c2af056230fc02a8a6691cb04ac33a87350b8e110c763852f0a163382470c7350e76339c39b8ced081e335430284491af9237625d80f891af0ac425d863e913b224c448488382362c02414c3ef07da)) (q (ReplayFast.packedGroup 6 0x1ce439d8d5501de352c29b884b0f561cdc6ab859d03ea074c39581d7078a0ca423e814702c630bc2d585c503ba03c40768d6483af21dc39a873b0e7235540778d4b0a6e23cc42587f30f561cdc6ab837f0b3a07d40e9872b07c60f6c1e88adf02c61a9433d847d028e30bc2d5839d0b8a344c1af817115a2075c0788d6491e70f3439a87390e7635543958adf0d5103be39a873b01d632f443b87391aaa1cac0a5847d06522b7c08d88f31a8d03ae3f987ab0f1a1cdc39a873b1aae0dfc0fa81d30e72355439583ef07da195c19787b5165a2a3c2da85370a7a15046a58d471a422b4c0a4814b185e11f41d183d103ba02c40828a7501d603ba569c1d30e761cd450c8a1b1c0e19842798ad3002503ae39d87350b8e0fa41e382ad01d6314c0ee8057185e05243c240ef8e6a1cec39c8d55151e150469085371a9616d43c687b5165a0cbc3f987ab0e6e355c1bf81f503a61cac6c78149029630bc23e83a307a2077415680ef18a6015c6b24a8f8e6a1cec39c8d55065e1cdc6ab8657151d2b4642587ab0e6e1cd439d8d570b3a07d40e987391aaa1cac1f783ed0cf611f40a38c2f0b5617140eb80b101da041453a47b5865e07d42a2815c83a71cdc39a873b1aae1ce46aa807f03a62cb40fb8545066a1ed45688aea8f6b1cdc39a873b1aae1ce46aa87b5197a195c5778c2f03a62cb419a854500fe1cac1f483db025604c423e831b0cea1a9443b87530f422b545688bac95ab07dc2ce8ac295a31cd439d8a191436004c39b87350e76355c39c8d550f6a32f432b80990136321c0e7866115a91f1643387c48fc307dc3f047b587d21ed457183e3151a0bba3dac7350e762bbc61787391aaa074c59683350a8a07dc39b8d570e560fa41ed865105da198457a87b515ee04c423e831b0cea191435288770ea62a945d6859d15a12bde6f885e51bfd1ed639a873b15de30bc0e98b2d0e721cdc1f483db0f6a2bc43358645063611f40988aaa95eb198439a87390e7635540e98b2d066a15140fb8a190e6e355c50d812b02ba004c3c6809b0ea62eb4090859d09e62b42579c7390e6a348a555c7350e721cec6aa85c71c1214b45554af18e721cdc27386490cd51fd61e8815f0fea1e3e43d878e95df2b14576c7350e76286450d801295d72eb42ce8ac311ca0572574c7f507a12b161f7807115892b8e39a873b14362864009873b0e6a0fbc1f683db00e201cc5718291025232ac61780b314ea025c04a8ae5839e1f247434ae38e6e1cd439d8d5707c60f6c038807300ea37143ed83650b0a37bc68986c11aa107a60f483d083a31cec39a81d10c692b860fb816101f22b763c7887b0eed2b6e6a3811d19792ac62b88d50906b1d6441a41d380fe074c095873b0e6a286439b8d5714361ce46aa83ef002601c40398075156204a45d68c2f03ea167456187a30eaa20c456f8adb15ba11f4330814b0902352c1fd84f30a6e13846a34adf8e6e1cd439d8d570e72355432a86571a8e046c65e4adb8e6e1cd439d8d5706fe16740fa872b07462b6c0da879f0f4e1d743ac87a91132076437d85a50d7616146a84adb8e6a1cec1f183db15b51f9644f87e495bb1cd439d83ef025230bc1f183db1c5a2b6e0b9835f1a25074e1f683e907c60f6c0e9925a95631cdc39a873b1aae1ce45588d5483a71cec39a8a191436074c0094ad78b061aec37d41d387de1cdc39a873b1aae1ce46aa83db00e207bc61781d3175a2ac608c8ab1013602646a381cf190e195456ac60f1dd9074e0f9807300fe1cdc39a873b1aae1ce46aa872b07c616741bf8ac30f421d4c3f98ad5190e074c6298333054e0f441d1839d08fa491468941d38e6a1ce439d8d5500ae01446908a750552074a56ac7370e6a1cec6ab859d03e601fc56187a10ea61dd4038803507da0f8c1ed8095013a29d40e784b501f20a8c1568cab18a60a44124826e83a71cec39a87371aae167425c872b0a8207d442585c50b56352c3f9877506fe171c1f480f901ea00d402181d3165a0f443c28329029611f21e5c3cb03692b4e39d873507de0fb41f1848308c201e403d845d1aa204140e081291a7e29d45d68c2f016a05d46e04ad18f422b0c03f8486959f0cd43528161159721fc564c8530f252b1e03c801295870dfc0db4a7b8f1e21ec42647578eae1de2506c89f0f511f860b088e5036d198633087370e7219cc17682ab156e1cdc33087390ce60bb453d81ce8cc3073c39d87370e6a171c26b84eb0cc20fd450d8a230c0a3b1c76f8ea7155e14a477785031419198615587e10c7e198255ec24904392abe08a87390e6e1cd432286910d2619b427b82f105aa1f2e2619217059d0b863e582e08cc32af427582ab0fc2073c1f783e3158211f456185d50c8a198453387c9155e058c0a7811f002602640c581c0955f171c2968aaf13d52b0e55e8ac1050e2b0c39c87350d252b0e56181ce958b01cc0944ac394f6299a560c7390e6a0fa41ed8317063219142938690957b13ac15587e1039e1cec39c87370e6a18fc55e86450d2619b42f882f105aa0bb411b88830f92395c7638edf1d4e00cc1158115157f1eec90182ce957b0aac3f0863f09d6073c2e383e907b614a418c847d157627ac5578a669577058c0aa4ab984b20872557c73b0e721cd45574ab7956e3ae2538c09500250aae1f982aa8fc31f8420a48ed8e76) (q (ReplayFast.packedGroup 6 0x3502094c1290eb201d433088f38e761ce42f7843d09011d6667a80eb0e6e1cd41028a2112e22b043038758908303ac39b87350e5605c403981b90026288448f897103ea181c420412987ea1ce439b81290cc2121c279866b0baa004a472c52302a111e623c81ce8f671cdc39a8aa70f66353244ac645155e135c33548918406004a431c1f7066a15140ae8acb0d5121062ce837f0dfe06cc418c8990fc7214c3d347c98c8a17623d9c1351c111d763ae8bab171605fc5a8475d8eba30040ba8d0e8eb70fd42ec4755881e121a3a9ce171d360d4c73441d38eb61eca094c12900f2074a094c3e307de1d4c0e083ed07b604143aa81d30bee118422e8463243a0a5c74383e307de070407587370e6a04a45d7860716c504a61f7812907da041407587370e6a1f243038a77195a350404180b71b191f26075873518fe317c5e98c850c3205d471545f7839e1f242fb475d82ee05cc616475995e6299a3aac3e307da09ca3a9c07b03a517de39a83ed07c636cc13985f71486022452f45f7810a021c5b141d787ea10f420941d3890a1982077c43f00b503ae1f181d307de1cd439d80eb175a03bc33081c11432286c009807b090903be1f181d307de1cd439d80eb175a03bc0e08a191436004c2fb8eec81e313cc24340ef8e6a1cec0758bad0e6e355c39c8d550caa195c56d40eb83a61cdc39a873b1aae1ce46aa83ef07da0fa41f183db01d604ac078810924b629d459680ef039e02146b2804118a619846da8657197a075c23cc7c91b65075e1f683e324b903be0e980ef090903c639a873b006a11e46a380f1165a1cdc6ab859d06fe075c39c8d550a8a1d7236fce2308ea365225ac1f50ea503c60eb80ef0e6e1cd439d8d5706fe16740fa81d30e72355439583ed07c62b7c08d8cbd03661e8c3d387550eb21f8c44c80f10dfe081c13b84b483af03bc075812b03a61cec39a83ef07b605c40f58c2f02e605d46898d510b0a160437086df03ae2cb456f920509d236d475d8ed7090611cc0e7447981de03ac09587370e6a1cec6ab837f0b3a1ce46aa872b07de0f6c32a853d08f205c40f58c2f02ea35442c285810d7612f437d88950eaa218a23cc7350e721cec6aa853d0e6e355c32a80ef06fe16740fa81d30e5606cc3d187a70eaa1d64418889909c21bfc1fd8483039e198423c8db48fe714f43aec1f5066a1d4e0b088e503651a3605a8de081df03bc03d8aec84cf0f8c1ed836081df113c39d873501de354439a873b07b603ac09583ef03d630bc2d281750e6e355c1bf859d03ea0f8c0d9879f0eba21042ba86bb0d820d8c68940ef8e6e1cd439d8d5706fe16740fa81d304ce1a345968adf036638b43d386610eb2226407784868d1b099c39a873b07b603ac09583ef03d630bc39b8d570e7235542e381330262352c23e87f30ea6351c26485830a5a17f434686e48ea70cd42a2837f0b3a07d439583e907b619540d987a10ea60c6a3f9c0eb0e6a1cec1ed812b07de07ac6178131026604b439c8d550a8a099c2ae87371aae0dfc2ce81f506961fcc0eb8d470caa06cc3d18e190eaa4864431c83109bd099e39a873b07b603ac09583ef03d630bc1f181c902e6344c4318d4704ce1aec1b248638e6a1cec1ed80eb02560fbc0f58c2f02e6344c3f981d7165a071456f8aed00f211843308de683af1cd439d83db01d604ac1f781eb185e286450d85c7026604c46a5847d0992075c29647538ea619d443b86a484cf1cdc39a873b1aae0dfc2ce81f503a61ce46aa872b07de0fb432a853d0df6224444a88990ea61d543ac878d109620c43d385c509c22b0c23b826708b234fc25784ab14ea348408489b900a600d46298b2d06660582417c3e307da09b457247f387c60f6c2fe836483af1a342ec40ef86fe1674395865115e22b5a075c0eb0ea61e840eb8e870e6a1cec0e983e307da03bc13b8c8704c638e2077c0ef01d61d4c41787370e6a1cec6ab859d03a61ce46aa87f3090e0fec2078d470caa49823f9c1cf0fe603ac3a987a103ad1fce0e9873b0e6a0fb41f1808904e6321a2fbc3ed07c601ec13984b5890a1f240e740ef81de096443140f18cae0cbc17140ef81d61d4c3d087370e6a1cec6ab859d03ea074c39c8d5507de0fb40848a75096a195c65e8ac30106321c10a88630e6a1cec075875301de03c46a344b58e761cd4075875301de351c44887a10e6e355c1bf859d0e561bec35d87350e760fb41f781d3021229d439b8d5706fe16740fa8ac3036602140b88267090e13cc27485831dca15bc6a840ef8e6a1cec1f683ef03a6042453a882f0f421cdc6ab859d03ea1ce46aa86550a7a2b0c270808507f603ba0ebc7350e761cdc6ab837f036f167407640f1951a1cd439d83ed07de074c0848a7501d61d4c40d87a10e6e355c1bf859d03ea03c41fd840f039e021425a81b51b3611ec0b887db089e36ec2c28ab081e31cd439d83ed07de074c0848a7501d61d4c3d087371aae0dfc2ce80ed010a03be243826681db07d40db40eb8e6a1cec0fa87391aaa1e340758b2d0a8a0cd40ae40eb8e6a1cec0758cbd10ee1ce46aa873707d20f6c0768adf0236381c6a3853d01de0ca423e831b0c8a19aa077c3e915be381c1ed87350e721cec6aa872b0d4a19d418d847d0f9a2aaa076c1d30e6a1ce439d83ef07da03b453a810900a2014c2fb40ed8e6a) (ReplayFast.packedGroup 6 0xd923d4ca770f523b22548c73b0e6e32943038ca6951f393413f8e8c94f73a042818e7494ef123c2488ec294eb140c77547a9891a3b4a23ec7a90f4e1cdc23e87a90d7e3392539c033245e4752535d1ff08ad298e0298a5f8c0203aa521c06f0ae2115a4f5c22d0e9700343a587bc906f00cc41b48ed91da37cc4f583011c9d18463668611098d288e0ef815694371dec39d873519fe185c68149b9884220060068801110e1cfa47cc8871a3923b64f582ff060e37f2432ce9707da0f6c1f483e3249623e4927485983be0392420c88710b120de916822c9067395417f8ea4905f3bdc7748af11d791f8627b84208f67395c77782ff1d4d1ea639b847d19861af466247a78d861b0402947a58e6e073c67d86bd19ed1e8662d861518b11e4e63386bf19051dee30d861901d51de65318a6d017e29323bac0b5016e2f723acc73b0e6a308460e861717b51c166988d2f0c0e31ca37fc1cf0e761cdc692861518e2181c6934697958a1cec39b8ca5183a34f40598a73012e0254692860f18f91a3668c8c690c0e345a339cbd914d519760fa833102c118f602182a901062b822fbc65d0bb116fe15e81048a1f0b1408344dd87261c1a259c7330c7911e6334870487df1cdc1a186650d710d561bf86fc863f28343c542cd8a7204cc0ae41d18e5e165432d86fe836319241fc84eb09a505be19a85450253171453d815c80a705bc0298071025105be0b7848700a61cdc39a8a2114460fbc1f683e31a7609cc644847901122ebc18281c082df1cd439b8053025201dc1f183ef00e207041f68a2300f205bc08483ed07c609cc24285f682df1124242841082531cdc39a8a211446004a078c3550455014e6e580530e6e1cd45108a230e720fbc2e383ed07d20f6c4768443020e29dc078816f025207b40a4814719da1a5c5538d8501d23e6c6dc41298252014c476844307d20fb433987370e6a30c4476805307da0fbc221810714ee02d46a0842307d2171c078816f02ae02cc656822f152103c602988ed087a04a407885c707d20f8c0d884f505de04920d8c7370e6a1ce46ac8b310a8a0cd402988ed088603ac1f683ef020e29dc25d82b103f2105c39583db097a06c40958523068e05746a681510f161e4c0f6889f10a620dc434850f0c7a167c3098d530af212920d8c7350e6e0fb41f7805311da110c0838a7707d20f6c0f78c31016602d46568d41084635340d881330f6635a46768041063e08bc62a412991da014c078843d0252379c2f08dd08253014c21e8a8d0e6e1cd45118a21002607441f683ef0252041c53b83db01d20b34562877518610b360788da90bc236d20e8c12900a6074414cc43d11d907460788d810bc235d20d8c64d036106be19982428253014c22188ec80a71cec39c8053025217ba029c3ed07b61cd439b83ef00a6041c53b84a7052e1d62094c73b0e6a1cdc1f683ef00a6041c53b8299035e1ce425985f107f604a407584bb056207e46ac872b0b8e184c0e8863d045e21946768867065220bc43e879110660b346a4853d0d4e1aa433a8aa70cb214bc2948cbf025612f40ae84dd1662165c08b8bae89670fb4029873b0e720fa412f85f085331cd439b83ed07de014c0838a7707b62a3414c829103a106be029841482531cdc39a8a21144604a42598c3082531cdc39a8a211446238439b873502522ebc03f80eb07da0fbc029810714ee12ec158873b0946350405a81af1bb205c40ba81731aa634542c28dd509161b843178de28b7711fc03a80a882531cdc39a8a21144616ec6188129002516ee39b87351442288c259cac5002504a639a873707da0fbc029810714ee03ac03a80990136128c6448d3b1a82182434640538e6e1cd439c8d5911da04a447687350e6e014c53b81f9006a12cc42987930e7235642dd8c5500ae2cc42a281608b7708dc54844b38e6a1cdc0298a7711da12cc3bc80350e723564075872b0f8e21a431e8613053208841278c5506660902029c8ed006a1cdc39a87391ab20fbc1f6810500aa014c62a8b3106661cd439b85bb1a761ce46ac854500fe28845118013012602545d78c890b361dea2ddc7370e6a28845118097002512ce01a87370e6a1ce46ac80eb07de0fb42df85bb097612cc53b8d3b020a015402980a3014201fc62a8b3119122ebc199877b86f61f823bcc0eb0e6e1cd415782b118aa015453b429987da0f6c14c477581660a446564299894e0a643acc7370e6a35040758cad0c321cdc39a8d410e7632b431a80b71bc51986434846190a61dea209c2b1097603d20d8c7390e6a1a42094c333066a315402b8b3081e31f34230863f01e204a439b87350b8e0fa41ed81b10c8a20342948319166233b455d87b283631cdc39a8a230ca203c43308413090e210403f8a2100262a9403a8ac5012e2ebc2c08c3114ee06c46a9441388c21cdc39a8a2309e61124209446181e204a439a87370cc2288451187390b8e105457884f31a9219ac32386450a5235342308d53097e3a02230c57f08c2004a339c25f152103c63ac866101e21d6439c873707da0f8c33982ed04d91d6633087370e6a28845118878878713cc09041af83f202d42d780f50ee61de444f88670f521e940ed83c3035d06c607584bb056207e439b87350e5616440ba81b11c461e9c3d08853112621a43ba863d01ea184c24780b1094a))))) (q (q (q (ReplayFast.packedGroup 6 0xa4424e862e998307140634cbf84fe00ac1144cbd931618544c34cbb840a176265cc89d0ff132de14c8ebe9963398477e82ff1d61324622c857e991b323439d873519223252047c065011d32be0328afe995b3a6c3868e9699231854648445d88ba004a655ce970e1a2a344324a8f8f522a3a651c48f0916375263fc3ed07d20f8c1ed8e751b96492c547ca8f24511e8639d87350f4131f646e88a498bf185465147a198fa1e8462f4c7d8ef61cec39a8c7d0c2e31fa654c8231149329e3168728879b07e442588490eae1e3c07b83cd02c132960e0838b0249328606d8c9a993f0e3c1394c9d8572190a60acc1502e62e6a64dc3bb03d93266327857b09a5325e400841c991710bc2f94c89876a321e19d83188cff1a6c33f4c49822a312263dc37318db1bec44e8e0c98d70bc45ed47ef8ece1d0a3f6c7ef0fd931a62bd8bec98c7080c2ec4c61860204341694c5b860e3ea262cc3f91f3531561fc830498a71d1c3cd818498a30bb410e4c4f87120acc1f84c4d9b6236bc1f84c4b840648f2624c2ff059d311e3058ca8988b0afc3214c4185aa087261fc6f90b1e1fea190c02d064130f6017822a9767043c2838307176530ee2818b8a965709642218b2a9873092c1184c3784ca1c5261ac4d7098930ce31982c501c130c612c84430be530be2178ae68a47148c606842a985b480c3a34c218c9e134428a85ca983b042c0064c17885e107a54ac6ed0dc60e1c384433d867a1ae2190c48d15290c7619083d506392a5654a841c981f139c5734c0d8882172a604c43d0821301e17f8f14980b157427b8bec9803139c2684bed8c9e13525f0c0fd014d2bf6173866e86bb01cc0dc8887033e0484093835b06ba07ec57e4bdb85aa0b3a5e9c45717873e542624bbf804e107a5dec5f915b52eee1a58886976f0b7c0cf4b058ada2c125dac5b309852ece017814497630c1c017822c975f11245734bad866a1fea374c43d08511b9e37485cd0dcd2eae59684c2973b49b40a24b938f620f425c8c90f11452e363d887ec971700cc20f4b77887a10aa5b8c4f315cd2d8e57385470b952d5e16e82ce96a70c645a8c33b02a12cc62178b2d89ae2b9a595c0fb00b92ca60b1805e962f2c5458b4b25805a12348f784529647050c9198746964300843a64b1f8e9a1f741674b1b846a08c40f18b1986720c6a58ac35b16292c5e32385f90dda1bac38e870107e12c561ae83f096271564092487790ee227437d408f81d2023a588c031083d2c3e26b82d50cdd2c3628185071ffd2c2e27b848903cd2c1e2b684290856122427b8b0588ae3e544334b0380461d32580c28d04612bfe01080e9002a1d0c3b3808e95fb0d041f84afb80e616f257bc5f907ea224a57ac16302412bbe42888a6959f0fd41018f9a958712242294a9588a610bc237841091f323e439f4863805a218a449c203084d221e03981b9034521ee1fa8f9a90db11d422948678ada475a431c48d08410d5e1cf83568c7b12e431e416f83ee05ba42dc377152921563988ace90a70fe482747f38b2e1fca3e7c72f0f9d213e03b926e8cbb14fc32e484d8e62218a166c1f705990d563978354908f07d4561484586722ec2354c7310d511a9e39886a68d471cc435141b583ea06d20d9c1f503651c4e39687128e2b1cb438a47118e5a1c42352c7310d4903e60fc80f881eb07e407a416183ee05820adc1f702b505760fb815c82bf07dc0af46fb8e5e1bea37ec72f0df91fbe42988448f63214c3d8400d8fde00323efc7ef0fbd1e263f787888f3b211c3ce4787908e1e1a3b4c8470ed11d8e42387629047219c41147d390ce1f4a41dc87b1075202e43d880a9087224c421481b9126206a3cdc85b0f351d9e43687668ec3221c3b045c590aa1712425c84f0b89212642685c48ff3212c2e247f7909217121e8c7f907a11d3e3fb83d0801b1d3c006473f8e7e0032576c3f323c907660f981d883b707cc0ed41d583e6075207bc1f901ed07760f981dc88f31cdc23c44dd8e6e13722dfc2010b7d07461bc81d0882707e420948d78e66235a122c1fd04892bae3bd92308213080408441038402040a083c201020d10461f98410820b080408241c183fa0702234c3f708d107be0fd81ee83d707ec0f546438e76190a268c3f909a1133e1fc84ce899b0fe4266442b87ea10aa214c3f50851134e1fc84d289ab0fe426a446d87ee11b2118c205046111ae1fb846a8e131cdc3844233840a08ca394c7350e511ae639c86b88437080c10d42198406086210fc203043d07b60fd81ec8e4f1cd439347258e6a1c92391c7350e451c8639a87208e0f1cdc38347038e6e1c0a287c2010a1d1df61f9877c95cb0e3c94847c390f61f0a3fdc3d10b8a31b43fd47f18fe20f423fec3d10ffa1fea571c49f03cd2b7e03880fb015521660ef86a0801701dc42c40098a0615ac00580070012227e22b829b9f2a131a005c5030ad60a6c00592228537140c2b591f0852b0a541eb829a8c7f12046ec8de11ba211c437f44158c7e10523e8c89f0fa12b6e1f9842695af11fc13b40f1806603c2569c11509852b4601691f08e8f1d1c0064ac586961d7a558c56f09892aae2b784c6954f22141164771908e1dc2552c56f23ad1d0e3a1800c907b208c433883c90df216c437488b90b6222a53dca7b1d2d29d67678a751df929de1f183db0fb6) (ReplayFast.packedGroup 6 0x17743d2477b8cee19e4668409d8256027420a83f50e721cdc39a83e907b61f3400982050baa0c5c4da869311d91d4e5a38131150d15ee93d871484cf09cc2428e871cf616041338586832315ec0cf409d83221d4c031809d14361dec03b88830aba06841a58e7b082a0fb41f483e307b61f6c37f921f0912114c40a920319c231849274883882a1d4c0c8809d14361dec03b83ed07c609cc24280631cf63a1c2c3857b0fb6115440a8cdf0dfe345465d8e810c8e043c26284c709ae141c3f592128dff12946e58e871cf6339c37f47db9d0e39ec3d0c4751b411dee1f683e304e612147438e7b0e6e1cd48f386e70b02385c3048cff0ef61faa304c73b0e6e1e843ed860919f11f6e39d8737182a181c609817317311e866328b5d02e62f323bdce7b09d233fa133ce810ada385a04ec26700e6027434b8e9a8eb32cd45e8817717911a5e20a87370e6a0f8c1ed8cbb0c7f193c52c409d94363a3403987db00e20fb41ed8297094a01cc3a987050c7e027444186970eb21dec0e28e168ef72a346e246979d0e1cec39b877b0c2a311c547463f87da0f6c14b84a51d0e10543d0863f11e62ad231fc3ed07b60a5c2528e871522183457541918ea61c14743841507da0f8c1ed8a1b14ee33340c882450326026c04c85810c9e32ec25282971c2e079c26487eb1d1a1e8455a86970c7d2ad63bd8c5d151d064639b873507c60f6c373819106bd2a3e39d877b18bd1a5e39b81c50d2e181c60f4a77943610541fa8a77002629ee39b87350ba217543714a77882a0fd40098a678e6e1cd41f183db0ba21754372819506bd29662c0835f0dcd286e1338e9a8ea704ac13387370e6a0f6c0f58753031a063c3738e9a8ea7105414c8752912b17442ea86e303361b92419c0fb00b51d4e419812b07b607ac0f78077090210541fa873700261d4c101896f015a333a419c12b07b607bc0f580770f9920362ed8ef88f9b3a1c20a83f50e761ce439a83e907b6004c3a982050baa0c5c34988ed12be181c4d847b391321ea63f181b28ea710541fa80130406220a382ca631d0d073e64681ce8b0f1cec39b858718e6320c3028c808b0f098439d87371a9e1c12133c41504ce161c14c87530bbe38f2133c58704ce177420a82990f4b176c75d47538bba161a2e7c3350a8a1a9c23ec4b311ba21f2133c5870f9a10545468ac115e60a6424086bb1cf61cdc2bf82670ad6173c77481cf10661af46694267882a2a345608af30532120473d82670f4a11f42388ab51ca20bfc74e42678d76099a2c3c6bb082a39ec39c87530afe3b7c2b587a9151a161c7538ac10e563bbc3d98a6719c611f433b8ac48b0f39ec76f856b0d7615fc20a82991d72120439d87390bde110c1f683e90be245fc39b87350b8e3bb427a84db1a5235146a18cff0d7e161c68247a9882a0a6455b4753882a0a6475c85e10f9a3bb2395c7390e6e22522e7cedf08e23ada2c3c41507ea0f8c1ed8f9b06c910562e784151a32088439d87390b8e0fb41ed85f10bde096411b842f089a1d4c13c82930e56122473a803304521ef44038b8b09ee161c74385db14f62bc47494753951e173c20a8d1b1a3229dc3d4861309421d4c50d47a98e761cd439584890c6a3a32395ce7b1a322a3c2e784151a361cec39c85ef085e39d474d8e170066107403785712449173e68c82210e761cd41f683db09460a4431a87a918fd10561f183ed04de34641108e7b0e761ce41f480b1082a17c42f78ca304be00d4224848115be33fc6678c5714b2073c63a82a50c2e12ec259866101ed105668c82790b9e088439d873907da0fa42f885ef2452097c71f84490bca10522e7cd1904420fb41ed82930e761cd4244862f0b9e1744395880d060a29da395c7351a3208841f683db05261cec244862f0ba22a3c68c8c5514ee1614395480d951e15fc395c3e307da09bc68c82211cf61cec39c87370e560fa42f885ef1946097c406844909022b7c67f8ccf14b22b3463981cf18ca31dc63c8c7503f212bc1588545066a16842c7839f06e61fea547cd190e761cd4547921f0bf218c413c8489245239d2547ca8f1a3a34643ed807704420fb41ed84a105260384651c73b0e720fb41f485f10bde015412f4a8f9a320884251921f1cea2a3c6e547a99cf6328c3d48de29a3b34643ed8d1b80ee1cec39c85c70be217bc12c881d089934661f683e907c60f6c9258a8d1d55345e08682fd059d34563258cba9a27149c18c4d039a1a05cc5d447a58e6e073c69886bf0f491c1639d87370e0933fe1f683e907c60f6c67f84751b4e11c467fceb908e636ca67bc7390e6e34dc3038c7699e315b42624cef8372049a646c0eb0c0a014a308c70d0c212f965fb8be5026a2a5a50dca1b191933b603a847f08d11826304860719f533ae0218ae099b710bc66d46ff87da0f8c13984851b4211d437f8e8c99cf123c7464ce58df21fea670ccbb0c963a5a66dc48d005a47b43cb4b0780de2c1a65dc3f50bf232ec66cc73b0e6a17e4317873b0e6a0fb41ed849f0bf20a443184cd580e209ca667ce871c72098c6d04ccd87c601c403b81c0879707d41bd80890795332e124821a882b105475992291ca12abe39c87370c8a19ac26b8e81155e39a2664c1151c4d2bfe7578db91bd6361408a806915fd310611b8c40995b32b47464cc58e761cd41f683db0526)) (q (ReplayFast.packedGroup 6 0x1aec38381fb03fa1d741438cb1170634341bf8bf90b620eac1008a690e5a0fac30986431a12185c15884bb01ae07fc584820114d207ec5fc81f107d60f64149829701622e4c661822f18860104198874f81ee1d5c3a74b9382620c9c5c981dc850f07ec0fe86c30d7e0a1a658c1fb03fa1af4133c26717fd32b656f8366995707dc0f98505027d329e0fa81f318a5328e3cc8184992b1c9439a8728992705340f54c8d80be041a642c2bd0211320e03581110019320608a862a98ff00cc0064b05862a297a22bc06f160900f6036848f08ae31f4408803d0ed60312555caab0ade391a63ec021091e29aa63cc81908ad2a562fe8a9498ef10ec5734c758c9e2fb43bd84d298e7138c5734c158bf611b25e4cc1518e62f2463a806307c20fac0fe8201014e09bc1018aec98eb018c636c48118d931ce6068c15840207f40318c1508b202a462b8c1500c608040fd83eb07b21274639820505260372639c3f700c6004a636c20103fa02a2632c24b0465317e283861098bb0f9c0fd83d903fe053c68981509833141c3af4c15982a317254ec1fb03fe2a7409a8c1898bb08040fd806301be315e6cf80651b91313e0fd81ff062a053a626c2370be9311e77185db1db930b610081fb01bd308677185e11d69307e10081fb0936037a60ac20103fa16ec609ce6d0bba3a12606ce7900da3722472c1fb03fe23925e9ce7900de384a5e8c6ab0cd92f266cf80691cf12ede2f28e408f3f06cc0ec8a0d0f3d2e663c78ae896c716c41d581da96bb0dfc37d4b5b985a0b4a58ec33f066e08ca519c443085109d65278131146509c613883df04e92c5e016848d13712c5619b821c95ff0f6c02f4af3856212ec2594af1877618943944add866a15140af8add01ed2bae19a86a49563044c5584adf8a9e151c215426984d209ac14c4479871a11e231ac1e70c6618d42fc8704958b17ec24e8468958314142614ab7849230e410e8ccb156b08cc1da833700a52abe1df81ec9523195c8144a8f856e034c0824a8d877a329a543c6e70dda191c3844a7b87721c9253bc7eb0822153c1b34a7588520f6c0f34a678ad62f4a531ccb90df5095612a821c94bf0a3411a4a5984360e2410e4a578a062c1251dc57717d9286e127823091e70b1432148ed891e115a441c3b7029a07ba432c2bb07060a62418c24b0be920be10081ff04920162406c82d09851f6e1b0819c8f7f07f40ff81208f4f08040fd81ff163a28cc05a8aa08f4b051421087a18f1220223bdc54706cd1cee38c86908e730bf4086874b04551cde344833c8e6b17e421345c38b7217042e186bf073e31b2307c5250c9a13420dac59d0112183c0da88310df91cae19786570d491c161dc868f0e491bfe1c887068dc31b84042808914ad1b865ad808714751b7e2a4855702a9188631086428d2f190c32fc7070bf218fe21387088c1b06fc08f46098a4e079a2e5c65f071a17642fc87068b8f11142fa4587877a18ba291d02509b64082029c053189d119e0298c0c88c7014c291435d80a60d7222fc053162d10560298b6287e3014c5db43ed80a630821f1c05316290f6e029928e86d3014c66b42df80a60b7a1b3c0530b950a6602983f0813b0d9c1e9836880a7014c743809d0c8e47d204ec09d00a617f439b873507c60f6c37186e50afa0d7a029ce870bbe027402985cd0e761cd414c8631198a2a3471c43e9805a107214cc2990e090d1e2ae848908d90a667438053195a19148fa42879a0630aa133c1751711014e0298e8681af324c64a86bd191d014e02980d6839f1efc13740eb98fa12ca06bc267013a0fdc39d87350bb2081466286311d19014e06b809d07ee1cec39b83ed07c60f6c07587a700a61764101826f06c225844e486071399014e06b80eb00a61af452f405380a6035c07587a7013a1cec39b83e307b60d8468886151a02116c3018cfa81d7176c39c8735050e1a4430980d7013a0fdc39a83ed07c632b40758053039e2194303820519561764137845f19090a1e14385dd14c6035c2e3870d105e3af425e82990a510a1e7498287241e2aba143c09d07ee08142ec828708ce004a143c205013a0fdc2ec83ed07c60a1c009826f08c6161a133c09d0bf63a3206bcef3101a035c7678ef30e761ce41f683e907c60f6c2f7842f0bba177c75f8e4508922bc41338d891dd63ac43de80270e56201c53a841e84cf1ce439d85f1046e2a3412c8e611b12009411582f115e632c206bcef30bba32da04eca1b1d0e39ec1f683e311060274101800f14f609bc53380ad199e1e844b2409d91063a1c20a83f51cf60fb41f483e307b6004c306807100ee09cc04e84750dbe33fc3f584e90b0231342b68586813b10541fa80130c1a01dc31f85d907da0f8c0388273199a3a1c441809d04ce0d1c8ef80d70dc2182470b4267882a0fd4009860d00ee0fb41f1807104cd18fe39b873507c60f6c31f460d882a3a1c4418e7b0e761cdc39a83ed07c61bfc90f85f9197618c434b8d1519b2193c323887b04e61dec6d084751a66183463a477b910610543d284230fb60fb41f182731d0e220c0e78e7b082a1cec39c8cf71d0217c42218a8d045e333c3bd8afe8f4b3a1c20887a48dff23b420a887b0dfd23b620a809d094a0d1c1ed87370e6a0f8c52c488391e6105204ec09d1bf5207e2d883ab103d1f361d587148f4b) (q (ReplayFast.packedGroup 6 0x150c2a28c23184a302c61481cf07de1d742b486210ffa0ab41588bc10bd6309a310c1fb066217b45e045698b920f9c0fd88a911361c4c33a86b90ca2198c41f43ef8b920f9c1ec8685078b325435c41cf83f624f449f81fd07320e7c5f589170eb906be0fd80f302e624f41008a51127e0dc432981f103fa073c5e08041055a0cc41e2875d07de309c39984bb0ad20e645f5891718522b8419882ad008207ec0fe83e107d601fc041875902c209dc3c882070f8a06ba2b4c3310ad10fbe10081fb14a207c41f586430c461bdc60d80e317ba12bc3ba839b1ab61d3a1e2c653066208040fd817314a20dc40f8872d073e15a20e7c1fb01e605cc49e820114a224fc32980d703e207f41f081cf0c420f141938335065a2fac6148be30bd2309c25d89170eba0fbc33a8689184a16a438988a710a21e4c387c6650e110fbe0fd81fd02e624fc49e89170eba080452884bb06e217240f883ef067a1e4c61586e70ca23bec37d889711322374428870f15e5245e2e483d90d0e325419e462181e605cc0fd893d127e035c0fe862107360e641cf8bdd17d61d7411786f7184e245c615891914822b661f383d90631290638c86018c023bc248cc3eb07b20a4a48bc3e10e0e21ae2b187088def0fac31286428c4303cc0b981cf040207ec52880d703e207f41f083eb0dee0a8c1588bdd184e188432185eb0c26189c3128c0b18361d7454384b90b5a1c1c38a879315dd1bde0798173039e08040fd8a5106e2194c0f88ae90f1e1bcc60586f70bda30a241fc6fb18551bde079817303f6194c1008a5103e2073c1b88ae90f1e1bcc60585eb184e1ff444d888107c21bdc38486510d511bde079837102e6035c0fd81fd07c20fac3c98c2b06aa1bec32b860717c644243ac46f3808605820e7c1fb0e661cc461385e9185103ce0fe83e103fe03cc5d48709039e048e3328663024515a602082ad173205820e7c1fd01e62ea43298ba7066a15140fe8ba70e620f8438387090ca207ec5a4839d0402290448c891703e20fac39a86a90c8622045d282b10ffa0dbc1b68b61039e2db22b1c3d90da21f2464a40f383f607f45a4839d0402290432986ef06e603cc5d383350a8a158c373856905520a8c1588b6116d62e943128c448ad31bbc3738545066a1cbc0fe8201148207ec5a481f107b21ff43f8888110d61f4435386750e52184c56c82f7174a188c3128b9f16d602d4140456383fa07ec06b83d91de2158c392875d03f607f45a485b10e5e080452081f10ad22e9415884bb0ffa1fec44086f70d5115a60fd81fd169216c43978201148207c41f586430c261c5445188a71152243c3fe86a905461bdc5b588510c4e12bc5cf45638e5e07f41008a4101ae07ec0f886750d4e21d4440927b0ffa0aa415182b116c22dac5d28c450c4a184c388875c81e71bbc32980f30dce035c0fe820114820d3c6c3804300822e3c2f68b58869f08040ff834f0bda01621a7c20103fe016a143c0610082361a079c6ef0b920f9c1ec80f30e521c9435c85f90c8e1baa079c1fb03fa2d2432981ff0d0e1a145ba8153026237da06bc1fb03fa0f640ff86bb01ae1c9414386870d0a054c079834f0ca6158c0b98ba316ea04ec6fb456383f607fc0a98beb184a04d46fb434f83f607fc0a983e10d761c1c5fc8d0d1a0e330c09d8e010de21aac70240f38d760f6439286750e4e0f8438381fb03e207fc2b1856f0ad20d3c1a882670e5e03cc0ba86f317ca2fdc29c86f5909220ec28840f38e5e07ec0ff8153040207c40fe8b3d14722dbc5c08131064e0e8c29c85111c0220fc41086f50f2a1fc43fb80f302bd0d3e0fd81fd170d0a1e06b83e10d761c1c0fd81fd050e0d3c5c3c17f02ee1b045a7434f8d760f6439286750e4e08040fe887d069e1bcc0ba8a39097612bc5c2862316f90d3e1a7835096cb08040fd8a4905622fea43ec1fb03fa2ff40ba8b8684cf07ec0fe82668de708040fd8a49097612bc5fd862317e50d460fd81fd03fe29fc0ba8a96869f15a42b1830983e20f32143c6bb07b2035c39286750e4e0f8438381fb03fa0a1c1a9834f06a21bcc1848ba702e630a2184c6530cea08040f881fd0e620cd42a286a710ea21f444087e511ba1ff45c983cd196205cc2d785ab039229045cf8ba306120a8c316868f16c932c6309820103f6294457982a3184e18945ee4b938c2608040fd8ad902e6294457984af184e188c60d4ad98c2608040fe8a4115e612bc5d28623173d1bce1f086bb0e0e07ec0fe879317521bcc742479382e61674615465383f607f40ff8aa302e62a221e6c731066a151456c42878c2608040fd81f103fa07fc5fc8a691a1a2e0c5848d0b0e5e167419a85450d4e21f443f88dd15e634243118cfd0b5e12bc42840d787c21aec383820103f607f40ff875d0e5a0a1c6588bf914d234345c18b090b6216745c9865305520ac415682a30f26342462180d7188a17a42f586271a1633cc67e8545008612e405a83cc8ca707f45c183e10d761c1c686859d06fe07ec5fc85b1075607fc584820114d21cb40f88cb70ffa220465c8d090ca6342c2f38cf30972150c3fd465387c21aec3838d0d03fe2c242a286530d5132e60f887fd10d608045798a68996f07ec5fc85b103fe2c241008a690e5a07c419883351886342c2f48d09097617b42598cf310d2150c4284b9387c2) (ReplayFast.packedGroup 6 0x7ec01b8613038e03cc1a880e310fa15140fe8b3d0b2207c40b7885110d2073a113c613038e03cc1a880e310fa15140fd81fd006e2cf42c881f102de214443481b7039f2fec5b284b2839b1e540b041cb8e521c9c345924909421484768416f806e07ec07985a117e606dc2cf8bf706a2038c43e8545066a24ac1008a49125a0f841ec816f0e521c9c33a868b0d4e21fc2b48bef084612842fe87c90e121baa0b7c03703f62fec079835101c621f42a2833503fa2cf42c8892b0402292449680d70c2606a4579826710d221841bf87e3113a06ac1aa86550cae18143038bf517be2fc40b78758836f0fac091c6230c85038e0e381fb006e24ac49680f303fa048c0db80e30b3e168c5fb83ef0eb9071e0fd8037125624b406b81fd07c21cb43978d610eba21ac5ff41b783f600dc49581fd125a03cc1a8853f0a72150c5fa8bf717de0fbc3ae81af0bce2d940fd8bfb0246080452483eb07b217b45dc8041066203e43bb84610f8621a412084b30442184c30b829317ad06be0fd8201149207f459e807f010a1d545f8412383f6080452484bb09722fec2f38bee81c703cc0fd81fd006e2cf42c8820114920d440f888510ff2171444c87c70a1a1e540718bfb0bd2179c5dc8bef06621bca071c0f303f607f401b8b3d0b220804524835101ae0f8431c82b101c61944384826706aa18143038bf10eb2048c5fa816f17be0cb456a86f300fe1d545f7416f83f607f459e837f02de01fc0db416f87c20fac13b8487042a103c2f9412383f6080452481fd167a0f841f5865b108e2f7c03f8277040e08545dc80410662090a071c1fb03fa2cf41f081ff16ba2ffc0918708806f03cc0fe83e103fe00dc38480e3024621f2071c1fd01e605d40b785a503f6038c3ae872d07c200dc38486510e0e2a1c2fe8351066a151434d820103fa28e45c284bb03e217bc354887f10a216342c58b7b23d62dfa01bc20103fa03cc0ba8a3902de2e1425d82b103f6038c3ae872d006e16941a880d703e2099c373858f1de206bc43e83350a8a1fec42886f910fe1aa20d7c20103fa28e41a78d87008601045bc85ed16a903ae075871482df07ec0fe80e30eba1cb401b820101e605d451c890b121216941a880d707d607fc321861303521c5413386e71146229c454858f1de2243c0b7887d0bd2179c1438b5482df08040fe8a3903e20cd42a286a910a21be425787fd16fa0a8c3138b6681c700dc10081fd01e605d451c890b1212169406b85c907ce07ec0f883eb02de2e1432186f70c46187c0d48b6716fa038c0d78267054602cc2578ddf1bda1cbc38c87351bd21ae46f2887d0d3a1a7c672416f83fa03cc0ba890b12120d4406b85c907ce07ec1ec81ff038e05bc43e891707de2dbc0a981311c161c641e2416f8c2608040fe8175147212ec15887330b4a0d440f8854502de07f448589090b1e06a45c441c781e605d40fe803707b21ca43938675038e21f40e5858f17121b440d741cb81e60d4410081fd02ea28e425d85a50611071e1ec8729040207f40ba8a3909760ac4399890b121216941a881fb03e20f840ff891707de2dbc0a98b8102620c9c70085390d561c247028c3f04cd06be0fe890b12120f842c7858b17122dfc2fb870882df214443484b2806f08040fe80f302ea28e4485890902f205f41a880d703f60f1c1d581cb038e0e9c1d1875d16ce2dbc37b8917170a21f425d8add006e010401c874d16aa1ef411782271232397c38c8ad881e707ec0fe80f317f205bc68481af07560e9c3ae86f7191d06be0fe80f3170607ec5fc89c7138a0fac0b78d090c8606a4681837f0b3a184c0ff8b09035e342c2a28335039e080453480d703e207343ae85b10e2a229c45488510ffa12bc1518cfd0c4e323a0e6c3eb0c86080453481fb17f207c437b8623191e33f415185af095e1fea0e4c5b10f9906ae43b86a883530f8432f416f83fe03cc58481af1a16151419a81cf03fa2e0c1008a6903f62fe40f883e107d60ac425d816f1a061c1c38481c903560ddc1bd81a91966319c57080412212310a0e4c9c5138e07ec5fc81fd0756158c3ae41ab839212ec15887fb07a206ac2308ac9082607140ae41c9856207220b7c2b10a8a0cd41bf816f039307340e485b587a22b240ae416f86fe167425d82b10a8a0cd43fd81c702dd06be0e780f3138a271c0ff8b0903fa2e0c1008a6903f62fe406b85c907ce07c41f085b9035e0cc4193832d1886330c65985e9122e34243ae84bb0b6216d438486b90bda340c33a8cf30b3a150c40f45b583fe2c240fe8b8303f62fe40f886510cce19946828d030b2e14fc53141cf81e627144e381fb17f2035c0fe83e10e5a1cbc6b0875d1a061b4431f41af81e617042dc81af03fe2c240fe8b83040229a40fd8bf901ae07c41f083eb07a238345748461159215a444e87c319e616d462180410cba34140e787091a06179c2ce83550486342410384bb0c0e03e4633807f04ed16d607985c10b7206bc2da45c1938a271c0fd8bf903fa0eac1d1875d122e330a2dcc1fd01e62e0c0fd8bf907c20ddc1bf8cb30e1e340a2dac1ff1612080453481f107a215a42f68cf28ad32b242a186f2839f19443318d030b3a1bea0d7c20114d20ab41588c430bd23422079c0d7040207ec0f881fd0ca603cc0b98371127e294449e81af0b6a17042dc853f0a72)))) (q (q (ReplayFast.packedGroup 6 0x1e3611a8b1904611dd60bd8fb08ebb0eec31b4759877607ba3aac1ff03fa047a3a7c2b7020d1d1628a873b888210aa39cc3bd0e4d074e0e988808e6f1c2c349472b8e321a4a387c56d08a91bf60878ac08df3126453a4347a3ae0d1c21046f78882147421546f385ba345a373c06f18391b3e16e8c488d8f1464268469f88420d1c263469d8aee31d234bc44308551a2e93681428d0715b403792008cbf149c215465d8d621a42329c2d30d9a0bc438586988c7f141431ec3530ade1d7a310c583006d181e1a9856f199118162a684248c030ae414845f78b661312190c06d064106be0fb81ae807b008401e42778a7e09da120c1f70481038e0fb80e28bcf01b458b45cb805e1ce22e2c0310f490f2e2cd83ca87e301cc1f843578b460d5a2e1c06f14ad17060898aaa8b7301b459245b78a8618f22c8c1f710a915a63248c008acf00c4655456586722c52047c015011d0df62fc85d2836b0df40da42878a8a0a1a2b1c59d16b912ce2228c7288c31514575445b8c961b1a211c64b0e75104e019822887df0ed442243cd876e324a1e2c079183d0dfe1df872486ef0efc0f74355905e2ada1a8c54b0e6d0d3e248827f106d0cf61eb83e5062d0cc6285841e86130c5411a43038a821a9a14dc15f06161f943c54287866a1a9a13bc16109c24a243c642678f1e057a120c545066a1fd2113c06f0ada32020e7cc350241073603a846a83971b3c0d641c78c9a215a0dbc49d182906be2a28bac83531c34340403783f607f40d080371c2505be086874c81f3096410d40f58d5617ba079c6ab0be103ae14d845481c70cd42a2874481af1ea41e84037840207ec0fe80d701e600dc0bf8177146a038c5a582b1097603d407c861302de1d741cf80ea82df03e430980f503fa03cc01b817f040207ec0bb8a3501c62d2c25d8733120624040f883e1035e2bcc43488510b1e162c5a78b450e0e1c2436885f681f303d40fe80f3006e05fc10081fb02ee28d40718b4b09760ac4399890303fe29e448080d70b920f9c1f0816f0e122d3c2c7837301f21d74373839f1de23bd4302861516822d0c0d4853f0a72150c2a28b45168e2cfc5a6840f0d721a0c240845b0bb106a60fd81ff03fa29e42e481f10fee1fec93d8327066a1c4c59d8b4d0cea0cf207cc1fd01e600dc0bf81fb02ee06a459c83e10e122d3c1b9858f01ea080451a80e3169612ec158873303fe29e406b81f107d60f643948727035e192c37587f9109617f444e87570dfa18143038b410eb21214137807f042a03e40208b32835300dc0fd80f302fe05dc0fe83e10e122d3c1b9858f01ea080451a80e3169612ec1588733120607fc53c890103e20f6419681a90e5219d40d788490ff6243c1cc872b1676245c5a641af83fa07ec48181ff14f2240429c8545168e0fbc5a641a981e600dc0bf81fb03fa05dc1f08709169e038c5a580d70dce18020b7c0f503fa03cc01b817f040207ec0bb8a3501c62d2c25d82b10e66240c0ff8a791202035c0f8865102de2d3c2c783730df62264428853f0a7215145a28b47169a199c1f78b390eba0cb42e1416f8ca203d40fe80f3006e05fc10081fb02ee28d40718b4b09761ccc0ff8a7903e205bc3328669169a2d1419a85450b162a620b7c3e10e0e03d40fe80f3006e05fc10081fb02ee28d40718b4b05621ccc0ff8a7901ae07c41f583d916720db4196816f0eba2a1c1cf85fd07a21ff423088a90e2a185c59b82970162104c03f848504e62d04043875882df07f40fd83e10e0e191c48189010da2176207ac0f3006e05fc0fe81fb02ee240c48083d90b3e168c2b385650b422d1c3ae8b43039607f4079803702ee05fc0fd890312020f8407a837306da2d3c59c85cb0e1103d601b80f302fe05dc0fd81fd0b461d742d08b430c5a2cdc1cd861303fe29e448189010b3e2d1c1f78b4d066a080451a80e3169612ec15881f105ed038e079803702ee05fc0fd81fd07d6190c07185a30b421d743118b4281c703cc01b817f02ee03d407181fb03fa240c48083eb0c8606a45a783730b1e1cbc1008a3503fe29e406b85c907ce07c442885c511321e5437d865102de2cfc02181af169a17a435c80611b0e1c6437341af83f607fc0fe8a79066a05820b7c0f503f607f41008a3503fe29e42f385eb169a2ccc19a804102c103d60fd81ff03fa29e42a18545167e179c5a640e3806e07ec079817f02ee07f4481890107d6190c0d48b4f06e61cbc3098201146a07fc53c80d703e216dc25784b916862cfc0db86270bce1d7459b8b4d073e0a8c19a8c36806f03cc06b820103f607c40fe83e107d60d4401b892d167a292449581c701c621f419a80f50b6e12ec2578bfb17e6190c0db86270d2e184c3ae8bd704ce0ea4151837f186d03d6079835101c621f42a28335038e07ec0fe8037167a16441008a4903e203d43ae85a30b8a1e540b786f3039a2fbc02085eb177105be079835101c621f42a281f103f607f401b8b3d0b22071c07a875d0b462144434887f066a08045248bfb0d52176c46b40f581e60d44071887d03f607f401b8b3d0b2207c41ec816f01ea1ca433a83cc81eb071c079835101c621f42a281fb03fa00dc59e859103e205bc2e287950606214443f833512560804524892d044e2fcc0e786f703522f5c3548267054602dc32a86f301ea2fd40d78bee839f) (ReplayFast.packedGroup 6 0x307c60e87dd18c230640c0926d104a475a613c12b063a43f40178c2722ba1b9c40c8b3f22dd309e17e83f502e204ac613917d0bfa109c53a90e91f9e34060e28928984f045417e856f06a618f45b284f7184e3f3a663d111005e46dc3738819167e470204ac2031e7e3e34221825919ea086c04a805c983304540178bb302f6307222ec3f51466110c22e8cc696bb04542838301173e29d47e64b4b9e7a2d2c7e64b2b822a15bc1a98b5d1562306441687df05a60bf47de90a31ef22cac7964cffa1de3e8c635c20300ea33d2586c12b161a4362581c6ab00de04540118b03044e17dc3ee84f709ae1a546358b8e99fb434c1aa8f4a99f73cac8508af7177133e68698ccd1e9533de355864b022a089c2fb84f709ae31bc34a8b8f0e360cdc18b48578d92135c42b4cf38c8a15b4037811519e6135c5c782d516ea444c42bc35310ad2dd60178b7499e7045436485f7005e444a678cc39049632740794bb988862ee239bc6ab08451bbe1018e350df20a5410190b3213a3ed40e2827f12491b26355864506a615bc08a8ab10c0e209c41682d509fa1f7c5e882d30dde0bc439b86c896bb0d4c2b7811500d62d72547ca330886093c54748578c8a2e3c64582d50dde0b4442b86ca99cf0814672c3f7158d309e24d81e6982b30546134ce38bc644c2662c8051012480c3a88c49198a39ba670c0330986478420f4c278066478c8ed841d184e104a345c1610d15240e2fe890299b3135c5fe4ae9996e00c42828ae91769335e919817f02892c560188b1491af00c42828301183a21840c0817d11ae3182430c0310a0a21848eb4cd380463072668ccd117fa42aa668c5d322a11e9628187a50986209441691db0fbe33146244ccf8f6e0d62666c25918a1332617e82cf05a6331616a82c9043a08dc67447a58a061e947374cc38a8e1a5265dc1f303ee04f23e2c56b09161f1265cc8071056211420186fc97471e243a88ba2996f10342038a9895d3100c5744cb3900e20ac42284050df92c5603785b3162932c62fd87c89957140c3084bd18c8a2f4264aca0d03b9324e2ee914a99171914355866a961b435c58683010c7930661808c1898fb141c5cf4c798bf6190a639c56d22bd319e2b7856d237131162b791b898871ef465f4c1f805e307c3a64c3f8ada47e261ac5dd22592a3e1188a8f00b930ae27b862a985347742614c27846e322a60fc507183d308e19c8318983f1e1c4158bb302fa131a60ec50706021d1c6409233240605140bf8c60826f04dc2e04c1b8bba42c260ac6390c392f560e2827f17a9302e7e888931f99300617f921497ff17748b74bfd8a0e2b4c5d3c2fd174d2fee2ee90f897f3160401b4b0380322c0a5fbc5e5215d2fd62ee9160978715b45e1870e97e717748b64bf18b9a45b485882ed17092d6e01782fd16b52fbe1a9917097d70b4c09b818897cb0d143c24be38f32061a310c5dd202d0d8e1ec83e106c618825efc56b17bb01b463e4bd78ada44620f4c1e90d492f063de822a97030c045c04ba397622e8c5d94139827206225cfc06b005207145cf87468fdb15d43f68358977f15bc1a98b6580d600a40e28b650e8d2ee635580f5175b17d45d4c2c30c852e9e412882d23b61f7c61e8ba5988231225d1c0b900192e7e9198144973b1a6431481e6973319145c74b938bfa174a5c7c6ab0cdd2e263558690970f15c422a4b858d56087c37f866c9697126c5194ab59872092c10e8ab5043529661258a58963b1a545a586908c6b127c146863514bd296610e821b14b208cc1188b1d056609cc1da8c6d04d12e0e0108c8297033fe417e905a8cff19fc3374b7f86a642e24f5c02f05fa27aa5bec3bd0c5a1c9a5bdc34b05a52de60158c8296eb0bf458f463b82020a6221bc6a70c7610da5b7c1bf05312db6037915a96d701bc8ab4a4194820b4a5b3c56d105a206443384f703ce12248fc488f8052223a5b2c79b03112d861da829096bb07147b74a7589360f1453a4b5985fa48525aac35322a52d2e1dc872696930c040d44b4584c632ba59fc06f0ada47ea387c06f0e1d2cee2c086ec96670b14161805c964b01bc24688a918f12c661d881ea95a312345684b1791ae0b4a58ac50510cd2c461278b0096131c243724aef850e2b2c0af441b8836219a575c90f050d2ba6018880110892b868f6845295b3136c6784ad590321e5a48bc1c5122d1f8624487e095831c643764abf80ca3eb255bc4db0df92aae26d8a99908a478437e4a879eca00748544a638582041252bc06500192946032874c94932afc1154a4183121e743ee4a39805a399c20e493f85e2297a48cc50b0602171248bc50b0289242e8ed8ce8920715f423648dd805a01ac3a648d7973a1f5a2e0c3530b8122a6016888e913703ec0534897a442130a447c06b001922262ae875e868f2024416834691030bfc078487d8a0a222442248778a06107a435c02710d310d420e4861904a1d7c936817b0289215e3ef888e8bef15b403785f690ab0adc14c4849877607aa423c56d0dce20b426048458a0a2c4241fc5030841207e14c85c90a551ff60dc81208ff7160c23647f785de1fd61c581208fcb15342a481210126016a3f1c1fd0402029a0d3c1a7030d1f3608787c58a0a00c4911416f806205ba3e1c38105dd1bc637886ca8f4b485c2614795875a0a623c9c435177d)) (q (ReplayFast.packedGroup 6 0x140c4404bb997722efc2b6856f23452efe8d48571233d2ee684390830ad642025d3cba720a241342b5904a974f300c2b8856f21b52e8e65684a697272e4c88e90590ae244525c9cb930ade15ac82b4b9397ae41725c7c62719392db622c858496d714c4296854908512d960f580dc96bb0db45a44b4b8cf6400a5a4c32b0fe12cae06890e8962f0b140824b0f876a0ae414c4b0d84960872581c44304b22ca2574c3db15cd2b66589866e95a301a4239845482d305a40b58ac78bea2aae2f782c322fd2a661db8318920713c433748d7840a43e410282030bbe427243ec09d06c20ec40cf486f8cce17d2430c33f068617d242bc38d05dd1f9623f84108f0f44fc13f90f489b3081400944338ade2d9212ac27f225d050e12a8143003a025410183f711c210ca24cc5dd1e7110ce10183f710523d7a12ac143196e0952205ca331e4109560a1801f0866050c53a8095003a007c00c822108160fdc12a8012881701d403d8f5a8287043c171814319721ef43ee8cc88287050c2f082e3081617f42fd8203021e00bc28385dd22d645c45a4887319ca2e8c7e4440b85c617f410385dd17e245ba0a1c0950286102c831807b05c60fdc448440b8bc20b8c08785dd0816126403185cb18822dd224cc5070932043c236855d174e131a205c3f7040645b43e4916e82870b8c04a83f70286418c03d8890828729d417182fd012a043c017844f07ee17842ee916b0286485413f87bd0f7648343c3882b240621bc167836d22da102c2838b4909b1102e205916e8287080c17e810f1f9a1f246058fcf0e1a141c340887319b2050a26cc10f0fca136426147ed80ca3d923f2c10f028a131c1ce85a50fd91f1e21a823b01e11a7e404882d0d3d1f060898f6e8f13044c5e146ef80da2b42364c11315b11a2e2a387e48a1308143e4423f80f6240a11ec23f047a1422302c5570c09095617e802f022a41147908e351f6a1a5c37c84f7052a095485987bd04fe20ac9068975098e0d2c441855d0349050e17e802f0f121f7c0a18d09059d181e26b812489370fd48f244338bba434a206c3f71725102e10187c8869b0aec1c8827284ab3ed45ac90b2848717f424c87190df218dc1ec83eb0521060624c81e6826f15bc31e81371901025608a85e50bba178404a82550a0a00c41218cb915d232dc11387dd11ae445c8e480310a0a089c08a8b6d0c8a1aac86e8831085e2a6443e84d70302218212ac5dd012a095408a840d08162f0c8ab4255812a177409584bd04aa0d342198d0316d6126c30380231e71126e08a91c919a63d32219c255012a17742f291b50c0e008c67e434d84aa0814203849b07ea10cc39a8cf117720d3224dc4070c8a095404a85dd0bca46d45818cfc84ab101c2ee82550936309c60c90f88c0f04542fb84090d05126e12a80950bba331c60c910c84ab101c04a85dd04aa455c21986450bba17940958cf7160600bc67d443388661aac32280950bca457c58190b91e82096422ec4430be910ce08a845c869b191404a85dd0bca3c9458190dc84ab101c04a85dd025609548a38cf7005e443212ac11519e6319c42b91b8812b04541a6809504aa2ba465b806b11ae339c7e74255812a08141fb85e504aa10cc00e8019002601d46834433812a0d342198d0119ce34147e78bbf22f910ce04a834d0bc2179409590b5049630e411983b524820c6a1a6c5dd022a02541a68ae900d6339c7e444078bc22fca04ac5dd012a090c87c409584aa17842ee85e502560d3418e8407003a00642068f4f1e4a33e404a8b2b06022ff460f4407869a0fdc2f085e50866126c6138c1d0bfa101c213449ba2a2306487b434d84aa0fdc2f085dd0bca0d3400c840d1e9e1b24792820317263d421a6c3f70bba179408a834d2162080c5c9917108bb15bc42b440782e204ac53a90e90ddd0d361fb85e10bca42d41018b9322f62efc5638fcc84ab17842f2812b097a09541a683551a062c3468090d4869b179412a85e1069a080c12c821d05aa126c00e840d080e102c30382ed02560c741fb917b0bfa1a2c67f830108b91a2e668910e89370bb4219d17916ba453a1a6c25502560c742f2834d080e102c8558443012a0c044d0845c869b04542f285e1216a09541a68a33184e126c1808c1918fa3eca1a6d1511832427a12ac5dd0bca09541aa90b084ab17942ee834d07ee178412a840d05c6080c12c821d1726086c16a8607086645ea171c5e51835095609582e309ee1a5c8a786450d561a5434883b9062e0cdc12a90d2869b0fdc031889121610b8e01a83f7022a0b8c1018259043a2e4c10d82d516ea0d34219c7c901e60afc63c434da29e44845df8b4a85c742d432286ab214204540178b75161e2ed2121c17d0032007c0188505022a0bf465987bd0fba475467482d3059e0a841a6832b04861f1c3e08ac917ce0b8c55b8aab104a10cc3454861a4122e3a0bec0310a0a045417e8cd710c206040be8b1699af0bf40188505022a1d1c6408cd716b5342616a81590249341e77f8d631569341628383010c7a04545cf8d0119ce3f42681c6970886093c2fa854b0a592efe08a8bbe9a030fdc10285fd084d31ae1278232983f0fd40b8812b183e191c2fe88930bb229d48748d011f65307e8528c6b1ef5025600c801f003a025485b4c1d9832141c180863d21fd30662838115005e) (q (ReplayFast.packedGroup 6 0x11448df8571211511462b6856b211d10fe1fb8828861b11442c687f9108615d217ac419092d0bae102831685cf239c474801285170ed442a42518c9219c2126c939126e004a0f8c92f1262004a0a0c92b125a004a064c0a1038103060a08df502c6030406484d7024a0bb4719825116e2111c0f88366830b00ac2b28bc08193032471980c1028237d40b1843f05e2398c0c28e7d05d63a5408a82d5059e1f74415856715a5032606082ed030a39f4731811504060bac74a8abd043e39243d28e7107ea004c06482eb028237d40b18be70b7e0bd2064c0c1028237d40fb81f503e207e4145830d0622058c0648059144a09345b7428b828237d40b182eb05ea030426783b706320b9c19c8125043a13cc14544cf83ee07d40f988d111a62d3c53c42f583ee07e40f98a2700b20edc61142eb818205046fa81851cfa07dc0f881f905e20c5418783131cc6392408a816305ea38cc267860d1b8e00ac0648a310c7613cc5a640c98202032417582988c7707dc0fc88ab115a004c7cd806300ea38445f88e768c1b058c0fb81f901f601c445588ad0025133e0f88e4902c60bd471981f703ea07e46ce801b099e0b5417582cf05321f742b28dc701fe28c408e8a248acb00ac52844cf83e2058c17a8e33087f0494279825086a30e3c14c82bb087d0bd61768c4b043a047c13482bd8576327a060ce8f030a39f406084d709b62ebc73542518bca39aa124cca3104d08662f18e8e81833a3c0a08df502c6030416a8125023e08640a883510c1e2ce210cc1411bea3a3c731816301820b5408f82dd1c6615940f883b70432016412882488433047c0f8821904930a641c7821e84330af416082188193183431d40c1828237d41788e63030a39f408a81630492392416787dd10562b4c26284f70182133c74a40c182a20bc47318115059e1f5c8ed876b03ee07d40fc81f305ea233c51288cd002603240318dc70056485406080c31d1209e424481e71ce2123473b807b0bf62abc31b42f58aba0bc47318115059e480c17a878110b206e40c58dc71b3a00ac0328747003a006c735881d1c651e062ae8e110ada15bc73b8e990bfa192c375860f87261c2217ac18d070a4912124c1411bea061473e82f1061a0c541888e951cc63a3c0b1824905ea159e27b84cf8a061a5c73842f5822a0bd4569424983e2135c092812107160bbc14c8249199610fe15e805885eb07c441687df059e0b7455a8e32851739ac0cbc5e51c6505060c28e7d021e0bc40cb8063051639ac17a8e7100c6004400781f703ea07e40f98697146613dc24481410f061d9c38b843f0186371c8f280791b3a39dc00e8473011910fe01780291c92371c8f28a8e85eb043c018856724da209455b8e8f05ea38cc00f873e85eb0bb417a428b821e0a2c73880310ace14149198805182e043c2b3926d104a0d5659686fc8517043c0fb81f3087e0a2c0a0926d104a2eaa145c4f70855065e0c28e7d021e07dc1788197040a136467a83f707e639c473b83551cd600c42b385051c66007c9198b23100a01b48ec8dc716223a220ccc6fd108a2cc4735419785e2061473e810f1c9200bc65d926d0fae065c16a82cf1cc5065e0c28e7d021e0bc417a81939d06177c719418583ee07cc17883f91cc6065c0cc828b1bea04342678e3305ba3a3c32484eb0362049c26884f702821e0c3cc818509b20c742908bc2830b15740fa81f300c6064c0c28e10899f0bc47318197051637d408682f5843a08dc1248e49005e32ec91987bb18790a2e0cb8163024a13a42758e6b048b17847474199832e398c1fc81f703e6066408681111bea38440b188df023e2f2c549419985e2398c0cb83f903ee07d40f982cf0fba1e740cc8e9905ea37d414587811c22001c12242f583ee07d40f9816311be047c549801300c6062c708824586a6060a0ccc2f11cc6065c1fc81f703f207cc32781991bea058c46f811f152628ac00980c9012605340c58a3b00f9066616787dd0f3a1f5c93681f703ea07cc14587810282384400384f7030a157426a419785aa398c1fc81f703ea07cc17882f5167a091408e88cd14f20a2c6fa8013029a065c0cc8c6914fe2a2474c84790d822a2a122c2f11cc60bd459e833705aa32640908e99071609146fa828b821a133a122c121193207dc0f9860f048a081454c88d0848b06e41fc81f703e6004c145818b048a2a5c55181b10d821c0c55444cf83ee07cc2674b3d85aa07dc0f981631bea0434267c781005e00a446b8c551b8d0bd616a8e6307f207d40fc81f305e2384408882f50236045c267855d167a0614033806b17e636746e380fb115d2cf63cc87d9059d133e7088e6303ea07cc26984cf0c9e0f3404e8e9906a62cf217ace631c22044416a83f903ee07d40f982f105ea233453c8bf3079a0b3c3ee879d030606141a9855d17da3a6217ace6307f204741c59245180607045fe83cd09a20bd42ea88e097fb07dc0fc81f311a22ff2601ce1103ee07cc26984cf0c9e0f347b38e9897fb289c5a7c09300252d3600f8e6a967307d40f98bfd02322ce45a7865716992ff60fb81f324ce2a4a5f9c06700d636748f28dc697e3044c2b68ca697cf01dc08f8bbf871e2efa3cac3370f292f5e089874c978713ac32484d117322b642974a49843e086c16a823714911e06167878102792efe0e0811e9103) (ReplayFast.packedGroup 6 0x2dc23f7c0d91bed02363f7808c863f07ec0fe857900f6067a0eac31f03a920a610081fd0b761f6a3dfc10f021638923c9c06910d91de653f8e5a809b00fc02644fb847613ec115475580661d2c20946e1891e30fa347c1fb03fa233a339c55d0c55187e5188e8a8a5328fc52e808914dd132e26b87be8787359c20f8793085e2b9c6e740d99cca0f0c06c81fb03fa07fc51340af807202ba1e1c3e107b200dc1af81ff03f603640fe819f02a20f0c26583f9006e0f841ec8361001e239429483e7029e149418c861f0b920fac2ec85f90c8617bc0d886b88c3f172410081ff12621132294c2ab01b10f0e1f083d9006e134c3278360855707f40ff84e90241036606c8755188d0a5e418836283230454640874d0aba1f745bd803681e7122c57040d98dc2105c294868d01e607ec0ff814f02a21a2427b82f1189e1b8420b81fd022a394c30f8d7b07860362079c1fb03fe03cc0a781510d1213dc1788c4f0dc2105c0fe81911ca6187c0198d7b01b20fcc14b837d0406003c720819f002e08ec5e4890b0e7d0a5e72981ff03f6054427b814f05e208041f583d91dc20a4c1a78ddb00ee03720c8c1fb03fe053c0a884f705e2313c1f58829001e0044039807b06fa190c24280f50556105c2e4829681e707ec0ff814f108a03cc007877881e7211410081ff0322222418a80f31256222418a884506c61b8420b81fb07c20fac1ec81ff0ce617440a8835f05221a3c01b86430c6e383c155492b840207ec1f583d9185a0374469c627052503ce444884506c60f9c1f580f322fe19ca444c6e1082e14a2422c6e1082e14a40fd81ff029e0c540ff81fb06c6054427b814f05e21aac37084170b921f6c2068845052f113414b8e4a908b0f9c10083eb03fe210e02d917f0be920c620687da8a5317240fd81ff0a520542414c1fb03fa06740cf834b11111de633983628dc31b843aac1fd03fe04843aa84d705aa04540fd81ff029e054417884f70f951b8676286e11d6a30844698bb68dc3317441485c907ce07f41f081ff0eaa048427986b905de10f4418468d86c607ec0fe83e107b224b41b0807b033919ce56d85fd0fb5187e0fd81ff029e0544178831509ee149c7298ec5052f08040ff805900b608dc21780f0849708040ff81918892016a06ccec5006a17242268eb5086a313407840758d26187c2f7403b8076080c0c8837d07e60fe4422403b840600441be83e112561c1c01c820103fa294465a84850bb201dc10d806303f60fac1ec81ff125a0d8401b824b052201d425180d902a200ea06cc1fd03fe24e201dc3e707b20c5c11b86990d2a187c35580f90bda104401d80d90ce6005414b8dc31b7a172c6e64297840207ec14b80e90ef119ce6bf85e11ae50a5e10081fb052e19cc3468089148a02fc52a468d840207ec0fe8a37017e28d2339c1fb03fa021c05a808516690a5e10a808514f1085610081fd14b6022451e40d987ce0f841f583d91ac636ac21a8da6807719cc01d407587ce0f6462e8521062e2e7201dc20103fa362c6ef86e10d1900e606c803900ea210c101892b007606441be83f314b103661f583d901b212845168297042928b610081fb07c20fac66a80de81b3210c10183e107d60f641fa80d9145a0d7a06cc0d914a601d4495884304060f841f5827318b229442fc8af70e322c2206cc03900ea294c29081e70856210c2528c3901b2292a529c84304061f6c1fa83e107d628b67cd827292571934325892c905307ec0ff852702a101d603a83e107d6335401c8075108620a410183e107d60fd48f28272919f01dc0cf43f18a0a142c7734075908600e4101807507e224ac00943f1908600e41f383d90636319210ac843187200e203ac843007230e41f583d9052e210c01c83e703f607fc03a831b042a054201dc011040600ea10ac0111086080c0fe81ff02420854265803a842b0f841f583f080eb233c119403f8ec21cfa01cc03f0072392a01fca6107ce07ec1f083eb07b207fc0a78151063214941f840399bee1d541f383d9062e39945308843042a0b5401c403b80ea176201cc2fd03fe080402c806310aa35bc10081ff0076294c01c8ab2807708040ff803f007628b23fcc133137101d61f083eb0bf209cc03a87f8832329440c8892c94ff0bf47564a7983f607f45b480b3168529861f5884304060f8413985bd18d929461f083d914a124b61f083d906c215fc01b47db87c20f64496419183f607f41f083d903221f6a528c3650b0a00da1f8c27300e60fc2525c3e107d610f4636827294630f9c1f083eb07b209fc9254a2b838a07ec54e8be887e316041f84a2782a224e626481209263093c02c492d86be2fe2495c5c903f607fc1fa83f9029e054418a852891d30f841f58ad68867043c21948d385da1d52339c20103f619ca467c2150ea922b612c80608ff300dc2e481fb07c20f643fc4855821a2dd2422c5c903fa07fc3aa812105da13d2339cbd90ce6298405f8a4a8ce708040fd867290870f841f5826e905308040fd80dd01be0a34250481d8aba0d2c01b43f18b9207ec1f083d9006e0fc41af47f987e20d923c1c4ef06cd1e062a88b128c770874432821e8c1b15342a984d08b7f0b04084458d842a19c203ac07300ea16122bac3b702aa43a22b3c38d0e05133e0aa81ea892f1a54392445188a2422462291b288a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b2097c3f30a1103be01d803703f607f4077412d815e0204339812e81df15740cf40d982ee372407780810fde03646d5868f1b5e043c282812d0bce36b2096c0ef1b561fbc282810f02ee05f405780810ce6092a06cc0ef02ee05f401b80d90b920f841f581cf063e092c295855d04e600ec05780810fde21140c880b5042a04b43fc41cf982603642e48039094621140e780b503220aac29541918fde211417c8133040207f429440ef82ee05f4609820103fe105c077803b04ea0c6c6cf855d049600e442280af01021fbc6b780e905f204cc09881911cc90c6e60982ab1cfd0be610081ff103a24ac467427582ee3722125c03700f604ba0becc130fde08040ff803102f9060e0c187ee842b2074043886c839f07f44448215010e02145af4183821e39fa097c03703f607f40cf403b807602be5e4803703f607f4031819e807700ec60987ef025e02bc08781ce815f02bc040800d0305073e1558ec4830700ec097882d182607f40ff82ab039e3b12097cc1309ee2dda057c03b09ee304c5bb80ae807739cc01d8c1303fa08042dd83c518ae07fc077890b01021fbc0978037063e39fa01fc03f009105f6014890b01de374a01dc03b02ef00dc03b8c1307e60f9c0fe83e103fe047c09084f311220bba01dc7ef03fa07fc606868f0076374c76280290242135c0bb403b982608040ff80ef121630340fe81ff0242135c0bb8ddb1af63b4460981ff03fa0484279811f05aa02043f783e707c20bbc751810d17ba2c7c770830100763b9a0bbc0810fde043c2d984c0825f043c31540af82ee304a01bcc13015e0f841ec8365006e0aac2c140af825e05f42968e1f0fde00c460981fd040202bc2dd83630b920364297808114761efc712861f0e8e10bc66f8354825f05f42e480d90a5a14bc057812f147601e43f7810b182607f410085bb06c602040fd818307e200c44dc848901bd060e2968e7282ef092c346412f82fa172406c852d0a5e02bc60981fd040216ec1b1812f02ee060c3f7810b0102223c41682ab1d8a141c26584c283071fbc0e280290216304c0fe82010b760204285818311f22e7c17c81fb0402293c0ff8aa107c20fac2db8273179d05de3f7812f038a042c60981fd040202bc2dd836302fa172406c852d0a5e02040fd8ecd1b6e060c15583f1173e293c04280e9010630446c18bcf11d220bc3bc412f8fde042c60981fd040202bc2dd836302fa172406c852d0a5e02046e98de90062142c39f874711f2478c66f842f1476376c26184d70fde142c018820103fe016c1e140af82fa172406c852d0a5e020460987ef025e02bc23784cd0b72042c0bb8dd31bae37a46ef80310dce1a0c4048ddb0ad2176c18d41778fde16e4085852d02fa0204447881902ee3b64766848d0f2d05de04087ef005214b42dc810b00d61cfc936874d0fba060c44788191012128c0be85c901b214bc13a8ec108aa05dc6308e9e84eb1fbc014810b010208040fd81ff122e142c19882750bce1e9c217804300b635e22dcc52d02fa1fbc7178e1f1c4236fc28585b8899b01c401c87e2825f304c155812e86371fbc2858ed510c63792097c3630636135c296817d0b92036429780810fde07ec0ff87bf0b0213347668ec51c3e3b0428388470ada2c9c0978c2486c70d8c70944cd82fa1fbc1f880310f7e02043a38cdf098639fa18dc17d0b920364296852f063613347398bd30fde1efc0be808100620fc439f91e30fde00c46098c2f083d187e04087ef00620fc447c44cd8c9e133218dc31b182514b606c85c902fa1a3c2968b7718250d8e0338d9e852f0fcc1be42438916290a0becc1305561d4c06c83e707b20a5c18b80810fde17241f5836304860a4c30f84170a561f6c6e484a71c2628ac2488ee11cb205f475447db840207ec03c80dc848703641f383e107d60f6422d881f078a090a30fc7530c3e0f14739461f852e372460981fd04021d4c2dd8d9f07c20fac1398e1307d60f6414987ef040207ec0fe81c50c3e291c59b8083178d1d4e3ed868f8556304a14bcc13040a0aac14b468d8fde00c40118d7686370aac2c0408198260aac60981fd040202042dd8039196a20a2040cc1301020c6c00d8015049635aa18dc0811826365c00b824b1ac502066cf88ad18260aac10187ef01b2172400a8d7b06361a3414b843d0d1e35dc295892d0a0a1d4c040431b802a35ec6b887ef01b217241f383d9063614b46c1850706020202346cc1308220aac498868c915b304c10081ff089222b2347c1ff03fa048426b811f05aa304c1558203000a1fbc06c83e707b20bc418b882f1af635c416787dd10561bf426184c51aee13dc2ae81e70d1e10fc01d84a4810308040fe8b73010229923a9c7ef040207ec0fe81ff02761d4c0408274925b1fbc06c85c9082e1414295892c9263080c2068484925b08040fd81fd149e02045a3490b92161fba495c0891451233e10081fd03fe207453e80871449060e3f780290e8e1e6c0c140af840207f405748459256233a40ec1fd03fe2a0c10081ff159a020c5174183838a060c40e8844925708040fd81fd12562d040418a4c925708040fd81fd0112021c51a490b804600a46b348e580f22b12467c20103f607f45e68b35010a2912444c20103fa29b46388083172921b60fe81ff14fa021456648458052071462948318892) (ReplayFast.packedGroup 6 0x2af63698c6e956b1a5c17c8bae956715446614aa98bc244f2425c4d708de1e2226cc23107e611243be805d09b2032c04b884a95470f4c1ef829091c30fdc4704aa18c8e1ad635a84f115f92a7632684d10a2e0362363c4e50d8d2a5e56f8ae68e9f034c3a74a93856a097c1ea8290951f0cdc18c83d305dd062e0c5814902412a2e35b830f0d292a2618f8ae68fef1fdc0924a83833e294c0d14a7f87be0f941774a7d994a048253cc2f909a5107e3ff841e94bb0efc0f54a4b8b522972397c5a914951196397839d18f502ae0e080ab08ca01c425242f589560bd2094c1f70b2e04a253bc0d106ed29c63898b910d4d01ce039807103d9212e15b8104877b0ef439247778bbe426a330c2ff163d138e579866109c50f3e3bb87570f1e212c1e7815e8edb192427584d08a7714ec1fe876c94df0e4c0644a6d888a2b9a532c6b101b129861ef864294bb19dc3894a5b8cc61ae252ccbaf090d295615180f68cb304c4193815e8a7b14f432c4785897e167c37a4349869215643c24a53876207ba528c14703d529362ac83490d71292e33e871285eb169c17a44e38976138a523d0ab2296098c7c04a458a9a036251fc4b9065a33aa51ec27f1fa128de1c083af015d28d608a920319be222c16884c50cb61b2a518c115022641da3a2c74501b107ee23f81fa945f044c3154a2d80ce2afa515c019003a3bfa460c55501b1011646080451155289e5138c071e2d28a64bf89f10c2e27da513c20512720c1c7a24a1d934a088c4bf489b9136238a4ffcb9304762e9a4f3c36d06f227324e8c62505251ade35b80d8934f0bfc4cdd0230a0640924a9c04312a524e618082fd1e59011602288ea8ce7259433989e6926326bc4cb82c9138924b61a98f409183010402388c0925714fc2a189d09227080c790490d82e63fda485c94b0412256a474c94f026a2552469c8d3135604c449d48d3826604d449448cf921a245420c89128f3f0dc40b9879e915b401c80585032011226e46a822311b5213e1028339109d223e1028c22911316ac2d88a0a8cb3196419786a4910b0eb4643487d8a0a4732231c00f013a0ebc23146018c0218ba423c0d910fa211c222914290531754414487d840642dc423914316e22112436c5d509ca1342432c3670855213e1dc8318908f080c2f290b6908b178c8bc482f935610644d048298a9e1524268481f840a05446448156903b179481b47558476005c3aa4803943a27fc32c899a900305b409047f98aae0d1455547ef82aa080c4fe89f911ea26a409a8b4a8fc70aec8bf47db93e610644ec45758aea07b23e5c38706c11efe4e7861b12ed11c610190bd218211c485d47a7840643145bf90508f2b188c39347838bca44923bdd125228a0d4c83047798722080c15f826e8ea7003c43e42b3840a0acc149471796c2261237ec11505a118ee31d90b08df3053c0b181088d3b31cc8b4468fa0ca15ac833468d801e226a345c00f070221f2339c203137a27a435f91711f1e098c85c463b8bba42a230fc655035517264e689cb0caa27022ddc5e5174d16e67af826320d116de041808512c9168610182708a5f00d40af430d8b4212a4186452d840a234a294d0b50bc242a2284c5e51efd0cce19986a689c70ac407b44cd89d20d8a04cc163023e02645df40118022003c3a444cb80562ec40e288848983138c06c446783be0542231c19f070a0d82212c02f0849117e017810d05fa10961169235028910560b18150881f192c2fc8ac087e33c2c0388f0087db2ddc21e819087d7161426a43e78c920f8e273836281f30fd410180f904b229c41f0c44300b90b7e0e180d1165607b41eb83b7020e041455d82df0d1603621edd0930bbe412a1e1c5e522750b7e1b38105020e13dc0b1848901ce129c25185fb07ee0f6400988910aba0be422c81210fd60b7c28c851f07850f6617c846b014204821e1c8d707860f647e19063226e4524015811300d6007c31543d980661084401871707b23ec47e391f71f9d0f66061806b078b179483043c39f6a42ac85b9045243642ba1b4c9a5134e004a1b3c51d01b10d9608a811f02420b5426b87ca86c700dc26843558fd62b9c2378cda86a348b42094037806e2ba2145c03705150c7e01b8782863700dc58742f9806e1dea155c0370f290a6601b863a84eb00dc5d14273806e0d42134c0371569092e01b869c848f00dc37c4215806e09a2100c03715fd07fe01b8c7483fb00dc43241fb806e29da029c03700a5073e01b8466836f00dc23141a1806e117a0c8c0370829060e01b83ec82fb00dc1f14177806e0f6a096c03706d103be01b824681b300dc1b340af806e0a62051c56b01d5020603c81b68077028c642403980da1234016880107d100de60981fd040200ec2dd803700e600e4053403b815e00dc04087ef03fa07fc077807702fa04b409084d7001a20b401d86fd063500ee06c8183025a00dc077807702fa02bc040874d0fba07fc0fe811f05aa07ec01d855d03420d2c1688e9e81b305dc040803701de01dc0be812d015e003440c80d908de2b0a0c1cc1301b207fc0fe8121081e10a20bbc081006e03bc03b817d025a02bc03d8c130556003441681ff03fa048406c840f09ae1fbc76886fd09863b0427b884f084903be077812d98260aac0c140ef81b2121401b831f1cfe03bc3f780310a0a)) (q (ReplayFast.packedGroup 6 0x8bc149441d89a60be426a43e985fe08aa1adc16300b50d0e06f884901c10cc62819222861f005c590426384c611d404741538cfa054a124c249061e16542cb8b9a861f09245cb859d1a5509262c985990b362e82122c35b0dc908ce0678c9a827b0e3409e421987fa164c13b41998962164c29d41978e5a30da0c9c5e52065054e1d28500827f1cb41cf857b16b904f61a1866505dd041e2f18f3c81eb00ac78540c38d5603d42fa82c304bd029608787c4812700c419840918d2602361d98726811706e408f40738bca3cc2027c64f0999012e0b1814e807f00fc1f48e6a807f00ec73e84e9007639f41b18e830c92064a01dc1f7009637d401d810f03e609147388031027e49b44129233100a00fc0cc404b807e39ac1228e710076013c7248033009617542e883f300e610bc5c588090ea22ba40cb4073807e39ac025820300e5012e01f8e6b07e6004c7318115009e392401d82451ce207cc03180911c2217041198e991cee17f403c8dc7011a12442448e89012635b402584d70115024e0608163029e2abc64d86368123018c0278e4900760914738803f1cd60fcc182843f1b8e39dc246808c81170914738804f1c9200ec01f8e6b1b8e022c03680651cee3674670842f0fc9022e1228e71009e392401d803f1cd602342448491091a3a2473b85fb19da367400a8c7f1019012e6b6803f1cd6012c03680650115012e01d82451ce200fc735804b011a0054246808a811b00cc0fc81f30186368c210404f9cc6024408a8c6b011a00fc73583f3040a004c0318d6d009e012e1228e71004e00fc73581f703f21cfc3b08c2f00950246046803f1cd60fcc102801300c600ec1228e7103f207cc17880c11ada398c013811501220b5409281270296051c52780931b3a005461788f8812304541228e71004e013c58f408d807e0c7c735408b9b3a3b2c73b403b848a39c427b85050a0637d474a803b062a022c71985e3027a3a3a045c2690075013e00b82691c6500ee01f8e6b009e00ec039ce3316e2086201dc2451ce214146fa84f70076030455d403b809e00fc7358ae7082211bc1228e711c9214146fa84f71ada01cc01d821b043e046c0a9811d03ee07d40fc8a2515020b0420c810701a22a1201dcd6d007e39ac5738411011a091473885051bea13dc0fb81f503f200ec0458a250aa60362045c26108de2b940528a231b3a32bc6e34073811a00fc7358203048a39c401985031d2a14146fa83f303ea07e41788313061e398c5248261042a367400a8caf0122371c3b383050e86019c708404f848a39c4724803303f210bc02782f1018235b473180730492022c08a8e33046e1dbc10e920317b5013e01f8e6b0892013a0c9c5db1d1d022e1228e71006600fc73581f703f201cc7198203011a092411b821d05aa398c16787d70fba478c3b0841d0096122400a808b0325092601981f703f209246744073802e13ea027ce4900e6013a0c9cd9d15da371a039cd6d047638cc11b8c5115ed013e0c982451ce200cc21781f71ada07e40278e63022a091473885031d2a00cc57e84f7048a39c42818e950ec235b434c82451ce214146fa84f7007e39ac1f9889102ae018c1df873f00e600546ce43c9821e141c6148bb2849310b4027423380de08ca122c03f07da39aa119c11303ea07cc2b6824910cd065e36f80d8807f00fc046c1151cc500fe0468df5007e39c4024c6f701b100fe0468df50092392401f82330a063a5418a8245027b191439e4049827a35b40468df50bc23a3c0cb8025003207dc0fc820318a208dc02487610e7e018c1e48e7107ea22421e4c06303ee006401281f900920f243ff87630f7a104c4348279017a12246e3800b1c22004c03783f71ced00fe09e84f7046639c420f8d6d07ea009400c81f703f217942f08e331d1e3144448823700c600fa20fce490bca17847198ad71d1d08ce09e8d6d003207dc0fc8027086a012c1e4841e827b02346fa8163027a135c26d81251d1e0bb40cb413d811a37d40608abb02c613dc09e8e71098620948f185e51c66096402f842f171608cc72447698a06130a09ec197011a2c0c6fa408d8bca38cc101808d003a367409e8e7107ea3e6c57f413d811a00646b680010bca38cc08781f703e6141409f926d104a2adc6668e8e811b1794719810f011a35b4011877f1ce20fd409e873f00c6224209ec02303ee07e40f9876124da012409e823705e208cc73182fd1c9102362f28e330406043c3b48e7710f222c473883f5011a2bfe70880951cc522c608781f703e600c4282873f24da04fa3bfc023021e07dc0fc81f30a0a10d409f804b07921dfa43cc1f503f2018c036806f00d2371c7088d9d01f606e405388b1115e21e4054408d83ea07e47cd83051b3a371c239802901191da6060876918d639223b4c1431cc50fa62ee8e82811707dc0fc88070ec61da41f4848d092239dc74485fb011639ac00c84350095022e0fa81f9043633b41308d9d00ca005404543e983f207cc06183e910d201b4032842f1cd639dc3f28d9c95fb191457bce8f0bb63a0a574c0c11ada0bc4115823b18c638ca56bc2ed16192b360388be08e93193c1fc8748958b15bc2b89154958745842ed91649583201c40b832089b3093c26c48ed80da23b21e8c1c309ee055a153c2a706ea0f4255fc327026a0572155c3810555) (q (ReplayFast.packedGroup 6 0xbf418386952265046646b85d5001e1adc17589ab11a60bf447b905f2262067c08b81190ce105ee46b813f01da1b5450485d502f626ac46982fd060e23dc899880d0d2905ee102831d067a1a1c1558a070cae265209fc93b01da0ecc36e8a0302ea1b5450485d509aa0d2c0078203202a40347fd8ff5022a067c0bd8651027d05ee2ea8205203605ec4d5831d0d0e2a7a0bdd01b201a235c2ea82f105fe1cf480e417582e205d41af8385122904fe16e9207132a1f743e1882b0d6e2b4c32a8a0681db03b40bd8a0b075611dc333888903e621a42ea82050ba2080c35d88d705fe26ac18e812b103e05444c1833b0a1a0c6437286ed13860f5c2ae872f044a2654165836d0416247c85581730066245420a811904be13444aa90af054204fc30d8330844b081419d850d13860c740958203151e045c334891513f2165c3cf420b840a21a40bd866708ee235c17f89ab063a054419d831907ae0f4c40f898301da282c1d5888904061aec137832e82f711dc33380ed111221a42ea82050ba2080c35d88d705fe0d2418e881f02a20cec28683190dca0e5c1e983d70e5e1ae433b8a4d027a1944137823d124205ec4b98375121505ee09588d7040a080c197898f12ba0dbc48f811102f60b3c901841504be2534112820b0e8d0cbe09588d7065e083c4a48375882a45fa197c2d70e5a07cc1ba829f065e1fc413f8c949243080c8558503215d08f646b81f3040a080c4b8899d06ea105412f8959041238dc11e467782a21cbc2ea8677022e04643378708923f07645c683588cef292c007819d124205cc48f86771239292e4e7867713952486831850320cd1ae63b686b8910b333c3f846b990d208141a4831d103e11dc49086771316054419d850d139e1cc42ea84d10ba21b943068a5b06320f5c1cb80ed03e6080c35d8a8f082a221412f811906da256435c891e924321a42ea84d10692081418e81510676174428686e50c1a296c18c83d7072e207c23b80ed03e6080c35d89cb143e2624396876d151e1054442825f02320db44ab891d0d730a845ae8173199d0d2623b80ed10d2055c4a389270d6e24842a886b90cc628943b68348944b140c28390109243175426883490a06141c331901086934054285877f06924522442c99d0cee2662333c20510d211dc44286671242055c0a8833b063214341eb8a250406235c853841504be3cbc11d89590cee255a524d0a71453177c8964a258ba2175437285030406156452d84d12312177c85f49218a06142c2ea8205063a40944a384d1124e154435b876d0d71199e442847701da21a41028921063a199c4a3892706921dfc80649478cee19ec4db4927943e19f44d94667840a0c742ea90230cce141c3bf89b7230619dc26889b302362f0c526492382ce0362490c1510e5e449a333c20520460c1c8804663918210aa170c6510cc6199c08c8a09132a2454192837905c2158a480c2031ffa177c8134885941611dc076886901b22214450c16702a122161028203063a26ac33c8a070aa215642aa88f715ce04c481085e51ff921e61028c5b1f6d21262ae91f290770cfc3e147ff9416280425f8a148e5f10ac36cc55701b111de4348846865f0b5c16c819681db21a44a380ed065e24ec102831d125219f480e839f85fa235a197c93b040a0c74494867d226503b60768937128e24ec2d488690baa174435d812b103e055c0a8892505e20cec2a983a90a1a1b943768a5b0aba250c33b85371496228c487883b0a2244cc1018115098a20b43ef82cf065e1a9416e90b681db251c49d88690baa08142e884d709a20e7c07686ed127a12fc23b831d16a2143223bc93b040a055c494867d231a446c17e903a873f251c49d88690baa174435d86e5128a0e7c35b850d02ae24a41d2867d0e5e2284451889d0f1e11dc328865b0f86249a23bc50d1252251429a84d70baa11dc33885631202045c55f88d08a1b08143ff439f928a135c49d85d5040a19ac4a186550cee0e7c23b888502ad11de8c88205223e0c7482082fd12510e7e102815111a20c74469904081db24ec29a89470e5a16a44348205001e1aec36c8141073e21244a186771496228445188a70a1a4a24487878f0a7a249c076815111a20c74469833502b903b61c682030682045c17789010ca207d41b8859710a203b4270807f08ee0fec24389329093251c00786d902820e7c396893b10d2081410186b7027a249c1b688490cfa24a418e831902a20f4c1eb8a4d0ca209bc491803f02c6235c35b82050406097c4908209047b08f47904849840604f4493800f0db205042ea84d709a224ec434884902ae24a4164902b231a234c28288d1230a0d2634b8348909321a41028849063921a663786b70baa1a6443c83d310d1285e2cb8593122121e66378a1710f1288e05f861b1f95285e355870891631adc43448919452186665e861b0c3228623e1c2030f8521e663786b70ba217543728699075a21a6175884982a220362ac80d8900b1ccc3988a168ccb19947dd47ff875a0c62029c3af00a51f161df80e48eff070c27b88d30276238a3b7c03324451d8e39687618b620662368c507060e26aa332cfaf1f6e3e9404a8fb88b8317948164599a0021794817457b850e151429dcacb02b9072e36881ca8a03193426a44fb85da049a216c07101f62d9220fc2b5076a) (ReplayFast.packedGroup 6 0x2262022c045116a254c46a419b87ba0f54071888903360c3406c8339099e1704550870883370f74071819b0e122a8406c430d8d6e0f9442785f5065e190c211888907ba038c2ea82050d762bc431180d903ce14cc2a785c7115a05c40c785c1047e1c24240866f066e0554457830d11ee226c133430d83ce07dc4618a07140627b418689e0918707dc1028267143a16644d989af13460c36398830c915f055445748ad82ca2972427c88907ba1adc1ea80e3115a1c240cd85c114ba133c32b884f0be122b645685d50d6e0cfc33788b781b222ce2a785ee915f23544a7895511d203b2456c6b70be122860688c8c8dc71b8c06c48998d6e17d2444c0d924721adc09086e38a9e17d20cdc3dd07aa17542e886e50dc6066c1af4869903a047a2dac5b511e107f62ea85d103fa0aec3728391015d021e10192508107020c0438964903b17542e8818f031a1bb23f7c393023d1ece10280db05291ea610283b7190d1e7e3cf8927140d1e7e4a38a0b0cf226aa3bfc3b7111d163e10283bb0b1d15ee19a857a8e7b0c5c397c3390be116d610188f711d616d446c46fb825600fc37d89e5109a23ba37dc6fb11ee23f447888fb0a6e0c3237dc84d140e27cc508853906191ae600786d30daa068a2dbc04115b9021e04185b71209020e04380830d71021e457808712211b7645e82c9117d17062ea85d1031e170235cc8c30b6f16dc04488b68ccf080c138866713e919de10282030582014412f4671840624144678a468ccf080c504896f0b6a276a32bc5d51515187e10282b9052505960b28155066e04922e0c18d0dd516d620c8a468b3304d40764563920e158c4da4595a30a14148c645638ac616743d9458f856a0a4a291c523124a02dc4594523817e02d445c4507944a405209fc2b70521038e071813f09db03641b9c55902da0462133c8ad04ce4444282911a84cf141c285910a847b0bfc183899a827f1b6407140ed840a22b44d3901c81c703b4071842b088203ba071c13f0682038c170815704ce13b4133813f0682038c1708157047a0de41b985ef01da04fc1a080e305c2055c815902313361f6c51d8623094113b633d901c88cb21b406c4267827e238c1bc89b3066a038c29c89290b560dcc4d085f50bde0b0c076834105c2055c10180d90ab611944d28a8d0c4625d439484a7074e0f54058874103ba00d413387ac88cb080c20c8fff0bc640e427685c086e70de4076813f0682038c17081570d760cbc23286d30dba0364299854f14da148c47189b3135226d44cf833506e6165430f45238baa19ac10288ad0b32163c23b852309b60bfc81b4599a0520bfc820446581c604fc170834102ae0cbc232458f93fa1fbc33d881c88cb0814456901d13360bfc23289ae88ef40ec17f902488cb080c06c854f14da26a425f8598873b0814007839c86f30de406c439d85260a5415b80de86f31adc1bac2030693154435987f6868317545328694865f20a406c42e18efe234c468413f827e1adc19c83370676095406c42cb905217d212ad2770be90896492813311b504fe07683b9040a0c5c18c81510d0e036408dc55702d104663fc85f481c7038c45080d8822f046c46b40e3927603b42ea80e3022e1c6c17589ab0d2a0464098880d11ed046e12a8fbe823340342ea811701c603b438d82eb0d2a26ac08c89c31276080c35d82c9132a04f4504813f02e6235c48a82f3023504fe10185d5022e038c076871b05d61a5408c89c313560b244ca813d141224ec00786bb11ae3fd4179819d023707cc101838b05de02bc08e8651053a27e42ca8464822f046407682050d760c744d5811b140e04fc3698117044a08f646b82ff2039089635d81190236281c076813f0da6240408bc9c314120dcc102831d135624ec2ea813111ee2934328822505c227e43388595022e1bec48a889902e61ea2112c205063a05d61cf89aa827f081418e89ab138624ec0078a03034a04fc0ba823c8237081418e89ab01c604644e1893b01da003c112811b0da6280c0d2813f02eb05fc5c0411b8d36081418e89ab13861754504811b132a19b4164865702e9046e504893b040a0c744d5813111ee1a6c4e185d5001e046c13789f90cd6067448a865502e62e0483d42258d36038c08c89c3127603b4007823d0da60b2c112826f033a243448a422594121a6c2ea822513290b2e102831d1356270c49d800f05922654137819d122a05cc0bd426f8baa080c1c58a9b05dd08f6102831d1356270c49d800f1406069409f817f02f73fcc17f8ff881c724ec08c89c3073a07cc07683d507ca0c8c35b8a0702f623dc0718995066e0cfc469895504de08f41b7837312d22824155c7790be109be10282a1055e260c4e88a04847b151439885b481c705ec47b86b7140e1cc41f283d5127604644e1839d01da08141b6823d063a0ce433a871912aa0a4c4c182a101c508f616a817b11ee1adc5038119138603b42ea89ab11a61a54164813f0da62824112c66d152105ee35b8a070232270c07685d5040a0cec1a089ab0d2a2654164813f0da628243368657205205d68818307232104fe4e1893b040a003c50181a502fe41f47fb830720a5046609f893b01da0ecc36e8a0302ea1b54504858f040a1aec0bd8119140e082c4d5833d062e0aac191833b132a23dc1bc85450355082e46b85d505e2)))) (q (q (ReplayFast.packedGroup 6 0x3ddc0718089085603b406c81190aa205b405b80d10336029c02d87e30be905b6044819b01c608140f081df02aa129c2118318823310ac076808901b2066c07185d5040a156c08c81e103be055425384a3063215f438c86ad152904660cd842b01c6081405b81e3062e0d04053819b01da0224071842b016e034402d87e303c617cc0be86230e5103b606c85570231029e06c80a701da156408d40ed81c6029c0ef808901da129c0f080d9033608140aa83190d62108a076c049014f036439d80d901da155c05340ed82da029a05bc089001e128c2be8a82814f02dc0448c6902e203640cd80e3040a003c10186bb023e04842a884f101da0bbc3e1832f07a60dac1c681a303de15f406880a7072a3dd42b181b5010608f20b6c0b701b204662ac855310020462076c19b0baa0814637871b062e1a5205bc08901b2066c07185d5040a20740d083bf015e03b42ac8923062e07bc34a87290c4602dc0b687f881db038c40e818d031e022406c80ed06ee1bdc0d540ed81b209142a7855501c620741df819b034202bc14e818d031e022463481710baa081435d81df01a2036c18b86950e522b8c3118395100a07d40d780ed11ed06be19a81af0b3225a44e1836f073222120d7c9ab12be267c4ba89b1135e22f44d4836f0736167c2c584bb035d03b62ea869511c6082c076423d847a099a0fac1f903e90916071881d077e066c2e0818d031e022406c8205040610ac0d581df062e09142ad8271827a0492122c3bf0baa1544559872903fb188c2f741f583ee22aa0d5c19b01c6129c1bb840f032f0cbc0aa40b781a2036c16340898336038c10280b703c6077c18b8197011202bc33483410e51022606c80890aa21564071812103430e4c2e0419781b202242a8855901c620740904089840a038c05b81e30336077c18b823f18d205c406c85330d76065c0fa81a1103a06ac0578acd090a02245038915141627b44b483cb13c106ae2ea85d10e0209120d0c1f5032e19442ea820501c602dc0f1819b03be0c5c34a81e718d2036429982030d761ca433480af03420dac380818f0cd6154c2a781fd04be20cc2da86710cce16741ca8335035507f60cb85d501c602dc0f1819b040a077c18b86950e5219a405787010dc619aa0fac1970baa081407180b703c6066c0ef83170d2a07d43948669015e0e441c4866c83eb038c05b81e3033607f40be85f0832f175410280e3016e078c0cd81df062e1a540f38c6901b214cc2e886bb04e21e7c0cb81f502fa18bc1598891238621f481f417d8baa17443bc82bf02fa1b920fac79f03e9065e10280e3016e078c0cd81df062e09c43cf80d90a661aec0cb81f5940e26ac50589ed06520e942d68a70832f038c138881d040a02dc0f1819b03be0c5c11f8c6902e2036435d808909021214566868d22fe171a044c1e7040a175434a82670f3e14cc00780ad0a0e1ae404180cf032e25b448e808913c9065e00780ad03ce081413386b90a661cc4194819712ce24144ad896512e216b40fa83a10c3612a42cd897a832f079c1018a47032e233c2ab85991199065e0fa837b0112277c4be89e90b5a0e8430d829f032d141e4d989a5136e241c4af89a307971cc42d684a9079509c62ea820501c602dc0f1819b03be0c5c34a823f03ce31a40b8800f0ba21aec394860f0b8219a4057836b04e20e242838633019e029c2428083036a099c11e8563136508f611e86b99eb20bf47cb41b5922a28244b481b513c1141e13880e3016e078c0cd85d5040a077c18b86950e5219a4057838906d605f430785c103ce31a40b88af1072a1cc428389ab122a28244e1898312d20ca40fa859d07320a7c06b450798d2079c07180b703be08140f1819b062e175434a87290cd209c40578389072a183c1b585c1047e05c435d82670a0e158c33d859585fa16522b1c907136a257c2b181b50caa268c4d4831f0901141e2ea869503ce141c80e43958baa1a541028a071366099c11e820b203909c613880d9072a1a8e2ab85ee872b038c30785c1023d09c6071819b016e078c2ea820503be0c5c34a87290c1e1704334817d015e0e541018af104e247f48f44669801e17441448c328c1f183c35c40b781b2038c3348377016e051c42740b7833619a40718377040a0efc0aa83190e321a1c38486d51136036405b84f10ab502de071866906ee0554102819b077e0c64343812b0d7608fc33a87190e121b5444d86a313e6281c14a88990ca231a40b880d90baa153c33589fd0c862af422282c51422120446584bf0df602dc6ee46a38ca219d406c85330baa1a8c2bd887511ee23c441085a70a22144c20c88eb0a9e19ac47a8abd097e23ea44dc20314fe190a44cc9890af6236a443c27f11ad1b5610286690336038c1df837702aa0c6434380d904061b5445987f68dab038c334837702aa08140cd83bf06321a1c402823f02e2175435d8651113219ac55e86d5110e121437d4899840a0efc18c8687116d1c2610286690336038c1df837702aa0c6434380d90baa240c38447858b161e12384c0e3023e17040dd87088cd3036433488698d6231ba334c0e3103a03640cd85d50ba2080c197884f03de294c1e986e511120484434866905dd21a643480e29113155c1b9484f82aa1b7c2ac8168865f081454c430d8cea15643d4879e8337066c36c819b068a) (ReplayFast.packedGroup 6 0x15340cd819980b60dec31385ee816f00d402180470e9e2aac45a40ad8516020c06c854b016e15240c8854d0a66003c2e880ad12b6262446d8979066a06644be8481090e116403f83d9117212e41548cea8333020c06c8547015a26042c9854912f20ff42a688db0a96262419a83510ca22a8413b8035008e2aac4a540ad85160d442ea808301b2152c2a3866b0e0202b42a683450cde02dc2a481910a66194435d8377067e2aac0d7803500b60b042f78643015e184c3118397056e0e540d583ad0332259449989e513d226f414f81c90e6209920ccc19913ba287c10c8a0083331cb40cc892f12c627644dd81c9053e099619a836f04c906660cc8943126e086619a821883331cb42d881c90332228c4fe890f066a1aa21cac34511a223ac47a8b2f11fe1d8447742b78142121a0d5c2b302c21e2c564927b10fe06ac3548a1e85670c9c19a89b28517020c06c854b0a9217d4145808301b20d442a585d50a8e19bc3358701090615242e8833f058202bc2f78ba90e3a18da145c08301b202b41a8854b0baa151c337866b0e02120c24280b10206152421481910a9a13dc1028279052a2ab415b813f0516323438e82b3072a053c0d781b9046e092c05088d708be179489b84a12271117e46b82031ff6411423881c508bd1286246823c892741cc2f2904688e3080c23890c31ffa0c1c4d14485810603641a8854b0baa151c337866b0e0215242e882030bde17d443082c3175202bc38e8637051e3f242ef8fb4890715242a6854b081f016c0cd43cb8bbe3f221a2c1f303ee23420b6c345067e05b21ccc399100619544cc43b189a62daa1ccc65b10050e562ea872a8723081406c851b0a3a0c721b9c33906e50e3e4c9861b12e50e262d881dc86f7081406982948527081410182b504be0f541494201948a08021bbc0830232020c1b9c1770be90d7e06c851b09410d460418177040603642a3854d061b1fdc163c86102490afe2f18fcc857705dc13842b38a961534349814f16d50aae49489a5017e25d2138c1190bdd02de2d080b7010603642a3854d04e106be2a681ae84e3027c090424580b6068211ec03306a106ae0e48711128619e4494417d894e047628d80d88203064424140b38a4624d446280b312fd02b606c81010106151c2a680ad01ff063c09040ad810615242a580ad01fe02dc2e8823303da2abc31b83d7023902b605b82df010602dc07f810302ee064406c8101001e17442be818f094a128c28e8a7702fa1d643188779090202b2080c0ff016e020c0bb80d90a96040428785ee8203020c05b80ff0206040404180b701fe040c06c854706ba06aa081c0d90a9a040a105c6b70bdd040e08281030582080209fc205027d06be2a38120835703fc2ea85d103da2abc1d886ec81ff020c06c80ff0a9a152441981aa81ff020c06c85470baa152c07f866b0a9a080c0d783dd0fed06be04180d90a8e03fc2a681210b82070207fc1af016e020c06c854901fe0efc2a5820b071a02bc16085f48417020c0dac0d90a9a151c09241af816e020c06c854d0a8e0f940848201067e049207fc08301b215242a585ef016e06bc07f80d10ba2033c31b8642835f020c06c81ab8a9215342a585470343066c09240b78106291405b417d912a17542e88a5d16321b9205bc083023202dc02d817d03372184563417d810605b617c81248233152c06c40fd81b2152c2fa40ed80b62b1a071c2fd05fe2bba05bc177010502a610283bb0525022634485f481070814071819b01b2020c2ac8089076e1ac418c4083810603640cd80e308460cbc05b837301131194041808901c617542e8857502aa02a205bc4650106022406c80e30baa17442ab86df0aea02a652e8b19010e127459d40878ba229743ae81ea8107036443680e30336036404180870cea04ac04485330baa02a41df8aaf01561a5452880b701da153c27881190af603f44ec41198112038c05483bf0baa066c06c8083010e02ac34a8a51023202dc07684f10a9e2abc33a812b0a6617443758581089e15ec0588a0713b205b40ae878b0f221abc3ab817d0f6603444c488cb0972010c52a417d93b227cc3ed84ab0b4e124a0b6c203065a266453f811d8c8617ba08cc35f070a0e0408f40fd840603f442b811e81fb0e4c08e80af0382266414e80fd00fe28fc46540ed81c60efc04485d503360364041808701561a545288675025614cc10187f70ca219ac3698119142227f42c58a070b3e12fc0764119866a14ec23040b781c60efc04485d503360364041808701561a545288675025614cc10188f7016e153c3fb88f50ca219ac36988fb0b3e12fc2c580ed8a22137c9448838816f0efc2fa8aab04b617bc53080ae81570efc2ac8687099d02a6071819b01b2020c4348087865e213a041c0e301b2022458c85d10baa297437281eb07a60f5c1db86ed016e28ec0768b2b24ea046434c8083010e02aa041c00f040602a413680831f19046652e8203061a1e7c2a8827081db29742ea81eb076e1a641dd83d721d2036400785d1068611a45378643112245d4186879f0aa2048205bc0e3011229742ea85d116321bb406c886d0b01029e4d289750c3626da044c0e3011220741df819b014e0e3c05782bb0b821de406c80b70aaa17ca05bc0e3011220741df819b014e0e3c05782bb05561702044c0d901da)) (q (ReplayFast.packedGroup 6 0x68404180b50aba04fc155831b11ae0bf44d2892902fe41947d89071091a1b0c33689b7038e0ef218dc2050d1d0aae09f85d50aba135487481a10106174446b82fd06360d4c3618fb105561c1431b898b110e41aa18dc13f0342235c17e855d21d2020c102915f1fa241c4155817f063a24d40e3848d0cd904fe0d080831fea0d4c80f40b588b243a40df86651f4e1bec4f7893d016a232409f80bf130904fe10285d1052a0c6c2c3813e86372ab41028aa30342020c04e8203063624c40d882ee8ccb06fc04185850cc91afe1a98fb08d3b0684041906b06a645da112c22513051a3e19e8b608ccb116487480830baa08142e884d513de23ec49e8131135e0cf43828b61142a18dc511898488b306fc87480830b12027422c86408cb7020c04e85890c832714249c08309261a3c8384493958a020c34e4459810616240d0845906a6457c8b4901f1fa215b40e2893c88b3235c04185890342081483390711fea41947d8856b05fa27bc49e89af017e0cf438b442d8f3e40720dfc083001e17440df87fa881f234c17e82e115f10d8e0d082050cca3fac7ef81431f5506fe06c85d1001e11a4414886d035e139453e81250a9606fc064840e842720bc4d241a189260d8c13c82130dda020c00785830342116421680e501c2036428c81eb07a6132606481ae885b1bb410981a108b20d8c04185830232132413c85d50ba2080c08b8637148a036454e872507a60f5409282ef0cd613740d741a18426020c2c185d501b218340bb811909920684041809d0dda084c2c184c906c62a7410280d90a320c7413c842d11ca43a400785d108d205dc08c85ef0c460f0432085f50baa183412e805b015e040c0df81ae885b1bb410980830b0613241b18a9d040a036428c831d0a2a1754306800f0ba211a40bb811904f202742538721057617dc2fa862701a20f0432d842d14f9196e10980830b0604640bb80d90baa183426481a08c4f0814007820316ca016c32d45f7801e0f5c1628b6486c717dc08c8363010602744e580d9042617dc0418583013a0d8c4bb82050a2e14641de831d139e267c33c91328bef084c2fb80830baa160c268855101b117de041809d06c625dc10985d50bee1ce43128583116e13422fbc083013a0d8c4e185d50d22292c899436386c6124a1bdc5ef0bea189c149837b00b50d8e10986eb0daa1754041858309920d8c2fb46a392fa26041fe89788927020c10984650b05084e37686d50106027420e84930e021c2438889c514061bac895850322661a8c04185d50406285434886bf14261bfc09e896b0426265a351c6d50106027438886ed09261c043848a03083a44ac282900d0ba2003c23680ef0e521c740a886230ab21a8a388c41d0e211ca61df8aaf093a1c9a388c6d50e22417a38ec4930106175410187210e4e2c741ea871b8aa21ab42ac87f68e03020c2ea820514ea06042158117052a23044c28977163a1b0c390898a89271bb436a8083013a0814249870914ea091c08e87008927174400786ed08da05dc0c884f7083a122436a820309260814388912b21e6044c3b747118ade44aa384c41d0daa020c04e90750cda460c2b789c4883b175420e47018e42045c14a898b130a1b0c4bb45f78bca17da37dc0830b091bb604185d50dda0fac2c28a788ddb020c04e85890daa44a437689c50dd6177c36946ef888a0362376c56b0ae241e2375c203214d111e3f2844701b11b9e2ea860d0a321b962ba81508dab020c10190c50bbe463a2e6c4d50a0217341bf86368da744b45f790688d7300b441f469f8a4e055a346c35305a11a0e04187488ce303642a5855110a519b68938b5520c5199e068805a8cb70f5412f41a7834e049a213c083084d06a643881a88cab045444f418b8c9a1332025ccf502c6012c57a818b1949073e0e7842a8c871414377461ba08a183e2ef90688c0b177486045f7978a41822e3c307090117062ed85df219516d65fa913a8b43168400d80151e4516867b480171e09167e30280d88b3b0cd40af41b38c8e1c04336408183662bac3d1400b8102127400585828b33140c431458b8582016a2c0c4f7147515ee036874c894309e4005409381260c1c3d084a08ac70454281869e8a7709fc5ac87b90a750df6041837c884b070c0254421829207aa117c33f146d014602888df0025051603b80e4817b0ce411740bb8a9214aa014c029017610940a285c5246602f43a340bb8ac6202421080bf01761d2c8ea45638ea231fc05c91d4879307141e4453f8bfa2b6a29dc06b00523302011c0230dcd14b600b8f308a472eb42f7451b8f0e3f02283c6410be108be15a822f04bd137e18a815689b703bc34c44cb89b6130a094c53f02510f3e0fb83ce895314d43c2429b864e0a6a250c031122d120e2788ad8865704344f5417b890605ea153c32b054d10ee21d8a96890f01ac2654485821e317a241c12b170112060858b9e88e3044c341445f822617da1ccc4d707310f660378b86871b0fdc65842cf822a0b3a1c4c3ab07110dde3228b8886df0edc5284351857214b215bc01f14550aa624f84288517153c06c403b807639f2003c00717d509de08a87a484cb04445204219821a2d6a0e4c6ab0c8a19ac1c68b988357177c8ab419b8bbe3f62056c3bb076a053a041c0ad05160d442ea808301b2152c2a3866f0a92) (q (ReplayFast.packedGroup 6 0x151c05c80dc8267152c0bb8205026611b418b41338a9605dc28f888f0be902fe1e985470a9a020c00780b98ba2145c1af858308d6032409040b58106027405a8a4511cd02d6041809d133e0e840568159016a053c0f28727139e036401bc12b0342020c04e82050a66147428f85190a8e152c2a48583006e272c4dd89c50cf202e409980bf210a46c42b791a6826742348e2856f237902fe193843501c502e614d9107086a444205ac083013a267c0d0839f04063fec2f1901b017202d42f2900e8173020c80f8ff5013a40542b780b78b06271205ac5d507c502b6041809d040a003c0df80ad21d204cc173814102fa267c09880b5052a02fa05ac1bf01060274007813305ce02b405c90e9028205f44cf8131016a05dc4dd85d5040a03642a5818112ee2ab45be8199016e1a4c5138f108303020c04e8133017202d40e380d90a8e27042a581770322003c12381bf05ce02b4874814102fa267c09889bb034208140c08531203a107417f8b6d200a0ff44de41819396184c2ea86750d26188c4e482a506cd05f60df8083013a003c09982e7017205dc4dd8543015a43a40a082050e0a0c6c18e8689139e25dc33a89cb075216c419a817d0c2615cc06c88a30a8e243c4e086a50a7a19442e48567131d05f60568205063a02d40be80b8826702b409f80b909ee0684041820511ae0bf40998181052a1a7413f834f12ea19b408e831c8303080c0c09045026602b409f81a111ae0bf408680b902ee13dc0e38083048e19b40c886bf0051060609980ad027e068446b82fd021a02e427b81c7016a122404183c506a6071412385c522a504ce0d080830d1d02fe4bb8fa7110e406205cc1bf016a020c04e85d5001e15d41a2818104ea12f420e84d10aba2db414584110172270c0a089bd06c626ec2d584b1037e020c04e800f05ce14e405681a111ae40447d38ff5201e37e4019806b022210043a687430fba1e6473781870b361bd205cc0b50baa09d4268828b010610745b68411037e15d4056800f027e1dec0f6831b044a11dc05c893307fe07c205cc083016a10745b684110ef602b409f81bf034204cc47788eb080202e41a981c51fa102e646b81a104063ec482280b9017e215223bc1bf0aea02b409f81ed05e202d42ea827509a20a2c041841d16da10443bd81810cda24ec4f089d3080202b409f80310342043405a848911ae00a43ba89b888b30684041906706a645a21b1c00f0b3e0b9a13ac0ad016a06fc0c080d904ea0b7c25385d5040a0d8c34886230e3e1cf21b3c4b70b9d0d8e10186b70aa21ab43fb42df8baa1ac434a42758106160c0c081bf0aea02b40d0809d040a0c740f6813f138a267c4e1817b04ce11dc17f856f208507b646982e111ed06060df8575015a071c05a8083013a1754102800f030210ac13a80d9118231dc2688b1d0e420c743cf836303da0b9c469901c83db081414a80ad037e04fc34e8887044902b60df86e5015a02d40df8459029e07b41eb83d502ee0364450854b06cd02b605a81bf08b2053c0f683d707aa05dc05682030e820b7c02d445982ee0364373851f0a961164236c3390be911660e385d1001e020c2c1846b01b2152c0bb820506320f4c1eb84c906cd0e46019922d19d10d9e0df8842815b06fc1028aad015a07b406c8151029e147c18c41c7837e02d446b81c70dca0d9c25141c7816a1bec0d081c705fa116425180d90a2a0e442184459810602d422c81c703420bf437d85d5040a0fac24989af08da0c722cfc9c302660502236c5d5094604743318690838f1bec041809d027e071c4e24459816a1bec0df85d501de11642518adf09a611b409f865a88db175405a86fb01de128c56f84d311ae068404182fd039e1c14218c493135d101617389bb008622fa1e2c8d7016a12240d0808306a61a7409f853b1fa106fe0df80d9040641142a9855715ce0f1210cc1a10106175410186c30d8241142498a2109a611e405f899c837f06840418203037e2dfc06c85530aae2b9c2f2877a837f1994041809d138a03640df803b11ae06840888083013a15342a985570ab210ac4e189c115ce26ec4e584bf22761cc47e39149080a01ac46e843104321f7473784a8837f175430040bf85ba13ac83640b588da06fc05a81a1010602fc36a835322be3f44246859f16a91b5605f846d037e02d40418fb120ca12342cf866c8d7f007c3bd40bf810611b42c289ef0926020c2368585017e27bc0df81a10baa134c26a90710106003c36186c113ee27d4382847906d20b244c940bf93de11b40df80b502fe124c05f89348d1f1afc7e8446d8ba2003c23641758342175434c8157027e05d4282850b22cd06fe2e8800f037e11b623680b50ccb020c2ea85830c03183406c41bf8106161405a8a45010602742ea84d50c8102fe2ea90e90292135205ac083013a17440df80b508b2161c31b80bf137e1efc37d89c522ee45642b8906a8b0f08142e88295015a180205fc0b508b206fc2e880bf0c6e1a7222cc083155e0544382814e817f068404188d708b20d4c8af8fd1147a02fa22cd0651f62221c05fc48f12fd02d60df8083013a003c05a82e7017e0aae2c289c4817f003c041809d21d205044df82ab12ee02fc7e88fb10ae23f12155c00f0106027487481410636267c09881c78106404c7fa8571203d02d622c90e9037e) (ReplayFast.packedGroup 6 0x26fc01b80b50baa1a6c34889c30a6e02e433a8613015a02c40958159137603dc06781498db2054207bc5d112ee18cc15085eb12a1033e05a80ad0106027431280cf13920ac445f40b9806e19d405a86130106027400780b9139e1c1434389c3139603dc1b782e7029229740958537006e02d433a8613015a02c4041809d01b2054c4df8159137620a42c1800b0c8105662d3841905ea20f4289415383ee29740958731006e19d405a8613015a020c04e849d0c46034437d89c9117e271425d8367095226ec2a789c081ef020c04e80370172273c34389cb0e0a270c29b80ad016a1c7c00780f705d605440a980e501ba188c33b85f082a700dc33a80b50c2602b4041809d001e18b431289bf01be272433b84ad12a211f419940f7801e020c04e8141006e02e44e7868713961c144e18675016a184c05680b106460cec173836301ee0e9c4bb81498c5a18944df89c9095a173a07bc5ab03ba1eb43c782cc817300dc33a80b50c2602b405881a1010602742ea8205001e1c2c396804112ee0a3c05b89cb0d220f340a081f30b620eac2b988a3114e49ec48787b1071204ac18b832306760cdc3f882e7131e0b6c23040b781b21adc01b82030e35010638580370cea02d430980ad010602742e88279075218dc24e86fb01b227142d185731146243c3588083013a036401b86750baa003c4e586910a9a0a1c1734037816a02b40d08083013a17542e8820300820dfc4e7803712ee18dc1d480d9093a034429986fb117e27140fc82a3016e267c1e6832f13860fac19186b7066e2e9c4e58a4b01ee263a05bc083013a01041bf89cf016a174401b8637015a127437d89c50b4625dc06c8533075218c430981a111ae0bfc17982230ae6254445185e9121e1a9c4e5403780820eec01b812b03d500de041809d008202b406d89bf019e22fc25780b1001e00dc3d4832f0efe0b9c35b895113960ab42db40378106027402080ad01b626fc067837f139e02d430980b1001e267c1a180d90dbe26ec01b89c302a632a417a403781060274020837f139e0e940078149006e0b9a020c083013a01044e783bd0106027402089cf001e050405a80ad034225dc07280dd093a188c07786fb14f61c944e48533138a267c1ea83d7054a16941cf809f810602744cf8977074e02d430980ad01620684007820303ba1eb43d7878f0fa60a0c179822312a219dc3a0852f05cd01060078083013a050405a8613015a02c410285d10e1616c41d580b70172267c18e812b07121eb43d787b10f1e1f4c4538715008225dc0728631093a1bec06c89c50d7a27343bc8961053e0a0c04f89c302a21564525409f816a02b406c85330106027424e86fb138a127c095899f001e080c27b814b02ee152c28c82e70322272c5d38451066a057c3e38bb88083003c041809d028202b40588205016e02e44cf831d02560e243d6878f0f620eac39681f3016a080c1da881f05120c64447814b07ba1adc19b895105ce272c4c785450b3a0a9c3da804112c2242445f809f04d902e6041809d0cfa19e44e18119139502de0078083013a05041d585b1016a184c05680b1034208142b988a70f620e24095831d073e267a05ac0ad0106027400780b51386056405b89bf01721c844e781e902ba03944cf81570cfa40fc30a8c9d139107a6041809d01721c844e780b5138607a4525867d0d6e0cbc4cf41e98172020c39080b7013a26fc05681e903ca45d44e787bf0c2a187c4e441e98172020c390809d016e26fc0ac903f03d60eec3df40b98cea020c04e80b7137e02d405680b10baa003c0c089cf0d321a440ae83b702fa051c17381e90466107c30f88bf017225420f4c083013a02b405b8181139e02d44e189bf0b4e02c44bb87bf075215cc45281c790460bd446089ba8303020c00787270e721f1205bc0b5016e0d04041809d016a270c05b899f0e42273c33e884681ef1cc416e82d903d102de0ac8083013a02d44e180ad0342081400782030302036c06883b702fa25dc45f8727028e0a8c4e782e70e5a0ea405b8319111e1adc19b895100b2272c525898f0082090416c8f26816f020c04e80b51386003c0c0817d028e0b9c29c80ad01b625dc1db8727139e0ea42d480d1117e0a8c0ac80b10baa19d458e88c1137612e402180f70ee60f3c93d88210e26144425e855f016d060604180b50baa06040df88b1163906fe1028b5306390606041809d016a270c00781410b56056405680b1040a0e5c1e983d507720ed40ee897701ba28343d888a703020c740a8867701b2155c2ac85f48303273c39689c30b5607cc04185d5040619d458e85730c2e27242f4837712a20bbc38182a1131e279c5a4417d840a0c742ea8a5d076e1a4435b831682bb003c07283b5073905660958205010602740d088d705fa267c18e80b50baa036458e86b70ab20bac1db836282671ec41c440b5816a036205cc9c90082185427140b58106027405a89770a9a152c2a4837b01060274007854d05ce02d44bb8739139e02e44cf83a5006e17542a586930a8e02b42e8834316d608cc269839d0b0a0f4c26484688173020c04e80b512ee0ed409940b5815a02c4041809d040a003c05a8705079a273c0a080d90a6615342a582e713960cd405c831d02560e243d6878f02b902e605a80ad04f2003c1e680e501b204cc1e980830a9a))))) (q (q (q (ReplayFast.packedGroup 6 0x77449e80d115e6232205cc0370082116401d800b0106175434e86170576160c05c88c101b22c742a787210ffd02e602c808301c200da02cc0370342020c10180ce8083020c2ea8041006e020c01d80d9083a20a45b684110ef601644bc83ff12f9016601b80ad093a1a7406c88d70342020c2ea82050c2e01142688a9d0a321c8409f831d05fa26da022c4e501b100ee0058037010602e401d80d9083a20a45b689d713c610443bd83fd09ca27ea020c6fb14f20faa01dc00b006e02b4041803b0cda29d437d80408077235c0058987006e02e4022869d04f6016401d839b015a068404185d5001e17442c18a0f0926036423580f714321c9c394872107a60ee406e894101922acc4d8817f123627ec1798e1506e2165c06b40f7806e020c36187a701c31794544877a8173002c01b80ad0ba218cc4f8869d0302186202cc00b006e11640d080830baa05dc5028503008a02e41a9805922f902e60bb80830baa41bc02cc8c1163901160568083093a160c020c493141d002e01b80ad0106036405c813f00b20104436800b0089033e5bf9044808b02fc02080370106011402c81e70cda02b400780e50df6173424989d5140610644f740bf81b200dc04180b5888a1b4c04fc5dd0ef5010601b804500b2003c05680e101ca02e409f80d9008217540c08691013e17d436f854f02ca0cba04fc77f02aa05ac33b4059801e02b402280e1058a00dc05c813f01ca079406c80410342020c2e8854d0a92151c28f83cd06fe18dc34e80a70bea0b2402c833f0fea02ba02cc38f1339011601b80b9027e02b406c8041001e011406e80b50a32027a022c489006e02e409f80ad01b2010446b81a10106080c0f28795017e127424f866d0066011427b8549032214643bd8459022a16ec9114045806e020c33680ad01a212242ea869107d6116408d8155065e1dfc02c80f7019e011207bc0370342020c4968f1b1e3e002478e40bf806e02e409f8041017e03da086c77f0be903de06c811b0106175458e80d902aa0cbc3bf80e78bea033e2a78164817f03640208549175902e605680d9008200dc04185d5025617dc05f8489017219b453a8adf08821bec0e785f509a6153431380d1016902fe46b81a105fa04ac01b80ad001e03940438a5d03d61a741db80a68173235c0d082fd025602b406c80370106175400780b909ee141422c84d50c1a20a42c280bf01ca05f41b440bf815a04ac2fb804101061754102849d163a0c742fa81ed01a2189a05cc8d703420bf408680d9008202dc2e2823703860b2c05a40b785fa0e4205ac0ad0082003c072848901ba027c01b808301b215240c8877b016a02dc2a681a1040a11642c180b9029e04fc298809514ea05ec21840b9815a010400780e50912037404f8037010603642a481910ef602d405b84f7040a0bc418e88650cda235c6268390816f03642a4854d09ee00dc0d080830baa0814101811d0a3e145c349866d027e11642c182f1021a00c404a88d702860e44911823713fe086402f8f1e816b020c056800f01ca036402080dd013e188c3ca80bf0e41027e04185d5013e188c58e8720813f036401b85d5040a1a4404f860d02a204fc18e81ec813f175434880d9006e02b4041820511e6127c3368175037e0c741ea81510aae19dc2fa4041813e00dc2f480830baa03642a8854b0ab215540208ae709a210ac02f877b08b2160c33680b70a0a02d409f40b7806e020c215866d0342280c50589d30d8610d44968f1e816b1adc06c854b0ab21ac40cb409f813e0364055c0370106175410285510a9615643588721039e13440a8866d063a05d204fc5e9006e02b40418205001e027c072849d093e188c338866d01b2152c2ac817502a21ac418e409f815a00dc04185d101b215442ac855500be2b9c3bd80410c6e034402285e5122501062a5808301560dfa01bc0ad010602742ea800f016a00dc02080b70e3e02e406c809f1392188c0728a5d0a3e02ac24b409f8106027401b85d5008202d405680b901b22acc4e08533133e25dc1d086750162068400785d10c720a94319849d0df6271446b82fd0446254406788bf01a20b040a085a503ba027c3d686b7067e243c4e5853d131d033e041809d0082267c0d080b5015a02e42e886390c6612742ea8037016e036455986fb11ae0bf44e2873313821c7c33a800f01ce07e425d8b650952147c4e140b98106033c01b80b5016e1754020871f0172125c05580d8819f020c04e80b5016e18b44df80b91386169c01b85d500821c7c24b899f0c2602b4058800f02820e8c09d81dd038e1eba05cc083013a02d405b862d137e18944e484ad0e6600dc020899f0cea184c05680b1001e1a144e58329017205040f985af074605dc4dd83030a8221d443f86af141a214424a81db089e158415540b98106027401b80b70d0a272c05a862d137e18944e484ad0e3e19d4309800f019e10842e782e6816f01042ea80370d26046434c4041806e19d405a8613015a02c4041809d040a003c05c83c7016e272c07b8705079a273c0a080410b6225dc2b9828f1146229c3d8838902560c5c19d8aeb05cd03de05c8037016a020c04e85d50d361a4407b8b7d0c4625dc15289c881ef00dc05a85d50d361a4438f80b9015a020c04e8205001e03dc0be831701ca0ce43128951055e272207bc083013a) (ReplayFast.packedGroup 6 0xee021805d006e081402d917f15560cf4044804300ba016c8bf83d701060f7c1b08205067a0b0c14e8aab0076023401b82030e4a01440508a7f0d660362028c05b001e016402884050592235c89591330da2403202cc1f512ea2684471899f136e22f44d884b9065a0e6c1b6861705ed010e02e8037010617541ea86b70672011c19f86950e4a1e7c1058351013e016c0508f3f00b202a44d088e3008622f2054c1f5015223dc45588fd11ce0a8c05540a98baa1a5405480430546274c4ec89bb01570db410b40a9918e1b7409a902a8143016c4c6899111be22ec0218050813f017419f800b04ba022c2df40918016020c0078667093a15fc0d2408d806e1192044c5d50d321ac4077405d86f217d201bc0fd148a036401b800b0a96151c3fe812502060cfc02d8aaa8083002c007819d0782010202cc97911b6010c45c40378016020c1028203006e0c7419e87050d12015433a8a4500b20ce412f80350182199c06c86a10a66151c28b8c910fee19441ca8591143e250c4ec89fd0ec6279202cc205006e022418e403780b2080402c80370baa09c42f48b3302461a4a02cc11900ba2b1a01bc05d01b2152c01b8ac680a3081451380591e5101060de80ae806f03642a6854b006e09e404186670bde010402883c1010f188c390405181b2152c2a6805f106600d42a385330162002c0b883b3036a20ec3288a59072a0acc0b0878b1592283443f86a9143e2d8c4a1404181b2153402f805d04b620cc33380350a8e152c29980b10016020c0078725015e0dac0288381070e0e140cf8087097a15e40808249008223d41cc83948083002c0b882b3011a12d4020890680a3017406c854d00be096c05780830e4a20cc33380350a8e152c29980b10322002c0b8800f0d420674139838b0726021c25e8579020219cc02882b3011a01044d989a90f9e26d2046c00f128609343e7894480a3016c02f85d7001e239c47588e311ea01441fe82c92249021e041853114ea15fa02ec6b702da17d202cc205144e24e47884037806e235a02ac047075a0baa020c3a30262075432c403789ee122401b823d046e03f201dc20504060ad41bd86b704bd00de46b8083040a010401d8a7501b2127c28a811d087600dc56f854b0a9a02342bf831d0cce20cc02c8975124a04044c488db131604c433c86a3206d011e041805c8083010404180d90a9a015401d8a750a2a00dc2bf805912f2236c4ba8a27008e010c4a588b9058245fc02ec3d507ba0d8202cc08301b6118a01dc0d90a8e15342a5803b00b225dc069824480b3175406c854700aa14c4269800b032a06ba02ac0d90a96010401d80830baa1a4c5be897703fa0242020c08300820eb41b083dd05d500ee1a5803b00830104102833d063a1a2452280830e0a036429985470a2e01541bd8205063a19d44bc898911b622e419a84b9008610da02ac0b1001605c4041800f01a603440848979131624944c086a1033a01fc0508b630afe25f435187ab089e12c42c9881b08f50106102831d0d12291433a80830e0a02c400581710cce017c1f782f91312236c4c5892512560cd45b181d30d4d00ee52280d9069600dc808854b0a8e00ec1bd89748077091406980d111b604c449240378016020c1028a7501b2145408e857f0a9a0c7435080db01a2199c4bc88db12ea22e40218a268017020c10281a1015a00dc46b800b04f2010424480d300aa04fc17e80bf00b213dc41b866d01b204742a6831d00b622f44d088e3008600ea02cc0bf11ae068401b8055027e0bf40058041091209e4041842b0cda20dc282846508b1015600580ad0082036c02a817702910156056800b0082034c244805904f2235c01b808310ca19b402a84f7047a08dc11d805d00750156056800b0082036c0418b7d0baa054440f880d0d2100ee01b81a1010600ea020c0d900aa002c0568041051e235c01b81a10106021c214866d015218942f480ab111e027c10982fd027e059c0aa409f810600dc3698191013d02ae2ea86910d26147c1f740a98106174431785ef0d621c92043c0830baa174410185550bd6112c2a4862f017a125a02ac0370106015435b85f5016a036202ac04100aa021c06c800b015a0a3c10280a90bea152c35885590632133a054c5d50aaa1b7c2a485f1065e18943484055801602b4020828f040a036402a8319062e147c35881510aae17d202ac00b11ae00dc0d080550a961ac42ac881f081e04fa02ac00b006e020c2f885f50c4a02e2020c00b006e02b4041800f0302010415c861f01520f4c1ea83b501be036405580550bea02e62208177105205d433640558016235c01b80ad03420a4c33b8035029e03ec09f81c105fa07b448388e3136624a42a3837102e61fcc4d44041801600dc056800f017205741ce80df07aa01041498677029e015409f80d90bde152c0f640b98016163c020c5f1118217ca01dc92d1e31002e01b80ad0ba2002c01d86330d3a0604448403b806e02b404180410076160c4c28493017229d433640b9808200ec0418583130a03642998059006e1164244800b11ae068405c8983106e08f42a6854b05e608ec46d80e3131102e625f89810a9e15442f7403b834200dc0208459022a122401d88d7015a02c4041839b054a02e4309849f093a19b42c180330502124c3ea87d10f9a488c3d8885f09fe)) (q (ReplayFast.packedGroup 6 0xb040828145008e0be43358125067e1fda023c0830baa05441f781ed0d2a40741de879e801f002c021803b031e00dc102800f0406037c02d805715262aac0a780b3067e049417c81ed1f4d00ee023800b008606ec02080830baa003c10181a500760dfc1df80d900a207bc28f8a9f02aa195c05787f70a9e01542c5805680ab002c023800f034a020c01d837f077e01440f780d90a3e010c32b81bb015e141c3934051810600ec0058047001e06941df872701b20dfc01b80430376175433480af00a21a545598549058d01460058043037600dc041803b008e003c0d283bf0e4e19a405780d906720cdc12a403b8016011c00781a50baa014402a803b0d221a4c1b9808c80ab002c023800f034a014442c80d900aa0234043888301cd015606c80410baa080c0aa86df0a8e19ac186403b8016011c00781a500a2010c0dd8041006e081418e80d900b2079c436879f0076017480e829d07ca015413788e31366267c4db89af131a07dc1ab405d840602bc02e901d108a439a02cc0370baa151c1d840518016010c0dc804107aa0f5c0f1826f01b20414092854f01d9011e0058043037206ec01b80830baa081400785d1031a06541b0846307ae0ecc1d680e50c6e1a4c0a781050166011c0288fd31f7a0bf47d5404381b2048427884ef0406010c2f285c12279010e10185288083002c041800f0082016402f804301b21c94040819d0112047c23c812081131754102854d0d2a0cec0a383168103020c26e405d8baa1ad2021c5d500820224349805d0102024401b80d90a92002c2a6809f03be161c0958847006e174431b8043022e028417f88d6814300dc04189a511c626cc4db89a9134212ac15987310b5a04a426e8906813f00dc2ea869300162dac07f84d280bb027c04480410f3e02442ea84d1006e079c349808100b2017c005808301b22224090818f203a00ec02a899f136e26a402e89ae807700ec505409f8112213c06c4091810611e406c80910aa61fbc38140918baa120c06c408981020164020808d06721b8c044408d8baa081418c82eb029a1a42044c0830baa0f7419b866f0e05020602c8083001e002c02f84dd0339017e04187ca80b3020c1e9870680a321e41808fa6808f00dc0538fca8087262c4c4867912e90106101813d0f02036201bc0410232010c02086b7006e05440aa8a65065d010e4068041808e010402c805f04ba036401b80590082017c0218051058a002c041808103c2077c3ca80af14c606f404381af02a9021e2ea88830d221dfa040c0370082016402f80d9006a14cc095800b0106003c0a8814f0a8e147c28c8705111e14341cb81a5192204940058171040a080c5478651072a056c426878b143e250c50685b103b101660288043008200dc28780d1029e17d402bc3391555014606c804100a215342a3805b00ae0b1c5554057808217d2028c043008200dc00585d50856011c233815102aa129c31186910219011e06c804102d200da021c5ef0083036401b85570dbe153c04185d50406010419b87f505de048426e8a9e8083153c2ab8124806f0104102831d0baa00dc0bb88c10d220ee41758083163a188c3974041806e05dc2ea804111821a52020c03702ee020c0218237008203642aa879f010e17c2020c0371182010c020803702ee011c06c882900ae112c0284047808e03642258036808f010c4d98041006e05dc00581710106011c47180d90a9e20a44d4805105c20dfc4db8059133e01744d78c91031e285c48383710101017636184bf239d0166005818d0241014610282032016400c11d8f16808f1b6401b404381b200dc0bb8047129e17b4028879f203a26dc02089b30aae010c47182e103de034406d88bd12ea0a8c2f589b10c2e12ec2e74051810603bc0218724808f010401b81770106011c1bf80d900a240744148057839e0156102859504cd01463cf867d0bda2562023c041006e05dc04188c101b2155c170901d0f3e19ec39289570087081410183d507ae011a020c03702ee020c2ea82050406010450580ef11821a5424b808707aa0f5c0218955008f112c12f4043846e17c2020c03702ee1c2c02088c10f3d010601b81770086255402085d50e161a6402386d90075011e501800b0106003c10181a30d161d4c4ca8383070e25a450482090d7a43c2021c041006e05dc38580430bda1e7c01d855700ae2f9201dca030baa1c2c34c89ab0106081401d89c30d86464c89182fd208500ee2ea870b0d32002c0c6803a8087002c0418205001e080c0d18753008e0f7c12f844b01b1010601b81770e16230406c879f0aae153c09085d50e161a64005818f007707b480e403789da00dc021804100760ecc028403b808201542ea80370d320814021805d040600ec160825f0856036402c8a530946298c0f68375088e1e7c81e85dd206d016602080550baa00dc34c820500860174101803b0582097c33381ed06ea10b2020c20500860174101803b0582097c046803701b2016404f831d011201041ba80910a450106160820503de298c1488040813f175432e408987a6016401d80d9040a010c02e82030582097c01b800b063a02240cc85ef0ab60f040f18b1709e2002c10182ef0115022606c804306e9016606c8043040600dc041805107720b7c04383490bdd014604185d5040a0c5c24b80890e49) (q (ReplayFast.packedGroup 6 0x3c8401b8ffb01262cc41e4403785fe140c0b18083010e0d9426b838b006e1faa0a3c19d0bfa04b40c68049033a002c0cb85fd032a002c85b8111028d0676005863a80930124005819987da42aa024c00b2152063404a800b215601247fd419780ce01ac7a941958c96036a0c8cf65002a3c820c7c37d216d051e63f8146831b002c8534181a1aa176c869417f8bbe46920bec01f227505ee2ef903082ef177c8c041758226135c25f81a682e7007c296416b87ee004a005c047001505a62f28fc082a3178c7d0400b801605162ef8f868017002c125815480170514005801b00ce00cc08985fd00f231fc0a883f701c605720b3c3f70bca059a04fc8071056027a0acc5770c9e1b120aac5df22c1051e41688090226027e04f8768828b179400580330bfa0fdc0a381451f823efc7aa81110036038c3a68fcf0f7a1f7417f83e916ae08ec7e688311e15051e0a285e5001605640b4814702aa3df47808f85022204ac3418f8882ab05a42fe83f701c6006c0b5864f22563cdc8b38111047605520a3c00b0bca05640b485fd07ee038c0a28033022605cc7be8f011f1a08ec187814682e7044c00585e502b205a42fe83f701c600cc00d85650f7a1f7406d8647145205cc11d85df07d245ba0b9cf3f0d9e3cf20b4c5fd07ee038c0a28baf09ae05a40b5864f0c8e05b62f1916482d717f406d4169822605a47be8f8d0792020c7ab4169803631fc416876902bb177c8b74159828a0fdc8928129022205640ae913b006644fc2488581137105665bc83f702ba17f41fb815902cf038c8a141658bbe44f20b0c683227d057e26b8bae82bb034c0adc5e322810566416880902261ae461d8769092210bc26b8ae7227d055617f818482a7142c2e341518a060d1a0a7c503145d05362ef8f46824700940158f0c8017011c00540fd8bc63f72005c1410016006c00b8129156a3c02005c14114ea051412381230226002c2f2814901fa037e2f180de82933cc489f812b1f81037e79e8fcd025645ca005c123028229d42fe83f7001600ac2138ab51f9a17847e0400b9466122455a869707ee17f42138a75028a044c3a38cdf0e7e1dac5eb87bd048e037c0a281130442002c28d91431f8208b424380c705e21094807400b89ee132c7e6917922e6485418384c305e2406c26b800a81eb009407a41478f7a0fa20a2c06700d63d52096c47f19da073409684108283177c8a5413d8bca04f209fc5df1fc104f62ef91968277177c7f341358bca4662098cc93226d04962f2919c824717f41fb8125084e092c0918a7507ee17f406f842702e2036437b90e9026204d4110831d0c26088414a9167202a0bfc5ea41358bc63fa2098c5e3231504ae11d830f188504a600f801b1efd04962fe83f7084e092c09282470bc6472a092c3f70bfa109c091c5e323750486034801b14d504660d881190ed9047e0348f5e81531914054411d80da1234016811a81531aac054411b89e62dc43f5842f08de2b8208cc4f71091045e18483150c12328434f410d8ad629aa01dc03b14d504261278a1b088628cc5c785f2820b0aa431a85eb1601040e4dc8c0514d50176292805c8203093c22e40ffa3b6478c38c85f9006633a420982f104f2116c3f08636816b193405a407589e607243838c8a80972ad421e80748017002c02540fd801614fa07dc00b0b7903e60058bbc81ef002c1c640f380160a5a078c00b087d03b6005849a81cf002c67a40e580163392071c00b0ba5038600587c881bf002c20640db801606b206bc00b23c9034e005873481a3002c62c40cf80163152066c00b15f5032600583048187002c43d40c180163e6a05fc00b15d9004e0058012817b002c2ec40bb80160fe42e984eb03621b5c64540b99082305205ac5850d89002624580088167178c3bb40ad8bbe4262055c20f163d0166015857a80ab016402a8ad707b502a634986950e720c2405d819080b70054006405580b601541ed805905da13cc5cc40a18a0a0bf4078408d80160fcc0b1801309e61fac57a8125071600da03ac00b07e6191435587c9018617d41ea8339067e1a4c03a8bd103961c9a02bc6ef16e10156046805b00ae015482b909720ee28c40508ab52111015e02b904a814f025c1ad4057811a016c5d784f300ad023684b80a70119028666280a0814f016482b8f1b004a41dc02d905700aa029c11b83e90f7a201c05083ed2111029e02d905700aa087416a8c490fae478c0509089087a21bc0eb40a184ee027e5988c3a8137124413f823c81232ed459888f8811b3c6c82590570476009402a909700b641dc1f487bb2406312416e909516e210bc440843d2111020617f8b1f0e9a0b543de80810439022612c8a3301f230c41f080cd162d021e04181630c0d020e01985030ed23384412842f23b62ca4040c23707d1017e005875a80bb002c32683f9062a140434c85850db6176202ac05500b342542ed909280ab4244324805500b1016e02a908080b3133484040578bc6425202ac5dd2125014618a8c6a808f002c470404388de10bc079404189ee15a201dcb0b0c5500de04d81c0801f177c8b5400b80161b64276800b86f2010400580830baa080c021803b031e003c01b866b024a1fdc19b83d5029e05dc0f68695203a1c943cf40378516003e2fa800b008600ec0c781b9008200dc2ea8203001e) (ReplayFast.packedGroup 6 0xac1fd83f3022a00fc01481ab00da123401c857b0bce1cfc3de84f909fe177c3b5805904fe45bc1be916a80b300ac3aa822d018e031417d81d90972020a01fc1150a06027c17f811500561aec3de87dd10e20fa41168c491cde1a0411c827d05b21cb41ac803f0f6e2d72025c093021628a402583ed009e4522025c06d0022045402c87bd0fba04940a08ab507e60884095804b06fa037a095cf3f025645d40698844824b045401583fb07e61aec17f866107d230043678e6f045a0b6411c823b04fa0d6401f81a50f6e034c7488b5c8217002c0d540fd885e00e2014c2fd0051036e2ef8aa922d902ee2ef85e322d900a60878505005102ae2458c3e8137122c5354097801a206461f404989ee115a01bc48f0f2d004601b803300220124327809700de13342f2809a812f0044024800b012d026e07e864f099a0fe406981191fb5025e32784cd034101f62458102806f0124008807d006e05a203ec64f0bca13347ea40458bba3f22008c011009201f404380970c9e08ec022864f099a17940b0409780160124008807d010e193c26686830476456489c8491197e489c43540878c9e1334039407d80fa0044024800b0216193c26680870476026c04b8683026a06dc0c9409780d600ac13f848f012e32fa04dc64f099a042c0ce81b72025021e0858086812f1ef43b88817018e05e447640879e6606dc789407d8092004432784cd00fa01ac0958683029217748b5407d8c9e1334035868309320522022ccbf01361ef427b881709aa157447640378982060a008c049001604ec06d8037003e044432784cd0022123404b807d010e071417e85c509ee011426840878c9e133481b80bb0bc640d203ec48d00fa05ea008c64f099a06b40738a330022129201bc0490276036c03581110056054c055864f099a00ac03581110e8e480c0b88125010e17740b5869709ee148401b903682d7193c266902d233a1bcc05d919a810f021c8a585210d2d049632784cd036e058c3728525024902ae035811100561cfc8ed82ff01560fa203ec11100f9057e247853a82a71234081408780d60444015873f23b61d1c90183f902a600dc3798b5909ee1a5c043415382a61a0c80c4153805601ac088873f23b6300480e40118c9e004206dc0490c9e002c0a9801f01b5054e09d80490016057c015806b02221d1c901800b012e054c05d816a82a7404c0a9915c82bf025c0af84f7006e404a0cac3f906f905ae80986f322b5057e34b91468277012432784cd0159036e2669138815b30d489240978c9e1b1c06c4049809204ec02480ad002e025c78540a7803e066a04bc049015a007c0058fc10efa2ebc23784d70f1211245b8816a80fb071448c4049809202b400b8f37001602b4024807d003e44ec8aa8097091a006c7c280a722c60fcc0698ac2814f0fcc29d81bd2029025e0568049003e44ec55a914880fb44ac024c0ad01b601242b68643000212348fb81950016069c1f9801702e2025c053807d06fa3cfa04bc0971e75029e079901c80fb0fcc005807c812f15b4321800b20320fcc0b8807d8026029c03e4049801602b406d81a7037601241f980ad0016025c1be915c812f005c79a80050a0605740af84c28093005c00d800307e6456479a8f83092214ec8098013009210bc1ad80970ef906f600980a78efa112405341bb801644a20d3c017003e001400081a7091a15b43e6922309ee05c4798900f02c615d420a41a7803e44e20c6c77d10962eba0aec82d0fbe20948ed800107d2083462440db831a069c05680db02ba06d6604884b03ad057600b801f035e3cc206dc5f9002e007c002913701b603e4325815d09ae2ebc799415d8ada131490b815c831b063405641a7834e02b20d7c443160d06b600f9136834f06340ca8017003e06968a6913f156a3cea0cac6e11022476c1088cbe831b002c00b801f0bbe46d47a68ab5234102b60568154827f17e406d40ad815a04fc0058113032a01bc63f8819105a063461f848b0bc6177c4338fef1fda13dc39b418d832a01bc019856d029e177c7f8413f801604fc0564167822615b459240b9892209fc05c413f822622a440c81ab091a30fa056c155015a002c0ca813f02d206340b341a18bca3f5a056c02b001606840d281670bbe044c035802b001a206437083f502261d1c66f80ad22d61b24069916c834b0fb40d1c00b033d068601581a1228e117c26b87eb08de11c20d0c19d022601ac015800d1032452c59f9136833f179489c419d8bca46520cac5df1fc5063655a80f482d7178c7f2416788be135c0eb415da24e453c3679150815b02b40acc5e32359051e23a8470815b0fd4069913e806f0bf4240400b8496002c01b90ae801700dc005857d03fe0552005c00b0bca00dc056815920c1024e2f28164806f011c01b40838872202c3d64037810600dc0789044810703940788083022a00dc82f4083828a020c049814702ba01941e5415d847e122400d80331372140c2fe819502b9051e049823f0106051c0328168828f006c24480331372140c2fe8166812700dc307408381e2020c1f6803720c5021e8a780d32299020e01b85e502d601ec830407980f2004a01bc0e5033a07ec01b800b1f6900de0ce85fd032a00da024c49104fe29cc51c82f1084900de0a3819d00920634088800b02e205ac7b290b7002a)))) (q (q (ReplayFast.packedGroup 6 0x339c038914522a641c48af91351f1e044c2b6806f003602ac80f805114be2c14178917d0a0628bc8eb875f004e20b449687df011a0572028d15f0156407c8bb848b012e170c013917d00a23d02038c09d0b1201c405f80130ef62ee44e340238346065c07680e50b122e9c082861b0022027485390b91eca42cc8568f21022e2d9c00a80231ff5065e0d181a90c36065c85541a9834642e485390b721564114281800b127e18f20abc37f0e460c440ab41a7801643420d2c1a503be06720d2c2350f1a0edc0ce41a380ee068607d8152833b01dc06e85bf0461066e037881710562f5c20d8a42832f002c85c90a714be2c14178863f1ff506362e1848b0bca063489f41178c360d4c08b87211a1e1c3485b403b8ad600ea03cc3f900f1064e0cb8a2d1eb505fe08a817e830b438c87687931ee101262458048830701a400a8a6a82ff15bc1a98caa8073140c01c416b805a12444dc40b982d6117a053c44d0a45002e0a9800b216501ce40488190641010e03484e90fd6010c573403785e20f42005c0a7213a42c4019800b215a122c0bf80731f6a09fc560885d01721874408803680e701cc822417f80de176c08d90b4814f42c40b880a709b23c82053c00b215a0fcc053806f00d2186c0608f64814f009c053417b8b662ac2048c111022a413403d80fa80eb140c048400ba14e002c0bd84f31d963d941f390af022a13646808f2100ea009c00a90b70a0602440328ce71f6905f618a80a8813f12cc06c400ba14e4274859800b217205ec03a90b705fe0f9c85781150a06027c0d4417982f243aa0bdc171216105e62ed90ee82e3176c85a410989e63b2a075c49100d6325a049c3ed012500ee0368021007502265c18b66806b01a4780402b8e8a42bc3a2815480232ad4044815101122ad400890ad0bca44e4008cab5011200ac0bc817d00220fd406081150bca42e47b286970ad601a423984f701d500ae044874517ee05e2008c089021205e40b8817b005600440b48fb4805700ac0bf811507ea0304008803500da03347b2840b001a11cc2448ad482ff02243a28011215d05e6044817902fa04243a283f50182039c0648063227645140668fc1022a15ac0158c2b0d2d05e60848089002242a2084c10902f217742f28089214105f60b8817b8112186a0bcc10921e9040634b8c6b0d1204020b8cab502e105de015818518822c7a0b8c17902e205da0bcc5e502e244e20bbc089215905c655a81af01121d140b8874517ed05c60bf90c882d7102423840df8fbe1d440b540498092037a0b5cba507d104ae037812a82d30fd4064416582221a320b1c0691efd05862ee90c682bb45ec5ab90b88107101c04141599126312c62884eb03621b5c2c64153812618ea0a8c7830293181485d4145829205120a7c135002a3dfa0a6cf31002e42a20a4c019003a3c0a0a2cf43002a3e4209dc13b1e920074784413b802a00647cf41359e020074798412b86a615c413240378c0600da094c21d057a087a092c2e50439047e034806d1ea9042e0368fc081ff18a425240df8ae2290c1a988152406222c329408987ea022400940d18c8a2e12066c129150d031e037811e818b0adc2d040c3856a08ba008c2070021001e03791f914d620543cd9203000d02de5fd90f4812f01bc08980968157043c58a40a78916046a014c029227100e608a80908023024c008803900e701dc07d40598bbe471a01cc05900720044039864f099a004402c803900e60fe406b812880e7005c00d817d1e6e0fcc5d780d709e6054202cc059009e00e40aa40598bca0164039861b014e04440bb40a78066002c89c806f00fa177c34191aa80cf019c7c14073827a1d1402cc3c30073186c00880b10072006c00b805900e60fcc0c683f1002501ce01c801f02c9016601c801b003e002c02c8010807300e430d80730216029c2b6806f07e6044c05b803318fe053c40c85df015645ac1be85e323a102de05b822709ee2ddc0a040a780e60fcc069861b021601bc08980a718fe20642ef80ab22d5029e039861b0216029c05bc025031a06d479940a780de044c00688190ada01bc22a846f18120502039c0390c36068c037856d00e600cc113814f0bbe13dc05385e502b21cdc8d740a7822601bc63f88190156022e2ef85e5235501ce0d1861b00de044c09e81af16ce0034012807280bf191c02f4039802200e400f801b224a02fc7be4083a282176c89e4059a27202fc7c140398016186c00891290bca15b40378113224a02fc7be8039224e00cc0a3912c80732ad43748f2f0912009453540298bba455a008c0290022005c01c803f8bbe3c3a01cc0a7175e13cc15f40118052004430d8039019a00fa025c5df202d00fe00d8144807300a4008861b0072006c00f8f7f01a244ea01cc029002e007c0a6800b0022186c014801f007228a401f801b1efe44e48a1848d0096403c2828211016d012e0dc801f000a000c000822102c62bd404584d705aa225c27b8abb082a0bc40e182cf154e1f5c10880ff0a3500fe25e84170036007c00282210cea057417f85030ed20d3c26384d70aba3dfc0dc835d19de2bd419e8a7f0a6244fc4d680d2807300e401480170036004430d803f07da3cca01fc3f3156a03047c040398052004430d81ad018604a2014c3cb0096024c514800b002200a402781548053) (ReplayFast.packedGroup 6 0x41a015c1091e0d009e00b801b003e053478085e302123cf2007c3cb004200dc30d8049004e17940168c831032044400780670056451407e8c0e801f0fe4088803b0082034c0074041805a01ac08c403ba272010407c9158804f008401b80490c36179408888dd0fba00b46418819004e00ec015816722d100ee088915522be0d4c0b282d50099009e0168c83103206ac2468027007630fc89d403b81f2059c8b14027805a044401d8027085e2dc489d4049804200dc30d80490bca04440168c831032178c035915b22823cf4015917b0c9e04fc03891728093008401b861b0bc6456c0b39164806f183c01b85e5004201240a9864902220fdc020800f0bf602f2020c06b008205aa024c09f02b5010e78980951e6100de0a98021006e010c05984f31d961fac2378049022a419a024c5b9195e3d7a021c02d0222320c40480bb16e213cc2178ecb0fd611bc01d811100863e145a2916080870444016887707ee010c2fd80e122de2d147c64043a2d62d147c4403b805a03aa01bc057020d00ae2468a42804f01bc2b6809a8043010c8558043214e012401083f50182010c013861b07da42b40288f21003242a2013c0470043012402180590042091c0158f211f6a017408a803b2159008601081150055008602c80430042009c0158f211f6a00dc7b690df002a00ea01bc03700bb00547b2403797be42b2013c07b034100860218fb5004e010c02c81931e4200843a283ed018a00343a3882d215e41143cd920316fe10cc01b8ffa80b3010c01390b880930124008405180562d9c7da8b831e41013e2fd812c80971e6c901804a809b01ac3a187990ade01340ba862a8087010c0a0404d80d605ea025ccdf006f04541a9856f154a00dc1694031804200c2024c74502021a5c1278c6b0886340c0a580610be6011c58b404387da054a01bc037031100c603280e90099009e0139127004e0fb40a8402782a6066401383ed0281009e013813d07ea00ac01885090182011c30d85e51f823cc40a680892271009e013801b0086179489d8fc11e62045403280210bc61d0c8a0913d0ece098c6809138808704f4018c0490021009e32784cd0125008e01380230f06008c01381488047001c0c58022804f001c0118027032a002c1fc804f0c3604440218031009601bc06b818b019a01f4045404b8046001c013824b032a06ac00540438086012a027c0070046009c0ca800b000e054c64c84e70175009e0138152808701e4067805c804f008c6738007019e02d2011c0070e8a013c893804f0046429c2f280588047001c0118683009e3cbc0038023010a44bc3c18027009e014400380bf00863df2043c7450281013e043808d000e013c049c7450279013e011804f000d023600387452155021e00380230d06021c26c8152810f021c007800a810f014400380230346186c005806f0222021c038c48b002e009c081402380e2008c003878307ce338a038c023214d016626c91248047008c003815307ce02ea011c051000e1d1402c807114be0bc4011861b02222dfc16987d909fa42e485890b50ae21bc2011c0070e8a0164038828d14360fe401180d7033901c6005818080b3014402c844f000e186c5bf83f90c9202f42ff8a5f05e2044416987d909fa1f7440b90b9216215c41ec860b0d950166028844f000e0fe432480bd0bfe0a3450d8071034901460288ce70bc648da028c05119ce016487040858d06002a033c3e7227101460288ce7000e0f9c0cf405199ce43740b083e7000f054c1f680068093340406d40099a0202ea003c009009242bc1e190af000e03e40b64009801201265248049028242aa024c051000e019c02480ba80e302fc0a9406780a2045467381a30c3606ac2b685df02a645ac05f84d909163e1c79c80270305008e146802280a3002c00390b10bb642d4024c0f902a5008e0ef8b1a801305540d34007801200ac0d1800919ce186c0118589013a001c0248a5f05e20a3430980b1044200e48b4912b22923e148aa8353022204ac00d857105a6323c3ee87d9074e05bc27e82850d9a04cc3ea4007800e01262f28070800f17948b48039227644ac8a48f8522c645541a981110036122c2b885e314d6001c8b28027202a023479b4023a15e00261718023012601440d1802319ce16240588221013a01c40048613051a297c30d82f1007228a42b7811306a60b4c31e8265191e1f741d382850f3a20ac3ea8187156220d42cb85350bc61382004c1a30046339c038809d00a2186c089856f007200248979125224e44a47be848b014a04842f1900d004e44c40468f2e807301bc033400986a615bc0898589001200e402491371f0203ec00d8085202204dc04b879d02722f5a04bc7dd240e0b4c8a782f1015102162b781130612035406584df14d213dc55280a3104e02145f140498cea044c04b8f890092178c3228f8a812f0d4c2b781130162088400d819b01561f7444686fd05a61b3436582d7074a0c2c3f487e70bbe1ec444e838903a21f0201cd1390bc6015c8ad400986a615bc0898097001245348a886110e1a121427b8d0f02ae4042004c0090072006c00b8f8d031a3c02004d13f0012450a01cc35303361f7437e82d5020a45d40c68039004e3cea082c3530ade044c24582430caa299c40a879b02e9025e8a3915902fe4572028c1a30046)) (q (ReplayFast.packedGroup 6 0x42aa006d24d21f5002e00281528013000c0a9400580120014005802300321c1c27582ed04a10026005802305da04a4004400b8006002c89d8bf50017008c628823705da312c00580050006003c892811500220034807802f05fa08ac3dd920305a603c43bd40118006003c8928023022a314411b800b000603940238fc11e6200941108f7f0082053c01b856501ee1ef428d8228801f008c61a800b0286188400580470bba03947e48c4b05da003407280f5022a177400f8f8700ca00ea006c3f7002601ec04c400b801e000c05680050046003417680d11572314411b800300520044016813101da03d4005804e8023045400282ed01a22ae46288237000645148a18f310ad60bfc012822b01be1eec416920300620b4c26b8cef0ef50036006800f800616d2006c02305da2ae40078c4b04c2001400180150ad6005c8928f7d028a3cbc239806915a20094407881908e21d94006905f011e043c7df80112019005e007802305da2ae400a856b18a208dc002801d003601a40638049002e00d47c08435014200447ab401b80060bb455c856b003a009c08a802100563c04012800d010220b400d8f8c80572b4440c800d006631fc07a81691e65008601380211e023d7c01280b8804304542b58ad1102a20640198f190096010a00ec11505da2ae40018f7f1e62058c019803d105a006e0108b98802b314411b8c4b04c2001400191451f1e44d409d8f4108e601a408a8025006632bc2e5874d10323f4480f87bd08a61c3c1148489094241c2007d1552252045400191391f060074002915f0046314411b82ed15723cd40078015228e01240688050802b45548948115000644e47c18005086a028400a901300223f12007cab91e6a009408a8f830ca2006c02a8033010215bc416800f0043135c018401985d209ac10f40118032077c03b802100220d8406e83d7075a1be200cc57f10b1002627584fa800b001400180830c9e0fe40ac40058012001461a4009800a000c8924005800a2fd4002800322750016015803f000a01340768009001701b402240098012002c07680f5009d0026076800b089e101c2ee800918a23ce47e48039046e006403685cb202d01360158005007e0134024800b022a01462ee803b004a3ce2027c1150077177479c803b22dd0136002801f880e312c62882ed069a2f42002c02b000a03b400f403d80063cc40a79143004a020200fc003007e00ac1fa80050192002c7988025003d0016015803f022a0014026800b07ea000c02780030442146c0918f311f8244fc807803d02be0bf42ae906117764832026c0030216002c08a804d00160fd41be80030442146c085814f0656403a00fc14f1efe44f40a39060800b00ac01f801f159e113c004803900060fd4002804f81a6020a002c0031f8244fc8a1906105fe001200fc003005600fc00581230216045400f8003009b00dc7bf401f8dee192c29380ef06ee13d426d801f05e20b540a78b1e807f00fc015404980c6039a01fc003007e17f402f808280833dfc0328fc0807f000c014403b8032020201cc6f707ea192c304865f0a4e038c07f84db0d220c4c2f68215043500de0a791431f820bfc0bb4033804a016a018c115098900ae0118003005604c4628823705da191c00180330b6a00b48a182ff04ee140c06f84d710e619fa015cc5104a60964176864700122e64355802b09e2108c0d98719015e1a4c189852a805b2ffc13b8403110100ae5cc86ab09e2029a008c009075e004406180530435009e00c81348047000c041402187a60ba4008401f8252049a00dc039018e015200bc11f003e3f1200ac0150061004600482988003008c000400b889e0042004c2570249001e0038000800b485466e86e080070c7c53680d88003000485380011f6a000460d80012152136404f8001215e002c00480050006005c03f83f30042000400d80c10c362e9c5bf8027091a30fc40a879b2406337c0c382d305a213142cb8325217228d442d402780360004856401b8056005a005c00b000242ba005c021005a005c0048005008e0fcc060861b0002002c07980f9247612342b6833102f1002600b83f3004e00ac00d80210002002486d4027802e00ac1f980210002030401390ac80570084000804f0015006e08880c10c3500260368008802f00040c880010036005c8578021091a01b40168001022a1d0c409844f021a061200bc001002e045485740178042006c036802d00021d0c409802b1ed6005c872402b804200b400d806d0e7e478c000859907e6063c005402782ce186a00dc001215a00043f68001215e00840008091005a002c2fd8075216242dc0978170802f12343c9400fa2b62e648ae400182a613640004009805a003403940018012005c01f800102e60022000c021001e123400480170006000408d8106801f002400d8017020e177c0158f4c801328a41e580bb0012177c2f283e72279002605d800f004217940048115227613cc1aa80f122a9002601080bb001204740a940098bbe45840a985df004202ec0078009005a455c03d80f70bf645bc096856314ae3e1a004c0bb0012177c010841722ae45ac01385030a0a45bc0be9016804f1244016816b112e019426b8ecb1f0d00262ef800922ad007e0328f82801f28a40078017007e003c0108027002e007c79a814d023a) (q (ReplayFast.packedGroup 1 0x2fec0058001000643d400290a88003000413480068017081c0044001801600341348000801b1d140058087001d002e001800b016e0f9c006400f84d2) (ReplayFast.packedGroup 0 0x480050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36478 : (runProg 6 (evenMask 217) (s36478,get4 s36478 0) p36478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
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
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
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
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h73 h74 h85 h89 h104 h110 h111 h115 h116 h118
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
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
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s36478 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,Z7313,(R u1 Z3 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4670,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1725,Z5267,Z1725,Z1725⟩,⟨(R u50 Z2745 50),(R Z6274 u118 118),(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z258,Z3864,Z7445,Z258⟩,⟨(R Z1172 u21 21),Z4911,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z5499,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6468 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z391,Z4122,(R Z7579 u89 89),Z391⟩,⟨Z1376,Z5001,Z1376,Z1376⟩,⟨Z2202,Z5730,Z2202,Z2202⟩,⟨Z3191,(R (R Z6719 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨Z638,Z4394,(R (R Z7692 u89 89) u118 118),Z638⟩,⟨(R u96 Z1546 96),Z5142,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2343 u110 110) u111 111),Z6020,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3424,(R (R Z6973 u21 21) u85 85),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3680,(R Z7343 u89 89),(R u1 Z89 1)⟩,⟨Z936,Z4730,Z936,Z936⟩,⟨(R (R Z1791 u33 33) u51 51),Z5291,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨Z2817,Z6318,Z2817,Z2817⟩⟩,⟨⟨Z288,Z3882,(R Z7496 u118 118),Z288⟩,⟨(R u32 Z1206 32),Z4931,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5548,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3068,(R Z6504 u89 89),Z3068,Z3068⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4190,Z7631,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R Z1412 u89 89),Z5034,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2229,Z5785,Z2229,Z2229⟩,⟨(R Z3258 u111 111),(R (R Z6794 u21 21) u85 85),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z667 u73 73),Z4474,(R Z7743 u118 118),(R Z667 u73 73)⟩,⟨(R u32 Z1577 32),Z5176,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2403 48),(R (R Z6056 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3452,Z7019,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z158,Z3733,Z7395,Z158⟩,⟨(R Z1014 u52 52),Z4763,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1852 116),Z5363,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2873 116),Z6374,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z321,Z4010,(R (R Z7517 u89 89) u118 118),Z321⟩,⟨(R u96 Z1244 96),Z4947,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2105 u33 33),Z5653,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z3115,Z6570,Z3115,Z3115⟩⟩,⟨⟨Z535,Z4238,(R (R Z7649 u21 21) u85 85),Z535⟩,⟨(R u96 Z1451 96),Z5064,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2259 48),Z5837,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3320,(R (R Z6828 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨(R Z721 u110 110),Z4526,(R Z7789 u118 118),(R Z721 u110 110)⟩,⟨Z1624,Z5203,Z1624,Z1624⟩,⟨(R u48 Z2466 48),Z6112,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3509,(R (R Z7108 u21 21) u85 85),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3827,(R (R Z7424 u21 21) u85 85),(R Z193 u66 66)⟩,⟨Z1095,Z4816,Z1095,Z1095⟩,⟨Z1906,Z5453,Z1906,Z1906⟩,⟨Z2982,Z6448,Z2982,Z2982⟩⟩,⟨⟨(R Z349 u67 67),Z4072,Z7543,(R Z349 u67 67)⟩,⟨(R Z1330 u10 10),Z4974,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2162 u10 10),Z5697,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3151,Z6638,Z3151,Z3151⟩⟩,⟨⟨(R Z591 u10 10),Z4326,(R (R (R Z7668 u21 21) u85 85) u118 118),(R Z591 u10 10)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5097,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2304,Z5951,Z2304,Z2304⟩,⟨Z3352,(R Z6935 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z762,Z4598,Z762,Z762⟩,⟨(R u96 Z1650 96),Z5237,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z6152 u118 118),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3564,(R Z7140 u118 118),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,Z7325,(R u1 Z9 1)⟩,⟨Z894,Z4686,Z894,Z894⟩,⟨(R u50 Z1729 50),Z5271,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2750,Z6288,Z2750,Z2750⟩⟩,⟨⟨Z267,Z3869,Z7453,Z267⟩,⟨Z1184,Z4916,Z1184,Z1184⟩,⟨Z1977,Z5508,Z1977,Z1977⟩,⟨Z3035,(R (R Z6477 u21 21) u85 85),Z3035,Z3035⟩⟩,⟨⟨(R Z405 u104 104),Z4146,Z7596,(R Z405 u104 104)⟩,⟨Z1383,Z5007,Z1383,Z1383⟩,⟨Z2208,Z5743,Z2208,Z2208⟩,⟨(R (R Z3210 u110 110) u118 118),Z6730,(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z644,Z4410,(R (R Z7713 u89 89) u118 118),Z644⟩,⟨(R u96 Z1556 96),Z5146,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2347 u111 111),Z6028,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3430,(R (R Z6978 u21 21) u85 85),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3703,(R Z7350 u89 89),(R u1 Z99 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z4736,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5304,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2827,(R Z6332 u118 118),Z2827,Z2827⟩⟩,⟨⟨(R Z295 u66 66),Z3886,(R (R Z7502 u21 21) u85 85),(R Z295 u66 66)⟩,⟨(R u32 Z1215 32),Z4935,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2032 48),Z5582,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3078 u52 52),(R Z6518 u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4206,(R (R (R Z7635 u21 21) u85 85) u89 89),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1420 32),Z5044,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2236 u111 111),Z5797,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3262 u111 111),(R Z6807 u89 89),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z679,Z4486,Z7753,Z679⟩,⟨(R u32 Z1581 32),Z5185,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2407 48),Z6064,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3460,(R Z7057 u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z162,Z3758,Z7401,Z162⟩,⟨Z1018,Z4773,Z1018,Z1018⟩,⟨(R u116 Z1860 116),Z5375,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2927 113),(R (R Z6401 u21 21) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z328,Z4030,Z7524,Z328⟩,⟨Z1255,Z4951,Z1255,Z1255⟩,⟨Z2110,Z5665,Z2110,Z2110⟩,⟨(R Z3128 u57 57),Z6588,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z545,Z4254,(R (R Z7653 u21 21) u85 85),Z545⟩,⟨(R u96 Z1458 96),Z5068,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),Z5852,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3324,Z6847,Z3324,Z3324⟩⟩,⟨⟨Z737,Z4538,(R Z7810 u118 118),Z737⟩,⟨(R u32 Z1632 32),Z5211,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2483 112),(R (R Z6122 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3528,(R (R (R Z7113 u21 21) u85 85) u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3831,(R (R (R Z7429 u21 21) u85 85) u118 118),(R u1 Z201 1)⟩,⟨Z1133,Z4854,Z1133,Z1133⟩,⟨Z1920,Z5464,Z1920,Z1920⟩,⟨Z2991,(R (R (R Z6452 u21 21) u85 85) u89 89),Z2991,Z2991⟩⟩,⟨⟨Z354,Z4080,Z7551,Z354⟩,⟨(R u74 Z1350 74),Z4979,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2171 74),Z5705,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3155,Z6648,Z3155,Z3155⟩⟩,⟨⟨Z600,Z4346,(R (R Z7672 u21 21) u85 85),Z600⟩,⟨(R (R Z1518 u85 85) u89 89),Z5107,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2311,Z5968,Z2311,Z2311⟩,⟨Z3378,Z6949,Z3378,Z3378⟩⟩,⟨⟨(R Z772 u111 111),Z4618,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u96 Z1654 96),Z5250,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 Z2672 116),Z6162,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3578,Z7155,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3663,(R (R Z7334 u21 21) u85 85),(R u65 Z30 65)⟩,⟨(R u50 Z899 50),Z4698,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5279,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R Z2758 u53 53),(R (R Z6301 u21 21) u85 85),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z273,Z3874,Z7461,Z273⟩,⟨(R Z1195 u85 85),Z4923,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1996,Z5538,Z1996,Z1996⟩,⟨(R Z3046 u115 115),(R (R Z6483 u21 21) u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u1 Z423 1),Z4154,Z7603,(R u1 Z423 1)⟩,⟨Z1403,Z5016,Z1403,Z1403⟩,⟨Z2212,Z5748,Z2212,Z2212⟩,⟨Z3233,Z6766,Z3233,Z3233⟩⟩,⟨⟨Z652,Z4430,(R Z7730 u89 89),Z652⟩,⟨(R u96 Z1560 96),Z5154,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),Z6042,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3436,(R Z6982 u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3710,(R Z7357 u118 118),(R u1 Z103 1)⟩,⟨(R (R Z985 u67 67) u115 115),Z4744,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1819,Z5312,Z1819,Z1819⟩,⟨(R Z2835 u115 115),Z6344,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z300,Z3980,(R (R (R Z7507 u21 21) u85 85) u118 118),Z300⟩,⟨(R u32 Z1221 32),Z4939,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),Z5597,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u116 Z3086 116),(R Z6532 u89 89),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z518,Z4216,(R (R (R Z7640 u21 21) u85 85) u89 89),Z518⟩,⟨(R u32 Z1430 32),Z5056,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2241 u111 111),Z5809,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6819 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z693 u10 10),Z4498,Z7768,(R Z693 u10 10)⟩,⟨(R u96 Z1601 96),Z5193,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2411 48),Z6076,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3465,(R (R Z7070 u21 21) u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z184,Z3762,Z7410,Z184⟩,⟨Z1027,Z4779,Z1027,Z1027⟩,⟨Z1873,Z5380,Z1873,Z1873⟩,⟨Z2946,Z6412,Z2946,Z2946⟩⟩,⟨⟨Z335,Z4054,Z7532,Z335⟩,⟨(R (R Z1279 u17 17) u57 57),Z4960,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R Z2133 u73 73),Z5674,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3133,Z6602,Z3133,Z3133⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4270,(R (R Z7658 u21 21) u85 85),(R (R Z560 u67 67) u73 73)⟩,⟨Z1482,Z5072,Z1482,Z1482⟩,⟨(R u112 Z2280 112),Z5865,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3328,(R Z6877 u118 118),Z3328,Z3328⟩⟩,⟨⟨Z742,Z4562,(R Z7846 u118 118),Z742⟩,⟨(R u32 Z1642 32),Z5217,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2517 113),Z6132,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3536,(R (R Z7117 u21 21) u85 85),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3856,(R (R Z7433 u21 21) u85 85),(R u65 Z221 65)⟩,⟨(R (R Z1144 u85 85) u118 118),Z4875,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1930,Z5473,Z1930,Z1930⟩,⟨(R Z2997 u114 114),(R (R Z6457 u21 21) u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z360,Z4090,Z7566,Z360⟩,⟨Z1360,Z4992,Z1360,Z1360⟩,⟨(R u74 Z2178 74),Z5711,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3163,(R Z6686 u118 118),Z3163,Z3163⟩⟩,⟨⟨Z618,Z4366,(R (R (R Z7681 u21 21) u85 85) u118 118),Z618⟩,⟨(R u32 Z1522 32),Z5128,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2315,(R Z5986 u89 89),Z2315,Z2315⟩,⟨Z3388,Z6958,Z3388,Z3388⟩⟩,⟨⟨Z777,Z4634,Z777,Z777⟩,⟨(R u96 Z1658 96),Z5259,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z6240,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3614,(R Z7165 u118 118),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3670,(R (R Z7339 u21 21) u85 85),(R u1 Z39 1)⟩,⟨(R Z931 u114 114),Z4718,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1770,Z5286,Z1770,Z1770⟩,⟨Z2797,(R Z6308 u89 89),Z2797,Z2797⟩⟩,⟨⟨Z281,Z3878,(R Z7469 u118 118),Z281⟩,⟨Z1199,Z4927,Z1199,Z1199⟩,⟨Z2015,Z5543,Z2015,Z2015⟩,⟨(R Z3051 u115 115),(R (R Z6489 u21 21) u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u74 Z498 74),Z4172,Z7611,(R u74 Z498 74)⟩,⟨(R Z1408 u89 89),Z5028,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2219,Z5759,Z2219,Z2219⟩,⟨Z3248,(R (R Z6781 u21 21) u85 85),Z3248,Z3248⟩⟩,⟨⟨Z659,Z4458,Z7737,Z659⟩,⟨(R u32 Z1573 32),Z5161,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),Z6048,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3445,Z6992,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z152,Z3718,Z7367,Z152⟩,⟨Z990,Z4757,Z990,Z990⟩,⟨(R Z1844 u52 52),Z5337,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2840,(R (R Z6356 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨Z314,Z3994,(R (R Z7511 u21 21) u85 85),Z314⟩,⟨(R u96 Z1236 96),Z4943,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),Z5612,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3101,(R Z6552 u118 118),Z3101,Z3101⟩⟩,⟨⟨Z530,Z4228,(R (R Z7644 u21 21) u85 85),Z530⟩,⟨(R u96 Z1444 96),Z5060,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),Z5815,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z6824 u21 21) u85 85) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u74 Z702 74),Z4512,Z7775,(R u74 Z702 74)⟩,⟨(R u96 Z1605 96),Z5197,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2461 48),Z6096,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3501,Z7097,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3820,Z7416,(R (R Z188 u66 66) u67 67)⟩,⟨(R u116 Z1031 116),Z4804,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1899,Z5423,Z1899,Z1899⟩,⟨Z2962,Z6434,Z2962,Z2962⟩⟩,⟨⟨Z342,Z4062,Z7538,Z342⟩,⟨Z1312,Z4970,Z1312,Z1312⟩,⟨Z2141,Z5686,Z2141,Z2141⟩,⟨Z3141,Z6622,Z3141,Z3141⟩⟩,⟨⟨Z565,Z4310,(R (R Z7663 u21 21) u85 85),Z565⟩,⟨(R Z1490 u21 21),Z5083,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2287 112),Z5872,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3337,Z6930,Z3337,Z3337⟩⟩,⟨⟨Z747,Z4578,Z747,Z747⟩,⟨(R u96 Z1646 96),Z5225,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z6140,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3557,(R Z7132 u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3860,(R Z7437 u89 89),(R u65 Z233 65)⟩,⟨Z1148,Z4904,Z1148,Z1148⟩,⟨Z1943,Z5479,Z1943,Z1943⟩,⟨Z3006,(R (R Z6462 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨Z379,Z4100,(R (R (R Z7573 u21 21) u85 85) u118 118),Z379⟩,⟨Z1370,Z4996,Z1370,Z1370⟩,⟨Z2191,Z5721,Z2191,Z2191⟩,⟨Z3176,Z6708,Z3176,Z3176⟩⟩,⟨⟨Z631,Z4382,(R (R Z7685 u21 21) u85 85),Z631⟩,⟨(R u32 Z1532 32),Z5138,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2339,Z5998,Z2339,Z2339⟩,⟨Z3395,Z6969,Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4650,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5263,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2718 113),(R (R Z6247 u21 21) u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3618,Z7305,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,Z7318,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4674,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u50 Z1726 50),Z5268,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u50 Z2746 50),(R Z6276 u118 118),(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z261,Z3866,Z7446,Z261⟩,⟨Z1173,Z4912,Z1173,Z1173⟩,⟨(R (R Z1972 u104 104) u110 110),Z5501,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3028,(R (R (R Z6473 u21 21) u85 85) u118 118),Z3028,Z3028⟩⟩,⟨⟨(R Z401 u104 104),Z4124,(R Z7585 u89 89),(R Z401 u104 104)⟩,⟨Z1377,Z5002,Z1377,Z1377⟩,⟨Z2203,Z5731,Z2203,Z2203⟩,⟨(R Z3206 u118 118),(R Z6720 u89 89),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z639,Z4398,(R Z7698 u89 89),Z639⟩,⟨(R u96 Z1547 96),Z5143,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6022,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3425,(R (R Z6974 u21 21) u85 85),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3684,(R Z7344 u89 89),(R u1 Z90 1)⟩,⟨Z941,Z4732,Z941,Z941⟩,⟨Z1796,Z5293,Z1796,Z1796⟩,⟨Z2821,Z6320,Z2821,Z2821⟩⟩,⟨⟨Z289,Z3883,Z7499,Z289⟩,⟨(R u32 Z1209 32),Z4932,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5555,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z3073 u52 52),(R Z6506 u89 89),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4194,Z7632,(R u74 (R Z508 u73 73) 74)⟩,⟨Z1413,Z5035,Z1413,Z1413⟩,⟨Z2230,Z5787,Z2230,Z2230⟩,⟨Z3259,Z6796,Z3259,Z3259⟩⟩,⟨⟨(R Z669 u73 73),Z4478,Z7747,(R Z669 u73 73)⟩,⟨(R u32 Z1578 32),Z5178,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2404 48),(R Z6058 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3454,Z7034,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z159,Z3735,Z7397,Z159⟩,⟨(R Z1015 u52 52),Z4767,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1854 116),Z5368,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2890 u104 104) u118 118),(R Z6384 u118 118),(R (R Z2890 u104 104) u118 118),(R (R Z2890 u104 104) u118 118)⟩⟩,⟨⟨Z322,Z4014,(R Z7520 u89 89),Z322⟩,⟨(R u96 Z1245 96),Z4948,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2107 u33 33) u57 57),Z5658,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3121,Z6572,Z3121,Z3121⟩⟩,⟨⟨Z536,Z4242,(R (R Z7650 u21 21) u85 85),Z536⟩,⟨(R u96 Z1452 96),Z5065,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),Z5845,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3321,(R Z6829 u89 89),Z3321,Z3321⟩⟩,⟨⟨Z724,Z4530,Z7792,Z724⟩,⟨(R u32 Z1627 32),Z5205,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2467 48),Z6118,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3510,(R (R Z7109 u21 21) u85 85),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z194,Z3828,(R (R Z7425 u21 21) u85 85),Z194⟩,⟨Z1114,Z4817,Z1114,Z1114⟩,⟨Z1907,Z5454,Z1907,Z1907⟩,⟨Z2984,(R (R (R Z6449 u21 21) u85 85) u89 89),Z2984,Z2984⟩⟩,⟨⟨(R Z351 u67 67),Z4074,Z7545,(R Z351 u67 67)⟩,⟨(R Z1333 u10 10),Z4976,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2164,Z5699,Z2164,Z2164⟩,⟨Z3152,Z6642,Z3152,Z3152⟩⟩,⟨⟨(R u74 Z593 74),Z4330,(R (R Z7669 u21 21) u85 85),(R u74 Z593 74)⟩,⟨(R Z1515 u89 89),Z5101,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2305,Z5954,Z2305,Z2305⟩,⟨Z3357,Z6936,Z3357,Z3357⟩⟩,⟨⟨Z764,Z4606,Z764,Z764⟩,⟨(R u96 Z1651 96),Z5242,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6156,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3566,(R Z7147 u118 118),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3654,Z7330,(R u1 Z12 1)⟩,⟨Z895,Z4690,Z895,Z895⟩,⟨(R u50 Z1731 50),Z5272,(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R u50 Z2751 50),Z6290,(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨Z268,Z3870,Z7454,Z268⟩,⟨Z1192,Z4919,Z1192,Z1192⟩,⟨Z1989,Z5511,Z1989,Z1989⟩,⟨Z3037,(R (R Z6478 u21 21) u85 85),Z3037,Z3037⟩⟩,⟨⟨(R u1 Z417 1),Z4148,Z7598,(R u1 Z417 1)⟩,⟨Z1385,Z5013,Z1385,Z1385⟩,⟨Z2209,Z5744,Z2209,Z2209⟩,⟨Z3211,(R (R Z6736 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z646,Z4418,(R Z7715 u89 89),Z646⟩,⟨(R u96 Z1557 96),Z5147,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),Z6030,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3432,(R (R Z6979 u21 21) u85 85),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3704,(R Z7351 u89 89),(R u1 Z100 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z4738,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5305,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2829,Z6336,Z2829,Z2829⟩⟩,⟨⟨(R Z296 u66 66),Z3974,(R (R Z7503 u21 21) u85 85),(R Z296 u66 66)⟩,⟨(R u32 Z1216 32),Z4936,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2035 48),Z5583,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u116 Z3080 116),(R Z6524 u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z512,Z4210,(R (R (R Z7636 u21 21) u85 85) u89 89),Z512⟩,⟨(R u32 Z1424 32),Z5046,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2237 u111 111),Z5800,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3264,(R Z6813 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z680,Z4490,(R Z7759 u118 118),Z680⟩,⟨(R u32 Z1582 32),Z5186,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2408 48),Z6066,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3462,Z7066,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z163,Z3759,Z7403,Z163⟩,⟨(R u116 Z1019 116),Z4774,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1864 116),Z5376,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2930 113),(R (R Z6402 u21 21) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z329,Z4038,Z7528,Z329⟩,⟨Z1260,Z4956,Z1260,Z1260⟩,⟨Z2112,Z5666,Z2112,Z2112⟩,⟨(R (R Z3130 u53 53) u57 57),Z6592,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z548,Z4258,(R (R (R Z7655 u21 21) u85 85) u118 118),Z548⟩,⟨Z1466,Z5069,Z1466,Z1466⟩,⟨(R u112 Z2274 112),Z5859,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3325,(R Z6851 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z738,Z4542,Z7827,Z738⟩,⟨(R u32 Z1635 32),Z5212,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 (R (R (R Z2487 u104 104) u110 110) u111 111) 112),(R (R Z6124 u21 21) u85 85),(R u112 (R (R (R Z2487 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2487 u104 104) u110 110) u111 111) 112)⟩,⟨Z3530,(R (R Z7114 u21 21) u85 85),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3832,(R (R Z7430 u21 21) u85 85),(R u1 Z205 1)⟩,⟨Z1138,Z4860,Z1138,Z1138⟩,⟨Z1922,Z5466,Z1922,Z1922⟩,⟨(R Z2993 u114 114),(R (R Z6453 u21 21) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z356,Z4082,(R Z7559 u118 118),Z356⟩,⟨(R u74 Z1352 74),Z4981,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2172 74),Z5706,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3156,Z6652,Z3156,Z3156⟩⟩,⟨⟨Z601,Z4350,(R (R (R Z7678 u21 21) u85 85) u118 118),Z601⟩,⟨Z1519,Z5110,Z1519,Z1519⟩,⟨Z2312,Z5974,Z2312,Z2312⟩,⟨Z3384,Z6952,Z3384,Z3384⟩⟩,⟨⟨(R Z773 u111 111),Z4620,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u96 Z1655 96),Z5253,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 Z2673 116),Z6164,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3589,Z7156,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3665,(R (R Z7335 u21 21) u85 85),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u50 Z901 50),Z4702,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5281,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨Z2787,(R (R Z6302 u21 21) u85 85),Z2787,Z2787⟩⟩,⟨⟨Z275,Z3875,(R Z7463 u118 118),Z275⟩,⟨(R Z1196 u85 85),Z4924,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1999,Z5540,Z1999,Z1999⟩,⟨(R Z3047 u115 115),(R (R Z6484 u21 21) u85 85),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u1 Z424 1),Z4158,Z7604,(R u1 Z424 1)⟩,⟨Z1405,Z5018,Z1405,Z1405⟩,⟨Z2214,Z5749,Z2214,Z2214⟩,⟨Z3234,(R (R Z6767 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨Z653,Z4438,(R Z7732 u89 89),Z653⟩,⟨(R u96 Z1561 96),Z5156,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2359 48),Z6043,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3437,(R (R Z6987 u89 89) u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3712,Z7358,(R u1 Z104 1)⟩,⟨(R (R Z986 u67 67) u115 115),Z4745,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1820,Z5317,Z1820,Z1820⟩,⟨(R Z2836 u115 115),(R (R Z6353 u21 21) u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z308,Z3982,(R (R Z7508 u21 21) u85 85),Z308⟩,⟨(R u96 Z1229 96),Z4940,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),Z5603,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u116 Z3092 116),Z6536,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z519,Z4218,(R (R (R Z7641 u21 21) u85 85) u89 89),Z519⟩,⟨(R u32 Z1431 32),Z5057,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2242,Z5812,Z2242,Z2242⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6820 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z694 u10 10),Z4502,Z7769,(R Z694 u10 10)⟩,⟨(R u96 Z1602 96),Z5194,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2456 48),(R Z6084 u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3467,Z7082,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z185,Z3763,(R Z7412 u89 89),Z185⟩,⟨(R u116 Z1028 116),Z4787,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5414,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u50 Z2957 50),Z6422,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z336,Z4056,(R Z7534 u118 118),Z336⟩,⟨(R (R Z1280 u17 17) u57 57),Z4966,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R Z2134 u73 73),Z5678,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3134,Z6616,Z3134,Z3134⟩⟩,⟨⟨(R Z561 u73 73),Z4274,(R (R Z7659 u21 21) u85 85),(R Z561 u73 73)⟩,⟨Z1485,Z5074,Z1485,Z1485⟩,⟨(R u112 Z2281 112),Z5868,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3331,Z6887,Z3331,Z3331⟩⟩,⟨⟨Z744,Z4566,Z744,Z744⟩,⟨(R u96 Z1643 96),Z5221,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2518 113),Z6134,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3540,(R Z7126 u89 89),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3857,(R Z7434 u89 89),(R u65 Z225 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4879,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1931,Z5476,Z1931,Z1931⟩,⟨(R Z2998 u114 114),(R (R Z6458 u21 21) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z372,Z4092,(R (R (R Z7567 u21 21) u85 85) u89 89),Z372⟩,⟨Z1362,Z4993,Z1362,Z1362⟩,⟨(R u74 Z2182 74),Z5712,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3166,(R Z6688 u118 118),Z3166,Z3166⟩⟩,⟨⟨Z621,Z4370,(R (R Z7682 u21 21) u85 85),Z621⟩,⟨(R u32 Z1523 32),Z5132,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2316,Z5990,Z2316,Z2316⟩,⟨Z3392,(R (R Z6959 u21 21) u85 85),Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4638,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5260,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z6244,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3615,Z7294,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3672,(R (R Z7340 u21 21) u85 85),(R u1 Z41 1)⟩,⟨(R (R Z932 u66 66) u114 114),Z4720,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1783,Z5287,Z1783,Z1783⟩,⟨Z2807,Z6310,Z2807,Z2807⟩⟩,⟨⟨Z282,Z3879,(R Z7480 u118 118),Z282⟩,⟨(R Z1200 u85 85),Z4928,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2016,Z5544,Z2016,Z2016⟩,⟨Z3052,(R (R Z6492 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z501 74),Z4174,Z7616,(R u74 Z501 74)⟩,⟨(R Z1409 u89 89),Z5029,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2223,Z5760,Z2223,Z2223⟩,⟨Z3250,Z6785,Z3250,Z3250⟩⟩,⟨⟨Z660,Z4462,Z7738,Z660⟩,⟨(R u32 Z1574 32),Z5163,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),Z6052,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3446,Z6993,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z153,Z3719,Z7381,Z153⟩,⟨Z992,Z4758,Z992,Z992⟩,⟨Z1846,Z5342,Z1846,Z1846⟩,⟨(R Z2862 u52 52),Z6362,(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨Z315,Z3998,(R Z7512 u89 89),Z315⟩,⟨(R u96 Z1238 96),Z4944,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),Z5624,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3105,Z6560,Z3105,Z3105⟩⟩,⟨⟨Z531,Z4230,(R (R Z7645 u21 21) u85 85),Z531⟩,⟨(R u96 Z1445 96),Z5061,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2253 48),Z5816,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6825 u21 21) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u74 Z703 74),Z4514,Z7779,(R u74 Z703 74)⟩,⟨(R u96 Z1606 96),Z5198,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2462 48),Z6100,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3503,Z7100,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3823,Z7421,(R (R Z189 u66 66) u67 67)⟩,⟨(R u116 Z1034 116),Z4805,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1900,Z5427,Z1900,Z1900⟩,⟨Z2965,Z6442,Z2965,Z2965⟩⟩,⟨⟨Z346,Z4066,Z7539,Z346⟩,⟨Z1314,Z4971,Z1314,Z1314⟩,⟨Z2144,Z5692,Z2144,Z2144⟩,⟨Z3145,Z6624,Z3145,Z3145⟩⟩,⟨⟨(R Z587 u10 10),Z4314,(R (R Z7664 u21 21) u85 85),(R Z587 u10 10)⟩,⟨Z1502,Z5092,Z1502,Z1502⟩,⟨Z2292,Z5883,Z2292,Z2292⟩,⟨Z3339,Z6932,Z3339,Z3339⟩⟩,⟨⟨Z748,Z4582,Z748,Z748⟩,⟨(R u96 Z1647 96),Z5227,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6142,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3559,Z7133,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3861,(R Z7441 u89 89),(R u65 Z238 65)⟩,⟨Z1155,Z4905,Z1155,Z1155⟩,⟨Z1946,Z5480,Z1946,Z1946⟩,⟨Z3009,(R (R Z6464 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z380,Z4102,(R (R Z7575 u21 21) u85 85),Z380⟩,⟨Z1371,Z4997,Z1371,Z1371⟩,⟨Z2193,Z5723,Z2193,Z2193⟩,⟨Z3181,Z6710,Z3181,Z3181⟩⟩,⟨⟨Z632,Z4384,(R (R Z7686 u21 21) u85 85),Z632⟩,⟨(R u32 Z1533 32),Z5139,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2340,Z6002,Z2340,Z2340⟩,⟨Z3397,Z6970,Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4658,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1712,Z5264,Z1712,Z1712⟩,⟨(R u113 Z2719 113),(R (R Z6248 u21 21) u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3619,(R (R Z7308 u21 21) u85 85),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z7322,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4678,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1727,Z5269,Z1727,Z1727⟩,⟨Z2748,Z6282,Z2748,Z2748⟩⟩,⟨⟨Z262,Z3867,Z7451,Z262⟩,⟨(R Z1174 u21 21),Z4913,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z5502,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z3031,(R (R (R Z6474 u21 21) u85 85) u118 118),Z3031,Z3031⟩⟩,⟨⟨(R Z403 u104 104),Z4130,Z7590,(R Z403 u104 104)⟩,⟨Z1379,Z5004,Z1379,Z1379⟩,⟨Z2204,Z5733,Z2204,Z2204⟩,⟨(R Z3207 u110 110),Z6721,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z640,Z4402,(R Z7703 u89 89),Z640⟩,⟨(R u96 Z1548 96),Z5144,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6024,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3427,(R (R Z6975 u21 21) u85 85),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3699,(R Z7346 u89 89),(R u1 Z91 1)⟩,⟨Z942,Z4733,Z942,Z942⟩,⟨(R Z1812 u115 115),Z5298,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2822,Z6322,Z2822,Z2822⟩⟩,⟨⟨Z293,Z3884,Z7500,Z293⟩,⟨(R u32 Z1210 32),Z4933,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5562,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3075,(R Z6508 u89 89),Z3075,Z3075⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4198,(R (R (R Z7633 u21 21) u85 85) u89 89),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1414 32),Z5036,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2231,Z5792,Z2231,Z2231⟩,⟨(R Z3260 u111 111),(R Z6801 u118 118),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z670 u73 73),Z4482,(R Z7749 u118 118),(R Z670 u73 73)⟩,⟨(R u32 Z1579 32),Z5183,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2405 48),(R Z6060 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3455,Z7055,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z160,Z3739,(R (R Z7399 u21 21) u85 85),Z160⟩,⟨Z1016,Z4769,Z1016,Z1016⟩,⟨(R u116 Z1858 116),Z5373,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2921 113),Z6398,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z323,Z4018,(R Z7521 u89 89),Z323⟩,⟨(R u96 Z1247 96),Z4949,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2108 u33 33) u57 57),Z5661,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R (R Z3126 u53 53) u57 57),Z6574,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z538,Z4246,(R (R Z7651 u21 21) u85 85),Z538⟩,⟨(R u96 Z1456 96),Z5066,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),Z5846,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3322,(R Z6837 u89 89),Z3322,Z3322⟩⟩,⟨⟨Z735,Z4534,Z7796,Z735⟩,⟨(R u32 Z1628 32),Z5206,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2471 48),Z6120,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3512,(R (R Z7110 u21 21) u85 85),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3829,(R (R Z7426 u21 21) u85 85),(R u1 Z195 1)⟩,⟨(R Z1116 u21 21),Z4843,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1912,Z5455,Z1912,Z1912⟩,⟨Z2985,(R (R (R Z6450 u21 21) u85 85) u89 89),Z2985,Z2985⟩⟩,⟨⟨(R Z352 u67 67),Z4076,(R Z7547 u118 118),(R Z352 u67 67)⟩,⟨(R u74 Z1347 74),Z4977,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2166 74),Z5700,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3153,Z6644,Z3153,Z3153⟩⟩,⟨⟨(R u74 Z594 74),Z4334,(R (R Z7670 u21 21) u85 85),(R u74 Z594 74)⟩,⟨(R Z1516 u85 85),Z5103,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2308,Z5956,Z2308,Z2308⟩,⟨Z3372,(R (R Z6947 u21 21) u85 85),Z3372,Z3372⟩⟩,⟨⟨Z767,Z4610,Z767,Z767⟩,⟨(R u96 Z1652 96),Z5247,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z6158,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3572,Z7149,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3656,(R (R (R Z7332 u21 21) u85 85) u89 89),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z897,Z4692,Z897,Z897⟩,⟨(R u50 Z1732 50),Z5274,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u50 Z2752 50),Z6294,(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z269,Z3871,Z7459,Z269⟩,⟨Z1193,Z4921,Z1193,Z1193⟩,⟨Z1990,Z5534,Z1990,Z1990⟩,⟨Z3041,(R (R Z6480 u21 21) u85 85),Z3041,Z3041⟩⟩,⟨⟨(R u1 Z420 1),Z4150,(R Z7600 u118 118),(R u1 Z420 1)⟩,⟨Z1394,Z5014,Z1394,Z1394⟩,⟨Z2210,Z5745,Z2210,Z2210⟩,⟨Z3222,Z6738,Z3222,Z3222⟩⟩,⟨⟨Z647,Z4422,(R Z7716 u89 89),Z647⟩,⟨(R u96 Z1558 96),Z5151,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),Z6032,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3433,(R (R Z6980 u21 21) u85 85),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3706,Z7353,(R u1 Z101 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z4739,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5306,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2833,Z6340,Z2833,Z2833⟩⟩,⟨⟨(R Z298 u66 66),Z3976,(R (R Z7504 u21 21) u85 85),(R Z298 u66 66)⟩,⟨(R u32 Z1218 32),Z4937,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),Z5586,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3081,(R Z6526 u89 89),Z3081,Z3081⟩⟩,⟨⟨Z513,Z4212,(R (R (R (R Z7638 u21 21) u85 85) u89 89) u118 118),Z513⟩,⟨(R u32 Z1425 32),Z5053,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2238 u111 111),Z5801,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6816,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z681,Z4492,(R Z7760 u118 118),Z681⟩,⟨(R u96 Z1599 96),Z5189,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2409 48),Z6070,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3463,Z7068,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z164,Z3760,Z7404,Z164⟩,⟨Z1021,Z4775,Z1021,Z1021⟩,⟨(R Z1866 u104 104),Z5377,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2933 113),(R (R Z6404 u21 21) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z330,Z4050,Z7529,Z330⟩,⟨(R Z1275 u17 17),Z4957,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2130,Z5667,Z2130,Z2130⟩,⟨(R (R Z3131 u53 53) u57 57),Z6594,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z557,Z4262,(R (R Z7656 u21 21) u85 85),Z557⟩,⟨Z1472,Z5070,Z1472,Z1472⟩,⟨(R u112 Z2275 112),Z5862,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3326,(R Z6858 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z740,Z4546,Z7828,Z740⟩,⟨(R u32 Z1636 32),Z5213,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2515 113),(R Z6126 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3531,(R (R Z7115 u21 21) u85 85),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3854,(R (R Z7431 u21 21) u85 85),(R u1 Z207 1)⟩,⟨(R Z1142 u85 85),Z4868,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1923,Z5467,Z1923,Z1923⟩,⟨(R Z2994 u114 114),(R (R Z6454 u21 21) u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z357,Z4084,(R Z7560 u118 118),Z357⟩,⟨(R u74 Z1353 74),Z4983,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2176,Z5707,Z2176,Z2176⟩,⟨Z3157,(R Z6680 u118 118),Z3157,Z3157⟩⟩,⟨⟨(R u74 Z606 74),Z4358,(R (R (R Z7679 u21 21) u85 85) u118 118),(R u74 Z606 74)⟩,⟨(R u32 Z1520 32),Z5122,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2313,(R (R Z5981 u21 21) u85 85),Z2313,Z2313⟩,⟨Z3385,Z6955,Z3385,Z3385⟩⟩,⟨⟨(R Z774 u111 111),Z4626,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u96 Z1656 96),Z5257,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 Z2674 116),Z6166,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3595,(R Z7163 u118 118),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3666,(R (R Z7336 u21 21) u85 85),(R u1 Z36 1)⟩,⟨Z920,Z4706,Z920,Z920⟩,⟨(R (R Z1763 u66 66) u114 114),Z5283,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2795,(R (R Z6303 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨Z276,Z3876,Z7465,Z276⟩,⟨(R Z1197 u85 85),Z4925,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2001,Z5541,Z2001,Z2001⟩,⟨(R Z3049 u115 115),(R (R Z6485 u21 21) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u1 Z426 1),Z4166,Z7605,(R u1 Z426 1)⟩,⟨Z1406,Z5019,Z1406,Z1406⟩,⟨Z2217,Z5752,Z2217,Z2217⟩,⟨Z3235,(R Z6768 u89 89),Z3235,Z3235⟩⟩,⟨⟨Z654,Z4446,Z7733,Z654⟩,⟨Z1570,Z5157,Z1570,Z1570⟩,⟨(R u48 Z2360 48),Z6044,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3439,(R Z6989 u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z141,Z3713,Z7359,Z141⟩,⟨(R (R Z988 u67 67) u115 115),Z4751,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1822,Z5327,Z1822,Z1822⟩,⟨(R Z2838 u115 115),(R (R Z6354 u21 21) u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z309,Z3986,(R (R Z7509 u21 21) u85 85),Z309⟩,⟨(R u96 Z1232 96),Z4941,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),Z5610,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3094,Z6542,Z3094,Z3094⟩⟩,⟨⟨Z522,Z4222,(R (R (R Z7642 u21 21) u85 85) u89 89),Z522⟩,⟨(R u32 Z1432 32),Z5058,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2243 48),Z5813,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6821 u21 21) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z695,Z4506,(R Z7771 u118 118),Z695⟩,⟨(R u96 Z1603 96),Z5195,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2457 48),Z6092,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3498,(R (R Z7083 u21 21) u85 85),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z186,Z3764,Z7413,Z186⟩,⟨Z1029,Z4799,Z1029,Z1029⟩,⟨(R (R Z1896 u33 33) u53 53),Z5417,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2958,Z6424,Z2958,Z2958⟩⟩,⟨⟨Z340,Z4058,Z7536,Z340⟩,⟨Z1307,Z4967,Z1307,Z1307⟩,⟨(R Z2135 u73 73),Z5679,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3135,Z6618,Z3135,Z3135⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4290,(R (R Z7660 u21 21) u85 85),(R (R Z562 u67 67) u73 73)⟩,⟨(R Z1488 u21 21),Z5077,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2285 112),Z5870,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3333,(R (R Z6889 u21 21) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z745,Z4570,Z745,Z745⟩,⟨(R u96 Z1644 96),Z5223,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2519 113),Z6136,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3542,Z7128,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3858,(R Z7435 u89 89),(R u65 Z227 65)⟩,⟨(R (R Z1146 u85 85) u118 118),Z4900,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1934,Z5477,Z1934,Z1934⟩,⟨Z2999,(R (R Z6460 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨Z377,Z4094,(R (R Z7568 u21 21) u85 85),Z377⟩,⟨Z1363,Z4994,Z1363,Z1363⟩,⟨(R Z2183 u110 110),Z5714,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3167,Z6698,Z3167,Z3167⟩⟩,⟨⟨Z622,Z4374,(R (R Z7683 u21 21) u85 85),Z622⟩,⟨(R u32 Z1530 32),Z5133,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2319,Z5992,Z2319,Z2319⟩,⟨Z3393,Z6961,Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4642,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5261,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R Z6245 u21 21) u85 85),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3616,(R (R Z7295 u21 21) u85 85),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3675,(R (R Z7341 u21 21) u85 85),(R u1 Z42 1)⟩,⟨(R (R Z933 u66 66) u114 114),Z4722,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5288,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6312,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z283,Z3880,(R (R Z7489 u21 21) u85 85),Z283⟩,⟨Z1201,Z4929,Z1201,Z1201⟩,⟨Z2019,Z5545,Z2019,Z2019⟩,⟨Z3055,(R Z6496 u89 89),Z3055,Z3055⟩⟩,⟨⟨(R u74 Z504 74),Z4178,Z7617,(R u74 Z504 74)⟩,⟨(R Z1410 u89 89),Z5030,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2224,Z5771,Z2224,Z2224⟩,⟨Z3252,Z6791,Z3252,Z3252⟩⟩,⟨⟨(R Z665 u73 73),Z4466,Z7739,(R Z665 u73 73)⟩,⟨(R u32 Z1575 32),Z5164,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),(R (R Z6053 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3447,Z6999,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z154,Z3721,(R Z7390 u118 118),Z154⟩,⟨Z995,Z4760,Z995,Z995⟩,⟨(R u116 Z1847 116),Z5353,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2865 u52 52),Z6364,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z316,Z4002,(R Z7514 u89 89),Z316⟩,⟨(R u96 Z1241 96),Z4945,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2083,Z5649,Z2083,Z2083⟩,⟨Z3108,Z6564,Z3108,Z3108⟩⟩,⟨⟨Z533,Z4234,(R (R (R Z7647 u21 21) u85 85) u118 118),Z533⟩,⟨(R u96 Z1446 96),Z5062,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),Z5833,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3318,(R (R Z6826 u21 21) u85 85),Z3318,Z3318⟩⟩,⟨⟨Z705,Z4518,Z7780,Z705⟩,⟨(R u96 Z1607 96),Z5199,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2463 48),Z6106,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3505,Z7105,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3824,Z7422,(R (R Z190 u66 66) u67 67)⟩,⟨(R u116 Z1035 116),Z4807,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1901,Z5429,Z1901,Z1901⟩,⟨Z2978,Z6444,Z2978,Z2978⟩⟩,⟨⟨(R Z347 u67 67),Z4068,(R Z7541 u118 118),(R Z347 u67 67)⟩,⟨Z1316,Z4972,Z1316,Z1316⟩,⟨(R Z2158 u10 10),Z5694,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3147,(R Z6634 u118 118),Z3147,Z3147⟩⟩,⟨⟨(R Z588 u10 10),Z4318,(R (R Z7665 u21 21) u85 85),(R Z588 u10 10)⟩,⟨Z1508,Z5093,Z1508,Z1508⟩,⟨Z2295,Z5895,Z2295,Z2295⟩,⟨Z3341,Z6933,Z3341,Z3341⟩⟩,⟨⟨Z749,Z4586,Z749,Z749⟩,⟨(R u96 Z1648 96),Z5230,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u50 (R u49 Z2528 49) 50),Z6143,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3560,Z7134,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3862,(R Z7442 u89 89),(R Z244 u85 85)⟩,⟨Z1165,Z4906,Z1165,Z1165⟩,⟨Z1950,Z5484,Z1950,Z1950⟩,⟨Z3018,(R (R Z6465 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z382,Z4110,(R (R Z7576 u21 21) u85 85),Z382⟩,⟨Z1374,Z4999,Z1374,Z1374⟩,⟨Z2198,Z5727,Z2198,Z2198⟩,⟨Z3182,Z6712,Z3182,Z3182⟩⟩,⟨⟨Z633,Z4386,(R (R Z7687 u21 21) u85 85),Z633⟩,⟨(R u32 Z1534 32),Z5140,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2341,(R Z6012 u118 118),Z2341,Z2341⟩,⟨Z3399,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4662,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1723,Z5265,Z1723,Z1723⟩,⟨(R u113 Z2724 113),(R Z6252 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3620,(R Z7309 u89 89),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,Z7323,(R u1 Z8 1)⟩,⟨Z883,Z4682,Z883,Z883⟩,⟨(R u50 Z1728 50),Z5270,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨Z2749,Z6284,Z2749,Z2749⟩⟩,⟨⟨Z263,Z3868,Z7452,Z263⟩,⟨Z1181,Z4915,Z1181,Z1181⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z5505,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨Z3032,(R (R (R Z6476 u21 21) u85 85) u118 118),Z3032,Z3032⟩⟩,⟨⟨(R Z404 u104 104),Z4142,Z7595,(R Z404 u104 104)⟩,⟨Z1380,Z5006,Z1380,Z1380⟩,⟨Z2205,Z5738,Z2205,Z2205⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z6726 u118 118),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z643,Z4406,(R (R Z7707 u89 89) u118 118),Z643⟩,⟨(R u96 Z1549 96),Z5145,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2346 u110 110),Z6026,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3428,(R (R (R Z6977 u21 21) u85 85) u118 118),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3701,(R (R Z7348 u89 89) u118 118),(R u1 Z92 1)⟩,⟨(R Z957 u17 17),Z4734,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1813 u67 67),Z5303,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2823,Z6324,Z2823,Z2823⟩⟩,⟨⟨(R Z294 u66 66),Z3885,(R (R (R Z7501 u21 21) u85 85) u89 89),(R Z294 u66 66)⟩,⟨(R u32 Z1212 32),Z4934,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5564,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z3077 u52 52),(R (R Z6516 u89 89) u118 118),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4202,(R (R (R Z7634 u21 21) u85 85) u89 89),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1419 32),Z5042,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2235,Z5794,Z2235,Z2235⟩,⟨(R Z3261 u111 111),Z6804,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z671,Z4484,Z7752,Z671⟩,⟨(R u32 Z1580 32),Z5184,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2406 48),Z6062,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3456,(R (R Z7056 u21 21) u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z161,Z3756,(R Z7400 u89 89),Z161⟩,⟨Z1017,Z4770,Z1017,Z1017⟩,⟨Z1859,Z5374,Z1859,Z1859⟩,⟨(R u113 Z2924 113),Z6400,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z326,Z4026,Z7523,Z326⟩,⟨Z1250,Z4950,Z1250,Z1250⟩,⟨(R (R Z2109 u33 33) u57 57),Z5663,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6584 u118 118),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z544,Z4250,(R (R Z7652 u21 21) u85 85),Z544⟩,⟨(R u96 Z1457 96),Z5067,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),Z5849,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3323,(R Z6843 u118 118),Z3323,Z3323⟩⟩,⟨⟨Z736,Z4536,(R Z7809 u118 118),Z736⟩,⟨(R u32 Z1629 32),Z5208,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2482 112),(R (R Z6121 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3514,(R (R Z7111 u21 21) u85 85),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3830,(R (R Z7427 u21 21) u85 85),(R u1 Z199 1)⟩,⟨Z1121,Z4848,Z1121,Z1121⟩,⟨Z1917,Z5459,Z1917,Z1917⟩,⟨Z2988,(R (R (R Z6451 u21 21) u85 85) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z353,Z4078,Z7550,Z353⟩,⟨(R u74 Z1349 74),Z4978,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2170,Z5704,Z2170,Z2170⟩,⟨Z3154,Z6646,Z3154,Z3154⟩⟩,⟨⟨(R u74 Z595 74),Z4338,(R (R Z7671 u21 21) u85 85),(R u74 Z595 74)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5104,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2310,Z5958,Z2310,Z2310⟩,⟨Z3375,(R Z6948 u89 89),Z3375,Z3375⟩⟩,⟨⟨Z771,Z4614,Z771,Z771⟩,⟨(R u96 Z1653 96),Z5248,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 Z2671 116),Z6160,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3574,(R Z7153 u118 118),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3661,(R (R Z7333 u21 21) u85 85),(R u65 Z29 65)⟩,⟨(R u50 Z898 50),Z4694,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1749,Z5275,Z1749,Z1749⟩,⟨Z2754,Z6296,Z2754,Z2754⟩⟩,⟨⟨Z270,Z3872,Z7460,Z270⟩,⟨Z1194,Z4922,Z1194,Z1194⟩,⟨Z1993,Z5537,Z1993,Z1993⟩,⟨Z3044,(R (R Z6481 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨(R u1 Z421 1),Z4152,Z7602,(R u1 Z421 1)⟩,⟨Z1396,Z5015,Z1396,Z1396⟩,⟨Z2211,Z5746,Z2211,Z2211⟩,⟨Z3228,(R Z6743 u118 118),Z3228,Z3228⟩⟩,⟨⟨Z648,Z4426,(R (R Z7726 u89 89) u118 118),Z648⟩,⟨(R u96 Z1559 96),Z5152,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),Z6040,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3434,(R (R Z6981 u21 21) u85 85),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3708,Z7355,(R u1 Z102 1)⟩,⟨Z967,Z4742,Z967,Z967⟩,⟨Z1818,Z5309,Z1818,Z1818⟩,⟨(R Z2834 u115 115),Z6342,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z299 u66 66),Z3978,(R (R Z7505 u21 21) u85 85),(R Z299 u66 66)⟩,⟨(R u32 Z1219 32),Z4938,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),Z5588,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3082,(R Z6528 u89 89),Z3082,Z3082⟩⟩,⟨⟨Z517,Z4214,(R (R (R Z7639 u21 21) u85 85) u89 89),Z517⟩,⟨(R u32 Z1426 32),Z5055,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2240 u111 111),Z5807,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z692 u10 10),Z4494,(R Z7761 u118 118),(R Z692 u10 10)⟩,⟨(R u96 Z1600 96),Z5192,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2410 48),Z6074,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3464,Z7069,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z166,Z3761,Z7409,Z166⟩,⟨(R u116 Z1025 116),Z4778,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1871,Z5379,Z1871,Z1871⟩,⟨(R u113 Z2936 113),(R Z6408 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z334,Z4052,Z7530,Z334⟩,⟨(R (R Z1278 u17 17) u57 57),Z4958,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R Z2131 u73 73),Z5669,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3132,Z6600,Z3132,Z3132⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4266,(R (R Z7657 u21 21) u85 85),(R (R Z559 u67 67) u73 73)⟩,⟨Z1476,Z5071,Z1476,Z1476⟩,⟨(R u112 Z2279 112),Z5864,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3327,(R Z6875 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z741,Z4550,Z7832,Z741⟩,⟨(R u32 Z1638 32),Z5216,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2516 113),Z6130,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3533,(R (R Z7116 u21 21) u85 85),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3855,(R (R Z7432 u21 21) u85 85),(R u1 Z212 1)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4870,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1924,Z5470,Z1924,Z1924⟩,⟨(R Z2996 u114 114),(R (R Z6456 u21 21) u85 85),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z359,Z4086,Z7564,Z359⟩,⟨(R Z1355 u89 89),Z4985,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u74 Z2177 74),Z5710,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3158,(R Z6684 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z616,Z4362,(R (R (R Z7680 u21 21) u85 85) u118 118),Z616⟩,⟨(R u32 Z1521 32),Z5127,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2314,(R (R Z5982 u21 21) u85 85),Z2314,Z2314⟩,⟨Z3386,Z6956,Z3386,Z3386⟩⟩,⟨⟨(R Z775 u111 111),Z4630,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u96 Z1657 96),Z5258,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z6168,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3613,(R Z7164 u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3668,(R (R (R Z7338 u21 21) u85 85) u118 118),(R u1 Z38 1)⟩,⟨(R Z930 u66 66),Z4710,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1765,Z5284,Z1765,Z1765⟩,⟨Z2796,(R (R Z6304 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨Z277,Z3877,Z7466,Z277⟩,⟨(R Z1198 u85 85),Z4926,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2002,Z5542,Z2002,Z2002⟩,⟨(R Z3050 u115 115),(R (R Z6488 u21 21) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u74 Z497 74),Z4170,(R Z7607 u118 118),(R u74 Z497 74)⟩,⟨(R Z1407 u89 89),Z5020,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2218,Z5757,Z2218,Z2218⟩,⟨Z3236,Z6777,Z3236,Z3236⟩⟩,⟨⟨Z658,Z4450,(R Z7736 u118 118),Z658⟩,⟨Z1572,Z5158,Z1572,Z1572⟩,⟨(R u48 Z2361 48),Z6046,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3443,(R Z6990 u89 89),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z146,Z3716,Z7360,Z146⟩,⟨Z989,Z4754,Z989,Z989⟩,⟨(R Z1843 u52 52),Z5330,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2839 u115 115),(R (R Z6355 u21 21) u85 85),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z310,Z3990,(R (R Z7510 u21 21) u85 85),Z310⟩,⟨(R u96 Z1235 96),Z4942,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z5611,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u116 Z3098 116),Z6544,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z529,Z4226,(R (R Z7643 u21 21) u85 85),Z529⟩,⟨(R u96 Z1440 96),Z5059,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),Z5814,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6822 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z697 u10 10),Z4510,Z7774,(R Z697 u10 10)⟩,⟨(R u96 Z1604 96),Z5196,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2458 48),Z6094,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3500,(R Z7096 u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z187,Z3810,Z7415,Z187⟩,⟨(R u116 Z1030 116),Z4803,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5422,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2959,(R Z6432 u118 118),Z2959,Z2959⟩⟩,⟨⟨Z341,Z4060,Z7537,Z341⟩,⟨Z1309,Z4969,Z1309,Z1309⟩,⟨Z2136,Z5681,Z2136,Z2136⟩,⟨Z3139,Z6620,Z3139,Z3139⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4302,(R (R (R Z7662 u21 21) u85 85) u118 118),(R (R Z564 u67 67) u73 73)⟩,⟨Z1489,Z5078,Z1489,Z1489⟩,⟨(R u112 Z2286 112),Z5871,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3335,(R (R Z6920 u21 21) u85 85),Z3335,Z3335⟩⟩,⟨⟨Z746,Z4574,Z746,Z746⟩,⟨(R u96 Z1645 96),Z5224,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2520 113),Z6138,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3555,Z7129,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3859,(R Z7436 u89 89),(R u65 Z231 65)⟩,⟨(R Z1147 u118 118),Z4903,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1937,Z5478,Z1937,Z1937⟩,⟨Z3005,(R (R Z6461 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z378,Z4098,(R (R Z7569 u21 21) u85 85),Z378⟩,⟨Z1368,Z4995,Z1368,Z1368⟩,⟨Z2189,Z5720,Z2189,Z2189⟩,⟨Z3175,Z6704,Z3175,Z3175⟩⟩,⟨⟨Z628,Z4378,(R (R Z7684 u21 21) u85 85),Z628⟩,⟨(R u32 Z1531 32),Z5137,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,Z5994,Z2338,Z2338⟩,⟨Z3394,(R Z6966 u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4646,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5262,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z6246 u21 21) u85 85),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3617,(R Z7296 u89 89),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3677,(R (R Z7342 u21 21) u85 85),(R u1 Z45 1)⟩,⟨(R (R Z934 u66 66) u114 114),Z4726,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5290,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨Z2815,Z6314,Z2815,Z2815⟩⟩,⟨⟨Z287,Z3881,Z7492,Z287⟩,⟨(R u32 Z1203 32),Z4930,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2022,Z5546,Z2022,Z2022⟩,⟨Z3056,(R Z6498 u89 89),Z3056,Z3056⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4186,Z7630,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1411,Z5033,Z1411,Z1411⟩,⟨Z2225,Z5776,Z2225,Z2225⟩,⟨Z3255,Z6792,Z3255,Z3255⟩⟩,⟨⟨(R Z666 u73 73),Z4470,Z7741,(R Z666 u73 73)⟩,⟨(R u32 Z1576 32),Z5167,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2402 48),(R (R Z6054 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3451,Z7000,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z155,Z3724,Z7393,Z155⟩,⟨Z997,Z4762,Z997,Z997⟩,⟨Z1848,Z5362,Z1848,Z1848⟩,⟨(R Z2866 u52 52),Z6368,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z320,Z4006,(R Z7515 u89 89),Z320⟩,⟨(R u96 Z1242 96),Z4946,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2084,Z5652,Z2084,Z2084⟩,⟨Z3109,Z6568,Z3109,Z3109⟩⟩,⟨⟨Z534,Z4236,(R (R Z7648 u21 21) u85 85),Z534⟩,⟨(R u96 Z1450 96),Z5063,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),Z5834,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3319,(R (R Z6827 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨(R u74 Z714 74),Z4522,Z7781,(R u74 Z714 74)⟩,⟨(R u96 Z1608 96),Z5201,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2465 48),Z6110,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3506,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3826,(R (R (R Z7423 u21 21) u85 85) u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨Z1036,Z4812,Z1036,Z1036⟩,⟨Z1905,Z5430,Z1905,Z1905⟩,⟨Z2979,Z6446,Z2979,Z2979⟩⟩,⟨⟨(R Z348 u67 67),Z4070,Z7542,(R Z348 u67 67)⟩,⟨(R Z1328 u10 10),Z4973,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2159 u10 10),Z5696,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3150,(R Z6636 u118 118),Z3150,Z3150⟩⟩,⟨⟨Z590,Z4322,(R (R Z7666 u21 21) u85 85),Z590⟩,⟨(R (R Z1513 u85 85) u89 89),Z5094,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2301,(R Z5934 u118 118),Z2301,Z2301⟩,⟨Z3351,(R (R Z6934 u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨Z761,Z4590,Z761,Z761⟩,⟨(R u96 Z1649 96),Z5236,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6150 u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3561,Z7135,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z247,Z3863,Z7444,Z247⟩,⟨Z1167,Z4910,Z1167,Z1167⟩,⟨Z1957,Z5487,Z1957,Z1957⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6466 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z385,Z4118,(R (R Z7577 u21 21) u85 85),Z385⟩,⟨Z1375,Z5000,Z1375,Z1375⟩,⟨Z2200,Z5728,Z2200,Z2200⟩,⟨Z3184,Z6717,Z3184,Z3184⟩⟩,⟨⟨Z634,Z4390,(R Z7690 u89 89),Z634⟩,⟨(R u32 Z1535 32),Z5141,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6018,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3422,(R (R Z6972 u21 21) u85 85),Z3422,Z3422⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4666,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u50 Z1724 50),Z5266,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R (R Z2731 u85 85) u118 118),Z6256,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3642,Z7311,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36478 ok36478)
