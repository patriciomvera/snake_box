import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s36967 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3424597) (lf 1062977063193772136) (lf 2113540)) (node (lf 99517413499013) (lf 8043735265026314502172) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 1117005965742243918) (lf 1646665) (lf 1646665)) (node (lf 9150666052578913616040) (lf 7748542312855034740744) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 111061010333835) (lf 7822104113566684741648) (lf 111061010333835) (lf 111061010333835)) (node (lf 103365905588388) (lf 9298140884738121613342) (lf 103365905588388) (lf 103365905588388)) (node (lf 5436465229) (lf 909815644944941070) (lf 5436465229) (lf 5436465229)) (node (lf 1007733) (lf 7453232284685629177876) (lf 1007733) (lf 1007733))) (node (node (lf 99516339658901) (lf 7896125277042280857616) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148056213) (lf 7527172396562072010796) (lf 12148056213) (lf 12148056213)) (node (lf 16711885001) (lf 1071945232335880218) (lf 16711885001) (lf 16711885001)) (node (lf 69827243663423) (lf 8707601877799440515098) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 102815008792731) (lf 1134990677437808664) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341855) (lf 981883683269722164) (lf 8523341855) (lf 8523341855)) (node (lf 14967070927) (lf 1062964971585765458) (lf 14967070927) (lf 14967070927)) (node (lf 3391773) (lf 9224317882944665042980) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1220741) (lf 3228009) (lf 1220741) (lf 1220741)) (node (lf 100616656707719) (lf 7600815249972386922526) (lf 100616656707719) (lf 100616656707719)) (node (lf 50033081294923) (lf 9298276037806919712880) (lf 50033081294923) (lf 50033081294923)) (node (lf 1639378441399271468) (lf 6051225688587089690638) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 43432789811215) (lf 8043483056850111528976) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026049777679) (lf 9150368779262130241576) (lf 61026049777679) (lf 61026049777679)) (node (lf 14363033811) (lf 1157509776561881108) (lf 14363033811) (lf 14363033811)) (node (lf 16644751542) (lf 8707809040083765051412) (lf 16644751542) (lf 16644751542))) (node (node (lf 47832447049751) (lf 6862891440528599253016) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639541) (lf 9298276000423524368428) (lf 8120639541) (lf 8120639541)) (node (lf 138003542139091) (lf 1071946878649925665) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195139) (lf 891797396399898650) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025429) (lf 711654511487467548) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564857) (lf 1135007170112225334) (lf 1564857) (lf 1564857)) (node (lf 2105567) (lf 1157555961956515948) (lf 2105567) (lf 2105567)) (node (lf 3260711) (lf 9224263840848648126502) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40133852209157) (lf 3482023) (lf 40133852209157) (lf 40133852209157)) (node (lf 89464347826477860678582280) (lf 783713205037154334) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1679437) (lf 738678858701897736) (lf 1679437) (lf 1679437)) (node (lf 9298240007367613317292) (lf 7748380186566983991310) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113811198697611) (lf 6715389541134645952528) (lf 113811198697611) (lf 113811198697611)) (node (lf 7583703085) (lf 900812292907139112) (lf 7583703085) (lf 7583703085)) (node (lf 990910679573217428) (lf 88520619098132) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 69827377979451) (lf 9224065673668950442006) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 963870386419859607) (lf 7379454317788934766616) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11585104751533025091610) (lf 9150485876150976970798) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1810525) (lf 1157554857747251238) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 9224416956638909235226) (lf 3178761) (lf 3178761))) (node (node (lf 34636696838159) (lf 6862972507520915324956) (lf 34636696838159) (lf 34636696838159)) (node (lf 15369609417) (lf 1116994970625966138) (lf 15369609417) (lf 15369609417)) (node (lf 15906676901) (lf 7748299118475156291592) (lf 15906676901) (lf 15906676901)) (node (lf 3522871) (lf 9224434977634488516646) (lf 3522871) (lf 3522871)))) (node (node (node (lf 84122371432581) (lf 3441021) (lf 84122371432581) (lf 84122371432581)) (node (lf 8560118009301034107016) (lf 837756400565698590) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100948774286038799349235726) (lf 88519813791752) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080995317913600174) (lf 7748326146669990330388) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 87970662170760) (lf 7895990169053459496976) (lf 87970662170760) (lf 87970662170760)) (node (lf 1491124) (lf 1134999473530830888) (lf 1491124) (lf 1491124)) (node (lf 14430036119) (lf 1157555956185153558) (lf 14430036119) (lf 14430036119)) (node (lf 2072701) (lf 9224263832052555104278) (lf 2072701) (lf 2072701))) (node (node (lf 119307280507017) (lf 918817895323631640) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685107357) (lf 981880384734838830) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 141300532674630) (lf 14832803997) (lf 14832803997)) (node (lf 3178773) (lf 7748524313849688014884) (lf 3178773) (lf 3178773))) (node (node (lf 270361) (lf 7600896313666168111132) (lf 270361) (lf 270361)) (node (lf 179225630408775) (lf 954875279644983372) (lf 179225630408775) (lf 179225630408775)) (node (lf 66527500509225) (lf 6125057697579801018376) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375433) (lf 8781596046065551425610) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 9262121092) (lf 3391835) (lf 1126029657402933356) (lf 9262121092)) (node (lf 1026915284316102788) (lf 8043744272225569259548) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 99135754527527676485877768) (lf 1080980467258097748) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846282987) (lf 8707809033486695284744) (lf 16846282987) (lf 16846282987))) (node (node (lf 3020136465) (lf 9297843639466133225488) (lf 3020136465) (lf 3020136465)) (node (lf 129754989961380) (lf 1134993975972691998) (lf 129754989961380) (lf 129754989961380)) (node (lf 5436448841) (lf 1044923633766301710) (lf 5436448841) (lf 5436448841)) (node (lf 8121131093) (lf 8781397857995132813332) (lf 8121131093) (lf 8121131093))) (node (node (lf 117110136316053) (lf 7822347307946563190800) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639143) (lf 9150503889449974857772) (lf 12416639143) (lf 12416639143)) (node (lf 51133398212635) (lf 1125988427864424474) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457138711704186097745982) (lf 7305658335394219212826) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 120409073885339) (lf 6641539521041959993372) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292335) (lf 8043618185729653817398) (lf 12819292335) (lf 12819292335)) (node (lf 14966972575) (lf 115456506216481) (lf 14966972575) (lf 14966972575)) (node (lf 3359007) (lf 9224416962136467374116) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 819750800968704134) (lf 6862963501421172195358) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 181425459019851) (lf 88519813898248) (lf 181425459019851) (lf 181425459019851)) (node (lf 130307900154029) (lf 693632415725469710) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1216014782356914191) (lf 6862900443329807499280) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 131403384938639) (lf 7379517376979811090472) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158293) (lf 1157516373631746068) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 8707908119275567382548) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 87421443301511) (lf 8855139800492854706200) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639157) (lf 7600878309163263246382) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 141298250973220) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 8707773014585280905242) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736280084) (lf 8855193845887406506012) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548473) (lf 8855355991966666555450) (lf 1548473) (lf 1548473)) (node (lf 1810593) (lf 1157562559026380908) (lf 1810593) (lf 1810593)) (node (lf 3424553) (lf 8781559997477323096102) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40134926016521) (lf 3375481) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318121824393) (lf 8043591150937750011934) (lf 97318121824393) (lf 97318121824393)) (node (lf 15906480331) (lf 891801246032773128) (lf 15906480331) (lf 15906480331)) (node (lf 62129856700463) (lf 9224119712466432475150) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7600770206283894702214) (lf 7600833256674315042832) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879702701) (lf 9150512894450206359592) (lf 11879702701) (lf 11879702701)) (node (lf 12617996333166656798742) (lf 725164212468531222) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 8523833435) (lf 7748371183765775745046) (lf 8523833435) (lf 8523833435))) (node (node (lf 13745439023113) (lf 7895981166252251250712) (lf 13745439023113) (lf 13745439023113)) (node (lf 16845889723) (lf 918829989951537198) (lf 16845889723) (lf 16845889723)) (node (lf 6241869853) (lf 1125991177113255974) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 1071941381495046170) (lf 3178765) (lf 3178765))) (node (node (lf 86441664369572614550798350) (lf 8855220867485170778140) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 15369576581) (lf 927851482857455688) (lf 15369576581) (lf 15369576581)) (node (lf 15638257863) (lf 666607519426314248) (lf 15638257863) (lf 15638257863)) (node (lf 3408193) (lf 909835984165224518) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110511187435657) (lf 3383707) (lf 110511187435657) (lf 110511187435657)) (node (lf 19998818348) (lf 8043699237328807100446) (lf 19998818348) (lf 19998818348)) (node (lf 131406606491851) (lf 725160913396727822) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129856946281) (lf 693635714260353044) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 810727106220032016) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 7600842279266732589100) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120901717) (lf 738678859909857306) (lf 8120901717) (lf 8120901717)) (node (lf 68727329366077) (lf 8707908120375079010326) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7969822190145161576584) (lf 9150539907251877609496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091061) (lf 1116988373556199470) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 1157540566511796298) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 891802893958037540) (lf 3277079) (lf 3277079))) (node (node (lf 1319065) (lf 9297996768450533867548) (lf 1319065) (lf 1319065)) (node (lf 127007486189767) (lf 9150666036628746534988) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608430249) (lf 8707601867903835865096) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162443) (lf 9224416983027188301898) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 30239724216359) (lf 981870489130188828) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512009) (lf 1080981566769725526) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 1062924286635638792) (lf 1941613) (lf 1941613))) (node (node (lf 5167751173) (lf 6420169578360718196752) (lf 5167751173) (lf 5167751173)) (node (lf 7449485359) (lf 9150359772062875484200) (lf 7449485359) (lf 7449485359)) (node (lf 5436416017) (lf 1157555955648282638) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 7748524305053594992660) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954848893111279748) (lf 8043744265628499492880) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1564855) (lf 9298086849239174463532) (lf 1564855) (lf 1564855)) (node (lf 67626072694859) (lf 891802896977936420) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056893) (lf 8781397861293667696666) (lf 1056893) (lf 1056893))) (node (node (lf 120409073868939) (lf 7526983236581629083676) (lf 120409073868939) (lf 120409073868939)) (node (lf 516153) (lf 900819989488533558) (lf 516153) (lf 516153)) (node (lf 761945) (lf 1157554862176436328) (lf 761945) (lf 761945)) (node (lf 3178789) (lf 1071946879053185060) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3244399) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981531652230) (lf 6715398556030482104350) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410282221707) (lf 141303216980001) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104396091565) (lf 7748371179367729233934) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113809185431691) (lf 7895918111459421437968) (lf 113809185431691) (lf 113809185431691)) (node (lf 1071953480082833550) (lf 7379535391378320605224) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 102762974726248130400632852) (lf 945837291111456788) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13872528070709319761976) (lf 9224434967738883866644) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 118207768879239) (lf 6420178589958019465240) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622761) (lf 8043618181331607306286) (lf 12416622761) (lf 12416622761)) (node (lf 138003407855819) (lf 1157533967026012198) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326211) (lf 8560235090792355086362) (lf 3326211) (lf 3326211))) (node (node (lf 990895282853224596) (lf 7527046286976412385308) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1515697) (lf 927843786276061242) (lf 1515697) (lf 1515697)) (node (lf 1892581) (lf 1157562559160598638) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 8707809049979369701414) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205152083120300036) (lf 3473785) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 101716168319113) (lf 7379535385880762466334) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535523139655) (lf 945844441561317384) (lf 44535523139655) (lf 44535523139655)) (node (lf 1648386740299874350) (lf 1071934784425279502) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7600842271574514024582) (lf 9150359758868735950864) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879686313) (lf 8855401018067335692328) (lf 11879686313) (lf 11879686313)) (node (lf 119311441649815) (lf 891801246972297238) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067032763) (lf 738672810045767702) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 48929945346057) (lf 7822230218754297856024) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094124061) (lf 9150512897748741242926) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 945864784204152902) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 7453232293481722200100) (lf 3244303) (lf 3244303))) (node (node (lf 122606218043535) (lf 9150395794262824747036) (lf 122606218043535) (lf 122606218043535)) (node (lf 125358554317000) (lf 9298239987019668127816) (lf 125358554317000) (lf 125358554317000)) (node (lf 16040911015) (lf 6051225685288554807304) (lf 16040911015) (lf 16040911015)) (node (lf 3522881) (lf 9224317901636362715206) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7379382255801213173892) (lf 3539327) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 401453) (lf 9150512888952648220702) (lf 401453) (lf 401453)) (node (lf 122609439662223) (lf 725164211931660302) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279994892218925104) (lf 7453223277486374420500) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 46732801155093) (lf 819734305474789392) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987297813) (lf 783720901618548780) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901657) (lf 1157533966220705818) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672121417788) (lf 9224434968838395494422) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 50029859676187) (lf 9150548914451132366872) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341815) (lf 900818889976905780) (lf 4228341815) (lf 4228341815)) (node (lf 6376087583) (lf 1071967772794011722) (lf 6376087583) (lf 6376087583)) (node (lf 3473689) (lf 8707773020082839044132) (lf 3473689) (lf 3473689))) (node (node (lf 1315075283132653572) (lf 8043681221830785957916) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 127007083520135) (lf 1117004866230616140) (lf 127007083520135) (lf 127007083520135)) (node (lf 136905372803241) (lf 7305658325498614562824) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293515) (lf 8781695129655400267858) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 161631833538599) (lf 1134992876461064220) (lf 161631833538599) (lf 161631833538599)) (node (lf 14564270217) (lf 1080983765792981082) (lf 14564270217) (lf 14564270217)) (node (lf 68726792233005) (lf 6051198666989325418510) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1207006484530069508) (lf 7526974222785304559632) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 7449468967) (lf 7600842277067709333544) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1157562552718147598) (lf 5839167571) (lf 5839167571)) (node (lf 16711868599) (lf 8560199058696801173524) (lf 16711868599) (lf 16711868599))) (node (node (lf 1237015) (lf 5829873772398985314328) (lf 1237015) (lf 1237015)) (node (lf 12282290327) (lf 9298140892434703007788) (lf 12282290327) (lf 12282290327)) (node (lf 104575551798932480008470554) (lf 945846092506480676) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105593) (lf 7748524308352129875994) (lf 2105593) (lf 2105593))) (node (node (lf 981886983818403978) (lf 8043492070646436053020) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 499745) (lf 981884782781349942) (lf 499745) (lf 499745)) (node (lf 1056849) (lf 141302814376040) (lf 1056849) (lf 1056849)) (node (lf 3309861) (lf 8560181054193896308774) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128487) (lf 7895990176750040891422) (lf 57727649128487) (lf 57727649128487)) (node (lf 981897982156300426) (lf 725160912994074632) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9298240007368016167084) (lf 738668411999256590) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 113810124972175) (lf 6420223621556246741008) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288719377) (lf 7600959370658021179432) (lf 3288719377) (lf 3288719377)) (node (lf 121510330785941) (lf 1157552657516003348) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153058409375531192) (lf 6051225692985136201750) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 118209782210711) (lf 7895918115857467949080) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622825) (lf 837765196658720814) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675210) (lf 1157540564095877158) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3482023) (lf 9224317877447106904090) (lf 3482023) (lf 3482023))) (node (node (lf 52228882915351) (lf 8855211860285916020764) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105521) (lf 9298140900131284402234) (lf 2105521) (lf 2105521)) (node (lf 15906709733) (lf 5534689829625983565832) (lf 15906709733) (lf 15906709733)) (node (lf 3309867) (lf 1044926380800540710) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110510650499207) (lf 3219847) (lf 110510650499207) (lf 110510650499207)) (node (lf 8560118009301034123428) (lf 8043618172535514284062) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 43435743043599) (lf 1062938031873163272) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407143362735) (lf 6051225691885624573972) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 5435957263) (lf 6862972500923845558288) (lf 5435957263) (lf 5435957263)) (node (lf 16174686377) (lf 9298239969427482083368) (lf 16174686377) (lf 16174686377)) (node (lf 118211661586583) (lf 1044923634303172630) (lf 118211661586583) (lf 118211661586583)) (node (lf 138555311210682) (lf 7748380190965030502422) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 84628054252200188107210772) (lf 819738703521300504) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107757) (lf 9150548926545760272430) (lf 8389107757) (lf 8389107757)) (node (lf 16980353243) (lf 1157554859894734918) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 8781397866791225835556) (lf 3440913) (lf 3440913))) (node (node (lf 8191210140627843072142) (lf 8043600157037493141532) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125358554316932) (lf 8043708269816829296716) (lf 125358554316932) (lf 125358554316932)) (node (lf 1908841) (lf 8707556831907562078216) (lf 1908841) (lf 1908841)) (node (lf 3227975) (lf 9224434995226674561094) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7379454317793767399556) (lf 6346364587667236257808) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 892973) (lf 954849990877544478) (lf 892973) (lf 892973)) (node (lf 999912930287337614) (lf 747686058359308302) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9445818464107210014896) (lf 8781388850795878055956) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10182981046451145187332) (lf 7600959357463881646096) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12416622757) (lf 8043618180232095678508) (lf 12416622757) (lf 12416622757)) (node (lf 14564384921) (lf 1044923634571608090) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609606910140) (lf 7305649328194964455450) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1270064574955225115) (lf 981868290106933272) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4228309023) (lf 927840487741177908) (lf 4228309023) (lf 4228309023)) (node (lf 8523604047) (lf 1126010968322555978) (lf 8523604047) (lf 8523604047)) (node (lf 3244315) (lf 8560235096289913225252) (lf 3244315) (lf 3244315))) (node (node (lf 95119098552453) (lf 918820094346887196) (lf 95119098552453) (lf 95119098552453)) (node (lf 963883583378350214) (lf 981897976920883278) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 9150666052579048063144) (lf 9224119709167897591816) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195219) (lf 1062964968565866578) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 1106053) (lf 3473749) (lf 1071984262448529512) (lf 1106053)) (node (lf 125906229502117) (lf 9150539909450900865052) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 1135020364251758670) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 909801899304763400) (lf 16040960235) (lf 16040960235))) (node (node (lf 1946296325) (lf 7895891089861657165840) (lf 1946296325) (lf 1946296325)) (node (lf 1062952877965025444) (lf 981871588641816606) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436465225) (lf 1157536164438687758) (lf 5436465225) (lf 5436465225)) (node (lf 958547) (lf 7748380189865518874644) (lf 958547) (lf 958547))) (node (node (lf 117108525703317) (lf 9150503874056812068880) (lf 117108525703317) (lf 117108525703317)) (node (lf 846777897163456660) (lf 7600977387255553949740) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14564270233) (lf 1157555956453589018) (lf 14564270233) (lf 14564270233)) (node (lf 14093889002893577404510) (lf 8781388854094412939290) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 120407194837147) (lf 6198817663272125448220) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325111) (lf 1080962875072053300) (lf 12819325111) (lf 12819325111)) (node (lf 14967070879) (lf 1157554860700041298) (lf 14967070879) (lf 14967070879)) (node (lf 3440925) (lf 8707908128071660404772) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1351813) (lf 3309929) (lf 1351813) (lf 1351813)) (node (lf 127005875314855) (lf 8043537107742221467678) (lf 127005875314855) (lf 127005875314855)) (node (lf 1486237360290627659) (lf 1117024657439916144) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 132507057873069) (lf 7453178238191565750286) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43433863553039) (lf 702640715162943504) (lf 43433863553039) (lf 43433863553039)) (node (lf 61027123585039) (lf 9297942731852075089960) (lf 61027123585039) (lf 61027123585039)) (node (lf 14631469267) (lf 738678859507204116) (lf 14631469267) (lf 14631469267)) (node (lf 136354878636214) (lf 8781596016378737475604) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 1252030385236410391) (lf 7526974227183351070744) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 3825541145) (lf 1116987274044571692) (lf 3825541145) (lf 3825541145)) (node (lf 121510733439131) (lf 1071946879925600292) (lf 121510733439131) (lf 121510733439131)) (node (lf 3219847) (lf 9224263834251578359834) (lf 3219847) (lf 3219847))) (node (node (lf 51129237069845) (lf 6641584557038233780252) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564849) (lf 8043681238323460374586) (lf 1564849) (lf 1564849)) (node (lf 1826977) (lf 129753177555052) (lf 1826977) (lf 1826977)) (node (lf 3309863) (lf 7748542329347709157414) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40134925950981) (lf 3506545) (lf 40134925950981) (lf 40134925950981)) (node (lf 89464347826477860678565896) (lf 6862999530218191224862) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7315497035) (lf 1157515273314795528) (lf 7315497035) (lf 7315497035)) (node (lf 1957999) (lf 8707610878401625505806) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955783) (lf 6862963493724590800912) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288670225) (lf 8855355982071061905448) (lf 3288670225) (lf 3288670225)) (node (lf 1761367) (lf 141297177231380) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 6125057705276382412822) (lf 8389615707) (lf 8389615707))) (node (node (lf 963870386017198214) (lf 8043537104443686584344) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685107355) (lf 900815591442022446) (lf 12685107355) (lf 12685107355)) (node (lf 6241869909) (lf 1071947981584711718) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 8781713113267584204826) (lf 3211529) (lf 3211529))) (node (node (lf 52228882882575) (lf 7527055294175667142684) (lf 52228882882575) (lf 52228882882575)) (node (lf 13758963845) (lf 918844283602698312) (lf 13758963845) (lf 13758963845)) (node (lf 1876133) (lf 8559955857719852957704) (lf 1876133) (lf 1876133)) (node (lf 3522875) (lf 1071947978564812838) (lf 3522875) (lf 3522875)))) (node (node (node (lf 92919001325701) (lf 3506557) (lf 92919001325701) (lf 92919001325701)) (node (lf 3959808045) (lf 7600959365160463040542) (lf 3959808045) (lf 3959808045)) (node (lf 122609439695047) (lf 141296371925000) (lf 122609439695047) (lf 122609439695047)) (node (lf 1080995317645164718) (lf 8559982885914686996500) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 96767761850510) (lf 8043564121643404345360) (lf 96767761850510) (lf 96767761850510)) (node (lf 1523892) (lf 6715398563727063498796) (lf 1523892) (lf 1523892)) (node (lf 8191327264458147414166) (lf 88520753315862) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727732084845) (lf 8781596017478249103382) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6789122479188201341064) (lf 7822347312344609701912) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980091067) (lf 9150666020136072118318) (lf 16980091067) (lf 16980091067)) (node (lf 16980353229) (lf 1126008769299300422) (lf 16980353229) (lf 16980353229)) (node (lf 3227925) (lf 8560181053094384680996) (lf 3227925) (lf 3227925))) (node (node (lf 270353) (lf 8043618171436002656284) (lf 270353) (lf 270353)) (node (lf 179226167279687) (lf 8855419052257054507084) (lf 179226167279687) (lf 179226167279687)) (node (lf 1621357445551554600) (lf 7305649318299359805448) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3424585) (lf 945866980207509578) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1089541) (lf 3539291) (lf 1126030756914561134) (lf 1089541)) (node (lf 1026919682362613892) (lf 8855419025868775440412) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12101532535098593320968) (lf 1117009264277127252) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16040943819) (lf 8781596009781667708936) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167620113) (lf 684626316653428752) (lf 5167620113) (lf 5167620113)) (node (lf 1062952877965025444) (lf 6420241649148895789096) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7583965261) (lf 1157552657113350158) (lf 7583965261) (lf 7583965261)) (node (lf 8121131061) (lf 747678909788897300) (lf 8121131061) (lf 8121131061))) (node (node (lf 117110136348821) (lf 8043708236831480463376) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515703) (lf 9298077842039919706156) (lf 1515703) (lf 1515703)) (node (lf 67626341195859) (lf 1157562553523453978) (lf 67626341195859) (lf 67626341195859)) (node (lf 14093889002892771967038) (lf 7453232287984164061210) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 102815008776331) (lf 6715326497336932417564) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819292319) (lf 837769594705231926) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 115457378910290) (lf 778333) (lf 778333)) (node (lf 3408159) (lf 8781713118765142343716) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981531660455) (lf 7527046288075924013086) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 120410416455883) (lf 88521021857818) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507057823949) (lf 6125057700878335901710) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1216014783430656015) (lf 7379409277394614468624) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 131404458745999) (lf 8855256902879259574312) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327403610133) (lf 891801246838079508) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528305946681) (lf 1044916485195890708) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 100615985504407) (lf 9150287705672744402968) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639145) (lf 819750798149206062) (lf 12416639145) (lf 12416639145)) (node (lf 138003676356819) (lf 1125990077601628196) (lf 138003676356819) (lf 138003676356819)) (node (lf 3285391) (lf 8781559990880253329434) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230805) (lf 6420241642551826022428) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548465) (lf 918836587021303866) (lf 1548465) (lf 1548465)) (node (lf 2105561) (lf 130852689182830) (lf 2105561) (lf 2105561)) (node (lf 3457321) (lf 909818391979180070) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402121) (lf 810734802801426462) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906611405) (lf 1157533965012746248) (lf 15906611405) (lf 15906611405)) (node (lf 69826438094895) (lf 8781596013080202592270) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7600842263877932630150) (lf 7822194185559232315408) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879702697) (lf 9298086847040151207976) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748167) (lf 738678859641421846) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523833403) (lf 8560027923010472411158) (lf 8523833403) (lf 8523833403))) (node (node (lf 31337759301653) (lf 8043555118842196099096) (lf 31337759301653) (lf 31337759301653)) (node (lf 16845856923) (lf 7896134300734210031662) (lf 16845856923) (lf 16845856923)) (node (lf 8389369941) (lf 1157562554328760358) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 9224443978236673507354) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614550765582) (lf 783712105525526556) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 15369674957) (lf 8855401035659521736776) (lf 15369674957) (lf 15369674957)) (node (lf 15638257831) (lf 9224038644374604775432) (lf 15638257831) (lf 15638257831)) (node (lf 3440961) (lf 9224281872839343685702) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110512261177481) (lf 3441023) (lf 110512261177481) (lf 110512261177481)) (node (lf 19998916652) (lf 8855355976573503766558) (lf 19998916652) (lf 19998916652)) (node (lf 122609439694991) (lf 1157506477624295438) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129856913457) (lf 9224065672569438814228) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 15944596496389) (lf 7527091316375616405520) (lf 15944596496389) (lf 15944596496389)) (node (lf 33538661720085) (lf 8043564137036567134252) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973385241) (lf 747686059164614682) (lf 5973385241) (lf 5973385241)) (node (lf 68727329235005) (lf 1044917584707518486) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7969822190145161560200) (lf 9298113859841822457880) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12684992669) (lf 1135002772065714222) (lf 12684992669) (lf 12684992669)) (node (lf 6376087639) (lf 1044946175029739594) (lf 6376087639) (lf 6376087639)) (node (lf 3375385) (lf 9224263839749136498724) (lf 3375385) (lf 3375385))) (node (node (lf 1319057) (lf 837755301054070812) (lf 1319057) (lf 1319057)) (node (lf 113812943986823) (lf 9298239989218691383372) (lf 113812943986823) (lf 113812943986823)) (node (lf 132506789388489) (lf 8781388844198808289288) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195211) (lf 1071967769774112842) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 172037) (lf 3440993) (lf 172037) (lf 172037)) (node (lf 1324087980348211239) (lf 1080949680932519964) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 119310502125705) (lf 1117010363788755030) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930637) (lf 9224434961141814099976) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5167751197) (lf 6715317483540607893520) (lf 5167751197) (lf 5167751197)) (node (lf 61026184060967) (lf 9297933724652820332584) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965201) (lf 88520216444942) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 891794097865015316) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 954862087250813060) (lf 1080943083862753296) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12282290327) (lf 927836089694666796) (lf 12282290327) (lf 12282290327)) (node (lf 50033349713947) (lf 1157533966891794468) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056889) (lf 747682208323780634) (lf 1056889) (lf 1056889))) (node (node (lf 837756402579759242) (lf 7600770212876601507868) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 516145) (lf 918834387998048310) (lf 516145) (lf 516145)) (node (lf 761937) (lf 1071984265468428392) (lf 761937) (lf 761937)) (node (lf 3195173) (lf 9224443983734231646244) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 11208417415) (lf 11208417415)) (node (lf 1384489) (lf 6862972508620426952734) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 17247928353) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057627309) (lf 8560027918612425900046) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96216999387271) (lf 8043492064049366286352) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176731410574) (lf 8043618178033072422952) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12544308438262711230484) (lf 945844442366623764) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 113643749955257345633878072) (lf 1071938082960162836) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 118209782161559) (lf 6862900447727854010392) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 8855274920576303972398) (lf 12416622745) (lf 12416622745)) (node (lf 120410684874907) (lf 909818394999078950) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 8707809043382299934746) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 7600833263271384809500) (lf 1302559) (lf 1302559)) (node (lf 1515681) (lf 8855401027962940342330) (lf 1515681) (lf 1515681)) (node (lf 1925349) (lf 137449758998644) (lf 1925349) (lf 1925349)) (node (lf 3195179) (lf 8781596026274342125606) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205152083657170948) (lf 3506553) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 128105521160357) (lf 7527109338470707314718) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535523139599) (lf 1157540562082611208) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507192090799) (lf 1125977980356427790) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187857) (lf 9297933711458680799248) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 9150548923247225389096) (lf 11879686289) (lf 11879686289)) (node (lf 14967038163) (lf 1157533965952270358) (lf 14967038163) (lf 14967038163)) (node (lf 138004481663163) (lf 9224110709665224228886) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 48929945329673) (lf 7896017195049270280216) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107771) (lf 9298086850338686091310) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 1157540566243360838) (lf 8389369885) (lf 8389369885)) (node (lf 3293455) (lf 7748380198661611896868) (lf 3293455) (lf 3293455))) (node (node (lf 7010483411371519295630) (lf 9297969746852769595420) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 116561924391044) (lf 1080973870188331080) (lf 116561924391044) (lf 116561924391044)) (node (lf 1892551) (lf 7305604282303086018568) (lf 1892551) (lf 1892551)) (node (lf 3547567) (lf 1044943972986585158) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379454313395251101828) (lf 5756068777307456864272) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 368677) (lf 9298086841542593069086) (lf 368677) (lf 368677)) (node (lf 131405532684431) (lf 1157509776159227918) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107241) (lf 7748371182666264117268) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46731190509573) (lf 7527109330774125920272) (lf 46731190509573) (lf 46731190509573)) (node (lf 11363716799950966136868) (lf 819749698637578284) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14564384981) (lf 909815645750247450) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792886373586534460) (lf 1071939182471790614) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 50031738724379) (lf 9298122867041077215256) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341791) (lf 918833288486420532) (lf 4228341791) (lf 4228341791)) (node (lf 6376054863) (lf 1157555959674814538) (lf 6376054863) (lf 6376054863)) (node (lf 3490073) (lf 8781559996377811468324) (lf 3490073) (lf 3490073))) (node (node (lf 1315079681179164676) (lf 900805695837372444) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 118211393151111) (lf 1135019264740130892) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789159081) (lf 7453232278088559411208) (lf 132506789159081) (lf 132506789159081)) (node (lf 3342667) (lf 1044950570056351826) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (node (lf 100617059377319) (lf 6346436652957855711262) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638012041) (lf 9298276025712291807322) (lf 15638012041) (lf 15638012041)) (node (lf 1639378441600868428) (lf 6124985643284297842702) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 1207006484530167812) (lf 7600761199080276983824) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 4228243471) (lf 7895990182247599030312) (lf 4228243471) (lf 4228243471)) (node (lf 6107619411) (lf 725162013311025172) (lf 6107619411) (lf 6107619411)) (node (lf 15503909047) (lf 909808496374530068) (lf 15503909047) (lf 15503909047))) (node (node (lf 30238650343447) (lf 6198808653873847435288) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655833) (lf 9150666019036560490540) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608357357961242) (lf 1044925284308811812) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105585) (lf 8560181047596826542106) (lf 2105585) (lf 2105585))) (node (node (lf 981886983952621706) (lf 8855148809891132719132) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 466993) (lf 9150666024534118629430) (lf 466993) (lf 466993)) (node (lf 106390194915959185433296928) (lf 1126027460996972648) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3162407) (lf 8707755006783841157158) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (node (lf 57728185999399) (lf 8043564129339985739806) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053955576194228362) (lf 1157506477221642248) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 8855504637150434525356) (lf 9224110705267177717774) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 113811198713999) (lf 7527028265980833103888) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703087) (lf 7896107275837910876200) (lf 7583703087) (lf 7583703087)) (node (lf 14295916693) (lf 1062938032678469652) (lf 14295916693) (lf 14295916693)) (node (lf 2056315) (lf 7453178242589612261398) (lf 2056315) (lf 2056315))) (node (node (lf 118209782145159) (lf 8043492068447412797464) (lf 118209782145159) (lf 118209782145159)) (node (lf 16711622809) (lf 7600959373956556062766) (lf 16711622809) (lf 16711622809)) (node (lf 8191345281055680184474) (lf 1044926383820439590) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3514795) (lf 8707908122574102265882) (lf 3514795) (lf 3514795))) (node (node (lf 34636696870927) (lf 9297933718055750565916) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105505) (lf 981886981804605498) (lf 2105505) (lf 2105505)) (node (lf 1908965) (lf 6051198663690790535176) (lf 1908965) (lf 1908965)) (node (lf 3326251) (lf 9224416963235979001894) (lf 3326251) (lf 3326251)))) (node (node (node (lf 92919001325703) (lf 3375485) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560081976655523119240) (lf 8855274911780210950174) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 61028197556239) (lf 1157554855733985288) (lf 61028197556239) (lf 61028197556239)) (node (lf 1080995317913796814) (lf 6125012668180596998164) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3288473609) (lf 7379481334988652527632) (lf 3288473609) (lf 3288473609)) (node (lf 16174686353) (lf 1080956278002286632) (lf 16174686353) (lf 16174686353)) (node (lf 14430134423) (lf 1157552657650221078) (lf 14430134423) (lf 14430134423)) (node (lf 1135045110511911098) (lf 747680009300525078) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 84628054252200188107210760) (lf 8043618169236979400728) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107741) (lf 9298122879135705120814) (lf 8389107741) (lf 8389107741)) (node (lf 14832853149) (lf 1071965573770756166) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 747687705881919524) (lf 3457297) (lf 3457297))) (node (node (lf 1318945) (lf 819740902544556060) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 8855365009061525962828) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 8781343808202534502408) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260743) (lf 1071965570750857286) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10403045515) (lf 6420151563962208682000) (lf 10403045515) (lf 10403045515)) (node (lf 7315234853) (lf 8043744273325080887326) (lf 7315234853) (lf 7315234853)) (node (lf 1071970524325265550) (lf 1157516373229092878) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1153054011731837104) (lf 738671710534139924) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10182981059645284720644) (lf 900799098767605776) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416622741) (lf 8855274919476792344620) (lf 12416622741) (lf 12416622741)) (node (lf 14564368585) (lf 1157552657918656538) (lf 14564368585) (lf 14564368585)) (node (lf 1153060609606779068) (lf 7453223280784909303834) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1270064576834273307) (lf 9298239960631389061144) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8523341879) (lf 9150539922645040398388) (lf 8523341879) (lf 8523341879)) (node (lf 6375989279) (lf 1157562556744679498) (lf 6375989279) (lf 6375989279)) (node (lf 3277083) (lf 8707809048879858073636) (lf 3277083) (lf 3277083))) (node (node (lf 125905692598437) (lf 7822347314543632957468) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035941177416278150) (lf 9150666037728258162766) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8855486620552901755048) (lf 7748524298456525225992) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227987) (lf 9224435001823744327762) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 1138821) (lf 3359063) (lf 1126027458379677800) (lf 1138821)) (node (lf 810742502202318980) (lf 9298113862040845713436) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729259986953) (lf 963886876946251860) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846266603) (lf 9224281838754483224584) (lf 16846266603) (lf 16846266603))) (node (node (lf 3020038149) (lf 8043465042451602014224) (lf 3020038149) (lf 3020038149)) (node (lf 129754184655012) (lf 1080950780444147742) (lf 129754184655012) (lf 129754184655012)) (node (lf 7583965263) (lf 945844441963970574) (lf 7583965263) (lf 7583965263)) (node (lf 1007699) (lf 8560036929110215540756) (lf 1007699) (lf 1007699))) (node (node (lf 99516071190661) (lf 9298077826646756917264) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 8043699245025388494892) (lf 1499191) (lf 1499191)) (node (lf 16711884953) (lf 88521021751322) (lf 16711884953) (lf 16711884953)) (node (lf 14093889002893577404478) (lf 738675009069023258) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 102814874558603) (lf 6346391615862070296604) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819325103) (lf 1116991672091082804) (lf 12819325103) (lf 12819325103)) (node (lf 14967038159) (lf 1071972170840522834) (lf 14967038159) (lf 14967038159)) (node (lf 3490077) (lf 8781695104366632828964) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3342697) (lf 9597689991) (lf 9597689991)) (node (lf 127004935774343) (lf 6420241643651337650206) (lf 127004935774343) (lf 127004935774343)) (node (lf 181424653697099) (lf 1135039055949430896) (lf 181424653697099) (lf 181424653697099)) (node (lf 139104127639757) (lf 7748326143371455447054) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43433863667727) (lf 6198817656675055681552) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403519221927) (lf 783718702595293224) (lf 131403519221927) (lf 131403519221927)) (node (lf 14631485651) (lf 1157515274120101908) (lf 14631485651) (lf 14631485651)) (node (lf 15436791990) (lf 945837293393559572) (lf 15436791990) (lf 15436791990))) (node (node (lf 1252047979033067543) (lf 7895909108658213191704) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8120639529) (lf 1135001672554086444) (lf 8120639529) (lf 8120639529)) (node (lf 138003542139083) (lf 1157555957124677668) (lf 138003542139083) (lf 138003542139083)) (node (lf 3227907) (lf 7748542322750639390746) (lf 3227907) (lf 3227907))) (node (node (lf 4093878299) (lf 6862945485923151052828) (lf 4093878299) (lf 4093878299)) (node (lf 1564833) (lf 9150485882748046737466) (lf 1564833) (lf 1564833)) (node (lf 1810649) (lf 141303082811500) (lf 1810649) (lf 1810649)) (node (lf 3326247) (lf 8560199068592405823526) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541666230281) (lf 3539313) (lf 22541666230281) (lf 22541666230281)) (node (lf 92919941079177) (lf 7600869293167915466782) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249124504285802504266) (lf 747686057956655112) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 69826572574799) (lf 8781397854696597929998) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113811198697607) (lf 7379472327789397770256) (lf 113811198697607) (lf 113811198697607)) (node (lf 7583703081) (lf 918826691416653864) (lf 7583703081) (lf 7583703081)) (node (lf 48934106488855) (lf 1125988427461771284) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389615675) (lf 7305649325995941199894) (lf 8389615675) (lf 8389615675))) (node (node (lf 963870386419851398) (lf 8855193843688383250456) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16845873339) (lf 8855355985369596788782) (lf 16845873339) (lf 16845873339)) (node (lf 6241869901) (lf 1157555957258895398) (lf 6241869901) (lf 6241869901)) (node (lf 3293449) (lf 1062934182240288794) (lf 3293449) (lf 3293449))) (node (node (lf 86440483642843358226989070) (lf 7600842270470639566876) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 15369674953) (lf 8855365006862502707272) (lf 15369674953) (lf 15369674953)) (node (lf 16040927463) (lf 8707529810309797806088) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 9224443984833743274022) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261111941) (lf 3539325) (lf 110512261111941) (lf 110512261111941)) (node (lf 163831125229612) (lf 8043681222930297585694) (lf 163831125229612) (lf 163831125229612)) (node (lf 131405532717255) (lf 1125988426656464904) (lf 131405532717255) (lf 131405532717255)) (node (lf 1076488969238724782) (lf 8707556838504631844884) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 792721505079378056) (lf 8855220860888101011472) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1523894) (lf 6862972516317008347180) (lf 1523894) (lf 1523894)) (node (lf 5973401685) (lf 141297311449110) (lf 5973401685) (lf 5973401685)) (node (lf 68727732084797) (lf 945838392905187350) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 7969714099905612644488) (lf 8043708241229526974488) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685058221) (lf 9298239972726016966702) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 1157562556476244038) (lf 14832738461) (lf 14832738461)) (node (lf 3277077) (lf 8707755005684329529380) (lf 3277077) (lf 3277077))) (node (node (lf 1319071) (lf 8855274910680699322396) (lf 1319071) (lf 1319071)) (node (lf 179226167328839) (lf 9298140910026889052236) (lf 179226167328839) (lf 179226167328839)) (node (lf 1621361843598065704) (lf 7453223270889304653832) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3457353) (lf 9224317903835385970762) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 73733) (lf 3318163) (lf 73733) (lf 73733)) (node (lf 1026919682631049348) (lf 9150566931048665137180) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14564270279) (lf 1135023662786642004) (lf 14564270279) (lf 14564270279)) (node (lf 16846250187) (lf 945830696323792904) (lf 16846250187) (lf 16846250187))) (node (node (lf 5167751185) (lf 5829873768000938803216) (lf 5167751185) (lf 5167751185)) (node (lf 1433647) (lf 7379472340983537303592) (lf 1433647) (lf 1433647)) (node (lf 5436448785) (lf 1157554856136638478) (lf 5436448785) (lf 5436448785)) (node (lf 8389566549) (lf 9224119715764967358484) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136283269) (lf 927820696531877904) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819292327) (lf 918828890439909420) (lf 12819292327) (lf 12819292327)) (node (lf 52232909905947) (lf 747687708901818404) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105473) (lf 7748380193164053757978) (lf 2105473) (lf 2105473))) (node (node (lf 120407194820747) (lf 6862900449926877265948) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819226783) (lf 8855337975369133785142) (lf 12819226783) (lf 12819226783)) (node (lf 778329) (lf 141301337981010) (lf 778329) (lf 778329)) (node (lf 3440927) (lf 1062939679798427684) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3342701) (lf 10134610055) (lf 10134610055)) (node (lf 1035923583082487942) (lf 8043555122140730982430) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 113813212455051) (lf 108862456733766) (lf 113813212455051) (lf 113813212455051)) (node (lf 132507057823917) (lf 7305649321597894688782) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1216014783430770703) (lf 7526983229984559317008) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 855780697969049742) (lf 9150404808059149271080) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327672045589) (lf 1157533965818052628) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710125199416) (lf 9224416953340374351892) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 118208171548823) (lf 702645113209454616) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639129) (lf 7379535394676855488558) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 1157562554194542628) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 909811794909413402) (lf 3293443) (lf 3293443))) (node (node (lf 990879889489084564) (lf 6862963500321660567580) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1548449) (lf 8043708259921224646714) (lf 1548449) (lf 1548449)) (node (lf 1777825) (lf 141303217029230) (lf 1777825) (lf 1777825)) (node (lf 3506473) (lf 9224281855247157641254) (lf 3506473) (lf 3506473)))) (node (node (node (lf 9740061028098951421956) (lf 3424633) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 97318121808009) (lf 6863008537417445982238) (lf 97318121808009) (lf 97318121808009)) (node (lf 129757137707210) (lf 909815644542287880) (lf 129757137707210) (lf 129757137707210)) (node (lf 1648386740367253550) (lf 945833994858676238) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 7600842271574581174410) (lf 7895981161854204739600) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11879702673) (lf 927833890671411240) (lf 11879702673) (lf 11879702673)) (node (lf 14564384979) (lf 747686058896179222) (lf 14564384979) (lf 14564384979)) (node (lf 69827243499579) (lf 8707601875600417259542) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 48929945346069) (lf 7600842268271616311320) (lf 48929945346069) (lf 48929945346069)) (node (lf 1126004373065261210) (lf 8043708253324154880046) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241820701) (lf 909835987185123398) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 1125984577426194458) (lf 3293453) (lf 3293453))) (node (node (lf 87421577519247) (lf 6862999529118679597084) (lf 87421577519247) (lf 87421577519247)) (node (lf 14295867525) (lf 9150548940839411433544) (lf 14295867525) (lf 14295867525)) (node (lf 1958119) (lf 5682272789415183171592) (lf 1958119) (lf 1958119)) (node (lf 3473729) (lf 8781596043866528170054) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110512261243017) (lf 3473791) (lf 110512261243017) (lf 110512261243017)) (node (lf 19998916654) (lf 8043708244528061857822) (lf 19998916654) (lf 19998916654)) (node (lf 131405532717199) (lf 725162012908371982) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991998988336) (lf 6125057704176870785044) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 29139004497941) (lf 7896026197850478526480) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524299813) (lf 8855220876281263800364) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120901705) (lf 1157516374034399258) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658419772) (lf 9224416954439885979670) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269787) (lf 954846692342661144) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 819754096684089396) (lf 16980091053) (lf 16980091053)) (node (lf 6376087631) (lf 1157552661139882058) (lf 6376087631) (lf 6376087631)) (node (lf 3408153) (lf 7748542328248197529636) (lf 3408153) (lf 3408153))) (node (node (lf 1351717) (lf 7527172387765978988572) (lf 1351717) (lf 1351717)) (node (lf 127008023060679) (lf 1080976069211586636) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899561) (lf 738665113464373256) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244363) (lf 1126010965705261130) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 303109) (lf 3473761) (lf 303109) (lf 303109)) (node (lf 161631296618535) (lf 9298275991627431346204) (lf 161631296618535) (lf 161631296618535)) (node (lf 128106595147913) (lf 1135024762298269782) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930605) (lf 1071931485890396168) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1206988891270283268) (lf 6862891436130552741904) (lf 1206988891270283268) (lf 1206988891270283268)) (node (lf 4228243495) (lf 6862972514117985091624) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 141296774578190) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 9224263830953043476500) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 954862087519248516) (lf 1116971880881782800) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1499303) (lf 8043744281021662281772) (lf 1499303) (lf 1499303)) (node (lf 67626072694811) (lf 909817295487451172) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056881) (lf 9224119719063502241818) (lf 1056881) (lf 1056881))) (node (node (lf 981871590655615114) (lf 7822131141761518780444) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 499769) (lf 927841587252805686) (lf 499769) (lf 499769)) (node (lf 729169) (lf 1157555961688080488) (lf 729169) (lf 729169)) (node (lf 3227941) (lf 1125990074984333348) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3309935) (lf 13355901063) (lf 13355901063)) (node (lf 22542605918217) (lf 7379481342685233922078) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416439435) (lf 725157614459142152) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104127393965) (lf 8707601871202370748430) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113809185431687) (lf 711647914417700880) (lf 113809185431687) (lf 113809185431687)) (node (lf 8781505959783715618958) (lf 8855274917277769089064) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564368595) (lf 945837294265974804) (lf 14564368595) (lf 14564368595)) (node (lf 16712016089) (lf 9224443974938138624020) (lf 16712016089) (lf 16712016089))) (node (node (lf 100615985488007) (lf 7379409281792660979736) (lf 100615985488007) (lf 100615985488007)) (node (lf 16711622837) (lf 9150422825756193669166) (lf 16711622837) (lf 16711622837)) (node (lf 138003407855771) (lf 1157536166049300518) (lf 138003407855771) (lf 138003407855771)) (node (lf 3416479) (lf 8781596019677272358938) (lf 3416479) (lf 3416479))) (node (node (lf 17044242358287) (lf 7895981168451274506268) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105529) (lf 8855419042361449857082) (lf 2105529) (lf 2105529)) (node (lf 1925351) (lf 141304022384756) (lf 1925351) (lf 1925351)) (node (lf 3244331) (lf 945847188998209574) (lf 3244331) (lf 3244331)))) (node (node (node (lf 84122371432583) (lf 3539321) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447385737) (lf 7600896314765679738910) (lf 128104447385737) (lf 128104447385737)) (node (lf 52232104534087) (lf 1044923633363648520) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507191861423) (lf 5682272796012252938260) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1140973577) (lf 774698309201002512) (lf 1140973577) (lf 1140973577)) (node (lf 16174686381) (lf 9298122875837170237480) (lf 16174686381) (lf 16174686381)) (node (lf 122609976631447) (lf 909815645481811990) (lf 122609976631447) (lf 122609976631447)) (node (lf 138555311341786) (lf 7305658333195195957270) (lf 138555311341786) (lf 138555311341786))) (node (node (lf 48932092846101) (lf 9150395792063801491480) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107765) (lf 927837189206294574) (lf 8389107765) (lf 8389107765)) (node (lf 14832853205) (lf 1157552660871446598) (lf 14832853205) (lf 14832853205)) (node (lf 3375377) (lf 8560036937906308562980) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627843104918) (lf 6863008536317934354460) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125358017413252) (lf 1117002667207360584) (lf 125358017413252) (lf 125358017413252)) (node (lf 1892519) (lf 7453178234893030866952) (lf 1892519) (lf 1892519)) (node (lf 3162439) (lf 9224416980828165046342) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7379454317793297612932) (lf 5829855753602429288464) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7315234853) (lf 927828393113272350) (lf 7315234853) (lf 7315234853)) (node (lf 131406606491791) (lf 738678859104550926) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507192074417) (lf 8560027921910960783380) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 46732801187861) (lf 8043618164838932889616) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716799950966136852) (lf 7527109346167288709164) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14564384969) (lf 1157536165243994138) (lf 14564384969) (lf 14564384969)) (node (lf 139105067180253) (lf 1125982378402938902) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 50031738740763) (lf 963853891597418520) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341883) (lf 7822347327737772490804) (lf 8523341883) (lf 8523341883)) (node (lf 8523604055) (lf 111061479882826) (lf 8523604055) (lf 8523604055)) (node (lf 3522841) (lf 909817292467552292) (lf 3522841) (lf 3522841))) (node (node (lf 1315079681447600132) (lf 7600977378459460927516) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 127007486173319) (lf 8043744299713359953998) (lf 127007486173319) (lf 127007486173319)) (node (lf 136904835670185) (lf 7748380183268449107976) (lf 136904835670185) (lf 136904835670185)) (node (lf 3391821) (lf 9224416987425234813010) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1122437) (lf 3178857) (lf 1122437) (lf 1122437)) (node (lf 96218610196615) (lf 6420223629252828135454) (lf 96218610196615) (lf 96218610196615)) (node (lf 1044953874296258696) (lf 1117012562812010586) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1639378441600868396) (lf 666610817961197582) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 1171471) (lf 7822122127965194256400) (lf 1171471) (lf 1171471)) (node (lf 7449600047) (lf 8043564134837543878696) (lf 7449600047) (lf 7449600047)) (node (lf 1522266157846528083) (lf 1157507577538592788) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16644882646) (lf 9224281845351552991252) (lf 16644882646) (lf 16644882646))) (node (node (lf 47830836387863) (lf 6346382606463792283672) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639543) (lf 9298239971626505338924) (lf 8120639543) (lf 8120639543)) (node (lf 104576584825608357357895706) (lf 1157552658589745188) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 8707755000186771390490) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 9150296715071022415900) (lf 1286173) (lf 1286173)) (node (lf 401441) (lf 1080963974583681078) (lf 401441) (lf 401441)) (node (lf 1827037) (lf 1157562558757945448) (lf 1827037) (lf 1827037)) (node (lf 3211559) (lf 8781541983078813581350) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271621) (lf 3441009) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727112241161) (lf 8855220868584682405918) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173263995018) (lf 725162012505718792) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 9298240007368015970476) (lf 7305658328797149446158) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 96217938911371) (lf 7600815242275805528080) (lf 96217938911371) (lf 96217938911371)) (node (lf 3288703017) (lf 8855337967672552390696) (lf 3288703017) (lf 3288703017)) (node (lf 14564368533) (lf 1071945231933227028) (lf 14564368533) (lf 14564368533)) (node (lf 8523849851) (lf 8707556839604143472662) (lf 8523849851) (lf 8523849851))) (node (node (lf 819742003801809030) (lf 6346436649659320827928) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1531963) (lf 7896107279136445759534) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 1157552658723962918) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3547567) (lf 8781695098869074690074) (lf 3547567) (lf 3547567))) (node (node (lf 52228882915343) (lf 774704906270769180) (lf 52228882915343) (lf 52228882915343)) (node (lf 9445588753034933305504) (lf 9298239979323086733370) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15638241445) (lf 6124985639985762959368) (lf 15638241445) (lf 15638241445)) (node (lf 3391797) (lf 8781713119864653971494) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110511187370119) (lf 3391869) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118005452542083208) (lf 9150422816960100646942) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 61029271330887) (lf 1071945231127920648) (lf 61029271330887) (lf 61029271330887)) (node (lf 1080995317913796782) (lf 7305604288900155785236) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5435957257) (lf 7527055287578597376016) (lf 5435957257) (lf 5435957257)) (node (lf 12550856885) (lf 9298275998224501112872) (lf 12550856885) (lf 12550856885)) (node (lf 14967038151) (lf 1062938032812687382) (lf 14967038151) (lf 14967038151)) (node (lf 1135045110511911098) (lf 9224119716864478986262) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 84628054252200188107194376) (lf 8855274908481676066840) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107381) (lf 963865986225324078) (lf 12685107381) (lf 12685107381)) (node (lf 14832804045) (lf 1157555959406379078) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 9224119724561060380708) (lf 3490065) (lf 3490065))) (node (node (lf 270367) (lf 7379535384781250838556) (lf 270367) (lf 270367)) (node (lf 47834058006599) (lf 9298086866831360507980) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 693629117190586376) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293511) (lf 1126008766682005574) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13624270987) (lf 7526956208386795044880) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577765) (lf 8855419026968287068190) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978770998050958) (lf 891801246435426318) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153054011731804336) (lf 9224110708565712601108) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10182981059645553156100) (lf 7600977371862391160848) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12685058213) (lf 9297996777246626889772) (lf 12685058213) (lf 12685058213)) (node (lf 16711885013) (lf 1062938033081122842) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513899808129212) (lf 7748371185964799000602) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1270064576834289691) (lf 1080947481909264408) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228243487) (lf 9298113875234985246772) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 1044950573076250706) (lf 8523603999) (lf 8523603999)) (node (lf 3293467) (lf 8781596025174830497828) (lf 3293467) (lf 3293467))) (node (node (lf 99517145063557) (lf 8855364982673246896156) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575462789254) (lf 9298239990318203011150) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9150634525732254580904) (lf 891787500795248648) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3277139) (lf 1071972167820623954) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 1138823) (lf 3359067) (lf 1071986461471785068) (lf 1138823)) (node (lf 1026919682631073957) (lf 954848891365916700) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12101532535098593321030) (lf 981901275455766612) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 15906726091) (lf 8560235080896750436360) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167521797) (lf 8855121781696298680336) (lf 5167521797) (lf 5167521797)) (node (lf 129754989985965) (lf 1116979577463177246) (lf 129754989985965) (lf 129754989985965)) (node (lf 5436465169) (lf 1157540562485264398) (lf 5436465169) (lf 5436465169)) (node (lf 8389599349) (lf 8707610881700160389140) (lf 8389599349) (lf 8389599349))) (node (node (lf 117108257235077) (lf 918813497277120528) (lf 117108257235077) (lf 117108257235077)) (node (lf 1396149973036613654) (lf 8855355984270085161004) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1794139) (lf 141297579884570) (lf 1794139) (lf 1794139)) (node (lf 14093889002893577273406) (lf 9224110711864247484442) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 120407060603019) (lf 6420178592157042720796) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819325087) (lf 1135006070600597556) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 1157555960211685458) (lf 14967038111) (lf 14967038111)) (node (lf 3522845) (lf 1044925281288912932) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3178861) (lf 10134560903) (lf 10134560903)) (node (lf 100617059360903) (lf 6715389548831227346974) (lf 100617059360903) (lf 100617059360903)) (node (lf 181425459003467) (lf 1135043453995942008) (lf 181425459003467) (lf 181425459003467)) (node (lf 139104127639725) (lf 8781343811501069385742) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1215997190170869775) (lf 6346391609265000529936) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 131403519221903) (lf 7822230227550390878248) (lf 131403519221903) (lf 131403519221903)) (node (lf 1744981) (lf 747686058761961492) (lf 1744981) (lf 1744981)) (node (lf 66528306077785) (lf 9224317874148572020756) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1252047979033116695) (lf 8043483061248158040088) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8120639513) (lf 7527091332868290822190) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139035) (lf 90170758955044) (lf 138003542139035) (lf 138003542139035)) (node (lf 3252619) (lf 8560199061995336056858) (lf 3252619) (lf 3252619))) (node (node (lf 6241361947) (lf 8043537106642709839900) (lf 6241361947) (lf 6241361947)) (node (lf 2105535) (lf 8043699252721969889338) (lf 2105535) (lf 2105535)) (node (lf 2105565) (lf 1126029660020228204) (lf 2105565) (lf 2105565)) (node (lf 3408169) (lf 8707773021182350671910) (lf 3408169) (lf 3408169)))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402149) (lf 7822230222052832739358) (lf 128104447402149) (lf 128104447402149)) (node (lf 14832738507) (lf 1157516372826439688) (lf 14832738507) (lf 14832738507)) (node (lf 69826572574767) (lf 747675611254013966) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6420178585566483398790) (lf 7527046280379342618640) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7583703057) (lf 8855364989270316662824) (lf 7583703057) (lf 7583703057)) (node (lf 47834326425623) (lf 1157562553120800788) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727731871803) (lf 7453223278585886048278) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1253401) (lf 7527046284777389129752) (lf 1253401) (lf 1253401)) (node (lf 12819325083) (lf 9298077843139431333934) (lf 12819325083) (lf 12819325083)) (node (lf 8389369947) (lf 141298385190950) (lf 8389369947) (lf 8389369947)) (node (lf 3326217) (lf 9224434971037418749978) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614550798358) (lf 8043564128240474112028) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14295834757) (lf 9150512912042392404040) (lf 14295834757) (lf 14295834757)) (node (lf 1908967) (lf 8781316786604770230280) (lf 1908967) (lf 1908967)) (node (lf 3375425) (lf 1125991174495961126) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92919001391241) (lf 3359103) (lf 92919001391241) (lf 92919001391241)) (node (lf 163831125229612) (lf 7600977379558972555294) (lf 163831125229612) (lf 163831125229612)) (node (lf 113813078204559) (lf 1157562552315494408) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 8781343814799604269076) (lf 1974385) (lf 1974385))) (node (node (lf 96767761850504) (lf 7822230214356251344912) (lf 96767761850504) (lf 96767761850504)) (node (lf 1482805) (lf 7527055302971760164908) (lf 1482805) (lf 1482805)) (node (lf 8120901719) (lf 1125988427595989014) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366109) (lf 9224317875248083648534) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7969822190145161576596) (lf 927825094578389016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685058205) (lf 1080959576537169966) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 945866983227408458) (lf 16980353181) (lf 16980353181)) (node (lf 3211543) (lf 8781541981979301953572) (lf 3211543) (lf 3211543))) (node (node (lf 1319069) (lf 9150422815860589019164) (lf 1319069) (lf 1319069)) (node (lf 118211393167559) (lf 981896877409255500) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789404873) (lf 7748371176069194350600) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490121) (lf 1044946172009840714) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 9298140883638609985564) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 9150666042126304673878) (lf 15638012103) (lf 15638012103)) (node (lf 1126030764565946570) (lf 9224317867551502254088) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 5167620101) (lf 6346382602065745772560) (lf 5167620101) (lf 5167620101)) (node (lf 3288719399) (lf 7527046293573482151976) (lf 3288719399) (lf 3288719399)) (node (lf 7583965257) (lf 1071945231530573838) (lf 7583965257) (lf 7583965257)) (node (lf 8389566517) (lf 7453376399873705295892) (lf 8389566517) (lf 8389566517))) (node (node (lf 810733705035423876) (lf 954842294296150032) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12819292311) (lf 8855364991469339918380) (lf 12819292311) (lf 12819292311)) (node (lf 52232909840411) (lf 1157516374705487908) (lf 52232909840411) (lf 52232909840411)) (node (lf 1056895) (lf 8707610884998695272474) (lf 1056895) (lf 1056895))) (node (node (lf 120409073901723) (lf 7379409283991684235292) (lf 120409073901723) (lf 120409073901723)) (node (lf 516157) (lf 9150485880549023481910) (lf 516157) (lf 516157)) (node (lf 778321) (lf 1157562557281550418) (lf 778321) (lf 778321)) (node (lf 3473695) (lf 9224434976534976888868) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3211631) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981128999046) (lf 9297933719155262193694) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 129207314784459) (lf 141302814277665) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104396091597) (lf 7453223274187839537166) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 96216999387275) (lf 7600770206279531741200) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071961176731410598) (lf 819747499614322728) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12544200349672429731860) (lf 909815645347594260) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 13872528070710125068344) (lf 1062930883705405460) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 100615582834823) (lf 6346391613663047041048) (lf 100615582834823) (lf 100615582834823)) (node (lf 16711622839) (lf 7600896323561772761134) (lf 16711622839) (lf 16711622839)) (node (lf 138003676356811) (lf 891803996489564198) (lf 138003676356811) (lf 138003676356811)) (node (lf 3318163) (lf 9224281848650087874586) (lf 3318163) (lf 3318163))) (node (node (lf 990895282853224602) (lf 7379472334386467536924) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105533) (lf 9298086856935755857978) (lf 2105533) (lf 2105533)) (node (lf 1153043565163249824) (lf 1126030759531855982) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3522857) (lf 8560235097389424853030) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9740205143287027277828) (lf 3449251) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 128104984289445) (lf 8043600158137004769310) (lf 128104984289445) (lf 128104984289445)) (node (lf 1695823) (lf 1157536164036034568) (lf 1695823) (lf 1695823)) (node (lf 1648379043718479918) (lf 9224317870850037137422) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7600842271574581174406) (lf 8043555114444149587984) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16174686383) (lf 8855392010868080934952) (lf 16174686383) (lf 16174686383)) (node (lf 14564384967) (lf 1157516373765963798) (lf 14564384967) (lf 14564384967)) (node (lf 8255135803) (lf 8781388851895389683734) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759301641) (lf 8043564126041450856472) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094124077) (lf 8855364992568851546158) (lf 4094124077) (lf 4094124077)) (node (lf 8389369933) (lf 1157536168196784198) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 7305658340891777351716) (lf 3211535) (lf 3211535))) (node (node (lf 122606218076303) (lf 7822230220953321111580) (lf 122606218076303) (lf 122606218076303)) (node (lf 15369609349) (lf 9298122893429356281928) (lf 15369609349) (lf 15369609349)) (node (lf 16040911047) (lf 6051207670890045292552) (lf 16040911047) (lf 16040911047)) (node (lf 3506497) (lf 945864781184254022) (lf 3506497) (lf 3506497)))) (node (node (node (lf 6198790635083801870468) (lf 3506559) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1417261) (lf 8855364983772758523934) (lf 1417261) (lf 1417261)) (node (lf 131406606491847) (lf 1157507577135939598) (lf 131406606491847) (lf 131406606491847)) (node (lf 111225898279995991730552880) (lf 7305649324896429572116) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 46731190542357) (lf 8043600150440423374864) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325524299797) (lf 9297942734051098345516) (lf 64325524299797) (lf 64325524299797)) (node (lf 5973286937) (lf 891801247240732698) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658288700) (lf 1062931983217033238) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 32437673631771) (lf 8855401009271242670104) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091037) (lf 7822320306140008218676) (lf 16980091037) (lf 16980091037)) (node (lf 8523604059) (lf 1157554860163170378) (lf 8523604059) (lf 8523604059)) (node (lf 3424537) (lf 8560199067492894195748) (lf 3424537) (lf 3424537))) (node (node (lf 1315079681447624741) (lf 7600959364060951412764) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118210990497927) (lf 9298276018015710412876) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905372803273) (lf 9224110701968642834440) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260747) (lf 8707908153360427843666) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 2483200005) (lf 3490145) (lf 2483200005) (lf 2483200005)) (node (lf 161631833489447) (lf 1116978477951549468) (lf 161631833489447) (lf 161631833489447)) (node (lf 15638143177) (lf 9298239996915272777818) (lf 15638143177) (lf 15638143177)) (node (lf 62129722466349) (lf 1125974681821544456) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1207006483456327684) (lf 7379400270195359711248) (lf 1207006483456327684) (lf 1207006483456327684)) (node (lf 3154436111) (lf 7379481348182792060968) (lf 3154436111) (lf 3154436111)) (node (lf 50033618231379) (lf 1125988427059118094) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 7748542319452104507412) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7822230220957885309060) (lf 1134986279391297552) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1499287) (lf 8855419034664868462636) (lf 1499287) (lf 1499287)) (node (lf 67626072629275) (lf 1157536165915082788) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105597) (lf 7453376403172240179226) (lf 2105597) (lf 2105597))) (node (node (lf 981886983952629915) (lf 7895918118056491204636) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 499761) (lf 954863185017077814) (lf 499761) (lf 499761)) (node (lf 1056857) (lf 127554154299496) (lf 1056857) (lf 1056857)) (node (lf 3260709) (lf 7748524314949199642662) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3342703) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241189) (lf 7600842271570151194654) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173398221003) (lf 1157503178686709768) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 9298240007368016167116) (lf 8781388847497343172622) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938927759) (lf 6346436645261274316816) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071961176664227982) (lf 9150422822457658785832) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832804051) (lf 1044923634168954900) (lf 14832804051) (lf 14832804051)) (node (lf 16712016057) (lf 1125981278891311124) (lf 16712016057) (lf 16712016057))) (node (node (lf 118208171532423) (lf 7600770210677578252312) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416524441) (lf 9297996778346138517550) (lf 12416524441) (lf 12416524441)) (node (lf 138003407790235) (lf 945847192018108454) (lf 138003407790235) (lf 138003407790235)) (node (lf 3449251) (lf 945840591928442906) (lf 3449251) (lf 3449251))) (node (node (lf 34636696870935) (lf 8043555121041219354652) (lf 34636696870935) (lf 34636696870935)) (node (lf 1450145) (lf 9150566947541339553850) (lf 1450145) (lf 1450145)) (node (lf 15705358564) (lf 6051171642093026263048) (lf 15705358564) (lf 15705358564)) (node (lf 3260715) (lf 9224317884044176670758) (lf 3260715) (lf 3260715)))) (node (node (node (lf 92918464454791) (lf 3187075) (lf 92918464454791) (lf 92918464454791)) (node (lf 6789194545579406164104) (lf 7822257243650597011486) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 61028197556295) (lf 1157552656710696968) (lf 61028197556295) (lf 61028197556295)) (node (lf 131407411798191) (lf 6124994653782087483412) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 3288473615) (lf 6715398548333900709904) (lf 3288473615) (lf 3288473615)) (node (lf 11879653521) (lf 9150666016837537234984) (lf 11879653521) (lf 11879653521)) (node (lf 14430134471) (lf 945844442500841494) (lf 14430134471) (lf 14430134471)) (node (lf 138555311341754) (lf 7453232285785140805654) (lf 138555311341754) (lf 138555311341754))) (node (node (lf 84626873552489231146975240) (lf 9297969744653746339864) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4094009373) (lf 8855401021365870575662) (lf 4094009373) (lf 4094009373)) (node (lf 14832853197) (lf 1062958374515998790) (lf 14832853197) (lf 14832853197)) (node (lf 3408145) (lf 8707610890496253411364) (lf 3408145) (lf 3408145))) (node (node (lf 8191210140627843104910) (lf 7896026204447548293148) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125358554284164) (lf 1135017065716875336) (lf 125358554284164) (lf 125358554284164)) (node (lf 15503777959) (lf 7748326140072920563720) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 1062958371496099910) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7379454317793767399558) (lf 6198790635077291409424) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 499757) (lf 9298113863140357341214) (lf 499757) (lf 499757)) (node (lf 1071978770998051014) (lf 1157515273717448718) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1153054011731837160) (lf 8707601874500905631764) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10182836931263069331460) (lf 7527172381168909221904) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 93091568025198314593222676) (lf 7600896322462261133356) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16711885015) (lf 945844442769276954) (lf 16711885015) (lf 16711885015)) (node (lf 139105067180221) (lf 6125057707475405668378) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1270046982769180699) (lf 8855419023669752184856) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4228309039) (lf 8855364995867386429492) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 141300801110090) (lf 6376054815) (lf 6376054815)) (node (lf 3195163) (lf 9224281854147646013476) (lf 3195163) (lf 3195163))) (node (node (lf 99517413531813) (lf 8043699236229295472668) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575865450695) (lf 9298140911126400680014) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9150666052579048063176) (lf 747672312719130632) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359055) (lf 8781713144053909782610) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 11074183301) (lf 3211625) (lf 11074183301) (lf 11074183301)) (node (lf 127005338443943) (lf 6862945487022662680606) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 1135026961321525338) (lf 1663051) (lf 1663051)) (node (lf 1639371844329504812) (lf 9224038647673139658766) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 25840603766799) (lf 7895909104260166680592) (lf 25840603766799) (lf 25840603766799)) (node (lf 7449468943) (lf 8855220874082240544808) (lf 7449468943) (lf 7449468943)) (node (lf 120410953392339) (lf 725164212334313492) (lf 120410953392339) (lf 120410953392339)) (node (lf 16644882614) (lf 8560235087493820203028) (lf 16644882614) (lf 16644882614))) (node (node (lf 47832447000599) (lf 6420169582758764707864) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 1080958477025542188) (lf 3825639449) (lf 3825639449)) (node (lf 121510733439179) (lf 1157554857613033508) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 8781541976481743814682) (lf 3187075) (lf 3187075))) (node (node (lf 1946378261) (lf 9297870667660967264284) (lf 1946378261) (lf 1946378261)) (node (lf 96718788214909369626001440) (lf 1116992771602710582) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 1071986464491683948) (lf 1827033) (lf 1827033)) (node (lf 3227943) (lf 891803993469665318) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40133315338245) (lf 3457393) (lf 40133315338245) (lf 40133315338245)) (node (lf 57727112224777) (lf 9297942726354516951070) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173398212746) (lf 725164211529007112) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 9298226494919463764140) (lf 7453232281387094294542) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 113810124955787) (lf 6420241635954756255760) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288702993) (lf 9298059825442386935848) (lf 3288702993) (lf 3288702993)) (node (lf 14832803989) (lf 1157555956050935828) (lf 14832803989) (lf 14832803989)) (node (lf 69827377979483) (lf 693636813771980822) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 963857191877664902) (lf 6641584554839210524696) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8254873627) (lf 8855337970971087274030) (lf 8254873627) (lf 8254873627)) (node (lf 9224371956933029609626) (lf 1062940782329954342) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 1044919783730774042) (lf 3383707) (lf 3383707))) (node (node (lf 52231030431771) (lf 6715398554930970476572) (lf 52231030431771) (lf 52231030431771)) (node (lf 14295867593) (lf 1080966173606936634) (lf 14295867593) (lf 14295867593)) (node (lf 1941733) (lf 7453151213295266594824) (lf 1941733) (lf 1941733)) (node (lf 3424565) (lf 1062940779310055462) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110512261111943) (lf 3416479) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560118009301034123400) (lf 9297996769550045495326) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 61028197523471) (lf 1157555955245629448) (lf 61028197523471) (lf 61028197523471)) (node (lf 8855513644349823500462) (lf 7453178241490100633620) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907429036952849072136) (lf 7600842263873569800208) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12483739828) (lf 1116985075021316136) (lf 12483739828) (lf 12483739828)) (node (lf 122609976533143) (lf 1071945232067444758) (lf 122609976533143) (lf 122609976533143)) (node (lf 138004414546106) (lf 891795197376643094) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 84122774184073) (lf 8043681219631762702360) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685107373) (lf 8855419035764380090414) (lf 12685107373) (lf 12685107373)) (node (lf 16980353237) (lf 108862456627270) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 7453376408669798318116) (lf 3522833) (lf 3522833))) (node (node (lf 270365) (lf 7527109337371195686940) (lf 270365) (lf 270365)) (node (lf 1468220762757857351) (lf 927853681880711244) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 62129453998121) (lf 9224065665972369047560) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342663) (lf 8707809069770579001418) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13624369291) (lf 7600743184681767469072) (lf 13624369291) (lf 13624369291)) (node (lf 130304812884133) (lf 9150566932148176764958) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071978770998018190) (lf 1157533965415399438) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153054011597586608) (lf 7305658332095684329492) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 86321931657349) (lf 7822338300747308433424) (lf 86321931657349) (lf 86321931657349)) (node (lf 12685058197) (lf 837764097147093036) (lf 12685058197) (lf 12685058197)) (node (lf 14564368537) (lf 1157554856941944858) (lf 14564368537) (lf 14564368537)) (node (lf 1153060608667254972) (lf 8560027925209495666714) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 87421711769739) (lf 1116976278928293912) (lf 87421711769739) (lf 87421711769739)) (node (lf 8523341871) (lf 954862085505450036) (lf 8523341871) (lf 8523341871)) (node (lf 14967070935) (lf 1157552661676752978) (lf 14967070935) (lf 14967070935)) (node (lf 3375389) (lf 945846089486581796) (lf 3375389) (lf 3375389))) (node (node (lf 125906229469349) (lf 927827293601644572) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035945575865442438) (lf 1080977168723214414) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9150666052579047833768) (lf 9224263824355973709832) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3391829) (lf 9224444009022999085138) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p36967 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2044895c85f0ffd205e39d88170b3544a62b281aea24f167c23c512587d600e2433c7c70eef21a443347678eee21643b3512384be00dc20e512190961aba88fc301223d1de64238778a23f0674087511d8b760f5a88dc5d70b6d0c361a4830d05c944662fa86b8a22f181431d511585a20d940fb82809a5734ac69683bca22707a488085ab077944462dc85b682c707a40b141d383ca074a887c6050b6d44366538ca90779442e30490f8a2131c5c2b186fea1a31c8c86847b78ef620cc3db51078602043a882c42520e609aa881c315046144060f48168a1ff07941c381d28e9f1d3c42c87eaa1d7175487550fd8c1243da87dd0210fd543e62e785b6a1ef17342db50f5908e1d42879c60b0b9a170c2db50f187c21f5c39187eb084943be2e686a4a1db135c25250eb8ba600e400450e9869a0b8a873c6090b6d433618290cc8e171c3c2bc870aa1cb1c3c38550e390be1e02870c7150cde437e1cf883f10821f3286ec4bb09451cae0be877b0e561fbc21450db881e0fda86cc7b1104f215c41350d7a0e6109a86ac29721a741ac868c7b304d11c7e13487b10e3e209c31050cf8e3e209c30d50cd867a0b92865c5d30d451e863d0876990661da2864c71b0e2e300c3238bfca18f1c6c38b8b6b16ce184c5a450b587720e9c30582ae956f0ee41d7802305152ad61dd83b901c52ac638d8719156e2ac42ed8ab481e7083c38d871707720e9c07986090dae0cf485a865b0cba0a3415680c1018a002400590c0a147428c1f050c5901a1f72861d07f08514306859826ca17f1c9400050bd852e09b285dc7910f3542e60099095000242de83c87788fdb1c6c38c87ec8e671ccc3dd50b58b9a03ca859c7b90e5f0004396c72f0e5942c6214907304d942be39987a4a15b1e941f290ab8e661f7a854c8590e9d429e00d8208a14b1c6c38c85f70bf2100411983e1042a428e3ee880d0f45418e2e285f6a02f00740044c0f803a40fa5cdc71b0e32177c2f08b9a8fdb177c2f08c0e840f211c3f640f38e2e081c36a82070e2e405c07986d720c6427a850c7b503e21c9c3ca509f8ff6361a829c7b30e461e7438c90530d3d418e19e9062a0eb1a0c6d240f38b4e168480b853b040e083c1dc83a70b620abc0798d870532363484e8d830b8e41d46bf509d8e361c5c84540f3840e1c5c07986d6a13707d4828c7910f6103ce07987fb8d0636b2079c33d0b62141c38c86831a0e171c14c901d0f661ed43db87230e4e1cac3ce87250ff61dec10c8215000205ec182823320a2002c350820b09860c0424e80f3198542660cf801301354106000904103e9425e42b8760a12b067c0bd5093804e0022848c02704bd423e41987fca11b0a64134508b889218da844c4c30d39421e1508218a02f081c38b8531202e1b5a842c19f002603f23c8c8570f21420e42b8748a103109c83fc0010fda41e64238724a05b01640725017867a141c38d8717205a16c480b8d7320f218dc6d0907d84f209ac3dc872f0fe241ee2218426a0f335cc2d8871b0e2e169c22084270fe21cbc3dc826b04de18e42265017a05a16c419e85070e361c5c80b86370c720cf483c87270f3e1f642838441203a1ee439787f1084e0a642d887190ba6171c6a79029042a0c1483786a105c2130c24f820107c610041eb50798f6a407280bc20f074e0ee415785d30b8e405a83bc68717f9405e14c901d0f721cbc3f89077202e35546ac90751ac141de6b78d771ada41d63349048a09f41c42144aef8e361c5c8278aeea05b0cf4831902ca0e71ee4838c80d0fe141be68b82371ad9412638d87190e2e4122836cbeb0d0e2fa2835c7230f3a0852834c0310011418e38c869f060a40a2828cd29046e3662826c71b0e322b7c56b8647154140b62db85bf1ae60cf428387191b421a7c18282dd0886109c3f587ed0fe21c8c393872f0f3a1c943dc8217000240b41358233001609bc10242078e2e181430682070db241342d385a10a76141c2da90511b420a6483184290fd6419e391879d20cb414c172506388ae416c6ac506188ae417e214905d87ca416681e87eaa0a34134283820f074e0ee415785b50b66414482a8443084e1fac391879d20b1416e38c84d70d3941661dc871b0e320ebc10b82330bf2365411b823d1a4a317c00d9057850e082282ac30505c9414628382e505324144391879d20a70c1410c50518f661fac1348427209f1c6c38b86170c322d92826c5b50e3235cc6b782990d3e0c1410c879d0e461ecc825c27904d12bbe577861315d9081e30686050b6a1c64103869ea0932d8c3438b64a08f00b4004504583e6410e00090418f22215c38e503f804a0022816d01d04d609d46925015802e07d2103c33d0b6a16cc16e8305040e09b41829024840f1c6434e84c30532368480a902d0e5e1e8c3dc821704d608cc1378275040e349280ac2990e3236b434e84d70d06405281ec8590fad40ee42387b4a0734094136503784f2110c5825035862e138a819c4d9094940be8178d68a063185c30c8c16a05f1a0c6bb502da05a40a46ae502d8fba1cb42d383e308020004005902b889a0f52814c299204f4074812c21920471ecc810c8590f39407e22b83e4a03b0a64136501b8532086280cc2991b29405e22b8428a02b1c648079013862a40462ea869ea01f361c14c8d38a01b123c16285df0cdd) (ReplayFast.packedGroup 6 0x1c645cf871717421a441df8b96a35b1c5c5d0871b173a185457991a785262abe1dc83af050d1c961498719173e1c6c5ce871717420ee41da91ad0bb21774557872518b6098430a8af303ee2db43498c628e4b1c6c5ce8719173e46b42ee8aaf00d623c43928b9313b70a4c1dc83af011a469a392c71b173a1c645cf91ad0bba2abc03588f100ca017c14985a707760ebc22683bf0e4a2bcc04489db035e46de03f8008a35b46b48db51bb83ee0a2a8dbc719173e2e5c38b8ba10d22318c38c8b9f172e1c5c5d08691083636628d7c70d0d6146b6149871b173a1c5c5d083bf1726184c62d841b1b210a4e38c8293234716c434f429397161c645cf871b0e2e18dc8d7829297330b1c338429385261c6c38b8b8b0c6e46b43088719173e2e8438685a70b42468c07491b70d221a4c5cb8b6d0212042c224895913b607842a9835b23761cd43c0885d03521bc40b6853b1732145428b8d68a3771c645cf83270e1a212c35851b7a35a184438c8b9f0e362e7438b8ba10e1a0eec1dc91b713b6154c1ad91b50de60e6c192832710ba2abc4ac8735107619c42478493172223c403680e6a36f468c074871b235a184438c8b9f173a1c348db86b31096213442987350e6e1cec42e883d0ee646ec4ac81e102ba00ec8d888f1237b0b1c2498670a3771c5c5d0870d020604045cb8b6d0a9646e61aa86f2a36f0c9c190895902022db28d1c2930b4e0eec1d791b7234646b43088719173e1c6c5ce871717421c342d583bb076a154c1ad86f3236a21741cd8325064e1cd45578959107605ac338806d091e2e428dbc719173e1c5c5d085ab0b4e1a442608b96a36b0d6c2a986b30de646ae425912b90be2172149c71b0e2e46b43088719173e2e745d0870d0b4e0eec1d78293155e0c94162912b01d246ac8da86b31096213439a873710ba20f433885930de60d6c8d151b58e361c5c5c586370e322e7c8d7c4e909da46bc5cb51ab8e2e1c645cf8687174144ae38c8b9f05262abc19284950e2e46b45d0870d225646aa8d9c10902d546c61dd83b901cd46be1df8b90a2571a44274854b0d6612c4895884aa3570a4c8d68b97235612ec65c51ab8e321c6c2e385f8965742ec10b42938e322e7c8d5871b0e2e2e2c31c91ad17420ed41d7829316da07dc18185b716561a4425d8b969657171c6cc42938e322e7c5c884ed0e362e742478717235a18445d0870d07720e9c34983211b321acc2fb85cb0b8a21346a38dad0e6e20f43388293055e2caa8d5cb8b235617a42db51ab97161c5c8d68719173e2e846cc869323562db28d6c71b173a1c645cf85dd155e2e2c17085bf23571c6c38b91150c7146a642788608e4b1c5c5d08719173e2e5c348871b173a176c5c885dd155e01b488a81130e491dd639e8774a34706c44ed4d1f80ca00225cac5b50b661c6c38c87170bf217dc0fb83bf0c812e2e38c87268f6b05cc3638d0a8e4f16d434f466384e6347a330c6630b6a1982392c3af0b4e0eec0d889db0b42330c0cf8d072346008c3928b8b0012358403d807f192a11e46bb845917291c9666183af0b4e0eec0d889db2346008c00983b900021c942e1872705ca1ed419e826b04de022410488f100ae039a619c5ab07760ed40b3802702d52e2e2d383bb075e2e2c0d889db186600248d2c02323470ee41d791a898670eec1dc83af234a01ec2eb80e3234608bc478824501120a045794b8b82da1c6c5ce8717174230cc38683b9075e03a45c589db0aa60d6c0d487850e76218c37986110c2a469e1438af29717469c8d5871717420ee41d3800922de469403d81871716175c5cc82310d8e0acc6da86090db546ae1dc83af003e46a6694828104e62bca8d3c02b0062468a8d2cd4707720e9c03d8c95055a0a5c59551a3992a0eec1dc8c6301ca035447851a186960b928cfcd290e360ee41da82591a8e08dc56d519d9b420a646a0519b9aca115c6d8519980f6066a8cbc71b0e2e180c31b47fd80021ff44198728a32b173432d51938696064a8c8c5cf07fd463e0e68194a31b1c648c5c5cd0d391d0642b8740a3131c5c36a853501e5461e3d290aba1560f8a8c2c3b9074e00dc01882aca3070ee41d38033005a0ab28c0c4d907fd45fe3028db122fb1a046d6517b80f6002280ac2f1202945e63428d86a2ef156c0c381ae83170e1c0c581d6a2eb17c435c5173a2e60d4c1a789baa2e726b41ac89e88ad71c4c273856b0b3544ee2d0913aa2e30e9c2d081d6a2df0614004516d86660b828b5c5bb07b145a60fb8302a25b44b42cd51678b361c1c3bb880ea2cb079c0d7516390ce1c2a88cc71922314586199832d05c1457e2e1820aa2bb16f4105515b81460284498515985920a1a8abc4fb0981455614b8215204642f2531c581229a298c2d7842b22a713ec1ec5151843a095a8a7c5a10b460ef233fc71b0cfd45362aa855707b132966528ca30779452e2158478926f24dc04f894ca2931f241cf513f8cd2193a3ddc7bb21560f82531d13f0b5d28d653180a3014228d2531ca63013e2cea8a3c70710cf219c1cf514587160e1c172514383ee0982875d0eb0d3d450625184e2a27f103423c513d87d6002289dc47908fe182c32e5139821606c289bc73d103544d6358912f8e6e21322a1c5430ad644ba899c47908fe44c630585b6a253079c894512f89ca125c2cd84af225b)) (q (ReplayFast.packedGroup 6 0x304c54381d5025a0442285c48509262eac600891508f202c400441818a9603a438c870d0b56169c2d0880f1022204c39f87350e6e1e243c087ff10ba1dbc25984af0de21a5c24a86bb170a14e460e86c70a2a144424b850b178206a467a8c13142e06042718101150e04644bf81c7072205621c7c7190a961c342d585a1075e0e3c1ad8353142e2f04894816d031206048b78c1d150e15c45d5859b0a86203c4088c130e7e1cd43c487ff038e12bc08c849509c52eae38c871b1846168424284931802245405a84788733008425385bf07ae10045cf84490882152c074870d0d2213a425987ff10021cd439b881110c21bcc1cc870d1ac235dc5d590f08e471c8c3eb83e09757114422a859a973f129c5cec5bf17292e5e89a883c972b00841ec4b91804245aa0bfc3bb046204f405e817e96e70eec1ff813f017e05fe0bf917096931c64270869c93f3057c0a147e18e361c5c3f089f918492c360738912958b178456d4ac18bba2b02525c04918ad27e630b8b248fc31c6c3f0496187720ed41d783a7005200cc88948b58e361c640788c2312fa2b6c5e985e10096315a3f0c6130c322c7a3d5c3190d411d7e20d83d48e7b1c6c38c85cb049617e2356c73d0ebd080e10180bb07720ebc14586ac8f4f08d469e46e5808a315a356c20301761c5c5f9871b17da2c3430a8662840702ec1dc83af050e080a28dc5ab07720ed402f91228407080c38d8bed01761c5c5f98b0d0c2a3692101c71917e21c6c5f682030bb62f0c2ee8ac50546241c38b8bf30b4e0eec1d786930d222dcc5f081f7161a022489c89f885470eec1dc806b01cd080e05d871917e21c5c5f9871b17da169c1dd83af0a362dcc10181f70d5a2c344fc861503623694085869117c1080e38c8bf10e2e2fcc34382030e3616f438c85f90b8a2fc4562832501e2190428d8b7303da0c0438b8bf3075e169c1dd81b113f20d6c2a981df0b560ed43728907054600ec022816b12c10a8e38d8bed09260b1438b8bf30e1a0ee41d382430f4e1ea439a873710ba1d643e5883d0de6037c1cf866f013a0a8c15a90c68dcb1c6c5f682c50e322fc438683bb0772039c01d8069048625843d584f10e72214435946ad8a362dcc10183bb077207dc12a8b0d01ce022448346418b7a1c6c38c85cb048e17e228dc71717e61c645f8832106aa1a4c0f6870d05e61ef439a884b0d59080e38b8bf30e322fc40fcc6871b3102ee38b871b04020ee41d7851b05021c645f8871717e61a445f081f90e3608043088bed0e1a0ee41d381ed03ee080c5628637232e0c9416285dd0c0a2e546178d951b3a1b94320803b04861ea439b87cb107a0e7c338829d090a124c5a48bdf120e02ec159464183f21c6c38b8201040618dc5ca871917e22fb40fb8ac50bba16ac1dd83b9076a039c62b8907008a46cc4b0451b83f21c5c38d82010e322fc45f6863d03ee080c56286370bba16d42fc8d9883f307e438b871b0e322fc45f983bb07722dcc349863d0b8218dc8cb820b0c0a181c6da851b0c8209140738c63120e035464a807b0dd700bc00446419b5a0ee41d382af1a8e0a645a4463d8e2e1c6c24182008c031e0442f876c8bff1ce441f451b8d761c5c5f985a70b420ebc1d3834d0a7e2eac3638be683f31c5c38d81f9040319042d9863c83f3184438c8bf10e2e2fcc38d8bed0e1a16ac2d383bb076a0ebc241801b040207e400f8b73158a05ac0d88693064217744b089f909e246d2241c3b9075e0a02160c3b9075e0a2a078c6010b6217fa05cc40b10a202de42087e481670464149811b016e047c07485a107760e9c05980f101720762078c40101d21c6c38c8717076a0ebc5448a85150e29e42ed869101e236946318d99149616e43008255060502e61d385a102320eec0ea807b052603a408d811f016e02cc20083b5075e0b8418180230012009462d85c107ad02de38d85a107760e9c247849109062a144898bff01720762059c5ab0b4e130418d871b0b420eec1dc83a7058202cc0ec8a85058e038c45a40b38e360eec1dc80b7150a0aec1638a41116a02cc0578009003a039a05bc71b0e3216841dd83a703aa01ec5c8840b0fca1ce442891af18460aec1638b69016e2452160c5a107760e9c28d82c103b1146e38d87190e1a2a1454385db081619c43f1884f10790b0604e84950636078438d87190e2e1c342d083bb074e07540b6807b1722102c3f087e30fca1cfc39b8739100e1d6441e885101be19c44898c251846304416080b90d66127c37286eb17fe30642b6851a97231c6c1dc83b50bb22e5c2ed85e117222b6a5cbc5d90e361c641dc83b51846177c56f8b9192b200bc0048b6d80462bce00e826092b30ee41da825904be1c9600d903e8583027418d81e10e361c343ac87cb01be0e7c4898377016e2d9a149c71b0e321c5c3868ba1173a2e7c3928b91091e13b42ed91a715e60b0430a8671107a1cdc3f18293081523c639e87ae85270a4c4ac8725172200ec02391b111e10a4e8d38b970e362e7438c8b9f0e4a2e442ed82930e2e2e842d583bb076a0ebc57986151b2236943498b6d02120c0c0b591bf8b7600748d6c255041146966198008972f1c6c5ce8719173e1c945c885db0e2e2e845cb8691234a2e4e88e8d9893b719246d04725a35a2e4c392803b07760ee407389db11e146b614991ad1b4a) (q (ReplayFast.packedGroup 6 0x16ec2fb49f385ba2e0a4bfc71b227619824b6c71b0e320ee41da85c50bee16cc2de91510cb924561dc83a7043a0ab241dc00700061c6c38c85a107760ee41da83a7006a00c401b81d904be095c54285c90b7a20ec2fb8c11227a04745ff80a118dd213602287190e36308c19384f103c21c342d5876f109a056c08c896d122a10724b6c00700061c6c2d083bb074e44f40188bff186e07640508a84922b1764358490f8e2e1c6c61287191846042c5c1869312fa00941df8bd3008e318a47dcc0902162e0a474c5ab07720ed412f841d116920ee38d83bb07720fcc01583ef17fe03945e98913008e028461b47cd8b7a17da39cc7170e36309438c8c230d221a4c6048109170504c614f8d44825f1c6409781310d411bae6b08ce50e3616ac2d08d8d09c616462638c108a1b20643b94403a03234f21cacd3105323572081c07d0dd502ee38d87190b5616841dd83b9076a00842df80bb083a0f541eb84490976039c1ca8c2317aa24541ce8adf04be040c2018c4b0a1a317c30185d10d5611e432d450d8e321684321859108ee3002201c7190b4e168420280471aa6353c4bf80d512c231fc004807b0a7633c42898c1c82070ed41dc87190e36308c2d5841d17aa0eec0738915073a2b7c12f82c703c6123c074870d0b4e16846aa8c571afe19c420180d5008e20ec41f8c8b12fe1cd439c802f0212040c3c0881500122e1450b807b06aa154c0d4853b0b36143460e439d8bbe292a1cac5bf004216ac05d841d07aa11242d0839508f211dc301839c8d571c6c2e882a90cb90e7638d85cd0cba03040628008872b1c6c1ca860323290e5605d85ab083a16fc01083d707720eec1ea80e7073a112438d83b5072a097c2a186ab17a623ec0f182c70f9a19245a1821f043620f638c869e8f9b1c6c5e984850e1a36b46ae8d730cda1a4c3538455107e2dc439c810b102a27cc2a9859a8d571c6c2ed89130d5610142c88c5e8d571c6c6b08c4b0d26011c5c1810912f916462028457189d150e6aa8d6d08ae36521cec71b17922ffc48685db18ae3664023869312ce04245bc43958b5610742ca8d5518ae35b46ca845717922b34024890c817716fc38d87190176150a0c4cb4316aa0f745ae41298e361c646118bd51802304c5b483dd0c92357205dc5bf004204a438d87190e2e169c2d083b9074e02ec6118c0b077e12ec1018637232e181430384770a72300460e84211a9e35ec6b48d730a2a117c3248cf519062da403d86eb055d02ee2ec81290e361c342d583bb07720ed40c4839d01760efc0738c09180a243c0f18493058e19c441d883d107e1cd439b873910ba21343e688e916fe0e542c891af064e0c744b68293026644022c8c70d0b560ed427886ab12da4404080812d0266281c53c829306b60de41cf43958e1a23a45bf85910de60e541ad86b3140e13c454345918e1a16442a986b3140e0c9c543c10112d923a6349832115821644359439d8bb216fc38d87190e2e169c2d083bb07720ebc2208201172218dc8cb84bb0b6a181430384770bf214e42458ac50e6a20ec0738281222a19041ce86931ac235dc6d68d470532115c852439d8e361c344748b991705062609485d90b7e1c6c38c87170b4e16841dd83b903120efc25d8203040218dc8cb854f0b6a181430384770bf214e42458ac50e6a204441d80e709ce1c6c3868a870ae6166c0f1839d0ce2244a543cbf9121a078c5434ac58916153c38687f510ba2b045628445084244545bc448b8e36122c2408bfe958b44545c04189898603a438d87170e1a169c2d083bb077230245ce844901ce243c0f18493058e19c441d883f0e6a1ce43c08815150e301c25085390a76181436b816d0312281c2a9835b03512b0634991b8950f151c2b547898bee017c2fc46e58602044a2cac71b0b2a176c56245958e362b045e9457b8e361c642a1c5c70bed142e1dc83b522850e662ee86e4816b0eec1dc80b501c50e3e2cd81c78ede213c40941818e721d6a094c4a70e320eec1dc80210b7e0f5c1cc812903c2078c4bf891500d2039a094c7190732008425385bf07ae2e7c224854b01d216ac2d083bb076a0ebc0c0858d0b2a13942758c1312fe0e3c0b681c709c6440402e80690946002448a812922ee064403d8a87142e2f0423c837306b606a4600877f01421cfc3c481c8838f1c6438d8c230e1a16ac1dd83b90232057c099812d01ce10741498a87122a17641bc81c6871f0e6438c818109ca304c275897f0b2a163401084a70b7e0f5c5cf84490b4e16841dd83af035e285c1c7853f0c0a03cc2db87190b4217342ea84771a8a34c469a845718010e3e38c85ab0b4230748a087190e36308c38685ab07760ee408c815f026604b4073841d05262a1c48a85d906f205c40e3c2c70ce2071c41c818390d21e220c0c71907321c6c6118b9f089200842a580e90e1a16841c781810306142c2cd418381d22e7c010844907320e3c25385bf07ae169c1dd83af0b1e060c0d7854283071c6438d85ab0b422eac60e8129150e15ec600847708f2180c03d8009018a009432e85c5083904a62d583b5031a060c004811100ba04a48804bab8e3216842b6857118022a1c23c80c3017e00222a1c54b01d21c6438685a70b42150c60e853b0a7e125435d84af0de246a44004543894e03a438c870d0b420eec1d385430ae2) (ReplayFast.packedGroup 6 0x13a4377886107871cdc40084b286ef1c6c010801d07860f345e98c0906ee15aa222c3af07720a0438d8717040608043f08662821b0ebc1d3860d069902d638d83a70b42018c08c83bb03aa2a14222810d040610ec05a808b1225043620f871b085604345ff444580c606d4222819f18d6118439c8c9488c3018c0da819f18d6000c88f444582320ee41da83af074e0094018802f222623a40ffc5bd031b171c2db410d8e360e9c2d0806302320eec0ea8a8502de2efc0dc81b507720ed41d7810d10b62174430873f0e6a1cdc3fb8811031a009401780e72226095c489897d15b6213445a418d8e2e1c6c612855303be1c64611870d07760ee40718c771226005424380010b36118439884e709da42aa086c71b074e16840318119077607545428717184a1c6461183b9075e0434308828b163e06345c1869304f634a20c6c3b5075e0c0c00181190e3616ac1da82dd0526046c4be910102121ce402e8961223a467c5c9410d80c61c5c38d8c2506b6154c38c8c230e1a0ed41d78ac10de62e0c18182dd0e720a4c08d897c80c71c6c1dc83af031a018c1408b1e80c71c5c38d8c250aa6018c39a83b5031a1c3438c8c2310ba11143088ac117060ebc1ad86f306061a44604810d03fe0eec1dc826f0112244c07180e7004a00241e58756888b111438d83af077206341458279163d111638d83af077206341458663163d07fe0c6871b07720ebc10181ff0516024c58f41ff8c7a0636031873510ba1fd438b871b184a0d6c2a9870d0b4e16841dd83b9031a006c0ff87ff0c22170437886bb14f2080c31b91970c0e104423b8bff09161114210808b1832244c29f80e300b245ea53cc71b0e2e309438c8c2306b6018c39a885d0aa61c343ff86110de61a4460483bf03fd1ffe0ff818d0036018c39a87ff0e2e1c6c61285530e32308c1dc83af14f20efc2e18c090d2213a425980ef12fa01b482b4a798406285e38d83b9075e024c1438b1e83ff063400d81ff0f93170c1eb45158c22169c1dc83af00fe0a1c179c44d0fc2080a0ffc1ed00c61cd43de87170e3630941ad8719184614543e481ff17061a4c19082f28f93063400d871b0e32308c1dd83b90b2a03c466d8027033e01cc67d917b01c507fe0c6801b00c61cd442e871b03fe07dc1228255163e1f241ea875712b11f2638d83bb0772038c04489128eaf1c5c38d8c2506b6154c38685a70b420ebc1d3807b00fa113430886390de2181429f834d142d14560f680630e6a1ef438b871b184a0d6c38c8c2305ee2e0c18087190b56169c64e84c10727136c18b86a0838b1c6c0698089038a2c7a17bc69306420bda0e2c01b03ee01cc03c81091865063603187350e2e1c6c612871918460eec1dc80e712260e4c60481c50d262e0c0c68089163e07dc28a8bd3116a04242b545158e360ee41dd80e71226018c39a808b04060e4c1df8c08831b1c6c1c98c0907720eec073818d1225071638d80630e6a0e4c60483b90776039c489885d0f021c5c612835b0aa61c343778515031b071438d83bb076a16ac074816b12fa03b45c183b901ce244c0c688b48a2b1aec38d83b90776039c4898717184a0d6c2a981df0b4e16840d4808b02da080c1df8bd30ad612ec29e8d8d0a2a30622b5c71b07720eec07389130b560ed40b58c3b008e25f21c9c71b0ffe1c5c61285530e32308c34884e909660dde38d85ab07760ed407480ef02d625f21b8c71b07720eec0738913038b0efc034c08b0405018e38d81df0e32308c1dd83b90eda0e4c5c1806312fa13c4193815b02b200ec07480e71226011456d8069031b07dc0448b1e80d30ed41d7830280c716ac1dd83b500c6059c39c8ce480c7212c38c871b18461c341dd83b900d2304427380631226039c5b8806715b60c9435840638e321c6c61180691822139c408878b0e2e30942a981df0e1a018c1c8831d052604ac54285770b3603640e5406390961c6c1c98b830e32308c0348c1109ce1c3403187390d5d04b616e8bbe80c71f240ef87170e3630941ad870d14f20e7c40885ab07760ed41d7816b00c604b400d8302825b30cc1dd83b50b5605ac0698073234a1c6438d8c2309ce1c5c612855303be1c342d0812d150a15dc1be859b16ce1234243820317fe0304216841108f104b638d85a1077604ac149837106ee2efc5b380bd0315018e1dd83b50b5605ac01d8c330e321c6c61184e710221d5c38b8c250aa6077c386806d00c62f4c248859b0ad6037c2bb8c19013a2a148b8818d001101a638d83931706212c3e48717184a0d6c0ef871918461c341dd83b9025a04cc5428293063a0de41cf80690e72057c08480e71812244c27482c3057e1acc56d8b1f0bb2142a034c71b07262e0c3c581df0e32308c2d583bb07720ed40b5806914f2244c03380e316e203c404e8cb9033e071253cc71b05860afc56d9115163d01a638d806900da244c1618ada87271f243c5876d0e2e1c6c612835b03be1c64611870d07760ee4349832114f225f4562858d09ce13b46088bd319ca04b40998a8505260de41cf81cb013a038c489871b0b560ed41c982c301ae2b6c0e5806d150a04b48804b7180ce01a42ca4ac58e361c6461183210e2e3094349870d22412a1e01083bf022929e619081df09e203b40ac4a4b8e32404a3b7c84f0edd1f2e3e5839e942f2efc3638c18940f)))) (q (q (ReplayFast.packedGroup 6 0xe9c03180250052009c0718c9503b2244c542809f055a2d9a031c3af0b4e0eec38d8063142606c40348019016a06bc38b8c25001245bc28a9177177e369460c86c71b6a02ee30286da80d31c6c1dc83bb01ce244c05a85a7075e018c50981b118c6035464a80210e360ee41dd80e7122602d463185a7075e018c50981af00f602ec4be804515b601a40d883b5001200bc48786e504ad02ee38d806314260ebc2d383bb036216ac1da80ba80d31c6c1dc83bb01ce244c05a85a7075e018c50981af036216ac1da8c6301aa3254034807b15b601144be80bba20203fc0978008816b0ebc2d383bb0e36018c50981b10e2e309438c8c230d221a4c47d40b380f641a2034c71b07720eec073891300d20ebc2d38063142606c40d78717184a1c64611911517061a4c63180d5192a01ec05980bb0062002400f82808167169c1d783bb0e36018c50981af00f606c41dc828b003e07ec00483d9097600c401686ea80d3080c38d808d163d018e38d83bb077202cc073891300d21c6438d8c2307720e9c1d783b500c60464059911312fa0c9c27883bb01ce244c38b8c2506b6154c05a86910d2630245c18293077e2f4c45a804701ba02240749169163d02d605a85a706ee113430887190e36308c1dc83a7075e0ed403181190166444c4be832709e20eec0738913033a1c5c612870d18c646d40a48047008a17640448cc317a62b6c58f83bf0a16045a059c7170e3630942a9835b0076041c604829305e625f438c8c2309e20c9c06e80ed170603a405a85a107760ee41da83af060600742e180b304060f540458411142e244c8cb80e300b211dc0048bff00f633d467884571a0502ce38b871b184a154c1ad803b020e302414982f312fa1c6461184f1064e037407485a701da2e0c1da83af003a0c0c05a806307760ee41df844d17a6071430880b312260b740718bbf004a002403a80af03ee2d9c1318b1e85eb110c67a40dd83be0372179c293016a018c08c87170e3630941ad855303be1c64611870d0b56169c1dd83b9076a0ebc0b38739021203a45c181a90f061e1439b873b0f7e218c17b86f303da184414582f2852702d403181190e3616ac2d385a107760ed41d3816d03aa2a140b78171177e306429d84b312fa12ec0b34107816a018c08c87170e3630941ad85530e32308c38685ab0b4e16841dd83b5074e1a44274829302da07545428171183214fc29d86bb092a1bbc4308737100212c407480ef020d0a4e38c871b184613a438b8c250d22018c08c835b0aa6077c2d583bb076a0a4c4be816701d20bd2149c4e903be0c9c07780dd82ba18040d440b5852602d438d80dd183214cc03f806302321c6c2d585a107760ed41d3801d0012009401581d909c62a14608811d12fa059c39c86ea85271c6c05a816d06e20a4c60443718e321c6c61183b9074e0ebc1da80630232444c4be84f10e2e30941ad855303be1a4407782f583520f0c3c142938e36018c05a80dd183214cc03f829300120dc438d83b9074e0ebc1da8119222625f41dd80e7122616ac2d08bd3116a011c41d8c5309c6164462542938e360ee41d383af076a018c08c911312fa0eec0738913016a037460c85330a6e0f1c5e9804718ce1a1462940dd816a01fc03181190e2e1c6c612835b033a1c64611870d0b420eec1dc83b5075e0e9c28380dd0b1a15b42b88bff150a0764061846703320024525801d222625f447483270bb2171c358869f10960b7439a8b830f7a1a4c07682f481bb141c05a807f033a066428380b502da018c08c871b0b560eec1da846102ce03744be80ed17060b745c582928a330a0431c44618a0e02d403f819d032a05b420f80630e2e1c6c612835b0aa6077c07481a90efe1cfc4038519092a0a4c2da846109cf008400444618b4204641d383bb03b21c642d5803109c61a72149c5a100c604641d383bb016a01fc0ce819503b210f421f80c306ee0022096c07f021b181c224843c8177184405d40dd80c6046438d85ab07760ed40b380dd12f9041e0b3897c816b018c08c871b0e2e16841dd83a703aa2a1405a8c1902e215c4083897d02360a4c06e80ed17060434685860d0da9043638b871b184a1b1c09640dd8e321c6c611832709e21c5c612835b0aa6077c38683bb077206a43c087350eda20440ae859b0076037458641078e360e9c2d0806302320eec0ea8a8502e216ac1da810c816b018c08c871b0b560eec1da80b5020e25f4086c1670e72341a083c0b50e360e9c2d0806302320eec0ea8a850e2e309438c8c230b4e0474608810d020e302424f853d0c1a1b5a086c71b0e32308c05a8717184a12cc60481078d22341a05ac71b074e168403181190776075454283af02de2efc05a8c09021a25f40778106821b1c6c05a8c09074e1684031811907760754542816f177e16ac1da83af02ce03a4083c4610d760d3205ac71b074e1684031811907760754542816f177e16ac1da84b312fa059c38d83a70b42018c08c83bb03aa2a140b78bbf096625f40da8739020e02d403e8c94816b1c6c1d385a100c604641dd81d5150a05bc5df810d016a0022259c71b074e16840318119077607545428717184a1c64611870d0b4e13c4193811d02363044149849f0a7a1aec245869313e5122e1ad85530dde46ac35744618e2e1c6c612835b0aa61c64611870d0d22) (ReplayFast.packedGroup 6 0x2f5c24785db09da10243f3881910860e746458ab5122e01cc16382450cde34f432182a10efd0e7638d87190739019638b83bb077201941f5439d8b921f32032c05700ca104438b83af0b4e0eec032801b0362286401d80630926034c02b83db00aa1c64613870d17ae01cc2ed84ed04aa0ddc20487e70012206428a884323790c762e9905a81730ee41da8a4b04bd019638b83bb076a16ac0b5898100ae018c2d383af0362019450c80ef01da30345c385c30112022c5928bf303ee0efc570856b0739015e38b83b90776015c07289170e361c6424286af0b7602e42e584e9063a17da274c3b9074e1c5c1dd805701ca245c2d0847f05661cfa18ec71b0e2e0ee41dd805701ca245c24286af0b761c6405c85cb0bf217640318493058e309c38683af0c8625fc337821b050220fc5d08b2510820c742228851077e303427486b081731c5c1dc83bb00ae039448b86af0b761c6c38c83b50172095c3b9c5c50bf1121638b83b90776015c07289170b560e9c242841d0c8202e42e282ad12fd121638b83b90776015c07289170e32309c0318bd70bb612142e1871707720eec02b80e5122e1c6c38c864120c602e2032cc3b01aa31aa02bc71700c61c6461380570bb62f5c2ee8ae100d6245c036898100ca019c01d80550776169c1d78781048a02e4321860101d206c450c808901da2c940fb8b868c03018c24987170e32309c4c084f1064e0784386815d0ee62064421866d0f062864300808b164a2fcc0fb83bf170e044c606869519851e0e1dd85a7075e06bc28a80088f03018c38b8719184e015c2ee8ae10bb21cde1dc83b51496096202cc7170776169c1da83af01d206c41818a1901da2e1a02bc0590836016403380630e2e1c341dd83b91916355439b80570cde124c1f5c0e3122d015e02c801d1b32019c01d87170e32309c1da83af107e211442087d30f5e0fac4c0806d15c20c9412181ed00ae057c3abccb906060bc45c343eb90a21c5c38c8c270e1a0c9c27886b080cf018c38b82c5058e2b84035891680b300ec38b8719184e018c3868bd7091e13b402c898107d6322c6aa840b0fce206442187370cde40341638ae100ce245a39bc7170b42190c22f847f18050fae38b805913021c6438d80f10496019c48b80b90b8a281a05cc5a107720e9c3c1405b970e1a5460640598e2e1c64613870d064e2f5c276803b00b204640f0815b0ee6206442986b080b31c5c02c898117ae00ec05c40598e2e16841d383bb03b22a240ee806317ae123c01d871b0e321c342d583b502ce006402b80f1049609540338917058e016406f875d1032210c02d86112379016e63b871705822c9413d8c8c80b31c5c1dc83a7013e0ab45b540578e2e16841d383bb03b22a2402a8c8b1aaa336c0da8cfb001201fc3c040558e2e1c6461380630e1a0eec2d083a700b22f5c24785db09da0fac01d802b004e07645448057191602e44c0805500b6245c57082c701420c94601847f0c861d5a05cc7170e32309c27680630bb6123c386832701721ac202bc7170b420e9c1f580290056018c38c8c2700b22f5c2ed848f0e361c341dc805701e2245c02d82c713021cdc33786430f0711fc15a873e8e6f1c5c38c8c27064e13b403185db0e1a2e5a1f5c0630e2e1c64613805917ae176c1dd85ab0b420ee41da83a701ca245c39b8037006a05a40ec89811512011c61b8c57013e0fac3bfc2b516d51cde3bf87368f0335b423c845918051dfe38b83b90776039448b80590e361c642d083a701e20fac23f873f043a0ad239fc7171806018c5b586490e7d1cde38b83b90776039448b80630e32309c02c8bd70bb6121664580d518ad0fae38d871912da03c202cc71b0e2e16ac39c8917090a113c1f580590efe10742e2873722751dfe24280590c86018c38b8739122e124c1638719184e1c3402f805d15c226042ee832509e21d5e5cb866e8e6f0a3438d87190b5610742dd85f9043a1cdc3ab90a501aa311a3abc0d518951cde63f90a518f5121638b8739122e300c39b848523061cfe38b8c030e362dac33080a31921121638b8c03090a1cdc39c89170e360eec2d585a1076a0e9c0b481d913022a240508c3719220114330891515c1121639b8063090a1c5c39c8917058e078c38c8c270e1a0eec2d083a70076009c02f81d915c22a242ee80a10cde037c421873b90321d7239cc3bb077240b239bc003000e1c5c031871907720e9c321864916d60ad41138033005243aa02cc5a107d611fa02bc71b0e320eec1dc80e500b2015c078473587760ee4073802501c51bae38c85c70d391b962898c1e8db7131c60a46af80c61c5c2d583b9076a098420e8ae1073b0e745eb463d84ea3472300c0630e2e18540448a188b23007420883d48ad71c6c38c85c90bf112ce208807488c31c6c38b85b10b6a175c2e485cf0c72351469e86691a8107160e28a1113d605d44d041c5838a29840b88bba8787340c3348cfa86ef33ec0cf8cb886e305d468540bb8e2e02ea17bc7170b4e168429f86050dad037638d87170406080406e42f38bba0c94149d0df0ce107ee2088072838b05cc0b78a82820f041c4e5412f9a9633b408bc33f04d5041e38b8b6b16c21ed459c40ff82e6342a06ec3b9075e0a1c05ac0b51146024c46a40b5811602344de4069882201c2031c069016a0eec38d85a10772)) (q (ReplayFast.packedGroup 6 0x6bc50c81df017a039c48b82c709260bdc30891bd108620643ae80df01162fcc0bf805b02d6260402380ef17ae0efc606417f8e2e169c02a806500b201ec1d783bb035e28641dc87190e36015c03e80bd01ce245c0448b2501162fcc2dd817f05da17e41df911502290bde2d383b9075e0a1c22680dc85db018c38b83b9077601540328059075e169c38c871b00ae01f405e80e7122e124c163807b035e28640ef81010bb2309c2d083a70b9617142f482af08ee2b845b58c03064a19246818d45034a0a54870417f80ae16ec2bd40bd8b76106c07883d50bee095422685b50a31016e02a806500b2330c38b85a700f60ebc1dd81af14321c6461385ab07720ed4073816b1876245c4c08045008e022c0448ae117ae2fcc59283bf222a016a032c7170e32309c1dd85ab0b4e0ee41da83af003a008c01081b101ce0c0c0b58a19122e2e1c4c080ed198630ec34a8047181a0f1c5eb40598012019438b83bb076a015401685ab004a05a44c0802f00ae04042dd871b0e32016418285c70bf217dc37582330802130c05e817f00ce333c0a48c4682ff334c0a48c4a817b32a46568067a30e085a032c3bb076a015401685ab004a05a40178057020216ec38d87190b420ee42e385f90dd6095c27183010976044a02cc0570e32171c34f40578e2e1c6461380630b56019402b80590bb617745eb8ae1083a017c68f405980ae019402c8cb90042002402a8717077616ac1dc83b5004a00bc0168c57083a097c0b48bd715c2012c4c0405980b2015c03280550b5603a40bf80230f920024012841c80b3015c02a871700b2019c0bf8cb900460024012802d1866315c66d81491301019e03280591aaa015c02a87170b56168401084bb001235fc0168cdb09c61b6a02cc05700ca1c5c38c8c2700c616ac2ed85dd17ae2b8420e83c700be002202bc06500aa027438b8719184e018c1dd85ab0b4e0ebc03d81af1432077c02b85db0bba2f5c570841d00d600ec033806d122e2604249832709e2037c3ad88410ee2057407780ed00b230345c383bf03ee037202bc7170b4e01541d783bb00f606bc50c800507720ddc05e84bb022a0c0402b40bd80aa01f46b6807b19f61c5c2d385a11afe14ec37240b987a60f5c2df844c80cb015438b8719184e018c38683bb0b4e16841d783db006202e45eb848f0bb613b42038c2f0fc61f9442788411026200c032800900f601f467d81af1ada28641bb81a7033e166c2878c1f0a76125425d84af1819019600e802300c902ee17b80ba8173104438b8719184e018c05e85dd01722b82095c31305c102f602a80310822019401187170776169c1dc83b5075e04ac570825f0bae02f4180800901ce01ec48b81af14322a1c27440bd98ae015438b83bb0b560ed465c816b1302052466d8313001204f405e8230825701942e180230e2e1c64613806307760ee4119820b025626041cc80e7122d04ae1dd85ab076a0c040b540658e2e1c64613806307720ed41d7826115c2177402bcd1d050209cc59240558e2e1c64613806307720ed402b805500ca040464585db0bba2f5c570841104c1040638d87190b92103c503406580ae019420780650e2e1c64613806302021774570805507720ed42b582608203015438b83b9076a34740808c5704c2292c3d38ae0820315ac032c05500ae0f6c38b8719184e018c5eb848f0bb613b403284090fca21043b8812b185e05fc074810113020c9c0ae41018e2e0bb45c3805500c61c646138bd70bb60194095817f185e315c24784ed00ae0f6c20487e3109e204c38683bb0b420e9c0af81090202076466d8c0d14322a240e1854d0b350bb603280630e2e1c646138bd70bb604ac62b805502fe03a46178d991a3a123c276805707b610243f288410ee21f9c40c87cf0e1a0eec2d083b9074e0c84176815d1302057c0ec8cdb15120704071839f058e245a0bfcd991a3a1c5c1da83af0ead04ae38c80570e36172450340658e2e0eec1dc803b0255015602b87170e32309c03183bb07720fac07289170a2a01545eb839d0bb6019202ac057081e0152095c0e501aa245a02ac0550e2e14541dc83bb07d6039448b8719184e018c1da825f15c21774032c0d51915015603284c900ae1c640bf83e700aa04ac350405580aa132418c814482ff015c2eb84c900aa13841ff406580aa1c5c032801f0992002428a83b907760fac072891700ae2604023804517ae2b8435785d7048e1dac1f3873f043605fc285476b87720eec0728b730a17044408783bf0a160372357c71707720eec1f580e5122e14540228ae1008e2f5c02b83b50c03103c12f44c98a2a1c5c1dc83bb07d6039448b81e300ca03a402b83db0b5616841da83a702d207644c08a89008e01145eb8ae109920f9c601873f014231bc08d8ba10aef086c15644c98e2e1c6461384f1064e305408e857702b21dac4348805099114561f580570e2e0eec2d583b50c0205a428a89808c031abc38b8719184e018c1dc83b518ae1774570825f09c21eaa28ac0630e2e0ee41dd83eb01ca245c1638065003e03a402a8719184e0e9c0a3877f0bb617745eb8ae10c02190c1598c370e2e14523bfc3eb00ae315c357c40f07390fae1f5856b8822015a28ac29f16d513a60458bf2890b0c9412143eb8076019400f805707b6015438b8719184e018c38683b9074e) (q (ReplayFast.packedGroup 6 0x116c22c85d31ab90bde222809d07720eec3da80e30ebe0e9c20f8751056602ec2da85b10e361c5c1d791770322201431c82f70fee20ec3f0877f10960a7c597484b84c61b045a9483b883e169c226871b16062c3c5748647107d1fde20f85a70b6216d438d87170c7211341dc8445013a0e9c3a882b308b61fdc41f87e1052e2b9a402c41f0a0e111404e87510b6a16c438d871707720ebc13782870c6e110421388038fe220343dc826910030a7c14b87fe8f6b111404e841f0ea202ec2da87170f6a03cc36b86d5067a141c3fb84290fe220343dc826d053e1ffe2ea8d448fef116c22c8d450bae35723dac3b9013a0e9c159841f0b4e16841d7834d0a7e1ed43fb8b2f175a0a7c3df47f7883e169c2d0853f077602748b8845b0f7e29640528b308f6b107c2d385a10a7e0eec04e91710e2e1ebc14f845b0ee22d545a98b4d06e31b041b847578b4217442eb8476888b1d5c03e84450b4217342e984768eaf111405d85b50b621c6c38b83bb0b4e0ee41d783a7190601fc216843501c606bc63986370daa0a1c6468c99069a037413c83e9867e1fdc35f8afc8177113c00285b50b621c6c38b85a70b42107c325807b0b9a11dc2eb83e9017618e481540bb883e16d42d8871b0e2e0ee41d7826f050e18dc22084250fe220343dc826b04d20cf405d87b48e93107c2d383af077606bc17b844d0b420e9c1a6853f0eae1d24400878111e602244ef4781883e1ffc28b87848e931d5c20f85a7089a1c5c1318749168e1b044014757883e169c2d0853f0e2e1d5c3ff87850a2e1fda3abc41f0b4e168429f844d100a200a3a4c41f0ffe0cfc3c2464b8b421d4423e4445888a192c03e807b0e921d5c07985d51a691d5e03e8d7300f6169c1d783bb035e0ee41d3834d0f7a33d46bd833f0b4e168429f87170eae175469a82990ed72cc435f8b368eaf018c083864917611d2667a871b075e0e9c2e886611a6a0a34079834d1af60cfc13690670f65192e22285b50b621c6c38b83bb0b4e0ee41d783a700f20acc6488c8300fe038c0d787490c72323413c876b0c961b5421880dd0eae2c1a325cc73075e0e9c64c834d067e2b9457f864b15ed1dae38d80b515de192c3238b0e8e930ebc2da85b10e361c5c1dc908b050d11162da85b10e361c5c2d3841f0e9218e43c0807b089a17343b580f30dae1b5419e8507088a080c21387f1101a1ee4135826d0fc2192c3238bda8fc309e46d044458b4e0ebc1dd81af0b6216d438d87170c720ee41d3883f088a0a3415790b10bae115c2218d58888b16c42da871b0e2e18e441f841f107611143f090b10c8a024c4e447e18e36192c323809313f911162d885b50e361c5c31c85a7089a00141dd83b905ee1f8422280e71a822106122820890771c6c13587b9101a1fc4214883b0c8a192c576483f8886368241dc0630fc2276c578476b8b9a169c1d783bb00f606bc2d885b50e361c5c31c841f089a16841dc83a7069a14fc41d883f0f7e1dac3de80fe8ed716c42da871b0e2e18e420f85a7089a080c3b5877e907f080c38d8be3174e2f6432287ae9077107c2d385a10a7e0ebc1dd81af0f0a1ffc19f851713c6024c57c4807a1ae09b2402caf50d9a2c12401c41f0b4e168429f844d1a1636a481b827915ea05d4515480193c6022447a47ff85ea33fa3fbcaf90d822c623c2c4431b511e063a4841f07720e9c3a882b3192216c42da871b0e2e18e4646841f0b4e1e14226829904f2110c57347498b9a09bc2da85b10e361c5c1dc83af050e18dc22087810e921b5c36a833d0a0e1fd686b826a8e930ee42e683a70e921ef62ea82ae8e93169c03d85a1075e0e9c1a683bb035e1c6c2d887170b6a0ee4143863708820a042e6826f000e1f943f887e9101a215c3dc874904d61ef40ea82e30602033c06987f5002602623facca1067e331a3f2c41f0b4e168429f8427084a1efc07fc0ff0f9b192c324806281ff1c6c08386451666272436680fe8f7f340c28b8db08f7b0ebc1d3834d04d209ac17283130f6b04bc14c87af9a060cfc6d8478199221ebc3c084248f5f1fc440687b904d20a642ea8c7a8f57237447e80a511591e9e6a2824518bd1e162d385b10b6a1c6c38b8639089a16846418c7b191a17442eb844308fa324463f84570eb51e0e3c188b3014a238a3c1c0a1014628ea3c0c4570ba631fa3bfc5b50b621c6c38b85a70c7211346d484430eb51dc638d8a7514de191c51b476b8d7e2f723afc5b50e2e1b5c0c886d48ebb2f945f1861516091d6e101871b0e2e2f6c3abc645160618545ee47518b6a168403c85cf08f11cfe59d8bc90c8e2f12372c5d7055d1b6e51a88f88d5f06d4056866f800241e43a840798e360ee41d386610cb61744156407780f2000c03b457b85a6038a2b5c64f084a153683888348a330c3c1728387027914562ab85ae8a1f1c5433742bb857619b2285c55f0df506c60f381b089d30b4c14344c9877a0be414044af828a0504013833302d5123e1ad86f087d700742dd875e826704cc1968058873b16fc1ea43778b7e0f6218cc59d08990bb627a85850b5d071e01680c682ff0eb42d483bb0da21bf205ec01f22b9019600090b702ed016e19384f10b36071c0ac405989f2059a02bc0190011015602a809d0e2e018c38d87190e1a0eec2d585a707720ed41d780570bb2019402c807b00fa) (ReplayFast.packedGroup 6 0x1c823f8c06300aa16d42d8871b0e2e18dc101861323391c9638d87190e4a2e6c5c685dd171d1f966ce8cfb067e40e2392c71b0e322aac55685db15510f0e03c85ab083a04a600e9092820b006c849406180f200241dd85ab076a0b8409e810500c205aa07fc0ff190617542e68d7300f21c6c38c83b9074e0abc69a82990b8e174c6b6895908c21c9454b8a9f0bb62a8207fc0ff0b9a01e41dd85ab0b420ee41da83a70b8e17542e982af08ee0f0c3f287f112b2118440188b50a861fdc22b8d3102520cf413687b310b21e7410c8215060a08dc11e82e11a26212c62541298ba61c6c38b82e50d3604a43228b330d822d923fbc5c70ba6118403c85d512b235746a287f7067a09b43d988590f3a086410a8305109a0b8245ac71716aa2d4c36086bf21611fc62e385d50ba60f0c03c871b0e32100c417895908c245f43e687f11147191c5638bfb0bc22f12434cac71592176c55c485d8e32165456f47f78baa35142e385d308c201e44ac871705c60b9434d8129109a2ac43608acb0fee0f7455f484d877616ac1da8237047a349462f884b8602009400d816700e920be6d882991a950f0e1dc83a7055e1c6c38b8c991922322c63d8c7f0532115c5aa8b53169e1b0433483c31919200e6ce919b0fff1c6c38c8b51169e176c59d47f78e2e2b543f68bce8253165409447f18e32165460047e5805a073406847bd835e09b23bfc859105d1dae22784288ebf42b410c47578bb62b4a392cd6d00f241bc11e8725189d1b9600d80088cb3130c1f2464b98422b642f08bd088c301e42d58c0f08390f0e2da85b10e361c5c31b8639088209bc88243718d9a1b1c02a42f784f236420d7c6cb0d8a015207fc0ff035d098e1318bf90d822fda0d7c5a70b4214fc1d783a7069a1c5c2e681af1af633d419f82f70ed60dc217bc3b9074e1ef20d7c5cd075e0e9c1a685b50b621c6c38b83b905ee06bc31b8639088244a413782690f7220343f88425084e1f943df8517055e115c2eb8cf0835f174c17b85cd0b4e168429f83af074e0d3423b81af078511166d084571ab10f0e1dc83a70baa0abc59886c9167106be3d7833f19fe33c422b81af0b8e0f0a17bc5cd075e0e9c1a685b50b621c6c38b83b905ee36a431b8639088244a413782690f7220343f884250fca1b948cd42f78b9a174c6d885a108ee466c0d786690b8e36720d7c71b0e2e193c2b58bfd105e1864868412f8f9a43243608bf881ff0a341d783a7069a16d42d8871b0e2e17340d780ff0c6e18e4220912904de1f943f8880d0f7209ac3d782990baa04ba0d7c5a70b4214fc6bd8cf51ae60cfc14c87cd1a6a1d5c13140ff8b9a169c2d0853f075e0e9c1a6871b155e03fc0d782f705321f3413184770eae1184676851717690bde38d87171b421efc57c8bb50c2a2ee2131c717175a2ec435f8bae835f1c6c3d78263067e0a6467f8ced0b96175c3ab83c319e2115c58740ff8b9a36c414c85d51a95037628b8bbb01771af45dc40798b6a16c438d87170776169c2d083b9075e0e9c222809d00f20acc07f86d70daa1d7c0c580bb086a10c407181af0c6e0a1c06e884d01fe1d7c07980790ffd02ee07f875f01e616d438b86d7067a0ee4222809d074e01e415980bb0e361c643258d731a6a0a7c2e585d704da35b46a787b308be21645a78b510fae176c1f040ff81760bdc07f437180aa2d843638b3885ef01fc083cd7b0d0235da07fc3b9088a02741d38079056616d42d8871b0e2e0eec2d385a1075e0d341b886391006038c0d780ff08fe10b421a85d701ba196417b829f0fee111403c85a1013a0dc42d885b50e361c5c31c880301fe11fc2eb83b9074e0acc2168435075e0d341dd80e30b4e06bc06e82f707d2196414f844f05ca0c143bf908681ff169c1d783bb035e02741dc80e3074e0d348b882b30e3621742188869053e03fc083884b0f6921a62d383af077606bc68187af0fc226b4514817115f121762d383af077606bc04e83b901c60e9c1a6917105661c6c06e8659109b0a7c3da88011097237c41dc0891389200632288e5014228f23dacaed0c8a2ba232cc5a7075e0eec0d787af0fc22bd44d6808b11850dc6222809d0b6a16c438d871707720ebc1b8864b085a19621b8c7b5075e0e9c1a683bb088a02748b883b900f20acc38b85a7035e2004083883b01fe1dc45a98b4d06e22cba41dc7171b621ebc3b540ff820e1c6c07f864516bd200603c88010889200e222809d01011ed62da85b10e361c5c2d385a107720ebc29f84310cb318dc1434079888a02742da85b10e361c5c1dd85a707720ebc1d385d10ea201e432c807f085a10d407181af0c6e1b54143834d01ba0bdc1f482970f6a1fde4e0808911b11ed622285d1013a1d4438d85b10e2e16d403c842d0c6e196403f84350daa0ee41d78287074e0d341dd80e30b4e06bc06e82f707d20a5c22782e5060a08643bfc7a3101a1d4c05580ad0efe05d43668d0a8eff02244e343e984f2350217bc3bb013a45c417b829715ce2bac5128ae515de05d467f42f78e2e352c1f48cec8177111404e85b50b621c6c38b83b9074e107c05d875105661ed43af82f7100618e43fb88050fc20a7c3bf8b5516a61afc5a6480590762c4a401c445013a107c3a885b50b621c6c38b83b9075e09bc1438637088220144018424900b111404e841f0ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x141c8588d3487db01841e68131013a0ee41d382ad07750f36082839307720e9c030809d055a1c6c2e286610ea234f44a0844f13420fb442584c3121e43341e643ed922641543f2439387720e9c030809d055a041403c83930b9e04c41f64393820a0ee41d38061013a0ab403c85b50b420e4c2e6847f026227244be43938bb20ee41d38061013a0ab42d085cd08fe04c41c9897d13421fb21f6c72d07e20fb40048771878e128239ccd5d0cd235622eec71b0fba1ce42f085dd17891ce638d871917f6177c5e343c380c21fb408285b523121c646aa8d951b3a35b435f84290fd621643eb879d07ca421c26183050d410eee2e383938b42018404e847f077645c4082871907861cb46ca886919f61dc40da839319b50f0e2d08061013a11fc1dd917100f216ac20e83c3003a002439c880112fa28dc67d81b519b520061dd8061013a45c42da85b10e361fb484e89db08be20046788cd3036a29024edc3bb013a45c438b8db11a0633846d68da1036a1b8c51f49cb847a085a4e4c7ed137b14cc21f49a1820a16d44c0c7170a621b52082c5d3020925f638d871915322d442ee8b4e92db018c60085dd1599258629b80f291c3096412f801b00560022082c5d50209228e014800890d3355422f8d948e5b1c6439647dd8e361c6443447a58a6e1b52183c719060e2ac2082c0610b5616842e685c70fba130c34d84e305ca041419e88a311b2244c1a587a491b334c422f8d448f4b1e94030845f1b0e1a146d848a380c204c404e83a707720ad42d0847f0e361c645a78b51153217741e647dd80c21734098809d074e0ee415a85a108fe171c2da87190e2e0eec3508305062e076447087dd04321e7442c87b312c21b5c46c88a30f49236638d87190e2e2d3c5aa8b5116a62cbc3608d651b3a176c46c496180c20cf485e48a388be228a489c3af074e03cc1a647dd8fba34c2470c09d0e361c641dd83b916962d5c5ae8b59147219140508d9511c21b942ed80e500d62cf23f6c7ed12263572396c72d0ec22a842ed8a9692bb1c6c38b8b4f0c2a2d4a098c2970261041603c83b9076a0964082825e921f01846aa8d3d12821d7a0b4c71902d2243a4a0c2971a79245e1f28915a07a1eca3f6c45b08be353a3abc6e31ac105a638c81690fda1d5a489c4591ae5243e0b48bcd0bba2aea47dcbb70bba2aca479c71b0e2e018c60b86c1176923a61f2864f10621f62472c691159d238e3408da48f4b1e946b2473f8e361cfa46cd0a3043123566c786831b69228e6c384c719c120c6423883090bb184c10147c18a2e10a2396c71b0e32238a392c0010e5a1e8a230c01503e10c1e2ee8ba4831330045a8864717f501862da871700c21b5c1dc83a70b9a1754157834b01e631ec2e685c70baa174c42e85b50e2e1b5c1a580f31a8a34c469e8307060a0c5c34d87dd03110c1e2e385d308c2175469e807912b203fc69886bb0e321c342d585a10d421c9426184e306f60464016830700121f0400587d310e21c1c2bc880290bb16d438b86d7069603cc6a28d311a7a1b54283833d00f21c6c38c85a10a6211dc69a895908c2115c07f88a3216105a638d8168909b35b42a190b0905f131c40147f18c96351232cc44f051a1982325c34b01e5062603c871b08c225640c480ff0c8e05a22cac71b0e321c5c32540618baa01820b4cad10fda2f2a07fc71900c6165442e85df17a9030e00c830280c3174c1dc83a70b9a0abc32c80ff00f2171c46a895908c2018418283170d36212c06187f122f205a40c487a58d0a354a0c4c6e50e361f743d2844f07ba06243228b3e8fbb333c2638d388f4b08643d187a5101a1f143ee883707c2193c2ed85df20991b9638d87190dc905a638d87171aaa336c6bf84c716ba2d5c5ad86450d820f32061c82f0d0a403a030c5c708c201e44ac83b9074e0abc2da871b0e3216ac2d086a105ca0b8403084c3067a138c299843f087a128c22787f1018605a41e6876111b22d8a3b0c5dd0bbe2d021e6c5b50b621c6c38b8d5507ca1f5c42c87b304ce09bc31c82f682d31c5c5528aa30d7e2a72061c4a7089e0b9c03c83b9076a0ebc1d38403072a05a414c83e50faa215c3b083cd0012030c0128195188e0674085910d001e03f20b4c39508c201e44ac83bb0b560ed46a28ce1109a0f3400480c3004a06540b48c5f0216101465f814912811fc638d87191b6220bc6ce87f111c72d8c54f88d98bc22cfa46ac0790b6a168464c847f087e14cc3428c86909714cc252406180f207340168061038d1fc62da85b10e361c5c334908b1b5119662ea86588dcb2d6454d85dd16ad196632c85d9075e0e9c1a685cd00f21c6c38c83b9076a0abc42581af0fe22cd459985dd0bb62a54596805f84b2097c02f86e48fe3173432c85d310960ebc1d3834d05ca06bc2d083bb062e075434d80ff0e3616ac1da839511aa0a643f88ccf0c8e2ecc52d84c7023a34e44ae84a102ce042417148d5992235142ec807912b21184171884d15611fc603187f10cd211248ce484b87720e9c15783af069a16d42d8871b0e2e36c46a5882f05ca0c1410c879d10b21ecc134826f0c7236a433490491b6919662ea83af074e0d342e6871b0e320ee415785c70ba636746ca8cfb080634f46aa833f04da1f9459c8b330f660c1432288590d421f5c32c480387ca1fde00087d710b2) (ReplayFast.packedGroup 6 0x78c408880f03021dbc06f839b02b92f2e003800501c6038416b8074835b06b48b2836702252f262aa853e978f01f40044bc380460f521b5c36b050d2f0601b8230977f13ec27983f6977714d42514bb38fee0f825d8c4010bf52ebe17182e1067a0c148134bab81a203245d2c2cd01cd2e8622b8424973f115c4014b9b99b633641de4b499062081c81d845b053e2d241344b99a16609aa5cbc19f01362e3e3a590be971b0c041714b8b8986129c2504b878b8a16da5c2c535094916262c481d6955709bc5554b83889e0f925c0c2d1050d2de6227866496e701ec0cc4b7183aa0342164c36505920ef25b5c5cf07f52d9e36f86d70ab22cda5b0d0b304d12d7e17e8a9c96bb09e45734b5b85aa19ea5acc305042d2d5e433870896970cc412f409984f2026256fcadf0fe52d2621286170c9d2d1e2d883fa96831ccc41b4b3d806e00c47204ad188362b4259dd04303e12ce636f86d506c61bfa59bc3690dfd217e22c885e966b1e5481d826a90bf217c1f04b338b76103c1ea4b2d8972128a592c507163f130c2524b0d8a4214ac2d74aff801e0fb257bc6690bc52bae03c87b895d300740394ae1806e2b1256fc73304d12b6e00e841107ad2b562e4840f07f529d611a8a7495a70a7c1344ad1803a4472562c5c915892b3e008872e959b141c2144acb852e0862564d02504d12b1620783fc958341441344abf8b7616da55dc15f003201d255cc401094e0f5a558c0130e5d2abe14b8268955b10141f14aa98046170c1378aa9155708cc1044aa98882185c1ea84010bc52a9622c905d08492a8e0a4800f024b04943b483ec95431fcc2124a9f801e1cc254ec34505c52a6e2e189bc8acf159c1b781b0952f0e2c0ec4a95801e1cba543c0d501312a1613a8a79847e29d600881f094df0c148d04a41a17e000481d8791147f09ac0fa881f867a207a51ec36d0dfd28e6118822f051a08cc850826894330a34333865e942f035400690bf0e960262509c3130461284640b886e940f170c1ec49fd8b86008c1ec49f984f2110c31049f3889e10924f5c34b05c526f6011820c926f01ec823485f884a2166200844107a9215e390884fa07a0f8a423c411005601c2419c443084920a633285070ed5207e17382e2899311641f242f38bfe2042162c2c505e5122e1b284c883c31c44245405b83c2016a40ed15b126d206602f90a4901b01fc4de42bb8e2a0aea259c01d096507ee00e81fa891f1c4424747e78e262b023e9c71922e91ace38986b28d631c4c35841a983be06a2383c70f0e0d1c2638787088e071c3c38147058e1e1c12376c7110dd919c638a867082bb07840ae415983c205620abc1e102ad056e0f0815a8ddf1c4437746f38e221bca378c7110de119b638a866c8f871f4c3e147878fa61e1a3e2c8190fcd1cc63e287308e8f1f143a3477d901a1df23a6c80d0e991d1640687448fc7213c3f1480990be20223bdc8330ef51d9641987649037211c414474b908e1d2a40ac859103d1d0e42c87429027215c40e459b9036166a408c8150b35203e409859a8f9f20442cd471d901e166a1cfc7cf073d000638e80008e631cc400047218e4200024edc71b00be196a0e4c1dd0391037e0f180de839707740e549c98b02452a285c7170a1515ee0f5857a80b307a402c47c980461f224d0c715237925fe01a91809283017c4bf490f80be2d22470c1e722ed062e0f2818a91b31f3486440e783d6039a070c1eb01c103960f580e481c707ac07141ad83ce06b20ecc1e503b107560f281d48cfb1c6c33e467b8e3619ea33cc71b0cf119de38d867690d31c54806416b83d205aa0b2c1e902c9059e0f48166907b181c84e46ff8e2e1bfa35cc7190d71075e0f281d68dfb1c5c37e46fb8e2e1bea37cc7170df104ce0f481329003017c41e47e5804e27e23d4c84f0f511f7637086dc8fa30e7c2cd91370fa11f1e3e3839e8faf0e7c3e987d08f4b173c239803107fd0ade0e6919885630ac41d182b68eaf16e43ab8d588f3b06d451b475385ba043a3a8d03d0f251ca602f87190d39120e38c80631802176c5e443f1a0b210a21f6c729000107be11b81ee879b1c6402f869d0d3e16ac2d0903487871a146b443bb8d0e36d2131c71704c504be1b8812e87271a046c6422580be16da0fec7170f49041602f87190d3e1a74061c30509861d7a03cc80d0ea5018600c909280bf0e4c03c83b9076a0ebc02f85cb044a088c00482e103fa030c130405f872601e41dc83b500be1724470405f8b9a0414030809d00f216d42d0847f00be1fb446c89a1137a244c17283050ea1017e03085cd0262168404e847f074e0ee415a8105072601e42da83b5077626f41e185d900be1ffa1ddc0610b9a04c42d0809d08fe1c5c1d383b9056a2d4c5aa85b50b621c6c1d783bb069a2cbc1e686c10c722ba44ae8da8879b0ebc1d380610b9a04c41dd834d05c60e4c0fb8482877704142da87170dae1b548c489a107e10e4e2ea85d307260414030809d00f216d42d083cd08fe0eec4de83c38b42018404e847f07720e9c15681310fda2d5438b8b530b8e0f0c69e43bb80c20f34098809d07720e9c15683ed13420eea3a8c0610262236410c879d10b21ecc3a88d6508be36c23a8c7510f5e0cfc22f8cf08ea304c413643ed80c20f3409881050b6a1c5c3f683ed0dae1b548c483f1867a)) (q (ReplayFast.packedGroup 6 0x2f96189813c97c71b5436b8507067a42c256ec4010e321c5c2ca85df0bb62b725f0c02300112f7e00690b297a70bc40f94bcd8fb20f82486cd99063a2432036c06d00be16fc2db406d80da0ee41d3860316d3292c1574b558b4e168424f8538968b42bc4124b2f8dae1b541a5853a9627180c2db4adf95be1092579c05f0e360ee41d382af055a11b432d4abd836a02b2509d03b0f7927fe1dc83a7006200dc15a497d949634e24b6c237042d259e01583fc80af00ac02b490d8d0635fa47dc31d0a7520f6341831d1b1d1ffe18e88d48f7f41c421347b5a09e1ee23d3c441094e27f20c4cb690e361c640c4474796d21c642d0847d09062d42036c06d0b7e017c2db8605063a1d1c6da86851b191d1e34086831b1d1d163228b648de70dc413546ed8b4e0ee41da87c915e602e214ec03704ad04be06a88b880db017c03685b90b6e04bc379917e84c71c9410b412f80da16e438d805f0e3217dc200883d0de6168423b871707720ebc131812f0c820a04100829108820a74335c45721e10a761398d12825f01b42dc871b00be1c642fb883d0836098c2fc823308021bcc2d084770cd60a743768299025d1cfe0068730825f1c6c38b8c47001a0f843ea87d90e8240ec1038051084a10a4220808d0a0e18dc1358605025e352a376c29d0de601b42dc871b00be1c642fb84010bf208cc131883d083619ac2d08477103222d45a28d4a853b1bcc03685b90e36017c38c85f7080217e41198263107a106c33585a108ee0e545a2829c8cd71c6c38b87cd08ae34c4625800d042a1e8c3cf874520e240ec028826904da09bc0468639084e18141b8919a8a37116c22b8c7e89070a7c14c8c7a853b0e5445a8d648443088434f426380da20f41dc83af04c60a0414e43078e8e1f7a15dc91504d10a7641e806d04c6345c37985a108ee09cc148c71b0f69098e38c871b00be16e42fc82330c82095469a8c4f053208543d1800d0e5d01b602f85bf00da16da07fc02305ba0832036c83d00da1814083406d8de60a446ca85a1107a11dc02f806d19221fb424180ff168604c44be40ff8de620f43f685a108ee1c5c1dc83af17c236c445a8131048a3494140827316221af4589406d81fe001437982911b2a35742df85a1107a11dc38c87170e1a169c1d7809d00f64594681829d00760c1c28d823300d601b415d87a701e6244c6d887bf0f5e14fc13189e3176e2ee44ad88f508aa11442a9819f09e22f3228dc05f0e361c642d385a11686351407989130f7e1ebc29f88fb17690aee38d871707720ebc14082bb08820802183c5bf107a1bcc02f839d08820c1c6a28b43048a08cc15d43078e361c642d385a101e6244c3df87af0a7e2ed45db85db17450aee38d871707720ebc6928281002a09cc0f886390f32181483882ba853b1bcc148807b000e36546ae85a1107a11dc02f85ab07720ed41d3841d18be039c20280cf03aa0a74509825e85771efc213429d9b2a017c38d822d1a8a2f4c0798913157a1ebc18340ff8de60a446ca8d5d0b4220f423b86110e3616ac14e851b004a2f5c017841d18be1cb46a28bd30bba03fc2028295157a114438582bb0bfe21b228dc6f31b2a168441e847719221fb4241802902621ffc28d897c890732446ca8d5d0b560ee420e8c5f01ca101406a88f8853b1bcc1488d950b4220f423b85ab07720ed414e8c910fda002400e8023083a09842ee429d8de6168441e847701960ee480b80e6852320f437985a108ee16ac241873f083a0074148845b0f9a115c63f8025001220f437985a70b420ebc1d3807b19e22d148cd853f069a145c19f8b30852316fc02f910f0cd60a6437985a1107a11dc46c85ab09061cfc20e805f0e320a445a184031a961af44b64291853e0a4414e86f30b4220f423b88d9007601ac03686ed0d7a1c6438685a7075e018c600890d12ce078c24980df064e13c43ac873b0ede0e7c0ae835b01d206c44ff46ed853200ec1dc83af17c6352c3238245050234b41398b128cd716ac37985a1107a11dc241873f083a0074308871b0e321c5c3868b55169e2d4c5a88bdf12fa19ac28d806b00da237c4a681e3064e2d145f28be7165e0d4c1ba87d710ca1a1c3764be7875e0e9c19e834d04da45bc3dc89c520e2022c2124be58e2e2d4c5aa83af074e1b0435f8b2f169a0d340c88008968b16fc5a24bdf8de6168441e84770b7e2f92241c5bf107a1bcc2d0847708022f7c22b84830ffe2f9645a8b451b39120e37984831496100a241c6f30b4220f423b88d917be115c2008b3f080a120c3238be10d7a2f8e38d83b9075e319c14c8d4b048a0a046968273161d2f862df805f221d2f7e20085bf0de6168441e84771aaa2f7c3ff8a4b07292f7e38d87170f9a2da42ed806316ca2d1435e8d64968b1c6c38b86050c6e18e4220826f168a09a25b4c7cd0e361c645b1864516d12d1638b87b920e2109c28386d495e319145a246c38d861b2402a47b597ba1ed45784bdd8f9a1c6c587864716252d0e014822c967f1cb43e685dc8e7f1c6c39f87cd167e19145a14bd9a07a42241ef4bd7805e256241ec5bf10792f562e085b697a7317c6ca823d1a891c063808c57046e311a380c235047e34f2379c05f0e36180c32e46a98c0e10ea336c2c709260d6c2a981df10c6210c37886f30cda19c43548701073d2f3e16680e2979b) (q (ReplayFast.packedGroup 6 0x1c6c38b874516a507f639481fd07261a140fe476780c6184c02a41fd8e2e16cc0fe86d50ecd07f60fe87678e5223520fec71900be1a7c182869d0986141c39485b30e2e16ac2d083a70dae25840fe833d11c6138c0ea8a4b15e633b4667876718f6119c03e803101a11d9e0da817d0ece049a471c05f0e320c5c34f41fd8b6607f2394c06d0e5216cc4c088e31b511ebe012917a8e531ebc39486690b66260450986690d0216ec6cc47298e5216cc4c083af074e20fc1a68a6108562b940d787290b6626043d7831d089e017c38c8d650d3a292c2618d4b053223a2572c06d0e361c5c1dc83af177a2ea430c8afb0b860a0a530c31d094616cc3d786430e52168423f807d079610f241fc5b30a6620fc5304a138b763672403c07901591f863348adc8f5f0ee41d7806d050e16cc4c083a7142629841a6805f0e361c5c3d78a4b15e619746d087e1100d298603f85330879284e394842b107f0f2c251480d95d602b23d7c05f0e36292c579865d0f5d1cd635f8a608e5316cc4c083af074e20341a687290b420e9c2d9880d03aa276c4c0806d07720ed41d785c30516198c171830300421cd4004807d0566038c41f47358e520e9c1d783b9076a169c2d9880d22ca170c4c089db00da0a2c33182e30606008425d8111222616840ea80290e6a0094579883f907e0a443d7483f94520a4457288c3013e3242403cafb15fa184c57a472989b61ca23f8c06d0e361c6438b83b9075e0a0c6898275163a1c363438b1a8dcf01b41dc83af050e09e440246a787720ebc036828708b61f8446380a315cd178618e8d8687bf116487841898d4e201c3f883df031201b402f871b0b4e1134386844f107e1b9c22182790c12178456f483f8886284a39cc28d17c51c36036805f0e36196c304870d0d021e12386c3b9075e01b414387190e1a09e43438b088e1b0ee41d7806d050e1c5c13c8b0a8dcf0ee41d7806d050e1c5c6b2827908861b8c58546a7900e1fc41ef818900da169c2d08477089a1a9c22187388d4f2d541dc83af00da0a1c38c87170e1a20fc6188a1304f2080c228845516162c2437186e70d4e2844381473980da1c6c38c87170e7241b2509c05f0e32284a5aac71b0e3219a422b8c0717f5201e1ef87f1031201b438d85a70b4235845aa880708ee36b43348457089a2f6a5aac3df08861fc2403cd6100be1c64403844f142710945ec87ea900f017c38d86610cb60a343048db5035e1b0c40347f1831201b46d286ed00da356402f87190d3e0c141f187df215e1a046d48a4b0b6e3504304919d04311bb602f871921111786146865c87bf0f7c2278d4f0312178402f87190d3a130c1f145e180be1c6c38c87df215e1a7c1828a4b1a6a086414682990cc235ca1efcd4f00da35bc0c485d900be1c6c38c85ab0b42178423b8d730cd22f1420e869d09860f7c3ea87d9102620c457b913f04660a3414c8b431a69186e81e83de8bc3353c2d085e108f225044ed828d0c120f846bd8a130fb1178608386090d5634d41e6d189165d0626376861b0bc2017c38c87170b420ee41d383cd0b6e182423b8a4b0d3a301415786d903121fc21e6c61b07992cbe38b85a70b422cba376cbf70c371bb430d87fe92b300dc1fe461b8ec20c7484f85e10c360c7452586690e361c641dc83a7055e2d8c14c8d390d06351a3b0c05f21cd1d1e0988c908c37292c2f0840100da350407985d90e320ee41d38ac7055e36848ce861b0ec241343a3807b12b12b1e02f871b0c122b1c32d461b80da1c6c38c83b9074e0abc8ce8b628bc3292c2f0861b0dda1ffc28387170db2192c18e834b01e633b42898d388c97192c69a4ac780be1c6c1dc83a708e61824156865c958701b41dc83b5075e0e9c6d482751a55198e13c86628de700841ea45e197e22b0c2d08bf70e2e186c28386d50c1211dc2f085db08021764036871b0b4e35dc6b08dad08ae2b1c22686f295872fdc2d087170c36141c36a860908ee176c5618d4f1812301c38d871708422ffa561c5a117ee1c5c30d85070daa182423b85e10bb610042ec806d0b4e1014561844d16a92b0e036871b0e2e0ee41d78c09158610845fe8ac70d2618645bb91bb161d2b0e38d86f31585302603685a70899301e38d871720ed2fde376840100da169c6b2840518ce00748154b5588022c8c627461b8bb61bb4200805f0e361c6438b869d0c362fdc5aa83bb182d186e02f87190d3a186c2ed871b0e2e0f345258c050db2305c1a5868701e6351a602c401093e2fda601c01b1081186e30d8c01863a40ba5ffc68717d5186e2008bf700be1c6434e84c3063a176c5ff8401094e300401083d50882109c3f487ef104e423c30d8687093a3632600c31d0b56169c2604bff80da2fc45f9c31d20ea360a5f8c06d0b4e35642268bf08ddb1bb403186bd17e52fe601883fa97ef01b42d3844d07a12fce37685d90802165438b871b17e606bc5de4bf38e32017c34f806d07720ed41d78a4b05ba096412f801b050e083256ec6bd00c51bb603686ed15ba238a5f8c40100da101462d8b23803a0f5256ec5db0c2a01b438c83b9075e1af41438b228ddb176c20086ed15b92fb603688e28ddb1c6438b86bb0bb2017c37686c318362d5434e46f396da0f5232cc6f30e3609a432c842896db0ee41da8b6c83f700ac0fd4be38e2e2f8a5f3c2370429) (ReplayFast.packedGroup 6 0x2d4a10ec055031207f402f871b0e32113c33085430bf217dc1198401043a34c41ca90d2843b115c2ca416980da1c6c6c88d5902d2113c330844482d3015438d805f0e3217dc200806d1a8220641f0919d0fb21974304903b040e19646d4413b95be184c5a740e58006015403685a101ca177409d8037031211e40b482090c8208746458d9112821fb46ca829f12b905a602a813b006e0624072805f0e361c6431e82210bf104ee376813b0bba039402a805f0e361c640b481890c961e2431e416987720e9c156871b006a00ac14e864b07de07e433083f3224a05a21f7c72d07de1b920fcc4830e8d04ee1dc800300aa0ed410481f900aa000c10485dd07720e9c15681fd00da06244a0813b04aa322c6c88d5508062bbc552413b80be1c6434e85dd007204ec40045dd81ca000c003805500be1c6c38c802f006200b401281890c960824106823317ae1bb42fb84010d3e0c0418285dc8c97015402f871b0e320ee41da863d04ae17e2113c4c32319039611380250062015438d805f0e32001c00180e504122f5c2fb8401005a00bc119820d0d3e1a741808305098617762ee806719a6312c5518cac8bbb0ee41da83af074e333c6238aa3221916566a283c38dda019c1828800844f015400180e504120ee41da8227006e07e6015810104bd039602a805f0e361c6407281f9044e31dc01b918500560a746878c430bf20a5c68e823d151507e602a805f0e361c641dc83b5005e00c4012818904ae17e468e40e580aa017c38d87190e2e0ee41da80e5005e00c4012818904ae17e43808a9303f22a42072c05500be1c6c38c85a107720e9c1138037006a4614015829d03b203942fc8701143622dc545809f18f630dc192ca750022410a113c05f0e320ee41d3832512820ab4113869e864b168423c81fd00da0ee41d380b7056632443f6880483fb015460081fd031235b439e8c4f0c82345c008871b00be1c642fc823300da35bc13a8b3a858301543b041fd864a0ee41d382af05822b1c0fe42c1864a0a3469a805500be1c6c38c82c0864b34d402a805f0e361c641928c011a9e06246b682990bf217dc6b982330802198422783e10fbe42bc10b83050d3d0c9669a805500be1c6c38c8c010583353c0c48d6d0bf217dc1198401042a1e8c86283e309861baa0fec2c10bb9041e5dc816f141d015619281fd0e2e16cc08386d71af6015418e83c280ab07f419285b30e36017c02a865d051a196c22785a108f2353c35581051a69041e19285b300aa07f4083859519061aac3254595864a07f42d9805f0e36015432d85a1013a300423c410783fa0c9408344ed84ea2902244c517067e42c2192c5b300be1c6c02a865b089e19741468be30649101e38d87170eb90c9603683250f0a1a042218da4864b01b42e181fd0b4e113424484070649122603683af07720a2c38b86631615101e0fe806d0b4e113435e8202879f209c3f443258b661c6c02f80550cba0a3432d844f00da36a4148c27915bd02de2d083b9074e11f4159829080ab16ec2e1873700a9018e00b8bd280ab22d402a88d50cd20f3c2dd890c80ab018c02a83cf07b6017c38d87190e2e30845fe8ad9064a1a741f38bd10b2a13b43588851016e101c3868bea880f1224203470d83fa30221e2c64715bd0b063428d7a80c70f3c0fe8c010582018c02a88b50b8616cc38b83c51a521af46da86d50dae141c19e82750f6a09aa1e2c8b5079e1b8c471883c858316ec1e788b511aa19a44864055879e22d446a805f089e1c3422d85bb00aa0b04334875719160f045fc42c18e1a113c1e788b50b86017c1e2803107f60f04036871b0582198c2218b06878b01542dd88d50e1a116c22783cf0b861c6c38c8c77191632543ad83c508221f8461b405591aa1c343e6844f079e22d402f871b0e2e0154394864513fe0fec1e0844317d51f8611f88e515ad1d6e02f83fb13fe2cfa3abc64510b91c360fe8c01079d177618e8d68879f1c5c2d983cf0dae0cf446a85dd0f9a01b40fe88b50b861d6c13a82670daa141c3dc90710fc20ebc1dc82830eae1c6c38c85bb0a8635dc334870c8fc30ebc1dc806d050607f43ad82750eae115c21386130fe235823adcd1708ae344a2eec5c3075e0ee4036828303fa168423b88b511aa1c6c38b85dd16222ff433485bb0c7917762e183af077201b414181fd0b4211dc45a88d50fc218643ad83c10b76177431e47e18e2e16cc1e786d7067a1b5428385c3075e0ee4036828303fa168423b88b511aa1c6c5ee8b0f0cd216ec42643cf8b860ebc1dc806d050607f42d08477116a23541d383cf1a2e09d45b482908eaf1c6c38b87e0879f170c1d783b900da0a0c45a88d50e361c5c1e784572336344c13a87570fc301543228b1c8eaf07f445a88d50eae1f842a143cf8b860ebc1dc806d050607f42d08477116a23544b08bdd11b22b0c30c86e30eb60f3c1e083cb0bba2e4a4b0c5c3075e0ee4036828303fa168423b88b50e361c5c4b08ac316222c3c3098ade92c31b0c0d790b0916b01b40fe88d50b6616841dc83a71ade258423b844514262f8c6d48b691169284e036805f051a0a7c8ce8c8d005e08b24c0c037045d25860368bf291c716cc0fe831d165d23562d98dad0d061a046c38db1149646246a2429d87720ed4015829c8c7b01b431e8d908e8b185456e472980aa)))) (q (q (ReplayFast.packedGroup 6 0x155c2ae84a2844b12e4101c11502220ccc88041fd8c0a444202ac055059107e602a8b0c835f015428a416980aa0bb209dc055091504c602a8a6280d701542d7405f877a0156035805f0c1a01541124123820e2a02082cb7d12ae03bc4e9406d82e227a202fc06d0e32017c34f8305035e1a14340806b00aa292c2db90b50c162fb46c68d471b5a0c7414c8d61043204143cf844f20761ca43a2826680db048c6ce806d1b5201ac02a805f0e361c6438b8a4b0b6e352c85a860b1b6219a414c8b6507762d8a091c05500be1c6c38c85f90bee08cc20087ff1aca292c34e869f053a352a080c5e31556187a05bc467087d01ae0fc8c0900da0ee41d78287026205a413c81690e362c1c09d80b700d607f4160890f0202338205bc16900da1c6c38c871707720ebc05b81230406308430b82871641080e0b48123016e01b438d871907720ebc3098619050e2c6a0c4c57d0702459a091c5a700da11340fe8169027602dc38d871917d21c5c5f7861503f201543b081010ff60e4a080c645078903963b48122816f0464035806d0b56169c1dc83b5016e04040108ab7003a008c0728167089a039c09886630e36251c4638b0707322a3a0c2c57d07021f42072c10116d902de05b80e481e7265c08d8924818327dc534816f174d02de0c48203030a0304079807b156a0154098876107720ebc036828702d216841d3847d05660a0c6488279016d0a0e03685a7089a05a40fe86a70dcd04c6141816881e7169c03587170b4203cc47d86d881e70b0407983b900aa017c1d385b70da62da41dc83af00da0a1c0b485a7089a04c419e806b03fa0bd4289831d12f90bd603685a7089a05a40fe8d0305ea09e417b9104854709e488240c18546030403681fd0f0a169c2d0853f1a1611340b483b9075e0e9c143834d026209e41ca817515e90e564c28a2d02e628a2154c49f0a7506161d782a901ca23840c243938bc201aa0c2c7170b4e0ebc36c818522c90bde38d87cd15e10aa62d383af22ca080c07282a382d203040fe806d0b4e0ee41d7807b050e11340718785193209e451588c7044f028404f8ade843b184c4dc420383f204642d083a703b2075403d80e50042008c1da83af060627aa0fcc0c10ffe01aa0c4c06d0b4e05a4226813a81cb0394004416980da2fcc035413b8ece080a098c71b0e2e04c45828b190c262c5a098c26f0e361c5c818840681bb008c10440c180d60c74342839280d7015402f871b0e320624060820f01ba3554035828d0806198422781310fd640f410e41318e3601ac14680c1041e01540c480dd0806198422781fd05ee1092035c0c1026201540c480dd00d61ef46ce413180be414a06ec13b02d201ac060820f03fa015402f871b0e32169c2d083b9074e17e42fb813104661004489853f01ba0a3415781f9042a1e8c862822707c5088619f826c83f301b438b8d591aca33c419f8517177209b447987b90c261efa06ec06b0e36017c03680dd089e19843078abe81bb0374060806b027605a409880550e36017c38c85f70802244c2fc82331aca0f843ef90af20aa085a06ec1fd018201ac09d81690262015438d805f0e3217dc20085a70b4214fc0fc87d912261c5c110833f01b908861f08cf083f307f4035813b02d204c40368207084a1e04214413b8182083c0fe871b0b420ee41d38479055a198409d416987720304107805500be1c6c38c83b502d207e402a81890e3618f4110844f0cc2150a110c055031201ac6ce81fd035e0bdc88241f9851a01ac02a818903fa07e431e8d9d05ee09a43dc86c30f7d07e61dc80c1041e015402f871b0e320ed40b4c5f9072a17da035c0c100d618241e6406b83f20a8c06080f300f6083c02a818901ca16841dc83a708ee0abc065806b0c7a05a2035c05500be1c6c38c83b9076a17e42fb806b04ad07e606081fd0b4211e4154813b84420f0c10783b9074e0ab402a806d0e361c5c0fc8819169e2d4c6ac861502750f0e0fe851b0fda3242110c0c1041e0ee41d382ad0b4211e402a818903fa01b46c885430806257411042a3818203cc098c07b01ca2f82060c1fd00be1c6c2d08131089e11dc06086090e721972060ca4b00aa1c6c02f871907d217dc2fc85a1026211e407281fd00da0ee41d783c30546008c0048287017e030403d874887d301540c48a4b1a790bde0368d910507110c0fe413180aa062409882831a7908866ca806d1b220ee41d38c8b05660a7c11042a98c12276a141c2a905ee01b402a81891b221c6c38b85a707720ebc1f4828316222c3c309844d16050aa602a81891aaa07f438d854308b219841548c8a87d3015403683b9075e008c1f4828710810fa6011805500da16ac2d3841d20550bde036805503120bda098c06d14960fa452581fd00da35042218a4b1a621c6438d805f00aa07f41e185f70046100409883ef051a19843358d4487df07f4072826915be1ee422b90711a8a109c4ed86091a96145c8bd8cec826334c41d383b9055a31ec4a0845902622b7a1e1c0550e36017c38c85f70bf20ee41da83958836095a1b8c01114710a76261830500cd087684483e481cb0ee41d7806d050e03920b4c21d03fa01540c4816900be1c6c38c87170b4211dc1108403072a17e42fb823308020f0c1f087d92076081c1358429067a141c1b886d91a95088638d87170276) (ReplayFast.packedGroup 6 0x79c4f181eb11ea16b40ed839f0e0a0c745d147058a1a13bc4ff459783d623d416182c71566259c5da42c9817607ac0f281db03ce25f4382816f06a222cc164858d0b2e13bc2788a6514fe0e440e2874910aa1f5c16182c71446281c53e48558b5a0794191831d14451d264388706872307940f38a0c85930794382816f03ce0b2451181c512fa0c8c0f581e502de22cc1a881db0e1e0dd40cf874885930794382816f03d622cc4be80bb03b6079c1d685a910aa0b241c8831b064e293c53f896714fa124c0e2869914f615d4383886f102e1bfc4d142c983ca079c1648a0d86ea07122bcc3ad0b521bfa164c70502de21540f581e5116602ec0ed81e7075a16a41db8a0d057e0ae41638395147629f4164867b140e190c32a8a6514da071436f84910af21bf438489a314212836382816f10aa07ac0f288b306a225f42d681db0f961dbc4ff8a65141a0c7453f4a0d8e0a05bc0f2897d03d622cc0ed885506a21f2c3b789ff14ca281c53e87d710ca0eb42d486ff0e0a0d440b780bb03ca079c1d683b713462a0424786ef0d26185452491bb0729281e1db85f30cfd27fe02389db833e057242ac1e50e2a1c4c53e896714fd212630685b68e0b079c1d685a90e0a1bfc5074749808a0b0c3a4815c8e0b07940f3899906e625f4370835313b6283419384f10db21c440f381eb114202ec0f281db13fe1764358884910aa1ddc3eb82bf058e26dc5058b5b0c861c124ffc0bb1b4e1c440f381eb114207940ed83b70cfe366c5058669058e1f5c43887058e0a07124edc6e112fa16b41d986d90d7202ec6d381e703d622844ed8a0b0c2a26dc4f48c65008e01144f885f5134d27a620d81eb075a0edc0f4807704aa0a2a4edc1e703d622840f489670bde269c4e9c077008a31924dcc1e503ce29740b889e680db07940f3806c926707940f381e9124205c44994159833e05624d7ca0d02de29fa4d1c16f0aa62a024bec1e503ce07a449d816f124d259e1db85f10cfd02ee0f281e7038a16a41d686bb0dfa25844ae80ba92c307940f386cd0d82048a4aec1e503ce1afc036c06d14bd17b667982df888633f2152c31505c20c5430482df0ba21a7c877833512ba0cc436a83490bda15fc19a84f70ba208bc1158003006e00cc15285b709c6017c24f86b9078a16f4181495d8ba2182418a90ef06620d2416f869f09ee1ae42f6822b054a07f402f85a9166d17b62e883150d3e43bc27b86b90c1217b42db4331862a0b9216fc34506620da416f495786860b8a4a0c6831bd9244e13981f0921f0ccc08484ff02d524360009083012923ee14f864e91e70cd435c48e5a32206bc5b548e3a13609aa470c6050dbd2036406826c86c71bec1b182fd05c5236600e83d291ab155c22648c58b8612ec5ca48b58822259a44bc005231d2176171832905c921463068b38886b10cc21584350c790ed620683d684cf099c25283b50945213625a911c9083182c21f483d8692206618882e4900f09cc84281f50eca1e5a402c2f70b0210f2400c5c7157d1ffe01880c88ff7172420785bb0bf51fc613d84608fdb1a146b147e18d06324a3e6c1eb03ca0edc1d280cd019200bc15747bf83ca07a40198be48f7b07ac0f4801d00dd1e260f581e50f0b00c423380c88f0310040384767992e1a0464947619a121a04682475d8dc634123add0bb03e11d5e6bc86811ae91d3e1d983b704c200a412c47498ede1f2a3a3c57d070207223a2c7770e0d1cf61ad86ee8e73175411747378e861c82396c2dd02790cc61a286d685530cc4194822e817b0c0405e40cf8aaa15fc15440cd819a001c067472980f6073415b81b18326156c0d8471b882a00ac1fd47199162046c441471785c20a261ae82e4850b0a141d582888e1b16e45c3470188b2200a376c3b107520ca410582050b820a1a375c2c70926143a373c32b0596086c12f438b804e05120ebc38b05ca43fc1c381d709aa1b9a1c5c38b0272075c373c58309491b9627d84f307f91b0e352869f099e1ae213fc27f04fa017a35ec3690a151aae03e846708751aa62ea85b68d4f182c236843a8cc7052407b465b900e20d232cc50109fa1f22329c65b0c971994167867e8c8b15fc03584f509e61f22320c1690b0a1f24279806a8c7b008c2e18a07087a2f0c27d85810c73155403541af8afe06ba30cc6690c3d15962b281b08ac315840d842518036094410546178aba01aa2fcc20906ca082a2f0c4e10285177612385cb0412000c11745af806e0ffa2d5cc03048a16c411745a78d3e1a9427b86b88b43175c5e045958292014a2a1c5810b0a129228dc5310949145616d80e2835f13d40d7450588b610a225cc32f0d71122e223840d00d504e61c581390b0e0762241c45b08521d3c0564445889e034c065440785a20d7c02f4403999630f41f7c1eb03d200a41f743f399d6067c65343ef8036091403743e9803e079c0f49106879b008408843c583ce07a408843c385ba064a1dec6390c760da42b186fa87771954167867c877300642df84bb172a0f5c25084a3083215fc0d743b589e60ebe2c2806a874f14c421e439980fa183421e439389b6128218ec33922310bde22486a885eb0bd4045809311890bd64d7808d112d0bb611e85e5168a085a164c6230ca619ea0c5c58703150b0628286b8853b24fc55380ef13450a0e29884a284cf)) (q (ReplayFast.packedGroup 6 0x20c638809f16c103660dc857106e6107c0f281e7032e02ec67e80d918e207243c58809020e1c7c0a9c07d03d6079414680cd018e11b40178d01053233aa083c5470d8e147206cc0bb03ca079c0cb81b919fa027c13487b1104e188436380d90c1a342206cc1e503ce065c3ee8d0881af02ec0f281e7032e06e467e8c2b03b60eb41db81e9050e26c44a38b0515ea020c2a4857106e60d440838cf302a61aec1cc851d18e2202c40480d701b21e1c3eb87cf02aa06a20a9c3ad0b521bf468486c71615041e61581db044e07243c5878f0306438c0c081a90572121c083871d04d2054c3d880df104e0b1c30f42b9a0fe10920dcc5a9075a1bfc15c81b903ca079c0cb80bb19fa1b743068279073e184c0f283ad0b520edc22682871455108622d829f15bd0e7e0f283ad076e0a1c517437f86fe1b1c3608a8286ff1cd452c42b983ca079c0cb80bb1a1233f43ae81e503ce065c05d8d090b520eb437e837e820f0a340f581e5089e041a0dcc0bb03ca079c0cb83ad0b5206e437e8d0905720dfe5408a5f0d9a2a2215cc1e5037202ec0f381971a121d7467e41b9837202ec0f281e7032e1b7c36c860d0dc233cc67e85ed084a433c3f441b9817607940f381970b520edc0df86df0cf618340dc8a7c820f033408341b999e610842268a6a834f00c40634107814631c205dc2b903ce041c0d3817503d607940b9888d0372266c249871503d2246405d83ad0b521bfc4cf8547038a1b641ba8da70c26264416484eb09de26541df898e8593076c8b342b9820e0a2e0f381e50b2d06e608381e503ce165c08381a702ea05cc14581b903ca079c1db867f0af2267c1a985470e2217640f5888d03d2246405d81db102e166c40788630f5a1dd43f186ef0572263c023840a85730a2c0f281e7076e19fc2bc899f0bb207ac44681e912320ecc1d682c9140e26744c183270d2601141618485131205740f680e906050a2e0f281e903ce246427784f1131e0b244ce41b9834e0794083817502e6079c1db867b0af2267c1a987110c8607ac44681e9123202ec0ed858f090e12444c9898f0caa0b240e28987133a0dd415c832716ad069e08380bb03d607940ed81e7075a16a41db8933034e263445481b9051626e4193839f0b1e124c2438a5b14aa19ec32a86ff0c860714519806d06fe0ae41ad8b56873f041c499828b137213c419381b903ca079c0d3898d0a9207ac45481db038a15bc2cd87750a1e27fc1cf8a51008a281c50f450f820e24cc14589b909e2076c0f281e7034e26342a481b9038a15bc40b885310de0c9c05d86b10a1e190c381450f83ca07ac0d388a9020e24cc0f3898d051626e427881b90a92076c0e2856f14b6205c05d83ad0b521bfc0f281e7038a01b436c866d0cd236ba1cfc77513b50a2e0dc81e5034e041c0f3839f0a1e0a2c2cbc56f038906e60f281a7075a16a438881b88a1f07940d38107126613ac2778a5714a207940f588a903ce263404583bf14a50b261db82c8873f07940f588a9076e124c2488a5b14a20b262f7867e8517041c0f281e7034e26342a481eb115224cc0ed83b7102e166c43187ad0eea0a2c52d867f12ce17bc50f8a51064627fa145c10703ca079c0d3898d0a9207ac4548933017616b41d983ad0b52199c16382c90dfe1ae403685d90b8e123c309861514a60e541cf8a570516290c18f89ff077e2942145c3ad076e0a2c2de81f7077e17ea1cfc1e503d622a41d683b70d2e290c14581ed03ee287c022832304850b260f281e7131a0eb42d4873d03731bfc52f41a7875a16a437f82c903d6079c0838171112a06e44f28493058e07940e2870f034e15c449980bb03b601b436c85471b4e36bc30a8669135a366c1cf89b9064e13c43e888170dd2214c359439f83d6079c44a89e918ca011c02289dd0bea2692164c1eb03ce041c0b888950372279424982c703ca071438781a70ae224cc05d85ad0766076c1d685a90c861c24436886f0bfe143c2ec81bf0dfa01b42a3881709e21ae44dc41bf8c121b7a0dcc1e503ce071438781a703d6041c0b888950ae224cc05d83b703d219ec33f86430bb215e4384806d0db221ac43788710a8e369c89781b91372259c2f789d3134906e60f581e7112a076c19384f10d66205c37484870fae278415c86551381069e0f381e51445041e0f281e70592296451181e70592278c0f28a59076e069c5da867b0af2041c1ad85530c8607a44ad8597176e13c4193870503d623d405d81db038a15f4384886f10e2205c3eb848705722eb432a8b30834f07a4164895b0b2e2edc38281e713c607ac47a81e514b2076c1d685a900b6283a0acc1a70fa1016e16384f1064e0d6c02d81bf03720e7c286815880b70d6c2a98493058e13c419387d1036e067c02d45978e0a0b240f4895b03ce278c0f588f503ca296405d85ad03b60eb42d4859706462acc4b38bb5038a124c37f831d020e2e8c2a984ef03111c1616481e514b2079c1d685a90e22283a2cbc2c91452284c2cb81e912b6079c4f181eb11ea079452c80bb0b5a0ecc0ed83ad0b520edc1cf91490f961c1489587a91746283455980450dfe1ae408385d90bde154c2478243176a07b430a828b15f128361648a291426165c5064a2983ca29640f38a2387020712509c1e70592278c0f28a59075a16a41ad8a0f8dfe041a506c1e912b6) (q (ReplayFast.packedGroup 6 0x48e06b806903d607940f388a9131a048c246849314a6121c52d412381ae016c0f281e7038a036c2b7898d0a92030449984f10e2601a430881db075a16a440b8863091e13ac03640db875a16a435d86fb12b9030606b805b018205cc0f2817103d622a452e80690b5a0ecc0f386b90b8e0224045839514a618a455f40c180b6035c03486110b5a0ecc0f581e701b61ae40608123126622540ab81a5092612444f285ef13b906960f581e7112a269402282c3034a037a0abc1eb03ce22544d2804505860c8c0f2898d076616b435c85d90c22076c1d6809d036a027c05081bb138227840d489e50e2a26841498843108a14344788157048603a40f682eb060627320d4c5c70b4607ac1db83a503d217bc3398077056a11fc61e84e112b106960f581e7112a269402282c3076616b435c85d90eb21cec3f188430ce227942f789dd09de102a091c3b30b5a016c35c85d901ae01a40f581e503ce0eb40f48175111a2464091898306460b0c02281a5133617bc3398077131e317463084ef092206a43d68243048207b40de80df0eb21dbc0ae80e905e20c0c4c441bd841e07940f383b7074a027415082b5130d06a60f381eb03ca223424881e9123213bc2d1873b0f8a037c204809d07b6117c23f8992834b07940f380d700b605d40f5888d00d218444d088390eee071436681c88183035c02d80db076616b435c85d900d21844060831d035207ac0f38933112a27940d289dc83530ecc2d6805b0d72176406b80690c2207ac0f281e703d205d444689191336263c0d2c493134213bc02388430f8a102a091c05b0516035a06dc1e503ce26e40ba899c818316b41d981e701821f4c4f340c180b6035c2d683b303ca079c0ba87d31339016e06b85ad076607ac0f3805b13c6228406082c3058e269c1a080db0fa606a206dc06900b6030406b81e713c607ac45082c70682036c15f89b70c5a188c1cd81e5133207a449384f10246056c08d811d13b20694504412380b603041cf812303ce07ac45082bf136e01a406b89e3058e0d0431989f70a9e0e5c308876d22560dfc378416f836a06f41c7815a81b7079c0f580db1141056620e825f04c2175c5ea40c18a1e05bc0f3805b13c6035c0f2899906e607ac450812302b2162c2a7854b018228041a881c506360e4406f87450ea90e460f481e7124e07ac4508047077e27c218dc1e700b607944cc81eb1142027c4e3809d01ae07140ac83510b16278c09183530e220dcc0f4892700d216b41d981db076e0e9438388710fae0c8c18d8327134e27640d4821b0d72041c15a435183ce016c4f1833f01ad05660f3805b13c6048c0f280d702b20d421bfc1e503ce035c091805b02b2278a1a8c1e700b6278c1a981e513320dcc06b80690c221bc442d8777038a15f4383416f83ce016c4f181e513320dcc0f4892703d6228406b80690c2216b40ed85990b26123424980c1068218cc317812322e605bc37888650fae0c8c18d8327134e27640d485f1097105be06b81e503ce056636081c480b7035c02d835102de0e440ac416f83d6079406b805b02de22cc03487150e220d04540862f06fd0d460f581e501ae016c0b788b3058e0d0403481e7057e0e54319837e82b3079406b805b02de0d444be81db03ce0eb42d481590b1a13c427781a914ca21540e287d70e921aec37d896082b3079406b805b02de25f4034861103ce056418d8327149e06a40e2850f0246268c4b0848f10b61ddc38385750d3229ea287c069075a16a4275c8e10df50dfe0458a6882b3076c02d835109d61f5c43281eb03ca035c0b788b300d218440f381590b1602240458395018218d4091837f0de113ae0f581e501ae016c0b788b300d2079c246849301820d04243c63301120e52242c5c703f9069634d85b680b707ac47a805b01122be202dc1eb11ea01a402d82c70349016e243812303d623d4034805b034b2ed4319848480b7154c38881eb11ea07a44ad81e514b2035c03486110b5a0ecc0ed81e700b6124c0d486b9145217644d088450bfe0694559831d17460714277857d1021121e0f588f500d218d4242c08b174d0a4e163849305250e7e0f381eb1142278c06b8069057e0b1c4db863106810bce24982f313410d060f281e7141605bc53e41a5864606943eb42df8c0643da0d4c0d703522eda091c0d703ca079c09141c986ea1c1a0dcd085212e00020d4c1e503ce26ba0c0c0d703ca079c5c48a4d02e227520aac5c5157d035e03488e101ad054e0f581e514da242c04f8b4c820f180c38640d988da210206bc1e503ce065c3b040bb876e0e9415685d1056501a603480bb03ca079c0cb8cfd03d60eb42d483b7050e09e406b844d0bda231a06bc1e503ce065c05d8069076e0eb41438cfd04f207ac46188cf01ae1aec44783510a9206e42b88373083e147440587c30681035e0f583ad0b521bf468486c711a501a605d81e503ce065c0dc8cfd03d607a406b82df19e6041c002800700fa03646388c3f04f2027c050807104d2100403487b30e4633ba083c441075a16a421e860d0dfa342467e81eb03ce0eb41db8287011609e405a89b70d7e26ea06cc07d01aa31c206bc1e503ce065c05d8cfd04f216a406b844d075a0edc14381e503ce065c05d81b9020e036413589ad0f72020c397410783ce26dc041810702a62d82083c1e7136e) (ReplayFast.packedGroup 6 0x15aa30fd0d90c3d1d6613a82688d5f0a7c3574755853e09b2238c4dd08e20ffa3a4c53708791d161b686d68e7b0a8432d473b853e2d8232dc65b227d1cd63bd817c8827133c20983fc8e470e24156471f899e0ff238ec405029208f4029471b847a085238ac44306811c462c98efc8e1b163c7b6470988b2430a382c6831e591c0e3418f3e8dfb1a9425c869c8de308dc59d43f187e21402377c45920bd1bb62e185bf1ee11b9e2dd85bf200112c62588d8b1b1244b2370c5c30b7e3c02366c5bf1f191b0e13c809a8d8309e413546bf802e17c2359c01504e64102358c68f0c391ab62e18ed08ce3170c782466d846e1d6c5f3464b84e6405231ed097210918c613d90148b5f170c2d7462f8b863e1a054d0a90151081612f82048c5b117c15086ae8c531a04753462788be0a7c0da880c8c4b14dc21f451d80221472311c27511c5184e39787b9155d17c617890408bdf16cc2d886528bdb08cc03745e98d063d6a2eec22d04620cac13045db8b7e3dea2d7c5bb0b7e3e0a2d5c5bf1bd1166e2df8f8a873f0e7c30f4599892a12322cbc6831ed1164e3418f048b1f1a0c7ba458d8d063a6a2c5c513218515e63418ddc8aef1a0c76845758d0639ea2b8c6831f0d05c60b880728adf131c42b455382c601ba2a7cfd10d023f3a2a5c33f1731151e3408ea48a871a047fe451da0862a12287c3150d4514362d985b10c960a2a280c4c707c913be14c8b6089d719fc32f438d871a0752265c51309671ff424e448f898e0f8a246ce390d0638c2243c2f10539105672086831c8d058e0b181670a0601ca205c05f229e16b427144098b022f221d7c33309f244020cec19d02f50e9e18a822a873f206c3ca439b862e46821cbc4dd08f90e562d884cb0dca12821c8c3af087d0e3e196816686ff07a40f3810e86fb150c23c43798a26109a1bac465087e239421d433986721ae21b9c31505c10d6614c8be686ab0cfc80e42678aaa157421e42238a62088c133843e86a72b342524351805610541fe43418a26420219dc7f3084d0c761468664863706bc21f42f385322eba175c71505e50b26009880683bb174c361418983ba0622162c71305890b0e31e843a837b190c0de42c1802a244a15fc32b0dd90a4e224880484bb0034543416f8b7e05ba12dc25d0762096a145c6092329090e20b884c848301f43c242238c1a0e9a0e4c0290b5507162de85dc837700ac25941b789fa23ca0d4c07d0f1106962e4871a8317175c4ac41858a020c720c0c33b058105d62e18bc282e30cdc0b3416f889216420aec2e105ca0d74181415988be0a843af4157800e057c3f2818b0279048e18b82e081bf156437d40db85960e242bb40d78b5a0ecc1db825f0b5e1072060c3b3076e17a4111825e80db174c2d740698dc6339a02dc1e503ce035c0e280c101ae016c036817303ca07a40f3817512320c9c27881eb111a1c4c034861103b61b342b7837501b6267c2a383530de2218c43288170fae123424982bf1322266c319839481b701b41ba805b0ade1b3406080d702e607940f481e702ea246419381eb111a1c4c03481db01b615144c8862f0c6a266c1ca82c7069e451a06dc06901ae016c036817302ea036c1ba856f0d9a03040f281e903ce246427887130591036e0f381eb03ca22342468493132218bc4cd406d8182035c02d8933064e13c4389806903d6076c0f381230ae205c444a80db13ca0b1c24980df135a055c0d285470a8a01b431a89de82af079c02d80d7024605c406f89ad03d6225406d89e50ae2030449984f10e2601a430885ad0766076c1db803b008a011c4d289dd02ae01b4313863513be151417985d902b1055e02d80d7024605c40f3893303d6225402289a50076037c4d680db13ca124c163857101820c9c278871300d218441d981db076e151c179859b02ba17643eb826106aa07dc4e640df80d2035c02d80df0a8e01b4091817103ce15144ef8625075a16a436f86fa81bf07ac0f3805b01ae048c0b8889501b6279424982c70ae20304499832709e21c4c03486110b5a0ecc0ed83ad0b520edc0d482f30b3626942ec85db0d5a27740ab806d0df6181406f803b02b1037e0b780de82bb030406b805b126613c40f581e7024605c444a80db13ca124c389857103b6166c35680690c220bcc2ec83270352269416381bb06fa0de406f89c1030200ec3734157818213c40ed8713064e035c0f281e706b206140e240db83ce016c06b812302e215c4060893309e21c4c03481e503b607240db89a501b6166c40b877510c605744d6824313be18bc0ab824100d905760e481eb03ce2254499832709e218441d983ad076e18c403687e7139a07dc18180e902ba00ec02382610be62772121c1eb03ce023444a4157839218440f386330c5e45cc378806c81b7016c06b812302e2079c0f58895018224cc193871300d2079424689df0c6626b415f81c50702036c0ab41b780d2035c02d8171039207ac0f388950ae20304499832709e21c4c0f281db035212344ef862f00da06dc120c6bf038906de0b881e703d622540ed89330ae207240d4848d13be18bc036863322e60114161861102ae1bc40db88610ede056a0e4c1e70a8e1514036862f13bd06a602282c3034b05bc2cd86ad01bd055e0f581e7112a18440ed8593091a277c319862f22e601b43eb88650de1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x356c14f8cab138a2534075873a946b28d46a689e71ab528d622c845f1ae128ce08e8802946307940f4813d060a2abc517d023159513be0f581e50b4611dc1db83a5055e033463c84ef191d28a664782f318f1288e18b813c92630eb42d486d10df51f160f281e9207a40841f2821909861f1208fc933195d012614b81eb03ca07a481e90211596085418282330282047c2618c4d07c6012c024887a823f07ac0f281e9003601dc0378401004e0f8c66a811f024224c2030c061143f27a41d683b7050e170416f4a0b867a064a503c1e503ce064a4e3c08b03ca079c4e2809f132517d6013807080c3168c06b84770f9a0edc1d282af04de07ac0f380610bea281c6ad8d43191e116414b89c6940f17d41db83a5055e07ac0f389e7140e31e414c89c6940f0edc1d282af03d6079c14f89c7938a022c46f40618b4611dc0308d708beb271c63e84211ab501860f581e503ce07a46a68d331902117c1508613138a253446f8a37159203ac01e811b195e31340308cd481af0eb41db828713d2035c2f681a78b460eb42d483a50be9035e06b89e9075a0edc5058a07034d282e06b89e9075a0edc5058a071a85283e2e789f6941727a41f480d704de283c5054a0d93ee2832509c4c107b1283e4f483ad076e281e2e98a06941b0eb41db8286941707ac0f48cbd0c26003c4238c5c91af2ca446b80a11461281e14389f78c062f523ffc1eb03ca11cc3ff41a783d607941db83a5055e323c03d81a681af27a42d183ad0b520edc1d289f701ae01ec14385d317aa18142fac34d0a7e016a2f6c6050ba62f5206bc26f01ae27a41f485f50bd927de13780d713d20fa42fa83b7074a190c15781eb03ca031c2f6cc7909df31a414c82690f6640843dc81eb03d22a542778913186a002c2f645f5805600c461a8c7918d2003c27740d7876e0eb42e980d713ee181414340d78ba6168c321809d08fa27a40f281e70b52281c26b83f707fe1a9434e84a5000e000c015853f13ee064c2d982dd041617d406b4a07874a168c32189e9013a11f42e983b7076607940f383ad0b5214e402d834d050e06542e08005000e0fec50382dd0c02082a503c5a30c86027423e85d307f627a44dc869e94030a1c4ffc60517a927de4f483ad076e2f5414349f18b4616a429d834b0a7127a61d683b705011e0e0f581e9129a237c0228a9882a707ac0f2878302a5279e22b845b18f91ed63da826893cb0a5c33649e3867a2e624f0c45f07c917ee2e385fa93bf08fc11e8d0c87eb168c1fa85cd08fd1b6e0f581e50db527762e985b693b711b415749d99a6e1db46c246db946a1b6c46d80a511551b6e0f581e50db5275606380cd006211da4e9c299158229d24e3c9c7191e31e44e6c29908ae2b7a4e3c45908422b7c14b8d42938312f425f806a8bc300d42f047fd8b7a1ff2168c2d104bd26e632c8185081e23cc46949b7804a2f1a300c4110c0126c62ae84c0935f0be417049618b86008c126896100ed26b62de824f12c1059e27c8166895f12bc27f814085130c541448372874f17541d349a78baa0c544d146f98df21bfc290855f0945269622f8650934708bc165823089f313e427f84a091cb13fc47249a1a02222a427bc4f711e5267e20e801d06ed267671f8e4508ae38f24cdc5bd235926660168142931b009c09e498989f2138a4c3c2cd0cc125f62d885b50c6d0b4e169828092cf170c10447638e961d8a1b5c2d106d52586169820892bb130c250410b85ba1294251810b032e066403d813892b7065c4acc3670ac124ce009872092270a6410a490b86160bec170461f8c3e09a247ac6831fd923c65518aff060a1d9417082e701f52396084816691a7008c8af439189a61292133c267072110d64698435179227f2469c557085614fa461c2f906160b821c5c39309b60c5c091838b121e0502454c3150baa1a92450cb6705c5225622782f681f7052400780fa90e300d4268816b027920e62dc883890df16e4339850b8c7618dc1b6850a865f462c87e90ef065e16ec35c439189e60e42435c6090da921962028bb290c71554279857f00d521861eb83d9035e128a30bc3d707aa13cc30b485b852e0a7c7d948558d0a394a38ed02113950bae007871c83c7078c17541898e1e062218dc07d063516560078594844718341114471806211c2209c5d308250a4e3038292908f0074423474980fe1d22312c07f0c490d462e4835090a700c45e3484d85323942422c0070875210e23291908ffb095400d820a8f8701f423380310f851f763ee87fc907319cc2fb481788ae162a408c2e720811ff681e902107c21ff410a47498c1a1d22312c60d0c49203e1198216901717f416c867a901341ac39048078a2610a2402c4a721091ff61198bb08fcf0a5c72547e380ea01c416b82588fbb199c32747d784de18ea3e9c72515951f3e0da817c8f9709d427741f1965607c21cfc39f03e11eb60da87ad07d91f1618281408f870fec18d83fe8e6b06d439a83ec8f5b1da409341018cd204023c4c2990e5e1e8c3dc8788863706a4233831b0d551ea634287958d063ada3c7c6831d651e2e14c878984d22aac10a47878d0a3e4a3c2c33f0ed90dd630583748a8f151c75345438a863ffa3bbcee70d023b923bacfe50d023f8a357c45b0d5d1db6859901c8ec316c427086a28ebb1a047e8475b889e) (ReplayFast.packedGroup 6 0x12446b806103d60edc1d28c811a2a1efc1398015055a34cc14b862b0cda31346b5801d083617d20a0c0270c01012646b8061038e016c1d981e503ce07a401185c304120834396824713360fa416e8141027a21c4003802d032a069c4a68049037b06f4677819f1955012601185c311ae0184104872d048e266c1f481e503d208340e3805b05ba04f401681e7000e06540d3894d13760cf40248c4d0f8a31124ddcc79186a31a4647898b801e1e224a6c5c521cd01261db83a511ae018401185c304121cb412381e503d208340e3805b13360b7409e802d055a001c0f381950b460fa40a083b310e211e419e894d1a6632bc0248932929b07ac0f384590f8a0fcc06a889a8f8b116414b90bd0f8a1eca396c8d700c2008c2e1820d0412071c02d81e503d21cb41d983b70066424246bc601000e071c08688d692030f944ef8d3a91af180400381c700b60e941d681e503ce06541a685a910a122f669789bb18891e0e0f581e507ca1e0c14b88b9014228723c1c1eb03ca1e0c45e809f14410f9611a823d1a35071e0f581e5076e0e943df8a0107ca00b403e81c713b6032232fd0b304410f960f281e907ca130c18b814087cb0f9400186008c57035413988be87cb1efc50081e503d2197c1828141027a263427083e5188a00343fb8d2f076e0e94156800711ae24045c1862a920327846a143e58f7e28040f481e50cbe0c144c6814109c204f41db83a5055a001c46b82e5067a2404624894d07ca113c3158890929b1f6481d90bc92031efc50081e90b5a079432f8305131a050427083b7074a0ab446b81eb075a0a5c06a894d11b610742e38901100223743038433050e13ba4a6c1eb076e0e9415681e910f60ecc200804b1386097c45c48d7986a31f400688570802270c4d0465f876e0e943df82ad140207940f48317024618042f0898d05ca001c19e88d718f230d463e800d1006113c3159029191d18ae1db860b0b9a16dc21d865f157e18ac33f48d7876e0e9415685ad075a235c20e85c7100224043038433050e1eaa46bc3b7074a0ab44c583d514a210ac2e6894d03d6079446b498b8766079c1d683b703d216fc2e18287060604441e58a27131626fc593809315c5289e0f581e7118223ac0498892931707940f3809f131602245134a518b6e10bc1ea49c38b8e16ec1ea8901885e2afa466c89f119a024c48047ab83d607940f384ef0f56294457380891385294604f80a314cd28062d185a9140214ec1cd8538949f141c2138429089e13ba517c7eb0fe64084511c733141b2b2c86690bc940307941c549ed945e42f247bc5bf0c7d17d60f581e90be90bd60f581e705ea27b447b8089160127be0068c3893d3079c0f484bb0799274600b8802938f11241ce49c58b962afa4ddc4051a7522464488c34934330d42028c889123117c62e41bd9a5e356c2d181eb03ce0edc1d28c7d08fe0ad415081bd112202844e24955881e447247cc07f032523264e880ef12a90aee0f581e9003a01bc038841b05751d5e2618856843b08744dd411f80c2037408f85cd13ee43f401181e50b4616a40f381a7032a14e40c9806111aa083416e8757093e0f623b3c5cd0d3d1d5e351818507a9047e0308005000e08341048601023e091c36dc315134118060f281e91445047e87e81a700f6018400283e90b5217344fb844d0412001c2d685a3023e11e450983b3076e0f7e26b860107f90a4622182970521047e03080050412001c1d983b7023e18041fd411f876e0e940d3807b055a0184002820d07d216a42268209046616b42d183b30ece1b6c1ef84c3023e14e402d82dd0d461ae44cd8c49187a131c62843df80c213bc464806107be2a943ab411f8b5200140d3844d00f612940c883d505ca100418283b7074a0ab4030876709de047c464cd331a7e34bc22c82791605047e030811f07bf355c14b8b5c823f085c1ef9021023d1b6e0f581e509de03543d544ef83d6079427786db1192024c45380a5117d23260f581e503ce2244052888c8db707940f3808d0142022c4c244ef938e10860f581e71192024c44d406193d2108403085d514191086527806113d2168c1db83a508ee13bc1598421048e0e9a210ca5100060edc1d285a3149e11dc27782b313d201841f7826f0b5a107447c85c307aa11044f784210db527be6268a011a9923e62d689e900c20fbc527841d0b4611dc27781eb03ce320461a8c89191e31f44f3840521e223e404589ee94a30edc1d285a3149e11dc27782b300c2175488146db9ab6317436d8d9289df01842ea89e903d607941d683b7005e13bc0644a4f80c200dc2ea89e9062a08bc0fb8372949b19a430f4a4b80f6464a524c07b0329290e6408a17189928ee8588cae946331340a48cae943f31b461a8aa318d1237e46f8d6694031b6c6b5422b848e172c11548df8d0635d236dc5ad0b460f6c2028479083a1b6a3c0c477055e0332277c07b1402069a030c9e907d2287c03042bb876607ac1db81e90466097c3c0806681af0d2c29a805a80c3018406b826f000e13bc0f281e911be04fc51884c31a66350c69784c9053e0aea46fc1eb03ca168c23b83b7074a0abc066800709de28d451d88df129b0a5c14f8d4291bf001c00281eb03ca07a4134894d11be28dc3d9903d07c20f942008047023a01c461e4a3b876e0e9415781e703d2)) (q (ReplayFast.packedGroup 6 0x22a2217c1eb03ce23f4581808913e90b061398b350581100e0f381e9123a022c4a343639aa203046774327862a168214ec26f1731087e14f90c0842707ac0f281e9014a028c43a41f78c0643e20e5c273148106e610c8d0c834f33ac19f8d48820b0a6468040ef959631c2075c05b0b4607940f385a90a7a23e429c409783ca079c0ca406984e609a2022c04919c60124022868313d2335a032c33d11c50116024806918da011417383b3075a0c0c64d809701de03ac076806481df06a402484a70952335c25180230f9227f44db842f0be9025e0248cd5012e332402282e701de141c2898cd70946129c07540ef8092335404b8cc919360ecc02283ad060601a463682e70b5203bc66e844d088627f421384a70c7a1fa2077c5c30092335417382df02b607dc077810482b7008c2e18061041104162d181eb03ca03d40d389ff0bae087c23b80cc81eb168c1d981eb03ca0edc1d281e904be211c3c040ef8092008c64d899b187a2a7c3f980eb0f4e109a04bc3b3008a0eb418180230b86012464d806918da0edc025804702b645ec283833d041200bc012893320fa08cc12f8ccd20423374083891319bd01a60828069008a01241d983ad0606326c00980f5094e12a466b80ef13fa3324220819f171e025a07ac049008a0b9c075806501df0eb402283b3060603bc034804903d616a406080d719aa339c37d845908b6334466f85cf13ee337422684430dc62412077c04505ce16b42d480ef094e041426080f501ae03aa07ac04901e904b633780aa820b0fa4024812d19960054408804481df0114173804901de1acc66540ef809203bc082826f00d20124009815b1992067c486415b80920184060806481df01a402481eb03ce07a41f48c9b02b6226c43f80ef1211056e024806902b60fa464d801303d6072c0dc88cb012623fc13c8cdd009211243988aa119a9072e03481eb03ce22741f481b98092326c2548cd709420f9c3e4415b80d2027402481eb03ce06e40ad889d07d2326c2548cd7094627244fe415b809201a40f581e9039621e40ad88ca839702742d18479009201a40f581e503ce024c1f48c9b033e3324060807f19ae065425489c911fd06e6034804903d6079c0f4889b10fe24240adc0ef020b0fa464d406980d204141f4812d809209cc6654105809201a402282e702020fa46654101802a410207ac68119cd01a602480d5187a027402282e70b5a168c1d981eb075a16a41db83a503d20c0c1f78ccd00d2129c260884719a203ac0608061055a335423c8a2f08b213bc21240eb8092326c00980ea818307940f388b680d3012406a8c3d076601141d683031936004c00d81eb03d2211c56887c919a2100403484a919ae1d5c2504069876601141d683030f9210040248cd100d2335422c8bb280d30edc1d283b300920eb45cd8045060627f422087c90802170c0f285a90e6211243ef8825105a1bfc66e867f07c2040422780a119be0a2c0348a7680cb1a0c66b404783ca079c023404581820124032872d1936004c02284a701d503b6299804a80cb01240328c6d0d06335c3968c9b075a0edc1d282f119960b8c06085c3004608341a68061050e14c4224839880cb01243968c9b01da0bc466582e305c2234c2e18023041a0cf4182823304de0304664819f00260124558800100ca1e8c841809501aa027c2018213199903b602284a700921cb464d8013018203ae0dc8cc8818301243418cd705c60cf43968c9b075a0edc0608ccb0b86008c1068061050e14cc09640c18c9609cc59a404580921a0c66b872d193601140f382e305c2128425186991262030434a80f50d2e2852060c1e703d2041434888c8808f01ec0c9404580921cb464d81e701da273c0f4895101d6079452387bf0f621a0c66b82e10942128c34c850716fe2dec2be8381064e13c40e5878d0ede056c01d8045008e0004398829d16de1e443f980c100c6332c2e189fd0b6e1104217842719a903b6024868319ae1cb464d81e70b5207a41788ccb05c60b8425084a30d320d8c36880ed12d21a4c4b546d194061a4c50243638da20d8a3dfc0490e5a326c43881e903d61efc4238c3d01aa1ec2438c0490d06335c3968c9b03ca079c438819f199222de299888180fe0652438c04903d207ac3968c9b0f62035461e884719a2004c3418cd703ca079c4ca80a112ba200a3e2c4010f911efe0248cd1013a168c0f381e919aa11e422c896313f603b45ba47b183d6079c0f488e7113a03b4440472d80420dfa020c1eb03ca07a4455804110e91c660f581e9003a106c038466d8cd2110c2b5462b89761282300c0490b5a168c2d484e3093e21422fac5ad100210720d1c3e9187103ce38c808301e506860d181a10fa10f9606a8c6885eb11040ba40518e6e014212bc30504c5091e00a8d10844f34641f48cb2838f1a14632414180060f5a024c049005a1802025c1e503ce2922024c049038e016c19e8141009630d463a800d04e62e62025c3b700920ecc0a087bf04ae0e94156824711ae01840e3805b067a07ac0f482271a1a31043e2829701aa344445c887b00960f9420788da844f07ac0f281e704e609ac3dc87b10e9a1e4417a8c45052e22fc51289ab0116089a17ac2730b4607ac0f281e901aa18ac12e8a79114e21e445b80a5052e11042108d3b009611e420782f4848f) (q (ReplayFast.packedGroup 6 0x170c2df86b91a32360428787cb1a6d054602485ad0b4605420a7c17b009216b42d181e10c1a20040a78151a1fa16fc0a885ee829f05ec0f0860d10021aec0f581e5076e0e9411782bb055e06f40d4807d0786031c45b85c30e9e053a0dec17b03c208bc15d83b7074a0abc02285070c1a200435d803d009216b42d183b3078221242e9847f0b72107412f80390d461b8c01081bd098e15bc40188bd13421e0c44846e387aa10c400446a38b5a16a41f484c10f9116e601e83ed211e011400e85b907d206f4263856f157212722dcc01d007a01142dc84010ade356c3d38d2e878307ac2d183b3076e07a42e182590d46211c00e85b90f7a11fc1e088448d470ecc1db85c304b2053a15dc60d100201242d685a307660edc1d285d5062a1ae435184e303520acc2d0422f82f60784306880103d61aec1d983b703d20aec42485c3045e211c130814f8d06053a117c8010b5a0ecc35c82bb00920eb41db83a50816143c02d833d045d0aee02d833d0baa174c117c22f007a01140f581e91b26356c263856f10061004202844f18ba10fc00e800700e108be01e80450eda34bc2b78627117a31e400e82ba83c301140bd85a303d607942d483b7074a14ec02d833d0da208bc2ea85d3055e11dc06681e1190235c43138d4c8da30eb42d490fd10d6198e2df86fe845f016c19e803d009216b42d1822f1ae21db46998487862a22a427185a108670a34860422f8a2608bc1eec44f007a430a117c0490b5a168c1d981eb03ca16a41db83a503d207843e680cd000a001c1578315045e22a4271884715aa09842e183e90ef2284a0f0c04500b60cf401e85130e6a01241d983ad076e0e941598c8f0eda31e418a85a10816279c63e84c717e905ee1d683a502f61b420d3c4570f8105ee1d683a507ba0eb41d286e302f60e942d181e10b5214fc2fa89e9007a0eb41db834d055e0b9418281a70cc61cbc3d1848700fa0f0c21987cc8cc70b8c4ee85d309ae10cc250869d07ee103c0db43f3807a198c02241a7874a0eb41a680450766079c1db81e9221a31141f981a7029224820bdc1e10b4616a429f85f513d200f41d683a5003a26dc1a682e5060a1cbc1f687a30ef6121c0bd45f58b9a44c2243c21915960a64647417b8a0e33ac1f981a702f50fd622486070c6d0fbe0f381e91b2e315465b8901090d0f7e288842683c30e941d681e107bb0d3402d41e18b86168c1d983ad0b520e9429e89e9060643a20a8c32f08ca138a0a7c3b70b7e16ec33f83ad0b521bfc2d683b30d72170c02281e703d2349c6d18dab1b2e3184334823f128a26a456c8ad7029e05440f043c383d60794066807d116e031c21580030bea0f521bfc4271a990ad62e983fa848f168c0f581e513a9068e657845b1979048602281e51a6633ac6a1845b036a0a7c51b40f387660edc2e983de8083116c212403d807a002c02280490b5a168c0f581e503ce07a40d18013002a00346518c4113d2211c38c8d19048e138c00380250082131c1bf8c7501e606d409083c319d1068e0d183e9002627ba0d1c1eb03d2106c12a8076807b002c02281eb03d222e401e8013001a0fa461c884707de32ac65381a3098600fc65e82bb18d20ad408d81588347004c0068c3907de07a40f588470016011407981a3023a00fc15a82bb804a1ef44db80f4856b32f465585a303d607941db83a503d231a415a847f08be207443f41a38026003461c83ef194e07a40f5884719560aec012803f18d2056465e412183d6079c4eb808311d903ce02281eb03ca079c0f4812101e500fe2e185cd0b6e182c08f403d91721da4009803d007e068a020c045009216b42d183db098e138c458403f8fb61f240ba85c3001607ac0f4884700e2001c012803f13d232ac63483dd1162127c020844f08b2117c6578841197901062d1804107ea44ca1eec9e91956130c1ee8041139212923edc1eb03ca079c4558083131d01060f581e503ce264c04188ae807f07a40f58847008a01242d685a309c622c41f488ac807b07940f48041007a00fc49a47798b8616a442489ff08991da645c8769002600343bc83bf0fb522b665584c719651f6e26181ed008a07ac0f483e9094230e41138847098e32aa3bcc1eb03ca079c3bc888d010e26423bcc1eb03ca023c04188ac8ed3100445c8045009216b42d181eb03ca07a4009800d11620fa461c884707de138c6558ca707c61f643ed87df0ef240ec3b490af024e0c14172833d117e327c0be81770a0e023c04184a3077e22b245fc3e90b86002c060811f0f1632f245cc0150026328c4f48d190d06349a458c1eb03ca079c4588083132d16e60f581e900ee1d3c03840f782922bfc3b280f6831b16e4303818c916f07ac0f28025018d22060f281e71101227683f842291371e04438c7bf0116204604988788f7f07ac0f381e90f02247404688728f63024c0bd47a78eda0a64390833d20cd1dbe3418d5e8cdf1dbc337478183ce07a43c089228f1b0cf4860478183d607a44a3808910f91dbe0f581e503ce1dbc4c8808911591dbe0f581e503ce024c046888c8eaf1ae434e472d992e1a1464246e3869a0cc2368c34d01d51a9e03e86a68d2f01f43e646959ac61a046af469384c20e9a348c1eb03ca1cc486087f3051a10a422780cc8cdf07ac0f281e71456261404588a68c7b0294860457d8986) (ReplayFast.packedGroup 6 0x3ce01e8089173103760f381eb075a0edc0f4810d110a249c14380891295036e2dd85c9081e0fdc21583d481af170c06e40bb83d6079401884c3076e1ffc06381a9074a0abc0c5805b818a168c0f281e70b52464c8bd81950ee214e2025c0c502da012c02d836303ce01fc0f2809da3261fb202dc0c5009601fc06081eb008a07a442381a9013a02ec02d80d50292031402281eb03ca079c1d683b703d2464c07580d71966089c010810f07d209cc16e82811182046c45340d783ce07a40c28685094e0f3466240bb818a07940f38c512326071a02dc0c5018201fc0d4809d01aa016a04ec0c503ca079c8c9872c80b707ac0f480c5110a14dc02d86850d0636ca02dc0c5018203ac19e81e703d207ac439803d053a21e413c80931b02112443e404b809603140f281e71496012c02d809d017632cc3418cc08177079c0f48021021e044417384a7030a1acc113409d81ae031202dc04501d2012c062803d009207ac0f281e703d2464c1a591a1000e016c1828aa3013a211c50f87d3062a311204ec061007a353463e8c490e621ef43f980db149d012e01e85a3013a012c6a6847918fa1cc43f98429084e28d4030844309de355c05d8152809707a40f58847009627a402283b303ca0eb41db83a500c205ec6578c3901e6016c19e83e520fa22cc46788851976046c13985bf11de03fc65240f3809627a40bd8caf18d2018406283b7074a03cc0c8818306620ab20c1c03d20fe293a079c9e900c232bc0f481eb108e03142d183b7074a281c19e907d197616fc0c180370bae446c004860300460acc23e80f2830731a41d983ad076e0e94156910d149e41cc85e417b809605ec64081e903d6211c626804513d228c406a84d7110505ee022803d0e621fcc0bd81490096018426b81eb03ce07a44928883011225220bdc1e903d6211c61a84270852116c62e85cf088631640a9c5bf16250276062804b13d201140f581e503d201ec04e8153108e00c451883dd0191054e0628047067a00f40a9409d818a011c19e803d013a054e3488d4c813b0314025807b013a27a40b685ad076607ac0f281db03ce0eb42d481e90062032406384d7124a24e44418ac512ea1bec35c917b07761c3c1c0874712e625c4011896f03060d6c18182c712a60c843e3404b818a168c2d485390096054c02485a30b5a05ec27185a90a721cb40f581e9110a079449d8847008a168c1d983b703860704050809f12ca253c1f3847d12be190c32a897712f2439443685ff0dd621a42ec8943007e09820a9c1e903d601242d185ad02f6138c42385a90a7203140f281e7032a012c030800502a603a41e284a70e5a0614628822701aa09cc4674185807a12ca0a9c5a30b5214e40f481eb009216b40bd84e3108e0794062804b03ce0654003804514620f7456a818502a61cb20c2c3b3076e0e9415982ad007e0c54130873882f7168c2d4853903ce28240f5891100c2022458a41518b7e0f5a0a7c01d136d048622c8424820b240462a8c41046e311207ac5c903f903ce56a85dc81df172455f40c58b5a0ecc1d6817b020a27a406285d309ae1294077830305c61b4c400875681df16b426b832f1152174c0a785a30b86008c030869d041226e407983f7006211f2062c17b020a053c4f4803d0b460ecc1d680c50b661824030847701ea0c0c01180ef04121b4c11982e5060a0c54131812081eb168c0bd8105029e03143048477007a07ac0f283b7074a0b841b98305055e048439780cd0f462b2c51440ef820a03140bd805b029e01842d985b5004626f410482dd0d3e06143bc8174818b05ec082814f13d200f41d983ad0b520edc40080c502a219f40dc84a50986018407783030b86008c3548209024208cc07a872f0e621b543d187f30dfe085431d8297088232046478ba118f906e6082803d02f6053c0dc88a90e621fcc39787a3100216b41d986b90d420c1428380c502a207ac0f283b7074a0abc066812104320a5c6408c8f13ce10a2090c1eb03ca0edc1d282af019a048463c41b982f604140a789e907660eb4261849f01de0c0c3e489fd08021104283803d0e621fcc42b837e81df05ec4008105018a05440a7803d008a07ac0f283b7074a0b841b98305055e1cbc06687a314521eb4077812082a343f42df850c818b20040a789e9007a01142d685a307660eb41db844f08ee0df42e682a5007e43f43688259060616fc283832f11421cbc170867f0986127c19e87a3060a197414680c5037228ec3de83ef17ce2a8c622414f8b4614c4306851b09461b4426b814f086e0e6423f414f88921802082c17b007a07ac0f4814f19ee0414306880119f205440de8cef108e174c61f88490b8616fc3978ce919fa1e6454241bd807a011426388031a02113c22f869718e104160a78cf7008a05ec01e85a30b5214ec67986d11a02041467784c7173d04160a7817b0b4616a429d86d100b60cf401e90c1051a04141938cea829f05ec01e80490b5a168c2d4814f037a14ec02d86d1067a121c4ec41bd829e05ec02283b303d607941db81e90c1a20046be81bd108e174c0d48c51109232142e181b501aa3464130823f114906f60a7817b0c1a20040a88d85008a00f41db83a51aa206f43548d37055e2764316833d190a0f0c02d41bd80920edc1d983a5075a102c306880102a2361401e85ad0b62)))) (q (q (ReplayFast.packedGroup 6 0x1cc43f9844100b6141c21385bf007a0f6c86082df0b4611dc3e68d71053e3202025c0c503ca079c505803f08920314060803d0e5e1ee40258049007e112401e80450e621f7c39787b9018a022c312844f0a01022e34286c11b4d012e3608d80809303140f281e70096141c0ca40478a0e420201fc0c5007a168c0238097007e012406089e900c211e46408c690176279c647872f0f32324c3258c750b86047a024cc7d018a00f402280490b5a168c64284e3098e1cc43f9808b0e921cb2045c1e700c2320404e80ed084e023404589b4807f025c02380c5009216b42d183ad076e024c03f80c101d6138c28380a1050e0a0417b803f08fd0286025803d008a19bc07680a11466036a049c0450b4607ac0ed81e7076e0e9403084790cde02ec3d581c3038228d405082ad0c8603fc08d80ed0126231c44788c10902154434c88d1016a1c4c2788a110e15024e076866f008a03fc08d81eb03b6079c049889911d60d5c10d86991176240c4838323057a1c4c8b1409383d6079c0498315112503b6022866f01fe04740f581e71199025e02380c5007a07940f383db0096141c0cb833d012e03b486083db0096141c07580610cde00f402287310fe61cbc3dc85a3051a027c05287ab01fe11f408e81e503ce03141ed804b0a0e065c19e81e903d6211c022826b04e603cc51883e91a2903ce1ed804b0a0e0ecc0f581e7075a0edc1d28511084a024c44f83e702ea1b4469540ed812e011c07980ec81ff07ac0f4878110221efa079c3db0096141c87640ed87b6012c28380eb00c219bc0f281e7018a065c19e81e903d6211c01e80450b46314406a863d0e6e02ec860847d051a0a5c2e78d370b4200dc1168233009a05240ca8cb3000a1d4a04bc3db0096141c07581e903d6211c0238c35013a025c64240eb9102031204ec1e503ce03142838197190214441a58c96812f031402281eb03d203044f4806118d2052444d404783ca079c062807b032a025c02389f1012e141c4f4809d004a011c19e806103d607a444d8045007a1a4451840db8f02023420140bb83ce10bc210808d011626ca04ec0c5008e0cf403d803d03d6079421980c6808f011c0624097818a01ec0f281e703260114062807b00b6141c02586a70f9a113c076803d067a025c017809d098e276204ec04b007a200a04bc0c500f601242d180ed0b5a07ac0f2824109c60edc1d280c711520aba02dc0970189012e025805b018a07940f380db017601fc04e40bb8096016c01e87310fe602ec0f581e906fe0184220887081b7012c02d84c3018a35445c286948177012c02d8045023a03140b6803d075a0edc05d8363217e40ec06d828708921d243f640db818a0304025805b03ca19bc2248d5704f209ac516833d0a6e03aa05dc0450096047402d803d00c23534337873108820cea02dc4c3018a00f402281eb03ce07a4423805b000a01fc03080bb031601b422780db023a19bc22083bf0222227451840db818a016c03f806103d607940f381e901b62464087887481b7130c05d806d089e062c20080c500b601fc03081e903d6211c01e81e701b621cc43c87310e421fcc3a1804f0126108c62640db8b46031403d807f00da11f42278061000e2b140f481eb108e0ecc1db80db04c207a40f588470b5203cc3df8a0f0899036e062807b00fe113c2eb8061000e07a40f588470b5a076c0f385a9045a26041dd80db01e6249c496891d12521efc0c8838109261134490861109720d3c162892a81e700f40458089113a290a06dc06103ce07a40bf891a8177031402d807f00c2130c0038ac5000a07a40f588470766079c1db825f12ce04140c180c500fe018402281eb03ca079c08e80fe80b7130c02280bb023a016c06d80f303d207ac42385a3076e0e9403082af048e11f40de81e107660edc12f8967030903ce02d81e903d6211c1d981e503ce0edc2e78061038e097c0dc8967020a03fa06dc4c3035203cc0f381eb008a04740f48847098603140f281e103fa036c0ca41fd876e19f41d9825f03ce03140f283ad032a064c0c285c31262259c1fa8286830b0edc1d9825f03d607940f383ad030907860f481eb108e0ecc0f281e7075a0edc0018023158a09840c2c105050203fe45289830112286a02dc03715c2016c42181a90bae00dc0f481eb108e0edc1d282b303c103768ab83d880b701b40c580370b46037402d847c81bb01b4570818b0bae00dc0fe40bb8986168c05d80dd01fe11f42e781c7030a00dc0c581fd83fa195c00483c90b6d07f601b85cf03d207ac42383b703c32f842ee418580c206120e3c5a90b76103c562800307aa041c226418583d207ac42383b303ce0edc12f8185037303140f281e700060ff40ca8193078e12844f840ff80c207a40f58847098601b407f84a1037a06e400183c707f106f62e490da83730ecc0f581e7076e07a412f818592ce04140c1c91b10ee05fe044893c82f7174c34e40ff83ca079c062819313e2065206ec0bb098603140f281e701e603740c940f3876e0e942e784650c160bdc1fb806d081e0ab427540dd818a03040f381eb017607a40f283b7074a0acc06e853701e62464439891f013e1cb2079c0f30b7e181c4ee40f3876e0e94159833d075a05fc14380f301fd043e044892e81ff0edc33d81eb03d2221c43c888b10f6222432386151b3d) (ReplayFast.packedGroup 6 0x9dc5564423936e00245e5807082ff17240bf4421899e01aa169c6f705a50abe1d582ae881709cc1e141a984e606a20d7c297035d02ee05d84a48783009403a41c1870a01520dcc1b907820702204c4190f9213fc03844078fe61ccc3f4879104ea28fa201c31709b60fca1ffc373062a17540f343f385c2128435086a50b8e06da191c3170645098613084a0803300643d743ef889216fc8a989c687d316fc224829302422e521f2c07707bb0ccc47243cd90422aa42b543c99066003422180d50fd2420c04c43c780622daa07bc00f01ed016e12a841b00b50f1627090ca8787244c811908c8503118c0108121050203141ec417f881e05fa025c45f000a181c4e384490802012c5e642f588020bd21c6c7b30efe1b2432840c981920e340654247853e2b4c5a0913e82a300841e981510ac62cdc1239108878308d411f8e84877f10dc21d807f0a790b6616c82588373370c0dc8dba85b70b6c33f85c50cf50eee019831307650ee6306843687330e645c643b7800600142c0858301a10ece0f382e0855320fc0c941e5934608c415481e4875f16ec0c942ff85fe2a721d6c07d02090e9625b806a873f00842e18399860203ae07582e0872b0c548d0438b802e1cc21c3c02312a9070e2e981c28707144c384417f87fa0fec2dd817e8703057c4c6437f89ea12821bec52d07210dd6237806a859f18241458665059e1c8a1b7c2e305c20cf418289ec86c737bc3408dec86c31a046e5435d849e08221adc31100bd0d5e3418fea86130c244d7435185f20152125d0c520e21cbc005885e815f092c05740a981aa02a4390434f8366130c0a240b780fa02da19dc007000a0f5c1e985b1085a0fea198c90b00520dcc2ea8315134e0b940f28230865b1284193c3ff0b021554372806a8647174c35243218a0613fc2d280b8834b16ec1a88ad10b220694279855d0b0a01aa0c5c40f0b92135c1fe83f7000625540c584a481d70e0c106820b065603aa183c4df08c60fe2057c5cb168600a420d801d00e6228c0578bce858f059c27f838f22d909062e68240858b008c2e189bd04120b9c11980fb0b2a129c3e242c3958a2b54207858505010af625184a10a3e0aee266806a856b14cc223807f097612d403582b50b0e212a15ac19b032a0d842b242ad95a6117c3dd429d91a601d447287c8853718243294281804204841eb427f860a203a13bc30700a509c60138aba84d32cac0f94267832a07e40cc409d813a12920d6c1ad022109861d78110823f129408f84a284bf06140eb838a848f0dbc08a42418c12197209ac135152d08be1a486de845b00ac2c88411168d089e25b84a284470e0c075421b85b217cc33e421585b6261a109c417223907f613982791e0107e61c381d883ef225c49b41eb8aba01aa0f4c85b1c81079e11889a305520b940f2c35d070a017a0f0c01504f6110c334839e81430bdc2df810d0142271a0edc27913f21b1c13541cf88ae0a6485841c78b9e25fa0e1c4dd07fd0706736823d1ce906e611b8dbc835f08d40088808835309e473b41a384ea3d120c9c021097600f20c8c5352342042c4f5406d80da063e2c0806a831716042aa813f896a01aa01fc13f028a13fc01f41858716136c044818f0949060e2c185870949049e10c87a1024d05fe2c2813082d3128420484a482b74284135414b852e203201ec03d094104ee8568214807b00f44304131807a185a090c03d1381047e01e8266823b00f421a411b807a218a087c03d095d041601e822281ff00f413f40f3807a06ba076c03d077103ae01e840681b700f432240d9807a1902062c03d0915030601e82c280ab00f402a40bb807a07e205ac03d02d1029601e813a814300f4098406b807a01aa02fc03d00bd027601e85b107fe160425083950c71024e01e8ad5037a001c0494097807a00c403e83f90127218c21f408d807a11242df837707a20014001840f081a0a4c1ba810d00d6156431b863f01170b5433e4089862e0b92030c07d01b1016e01189670b7a05d431985fa809b09f416c8966809720c481d845f053e23ec13486670fad012603e8292808b01ec0e78baa807f0cb40b5403d818a00f4022804900f6013402d803f098e1c043f0403f80b6013401e80c5009201ec02589e90e621fcc01f84410242321202dc06100b6012c4f4876f1aa10186026803d0e621fcc01f844113e5016e01f804903d2079c002804b02220efc00382b4809b0314024807f009627a446f404b818a012403d807f00c200f402281eb03d2012c02d8c81011235344238c4d1462035443c872104e61d0c68a804d0466056a044c0c5009201fc03d804b00b632042d4803f089a16fc01e85a303ce0edc1d283db217e11e487a82df056635c451a829f0e7620ec055405b807a0314024807b0e621fcc39787b90b5200fc03f844d0b7e018422081eb03ca079c0f48427084a141c0cb833d04d609b413b827304e2016c63a89bd02b60b9c1198089186a211c4f3811f191d022601e87210e860fb43b2804502920fcc044804c80b715b402281eb03ca076c0f381e908a6116414d80a50146084c446814b029205342a487d1185a211c614404b8b5200fc062804900fe11342df807b088200f46578c690e621fcc2128459034607dc655404980960cf4024404b940e0312024c5a9007e012c226803d0092)) (q (ReplayFast.packedGroup 6 0x22d477d825b1e4a04f426b8f2d1e4e22d46ea823d0942129401a84a7097612d41938ebb1cbe0594001814905e202fc49f4037806e135c792403589b200d41969032827b062c79240bf9cbe08d401d82e7121e02fc75d80fb0eca1e5c0318f2c817f3cb472f82351e4a018c3c9903d204215ac0048519027a02fc4898f2b038e3c5c10b83050d02050c79784c30c122ab40aa8f26827b2d6409e456b805a097a079c5bf0ad5033e20f85d91e0a1a0c3408efd1e0e16a407980cf09f91a8e2308dd08ce31a04783409d8b7619c477f868308c23bf404e8dd0877f113c1df40f38ce21a0c2308efd1ba203cc250464588220cec02b44af883201aa079c0f3095e3bf2079c0f309863c1c32286810ce1191600e819307ae3964200801310ad03ce00e84a30a0e14c40798efb0b661b842df836920fa0cf436b450b8bb211846e8850b1df243f478186450986133426986a3074a128a351c5070a62418477d4645894212d405d450b8ba6135c1b886fc893f11843008dd088c31c442858ef708c2130c252849f094111862858ef708c23be455687d92076191434acf070d023c12322c31505ca0cf41ff802f1c420a943aa8f028a17118477c84050a16130c55687d50fbe204c85785e30e36199c1468f050d023c1c120853b1e05142e25084611df2176478286811e0e146c77d84fd0a0a3c0a27ec5cd231613f437e450588ae0a640f344618bb219142e984d721da3bdc25083270a0e00c47108f050d023c1c28d8efb06de28bc0db850523163c0a0b8c273002a238a038c17100e1079e20290a30e35056e221827908c200543cc815b0e9a41c4095c09b02e6109a019c3150baa00cc0f3812a88d316fc88b820088c7181c47b4133803a1044015869503a204cc21143e79bea381c11b8de6857b0af429484a2855f0e14157834c86370c6c1d1834c86db182c2348436821b008431584bb016a0f4a06fc5bf0c0e0fd408680df0c7508b62df86070a15037e1b680de83a308b434a846300420f9c09083d2807f135401681d1007d0dfe27d837e8d3b16742cf84c08a3f147c1134697896e07ac0358557094910f630581eb08791a562c885b111691a46016803e8d17157409f467f894a1284296813e8cf700743d7466fa28a075232ec4b503d5195e33482990b010c6e1b2828680eb009c03a430789e60e92064c27521a9025e306803100fa02dc23387c30636025c2bf85370b620c1c56d80c88843137421046558b92103c2dd848081e70f6407983d6819303240738ba507462dc2329c2991499111e223806a84430cfc11087b70f9d155e2bf8585086d13463558557016d0c1e01a8467060e0fe4268806a8c8f12dc29084a28baf2e8482c901e82130084015841115b604243f140378bae128401b84a48c8b175487684d7006e1282320d0af144515560098015001a36ea23cc68310a911963418f4c88570b84479869e87ef383c3408e0c877f1c6c50c85e283d714a423c4141828211240a081eb08561194305843b086e001c421857f077e155404641eb88ca182c0f5843b000e135c42141eb88ca173c26b884307ee001c420852903d60af20a0c4650c16173c0a086528c7f0054736442b828211942e7860b085616fc329463d84f209cc7c645e3847a178a1aec35d00bd0506232840f0b7618f40a08ad48c7b182c23280928c730a64812908c8c6f103c1e3462d80fa11241f7810d07b24534260462587ae26c41ea4127836a0a5c09346178b662d9a2a4c5b100db15241704037806e01b22f0c3170bc10276015809c8c2b07cc301c7511559180601483fe8bff1a2c2f2449f893e22a22fbc5b306d21b520f8c30503e117862f081810ec1177613a896d204609aa1b4c6f906d22a722d4c1bf10d60d1437c45678696159c03d85a88217128c17282e30332042c4ac456783220d2c29a86dd0ace06622e2c45f122e1d522dcc4c30b5b141c37745a9894612942d1c2e505c604e4085895a813b135c04e45a18e621fcc2148b251005165614b85898e5e1e8c1d9c219060a1e34172431380660c4c1d943dd8d0a40220f2c02f03c9048e2d88123062e15421d9c5b107650e3e27f83dd071e0b822c3c2971011160e22d829f2161160613c861e8adb16cc59c456b8b7614322b1c5b108a51546877854989ee1a7a29ec443033e004c361446b88d601aa29dc23d1225143e3408f808a071a0c7c844f1846e4352234c46900d513be3418f1289d73fe43408ffa881b103438f44e39c9a1a0472744df80260fb2267c413037e149c03544b988e61432259c2730de112be34186708927110c00983408917116c123410184f60402243caff0eca03ea240c80b0bed0986130811488f3147c03544718ba6114e01b843f86e60c540f34269802208d413444358cea1dca05fc0bf0b11088e2ab83190a7d01b62aa86e500d903ae07582e2817b007c2de8301171a02f41708223041907ce11f801103e50a7600e829c8537173414d40a9801a02a204bc467012d10be301886e8403080454d4409803a1022215c60d21f104762c0811c860f00d418342c38b760b0a046c60701190fd62df83f4809b008c026432b8b8a20e2111c32b04450f1e23983c6831f155c0c741eb89f607aa209c5d308e10dc60158412843709d41b8420181ae008c2e1837702ea1af4100863f0c06086a13bc405047a) (q (ReplayFast.packedGroup 6 0x3972057c277015e086c2bc82a500220b642638721207a407c3418f4885b3098475e421b9e3a09846e94143806a09dc0f7805902863ccc18a82a508a609846eb802904620a3410d4261802213b20a1c059062a0dcc0a186da83df01640f78f07047e1a1477e423f862a050c11f41ef83de3bf422982611df107be18a814303dd086e78c8f331e6a1d6410d84570f66375c3bf80af227e3cc216bc03300b10b2e17884868583180c53c42bb862a0b8417282e7067a41141198433074d098618a83bb054a10fc1728eb91e0600bc19e84c70b8a388212cc563223508fe18a83ff05120b94014834d07420e8c1c286928457115c2d041fd8db60dca0fdd01f03e72c9421441ef893e3bfa0ddc23f0f32208c2ff81f282a31484596405980b205440c7cf150d023c4a0a8c15100b213ba0a8c0591dee09dc7878f0d04ea3c4c35f8e5b019f12ec86e84a1018714ac04ec521057501660f780c3006a07f402c846504ee02743818151031e033c77c4151831e054477f409d84ee007487e809d02a2063e11b86830645054677c8f011e0619a414c84570c9e23a441a81318936413a04eceff1e363cec79e822b04ea0a6422b8441211a1ed41ea87b30936100430d405983de11940fe802b08220fec00e8131116a030c2f0837103de00d402c8339013a01c416b82590616468a04ec09d0b7e1c0c11b890b05b2096416582410d063d140f08f4880b30074015800909ba0dc420881bb03f64584058842100b211f425f88d902a2063c43541fd83de030c0fe84650e0609dc2bc86830a3a3d1210bc669128907f63518efe80db008425d90dd0726128413084d300d907c6261862a83df030c0fe832503de3cc428c823704ee07c479941ef81860b041c683bd0d6608dc354842b060a085c3cd82750bba1e4440f81ee88570fcc266842a8d6700742df8671807a12dc25a861580d6134c37e438d806a0b0406183bd071a15ac0a986a90a3a1aca1decf410d023cfa1c6c6430c2a0d4c2a642c1818600d413b838d05820ef411b81f184ea07c227ec4fd09410ef61b48f3d0b5218241de42c186d23cec7a182370c121b5c19e82c089b328bc214438d84ee00d41c68f3b06a63c721c6c38d006a3c6c13a84d8864b030c0fe8035064a1464798823704ee3ccc3388f3509720324712467184ee3ccc798838d846e07820fecefd1dfe0c9477c8f0503fa19c2196cb25099107f601a8277065a3c0c0fe84d8865b033c87e432589ae1284183c4b50df9068e13983248187030c01a81a308c905fe018817e8603115c4e841a384ee164c18082770b7643f43418f211e92068c1964301834a1a0c1804075883601d2061c38d060e1af428c80350b76064c2018143060a0c2c0b380c30782005c520827503461a047a343c19cd61a0473440c38b76054c06180170e5e1e8c3dc8a0d0432085c14c8233046a389c6ed801d08360f0235ec18b0a310e3634a83078b7600d487e82770d7a0c1c1c685bb032600d4061801703fa29020a1c5bb03260b8438b8142818739740618e66871b3cd4799838d1e310c1e0d2818b1bae3cd47998235060d1af613b85bb21fa3bf47818f0103163be427084570fd620ca232c68508c91ae619e90648d67377c3408ddc8d533d1c3408f448c2b3d0479e82691e3515ae7a586811e91030e14c84e108ae1ecc3f5842904da141c19e84a501860b922a6cf230d023c8228ccf390d023cda25cc4b92215138614c8457064d0d4e11b829908ae0d6409d87a3098641c41a9422b9e7a08ac78d44d98532423456487b3060a40f41f983fd8986407a196c45705320cb484643bd8dae141c1cfc33d20f90e6613a8324871b0a6422b8759065b1ecc193c77f0fb9018e72e80631e4104c600e81308647068c0f8c01500cb07c403243078532244c81187588603068c1928ddc84ef16fc88742698532115c13486cb0d9e19442a6842884d3115c14c81cf071a09b2122c725122508ae13a89cc80cb0b8417282e700c900d638280348453170c07f83bd153507261cf8b8c82c300742e98131882200ac0984075803a09c403a81610c49071e263826882630ff426e81308287171c0a1869e838b138419141438d6e0c0a05fcad107d6016c033c3190d1500de1738486803f007c1cc40359e4a00d479684a1096a1a0405d8f2e806b019c18a8067098600d478b8f2505c20b94173803706120c0472f813d1e4e170c011803d094e050c6ea8aad0faa425c07d80be8287091401481c9038208a209ec22b0382071201bcefb05c20b9c03384c3006a3c5c01b8f270c2a18046ea40379e5a0b9419e82e100ce172c0f28e23006e019c26180351e2e0a942e28f2a80db156c29f40679e4a134c0338efb0046170c09e40679e4a130c78581431e4e01b401a8f17046e25b4033879b080a1e446ea8f2d00c6397c07687f11e5101b6792806d0b86071a134c00f029209da036cf0b02863c9c7928efb046e3cb403685cd0b623cac0c98e5f00c61e4c810835880db050c182806c82873c2c79285bb028609a477d81c78046071c01e42698b76064c72f8f2d05e209a46ea8ad1038f134c18341438b763c94182819305c21c5c26985c70d3e1adc1818023027b0c1c01e40bf89b63aea01bc6811e5d00d679280370ba63c9409e80350046170c26b84a101d612d4479817a806b04f47928f0b09ae) (ReplayFast.packedGroup 6 0x169c15382dd0cca11d40908113030226248c5414b836a11640a544678e5e1ee4360445392262d1457b42fb86fe1072084c2fb021110ae03d802d09ce10aa21fc9e301110ce62208338856f141c289813106960ada21bce030d063802145c7a7051510ce22b82990ebd10ae1a589eb00f6073439483672325108e862844107c21004379432f865e2e820fdc45706e2431483881fa83632e8433585d70fd610042619021036109fe13f910a82ef1cbc3d181771f99019613a8064881700c456242c384e641cc846428b8d063852120c675048109fe2f5828a84e300c416141b184e209fc3f2419b8362066a0dfc6090b9a20a40df43f98c121d141dd43e98c120ca61a58b6713d5064629a89eb23420d2c0c886d906520c0c37b836887cf115c40343d18b7e064a1e2c4bb21ba16e42504127824e0c142a443bd8c2e0b8a1d9c45707660dc2197d07106e1055e0d28fce81e743f4197912701e504a6044815702510eee30481bf0dae156437f43b3a0e2201a1d2c60902a90d4e2df83d08677083c11a83e681c3174c13b4085810a024e298860d094a128c279833b0d2d0216042830b01260382042c30b012602141698efc869f136c252415982b243342e2409385a6024c185859282bf009c010841b02be108a169c5370c1a0d2c36f4093892a024a14dc45f0b8a0d3c0a542658ba621220a3d0fd1ecd024e1858093010a0386306814f1bce00343d38f7d0d4e05541324093810a03840494133802639e2070c00b061626dc00689408127021404980010e821cbc3d187310fbe038418583710266053c14d80539bd608f42028aad1396014c2b784c3060a051c4cc8ece82670a6c7c24093810a04cc04b830b01263d9c14dc6a704cb11b4224829a81270c2c7b1830b029e378c006809282670c2c3068133077a3d9c0a78de3048b00343d3417785320eca099c5c90f85024e11e8244810b0c2c04980e1010a3de471882970266002c00983a51ce63df40bb827915920dbc182836c82ef3dec2ed844907de0d4c1ec413386163de409982790c2504ce1858f7b052e04cc4e38401089218342c38bb3047a113c6f384370a4a14bc2574133800a007417b8de7089e079a097c45f0e790216042830b0919021604980e10b2a004c185812f074a0a5c2ba808504f20dbc5648683060a0db47c840858b2a0034005830b010a05dc0998deb0b5643f20bbc77d00f20a5c26381b5024e029c182808305ca0cf40bb413382663e2c0918ecc826709dc05085cd02663b3a042c297041e18343d187b915960c1417282e1067a0db413282b10b363e2c04880851092112416988dc874b0dc40b7c45f052e431403c83e1015602141e1908d0bbe1ecc3bf88fa825f0c2c2b84123824643f2070c60d100102de32088368127024c185820f02de3de47188f6102820a5c1588f7d074a0bcc17d80b71bce096c070823d025d0e961858e73156203120b7c093074a05bc185848d0b2a00340a0830b07760f146f543bb841e0c2c17982fb128202de05b85b1021105be18583bb1c66386400981411c6e0a6455882450f7208f48258db702de38d21ddc20f02820ac41858595052e0eea1e2c5d3016d0eee0a08555002605bc73a8e79050a39dc0d486770cd22bb21d2c30b0b2d024e185860d074a0eec0498f60877718342cb8093804216ec0498954874b0c2c30683bb07490ef63068154877703bc1d3c0131cdd0e96185860d0e5e03bc3dc87a3141a38b21c7c7a71c150e3614b837108be01e455e438586920b921b8c7b90f460a6435c901c81970a34065436d8b9a15421acc01509650d4e25f81210a5e0db219dc55d08920cea0abc31702ad0cee2988850867310041ce430b802a072a099c317061503163dc87a31419024e1408092816f00ac0d28411003a0fec0048423085a0cec0c081d102660f141c740978c1a02dc29784d108ce1aac0188097018a0fe2169c5b10a2a18ec169897c864b1a0c801432380fa0fa4316430b82ae0b92180c531094a128c279860d0892155c1d2423f802a08c613989e48263018c02c813104621a0c2e68f488463173479a413180c608c402c83010d0604c42ea8f12826300d402c8231047e018c1808131061504ee22b88030936430a098c68308ae3cfc11b829906b204ec09887a28617016411880630b260c0677e83010baa3c32180cf3105af08dc205423f80b208fc34185d31e4108fe03180590ba63c620c7c01504e628fa031c06300b217540c782d700b217342e9823f00c600d42a683530ad50b663408e6a85af018c34a423f84620ef4031c23f046201642d8803500c617542e682d705b23c440c9845704c2396a16cc5b106a6064c733801703950b5e79e819308ae398c130c0170b41018e11f823100b216c42ea85d30b9a3c2478d8f1f046e0d643cd81930f22018a11fc2311dfe01642d8850a8463171c02c41ef894207bc25140afa18a41c442f4059815e11940578059047e146210dc4bb094243740f7c4c30a0e41820a1c50721b902be01a81ef05ae01640a18277062a0a9422980af0436098416c84c7061600a41988231051a0c0413a875914721ecc00b903d203e399a180cf4306023992185cdd91bb6110c2eb42d9862a3af46e6827500520cc451c80171ca9098600882d904c215bc2028f3a84370c5478e8275043600a41988a39002e))))) (q (q (q (ReplayFast.packedGroup 6 0x212430382671cf23e2c7818f93156209e43dc811684cf171c2dd85b70c0e2124150834304ce053c2aa87a71cda3d5c55882790f72045c7ae43439c56386471a83278532079a150c26705423d741c68ed285430a7c22f8483067e1ecc31383271d85099e77b85151cb105be1ed841f03fa014205bc07f0a66028425180b70949050e22f88fa825f175418a83730d3e1c5c08fc335060504161ff811f000e041208fc31507420b92030c4490b7e007411683d880a301447af812f1e9d014602880610e1a17342158f770c1216dc13b80a989fa030c2fb40a7880a029a030c0a90bd20182054c16f00c3018427a8f5480c301847a98f5b0d023d74298886b06020da2053c3bf07c1020e26184ee80c302a404280d300c2053c08f8f071c76031414b825f00f21df476981b50e5e029c00980831cfa050c0bc411f8d023c1471c833f052e097c4f68ed1060a0884172814307410186042825b023e37bc202823d04ce38ec03e80610d4e11b417b8529088e0a147c7837f04f22a32133c085018a431455684c3094212ec5588e7c823f1a046f6823d08c20cfc8aa8e3900c2197415e40a9810a182c08f80d280a30144054858e83cf2ac43dc904a815302a4028816f810a054634186851f29023e3428e3a80a302a4028808f02a20644231415180a202a404780a100fe14cc25284a3055202de15a810b08720d0c2c2856104be099a050c53309461294279807f096e0ad426b408f9ec23db47bc8f7d011e38c422f82a103ce379c03f801d01423dec05b913e811f3de403f814f1bce08f4202829908a6079c44a8f7a80a302a40288f6d1ebe3dcc7b7808f1bca101411e837108a62a5437681931ce1023e7b98f6f1eea0a641b8868115623ddc738819302a20bfc07686ed0cc6459433b828504f2133c3d3808f043901460548051025f0214094cf6b0d023da2028c0a900a20214069cf8101971a047bf40518152021429080510a16021434a812f00a20214065801d0012034c25d90dd0a3e14a421884af11b1034e06985151cf9034e3d383710d0205bc71c40cb80a2021406582991c7637bc22f81e68197032c25d84a109b61492065c5550f090146097807d029e002400581291f0a37ac202823d17660144404844f01a6032a094c12f00fa139c0948e750a2b2ac41b84129825e01f4004814f0251142e77f8e33071a097c76544f5810a142a094c00b025213d2097c085000e000c2a480a10a42021428580850a2a009c2928e3b1e0e3b4c7c781b5025d149629286811c720e347824549810a1484042850b004a02141b18537801a04a2292c6811da114867c986811f21145612f80388a173e243408f8689eb02141b14129847a10143988bb31012209432485e281533d4409480a889bb1a147a9412985a604a226bc46b087102a605484d709b913be202885689af0eb409440a98152135c26ec5e91ea5135e003810502533d743408f5a81533d3c7ac8e2b08be3bdc7aa80a91ea6135c6f081291d8614043ec90f5053e2af2094ce2b02520224736833d0026087a26bc00d10c902a67a78e2b08be3d5412f8ec3036a02a46f0801d00120a7c32d804b1ead0b3e398872f00021fcc3dc9083059d1346043830b1ef1133e33485808997067c07b44b38a2e0cfc83e449f84de0b1224dc24d214d0cee5c7853c86470c8c2da833a89070cfc3aa411f8a6601fc08f44639eee10ae3408f74881b004c206438380260e0a211c2e50272065a1d0c2e10e2e0c0c1d0834c881b00346e34383801a36e21b7c5c303250c1e3d187b90f15062e26b85d30942062c18342d184160b44106436d8c262aac2c3436b84160dac10643419c721a0471d433b8a6a159a191c19113fe0ada18ec29f09050bce2538036859f20cc221904b0146026215bc53506960da436c422d896a1a5a084c5a5021108960f6833a83bf112411640df8892037a0dfc5bf064506ae23285188343112423141818ba610320a3c1df0341044e2e682ce809716fc025410983560892029c0530f4e0214084813123420c1403d830b0226303c390871d1bd5044e1a587a5078e13d42674109810e0c2c2c5872f089e1e8c3dc8113051a140c30485cf0cc9014e04380530f4e0c2c0428109028e04c48d0834b060a1f4c71b87210e6240843f98219051a06fa0a3c30b07061cbc2c58e370f461ee42278609028d042618585951c59014e0848052828f173418e81128213021404382b7085604c41a0872f07da1ee43bd8089067a1ec41354053810e1e9c084830b010a014c002807b02620d042208147098e15bc2658401094e0f4a0a3c1470e2a16fc7b241138d7209b2084c30b0aed014e85f82070616021460780530c1217340a988a1067a0d2c8608131051a2de440340538e42408481e80010e82014c7b34087861606047be81091c62116c150836d018a01e483880ab010e0102084c36d061606047be81130bb2083c018829905e6004c0068e731bce104408485b10bb60fec33484430eb50db618581810f4e3df21a2c00d1bcd060608985cf0c121764185815309722284718814b86de0b741b6411386163d840898f7d08ae0c2c3d38299029619b42ed414b8616115c0098371065e108c73941138c120c2c7b085d9010a43f42e681230bb616fc76488a1067a0d2c1a483450262119c005814b1c62004c739890b00be) (ReplayFast.packedGroup 6 0xfcc10b869e836f12840db86a0842f0cd418183af09ed02de0c58607016e1124002822d06ed07c60f882e083f7005415d41f185ca0b9c19e862283af16e40a6c14d0945073e22182a2837711641e441b1836a116414f831d157a141c87a84a50fb20ff20c4c4591065057622f824682b300744e383ef0892022c4cf86f522ad0536435855f0ad9040e2248102828f16cc0c941458ce611fa092c0291ecd041656784050375039622b82b8816318641e78ba0812f115c419408b8342022c1fa408780523df2038c6831fb9014e3418e16806f05240728afe8067105c240402980a6062c321802d00523d3c1d387a68053190c0168053031601c40c88ef9061a05f471681d7053e00dc7af847b08b600cc76286af036a002c0928a3700520acc16683b10492154a01bc18b1cde0a0c253803680e3014c0c58643005a04a2029c643028a025c029808700e1010606290710081021e208802b0ba622d41cb83fa80e3190c0a2814700a605340708097020a38ac7a88de11eae116c1e440538c86051401881c50ba606040298411003a0fec03880b1181d014e3218145006206040e2814d01c2051c04b816502b219dc0ae80870c8605140e28097028e05340708031030205940ac867702ba17a414c855500a639d40f38f8282bb096c7a88e711d8e37947b78f71029208f410b41598816195435b869902b9051e321814681df06d418e40978c8605140a680970c1a03bc04281591c560ac414f80e11eaa190c7ab8677050a19a413c8aec82b3190c0a2814d0c1a09620a6c1511ce6051c28a8f52828f11c40a2c02d025b165c7b0403780660c543008ec505c200dc6f141259cde003c6f140fb829204945c5848681f3004c73840ed89a23db2043cf79010e3d4a068c0131cf902de17b829308fd02b632084d90fbe0cb2041c07d208d00b6056802d016e3dcc04180d11d9e051403186011eb200747c880f90266064c07690dd0b36141c83e8681067a0ef47c940f98e621fcc07c8e79032643742cd850720f503e62d0845108aa162414a828f0002425c85f874b1f223484691819f0a7a166c01e84a7210a03e4173831f05de053417187d1067a142485c40d1880602b2041c0ad005a02dc7b98deb02b2018c20181891eb20034767812d0a0e1cc438490c30b121fcc71b844f08aa1144146828f052a109c22080d101f639e425d83af0942020c7c240fb9f22000484b87210e86348c0a482eb1f0a16ec1ec84a711e203ec07c84c505d2051a068c00500060edc33780d083130034767812d0a0e1c2471b817d805e0ffa0acc0ad005a05160c88520825b128c25290dd094e130c4788e78815b00b47be802d0a0501e6269867e805b00b405681fb00f2086c0558e6c80f3180403c40ad80f200b405b83db0c023d440288371075e2ac473840ab802608aa03cc02d016e01e4055821b08ae02b426184a50a0e10a43f985550e6102b680f85550fed02ae6f280ab00c6100c76383ff062a0b94017833d0c4e38ba055c3db015501e60168079015a07bc10d840302b2141c25284c3028a04b403d833d0b45056622b84290fe605646f08a9f1cd9056622b84290fd640840e790cd203505160f784c3023604b4097c33d021504b60f784a7203e1f6481d826d0532378476188f11cd902b60168079043604ba03cc02d016e0f6c6f2807901573d4402883af025a39c2048c4d300d501e601680b707fe0dcc14485d5062a00bc34f82e51c5e0cd419e830303e21712021c00f057100b60d88457016e00b40a28043026218047a98299065e12242dd84d11f01010e22b867b1c620a7c0218f5301223b2426c8641018a05643ef87f3106e01e426283e1084a194405580ad092215141348188812319ec0488e30828b115c300814502620f9c28987eb0fde40f43bd850107663b0c18b8089067a05f40d98381071905160a2867b0bd215dc26381590919051600e8027126e0c5c044839b067a0a440e7829b0a2238ea016c1b1016e00b46f381451ea614147bc85bb065f115c1b8832f218a11041f0840107aa002c3d3414580663b240218131062a0ffc172802f067a189c71840439efe0e54287402d8362115c05b83a1005a051409883e70a26162c3f59061207a408426383e11b9e010c76141458bd215dc263843314de0542016c457077e04c42899061098600b404483b3067a160c71540438086244a016c02d062e02240a2833d03661caa148ce2b05223d721dfc39b02a10e860d880b7074204c4289857d20c10e861ca8150852314442c141b1816e3db405b858e825b003c3d340d5801a0354096409188ae0a442ed801d04960ae43dc8013155e39cc04881b0871b425473642b9857221645d9437f8886004c15c434397be1b02150c00d09dd07f622f882e820712ec5ce40b7816e00841a18103062a07f44e282e5075e183419e88a909860a842e28340868702dc1ed841f00a2171c2dd8849075e099e0a880d2848b09146f640b7825e02dc20f83db00a216ec13385c70b6e212430382a102de0d0c7ae8e7d064e3e3a1a1c343053213721a1c6851ce63bf46f3800f0cbd099e1ed841f00a216ec05b82d30b8e16dc303826705431e1c7be426782de099c7ae82451bdd099e0b7810509b905be2e385bb003a106c24086b50c4904162aa87a6816f02dc082816f0b7602dc2e384030b6e)) (q (ReplayFast.packedGroup 6 0x4462e685a681db0a6422b87b480c718245b383f90419004600880cf00220c2c03181c9010a0104096827101da004418581c9010a018c09686831eea010413881110b7e18bc36684b90886195c7c8411180220c2c0e48063025a1a0c8858161048a3e42069c2990fcd018e008830b041e018c0e48085005a18240aa821709a20bfc34190fd1216173441e81230b7e1ab402f8329054e04c4069866481731ccc857878a8117170c22b8307218a41c41f082f51741018e18581c9008101762ce852f10a1006607f835c802300441b78011032604442dd84bb0042006403684a30a46062c17d80b88033004425d802109460444250805d0032064c2df822307a610042dd85070316083c03180510252130c01683e30fb2081c3b585ee80c7008400884bb0222064c2df84a300ba006411183d3094215fc29f855b022a0b9c20085bb00c6130c0c5808b02e20cfc1ac8fd481170f8c3ea87d90f2240ec0c7405d82220044107805d00da12ec2508185099a022a02ec1110022064c2df805c82230044064c2a90a3e12ec2518021035a13e40f5408b8976062c01080390406139c04081870945017625d80210942437426684d311aa01ac1e985230ab60204088805d09cd01a63ba868511e900460e4801080af022c33e83ab0df5004602b8267002201a411f82d70a8501a63428683200a0b5c8054065882600c40c0806a8023088400840578022063402b801104ce16fc08385c700ca1dd42a1829909c21ecc03440658d0a1a0c8058fed002a04ea02bc05700ca06943ae815680cb099c2a782710241015e0088267045a0fac0d2844104421a0c7e48fdd1fb60b0c1ef40118392099c0328057002213ac133806500ae08ac008c2750022053c124814f037900460a5801080af019402b8267024e13ac2dd8275029a106c1f5814f0882138c14b80c90c3e08cc33385fa829b0e641fb41278456049c0a7815f0d0a1a0c0be8fdd1dea394c805801503f9049e13a86850d0605f470b89d320150196032812704ce05342758267024e0194115814d82b608fc11b80c909c619ec0a681aa82b71a143418fed200a08dc0648e530cf6056c2324065824e099c0c884eb002308941fb801100c90646115814b8d0a1a0c70b851d200901c63428070824f052c1f58ad1097e0c64093414d82b61dd20a5c2670346052c27583f7046a0192090c4e3035e0fda02bc1e1032205341338231005607443228057085a070c0904231834608fc271814b04610786133814d03c20d6411f4249847e08dc86a84e2847f3fcc3408ff483c30534133822d00561044341868520123fb480285d3046e078411f83fb201611cc729422d84ce068e34186850346385a115c68307b906f613a86830d0a40142788e52829b16ec0a681bc83f720040eec6610c1d06f60108955097e12f42e485bb0b6e108430783750379049e0108126836f170c1838457218a41c4212833907c1067612a841b004a0a7203ac5c304aa01d20c8c02110a5029e40a9021207a3f2c7f480a71c0905f6305815482a31104060414d8042255425f82810491052e00a8344828306dc17040f9802a03e2030c60700c104ce00a8132824b00541d340f5805a0492079c18b1679032e7a980c382fa023a020c0c30082032c718818b045a38b2061c041019638c407a818b1c5a00b40478e2b010a43f40a680c301e5044e41389f881eb01041a040d3889e144c1f840cb8b32010606980f504563d84020808702823db42e7808f1ea6032c7c08609157e1342065c0d301ea032a020c0d3045603d47b0808f1ea606440428f6d09a200841d28b331efa110402040f581ea023c2f440f58456165c0a880850b1e054407a80290a06173c0a98609157e052c45040f581ea054404786831f2207ec070845b0fe620cc7c640f5822600840a88085166611042dd840f0b92023c07a910b0632120423e81bd0d32468409883790d0607ec3f9411384b205440428131011e038428986090042242c45081dd067a0b74089844f08de201c09087ef022a1dec0ce425982a218240708328849310840de422b832200b4069808f04563d4c0428f6d074a1342115c08f0bd2023c0c88085042e00b41ed80f309861a0c26481fb0fbd085e01683db074a01420fdc6411eb506460698266824f0484109806a81a7062c10b808f1e9e07ec14b81270562034a093c18b042e07ec0c88ef9092a023c7a7825f045602141d290fd01e6130c09341fb842e07ea10fc60b0b9a16dc15e84b5079610f210bc02d043e182c20f818b011e085a123c4490ce610bc06f800506ed08b601682218b7e0b7a10fc02d0316023c2e68153043e03cc1d290fd098601442d6814c843f087c0568462843f023c01685cd02a63d440c58f5b0d023d7407985b90b51085e0aa805083f7062c09440d3805a062c7b3808f1e9e02147af845b08f61254201883d032208ac0e9879d1df102b622c80ac811f034c0fd82171c6211c4716802d054a023a10bc0d303f6062c716802d054a0d02069c31508e207ec069802d024a0b9419e83311bc63d9c006821e81a7085c0fd82a502a2034a10bc1fb0316085c0168f67024a064c86e83131ed21254115818b0a0e0a7c1168ef9036a088418e8f6b0a623d7a116c18b03221a047b542178ba20c541b98289042d08ae764818b1d89034e0fd80d2842f) (q (ReplayFast.packedGroup 6 0x26008800900c201e41a58bbb0a6a2e14085856101a902d60fe80ad8b8208c203cc00900c200442e18023007a158403c8533014201fc8db84a5084606540c1813703f101e60568079001102b62e1802301d60b9c0048061002200f42b080b5030a0b1c09380bf03fe02b430740bf8316129c0e181bf02360cf417280d9060a129428380bf1f92041c6fe411b82363f5c1a18dfc8237070c0df80bf890e052a05ac0090b86008c01e84b7017e14cc03f82b5094a0f5405a843880f3170c01180eb05f200f425b81fd01fe080403c868a817f170c01180eb05f200f4004806103fa017c05f801901fe013410082290b6a048c34540bf801200442e18023007a061416381270236183c2db8801017d049e03085c3004603ac17c81fd00be00f425b896100f212ba05fc0090b86008c008803d096e02fc34d867e823700242e18023007a12d425b85cd015a1852083c11b090e3aac0838eae82373bbc77581078886272c87d842681b3046c08580d580f6108a05fc185094e0b940a0833d098602fc06a82a11d5623c477540d5819a119c70840cd802600346e440bf817e004c0068360817f02fc06682a11d5223c477440cd8d021b043d9903d155a3ab44788eec817f119c3408e12815b170c16f8061004603ac17c81fd00be00f425b824f0cea035c8ac867f01b207ea037c2990c9d018617e8956801302ec00480230b8603ac173803d094e062c00880611e42053474940618012062c09380090316008c2e180eb05ce00f42538011029a070a004c0bb0012008c2e1803d002201bc03080ad1e8a09e406a85f51e9102b62fa81070a2a0f02037c06f001200d4011808b0ad501be0048035017e170c00880cd015a38a416f80230b8600f40378e6901d60b9c2538ddd090e100c75f40cd801202fc01185c301d60be417e82e7007a12dc2538011080607442e6816700be048c06684af12c1033606683c08247048c1c840cd8d02377c2438ec0817f002400880bf02fa033473485151e9103360088009019a0b6205fc0090046083c01a80bf0256022c7a440cd8012033428a81068257002401180350116041e3408f4a819b083c05fc17d017e008c0c58403042a041c0be80230b8603ac17c82fd007a0334172831100be0a9c33a82350cc1002600480bb8046170c01e84b5096e02ea094c825105a179434389f8821f110c13c873f068642fc3f9874b0255002601185c301d60b9c01e84a7002204a408781290b86008c01e800900c200440b481e10bea3aca094c5c3004600f4004806100221a040b48eb104f203542fa8eb481ab008c2e180eb05fa0f0c094863880c3008c2e1818b00c2181c0ef89c701aa16dc02685e70cf9078601185c301d60bf41aa87b32042244c80d812984660c1406b831b05c9039e01381a28103008c09440098046170c07582e7007a129c0088009021e004401185c3007a129c07582e70012039c040816901160b7c75941698046170c094c03d0227129c07582e70299039e0a68e9a8103008c2e180eb05ce00f42538011029a12cc757406f804a008c2e180eb05f20bf403740098012008c2e180eb05ce00f4253801101021a040948113029a039a094c14d1d39044e01185c301d60be417e82e7007a129c008814d015a022c70f81131d6901be0e8840300dd044e201802503a201be0b3805f049a01ba040c0230b8603ac173803d094e00440408681029a3a74073c08b05be3ad2040c0090046170c07582fd05ce00f42538011041e08141d1812905ca0c14340814d1b963ab474e8eb1080a272c176879b0d0e044a004c0230b8603ac173803d094e004410780bf00120204073810f829a3ada073c14d1d5e12cc74d40818046170c07582e7007a129c008820f00121a040a68e9d00223ac413c80230b8603ac17c82fd007a02b40458e1f1d6a0334172830515920a34040805f049e10d433a869902d21982040c0230b860202066c0230b860d34040c3a303c20a1c06b40098046170c07582f905fa00f425a84b70316041c00c806b07464514073823500120b941c4830f0073033410a400983160b7415780cd0102002401c84d5021d08d62e18023007a12dc06c8168829b053426f41e1896a12dc0f0806707a907862f981e100d508c602f80ff093508b63a5853c844b16f44a6421580720204004420d854e08540664205850e2d2c1044203861e0e12094c34d07520d3417e812883fb0d1c40c41e1855611d433041db9de2121c70941d18b9a0c442d341c39d2a1a0474941bf9dc21a0476f41bd80263a9a0c7c011037a004c0088e971d4e022c0c741bd80263a420d7c2790886194a0d2c3d907ae1064223407380b601ca0b1c01b04aa46fc3fe85f900de13a41998162834709548df87fd08362b442bd83e4818f009403d80c7039a154a0c8c0131d1d063e00990fd1d4501ce00d8255237e106c2fc84e900e505be02d816e831b110484c418783b641ea0b8c23d080a114a0a2c1bf08920fbc4e383d909821a748a686f5083a0ee40a283f482bf43f47a4415ba1fa3bca0abc1b3006d03561f78247083a271a04cc45b01a9000e00180052096110c419828d088a02620aac607089203020a6c7652109052e3408dfe82530eac1af820480df08242fc84e900dd049e3408f228247167c2bf86fc8243039c06640bb812202ea08ac2971099) (ReplayFast.packedGroup 6 0x5dc7f840558b7a00940b1403380ea052a003c007006600440298225001205ba01cc01103220e0c09384c70fbe0f8a019c02300a6001c03185bd00d200cc044820316be017c127820904de0cf45cc803780221a0c066403380660044003806900a608942de8009041e2d7c075883d00be093c4d6820900aa16f403880d503aa11dc01c403380a6001c031822500a60e6c2de803300161e9c008805300c20d2c002819b0366002c8d0830505160674341803702b500ce0298009002200ca03dc683022900ce2de806107360d2c2e380bf01aa031429385bd00d61964019406380f6014c003801b0ffa46fc2de807900c600241378111087e46fc13785bd0022058c01280d316c1018e2de80630692070412080a480f7008c0298007044a01ec0348053044a00240088b5f107a017c127808b02d23a5a045c053044a16f40048011011604a40b387a7021e3fda045c5bd0412014c11280091c16022c5ad87fb1bf501ee03485bd00a60024008806123420d2c1cd83050622017c127820904de059c1c78ac902f60a6403d8ea31dc6055c0cd4135898e1272003c5c3000d03b63d3835681b700443c74007800e031e01180ea8057110c0584007800e065c09b80db00360be417e8053002205ac02f824d093609bc274802b018e163434181411fd500ae01581c50aa5031e00880c70d0639a47598e930a2603b2063c683018e3f6c7e981af1fad031e341801302763d242499006800f036c17c82fd00a600441a591a100360e6c188805f049a126c8ac84e9018e154c003819b027204d4194859f0b6a1bf20b5c3490622169c2da8b66826f04dc0cb800901b605ac00d80111d2e05047f0416b801200440b58ea11d3e06bc751416b8222002400d819915620c1c85f822d1fed05a6009816a826f065c06d805323420c1417c82fd00120d6c00d8011049a126c137915909d2031c0bd41118036014c35d8009026e063a06dc0db02d20654088800d032e067600881aa8223003c39787a300a60444885819d0d063fac29d8fe682230be417e8053022206743418feb1fce14dc7e4419d801e1cbc3d190bf20761a0c0ce82790e2a42347a4419da00214ec8034195801210dc06d8195032f0be417e805302230eec16e811082d30044004805301b605a421b82fd23420c140cb819d0b19065e1a583ba82d3036c0cb81690022014c8d08305033a00340d5c7a70f1d067600782630f4e08f4192419781b605a40cac011032a37146e181af1b8d0656009828a82530044730898b1e69036e02981292216002400880db1fbe3a5c1938fe081b7002402981292216065406d80e3032d06667988f33035e3cd20cbc0110012059c2e985b7032e3cc40878fee832f08f4008800902ce098c182872681b7036c094417b81a62b2206dc053001200441cd834b05fa008c06a80e3017e031429380db02f506567048e011c0e06bc705417785d63b8a094c023002200240b3805321fa04a43c48fe08253014c87e80090022059c0118195001200440b38177004600440b3812901163fc2094c23d080a008c0458ff71ffa1cc409441959bf638040728e0a82d71e9c7f0416980a60d2c17e83ba82cf00340098dc0829706740d141378b222b6c2ae844c815f0c840b54053815e004409b80af0d0a014c3418515201505060098788826f04dc3ca4053a1e6014a09bc685015d049e00880b90819037606e83d481c7196447940d98056006c2e18411029e2b6c312840909fe258407140af801200442a380530b8600242fa80130046170c3c4854280f30be412840698b7a0be4129820a80a70024029806880e3172403c405380e202bc2e1816100a501e62e1802302fe103c1c38b330c4a1a742ae8659177e0364226405380221ea403c868500a50366195847c80a7170c029800f023604da03cc6850046170c004801100a6003c1b68127016611e2038c07900e202be03c80d9015d042e16f8ea281b3008c2e180090022042c2a3854f02c2262c1fb40af801201e401185c30022035406c80690022041c2e180090022151c2a78161038a0fdc00680af0eee031419e812b95fe1c845cc87650e86127a03cc00900f201a208dc0230b861e2203cc079004606dc2e1811b02561a0c08d41378d0604ae34282df2015046e03c8023036e170c004810b85be150a03cc009002201e403480af03561a0c342822b09263ada057c51902363a9c0de833b1ff501e603c80090cf602ba03cc009002201e40854127824e06aa03cc0790022041c00485c30046035406c81f7015f01a409580230b8602bc23c412b8046170c00480af09c501e6004801100f2042e034810b08ca049e341822b019a1c5208dc33f0a2e12cc85c8ea082170fdc0d5800d021e13aa083c0230b860dac1b380be80f300242e180230022035406c807900c202fc06240d9a29a14e203cc0230b8603ac17c806107b60024008833d068e017c03c84a707b20f5c22685410b4a107412780d704de01a425383d7080209ac3d9903d07c20f8c2b984e50f720f6422087f508a2125c5588629096101e601185c301d60b9c0048078818b0b940cc8197062201ec0ec40af815e031206ac69d06320f6205fc5610aca0f6203cc01100f20e0c3bb8685173209e47784079802201e405f8ea50d0a3ada05fc6830c5101e62438013173209e4704868503b5)))) (q (q (ReplayFast.packedGroup 6 0xd47d1405b802a0bc4043403580b63b5c04d85c30046064c01e8fa701d6017474084a705ce0bf40a68487006a02d46f9405b813a3eaa019c5c300b600ca04ec68308063e8a04dc0c5013a026c2d981471d02027430882b7006a13b40408f50813b00540098f5106de3a0204dc6bb0c2220047d2809b0b9a13f42d481230139026e7d685d90002425c397809b1d021e647d586311ea2008c2e180eb064600f417388050069026e397882b1f523e9404d8fa307a20dbc7d38f511f5619a413d86b1020103167d686811f5501460288414817f008c4628109089902e605c801100a3014472486811c8d02c613c80b080a3014405cc08f01570c2418a837305ca04f436d405180a202ac0498e3e815701440678e1b0316107c0558485074a390c4ce837e815702ac26684d30c8e01aa055c051019e386c0c58e3d09fa02ac7224057882e015a03bc0771f2d02be1998337041502a622484b506a5029e00e803d0d160e72052c2d31e25026e3418faa811728f459b8a9a810f09cc0fa82c90f32129c3a6818d07b102160f58390805709ec015407983da005c31f40778d063e7a008c30b0021019e020818b1efa18dc7bc40118006004400380850316099a008c06700ee1a0c0038f91002200a203bc003000e010423983c70b9e062c133840f02a614348854067800e000c0c580670022021a033c003000e062c7b68007008211cc1e3818b04ce09fc26840598616001c096400380060146003830b008100fe220840521e1000e001830b00a1000e00180670616001c0988007002203d42e68153007e3d847378f5f09263d9201fc007002203d42e68153041e00fc02c8609074a085c26888a1067a1a0c31e8b98807f001c00880f501f201641d284d10d0600fa033c011000e19ec2aa81cb0022001c07a85cd02a60fa402cc00704cd0146008841f000e083c028817d01e900fe0098e7a8007000c03e8c0f002201f410f803e8007000c1858007002203d401cd0fd074a16fc0544003800600e201fc0070aaa00fa01cc011000e00e401fc1cb01e900e6003812501f201e41348132800700e42e681530005002e1c984db069e00fc34881cd1791000e001800b0395000e00e80110016001c1b180591cfa3e3c5588a9f0f7242fc3f9874b00063dda02cc00b00b100e61108007002200e42dd8243007a12dc045830500ee019c1f5408b85c21c5c08f876680ef004400385550e5e1e8c10c828d00d6060c23a820d0241016685f881b0d0218f45cc8a410d8a3e344fc8f748073100c2e68123015e004400380390f5e016405284a30942088c26183d30802001c03b8079217e215c3a58fcb1d2a14f47ec4079802a034203bc0070d020cfc31e8b99022e049442787b2807300440038555013600440038555217e081c39085b30072129c25184a10a0e130c03b80a7084e11041e9840110ae072c7b54077800e1a0403c8f8d06b21b9a01cc0070aaa083c03b808b04c606e40e58f891bde00e47b540af8b9a19c2052c4b7027d026e04d81cb1da5026e34080791ddd022e0038555060a0b8417282e7067a43045cc8211035241142438dee80ef001c2aa8681217e1cbc81d87a300ee0c1403c8f8d12da400203cd0bf1036081c81d8007041e13b40c3805080ef0b9419e863d04d501d60a4897680e311643ef87f303e61322019c2550ffa106c0198335066603c42fe82db00ed01be34581a480c742643b1908480a7004c5cb4027883609548df80270af62ba201cc00f0e6e0baa004c5c100f2080c5af80ac800f014c00386050b82002400880230072112406e805d229a1bd411780ff0341017617c82bf05c100e6003805316be20f42e0802301d60be402f804d01fe445c22080d70466018402e82df0072018c39887f30f4e03b41bc807480c7095c8d04039800e014c5af883d0b82008c07582f900be013407f91170882035c11982df0c0a07fc0708011081a02e414c89130fe61e7c81d826d067a02244708507084e064400980391d3210146df40618b8201e45af883d015901760038053107a170401180eb05f203fc06b823300220b7c057800901c21aec0c7860503fe0db4131811b0e42392c1828ff11fc2382c7e6810b0e8613bc03084c3133100de01185c300e1001e01b801b000e014c30681ff00c6002400885c301b2017403780db053202e441b86831d563a4c7578669099e050c2208e1d00f701f4060406f8022001c029860d03fe1aec0048e911d4a32d46588ea11d3e3a8c05c82790cd20a644168837078618e4037864d0c3a08e411d837b08ba1c1c374886680bb00dc031805d0026046c00380530b86006c169836d0b86183400090830d0601d48038e51033e09e403e815101350176003805300ba00dc00d85c3034a129c004860d00c60b4c009811b1fee3ff479a81e704f21cc40a680d3105a1a3c03e81510c4100de031808b00f600dc0ce407b80c6022c00380530b86008c30681ff00260994052808901060cf403d90c0814b1a0c009811b1fb6400c77981c71c29022e00380530b86099430681ff001200440458ea11d3e370475181711d21022e004801102ce170c011808b06da046c725408b80120044029816705a6008c03e90470046170c00480eb071e0b9c094811b033e03dc77140758d06057a038ca9b11a60b441d48b8080c743cc003406181ca) (q (ReplayFast.packedGroup 6 0x182c2008fc504f20ab203ac27b0d7d0126024807a8003024403e805100023f04025807480030014746807f1e2a024403e80510026000484184df0ef6067c13c81e7012a027c05181790a0e011c4018b1f0089001604880991f6e026c00281030a3e3f0413c809d0862437204ec4bb0c56437446283d31722130c2bf8f5d095e3eec1608df8813702647db80210a3e43740a384bb055214a40d684f9088e043421d4099808e1254022406f803a01ba012c5bd0049025e0038034811f003c07d401b803605847d0401b8036023c028867b1e2a011c0228193007a044c746407384f20572012c073004a039a048cfa1031601ea047c07b00d701ac04b8e8c80d70f14035408d809200d40c58fa10b7e0b7c04684571f8902360308fb70092168401a408993fa05d427d84010046020c76e80890ff240f424783e31f6e130c0f584a4811301f44fe84a70046020c76e80890a0e197409a8fb6811310e4235822700f701847db407584423f12035c047008b1a0c3408fb68077011c01d8bbb008900ee0c98e7f094e00ec6f881851daa017602382cb090e3d3c17380c6807719ec01d8e3c808b1a047d0403b86fa12dc0c98e7f095e2c8c05382b51f36004c16780348053003c25384a9009e27f42208aff152a00043b2882b0e8200a4162826f0d1a1882014c4a9009e129c01d80290bb201147cb82fb0f910116253800f0e621fcc00090830e822bfc3b280e9007604640c58fb1004627f416285c3011a0ed4220844b04de00d4035842500f609742278f0d00a203cc022404f8196062c7a74029895203a42d7804f00520172027c4a9094e013c0c583871f5d013e25684ab094e003c000874115fe1d94346800f029200ec08c8f9b1f32008c3e489fd058a112c31a8633042610040358075009e15a40f1897a805f00bc047405f861603d201fc18b1cfe011c2e182fd118602247428091007e3a1c3408e8d012643f401a8e89009b110c058403f80be062c73f85c300920b7c056827d009a00d47448dbd08d2115c01f4091808e20f43408e8c8113008c2e1803d096e12d446185c700320c4404886a48033008c12188010b860bf401e805f003212dc127820905aa0d440358085072214ac296811d03b9010602883c50082100c72b404180a2010408c8089107a0da415b81d31cb606d404c90fd03ae13f204cc04700a2116420f818b08f63a2453981ef0d1e1a1c25a8a4511e629c2044c3a51d1206c41918e5a80830f442df80990082022204cc3d100a2026419184031cb606c472b409980a2025e22c809681130b7c74440418082024c01a404180a2116404485c304c20102044d0fd0111025e00985a08113011c044879903263a24040864b005902061918f1103260204744408983262ac47444087802200d203dc07b1f5e3a0c5588053104609bc02380d7153608cc173814d094e1f2420086890bc901ee76c8e8300f637d4265805305ce09bc0438a9b0195021e178804680f73a0c03d80cb04e6014a03dd1bf04de014a033c2e709963a0a032c681008d0126180804880c7079404740618d06011e0308f5b0046018c7df80651e26019c0c580871f3e00d403d8df7008e24dc0dd8050808f011c03d8df7001a019c043803500ca3c4c0318fbf00c23d6c76d80bf1d16041c09582cf067a2dcc028404780ce021c01a80631f7e110c03d8df7001a011a03dc067010e00d40c58f9f00ca3c4c33d805108b2018c7df84430312073c55287e90986209c5c289f90d8a3f1a03ac0af220101960328035010e019a032c06500cf3ed40308f5b0b8600247e1868521fa3f1a032c0611eb60dbc74585c300c63efc01180eb007a0b9c253803280c30184031c00904423f0a030cfbf00af00542764043880e025a004c00906163d6a018c29f0131002603380091f3e17b40048f9f013a010c789806703923a2c0048f9f0046170c01880350c1a015a018c1191f7e3a2c0c58fb50c86144c030803102fe3ee43348161030201946fb81650cee453403a406181de0142021c1c91d1600247cf80230166014414f804303ce3efa021c067001217b47cf4009808637dc01185c300ce072474580091f6a024c0758323007a00d41738f13094e01847df803384f2110c0314009808637dc2e18067092a00cc7dc80091e26029401a867b08ae014414f824b106a44fc0308fbe801312540218df700ce01ec01a84570a260f9c3f5903d0a023b6c0048089073e3efa03dc0431bee00cc03381c91d160f6c321860d02b2015e02b80130e76014c028844100f5010e1ed80230b86019c01d80431f6a026c78981c91d16003c40b83ed006a1d9442481450b8e3ee401b819f09de0b9c24c80fc8137019c0b6809b014a00d204dc0230b86115c15c800f003e3a2a021c0230b86019c0498193006a3a2c22b804280cf3f1c033805101363ed40c58f9f010e170c011803508ae02a46fb821b00863a2a054c087006a062c7cf867b1e26069c19f85170fde1dec0c990951d15019e7e3809b1f6a02a403380348153062c7cf829f0b86092c3dc883504da1b2c4d2409d838a3b6a04dc6851f8d021e049806780923efc7e380c91d16004c13c80671e2601fc299812f1731019e0648e8b0026152a02bc2791f7d012611080b70a3e01f402480df00d6015c054405d80ce3d3a01ac03506163d4201acfab0d06) (ReplayFast.packedGroup 5 0x18476c4017800600bc00480230b86001c023801f01d60b9c03080451bea3a0c16984cb1e19004600380648013000c00880090195005600380608017000c02c80030016030c03b400b8016001c027400b800e1a0c001802f1f2d00260618060800b43f403d4003802200bc023800b0072000c00482e505c200142e58014800b002400185c705ca00141a4871705c216ec0c9869f0d6e0064181400580220012004c011005e000c2dd801b0002024c01a80470326002400b802d005e09cc03c85f1005e002400b802d00f2009c74480431d0d006e0178064802f000c2de802300d203ac1888018801300bc004401580c60be409e4009831600240088f9c8013004402380110316100c76a80271f36000c13c80091e9e16f405e8e7f00261cec05c80551be200a402e4009804e062c0088f9b002a07c418285bb075e00ec73f8f0905e2023c02d801d1be1000e013818b002e004400180230b860724075803d05ce129c0178f9d1f36002473f868100020c8c0498f090066021a001c017005e0c2c0014017805e008400b8011004e014c02486810002006c22b80230b860dbc01e80eb0646129c173803f00560534787402b86de008c2e180eb06fe00fa010c0170022014c0248051053e117c34080010562009c0c580230b86024c01e847b096e022c0758b5301c61a1c5a84017805a09cc0248011004200d40138053005a005c35f821b1d0d005e0248011004200d422b802700a600b43408001064604c41b4802b01d2005c2038ba10852010417886228083009c19e82e310ba0c0c1d5836706ca19e40b9821c80570124008802d0056086c74240218092014c0088041083e0082020c02d00a21a0400080410a3609cc2618ad3122a2782020c051006a01c41c5804080a70044023404980920044027c02f008d01260138681002200bc7de8fc50092015c01640498b860202013c02700220014017c3ff015600ba013c0bb0b7e09dc0c9818b0b9a017a001c18b092a000c02740218d02006e01a83ad0001003e01381a280171a04000400580ca0006000830b1eb900060028001006a170c00d4005800a3b7403d8df900163a34007808d1f8213b47ae80230b8603ac179803c801701ec0c58fa11bf2011c0e483af1eba04147dd400580f6000401a818b1f4201ac0288005126e00840054005800200d403d818b1f4201ac028806d001500060248df9000211247e08441000a3a3413c8053142e3c54028806101423eda024c00108923f040028e8d00261cbc03087991f6e011c3188f5d0b860af403784b50109000600080491f8201f47ae80051d1a01d4023407d81220224060817500a2))) (q (ReplayFast.packedGroup 3 0x460048007005e170c0088017a1fa0002008c0030012001c0178fb11f5e003c04b8fb30cd200445a4848b10b6116c1e6401180060024003802f0b8605846fa802300a202cc7868037003e07140338ed8801f00bc00480070b86003c132800180220002007c0030012001c017800b002e053c028800f02aa012c11080611f65003e0048017029e003c003802f00a2002c2e185f50012001c017806100060024003802f1f623ebc0398fb2800b00147d940178012170c2fa80090b86007c0018009000e00bc02380170046170c0228061028a07a47d881e71d050046004802f0021005e001802f0012008c0418007002e) (q (ReplayFast.packedGroup 2 0x37d4006800f012e008c2e1803100a205fc072800a800b00bc00480070b86005a000c0030012001c01780111f6200040058faf001e025c2e18047009a1a0400240118012170c00f80030012001c0178e830026000c0048007005e0004005800f012e008c2e182df01ca3eca000c02f0012001c00880e10001) (ReplayFast.packedGroup 0 0x30b0002002401780148003000c0048007005e00147d98001004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36967 : (runProg 6 (evenMask 217) (s36967,get4 s36967 0) p36967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h21 h50 h57 h70 h73 h85 h89 h98 h104 h122 h123 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36967 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3710,(R Z7834 u122 122),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z926,Z5173,Z926,Z926⟩,⟨Z1818,(R Z5836 u127 127),Z1818,Z1818⟩,⟨Z2680,Z6856,Z2680,Z2680⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4744,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R (R Z1142 u70 70) u85 85),Z5305,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u48 Z2032 48),Z6138,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 (R u49 Z2898 49) 57),Z7219,(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨Z497,Z4870,Z497,Z497⟩,⟨(R u89 Z1341 89),Z5464,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u112 Z2285 112),Z6334,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3226,Z7406,Z3226,Z3226⟩⟩,⟨⟨Z647,(R Z5056 u127 127),Z647,Z647⟩,⟨(R u32 Z1582 32),(R Z5646 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2429 112),Z6634,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3452,Z7551,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3795,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z970,Z5200,Z970,Z970⟩,⟨Z1873,Z5869,Z1873,Z1873⟩,⟨(R (R Z2759 u50 50) u53 53),Z7068,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z309,Z4763,Z309,Z309⟩,⟨Z1167,Z5337,Z1167,Z1167⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6176,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R (R u123 (R Z3048 u121 121) 123) u127 127),Z7273,(R (R u123 (R Z3048 u121 121) 123) u127 127),(R (R u123 (R Z3048 u121 121) 123) u127 127)⟩⟩,⟨⟨Z531,Z4910,Z531,Z531⟩,⟨(R u32 Z1426 32),Z5506,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2327,Z6385,Z2327,Z2327⟩,⟨Z3319,(R Z7458 u122 122),Z3319,Z3319⟩⟩,⟨⟨Z677,(R Z5072 u127 127),Z677,Z677⟩,⟨(R u96 Z1644 96),(R Z5707 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2475 112),Z6676,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3503,Z7604,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z156,Z3830,Z156,Z156⟩,⟨Z1014,(R Z5234 u127 127),Z1014,Z1014⟩,⟨Z1924,Z5974,Z1924,Z1924⟩,⟨Z2786,Z7100,Z2786,Z2786⟩⟩,⟨⟨Z342,Z4801,Z342,Z342⟩,⟨(R u32 Z1216 32),(R Z5381 u127 127),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2185 u122 122),(R Z6222 u122 122),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3109,Z7306,Z3109,Z3109⟩⟩,⟨⟨(R Z561 u73 73),Z4942,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R Z1489 u25 25),Z5548,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2348,Z6432,Z2348,Z2348⟩,⟨Z3351,Z7478,Z3351,Z3351⟩⟩,⟨⟨Z741,Z5104,Z741,Z741⟩,⟨(R u98 Z1750 98),(R Z5751 u127 127),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2555 113),Z6757,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3579,Z7626,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z178,Z3876,Z178,Z178⟩,⟨Z1041,(R Z5267 u127 127),Z1041,Z1041⟩,⟨Z1999,(R Z6018 u122 122),Z1999,Z1999⟩,⟨(R Z2837 u127 127),Z7195,(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4820,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z5417 u127 127),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u123 Z2235 123),Z6280,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3158,Z7369,Z3158,Z3158⟩⟩,⟨⟨Z600,(R Z5028 u127 127),Z600,Z600⟩,⟨(R u96 Z1548 96),(R Z5580 u127 127),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2387 112),(R Z6592 u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3412,Z7532,Z3412,Z3412⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5140,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z5801 u127 127),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2648,Z6793,Z2648,Z2648⟩,⟨Z3652,Z7799,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3735,(R Z7847 u122 122),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z932 u81 81),Z5178,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1843,(R Z5849 u127 127),Z1843,Z1843⟩,⟨(R u113 Z2718 113),Z6864,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u6 Z261 6),Z4749,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z1146 u70 70) u85 85),(R Z5312 u127 127),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u48 Z2041 48),Z6146,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z2949 57),Z7223,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z501,Z4876,Z501,Z501⟩,⟨(R u89 Z1388 89),Z5478,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2304,Z6346,Z2304,Z2304⟩,⟨Z3235,Z7414,Z3235,Z3235⟩⟩,⟨⟨Z654,Z5060,Z654,Z654⟩,⟨(R u96 Z1603 96),Z5658,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2436 112),(R Z6641 u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3460,Z7556,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z983 u81 81),Z5211,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5875,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2770,(R Z7079 u122 122),Z2770,Z2770⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4773,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1193,Z5353,Z1193,Z1193⟩,⟨Z2146,Z6184,Z2146,Z2146⟩,⟨Z3067,Z7278,Z3067,Z3067⟩⟩,⟨⟨Z543,Z4917,Z543,Z543⟩,⟨(R u96 Z1440 96),Z5524,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2332,(R Z6392 u122 122),Z2332,Z2332⟩,⟨Z3323,Z7463,Z3323,Z3323⟩⟩,⟨⟨Z694,Z5084,Z694,Z694⟩,⟨(R u96 Z1648 96),Z5721,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2480 112),Z6688,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3510,Z7608,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z160,Z3858,Z160,Z160⟩,⟨Z1021,Z5242,Z1021,Z1021⟩,⟨(R u98 Z1956 98),Z5994,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2797,Z7106,Z2797,Z2797⟩⟩,⟨⟨Z348,Z4805,Z348,Z348⟩,⟨(R u96 Z1229 96),Z5394,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2214 u59 59),Z6234,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u57 Z3117 57),Z7313,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z567,Z4960,Z567,Z567⟩,⟨(R u89 Z1505 89),(R Z5558 u127 127),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2352 48),Z6446,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3372,(R Z7483 u122 122),Z3372,Z3372⟩⟩,⟨⟨Z748,Z5111,Z748,Z748⟩,⟨(R u98 Z1754 98),(R Z5767 u127 127),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2604 113),(R Z6761 u122 122),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3615,(R Z7773 u122 122),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z185,Z3881,Z185,Z185⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5280,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z2017,Z6102,Z2017,Z2017⟩,⟨Z2841,(R Z7199 u122 122),Z2841,Z2841⟩⟩,⟨⟨Z459,(R Z4837 u127 127),Z459,Z459⟩,⟨Z1323,Z5423,Z1323,Z1323⟩,⟨(R u48 Z2254 48),Z6294,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3176,Z7383,Z3176,Z3176⟩⟩,⟨⟨Z616,Z5039,Z616,Z616⟩,⟨(R u96 Z1558 96),(R Z5585 u127 127),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2401,Z6604,Z2401,Z2401⟩,⟨Z3427,(R Z7536 u122 122),Z3427,Z3427⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5146,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1797,Z5811,Z1797,Z1797⟩,⟨Z2664,Z6801,Z2664,Z2664⟩,⟨Z3661,Z7807,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z941,(R Z5186 u127 127),Z941,Z941⟩,⟨(R u98 Z1848 98),(R Z5859 u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2734,(R Z6875 u122 122),Z2734,Z2734⟩⟩,⟨⟨(R u6 Z266 6),Z4754,(R u6 Z266 6),(R u6 Z266 6)⟩,⟨(R u21 Z1152 21),Z5324,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u48 Z2048 48),Z6156,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,Z7258,Z2958,Z2958⟩⟩,⟨⟨(R Z507 u73 73),Z4889,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5486,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨Z2312,Z6366,Z2312,Z2312⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7419,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z664,Z5064,Z664,Z664⟩,⟨(R u32 Z1628 32),(R Z5671 u127 127),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2461 48),Z6656,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3488,(R Z7561 u122 122),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3821,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z988 u81 81),Z5223,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1906,Z5938,Z1906,Z1906⟩,⟨Z2775,Z7088,Z2775,Z2775⟩⟩,⟨⟨Z330,Z4778,Z330,Z330⟩,⟨(R Z1197 u85 85),Z5363,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2159,Z6205,Z2159,Z2159⟩,⟨(R Z3077 u59 59),Z7286,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z547,Z4923,Z547,Z547⟩,⟨(R u96 Z1450 96),Z5537,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2338,Z6416,Z2338,Z2338⟩,⟨Z3327,Z7468,Z3327,Z3327⟩⟩,⟨⟨(R Z723 u70 70),Z5093,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u96 Z1652 96),(R Z5731 u127 127),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2506 113),Z6700,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3517,Z7613,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3862,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1029,Z5258,Z1029,Z1029⟩,⟨Z1978,Z6002,Z1978,Z1978⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7167 u122 122),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z352,Z4810,Z352,Z352⟩,⟨(R u96 Z1238 96),Z5404,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2224,Z6258,Z2224,Z2224⟩,⟨Z3141,(R Z7317 u122 122),Z3141,Z3141⟩⟩,⟨⟨Z574,Z4984,Z574,Z574⟩,⟨(R u32 Z1522 32),Z5563,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2363 48),Z6574,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3385,Z7493,Z3385,Z3385⟩⟩,⟨⟨Z768,Z5124,Z768,Z768⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5784,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2614 113),Z6779,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3619,Z7781,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z189,Z3886,Z189,Z189⟩,⟨(R u21 (R u6 Z1098 6) 21),Z5289,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨Z2021,Z6110,Z2021,Z2021⟩,⟨Z2866,Z7207,Z2866,Z2866⟩⟩,⟨⟨Z475,(R Z4848 u127 127),Z475,Z475⟩,⟨Z1327,(R Z5430 u127 127),Z1327,Z1327⟩,⟨(R u48 Z2261 48),Z6316,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3182,Z7391,Z3182,Z3182⟩⟩,⟨⟨Z622,Z5044,Z622,Z622⟩,⟨(R u32 Z1573 32),(R Z5616 u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2405 48),Z6614,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3436,Z7541,Z3436,Z3436⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5152,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1801,(R Z5815 u127 127),Z1801,Z1801⟩,⟨Z2672,Z6809,Z2672,Z2672⟩,⟨Z3668,Z7819,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z5192 u127 127),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1859 98),(R Z5865 u127 127),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2754,Z7039,Z2754,Z2754⟩⟩,⟨⟨(R u6 (R Z270 u5 5) 6),Z4759,(R u6 (R Z270 u5 5) 6),(R u6 (R Z270 u5 5) 6)⟩,⟨(R u21 Z1161 21),Z5332,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u57 Z2086 57),Z6168,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u123 Z3035 123),Z7266,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z512,Z4904,Z512,Z512⟩,⟨(R u123 Z1406 123),Z5501,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2317,Z6374,Z2317,Z2317⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7454,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z669 u73 73),Z5068,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1634 32),(R Z5701 u127 127),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2468 48),(R Z6664 u122 122),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3495,Z7599,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3826,Z139,Z139⟩,⟨Z996,Z5229,Z996,Z996⟩,⟨(R Z1919 u97 97),Z5962,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2782,(R Z7092 u122 122),Z2782,Z2782⟩⟩,⟨⟨Z335,Z4785,Z335,Z335⟩,⟨(R u32 Z1209 32),Z5374,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2169,Z6212,Z2169,Z2169⟩,⟨(R Z3104 u122 122),Z7293,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z557,Z4931,Z557,Z557⟩,⟨(R u96 Z1457 96),(R Z5541 u127 127),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2342,Z6424,Z2342,Z2342⟩,⟨Z3335,Z7473,Z3335,Z3335⟩⟩,⟨⟨Z737,Z5098,Z737,Z737⟩,⟨(R u96 Z1656 96),Z5745,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2549 113),Z6748,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3524,(R Z7620 u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z174,Z3868,Z174,Z174⟩,⟨Z1037,Z5263,Z1037,Z1037⟩,⟨Z1990,Z6010,Z1990,Z1990⟩,⟨Z2832,Z7188,Z2832,Z2832⟩⟩,⟨⟨(R u6 Z357 6),Z4815,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨(R u96 Z1245 96),Z5413,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2230,Z6270,Z2230,Z2230⟩,⟨(R (R Z3154 u121 121) u127 127),Z7325,(R (R Z3154 u121 121) u127 127),(R (R Z3154 u121 121) u127 127)⟩⟩,⟨⟨Z588,(R Z5001 u127 127),Z588,Z588⟩,⟨(R u32 Z1534 32),Z5574,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2377 112),Z6584,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3394,Z7497,Z3394,Z3394⟩⟩,⟨⟨Z775,Z5133,Z775,Z775⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5791,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2628,Z6788,Z2628,Z2628⟩,⟨Z3645,Z7790,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z193,Z4736,Z193,Z193⟩,⟨(R u21 (R u6 Z1105 6) 21),(R Z5297 u127 127),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R Z2025 u104 104),Z6118,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2888,Z7211,Z2888,Z2888⟩⟩,⟨⟨(R Z481 u9 9),Z4860,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u89 Z1335 89),Z5459,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2275 112),Z6326,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3206 u122 122),Z7402,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z5050 u127 127),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1578 32),(R Z5631 u127 127),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2409 48),Z6626,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3445,Z7546,Z3445,Z3445⟩⟩,⟨⟨Z921,(R Z5164 u127 127),Z921,Z921⟩,⟨(R Z1813 u97 97),(R Z5831 u127 127),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2676,Z6817,Z2676,Z2676⟩,⟨Z3699,(R Z7824 u122 122),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R Z7837 u122 122),(R u65 Z19 65)⟩,⟨Z927,Z5175,Z927,Z927⟩,⟨Z1827,(R Z5837 u127 127),Z1827,Z1827⟩,⟨(R u113 Z2708 113),(R Z6860 u122 122),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u6 Z258 6),Z4745,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1143 u85 85),(R Z5306 u127 127),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u48 Z2035 48),Z6140,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 (R u49 Z2901 49) 57),Z7220,(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z498,Z4873,Z498,Z498⟩,⟨(R Z1359 u122 122),Z5473,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u112 Z2286 112),Z6336,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3232 u59 59),Z7407,(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩,⟨⟨Z648,Z5057,Z648,Z648⟩,⟨(R u96 Z1599 96),(R Z5649 u127 127),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2431 112),Z6636,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3454,Z7552,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3799,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z971,Z5203,Z971,Z971⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z5870 u127 127),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2764,Z7074,Z2764,Z2764⟩⟩,⟨⟨Z310,(R Z4767 u127 127),Z310,Z310⟩,⟨Z1168,Z5338,Z1168,Z1168⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6178,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R u123 (R Z3049 u121 121) 123),Z7274,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4912,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),(R Z5507 u127 127),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2328,Z6387,Z2328,Z2328⟩,⟨Z3320,Z7460,Z3320,Z3320⟩⟩,⟨⟨Z678,Z5075,Z678,Z678⟩,⟨(R u96 Z1645 96),Z5712,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2476 112),(R Z6678 u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3505,Z7605,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z157,Z3831,Z157,Z157⟩,⟨Z1015,Z5236,Z1015,Z1015⟩,⟨(R u6 Z1934 6),Z5976,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨Z2787,Z7102,Z2787,Z2787⟩⟩,⟨⟨Z344,Z4802,Z344,Z344⟩,⟨(R u32 Z1218 32),Z5386,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2189,(R Z6224 u122 122),Z2189,Z2189⟩,⟨(R u57 Z3111 57),Z7307,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z562 u73 73),Z4947,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u89 Z1498 89),(R Z5550 u127 127),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2349 48),Z6434,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3352,Z7479,Z3352,Z3352⟩⟩,⟨⟨Z742,Z5106,Z742,Z742⟩,⟨(R u98 Z1751 98),(R Z5760 u127 127),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6758,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3596,(R Z7627 u122 122),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z181,Z3878,Z181,Z181⟩,⟨(R u21 Z1044 21),Z5269,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2014,(R Z6020 u122 122),Z2014,Z2014⟩,⟨(R Z2838 u127 127),Z7196,(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z4821,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5419,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2237,(R Z6282 u122 122),Z2237,Z2237⟩,⟨Z3163,Z7379,Z3163,Z3163⟩⟩,⟨⟨Z612,Z5029,Z612,Z612⟩,⟨(R u96 Z1549 96),Z5581,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2388 112),Z6598,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3415,Z7533,Z3415,Z3415⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5143,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5807,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6797,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3654,(R Z7800 u122 122),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3741,(R Z7850 u122 122),Z35⟩,⟨(R Z933 u81 81),Z5183,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1844 u34 34),(R Z5851 u127 127),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2719 113),Z6865,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u6 Z262 6),(R Z4750 u127 127),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1147 u70 70),Z5313,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u48 Z2044 48),Z6148,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2950 57),(R Z7224 u122 122),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z504,Z4878,Z504,Z504⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5479,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨Z2307,Z6348,Z2307,Z2307⟩,⟨(R Z3236 u59 59),Z7415,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z658,Z5061,Z658,Z658⟩,⟨(R u96 Z1604 96),(R Z5662 u127 127),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2456 48),(R Z6643 u122 122),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3462,Z7557,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z984 u81 81),Z5213,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1899,Z5895,Z1899,Z1899⟩,⟨Z2772,Z7082,Z2772,Z2772⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4774,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1194,Z5359,Z1194,Z1194⟩,⟨Z2152,Z6198,Z2152,Z2152⟩,⟨Z3068,(R Z7280 u122 122),Z3068,Z3068⟩⟩,⟨⟨Z544,Z4918,Z544,Z544⟩,⟨(R u96 Z1444 96),(R Z5531 u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2333,Z6398,Z2333,Z2333⟩,⟨Z3324,Z7464,Z3324,Z3324⟩⟩,⟨⟨Z704,Z5088,Z704,Z704⟩,⟨(R u96 Z1649 96),(R Z5724 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2482 112),(R Z6690 u122 122),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3512,(R Z7609 u122 122),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z161,Z3859,Z161,Z161⟩,⟨Z1025,(R Z5246 u127 127),Z1025,Z1025⟩,⟨(R u98 Z1967 98),Z5996,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2807,Z7154,Z2807,Z2807⟩⟩,⟨⟨Z349,Z4806,Z349,Z349⟩,⟨(R u96 Z1232 96),Z5395,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2217,Z6238,Z2217,Z2217⟩,⟨(R u57 Z3118 57),Z7314,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z568,Z4961,Z568,Z568⟩,⟨(R u89 Z1511 89),Z5560,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2360 48),Z6448,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3375,Z7485,Z3375,Z3375⟩⟩,⟨⟨Z749,(R Z5114 u127 127),Z749,Z749⟩,⟨(R u98 Z1755 98),Z5775,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2605 113),Z6763,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3616,Z7775,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z186,Z3883,Z186,Z186⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5281,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z2018,Z6104,Z2018,Z2018⟩,⟨Z2847,Z7201,Z2847,Z2847⟩⟩,⟨⟨Z470,Z4840,Z470,Z470⟩,⟨Z1324,Z5426,Z1324,Z1324⟩,⟨(R u48 Z2255 48),Z6298,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3177,(R Z7385 u122 122),Z3177,Z3177⟩⟩,⟨⟨Z617,Z5040,Z617,Z617⟩,⟨(R u96 Z1559 96),(R Z5586 u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2402 48),Z6606,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3432,Z7538,Z3432,Z3432⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5147 u127 127),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1798,Z5812,Z1798,Z1798⟩,⟨Z2666,Z6802,Z2666,Z2666⟩,⟨Z3663,(R Z7812 u122 122),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3760,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z957 u3 3) u17 17),(R Z5189 u127 127),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1853,(R Z5861 u127 127),Z1853,Z1853⟩,⟨Z2748,Z6877,Z2748,Z2748⟩⟩,⟨⟨(R u6 Z267 6),Z4756,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨Z1155,Z5325,Z1155,Z1155⟩,⟨(R u48 Z2050 48),(R Z6158 u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,(R Z7262 u122 122),Z2959,Z2959⟩⟩,⟨⟨(R Z509 u73 73),(R Z4900 u127 127),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u89 Z1400 89),(R Z5487 u127 127),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2313,Z6368,Z2313,Z2313⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7420 u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z665 u73 73),Z5065,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1629 32),(R Z5679 u127 127),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2462 48),Z6658,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3489,Z7563,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z989,Z5224,Z989,Z989⟩,⟨Z1911,(R Z5942 u122 122),Z1911,Z1911⟩,⟨Z2776,Z7089,Z2776,Z2776⟩⟩,⟨⟨Z332,Z4779,Z332,Z332⟩,⟨(R Z1198 u85 85),Z5368,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2162 u34 34),Z6206,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3078,(R Z7287 u122 122),Z3078,Z3078⟩⟩,⟨⟨Z548,Z4926,Z548,Z548⟩,⟨(R u96 Z1451 96),Z5538,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2339,Z6418,Z2339,Z2339⟩,⟨Z3328,Z7469,Z3328,Z3328⟩⟩,⟨⟨Z724,Z5094,Z724,Z724⟩,⟨(R u96 Z1653 96),Z5739,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2507 113),(R Z6706 u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3519,Z7614,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3863,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1030,Z5259,Z1030,Z1030⟩,⟨Z1981,Z6004,Z1981,Z1981⟩,⟨Z2817,(R Z7171 u122 122),Z2817,Z2817⟩⟩,⟨⟨Z353,Z4811,Z353,Z353⟩,⟨(R u96 Z1241 96),Z5405,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u123 Z2227 123),Z6260,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3151,Z7319,Z3151,Z3151⟩⟩,⟨⟨Z580,Z4985,Z580,Z580⟩,⟨(R u32 Z1523 32),Z5564,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),Z6576,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3388,Z7494,Z3388,Z3388⟩⟩,⟨⟨Z771,Z5125,Z771,Z771⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z5785 u127 127),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u123 (R u113 Z2615 113) 123),Z6784,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,⟨Z3620,(R Z7784 u122 122),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z190,Z4733,Z190,Z190⟩,⟨(R u21 (R u6 Z1101 6) 21),Z5290,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨Z2022,Z6112,Z2022,Z2022⟩,⟨Z2867,Z7208,Z2867,Z2867⟩⟩,⟨⟨Z477,Z4850,Z477,Z477⟩,⟨(R Z1329 u25 25),(R Z5453 u127 127),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2269 112),Z6318,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3184,(R Z7392 u122 122),Z3184,Z3184⟩⟩,⟨⟨Z628,Z5045,Z628,Z628⟩,⟨(R u32 Z1575 32),(R Z5624 u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2406 48),Z6616,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3437,Z7542,Z3437,Z3437⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z5156 u127 127),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1809,(R Z5816 u127 127),Z1809,Z1809⟩,⟨Z2673,Z6810,Z2673,Z2673⟩,⟨Z3670,(R Z7820 u122 122),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z967,Z5193,Z967,Z967⟩,⟨(R u98 Z1860 98),Z5866,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7040,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u6 (R Z272 u5 5) 6),Z4760,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨(R u21 Z1162 21),Z5334,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u57 Z2095 57),Z6170,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u123 Z3045 123),(R Z7269 u122 122),(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨Z518,Z4905,Z518,Z518⟩,⟨(R u32 Z1419 32),Z5503,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2318,Z6378,Z2318,Z2318⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7455,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z670 u73 73),Z5069,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1636 32),Z5702,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2471 48),Z6670,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3498,Z7600,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,⟨Z998,Z5230,Z998,Z998⟩,⟨(R Z1920 u97 97),Z5964,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2783,Z7094,Z2783,Z2783⟩⟩,⟨⟨Z336,Z4790,Z336,Z336⟩,⟨(R u32 Z1210 32),Z5376,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u98 Z2171 98),Z6214,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3105,Z7299,Z3105,Z3105⟩⟩,⟨⟨Z558,Z4932,Z558,Z558⟩,⟨(R u96 Z1458 96),Z5543,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2343,Z6426,Z2343,Z2343⟩,⟨Z3337,Z7474,Z3337,Z3337⟩⟩,⟨⟨Z738,Z5100,Z738,Z738⟩,⟨(R u96 Z1657 96),(R Z5746 u127 127),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6750,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3525,Z7622,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z175,Z3873,Z175,Z175⟩,⟨Z1038,Z5264,Z1038,Z1038⟩,⟨Z1993,Z6012,Z1993,Z1993⟩,⟨(R Z2834 u127 127),Z7189,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u6 Z365 6),Z4816,(R u6 Z365 6),(R u6 Z365 6)⟩,⟨(R u96 Z1247 96),(R Z5414 u127 127),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u123 Z2231 123),Z6272,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R Z3155 u127 127),(R Z7329 u122 122),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨Z590,Z5007,Z590,Z590⟩,⟨(R u32 Z1535 32),Z5575,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2378 112),Z6586,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3395,(R Z7498 u122 122),Z3395,Z3395⟩⟩,⟨⟨Z777,(R Z5137 u127 127),Z777,Z777⟩,⟨Z1765,Z5792,Z1765,Z1765⟩,⟨Z2645,Z6789,Z2645,Z2645⟩,⟨Z3647,(R Z7791 u122 122),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4737,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u6 Z1114 6),Z5298,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R Z2026 u104 104),Z6120,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R Z2890 u104 104),(R Z7212 u122 122),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R Z483 u9 9),(R Z4867 u127 127),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u89 Z1336 89),Z5460,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u112 Z2279 112),Z6328,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3207 u122 122),Z7403,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5052,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1579 32),Z5635,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2410 48),Z6628,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3446,Z7547,Z3446,Z3446⟩⟩,⟨⟨Z922,Z5165,Z922,Z922⟩,⟨(R Z1814 u97 97),Z5832,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2677,Z6849,Z2677,Z2677⟩,⟨Z3701,Z7826,Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R Z7841 u122 122),(R u65 Z20 65)⟩,⟨(R Z930 u81 81),Z5176,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1828,(R Z5842 u127 127),Z1828,Z1828⟩,⟨(R u113 Z2712 113),Z6862,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u6 Z259 6),Z4746,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R (R Z1144 u70 70) u85 85),(R Z5309 u127 127),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u48 Z2038 48),Z6142,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7221,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z499,Z4874,Z499,Z499⟩,⟨Z1360,Z5476,Z1360,Z1360⟩,⟨(R u112 Z2287 112),(R Z6338 u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3233 u59 59),(R Z7408 u122 122),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z652,Z5058,Z652,Z652⟩,⟨(R u96 Z1600 96),(R Z5651 u127 127),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2432 112),Z6638,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3456,Z7553,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z972,Z5208,Z972,Z972⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z5871 u127 127),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2768,Z7075,Z2768,Z2768⟩⟩,⟨⟨Z320,Z4768,Z320,Z320⟩,⟨Z1181,(R Z5339 u127 127),Z1181,Z1181⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6180,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R (R u123 (R Z3051 u121 121) 123) u127 127),(R Z7275 u122 122),(R (R u123 (R Z3051 u121 121) 123) u127 127),(R (R u123 (R Z3051 u121 121) 123) u127 127)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4915,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),(R Z5508 u127 127),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2329,Z6388,Z2329,Z2329⟩,⟨Z3321,Z7461,Z3321,Z3321⟩⟩,⟨⟨(R u6 Z679 6),Z5077,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u96 Z1646 96),Z5714,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2477 112),(R Z6680 u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3506,Z7606,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z158,Z3832,Z158,Z158⟩,⟨Z1018,Z5239,Z1018,Z1018⟩,⟨(R Z1945 u34 34),Z5978,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2795,Z7103,Z2795,Z2795⟩⟩,⟨⟨Z345,Z4803,Z345,Z345⟩,⟨(R u32 Z1219 32),(R Z5389 u127 127),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2198,Z6230,Z2198,Z2198⟩,⟨(R u57 Z3112 57),Z7311,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z564 u73 73),Z4948,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u89 Z1499 89),Z5555,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2350 48),Z6436,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3357,(R Z7480 u122 122),Z3357,Z3357⟩⟩,⟨⟨Z745,Z5107,Z745,Z745⟩,⟨(R u98 Z1752 98),Z5764,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2602 113),Z6759,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3613,Z7629,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z183,Z3879,Z183,Z183⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5272,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z2015,Z6026,Z2015,Z2015⟩,⟨(R Z2839 u127 127),Z7197,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R Z404 u104 104),Z4822,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5420,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2243 48),(R Z6284 u122 122),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3165,(R Z7380 u122 122),Z3165,Z3165⟩⟩,⟨⟨Z613,Z5031,Z613,Z613⟩,⟨(R u96 Z1556 96),Z5582,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2389 112),Z6600,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3417,Z7534,Z3417,Z3417⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5144,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5809,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6798,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3656,Z7802,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3756,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z934 u81 81),Z5184,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u98 Z1846 98),(R Z5852 u127 127),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2724 113),(R Z6866 u122 122),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u6 Z263 6),Z4751,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1148,Z5317,Z1148,Z1148⟩,⟨(R u48 Z2045 48),Z6152,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2952 57),Z7226,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z505,(R Z4882 u127 127),Z505,Z505⟩,⟨(R u89 Z1397 89),(R Z5480 u127 127),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2308,Z6350,Z2308,Z2308⟩,⟨Z3264,Z7416,Z3264,Z3264⟩⟩,⟨⟨Z659,Z5062,Z659,Z659⟩,⟨(R u96 Z1606 96),Z5668,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2457 48),(R Z6644 u122 122),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3463,(R Z7558 u122 122),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3817,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z985 u81 81),Z5217,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1901,Z5919,Z1901,Z1901⟩,⟨Z2773,Z7086,Z2773,Z2773⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4775,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1195 u85 85),Z5360,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2155,Z6200,Z2155,Z2155⟩,⟨(R Z3074 u59 59),Z7282,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z545,(R Z4920 u127 127),Z545,Z545⟩,⟨(R u96 Z1445 96),Z5532,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2334,Z6400,Z2334,Z2334⟩,⟨Z3325,(R Z7465 u122 122),Z3325,Z3325⟩⟩,⟨⟨(R Z719 u70 70),Z5091,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u96 Z1650 96),Z5727,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2483 112),(R Z6692 u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3514,Z7611,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3860,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1027,Z5247,Z1027,Z1027⟩,⟨(R (R Z1974 u70 70) u104 104),Z5998,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7155 u122 122),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z350,Z4807,Z350,Z350⟩,⟨(R u96 Z1235 96),(R Z5396 u127 127),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u123 Z2218 123),Z6242,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨Z3121,Z7315,Z3121,Z3121⟩⟩,⟨⟨Z569,Z4971,Z569,Z569⟩,⟨(R Z1516 u85 85),Z5561,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2361 48),Z6570,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3378,(R Z7487 u122 122),Z3378,Z3378⟩⟩,⟨⟨Z761,Z5116,Z761,Z761⟩,⟨(R u98 Z1756 98),Z5776,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u123 (R u113 Z2612 113) 123),Z6764,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,⟨Z3617,Z7778,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z187,Z3884,Z187,Z187⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5287,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z2019,Z6106,Z2019,Z2019⟩,⟨Z2864,Z7202,Z2864,Z2864⟩⟩,⟨⟨Z471,Z4843,Z471,Z471⟩,⟨Z1325,Z5427,Z1325,Z1325⟩,⟨(R u48 Z2259 48),Z6300,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3180,Z7387,Z3180,Z3180⟩⟩,⟨⟨Z618,(R Z5041 u127 127),Z618,Z618⟩,⟨(R u96 Z1560 96),(R Z5597 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2403 48),Z6608,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3433,Z7539,Z3433,Z3433⟩⟩,⟨⟨Z883,Z5148,Z883,Z883⟩,⟨Z1799,(R Z5813 u127 127),Z1799,Z1799⟩,⟨Z2669,(R Z6803 u122 122),Z2669,Z2669⟩,⟨Z3665,(R Z7816 u122 122),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3761,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5190,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1854,(R Z5862 u127 127),Z1854,Z1854⟩,⟨Z2749,(R Z6878 u122 122),Z2749,Z2749⟩⟩,⟨⟨(R u6 (R Z268 u5 5) 6),Z4757,(R u6 (R Z268 u5 5) 6),(R u6 (R Z268 u5 5) 6)⟩,⟨(R u21 Z1159 21),Z5329,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2083,(R Z6160 u122 122),Z2083,Z2083⟩,⟨Z2962,Z7264,Z2962,Z2962⟩⟩,⟨⟨(R Z510 u73 73),(R Z4902 u127 127),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5494,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨Z2314,Z6370,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7422,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z666 u73 73),Z5066,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1632 32),(R Z5686 u127 127),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2465 48),Z6660,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3491,(R Z7565 u122 122),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3824,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z992,Z5225,Z992,Z992⟩,⟨Z1912,Z5958,Z1912,Z1912⟩,⟨Z2780,Z7090,Z2780,Z2780⟩⟩,⟨⟨Z333,(R Z4783 u127 127),Z333,Z333⟩,⟨Z1199,Z5369,Z1199,Z1199⟩,⟨(R u98 Z2164 98),Z6207,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u123 Z3086 123),Z7289,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨Z555,Z4927,Z555,Z555⟩,⟨(R u96 Z1452 96),Z5539,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2340,Z6420,Z2340,Z2340⟩,⟨Z3331,Z7470,Z3331,Z3331⟩⟩,⟨⟨Z735,Z5096,Z735,Z735⟩,⟨(R u96 Z1654 96),Z5743,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2511 113),(R Z6708 u122 122),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3521,(R Z7615 u122 122),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z172,Z3864,Z172,Z172⟩,⟨Z1031,Z5260,Z1031,Z1031⟩,⟨Z1988,Z6006,Z1988,Z1988⟩,⟨Z2823,Z7173,Z2823,Z2823⟩⟩,⟨⟨(R u6 Z354 6),(R Z4812 u127 127),(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R u96 Z1242 96),Z5406,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2228,Z6262,Z2228,Z2228⟩,⟨(R (R Z3152 u121 121) u127 127),Z7323,(R (R Z3152 u121 121) u127 127),(R (R Z3152 u121 121) u127 127)⟩⟩,⟨⟨Z581,Z4988,Z581,Z581⟩,⟨(R u32 Z1532 32),(R Z5565 u127 127),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2375 112),Z6580,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3392,Z7495,Z3392,Z3392⟩⟩,⟨⟨Z773,Z5127,Z773,Z773⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5787 u127 127),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u123 (R u113 Z2616 113) 123),Z6785,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,⟨Z3642,Z7786,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z191,Z4734,Z191,Z191⟩,⟨(R u21 Z1102 21),(R Z5291 u127 127),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2023,Z6114,Z2023,Z2023⟩,⟨Z2873,Z7209,Z2873,Z2873⟩⟩,⟨⟨Z478,Z4854,Z478,Z478⟩,⟨(R Z1330 u25 25),Z5455,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2273 112),Z6320,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3192,(R Z7396 u122 122),Z3192,Z3192⟩⟩,⟨⟨Z634,(R Z5046 u127 127),Z634,Z634⟩,⟨(R u32 Z1576 32),Z5625,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2407 48),(R Z6618 u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3439,(R Z7543 u122 122),Z3439,Z3439⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5157,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1810,Z5823,Z1810,Z1810⟩,⟨Z2674,Z6811,Z2674,Z2674⟩,⟨Z3672,Z7822,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3793,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z968,Z5194,Z968,Z968⟩,⟨(R Z1869 u104 104),(R Z5867 u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7050 u122 122),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z300,Z4761,Z300,Z300⟩,⟨(R u21 Z1163 21),Z5335,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6172,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R u123 (R Z3046 u121 121) 123) u127 127),Z7271,(R (R u123 (R Z3046 u121 121) 123) u127 127),(R (R u123 (R Z3046 u121 121) 123) u127 127)⟩⟩,⟨⟨Z519,Z4906,Z519,Z519⟩,⟨(R u32 Z1420 32),Z5504,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2319,Z6380,Z2319,Z2319⟩,⟨Z3317,Z7456,Z3317,Z3317⟩⟩,⟨⟨Z671,Z5070,Z671,Z671⟩,⟨(R u32 Z1639 32),(R Z5704 u127 127),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2472 112),Z6672,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3500,Z7601,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z152,Z3828,Z152,Z152⟩,⟨Z999,Z5231,Z999,Z999⟩,⟨(R Z1922 u97 97),Z5966,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2784,Z7098,Z2784,Z2784⟩⟩,⟨⟨Z340,Z4791,Z340,Z340⟩,⟨(R u32 Z1212 32),Z5378,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u98 Z2177 98),Z6218,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u57 Z3106 57),Z7302,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z559 u73 73),Z4937,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1466,Z5545,Z1466,Z1466⟩,⟨Z2344,Z6428,Z2344,Z2344⟩,⟨Z3339,Z7475,Z3339,Z3339⟩⟩,⟨⟨Z739,(R Z5101 u127 127),Z739,Z739⟩,⟨(R u96 Z1658 96),Z5748,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2552 113),Z6751,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3564,Z7623,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z176,Z3874,Z176,Z176⟩,⟨Z1039,Z5265,Z1039,Z1039⟩,⟨Z1994,Z6014,Z1994,Z1994⟩,⟨(R Z2835 u127 127),Z7193,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u6 Z366 6),Z4817,(R u6 Z366 6),(R u6 Z366 6)⟩,⟨(R u89 Z1281 89),Z5415,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u123 Z2232 123),Z6274,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R Z3156 u121 121),Z7331,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z591,Z5008,Z591,Z591⟩,⟨(R u96 Z1546 96),(R Z5576 u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2385 112),Z6588,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3397,Z7500,Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5138,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1770,Z5794,Z1770,Z1770⟩,⟨Z2646,(R Z6790 u122 122),Z2646,Z2646⟩,⟨Z3649,(R Z7795 u122 122),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4742,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1134,Z5303,Z1134,Z1134⟩,⟨(R Z2027 u104 104),Z6134,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2891 u104 104),Z7214,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R Z484 u9 9),Z4868,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u89 Z1338 89),Z5462,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2280 112),Z6330,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3208,Z7404,Z3208,Z3208⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z5053 u127 127),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1580 32),Z5636,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2411 48),Z6630,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3447,Z7548,Z3447,Z3447⟩⟩,⟨⟨Z923,Z5168,Z923,Z923⟩,⟨(R Z1815 u97 97),Z5833,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2678,(R Z6853 u122 122),Z2678,Z2678⟩,⟨Z3703,(R Z7827 u122 122),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R Z7843 u122 122),(R u65 Z24 65)⟩,⟨(R Z931 u81 81),(R Z5177 u127 127),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1839 u34 34),(R Z5846 u127 127),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2713 113),Z6863,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u6 Z260 6),Z4747,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R (R Z1145 u70 70) u85 85),(R Z5311 u127 127),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u48 Z2039 48),Z6144,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2947 57),Z7222,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z500,(R Z4875 u127 127),Z500,Z500⟩,⟨(R (R Z1386 u25 25) u59 59),Z5477,(R (R Z1386 u25 25) u59 59),(R (R Z1386 u25 25) u59 59)⟩,⟨Z2295,(R Z6340 u122 122),Z2295,Z2295⟩,⟨(R Z3234 u59 59),Z7410,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z653,Z5059,Z653,Z653⟩,⟨(R u96 Z1601 96),(R Z5652 u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2434 112),Z6640,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3458,(R Z7554 u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z979,Z5210,Z979,Z979⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z5872 u127 127),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2769,Z7078,Z2769,Z2769⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4769,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1184,Z5345,Z1184,Z1184⟩,⟨Z2136,Z6182,Z2136,Z2136⟩,⟨Z3066,Z7277,Z3066,Z3066⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4916,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5523,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2331,(R Z6390 u122 122),Z2331,Z2331⟩,⟨Z3322,Z7462,Z3322,Z3322⟩⟩,⟨⟨(R u6 Z680 6),Z5083,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u96 Z1647 96),Z5720,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2479 112),Z6686,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3509,Z7607,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,⟨Z1019,Z5240,Z1019,Z1019⟩,⟨(R u98 Z1955 98),Z5980,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2796,(R Z7104 u122 122),Z2796,Z2796⟩⟩,⟨⟨Z347,Z4804,Z347,Z347⟩,⟨(R u32 Z1221 32),Z5393,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2204,Z6232,Z2204,Z2204⟩,⟨Z3115,Z7312,Z3115,Z3115⟩⟩,⟨⟨Z565,Z4957,Z565,Z565⟩,⟨(R u89 Z1504 89),Z5557,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2351 48),(R Z6440 u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3359,Z7482,Z3359,Z3359⟩⟩,⟨⟨Z747,Z5110,Z747,Z747⟩,⟨(R u98 Z1753 98),Z5765,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6760,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,⟨Z3614,(R Z7631 u122 122),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z184,Z3880,Z184,Z184⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5277,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2016,Z6028,Z2016,Z2016⟩,⟨Z2840,Z7198,Z2840,Z2840⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z4831,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨Z1307,Z5422,Z1307,Z1307⟩,⟨(R u48 Z2248 48),Z6290,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3175,Z7382,Z3175,Z3175⟩⟩,⟨⟨Z614,(R Z5035 u127 127),Z614,Z614⟩,⟨(R u96 Z1557 96),(R Z5583 u127 127),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2390 112),Z6602,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3424,Z7535,Z3424,Z3424⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5145,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1796,(R Z5810 u127 127),Z1796,Z1796⟩,⟨Z2660,Z6799,Z2660,Z2660⟩,⟨Z3658,(R Z7805 u122 122),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,Z5185,Z936,Z936⟩,⟨(R u98 Z1847 98),Z5857,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2731 u85 85),Z6868,(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨(R u6 Z265 6),Z4753,(R u6 Z265 6),(R u6 Z265 6)⟩,⟨(R u21 Z1149 21),Z5318,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2047 48),Z6154,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2953 57),Z7257,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z506 u73 73),(R Z4888 u127 127),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u89 Z1398 89),Z5484,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2310,Z6352,Z2310,Z2310⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7418,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z660,Z5063,Z660,Z660⟩,⟨(R u32 Z1627 32),Z5669,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2458 48),Z6652,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3464,Z7560,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3820,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z986 u81 81),Z5220,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1905,Z5930,Z1905,Z1905⟩,⟨Z2774,Z7087,Z2774,Z2774⟩⟩,⟨⟨Z329,Z4776,Z329,Z329⟩,⟨(R Z1196 u85 85),(R Z5362 u127 127),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2158 u34 34),Z6202,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z3075 u59 59),(R Z7284 u122 122),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z546,Z4922,Z546,Z546⟩,⟨(R u96 Z1446 96),Z5534,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2335,Z6414,Z2335,Z2335⟩,⟨Z3326,Z7467,Z3326,Z3326⟩⟩,⟨⟨(R Z721 u70 70),Z5092,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1651 96),Z5730,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 (R Z2487 u104 104) 112),Z6698,(R u112 (R Z2487 u104 104) 112),(R u112 (R Z2487 u104 104) 112)⟩,⟨Z3515,Z7612,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3861,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1028,Z5253,Z1028,Z1028⟩,⟨Z1977,Z6000,Z1977,Z1977⟩,⟨(R (R Z2810 u51 51) u53 53),Z7157,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z351,Z4808,Z351,Z351⟩,⟨(R u96 Z1236 96),Z5399,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u123 Z2223 123),Z6244,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u57 Z3124 57),Z7316,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z573,Z4974,Z573,Z573⟩,⟨(R u32 Z1521 32),Z5562,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2362 48),Z6572,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3384,Z7492,Z3384,Z3384⟩⟩,⟨⟨Z765,Z5120,Z765,Z765⟩,⟨(R u98 Z1757 98),Z5777,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u113 Z2613 113),Z6765,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3618,(R Z7779 u122 122),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z188,Z3885,Z188,Z188⟩,⟨Z1095,Z5288,Z1095,Z1095⟩,⟨Z2020,Z6108,Z2020,Z2020⟩,⟨Z2865,Z7206,Z2865,Z2865⟩⟩,⟨⟨Z472,Z4844,Z472,Z472⟩,⟨Z1326,Z5429,Z1326,Z1326⟩,⟨(R u48 Z2260 48),Z6314,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3181,(R Z7389 u122 122),Z3181,Z3181⟩⟩,⟨⟨Z621,Z5043,Z621,Z621⟩,⟨(R u96 Z1561 96),Z5610,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2404 48),Z6612,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3434,Z7540,Z3434,Z3434⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5149,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1800,Z5814,Z1800,Z1800⟩,⟨Z2671,Z6805,Z2671,Z2671⟩,⟨Z3666,Z7818,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3762,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z5191 u127 127),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1858 98),Z5864,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2750,(R Z6882 u122 122),Z2750,Z2750⟩⟩,⟨⟨(R u6 (R Z269 u5 5) 6),Z4758,(R u6 (R Z269 u5 5) 6),(R u6 (R Z269 u5 5) 6)⟩,⟨(R u21 Z1160 21),Z5330,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2084,Z6166,Z2084,Z2084⟩,⟨Z2965,Z7265,Z2965,Z2965⟩⟩,⟨⟨Z511,(R Z4903 u127 127),Z511,Z511⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5499,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨Z2315,Z6372,Z2315,Z2315⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7453,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z667 u73 73),Z5067,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1633 32),(R Z5692 u127 127),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2466 48),(R Z6662 u122 122),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3493,Z7598,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3825,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z993,Z5227,Z993,Z993⟩,⟨(R Z1918 u97 97),Z5960,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2781,Z7091,Z2781,Z2781⟩⟩,⟨⟨Z334,Z4784,Z334,Z334⟩,⟨(R Z1200 u85 85),Z5370,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u98 Z2167 98),Z6210,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u123 Z3087 123),(R Z7291 u122 122),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z556,Z4929,Z556,Z556⟩,⟨(R u96 Z1456 96),Z5540,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2341,Z6422,Z2341,Z2341⟩,⟨Z3333,(R Z7471 u122 122),Z3333,Z3333⟩⟩,⟨⟨Z736,Z5097,Z736,Z736⟩,⟨(R u96 Z1655 96),Z5744,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z6734,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3522,Z7617,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z173,Z3866,Z173,Z173⟩,⟨Z1036,Z5261,Z1036,Z1036⟩,⟨Z1989,Z6008,Z1989,Z1989⟩,⟨Z2829,Z7175,Z2829,Z2829⟩⟩,⟨⟨(R u6 Z356 6),Z4814,(R u6 Z356 6),(R u6 Z356 6)⟩,⟨(R u96 Z1244 96),Z5412,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u123 Z2229 123),Z6266,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R (R Z3153 u121 121) u127 127),Z7324,(R (R Z3153 u121 121) u127 127),(R (R Z3153 u121 121) u127 127)⟩⟩,⟨⟨Z586,Z4989,Z586,Z586⟩,⟨(R u32 Z1533 32),Z5573,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2376 112),Z6582,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3393,Z7496,Z3393,Z3393⟩⟩,⟨⟨Z774,Z5132,Z774,Z774⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5788 u127 127),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2617 113),Z6786,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3644,(R Z7788 u122 122),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z192,Z4735,Z192,Z192⟩,⟨(R u21 (R u6 Z1103 6) 21),Z5296,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R Z2024 u104 104),Z6116,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2887 u104 104),Z7210,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z480 u9 9),Z4859,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1333,Z5456,Z1333,Z1333⟩,⟨(R u112 Z2274 112),Z6322,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3193,Z7398,Z3193,Z3193⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5047,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1577 32),Z5628,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2408 48),(R Z6620 u122 122),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3443,Z7545,Z3443,Z3443⟩⟩,⟨⟨Z920,Z5160,Z920,Z920⟩,⟨(R Z1812 u97 97),Z5830,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2675,(R Z6815 u122 122),Z2675,Z2675⟩,⟨Z3680,Z7823,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3794,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,Z5197,Z969,Z969⟩,⟨Z1871,(R Z5868 u127 127),Z1871,Z1871⟩,⟨(R (R Z2757 u50 50) u53 53),Z7052,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z308,Z4762,Z308,Z308⟩,⟨(R u21 Z1164 21),Z5336,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2110,Z6174,Z2110,Z2110⟩,⟨(R (R u123 (R Z3047 u121 121) 123) u127 127),Z7272,(R (R u123 (R Z3047 u121 121) 123) u127 127),(R (R u123 (R Z3047 u121 121) 123) u127 127)⟩⟩,⟨⟨Z522,Z4907,Z522,Z522⟩,⟨(R u32 Z1425 32),(R Z5505 u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2326,Z6384,Z2326,Z2326⟩,⟨Z3318,Z7457,Z3318,Z3318⟩⟩,⟨⟨(R u6 Z676 6),Z5071,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u32 Z1642 32),(R Z5706 u127 127),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),Z6674,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3501,(R Z7602 u122 122),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z154,Z3829,Z154,Z154⟩,⟨Z1005,Z5233,Z1005,Z1005⟩,⟨(R Z1923 u97 97),Z5970,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2785,Z7099,Z2785,Z2785⟩⟩,⟨⟨Z341,Z4799,Z341,Z341⟩,⟨(R u32 Z1215 32),Z5380,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u98 Z2180 98),Z6220,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3108,(R Z7304 u122 122),Z3108,Z3108⟩⟩,⟨⟨(R Z560 u73 73),Z4939,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u21 Z1486 21),Z5547,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2345,Z6430,Z2345,Z2345⟩,⟨Z3341,(R Z7476 u122 122),Z3341,Z3341⟩⟩,⟨⟨Z740,Z5103,Z740,Z740⟩,⟨(R u98 Z1749 98),(R Z5749 u127 127),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6756,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3566,(R Z7624 u122 122),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z177,Z3875,Z177,Z177⟩,⟨Z1040,Z5266,Z1040,Z1040⟩,⟨Z1996,Z6016,Z1996,Z1996⟩,⟨Z2836,Z7194,Z2836,Z2836⟩⟩,⟨⟨Z378,Z4818,Z378,Z378⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R Z5416 u127 127),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2233,Z6278,Z2233,Z2233⟩,⟨(R (R Z3157 u121 121) u127 127),(R Z7367 u122 122),(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩⟩,⟨⟨Z593,Z5016,Z593,Z593⟩,⟨(R u96 Z1547 96),Z5577,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2386 112),(R Z6590 u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3399,Z7531,Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5139,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z5795 u127 127),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2647,Z6792,Z2647,Z2647⟩,⟨Z3651,Z7798,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4743,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1139,Z5304,Z1139,Z1139⟩,⟨(R Z2028 u104 104),Z6136,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2892 u104 104),Z7218,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z496,Z4869,Z496,Z496⟩,⟨(R u89 Z1339 89),(R Z5463 u127 127),(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2281 112),Z6332,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3210 u122 122),Z7405,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z646,(R Z5055 u127 127),Z646,Z646⟩,⟨(R u32 Z1581 32),(R Z5637 u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2428 112),Z6632,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3451,(R Z7549 u122 122),Z3451,Z3451⟩⟩,⟨⟨Z924,(R Z5171 u127 127),Z924,Z924⟩,⟨(R Z1817 u97 97),(R Z5834 u127 127),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2679,Z6855,Z2679,Z2679⟩,⟨Z3708,Z7829,Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36967 ok36967)
