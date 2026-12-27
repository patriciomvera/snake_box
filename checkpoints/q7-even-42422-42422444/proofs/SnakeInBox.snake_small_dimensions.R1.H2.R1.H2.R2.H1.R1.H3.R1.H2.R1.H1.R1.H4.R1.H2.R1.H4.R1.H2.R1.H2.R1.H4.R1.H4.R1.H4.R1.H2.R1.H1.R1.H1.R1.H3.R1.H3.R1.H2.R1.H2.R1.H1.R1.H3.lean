import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s35526 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3440993) (lf 7231925402294775332890) (lf 1138821)) (node (lf 1089973376620331187) (lf 7600869293167915466782) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 61029271330891) (lf 9298140911126400680014) (lf 61029271330891) (lf 61029271330891)) (node (lf 136905372803273) (lf 76968229961736) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927828394321764490) (lf 1144052856904466556) (lf 1099005860212703268) (lf 927828394321764490)) (node (lf 67624059232283) (lf 9371927866530652176424) (lf 67624059232283) (lf 67624059232283)) (node (lf 64327135158341) (lf 141304022384648) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 1044942872669356040) (lf 16846315731) (lf 16846315731))) (node (node (lf 120407194837147) (lf 7379409281792660979736) (lf 8781596046065551425610) (lf 120407194837147)) (node (lf 1056831) (lf 8043618181331607306286) (lf 1056831) (lf 1056831)) (node (lf 14564368537) (lf 1098966829697499156) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 9224254819355742208012) (lf 2056315) (lf 2056315))) (node (node (lf 57727649128485) (lf 6862999529118679597084) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135164195684672269221896) (lf 7527172404258653405242) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6376087583) (lf 891810593559330866) (lf 6376087583) (lf 6376087583)) (node (lf 2105593) (lf 7748542316153569624078) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40134926016521) (lf 3375485) (lf 9002902905366661087258) (lf 40134926016521)) (node (lf 134702322573461) (lf 8855274911780210950174) (lf 134702322573461) (lf 134702322573461)) (node (lf 131406606491847) (lf 9150666042126304673878) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389238829) (lf 909805195020582920) (lf 8389238829) (lf 8389238829))) (node (node (lf 7674638256168252850316) (lf 6641539514444890226704) (lf 7453376416366379712562) (lf 7674638256168252850316)) (node (lf 138001260109979) (lf 9150395803058917769260) (lf 138001260109979) (lf 138001260109979)) (node (lf 134704738771093) (lf 1157540562351046668) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104933028053) (lf 1099009158747635720) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85837127663781805736280076) (lf 9371765728147973521432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1450145) (lf 9298276001523035996206) (lf 1450145) (lf 1450145)) (node (lf 67626072694811) (lf 891797397272313882) (lf 67626072694811) (lf 67626072694811)) (node (lf 138004481663163) (lf 9224470992137856385036) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 499757) (lf 8043618171436002656284) (lf 499757) (lf 499757)) (node (lf 49483258363979) (lf 9298122885732774887482) (lf 49483258363979) (lf 49483258363979)) (node (lf 17114587295) (lf 1044942876494856260) (lf 17114587295) (lf 17114587295)) (node (lf 3424537) (lf 9076491719979493965844) (lf 3424537) (lf 3424537)))) (node (node (node (lf 86321394720907) (lf 878288799225069596) (lf 945853783786012708) (lf 86321394720907)) (node (lf 1515703) (lf 9298140884738121613342) (lf 1515703) (lf 1515703)) (node (lf 7583965257) (lf 88520619204628) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735759) (lf 1125981278890524680) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108525670533) (lf 8043555114444149587984) (lf 8781695112063214223410) (lf 117108525670533)) (node (lf 8389107741) (lf 8855337969871575646252) (lf 8389107741) (lf 8389107741)) (node (lf 12618104422856315822150) (lf 1157522970298957838) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 69827109511223) (lf 5682263784414951669772) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 52228882915343) (lf 6641539521041959993372) (lf 52228882915343) (lf 52228882915343)) (node (lf 112713432342661) (lf 7822338320538517733428) (lf 112713432342661) (lf 112713432342661)) (node (lf 120410684874907) (lf 141299189956644) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245757) (lf 8559982882616152113166) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 16040468655) (lf 8855401011470265925660) (lf 16040468655) (lf 16040468655)) (node (lf 8634058124478159274122) (lf 9150512912042392404040) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2105565) (lf 1157559257941311558) (lf 2105565) (lf 2105565)) (node (lf 3359023) (lf 7748515297854340235284) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7527046286980976582794) (lf 1116999922052169780) (lf 1071965570347876388) (lf 7527046286980976582794)) (node (lf 8120639529) (lf 8855274917277769089064) (lf 8120639529) (lf 8120639529)) (node (lf 5772050515) (lf 10804822024) (lf 5772050515) (lf 5772050515)) (node (lf 7584161873) (lf 130849265975304) (lf 7584161873) (lf 7584161873))) (node (node (lf 14362787998) (lf 9298077826646756917264) (lf 9224281871739832057924) (lf 14362787998)) (node (lf 8523341879) (lf 9371900847131911159852) (lf 8523341879) (lf 8523341879)) (node (lf 5973401685) (lf 801729254290505748) (lf 5973401685) (lf 5973401685)) (node (lf 1144050111280234678) (lf 945832893064970252) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 270353) (lf 6420241642551826022428) (lf 270353) (lf 270353)) (node (lf 5839069255) (lf 9372080995515052818484) (lf 5839069255) (lf 5839069255)) (node (lf 8389369933) (lf 127552006717476) (lf 8389369933) (lf 8389369933)) (node (lf 140204578889967) (lf 7453286324582622838798) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 11879702673) (lf 8043555122140730982430) (lf 11879702673) (lf 11879702673)) (node (lf 121509793849485) (lf 8855392030659290234956) (lf 121509793849485) (lf 121509793849485)) (node (lf 15638241477) (lf 1157562557281550418) (lf 15638241477) (lf 15638241477)) (node (lf 3522881) (lf 9224317874148572020756) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 10000375941) (lf 3539297) (lf 8781451904489196240922) (lf 10000375941)) (node (lf 1482805) (lf 9150395795362336374814) (lf 1482805) (lf 1482805)) (node (lf 61028197523471) (lf 9372026966613175435342) (lf 61028197523471) (lf 61028197523471)) (node (lf 1117024664621449416) (lf 909804095508938760) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1187857) (lf 9297843639466133225488) (lf 1108016358136594468) (lf 1187857)) (node (lf 67624193450011) (lf 9298275998224501112872) (lf 67624193450011) (lf 67624193450011)) (node (lf 102762089264516544363790356) (lf 1157506477490077708) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 909835981346619400) (lf 2007157) (lf 2007157))) (node (node (lf 120407194820747) (lf 9150296712871999160344) (lf 9224444004624952574026) (lf 120407194820747)) (node (lf 1564861) (lf 7600959373956556062766) (lf 1564861) (lf 1564861)) (node (lf 1794139) (lf 1125988427461771284) (lf 1794139) (lf 1794139)) (node (lf 69827243499579) (lf 8781541968785162420236) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 15637815465) (lf 8043591149838238384156) (lf 15637815465) (lf 15637815465)) (node (lf 119310502125765) (lf 8043699252721969889338) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523604047) (lf 1157540564901183538) (lf 8523604047) (lf 8523604047)) (node (lf 3482023) (lf 8560235084195285319694) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13624254603) (lf 3473789) (lf 9002956948562189631514) (lf 13624254603)) (node (lf 9002857885867424759956) (lf 8043681222930297585694) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191291231262545068174) (lf 9372081014206750490710) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8322121772) (lf 1098956382188716040) (lf 8322121772) (lf 8322121772))) (node (node (lf 29139004497941) (lf 8043492064049366286352) (lf 9002902918560800620594) (lf 29139004497941)) (node (lf 1126004373065261210) (lf 9371765739143089799212) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9003002018649834406084) (lf 1157559254048997388) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461525) (lf 1126035154961088520) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 121506572230805) (lf 9297996766251510611992) (lf 121506572230805) (lf 121506572230805)) (node (lf 1614019) (lf 9150404814656219037748) (lf 1614019) (lf 1614019)) (node (lf 104576584825608357357895706) (lf 945844442769276954) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9372081034554964132026) (lf 7231790287708884205582) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12617908397) (lf 9371783744745506291740) (lf 12617908397) (lf 12617908397)) (node (lf 120410416455883) (lf 9298140900131284402234) (lf 120410416455883) (lf 120410416455883)) (node (lf 761945) (lf 1157559257807093828) (lf 761945) (lf 761945)) (node (lf 3375389) (lf 891794094777729044) (lf 3375389) (lf 3375389)))) (node (node (node (lf 112711552835723) (lf 981891931620196380) (lf 1125997771565187108) (lf 112711552835723)) (node (lf 16577388723) (lf 9372026940224896368670) (lf 16577388723) (lf 16577388723)) (node (lf 14027448521) (lf 141302814277665) (lf 14027448521) (lf 14027448521)) (node (lf 140203773485231) (lf 891797393312530440) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954848893111279748) (lf 7822230214356251344912) (lf 9076870038840868192306) (lf 954848893111279748)) (node (lf 16980091067) (lf 7896125292435443646508) (lf 16980091067) (lf 16980091067)) (node (lf 14564384967) (lf 945844441963970574) (lf 14564384967) (lf 14564384967)) (node (lf 69277286588470) (lf 9224038646573628030988) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 86441664369572614550798350) (lf 7526983236581629083676) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125908377247941) (lf 7822347327737772490804) (lf 125908377247941) (lf 125908377247941)) (node (lf 8191345281055680184474) (lf 141300398063652) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2089087) (lf 801718802353258510) (lf 2089087) (lf 2089087))) (node (node (lf 16040452239) (lf 9371927859933582409756) (lf 16040452239) (lf 16040452239)) (node (lf 42336231399437) (lf 8855419050058031251528) (lf 42336231399437) (lf 42336231399437)) (node (lf 1777825) (lf 1157540566511796298) (lf 1777825) (lf 1777825)) (node (lf 3359031) (lf 7748524305053594992660) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2080514063) (lf 954870335869190202) (lf 945866977925742628) (lf 2080514063)) (node (lf 12416639129) (lf 7600959370658021179432) (lf 12416639129) (lf 12416639129)) (node (lf 133605361361107) (lf 141300398063624) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153054011731804368) (lf 882803388063301640) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 84628054252200188107194376) (lf 9372026932528314974224) (lf 9224444001326417690692) (lf 84628054252200188107194376)) (node (lf 12819325111) (lf 8855419034664868462636) (lf 12819325111) (lf 12819325111)) (node (lf 5973385289) (lf 891794094777704468) (lf 5973385289) (lf 5973385289)) (node (lf 66528440393785) (lf 1107962482066227212) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1319057) (lf 7527046286976412385308) (lf 1319057) (lf 1319057)) (node (lf 963883583378350274) (lf 9371846809433940754486) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14832853197) (lf 130850541649956) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099734106334) (lf 9224173755661961019406) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11879653521) (lf 9371720695450234617886) (lf 11879653521) (lf 11879653521)) (node (lf 8117504253868195217548) (lf 9298122895628379537484) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528037642313) (lf 1126027460996972648) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539273) (lf 9224470996535902896148) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 122889) (lf 3539313) (lf 7305793443383040573466) (lf 122889)) (node (lf 64324987412501) (lf 9297978755151535980574) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405666967751) (lf 9298140914424935563348) (lf 131405666967751) (lf 131405666967751)) (node (lf 1117024664621220008) (lf 1107962482066030600) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 26939175854089) (lf 7379400270195359711248) (lf 1126035154961088548) (lf 26939175854089)) (node (lf 8254873627) (lf 7527055302971760164908) (lf 8254873627) (lf 8254873627)) (node (lf 119311307530389) (lf 88520081571852) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727329169461) (lf 945866977925742600) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 981886983818403978) (lf 7527046284777389129752) (lf 9224471042715391262824) (lf 981886983818403978)) (node (lf 2105535) (lf 9298077843139431333934) (lf 2105535) (lf 2105535)) (node (lf 51133398212635) (lf 84671052677146) (lf 51133398212635) (lf 51133398212635)) (node (lf 69277487677498) (lf 8781559983183671934988) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 3892690988) (lf 9150404801462079504412) (lf 3892690988) (lf 3892690988)) (node (lf 128107132035269) (lf 8855364999165921312826) (lf 128107132035269) (lf 128107132035269)) (node (lf 14967070927) (lf 1157560356110778418) (lf 14967070927) (lf 14967070927)) (node (lf 3375377) (lf 9076897040647423164430) (lf 3375377) (lf 3375377)))) (node (node (node (lf 909811796654784651) (lf 3383707) (lf 9076843004048964386842) (lf 909811796654784651)) (node (lf 1499191) (lf 8043708244528061857822) (lf 1499191) (lf 1499191)) (node (lf 8781650092016033906830) (lf 9298276025712291807322) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856700463) (lf 801722100888010760) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 46182978256917) (lf 9371657637358869921808) (lf 8560199075189475590194) (lf 46182978256917)) (node (lf 4094124085) (lf 7896044227642150830124) (lf 4094124085) (lf 4094124085)) (node (lf 9003002017000365523092) (lf 1157506477624295438) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040563618513108) (lf 7231763265011608305676) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 103914386137229) (lf 9298059816646293913624) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 8043618184630142189620) (lf 1613893) (lf 1613893)) (node (lf 138003542139083) (lf 1071945232335880218) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615733) (lf 8559955861018387841038) (lf 8389615733) (lf 8389615733))) (node (node (lf 103365905588364) (lf 7822338307344378200092) (lf 103365905588364) (lf 103365905588364)) (node (lf 120410282221707) (lf 9372026955618059157562) (lf 120410282221707) (lf 120410282221707)) (node (lf 106390194915959185433296928) (lf 909835981346619425) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490077) (lf 1071938082556903444) (lf 3490077) (lf 3490077)))) (node (node (node (lf 112711552868493) (lf 981891931754414110) (lf 1044942872669356068) (lf 112711552868493)) (node (lf 2023607) (lf 7379472340983537303592) (lf 2023607) (lf 2023607)) (node (lf 14027432081) (lf 137449759055994) (lf 14027432081) (lf 14027432081)) (node (lf 1144046262788374702) (lf 1107970178647539720) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12282224793) (lf 9371765723749927010320) (lf 8560181070686570725444) (lf 12282224793)) (node (lf 12684992669) (lf 9298077842039919706156) (lf 12684992669) (lf 12684992669)) (node (lf 135804116164807) (lf 1098966829294845966) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204444672183) (lf 7748326142271943819276) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 105014032031887) (lf 8043492070646436053020) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670172896167502018) (lf 9150539922645040398388) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9224371956382669815962) (lf 141300532297764) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 69827243663423) (lf 945833992576598030) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 7583703087) (lf 9372080982320913285148) (lf 7583703087) (lf 7583703087)) (node (lf 5436448781) (lf 9298239987019668127816) (lf 5436448781) (lf 5436448781)) (node (lf 1925349) (lf 1157559258209747018) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 9076689878363098628116) (lf 3359035) (lf 3359035)))) (node (node (node (lf 43433863553039) (lf 1117002671837872200) (lf 1107996566926999588) (lf 43433863553039)) (node (lf 16711622837) (lf 8855355982071061905448) (lf 16711622837) (lf 16711622837)) (node (lf 1089990970819895490) (lf 115459526115336) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1153054011328954544) (lf 1044932977064558600) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1269787) (lf 6641530511643681980440) (lf 9076707920249398837318) (lf 1269787)) (node (lf 12819292319) (lf 9150666019036560490540) (lf 12819292319) (lf 12819292319)) (node (lf 5973286937) (lf 1157536164841340948) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445950812216) (lf 7748434228663000907788) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3489988645) (lf 8855211860285916020764) (lf 3489988645) (lf 3489988645)) (node (lf 1646665) (lf 9150539923744552026166) (lf 1646665) (lf 1646665)) (node (lf 16980353237) (lf 134149076582436) (lf 16980353237) (lf 16980353237)) (node (lf 9445881518900173848766) (lf 8781532962685419290638) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 32439284441139) (lf 8043564129339985739806) (lf 32439284441139) (lf 32439284441139)) (node (lf 990906280989720716) (lf 9298239989218691383372) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 65978214719560) (lf 1126030759531855982) (lf 65978214719560) (lf 65978214719560)) (node (lf 3424597) (lf 891797393312612378) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 2751602697) (lf 3449251) (lf 9076680874462378754074) (lf 2751602697)) (node (lf 101716973740181) (lf 7600896314765679738910) (lf 101716973740181) (lf 101716973740181)) (node (lf 113813078204559) (lf 9372081013107238862932) (lf 113813078204559) (lf 113813078204559)) (node (lf 137454927306954) (lf 78067741605896) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 82209907429036952849072136) (lf 9297861653864642740240) (lf 8560172053591711318066) (lf 82209907429036952849072136)) (node (lf 138001394393243) (lf 9297942734051098345516) (lf 138001394393243) (lf 138001394393243)) (node (lf 117112149942421) (lf 1157532865769537548) (lf 117112149942421) (lf 117112149942421)) (node (lf 68177573347380) (lf 1107996566926999560) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 51129237069845) (lf 9150395792063801491480) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105533) (lf 9298140893534214635566) (lf 2105533) (lf 2105533)) (node (lf 52232909840411) (lf 882794047985975322) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067032763) (lf 9002956940865608237068) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1417261) (lf 7527109337371195686940) (lf 1417261) (lf 1417261)) (node (lf 1044953874766045382) (lf 8855392020763685584954) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 17114587351) (lf 909834887673495620) (lf 17114587351) (lf 17114587351)) (node (lf 3490065) (lf 7305604288900155785236) (lf 3490065) (lf 3490065)))) (node (node (node (lf 42334217707533) (lf 3506559) (lf 9224480007033692536858) (lf 42334217707533)) (node (lf 11437512784544570728498) (lf 8043735266125826129950) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 5436465169) (lf 9372063014101892137072) (lf 5436465169) (lf 5436465169)) (node (lf 61580100878382) (lf 945837291111350280) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 99516071190661) (lf 6862963493724590800912) (lf 9224281861844227407922) (lf 99516071190661)) (node (lf 4094074909) (lf 9297996777246626889772) (lf 4094074909) (lf 4094074909)) (node (lf 65426915254355) (lf 88520215789582) (lf 65426915254355) (lf 65426915254355)) (node (lf 9298262528114529304756) (lf 8781289767206029213708) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8117414157133615939732) (lf 9372080980121890029592) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5637734469) (lf 7822320306140008218676) (lf 5637734469) (lf 5637734469)) (node (lf 138003676356819) (lf 1107974029354909722) (lf 138003676356819) (lf 138003676356819)) (node (lf 8389566557) (lf 693632410356760590) (lf 8389566557) (lf 8389566557))) (node (node (lf 7449600047) (lf 8043708243428550230044) (lf 7449600047) (lf 7449600047)) (node (lf 8634058124478226456770) (lf 8855355999663247949896) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2105567) (lf 1157540566243360838) (lf 2105567) (lf 2105567)) (node (lf 3440927) (lf 7305712375291212873748) (lf 3440927) (lf 3440927)))) (node (node (node (lf 112711552966797) (lf 878304193998700596) (lf 1126007667169984548) (lf 112711552966797)) (node (lf 8120639543) (lf 7379508369780556333096) (lf 8120639543) (lf 8120639543)) (node (lf 8855378520966094717072) (lf 141296773742600) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1974385) (lf 108856349065224) (lf 1974385) (lf 1974385))) (node (node (lf 12215107736) (lf 7527172381168909221904) (lf 9224263857341322543172) (lf 12215107736)) (node (lf 4228341807) (lf 9371873825534146887724) (lf 4228341807) (lf 4228341807)) (node (lf 14967038151) (lf 1125988427059118094) (lf 14967038151) (lf 14967038151)) (node (lf 1144050661371822294) (lf 801717702841630732) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1318945) (lf 9371657643955939688476) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 9150666023434607001652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6241869853) (lf 115454224138273) (lf 6241869853) (lf 6241869853)) (node (lf 115457138711704186634747966) (lf 1107963581577854990) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 3288670225) (lf 6641602572536254922782) (lf 3288670225) (lf 3288670225)) (node (lf 114912724082885) (lf 9372081006510169096264) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925315) (lf 1157555960211685458) (lf 1925315) (lf 1925315)) (node (lf 3408193) (lf 9002920916466635718676) (lf 3408193) (lf 3408193)))) (node (node (node (lf 113810124955787) (lf 1135023667417153620) (lf 1098993765584617508) (lf 113810124955787)) (node (lf 1531963) (lf 8855392010868080934952) (lf 1531963) (lf 1531963)) (node (lf 64327403610195) (lf 141303216979976) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662515) (lf 1125997771565187080) (lf 16443662515) (lf 16443662515))) (node (node (lf 50031738740763) (lf 9150287705672744402968) (lf 9224317901636362715206) (lf 50031738740763)) (node (lf 17114325151) (lf 9372062976718496792620) (lf 17114325151) (lf 17114325151)) (node (lf 16711885015) (lf 1157552657516003348) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360920) (lf 7453367388276404027404) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1425576) (lf 6715398554930970476572) (lf 1425576) (lf 1425576)) (node (lf 57729259986953) (lf 9372026953419035902006) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980353181) (lf 137449758998564) (lf 16980353181) (lf 16980353181)) (node (lf 1056889) (lf 8560181040999756775438) (lf 1056889) (lf 1056889))) (node (node (lf 102816619602099) (lf 9371729702649489375262) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523139599) (lf 8855392031758801862734) (lf 44535523139599) (lf 44535523139599)) (node (lf 132506789388489) (lf 1126035157578367094) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391835) (lf 1071941381091786778) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 1597573) (lf 3473761) (lf 7305712378589747757082) (lf 1597573)) (node (lf 133053122248883) (lf 7822230222052832739358) (lf 133053122248883) (lf 133053122248883)) (node (lf 52232104534031) (lf 9371927887421373104206) (lf 52232104534031) (lf 52232104534031)) (node (lf 136905372803241) (lf 801717702841434120) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 927837190414786698) (lf 5829855753602429288464) (lf 1108013059601661988) (lf 927837190414786698)) (node (lf 4228341811) (lf 9150666016837537234984) (lf 4228341811) (lf 4228341811)) (node (lf 46734814781461) (lf 725157614727577612) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 1071964470836232200) (lf 16846315699) (lf 16846315699))) (node (node (lf 120407060603019) (lf 7600770210677578252312) (lf 9002956974950468698186) (lf 120407060603019)) (node (lf 499769) (lf 8855274920576303972398) (lf 499769) (lf 499769)) (node (lf 16711885001) (lf 1157559254585868308) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979483) (lf 7453376395475658784780) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 57727112224777) (lf 7379508363183486566428) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 8043681238323460374586) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6376054863) (lf 1157533967831318578) (lf 6376054863) (lf 6376054863)) (node (lf 2105585) (lf 8560199055398266290190) (lf 2105585) (lf 2105585)))) (node (node (node (lf 40134926082057) (lf 3391869) (lf 9076689881661633511450) (lf 40134926082057)) (node (lf 134702859460757) (lf 9150422816960100646942) (lf 134702859460757) (lf 134702859460757)) (node (lf 122609439662223) (lf 9298239994716249522262) (lf 122609439662223) (lf 122609439662223)) (node (lf 8322416716) (lf 945833992576417800) (lf 8322416716) (lf 8322416716))) (node (node (lf 936845490254913678) (lf 6862900443329807499280) (lf 7748524321546269409330) (lf 936845490254913678)) (node (lf 855787295844221082) (lf 9297969755648862617644) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 134705007206597) (lf 1044923633632083980) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028021) (lf 1108016358136594440) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 85837127663781805736230924) (lf 7379535382582227583000) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105521) (lf 9372062977818008420398) (lf 2105521) (lf 2105521)) (node (lf 67626072629275) (lf 1157533966220705818) (lf 67626072629275) (lf 67626072629275)) (node (lf 9372081034555501134042) (lf 9224479999337111142412) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 368653) (lf 8855274910680699322396) (lf 368653) (lf 368653)) (node (lf 5235114059) (lf 9371909862027747311674) (lf 5235114059) (lf 5235114059)) (node (lf 778329) (lf 1157552660737228868) (lf 778329) (lf 778329)) (node (lf 3473689) (lf 9224065672569438814228) (lf 3473689) (lf 3473689)))) (node (node (node (lf 95117487743115) (lf 878300893853155356) (lf 1044932977064558628) (lf 95117487743115)) (node (lf 16577405111) (lf 9371927861033094037534) (lf 16577405111) (lf 16577405111)) (node (lf 5436416017) (lf 88521021857818) (lf 5436416017) (lf 5436416017)) (node (lf 140203907735727) (lf 84664811470856) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136348821) (lf 9297933711458680799248) (lf 9003056040948131495986) (lf 117110136348821)) (node (lf 12685107381) (lf 9150485875051465343020) (lf 12685107381) (lf 12685107381)) (node (lf 119311441748167) (lf 891801246435426318) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440148023) (lf 666609713080860684) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52231030431771) (lf 6715326497336932417564) (lf 52231030431771) (lf 52231030431771)) (node (lf 125908377215173) (lf 8855355988668131672116) (lf 125908377215173) (lf 125908377215173)) (node (lf 138003407855771) (lf 107756703219745) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445872513900345000124) (lf 9002704740385986658318) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 131403519221903) (lf 8855419025868775440412) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 9298086864632337252424) (lf 1679437) (lf 1679437)) (node (lf 1810593) (lf 1157560357452955718) (lf 1810593) (lf 1810593)) (node (lf 3375413) (lf 9076680871163843870740) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7527046286980775231620) (lf 1135014320561684532) (lf 1098987168514752548) (lf 7527046286980775231620)) (node (lf 8120639513) (lf 9150422822457658785832) (lf 8120639513) (lf 8120639513)) (node (lf 6040485971) (lf 17247272968) (lf 6040485971) (lf 6040485971)) (node (lf 7584161841) (lf 134148203511816) (lf 7584161841) (lf 7584161841))) (node (node (lf 48932092846101) (lf 9150539902853831098384) (lf 9076743947946906239044) (lf 48932092846101)) (node (lf 4228243487) (lf 8855401020266358947884) (lf 4228243487) (lf 4228243487)) (node (lf 5973401673) (lf 882786895388745748) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 1044912086343516172) (lf 2039929) (lf 2039929))) (node (node (lf 1319071) (lf 6715389547731715719196) (lf 1319071) (lf 1319071)) (node (lf 5839118407) (lf 8043618185729653817398) (lf 5839118407) (lf 5839118407)) (node (lf 6241755165) (lf 141302814277668) (lf 6241755165) (lf 6241755165)) (node (lf 140204578889919) (lf 7748434229762512535566) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 16174686383) (lf 8855211861385427648542) (lf 16174686383) (lf 16174686383)) (node (lf 114912724033677) (lf 9150539935839179931724) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443547845) (lf 1157555961688080488) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 9003056024455457079316) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 13221601413) (lf 3457393) (lf 9002812833374113513498) (lf 13221601413)) (node (lf 33538661834789) (lf 9297969747952281223198) (lf 33538661834789) (lf 33538661834789)) (node (lf 100949364644900102929432590) (lf 9298276019115222040654) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117024664621449384) (lf 945832893064773640) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 9346855575561) (lf 5829873768000938803216) (lf 1126030756914511908) (lf 9346855575561)) (node (lf 3959840795) (lf 9372062974519473537064) (lf 3959840795) (lf 3959840795)) (node (lf 102762974726248130400632852) (lf 725164211797442572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867093) (lf 1071965570347876360) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 837756402579759242) (lf 9297870665461944008728) (lf 9224471026222716846154) (lf 837756402579759242)) (node (lf 1564857) (lf 8855337970971087274030) (lf 1564857) (lf 1564857)) (node (lf 51133398278219) (lf 1157562553120800788) (lf 51133398278219) (lf 51133398278219)) (node (lf 69277555056730) (lf 9076689873965052117004) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 15637881001) (lf 9150395794262824747036) (lf 15637881001) (lf 15637881001)) (node (lf 128106595147973) (lf 8855355991966666555450) (lf 128106595147973) (lf 128106595147973)) (node (lf 6375989279) (lf 1157552659529269298) (lf 6375989279) (lf 6375989279)) (node (lf 3514795) (lf 9002956941965119864846) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10403045515) (lf 3506557) (lf 9076743924857162055706) (lf 10403045515)) (node (lf 1098979476296319124) (lf 8043699237328807100446) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8781587041621250719886) (lf 9150666044325327929434) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1957999) (lf 1125977980355592200) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 8855148803294062952464) (lf 9076689894855773044786) (lf 46731190542357)) (node (lf 1126003273486450842) (lf 7379535393577343860780) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8117540287063797563540) (lf 1157560353560641548) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461493) (lf 5682236762817187397644) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 103914386186381) (lf 7822320290746845429784) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630403) (lf 9297978767246163886132) (lf 1630403) (lf 1630403)) (node (lf 121510733439179) (lf 1157540563290570778) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 7305577264003856629774) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11812577420) (lf 7527172387765978988572) (lf 11812577420) (lf 11812577420)) (node (lf 129206509478091) (lf 9371927876426256826426) (lf 129206509478091) (lf 129206509478091)) (node (lf 729169) (lf 1107993271278157892) (lf 729169) (lf 729169)) (node (lf 3391773) (lf 909808493555646484) (lf 3391773) (lf 3391773)))) (node (node (node (lf 86321394720901) (lf 878297595452440606) (lf 891820483057057828) (lf 86321394720901)) (node (lf 16577388723) (lf 9298275992726942973982) (lf 16577388723) (lf 16577388723)) (node (lf 16174948559) (lf 141303216980001) (lf 16174948559) (lf 16174948559)) (node (lf 131407411798191) (lf 945840589646282760) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 954862087519273109) (lf 8855247882485865283600) (lf 9224443991430813040690) (lf 954862087519273109)) (node (lf 12685058221) (lf 8043699245025388494892) (lf 12685058221) (lf 12685058221)) (node (lf 16577667287) (lf 1157540562485264398) (lf 16577667287) (lf 16577667287)) (node (lf 65978684325942) (lf 693631310845132812) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 10551960982613844549646) (lf 7600770212876601507868) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 117111747289221) (lf 9150512901047276126260) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224371956933029675162) (lf 108856349065249) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69827243729007) (lf 882783596853886990) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1071961176731410574) (lf 9150666010240467468316) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6241755211) (lf 9150566955237920948296) (lf 6241755211) (lf 6241755211)) (node (lf 2105553) (lf 1044946175029739594) (lf 2105553) (lf 2105553)) (node (lf 3424567) (lf 8560181044298291658772) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5301739535) (lf 981891933633462330) (lf 1044946171204288548) (lf 5301739535)) (node (lf 16711622839) (lf 8043681228427855724584) (lf 16711622839) (lf 16711622839)) (node (lf 133605361377491) (lf 108862456250376) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731804336) (lf 891810587452260360) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 12416393365) (lf 9298275985030361579536) (lf 7748542346939895201862) (lf 12416393365)) (node (lf 12819325103) (lf 9150566939844758159404) (lf 12819325103) (lf 12819325103)) (node (lf 8120901717) (lf 891801246838079508) (lf 8120901717) (lf 8120901717)) (node (lf 66528440295513) (lf 1125976880844144652) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 29140078370853) (lf 7600833263271384809500) (lf 29140078370853) (lf 29140078370853)) (node (lf 113263121064130) (lf 8855355989767643299894) (lf 113263121064130) (lf 113263121064130)) (node (lf 16980353243) (lf 141303216980004) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099734106302) (lf 7305793436785970806798) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 16174686377) (lf 6641611579735509680158) (lf 16174686377) (lf 16174686377)) (node (lf 936861435992506508) (lf 8855419052257054507084) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 66528037642281) (lf 1157562558757945448) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391821) (lf 9224480003735157653524) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 581641) (lf 3375481) (lf 7748515301152875118618) (lf 581641)) (node (lf 64324987297813) (lf 9371765731446508404766) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858267791) (lf 9150666041026793046100) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846282987) (lf 1125976880843948040) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361898505) (lf 7822122127965194256400) (lf 7305793456577180106802) (lf 44531361898505)) (node (lf 94905178124558541550665754) (lf 7600842279266732589100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510330785989) (lf 141296639705100) (lf 121510330785989) (lf 121510330785989)) (node (lf 68177774944340) (lf 1044946171204288520) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 981886983952621706) (lf 9297933715856727310360) (lf 9224480053213180903534) (lf 981886983952621706)) (node (lf 1548473) (lf 8855364992568851546158) (lf 1548473) (lf 1548473)) (node (lf 67626206978075) (lf 141297579229210) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204713140459) (lf 9076707888363561631756) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 376876) (lf 9297978754052024352796) (lf 376876) (lf 376876)) (node (lf 128107668906181) (lf 9298086856935755857978) (lf 128107668906181) (lf 128107668906181)) (node (lf 17114587355) (lf 1157562555134066738) (lf 17114587355) (lf 17114587355)) (node (lf 3408145) (lf 9224470993237368012814) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1155085) (lf 3408255) (lf 9224416956638909235226) (lf 1155085)) (node (lf 65424767508531) (lf 8855364983772758523934) (lf 65424767508531) (lf 65424767508531)) (node (lf 5436465229) (lf 9372063002007264231514) (lf 5436465229) (lf 5436465229)) (node (lf 69826438094895) (lf 882786895388639240) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 86321931657349) (lf 7379454313390888255504) (lf 8781560004074392862770) (lf 86321931657349)) (node (lf 4094124077) (lf 8043618180232095678508) (lf 4094124077) (lf 4094124077)) (node (lf 9003002018649834291348) (lf 725164211931660302) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9298276040563618513076) (lf 7305550241306580729868) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 121508719730837) (lf 9371846792941266337816) (lf 121508719730837) (lf 121508719730837)) (node (lf 46734412161093) (lf 8855274923874838855732) (lf 46734412161093) (lf 46734412161093)) (node (lf 121510733373595) (lf 1157555956453589018) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732084797) (lf 8781316789903305113614) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1433647) (lf 8043699236229295472668) (lf 1433647) (lf 1433647)) (node (lf 129206375243915) (lf 9298276008120105762874) (lf 129206375243915) (lf 129206375243915)) (node (lf 1827037) (lf 909835985037639750) (lf 1827037) (lf 1827037)) (node (lf 3522845) (lf 1098959680723779604) (lf 3522845) (lf 3522845)))) (node (node (node (lf 95118293049477) (lf 1080971123556745246) (lf 1071964470836232228) (lf 95118293049477)) (node (lf 1515577) (lf 7822194198753371848744) (lf 1515577) (lf 1515577)) (node (lf 16174948553) (lf 88520081375240) (lf 16174948553) (lf 16174948553)) (node (lf 1080995317913600174) (lf 1125984577425457160) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14429708441) (lf 7379535378184181071888) (lf 8781541999571487998020) (lf 14429708441)) (node (lf 16980091037) (lf 9371864818334892130348) (lf 16980091037) (lf 16980091037)) (node (lf 14430134471) (lf 1157559254183215118) (lf 14430134471) (lf 14430134471)) (node (lf 136905775308983) (lf 9002704739286475030540) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 122606218076303) (lf 8855148809891132719132) (lf 122606218076303) (lf 122606218076303)) (node (lf 7822338331541218279556) (lf 9298113875234985246772) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6241869909) (lf 111061479538724) (lf 6241869909) (lf 6241869909)) (node (lf 69826975227999) (lf 1044913185855143950) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3288703017) (lf 6862945487022662680606) (lf 3288703017) (lf 3288703017)) (node (lf 6241755205) (lf 9372026963314640552008) (lf 6241755205) (lf 6241755205)) (node (lf 1990885) (lf 1157560357721391178) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 9224263830953043476500) (lf 3391803) (lf 3391803)))) (node (node (node (lf 113810124972175) (lf 1080977173353726030) (lf 1126010965704917028) (lf 113810124972175)) (node (lf 12416524441) (lf 9298077839840896450600) (lf 12416524441) (lf 12416524441)) (node (lf 1089990970954113218) (lf 141301337702408) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 1071954575231434760) (lf 16577896691) (lf 16577896691))) (node (node (lf 32437673631771) (lf 6862891440528599253016) (lf 9224281872839343685702) (lf 32437673631771)) (node (lf 17114325175) (lf 9298239971626505338924) (lf 17114325175) (lf 17114325175)) (node (lf 8120901657) (lf 945837291111456788) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445145505848) (lf 8781451896792614846476) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3490021413) (lf 9150359765465805717532) (lf 3490021413) (lf 3490021413)) (node (lf 57729259987013) (lf 9298113876334496874550) (lf 57729259987013) (lf 57729259987013)) (node (lf 14832803997) (lf 141303619682340) (lf 14832803997) (lf 14832803997)) (node (lf 2105473) (lf 9002893891570336563214) (lf 2105473) (lf 2105473))) (node (node (lf 3624304691) (lf 8855220868584682405918) (lf 3624304691) (lf 3624304691)) (node (lf 1695823) (lf 9372026965513663807564) (lf 1695823) (lf 1695823)) (node (lf 65978214719528) (lf 1157562559160598638) (lf 65978214719528) (lf 65978214719528)) (node (lf 3473749) (lf 909811792090529818) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 2751668233) (lf 3473785) (lf 9224254827052323602458) (lf 2751668233)) (node (lf 134702591025331) (lf 7822257243650597011486) (lf 134702591025331) (lf 134702591025331)) (node (lf 131406606491851) (lf 8855419057754612645974) (lf 131406606491851) (lf 131406606491851)) (node (lf 8389533773) (lf 801718802353078280) (lf 8389533773) (lf 8389533773))) (node (node (lf 82209907429036952849055752) (lf 9371648630159615164432) (lf 8781532982476628590642) (lf 82209907429036952849055752)) (node (lf 105015911276699) (lf 9371729710346070769708) (lf 105015911276699) (lf 105015911276699)) (node (lf 134704470319253) (lf 1157533965281181708) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576213) (lf 1126010965704917000) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 85835946946058649289785356) (lf 9297969744653746339864) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1515697) (lf 9150666020136072118318) (lf 1515697) (lf 1515697)) (node (lf 67626341195803) (lf 1157532866709061658) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578857179) (lf 9076743917160580661260) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 401453) (lf 7600896313666168111132) (lf 401453) (lf 401453)) (node (lf 1044953874766045380) (lf 9150539925943575281722) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 14967038111) (lf 1157536168062566468) (lf 14967038111) (lf 14967038111)) (node (lf 3522833) (lf 7748326146669990330388) (lf 3522833) (lf 3522833)))) (node (node (node (lf 42334217805837) (lf 3539327) (lf 882803388063301668) (lf 42334217805837)) (node (lf 1396180759832100919) (lf 8043744273325080887326) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 5436448841) (lf 9372081028500401651824) (lf 5436448841) (lf 5436448841)) (node (lf 69276682272814) (lf 1071938082556772360) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 117108257235077) (lf 7379472327789397770256) (lf 8781596032871411892274) (lf 117108257235077)) (node (lf 8389107765) (lf 9371783753541599313964) (lf 8389107765) (lf 8389107765)) (node (lf 65427317907539) (lf 78073982910478) (lf 65427317907539) (lf 65427317907539)) (node (lf 9298276040562678857908) (lf 9002650696090946486284) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8117414157133615939724) (lf 6198817663272125448220) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5637767237) (lf 8855337974269622157364) (lf 5637767237) (lf 5637767237)) (node (lf 122610245066907) (lf 1157560354500165658) (lf 122610245066907) (lf 122610245066907)) (node (lf 8389566525) (lf 6567734522651896659982) (lf 8389566525) (lf 8389566525))) (node (node (lf 7449468943) (lf 8043735265026314502172) (lf 7449468943) (lf 7449468943)) (node (lf 8043708269824413548682) (lf 9150503904843137646664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1826977) (lf 1044943976006484038) (lf 1826977) (lf 1826977)) (node (lf 3490079) (lf 7453286327881157722132) (lf 3490079) (lf 3490079)))) (node (node (node (lf 6346382602072256233604) (lf 927848737702264884) (lf 909835981346619428) (lf 6346382602072256233604)) (node (lf 3825639449) (lf 9371765736944066543656) (lf 3825639449) (lf 3825639449)) (node (lf 1728595) (lf 88520618311688) (lf 1728595) (lf 1728595)) (node (lf 7584211049) (lf 111055640756232) (lf 7584211049) (lf 7584211049))) (node (node (lf 14362591384) (lf 7822320286348798918672) (lf 7748542345840383574084) (lf 14362591384)) (node (lf 4228341791) (lf 8855392013067104190508) (lf 4228341791) (lf 4228341791)) (node (lf 16577650887) (lf 1157562552718147598) (lf 16577650887) (lf 16577650887)) (node (lf 1144050661371822262) (lf 882782497342259212) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 270367) (lf 6862945485923151052828) (lf 270367) (lf 270367)) (node (lf 1630279) (lf 9298239976024551850036) (lf 1630279) (lf 1630279)) (node (lf 6241820749) (lf 115457378631716) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186634616894) (lf 1125977980355772430) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7583703057) (lf 6862963501421172195358) (lf 7583703057) (lf 7583703057)) (node (lf 114912724082829) (lf 8855365009061525962828) (lf 114912724082829) (lf 114912724082829)) (node (lf 1990851) (lf 1098993765584617505) (lf 1990851) (lf 1990851)) (node (lf 3440961) (lf 9076707892761608142868) (lf 3440961) (lf 3440961)))) (node (node (node (lf 113811198697611) (lf 1135039060579942512) (lf 1108000964973576228) (lf 113811198697611)) (node (lf 4094124083) (lf 8855419032465845207080) (lf 4094124083) (lf 4094124083)) (node (lf 48933972369429) (lf 141303619682312) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846348531) (lf 891820483057057800) (lf 16846348531) (lf 16846348531))) (node (node (lf 49481915793435) (lf 9297861658262689251352) (lf 9076897071433748742214) (lf 49481915793435)) (node (lf 516157) (lf 9372080991117006307372) (lf 516157) (lf 516157)) (node (lf 14564384921) (lf 1071945231933227028) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812229816) (lf 7748515293456293724172) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1491112) (lf 6862972507520915324956) (lf 1491112) (lf 1491112)) (node (lf 57729796874309) (lf 9298276005921082507318) (lf 57729796874309) (lf 57729796874309)) (node (lf 6376087639) (lf 141304022384676) (lf 6376087639) (lf 6376087639)) (node (lf 1056881) (lf 9002902898769591320590) (lf 1056881) (lf 1056881))) (node (node (lf 133602945179827) (lf 6862999530218191224862) (lf 133602945179827) (lf 133602945179827)) (node (lf 52232104534087) (lf 9150539936938691559502) (lf 52232104534087) (lf 52232104534087)) (node (lf 132506789388457) (lf 1157562559697469558) (lf 132506789388457) (lf 132506789388457)) (node (lf 3539291) (lf 1098962979258662938) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 1597579) (lf 3490145) (lf 7748434236359582302234) (lf 1597579)) (node (lf 133053390684339) (lf 8043591150937750011934) (lf 133053390684339) (lf 133053390684339)) (node (lf 61028197556239) (lf 9150666037728258162766) (lf 61028197556239) (lf 61028197556239)) (node (lf 132506789159081) (lf 882782497342062600) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 927837191354318991) (lf 6346364587667236257808) (lf 1126027458379579428) (lf 927837191354318991)) (node (lf 4228341787) (lf 9298239969427482083368) (lf 4228341787) (lf 4228341787)) (node (lf 64327135158293) (lf 1157503178955145228) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 1098986069003108360) (lf 16309182643) (lf 16309182643))) (node (node (lf 120409073885339) (lf 8043492068447412797464) (lf 9076743951245441122378) (lf 120409073885339)) (node (lf 466993) (lf 9297996778346138517550) (lf 466993) (lf 466993)) (node (lf 14564270233) (lf 1107974028952256532) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979451) (lf 7748524300655548481548) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 57728185999369) (lf 7600869292068403839004) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485861384) (lf 8855337977568157040698) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8523604055) (lf 909824992068845618) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 9002920913168100835342) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9597722763) (lf 3416479) (lf 9224263834251578359834) (lf 9597722763)) (node (lf 846777897163571348) (lf 9297996769550045495326) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 131405532684431) (lf 9372026971011221946454) (lf 131405532684431) (lf 131405532684431)) (node (lf 8322416684) (lf 1044913185854963720) (lf 8322416684) (lf 8322416684))) (node (node (lf 936845490254913676) (lf 7379409277394614468624) (lf 8560181060790966075442) (lf 936845490254913676)) (node (lf 1126004373065261234) (lf 7527091331768779194412) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 121510330671253) (lf 1157552656979132428) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641205973) (lf 1126030756914511880) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 86322065875085) (lf 8043618169236979400728) (lf 86322065875085) (lf 86322065875085)) (node (lf 2105505) (lf 9372080992216517935150) (lf 2105505) (lf 2105505)) (node (lf 104575551798932480008470554) (lf 909815645750247450) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9372081034555501134010) (lf 666610812592488462) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 4094009381) (lf 9150422815860589019164) (lf 4094009381) (lf 4094009381)) (node (lf 6040420427) (lf 8855419042361449857082) (lf 6040420427) (lf 6040420427)) (node (lf 778321) (lf 1157555959272161348) (lf 778321) (lf 778321)) (node (lf 3490073) (lf 801722100888141844) (lf 3490073) (lf 3490073)))) (node (node (node (lf 95118293049483) (lf 878301993364799516) (lf 1071954575231434788) (lf 95118293049483)) (node (lf 12819292339) (lf 9150666011339979096094) (lf 12819292339) (lf 12819292339)) (node (lf 7583965201) (lf 141300398063649) (lf 7583965201) (lf 7583965201)) (node (lf 132507191861423) (lf 801725399422943240) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 117110136283269) (lf 9371720687753653223440) (lf 9224416969833048768562) (lf 117110136283269)) (node (lf 12685107373) (lf 9298059827641410191404) (lf 12685107373) (lf 12685107373)) (node (lf 14564384979) (lf 1157533965415399438) (lf 14564384979) (lf 14564384979)) (node (lf 69826975031351) (lf 7453151215494289850380) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960966121102983182) (lf 6862900449926877265948) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 117111478853765) (lf 9150503893848021368884) (lf 117111478853765) (lf 117111478853765)) (node (lf 138003407790235) (lf 107762944606244) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606779068) (lf 9076491716680959082510) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12819226767) (lf 9150566931048665137180) (lf 12819226767) (lf 12819226767)) (node (lf 5436448843) (lf 9371873840927309676616) (lf 5436448843) (lf 5436448843)) (node (lf 1777873) (lf 1157562556476244038) (lf 1777873) (lf 1777873)) (node (lf 3391797) (lf 9224254823753788719124) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7527046286980976582788) (lf 1135014320695902262) (lf 1107994367903711268) (lf 7527046286980976582788)) (node (lf 12416639157) (lf 9297996775047603634216) (lf 12416639157) (lf 12416639157)) (node (lf 6040502355) (lf 97867339808776) (lf 6040502355) (lf 6040502355)) (node (lf 111225898279995991730552880) (lf 135247849357320) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10330573028833030774804) (lf 9298113855443775946768) (lf 9224317900536851087428) (lf 10330573028833030774804)) (node (lf 8523341871) (lf 9150548925446248644652) (lf 8523341871) (lf 8523341871)) (node (lf 8120901719) (lf 882794047583322132) (lf 8120901719) (lf 8120901719)) (node (lf 66528440393833) (lf 1071933684510392332) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319069) (lf 6862963500321660567580) (lf 1319069) (lf 1319069)) (node (lf 47284235075655) (lf 9297996782744185028662) (lf 47284235075655) (lf 47284235075655)) (node (lf 8389369885) (lf 130849265975329) (lf 8389369885) (lf 8389369885)) (node (lf 140204578824415) (lf 8560090969007209201678) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 11879686289) (lf 9150359766565317345310) (lf 11879686289) (lf 11879686289)) (node (lf 121509793800333) (lf 9298113888429124780108) (lf 121509793800333) (lf 121509793800333)) (node (lf 134155989721284) (lf 1157559260223012968) (lf 134155989721284) (lf 134155989721284)) (node (lf 3424585) (lf 9076843000750429503508) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 13221666949) (lf 3482023) (lf 9076599809669085937690) (lf 13221666949)) (node (lf 29140480991253) (lf 6863008537417445982238) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858300615) (lf 9372062995410194464846) (lf 114912858300615) (lf 114912858300615)) (node (lf 1080992018976014504) (lf 1071933684510195720) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 26939175854093) (lf 6346382602065745772560) (lf 1108019656671526948) (lf 26939175854093)) (node (lf 8254873651) (lf 9372080988917983051816) (lf 8254873651) (lf 8254873651)) (node (lf 102762974726248130400518164) (lf 1157509776025010188) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727597867061) (lf 1107994367903711240) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 981871590655615114) (lf 7379454317788934766616) (lf 9076843034835289964626) (lf 981871590655615114)) (node (lf 1564849) (lf 9298059828740921819182) (lf 1564849) (lf 1564849)) (node (lf 51133398278171) (lf 84664811528218) (lf 51133398278171) (lf 51133398278171)) (node (lf 69277555056698) (lf 9224263826554996965388) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 127555698294953) (lf 9297969746852769595420) (lf 127555698294953) (lf 127555698294953)) (node (lf 128107132035271) (lf 9298077849736501100602) (lf 128107132035271) (lf 128107132035271)) (node (lf 8523603999) (lf 1157555958064201778) (lf 8523603999) (lf 8523603999)) (node (lf 3547567) (lf 8781695092272004923406) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624270987) (lf 3539325) (lf 9224317877447106904090) (lf 13624270987)) (node (lf 1098981675319574676) (lf 8855355976573503766558) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8781650092566125297806) (lf 9298239996915272777818) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574799) (lf 693635708220506120) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46732801155093) (lf 9150296708473952649232) (lf 9224263847445717893170) (lf 46732801155093)) (node (lf 1126004372998078618) (lf 7527109346167288709164) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9003002018649834406036) (lf 1157562552583929868) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664330421) (lf 639588115316588556) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 121506572230797) (lf 8043681219631762702360) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663171) (lf 9371765743541136310324) (lf 1663171) (lf 1663171)) (node (lf 138003542139091) (lf 1044923634571608090) (lf 138003542139091) (lf 138003542139091)) (node (lf 9372076526007534436538) (lf 7453151216593801478158) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 103365905588364) (lf 8043681221830785957916) (lf 103365905588364) (lf 103365905588364)) (node (lf 113813212455051) (lf 9150666026733141884986) (lf 113813212455051) (lf 113813212455051)) (node (lf 1056857) (lf 1157560357318737988) (lf 1056857) (lf 1056857)) (node (lf 3440925) (lf 945837291111481364) (lf 3440925) (lf 3440925)))) (node (node (node (lf 95117487743109) (lf 878304192522305566) (lf 909834881834975268) (lf 95117487743109)) (node (lf 1564855) (lf 9372080983420424912926) (lf 1564855) (lf 1564855)) (node (lf 14027448465) (lf 141303619682337) (lf 14027448465) (lf 14027448465)) (node (lf 140203773255855) (lf 1071941381091704840) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 954862087250813060) (lf 9150395787665754980368) (lf 9224471013028577312818) (lf 954862087250813060)) (node (lf 12685058205) (lf 8855355984270085161004) (lf 12685058205) (lf 12685058205)) (node (lf 122609976631495) (lf 1157552657113350158) (lf 122609976631495) (lf 122609976631495)) (node (lf 69277219209270) (lf 6567734521552385032204) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 10671579279) (lf 7822131141761518780444) (lf 10671579279) (lf 10671579279)) (node (lf 125907840311429) (lf 9298086853637220974644) (lf 125907840311429) (lf 125907840311429)) (node (lf 9224371956933029609626) (lf 108862456250404) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69827243728991) (lf 891790796242845710) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 3288719405) (lf 9298239962830412316700) (lf 3288719405) (lf 3288719405)) (node (lf 5167996941) (lf 9298140907827865796680) (lf 5167996941) (lf 5167996941)) (node (lf 1712289) (lf 1157552661139882058) (lf 1712289) (lf 1712289)) (node (lf 3506487) (lf 8781541973183208931348) (lf 3506487) (lf 3506487)))) (node (node (node (lf 25840603766799) (lf 1135014320964337722) (lf 1071967769371164708) (lf 25840603766799)) (node (lf 12416622761) (lf 9298059825442386935848) (lf 12416622761) (lf 12416622761)) (node (lf 981902380739748034) (lf 141300532297736) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1153054011731607728) (lf 909824986230177800) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14563877013) (lf 9372080975723843518480) (lf 8781560015069509140550) (lf 14563877013)) (node (lf 17114325179) (lf 9298140892434703007788) (lf 17114325179) (lf 17114325179)) (node (lf 5973385241) (lf 891794098737430548) (lf 5973385241) (lf 5973385241)) (node (lf 66528440295481) (lf 7305712370893166362636) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 28590255439909) (lf 7895981168451274506268) (lf 28590255439909) (lf 28590255439909)) (node (lf 117661167575234) (lf 9298077847537477845046) (lf 117661167575234) (lf 117661167575234)) (node (lf 14832853149) (lf 134148203511841) (lf 14832853149) (lf 14832853149)) (node (lf 9445881521099733975230) (lf 7453367389375915655182) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 16174686353) (lf 6862972508620426952734) (lf 16174686353) (lf 16174686353)) (node (lf 990906280989769868) (lf 9298140910026889052236) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129453998121) (lf 1157559260625666158) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359055) (lf 801725399423025178) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 581647) (lf 3408249) (lf 8781532969282489057306) (lf 581647)) (node (lf 93091568025198314593337364) (lf 7379535385880762466334) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609439695047) (lf 9298239993616737894484) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040943819) (lf 666610811518697480) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907356971112272592904) (lf 8043483056850111528976) (lf 7453367409167124955186) (lf 82209907356971112272592904)) (node (lf 103916399648923) (lf 8043564137036567134252) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510330785941) (lf 801729253753634828) (lf 121510330785941) (lf 121510330785941)) (node (lf 68177774944308) (lf 1071967769371164680) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 1286173) (lf 7379481339386699038744) (lf 1286173) (lf 1286173)) (node (lf 1548465) (lf 9150512897748741242926) (lf 1548465) (lf 1548465)) (node (lf 52232909905995) (lf 801729254693158938) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204713140443) (lf 9224281840953506480140) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 475180) (lf 9371765730346996776988) (lf 475180) (lf 475180)) (node (lf 8560262142083443769540) (lf 9371873833230728282170) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 14967070879) (lf 891820489163980868) (lf 14967070879) (lf 14967070879)) (node (lf 3440913) (lf 693635708891643924) (lf 3440913) (lf 3440913)))) (node (node (node (lf 24740957921293) (lf 3441023) (lf 9076870025646728658970) (lf 24740957921293)) (node (lf 65425170161715) (lf 9150512888952648220702) (lf 65425170161715) (lf 65425170161715)) (node (lf 5436465225) (lf 9372081016405773746266) (lf 5436465225) (lf 5436465225)) (node (lf 69276749652046) (lf 891794094777597960) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 99516339658901) (lf 8855193839290336739344) (lf 9002920932959310135346) (lf 99516339658901)) (node (lf 4094124061) (lf 8855274919476792344620) (lf 4094124061) (lf 4094124061)) (node (lf 1761367) (lf 1157509776159227918) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618382004) (lf 7453124193896525578252) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 6936696433977169445004) (lf 9298239960631389061144) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 46184589230149) (lf 9150422829054728552500) (lf 46184589230149) (lf 46184589230149)) (node (lf 138003542139035) (lf 1098966830100152346) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615709) (lf 9002677718788222386190) (lf 8389615709) (lf 8389615709))) (node (node (lf 3288719375) (lf 8855355975473992138780) (lf 3288719375) (lf 3288719375)) (node (lf 129207314800843) (lf 9372062984415078187066) (lf 129207314800843) (lf 129207314800843)) (node (lf 1827033) (lf 1157536168196784198) (lf 1827033) (lf 1827033)) (node (lf 3359007) (lf 1107966880112738324) (lf 3359007) (lf 3359007)))) (node (node (node (lf 112710479093893) (lf 1135014319085289502) (lf 1098986069003108388) (lf 112710479093893)) (node (lf 3825655861) (lf 8043555127638289121320) (lf 3825655861) (lf 3825655861)) (node (lf 14027399313) (lf 141296639508488) (lf 14027399313) (lf 14027399313)) (node (lf 1144046262788145326) (lf 97859890610184) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 14429905049) (lf 8043618164838932889616) (lf 9002902928456405270596) (lf 14429905049)) (node (lf 9298010295745849426076) (lf 8855364991469339918380) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16577650899) (lf 1107974028549603342) (lf 16577650899) (lf 16577650899)) (node (lf 140204310421719) (lf 9076491715581447454732) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12819095695) (lf 9150296715071022415900) (lf 12819095695) (lf 12819095695)) (node (lf 8412634141899923931268) (lf 9298122882434240004148) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6241869901) (lf 111059332055076) (lf 6241869901) (lf 6241869901)) (node (lf 69826975227967) (lf 1071934784022020110) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3288702993) (lf 8043537107742221467678) (lf 3288702993) (lf 3288702993)) (node (lf 5167947789) (lf 9298276015816687157320) (lf 5167947789) (lf 5167947789)) (node (lf 1876163) (lf 1157562556744679498) (lf 1876163) (lf 1876163)) (node (lf 3522875) (lf 7748542319452104507412) (lf 3522875) (lf 3522875)))) (node (node (node (lf 113811198713999) (lf 963886881576763476) (lf 1044950569250865188) (lf 113811198713999)) (node (lf 16711622825) (lf 8855364989270316662824) (lf 16711622825) (lf 16711622825)) (node (lf 1744981) (lf 127554154201096) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 1098976173398310920) (lf 16846332147) (lf 16846332147))) (node (node (lf 50029859676187) (lf 7379400274593406222360) (lf 8781596043866528170054) (lf 50029859676187)) (node (lf 12819226783) (lf 9372026947921477763116) (lf 12819226783) (lf 12819226783)) (node (lf 14564384981) (lf 945844442366623764) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955257345633878072) (lf 9076599801972504543244) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12282355881) (lf 9297933718055750565916) (lf 12282355881) (lf 12282355881)) (node (lf 40136939708425) (lf 9371900852629469298742) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980353229) (lf 135250735710244) (lf 16980353229) (lf 16980353229)) (node (lf 1056895) (lf 7453376396575170412558) (lf 1056895) (lf 1056895))) (node (node (lf 3892740147) (lf 9150368773764572102686) (lf 3892740147) (lf 3892740147)) (node (lf 44535523139655) (lf 9298276018015710412876) (lf 44535523139655) (lf 44535523139655)) (node (lf 61579698176040) (lf 1157560360539963508) (lf 61579698176040) (lf 61579698176040)) (node (lf 3359063) (lf 945840589646364698) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 22541666230281) (lf 3506553) (lf 7453376403172240179226) (lf 22541666230281)) (node (lf 103915996995733) (lf 7896044219945569435678) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609439694991) (lf 9298140915524447191126) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389533741) (lf 882783596853706760) (lf 8389533741) (lf 8389533741))) (node (node (lf 97316511015053) (lf 6346391609265000529936) (lf 9076680887656518287410) (lf 97316511015053)) (node (lf 138001528610995) (lf 6862999537914772619308) (lf 138001528610995) (lf 138001528610995)) (node (lf 134704738771141) (lf 1157536164304470028) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664576181) (lf 1071972167417741320) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 85837127537679366701088780) (lf 7379517368183718068248) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1515681) (lf 9298239972726016966702) (lf 1515681) (lf 1515681)) (node (lf 67626072694859) (lf 891797393312587802) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578791643) (lf 9224317869750525509644) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 3020201997) (lf 7822257242551085383708) (lf 3020201997) (lf 3020201997)) (node (lf 1663051) (lf 9298113878533520130106) (lf 1663051) (lf 1663051)) (node (lf 17114587343) (lf 945863679390810145) (lf 17114587343) (lf 17114587343)) (node (lf 3375385) (lf 8559982885914686996500) (lf 3375385) (lf 3375385)))) (node (node (node (lf 41784394776589) (lf 878288798419763216) (lf 891810587452260388) (lf 41784394776589)) (node (lf 12416639155) (lf 8855419026968287068190) (lf 12416639155) (lf 12416639155)) (node (lf 7583965261) (lf 9372081032898448162936) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735787) (lf 1098959680723648520) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117110136316053) (lf 7527046280379342618640) (lf 9076743938051301589042) (lf 117110136316053)) (node (lf 4094009373) (lf 7527172396562072010796) (lf 4094009373) (lf 4094009373)) (node (lf 65426781003847) (lf 141296773922830) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 9076437672385918910476) (lf 2023543) (lf 2023543))) (node (node (lf 8117414157133615890572) (lf 6346391615862070296604) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 117111747322053) (lf 9150485879449511854132) (lf 117111747322053) (lf 117111747322053)) (node (lf 138003676356811) (lf 1125988427864424474) (lf 138003676356811) (lf 138003676356811)) (node (lf 114852675792889672658288700) (lf 7231817309306648477710) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11142328850567662002190) (lf 9298113862040845713436) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 8634004080183119200394) (lf 9298077857433082495048) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1810649) (lf 1157552660871446598) (lf 1810649) (lf 1810649)) (node (lf 3522847) (lf 8560090972305744085012) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7526974222789667537028) (lf 954870335466537012) (lf 945864778902454308) (lf 7526974222789667537028)) (node (lf 8120639541) (lf 7379535391378320605224) (lf 8120639541) (lf 8120639541)) (node (lf 50033618231379) (lf 141297176444936) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211025) (lf 115454224138248) (lf 7584211025) (lf 7584211025))) (node (node (lf 14362787992) (lf 8043681215233716191248) (lf 8781560013969997512772) (lf 14362787992)) (node (lf 8523341883) (lf 9150539918246993887276) (lf 8523341883) (lf 8523341883)) (node (lf 9076798002144061571270) (lf 725164212334313492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1117028513516011702) (lf 891789696731217932) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 270365) (lf 7379454319987958022172) (lf 270365) (lf 270365)) (node (lf 47834058006599) (lf 9372026952319524274228) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389369941) (lf 141301337702436) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186097745982) (lf 7231925395697705566222) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 11879702701) (lf 7379472335485979164702) (lf 11879702701) (lf 11879702701)) (node (lf 121509793849541) (lf 9298086866831360507980) (lf 121509793849541) (lf 121509793849541)) (node (lf 133056612303042) (lf 1157559258746617938) (lf 133056612303042) (lf 133056612303042)) (node (lf 3473729) (lf 9224281845351552991252) (lf 3473729) (lf 3473729)))) (node (node (node (lf 113811198828687) (lf 1144046259834699888) (lf 1126015363751493668) (lf 113811198828687)) (node (lf 4094124059) (lf 9150566937645734903848) (lf 4094124059) (lf 4094124059)) (node (lf 51132995625029) (lf 141303753916424) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880275) (lf 909834881834975240) (lf 16577880275) (lf 16577880275))) (node (node (lf 49481915809819) (lf 6420178589958019465240) (lf 9224471024023693590598) (lf 49481915809819)) (node (lf 516153) (lf 7379508373079091216430) (lf 516153) (lf 516153)) (node (lf 14564368585) (lf 1157555956050935828) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302006923448) (lf 8781532961585907662860) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1491118) (lf 7379481341585722294300) (lf 1491118) (lf 1491118)) (node (lf 57729259970569) (lf 9372062982216054931510) (lf 57729259970569) (lf 57729259970569)) (node (lf 6376087631) (lf 882803394304573490) (lf 6376087631) (lf 6376087631)) (node (lf 2105599) (lf 9076689875064563744782) (lf 2105599) (lf 2105599))) (node (node (lf 133603213615283) (lf 7379508364282998194206) (lf 133603213615283) (lf 133603213615283)) (node (lf 61028197556295) (lf 9298113889528636407886) (lf 61028197556295) (lf 61028197556295)) (node (lf 136904835899561) (lf 639588113840177160) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375457) (lf 1107970178647621658) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 13020250244) (lf 3514795) (lf 8560090975604278968346) (lf 13020250244)) (node (lf 133053390700723) (lf 8855247890182446678046) (lf 133053390700723) (lf 133053390700723)) (node (lf 52232104501263) (lf 9298239990318203011150) (lf 52232104501263) (lf 52232104501263)) (node (lf 136904835670185) (lf 891789696731021320) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 927837191354310794) (lf 7379382255796850196496) (lf 1099009158747635748) (lf 927837191354310794)) (node (lf 8254906427) (lf 9372026945722454507560) (lf 8254906427) (lf 8254906427)) (node (lf 64327135043605) (lf 725160913262510092) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 1126007667169984520) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 102815008776331) (lf 8855148807692109463576) (lf 9224317903835385970762) (lf 102815008776331)) (node (lf 96718788214909369626001440) (lf 9371783754641110941742) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16711884953) (lf 1157560354097512468) (lf 16711884953) (lf 16711884953)) (node (lf 68727731871803) (lf 8560181039900245147660) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10920940896786848227336) (lf 7896017197248293535772) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 114912455614661) (lf 9298059835337991585850) (lf 114912455614661) (lf 114912455614661)) (node (lf 6376054815) (lf 1157536166854606898) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 9224281842053018107918) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10403029131) (lf 3441021) (lf 8560235090792355086362) (lf 10403029131)) (node (lf 1098981675520925874) (lf 9371783745845017919518) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8781650092566125297862) (lf 9298276023513268551766) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7516815404) (lf 1071934784021839880) (lf 7516815404) (lf 7516815404))) (node (node (lf 1220629) (lf 7600770206279531741200) (lf 8781541989675883348018) (lf 1220629)) (node (lf 9224227824150620029082) (lf 9297978762848117375020) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134704470204565) (lf 1157555955514064908) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641074869) (lf 1126034055449444360) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 103914386186389) (lf 8855274908481676066840) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445588753034933305504) (lf 7822239241346715402292) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 104576584825608357357961242) (lf 1157536165243994138) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372081034555501002938) (lf 6567707501054132387854) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 3020201997) (lf 9297996768450533867548) (lf 3020201997) (lf 3020201997)) (node (lf 6040436811) (lf 9150566947541339553850) (lf 6040436811) (lf 6040436811)) (node (lf 778273) (lf 1098986069003108385) (lf 778273) (lf 778273)) (node (lf 3522841) (lf 882786895388770324) (lf 3522841) (lf 3522841)))) (node (node (node (lf 112710479093899) (lf 878304192388087836) (lf 1107983372787269668) (lf 112710479093899)) (node (lf 1499315) (lf 9298239963929923944478) (lf 1499315) (lf 1499315)) (node (lf 14027448525) (lf 141300800765985) (lf 14027448525) (lf 14027448525)) (node (lf 140203773485263) (lf 882790193923571720) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 810733705035423876) (lf 7379508356586416799760) (lf 9003083062545895768114) (lf 810733705035423876)) (node (lf 12685107357) (lf 7600977387255553949740) (lf 12685107357) (lf 12685107357)) (node (lf 135804250415303) (lf 1157536164438687758) (lf 135804250415303) (lf 135804250415303)) (node (lf 69277286588502) (lf 7748299120674179547148) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 10551960982613844549658) (lf 7379409283991684235292) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 125907571875973) (lf 9298077846437966217268) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224371956933029675210) (lf 107760797122596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609204125884) (lf 9224065669270903930894) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 16040583343) (lf 9298140883638609985564) (lf 16040583343) (lf 16040583343)) (node (lf 5167996997) (lf 9150539933640156676168) (lf 5167996997) (lf 5167996997)) (node (lf 2105561) (lf 945866983227408458) (lf 2105561) (lf 2105561)) (node (lf 3424565) (lf 7453376399873705295892) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1171471) (lf 1144021519950659638) (lf 1126008766681628708) (lf 1171471)) (node (lf 12416639145) (lf 9371783751342576058408) (lf 12416639145) (lf 12416639145)) (node (lf 120410953392339) (lf 107762944606216) (lf 120410953392339) (lf 120410953392339)) (node (lf 132506789224625) (lf 137447141048328) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10330573028833030774792) (lf 9371900831738748370960) (lf 9003083072441500418116) (lf 10330573028833030774792)) (node (lf 8523341855) (lf 9298122878036193493036) (lf 8523341855) (lf 8523341855)) (node (lf 5973401625) (lf 1157532866306408468) (lf 5973401625) (lf 5973401625)) (node (lf 66528440393817) (lf 1098955282677268492) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1319065) (lf 7379472334386467536924) (lf 1319065) (lf 1319065)) (node (lf 118211393167559) (lf 9298059833138968330294) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832853205) (lf 130852689133604) (lf 14832853205) (lf 14832853205)) (node (lf 140204578824383) (lf 9002812826777043746830) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 16174686381) (lf 9297933719155262193694) (lf 16174686381) (lf 16174686381)) (node (lf 990906280989769924) (lf 8855401037858544992332) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1908841) (lf 1157560359734657128) (lf 1908841) (lf 1908841)) (node (lf 3457353) (lf 9224443974938138624020) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 107762072780933) (lf 3506545) (lf 9224173762259030786074) (lf 107762072780933)) (node (lf 64324987412517) (lf 8043600158137004769310) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858300559) (lf 9372081009808703979598) (lf 114912858300559) (lf 114912858300559)) (node (lf 1117020815994978472) (lf 1098955282677071880) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 44531361898509) (lf 6862891436130552741904) (lf 1126034055449444388) (lf 44531361898509)) (node (lf 67623924949019) (lf 6862972516317008347180) (lf 67623924949019) (lf 67623924949019)) (node (lf 119311307530437) (lf 76968230133772) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528305913909) (lf 1126008766681628680) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 981886983952629915) (lf 6862963498122637312024) (lf 9076870056433054236754) (lf 981886983952629915)) (node (lf 1564833) (lf 9371846805035894243374) (lf 1564833) (lf 1564833)) (node (lf 67626206978123) (lf 88521021095962) (lf 67626206978123) (lf 67626206978123)) (node (lf 68177976049722) (lf 7748542315054057996300) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 3959808045) (lf 6863008536317934354460) (lf 3959808045) (lf 3959808045)) (node (lf 128107668906183) (lf 8043708259921224646714) (lf 128107668906183) (lf 128107668906183)) (node (lf 14967070935) (lf 1157559256599134258) (lf 14967070935) (lf 14967070935)) (node (lf 3383707) (lf 9076842997451894620174) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13624369291) (lf 3359103) (lf 9003056027753991962650) (lf 13624369291)) (node (lf 1098981675520925844) (lf 9298077834343338311710) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 8781650092566125265038) (lf 9372026973210245202010) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574767) (lf 81366276538376) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801187861) (lf 9297870661063897497616) (lf 7748542335944778924082) (lf 46732801187861)) (node (lf 1548349) (lf 7600896322462261133356) (lf 1548349) (lf 1548349)) (node (lf 9002984002601856041108) (lf 725160913396727822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134705544077493) (lf 6567680478356856487948) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 121508719730843) (lf 8855337958876459368472) (lf 121508719730843) (lf 121508719730843)) (node (lf 1728707) (lf 7822257255745224917044) (lf 1728707) (lf 1728707)) (node (lf 121510733439131) (lf 1157552657918656538) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 7748299121773691174926) (lf 2072701) (lf 2072701))) (node (node (lf 12617883788) (lf 9150485866255372320796) (lf 12617883788) (lf 12617883788)) (node (lf 129207314784459) (lf 9298239979323086733370) (lf 129207314784459) (lf 129207314784459)) (node (lf 729121) (lf 1157562556342026308) (lf 729121) (lf 729121)) (node (lf 3473693) (lf 1044916484390027284) (lf 3473693) (lf 3473693)))) (node (node (node (lf 112709673787525) (lf 927848736225869854) (lf 945863679390810148) (lf 112709673787525)) (node (lf 16577454263) (lf 6862963506918730334248) (lf 16577454263) (lf 16577454263)) (node (lf 14027432137) (lf 141303753916449) (lf 14027432137) (lf 14027432137)) (node (lf 1144046262788374734) (lf 1098962979258581000) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 954862087519248516) (lf 9297969740255699828752) (lf 7453376426261984362564) (lf 954862087519248516)) (node (lf 16980091061) (lf 9150503889449974857772) (lf 16980091061) (lf 16980091061)) (node (lf 14967038163) (lf 1157555955648282638) (lf 14967038163) (lf 14967038163)) (node (lf 140204444672215) (lf 7305604284502109274124) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14966579355) (lf 7895918118056491204636) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 8855392017465150701620) (lf 125908377182341) (lf 125908377182341)) (node (lf 9224362949183415074970) (lf 108860308766756) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 69827243663455) (lf 909805195020763150) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 3288719377) (lf 9372026939125384740892) (lf 3288719377) (lf 3288719377)) (node (lf 5436448837) (lf 9371927884122838220872) (lf 5436448837) (lf 5436448837)) (node (lf 9445732885817342951584) (lf 1157555959674814538) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522871) (lf 9002902902068126203924) (lf 3522871) (lf 3522871)))) (node (node (node (lf 43432789811215) (lf 954873085252239432) (lf 1098989367538040868) (lf 43432789811215)) (node (lf 12416622745) (lf 9371846801737359360040) (lf 12416622745) (lf 12416622745)) (node (lf 1089988771796639938) (lf 141300800765960) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 9445818464106941382832) (lf 945853783786012680) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 972878685320454292) (lf 5829873772398985314328) (lf 9002920943954426413126) (lf 972878685320454292)) (node (lf 12819292335) (lf 9371927868729675431980) (lf 12819292335) (lf 12819292335)) (node (lf 8120901705) (lf 909815645347594260) (lf 8120901705) (lf 8120901705)) (node (lf 66528306077785) (lf 7453286323483111211020) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 2953117733) (lf 8043555121041219354652) (lf 2953117733) (lf 2953117733)) (node (lf 117661570228418) (lf 9371864823832450269238) (lf 117661570228418) (lf 117661570228418)) (node (lf 14832804045) (lf 134151224066084) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099197104318) (lf 8560172033800502018062) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1466419) (lf 7600842271570151194654) (lf 1466419) (lf 1466419)) (node (lf 990904631520952460) (lf 9150666036628746534988) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66527500509225) (lf 1157560360137310318) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391829) (lf 882790193923653658) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1677860873) (lf 3424633) (lf 9002893898167406329882) (lf 1677860873)) (node (lf 93091568025198314593222676) (lf 7527109338470707314718) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131405532717255) (lf 9372026969911710318676) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250187) (lf 693632409685573640) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907429036952849072140) (lf 9150287701274697891856) (lf 7748515314347014651954) (lf 82209907429036952849072140)) (node (lf 138001394393267) (lf 8855220876281263800364) (lf 138001394393267) (lf 138001394393267)) (node (lf 134704470319301) (lf 882794047046451212) (lf 134704470319301) (lf 134704470319301)) (node (lf 65978550091828) (lf 1098989367538040840) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 15944730714125) (lf 7379508360984463310872) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548449) (lf 9298086850338686091310) (lf 1548449) (lf 1548449)) (node (lf 52232909905947) (lf 1157522971104264218) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067163835) (lf 8781596011980690964492) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 475182) (lf 7379535384781250838556) (lf 475182) (lf 475182)) (node (lf 972891882211819716) (lf 8043735281518988918842) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 14967038159) (lf 1157533969039278148) (lf 14967038159) (lf 14967038159)) (node (lf 3457297) (lf 6567734525950431543316) (lf 3457297) (lf 3457297)))) (node (node (node (lf 42333143965709) (lf 3473791) (lf 9076897047244492931098) (lf 42333143965709)) (node (lf 1396149973103861810) (lf 9298086841542593069086) (lf 1396149973103861810) (lf 1396149973103861810)) (node (lf 7583965263) (lf 9298276037806919712880) (lf 7583965263) (lf 7583965263)) (node (lf 69276749652014) (lf 909808493555515400) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 117108525703317) (lf 6641602564839673528336) (lf 9076707909254282559538) (lf 117108525703317)) (node (lf 8389107771) (lf 9150422824656682041388) (lf 8389107771) (lf 8389107771)) (node (lf 48934106587207) (lf 78067741761550) (lf 48934106587207) (lf 48934106587207)) (node (lf 9150688575524852891828) (lf 7748272099076415275020) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8117288054694580748428) (lf 9372026936926361485336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5100863557) (lf 9297996781644673400884) (lf 5100863557) (lf 5100863557)) (node (lf 122610245066955) (lf 1157559254988521498) (lf 122610245066955) (lf 122610245066955)) (node (lf 8389615677) (lf 9224038647673139658766) (lf 8389615677) (lf 8389615677))) (node (node (lf 7449485359) (lf 9298077833243826683932) (lf 7449485359) (lf 7449485359)) (node (lf 120410416439435) (lf 9372080998813587701818) (lf 120410416439435) (lf 120410416439435)) (node (lf 1827025) (lf 945864784204152902) (lf 1827025) (lf 1827025)) (node (lf 3408159) (lf 1125981278890655764) (lf 3408159) (lf 3408159)))) (node (node (node (lf 112711552835717) (lf 878300894926897196) (lf 1107993268392067108) (lf 112711552835717)) (node (lf 3825655833) (lf 8855211866882985787432) (lf 3825655833) (lf 3825655833)) (node (lf 16174948497) (lf 88520215609352) (lf 16174948497) (lf 16174948497)) (node (lf 1144045712696787118) (lf 107756703219720) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14429905055) (lf 9371783738148436525072) (lf 9076689904751377694788) (lf 14429905055)) (node (lf 4228341815) (lf 9298086849239174463532) (lf 4228341815) (lf 4228341815)) (node (lf 135804653068487) (lf 1157560353694859278) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310192311) (lf 9224065668171392303116) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8191210140627843104910) (lf 9297870667660967264284) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670170696942895236) (lf 8855419039062914973748) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8389369947) (lf 141300800765988) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711704186634747998) (lf 1098956382188896270) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 7583703085) (lf 6420241643651337650206) (lf 7583703085) (lf 7583703085)) (node (lf 100344237589254090412032012) (lf 9372062992111659581512) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1990891) (lf 1157552661676752978) (lf 1990891) (lf 1990891)) (node (lf 3375425) (lf 8781559987581718446100) (lf 3375425) (lf 3375425)))) (node (node (node (lf 96217938911371) (lf 1117009268907638868) (lf 1071972167417741348) (lf 96217938911371)) (node (lf 16711622809) (lf 9150512894450206359592) (lf 16711622809) (lf 16711622809)) (node (lf 48933972369477) (lf 141302814277640) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662547) (lf 1107983372787269640) (lf 16443662547) (lf 16443662547))) (node (node (lf 50031738724379) (lf 8043483061248158040088) (lf 9076743949046417866822) (lf 50031738724379)) (node (lf 17114325167) (lf 9298276000423524368428) (lf 17114325167) (lf 17114325167)) (node (lf 14564384969) (lf 1157540562887917588) (lf 14564384969) (lf 14564384969)) (node (lf 136905775554793) (lf 9224173754562449391628) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12215238824) (lf 9371720694350722990108) (lf 12215238824) (lf 12215238824)) (node (lf 57729796874311) (lf 9298239977124063477814) (lf 57729796874311) (lf 57729796874311)) (node (lf 14832738461) (lf 141303753916452) (lf 14832738461) (lf 14832738461)) (node (lf 1056893) (lf 7748524301755060109326) (lf 1056893) (lf 1056893))) (node (node (lf 3892756531) (lf 9297942726354516951070) (lf 3892756531) (lf 3892756531)) (node (lf 61028331806795) (lf 9372081008709192351820) (lf 61028331806795) (lf 61028331806795)) (node (lf 65977744687144) (lf 1157562559563251828) (lf 65977744687144) (lf 65977744687144)) (node (lf 3359067) (lf 1044919782924910618) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 40133852274697) (lf 3539321) (lf 7748524308352129875994) (lf 40133852274697)) (node (lf 134702859460787) (lf 8043618172535514284062) (lf 134702859460787) (lf 134702859460787)) (node (lf 131405532717199) (lf 9371927891819419615318) (lf 131405532717199) (lf 131405532717199)) (node (lf 7583932461) (lf 891790796242665480) (lf 7583932461) (lf 7583932461))) (node (node (lf 792721505079378060) (lf 6420178585559972954128) (lf 9224254840246463135794) (lf 792721505079378060)) (node (lf 138001528610971) (lf 8855247897879028072492) (lf 138001528610971) (lf 138001528610971)) (node (lf 119311307415701) (lf 945844441829752844) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104933028069) (lf 1126015363751493640) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85837127663781805736280084) (lf 9297978751853001097240) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105529) (lf 9372026949020989390894) (lf 2105529) (lf 2105529)) (node (lf 50033349713947) (lf 891801247240732698) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578660539) (lf 9076870017950147264524) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 368677) (lf 7896044218846057807900) (lf 368677) (lf 368677)) (node (lf 50033081294923) (lf 8043744288718243676218) (lf 50033081294923) (lf 50033081294923)) (node (lf 14966972575) (lf 1157540566109143108) (lf 14966972575) (lf 14966972575)) (node (lf 3408153) (lf 9002704743684521541652) (lf 3408153) (lf 3408153)))) (node (node (node (lf 41784394874893) (lf 878304192119652376) (lf 909824986230177828) (lf 41784394874893)) (node (lf 12416639155) (lf 9150566932148176764958) (lf 12416639155) (lf 12416639155)) (node (lf 5436448785) (lf 88520216551438) (lf 5436448785) (lf 5436448785)) (node (lf 132507192090799) (lf 1107966880112607240) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626117) (lf 7822194185559232315408) (lf 9224317890641246437426) (lf 99516339626117)) (node (lf 8389107757) (lf 7896107278036934131756) (lf 8389107757) (lf 8389107757)) (node (lf 12617996333166656897094) (lf 801729253887852558) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 69827109511255) (lf 9224011624975863758860) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 34636696870927) (lf 6420178592157042720796) (lf 34636696870927) (lf 34636696870927)) (node (lf 125907840344261) (lf 9298059832039456702516) (lf 125907840344261) (lf 125907840344261)) (node (lf 138003407855819) (lf 1157562553523453978) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245789) (lf 7748326143371455447054) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 11879702671) (lf 8043744272225569259548) (lf 11879702671) (lf 11879702671)) (node (lf 8634058123378647646346) (lf 8855365006862502707272) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1810641) (lf 1157555959406379078) (lf 1810641) (lf 1810641)) (node (lf 3424553) (lf 9224173758960495902740) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7527046280383705464964) (lf 1080971125033140276) (lf 1044943972181000228) (lf 7527046280383705464964)) (node (lf 3825541145) (lf 8043618178033072422952) (lf 3825541145) (lf 3825541145)) (node (lf 49483795300435) (lf 88521021014024) (lf 49483795300435) (lf 49483795300435)) (node (lf 7584210993) (lf 127550328438792) (lf 7584210993) (lf 7584210993))) (node (node (lf 117659959279768) (lf 9371846788543219826704) (lf 9002920942854914785348) (lf 117659959279768)) (node (lf 4228309023) (lf 9298113870836938735660) (lf 4228309023) (lf 4228309023)) (node (lf 1777753) (lf 88520618442772) (lf 1777753) (lf 1777753)) (node (lf 1144050661371592886) (lf 909804095509135372) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 270361) (lf 8043537106642709839900) (lf 270361) (lf 270361)) (node (lf 5302198343) (lf 9298276004821570879540) (lf 5302198343) (lf 5302198343)) (node (lf 6241820701) (lf 127550328438817) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711701987074490430) (lf 7305712371992677990414) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 11879702697) (lf 7527046288075924013086) (lf 11879702697) (lf 11879702697)) (node (lf 112713566560397) (lf 8043735291414593568844) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443580645) (lf 1157560358258262098) (lf 16443580645) (lf 16443580645)) (node (lf 3506497) (lf 8781596016378737475604) (lf 3506497) (lf 3506497)))) (node (node (node (lf 783713206245908618) (lf 1135043458626453624) (lf 1071984262045827108) (lf 783713206245908618)) (node (lf 8254890043) (lf 9298140890235679752232) (lf 8254890043) (lf 8254890043)) (node (lf 64327672045651) (lf 137449758998536) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880243) (lf 945863679390810120) (lf 16577880243) (lf 16577880243))) (node (node (lf 102815008792731) (lf 6862900447727854010392) (lf 8560235117180634153034) (lf 102815008792731)) (node (lf 516145) (lf 7600896323561772761134) (lf 516145) (lf 516145)) (node (lf 16711885013) (lf 1098959680723755028) (lf 16711885013) (lf 16711885013)) (node (lf 9445854496202495295672) (lf 9076680866765797359628) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1384489) (lf 8043564128240474112028) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877828) (lf 9372080996614564446262) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8523604059) (lf 1157532868319674418) (lf 8523604059) (lf 8523604059)) (node (lf 2105597) (lf 9224263827654508593166) (lf 2105597) (lf 2105597))) (node (node (lf 102266796671155) (lf 7527082316872943042590) (lf 102266796671155) (lf 102266796671155)) (node (lf 43435743043599) (lf 8855419053356566134862) (lf 43435743043599) (lf 43435743043599)) (node (lf 128108474212521) (lf 693631310173929480) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408225) (lf 1125984577425539098) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p35526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4c5b485e909de1dfc5bf85cb0b82187430d8aa916de47ec1f8803300a2016446889951426098412e91f0a3f71df43c18b790efe2dfc3c08b7d0f262da42f4861b16de1874554868916ea13bc2e38325063e129c8f3803300a20164468899523f6284a904c323063206c25bac77d0f062de43c08b7d0f262da42f4877f16fe219c5ba868b241248545309160a42b0d5c8c785e31bc948262e085cb0efa1dfc5bf878316f2186c5b783f107ce00a4433861d24122aa2909c7830f0248462ef86088f271df43c18b790efe2dfc3c99202a41b1e043bf831f0632178c35d86b106b219e40068224a3fb134c06e47938efa219c3c187810b96171c2e091fd0f260cf41f383f1073600a430585df0966296e00480068f271df43c18b790f022df48fe8a5b0bd609843c9877f16fe219c3b985cb0b8e1704192831f16ea1a2c275855d0dea20543c287ef0c3a2aa48fc88d1003a248407780a7091a0cc4906520f8052001a8fec77d0f062de43bf8b7f10ce172c2e0861d155247f4906c3e707e200a4904c057000d284e3bf877d16fe0b042b2878316f211140ed81610f022df43b983250dea205440b87850f0e1eac3ca88010242025c2d880f10282019c8e38a12a3fb1df43c18b790efe2dfc30e8aa9241a1e045be87730b8e1704192831f06320cc419e8b750d1613ac2ae92070bce1bd440a87850fde123405380ef124202ac8fe520786460c7c0c647938efa1e045be878316f20c8c18f87930bce17ac0c68a5aa40b04ec0178006a4031e543c387a101cd1e4e3be878116fa1e0c5bc877f16fe172c2e0861d0c362aa45b7920d241248141f8803300a20164468899502c2076c2b282c123fe1e4c3c287ab0242048c90084f3240e2482906c77d0f062de43bf8b7f0c362dbc30e8aa90f022df443385c7064a0c8c18f831904c609744908b2d01de02e40d8920b8092001a904c77d0f022df45ba84eb0efe2dfc345878316f2186c5b7861d15521dcc19183190dea205c3c3879523f223440ed81b123ff00cc02888d102c247fa903c77d0f062de43bf8b7f10ce172c2e385c1064a0c7c07780bb0c3a186c0038aa916de01241f852058efa1e0c5bc877f16fe0cf4901c61b16dd4806078877d0f022df43c18b790efe2dfc3b985cb0b8e17041928319014e12cc09c8689132a1bd408b88170c3a186c3c38aa916de1e541f8805111a2076c8ffc445013547f64ca8059027947ee13191fa9047209441151fb81de24828fcc5cb064a0c8c02880a4a3ef1a2c275855d0dea47d62459199102947ce3c087830c1547c60b68d62a3df206441347a78f1a1e9a8f6cd8b051a37aa8f5cdf7051a363a8f4d1b90551479e3be878316f21dfc5bf8323063218740d68aa8a3cb1a0c1508206a3c7174c10351e19b8a0ff46f951df8056044a8eec14d0219476e1e483a4a3b3172c2e3800b0735475e26991cca3ab00ac00351d3842605ca8e8c77d0b3a173a081c56d020604ea8e7d1cf056e0acc4ba51cf92ca0afc4d351cd86560dba8ddc44f2375472e8cd8122a34b16e43be91a4a393112400391a706520e5a8e3c3110b72055a8e2c5e106b1470e013805ea38316c43ad882f0ff946fe0b282c705d20c9a8ded1af0a9107760ee81aca3770cf41cb51b9804e001a8dac329089216448da91a90b9e0ea427e83588ce31e0c2298670992f325c64c8326a36f1e0c33851b58ace15a41ac51b38fb20c1a8d8c65b0c7146a622491a90b9d46be236846f0d0215328d6c32906ad465e8cb8306a35719cc36d51a9871210a28d3c32b000d4696214842f0c2a19428d1c5db000d4686013805aa33f1e34404519d8f0e205a8cdc5b10f5620943ff5199904a1fba402c78b100a16c28cbc7d7105f20c44175195a0fa147c83947c5904a1f128c9cd491a8a0c9a8c8c5bd0735463e2f08356853b13ac2464245853a09143418206a31b181c37f518b992632441935189867a12a26bccd791af60c9a3e3c123042e1eb440c87c6a30f19ec2ee42cb8596089a8bbc32922ed461634185dca3071d8437047d190621f428c0c6130bb90da619583688ebf1dd43af517f8eee159418381230fb245f641287aaa2f71dec3328307101620343ee51798eee1dec3125177893211c28bac8310fe91fb641887eca2e71e0c3bf877d181e18bc6034a638efe44945884a6186460c6400581b094bb1e0c3c08a6314ba17a4530517187e60e9a8b7c4d301c145b61ff83a6a2d70de463e51698cea1ac28b3c61322cb1e0c3be864ea2c7083c0b951618c3a2aa28afc3c306754576196800b07be0d628adc323063200a400583df0352018a8acc48108c5455e0068006a2ab045c07d5153818a001a8a8c4b508c9453e3478462a29b0e2c304514b89020cea8a4c6bf08c9451e1518724a28b37d42408daca287002c0035141815a340a89fc3cd074902c608b80b0a2771e043bf831f06321acc89d8224a27b083c0fa513b8f021dfc24d86b0a27308440fa5137804a020a89ac3c3074944a61fe83a6a24b1e0c3bf9129224944ce005911ea2630f1c1d2512f8f021df426886d8a25b0a2c0fb512b867a0f9a894c7830efe187c3108b1ca24f064c0cf8d56a24b2a6430d8a96a247045c01f5121833e35aa88fc025000d44766998dcf0a3e376288dc5d90bae44662698472a22f187c3108c2ca22b172c2e383670729) (ReplayFast.packedGroup 6 0x1df48d552738f021dfc24b91f98cee1ac28a0c8190f4131b62e58325064601d4051478f8efa1e0c3c5893706460c7c18c800900164504636818d0bbe2dbc112877d0f021e0c61c878b126e002400591410d12098c279877306460c7c636818d0bce1bd440b87870fb6204c3c787c90bbe2dbc8fe8a4903de47e43c982df046d45063bf877d0f0630ec3c08c390b8e170418f8319228147f63c1877d10fa484c003800924261df43c1887d000e002c3c589370efe30ec3c08c390b8e170418f8319228249cc93a86790d121df43c0878318721e2c49b826309e61dfc3b985c70b820c8c18f800b18da06342f385df0dea1ac48b0881709561e1c3ed91fd23f31df43c0878318721e2c49b826302be1dfc61d877303f205d45d88b1f056e0b6418381cf039a23a40268af498db1e2c3c1878123f231b48ec5273a4ea19e4909878b0f061df443e87810efe0c8c18f86b30bbe49cc0035275a4261e2c3c1877d0efe30ec43e878118720c8c18f8319000e0024005822516ba1a349388b6f0bbe49ce8ec818d23f149c66b98d03041a363a926d24d1b8149be4e78565015249b66cb8a1301c949ae3ed8306a4270c940129212a4d347c45695141896608bc60b914116b9499e2f08608a4cb1e0c3be85cb234a1952931c15f01d2026c930c7a110321e5292fcc1701862d723c5c03324ae1e0c3be877f187621f43c08c390b96170419280070f160094013802923ce029c8e389cf149205742b28d970f5a1e1c3f887cf1042496c3c9922501aa0f9c6128331094e13942468c168f9f1dfc3be878318761e0461c868b0d1a305c05e8b5c8f1b207c11d878d0f9d1e2e92b80330f061df443e832506320c440038025004e00a48f391c7139e292460488210f26035461285870f1603cc5d8824705451e2e3bf877d0f0630ec160856502ba1dcc18c831102421ea43d8878f0f161ed441581470e7a0b6c38082a9176120863bf877d0f0630ec160856502ba1dcc2e085b905be208409087a90f621e3c3c587b51056051c39e85810e021534617482185be1df43c08783187209643bf8c3b058215943b985c10b720c6418880f501e630bc5d8854d05461c040f7873d046e208492ec8310f91496e3bf877d0f0630ec1608565064a471c524878118721dcc2e085b906320c4469b8cd301ea03cc09f8c2f17621534151870103de1cf441082470f1e1e4c3e48259046d30263be8783064a471c3bf8c3b0f0230e42e385c1063e0c64344868b0d1a305c5ae84ad0452302492cc24701c130263be8783064a471c52485cb0b72119c2698c2f085203d46048cb51a4e0ffc69152578b8e0c9418f800901dd479e3bf877d0f0630ec023804523ce2b4a8cdd19b024149563c1877d0b961704192832306320fa41d8802d005e0eb461780a10276471c60488e9139e292403780f51969494e2e585c10f56365c01983f0a4a32074927c8070f49493663d83751b51492e0168006a42f17b490b52498f061df40e48650a48f36f46e683fd1bc5487612886da9b2f0b0409147e78fce365a537c7830efa29bc2f4921c94df1e0c3be8a6f17a52df62f58b7ca48b49043fe52058b820c9418c920501911e263c48796a4871e343fd524190621ed28f7d1ef0fe1365e6cb8da306f231a291fc00d06b1471600691c4a47b134c237523b84621b3291cc28f03ed48de3c0877d0ce61b6491ac4b508c147ee3c0877d23f548ce33c82212463091c1015213804e471a8fdc4db0db10d861b083388fcf1f9c1be91faa3ff171c2e58397242547c63c1877f0efa47c48ff8c3aa45f06c48f89200a45b1e043bf867904421aca915c475067148a628e8464a44f0294474522595a6488e3bf877d243e186c30f922191a22bea90fc7830efe1df461d88d123e148762f78a86a43736b41e38dd294df17ac53752198f021dfc05b80b50d69485e0108c76a4231e043bf877d187a1b0c61452038b621bd48ce8800a4031dfc3be878318760c8c18c81b123ff187c57d51f18f061df48f851fb86ea36f28fcc7830f0218443be8c39126e2a1c5e985ef004631da8f8c61b23cf188457a51618f061e042e585c7072e18228a0c68d228131b62ef860a97e71e343cd4ad391a22b4a5bec01d18ed2de613c819496eb15146974b6f8f021dfc2e385c10d661ad433b84aa96d3172c192832300ca018c01280a28f8f05743e34ad38efa1e0c5f9877f15a62fda596c5cb064a0c8c0524ad38c3a2b4a554c31906461df43c18bf30efe2fdc30e81ad15a5284e3d588250f3d26563c4880a9243010c00348d186460c640d447e798da31a41b98c768d7720343f346b58d76174c35a47938f061dfc3be8b7f16f245843be878316f21dfc5bf87932405219e05384b28f271df43c08b7d10ce2484131815f0f262da4277878316f22654904805111a2076c90091fe932b1df443389210f262da400f91f911a1219e5ba877d0f022df4191831923e247ec43380bd016e2cb44ca825d142606c2433c77d0f062de43bf8b7f1552186c5b791f116ea219c2e385c109662984003804923cd47ee5548b750efa1e045be877f16fe0c7c18c868d165a02f411751f18efa1e0c5bc877f22c22dfa554c7830f021e4c9088aa8942700cc3be878316f21e045be879316d217a4277877f16fe284c30d88d100a22dba554c6890efa1e0c5bc878116fa)) (q (ReplayFast.packedGroup 6 0x471c2e58323014201043bf877d0fb218744768b25181e00d40388c848fb301043be8ad9153627a4577863101ea34ca08ac5cb0b8204523e3c0410f021df45da85eb14cd1e3e07b80f314851e1632d804081870a440ca40918122226c01d88c4812300dc01c897680831f6402080910f0a32a2048c7c700821df43c18091139e0c642e08325027a1dfc43e87810fb6030c3c786b481871df43c18091139e0c6402085c1064a04f43ed92190f8e21f42e580c3240a0fb23edc7810efe02fc06086b48f0b1f1c3be87830b960c8c1928041014a23a43ec85c1063202444e7813d18f6022c6698785001a0fc23c2c77d0f060c9402085c1063202444e7813b00561e123ecc31900821704192877d0f0602444e7813d0efe30ec3c08c390d161a3492f47cf9a4e0f3464647ab82ba03a4509811e8f0b21f4003414588ce12aa049c3190622185c15440918f8e02443c287ab00821e0c3be85cb0b820fc43e78093028a305c19e8bd28f9f1df43c1804106320c8c0d88af50b960c9401a92268f8f01043cfc32306321e4e9178ad28f17172c2e08323063200bc246c1ad022b0fb493440938efa1e0c2e58323064a010405288e90fde1eac3bf8c3b0aca05743c08c390b821a2c27581151b2e123401b8331012504563c1877d0b8e0c9418f80a7015604520a2c77d0f06172c191832500820294474877f18760b042b2815d0b8e0c7c0918c55014e007c08ac0ef126d024e1f88aa881231df43c1815d00821e0461c85cb064a0c8c3cf881501222d74049893709e6098c07380e5014e0294474801d150e1dcc191831f063208bc0c686890bce1bd2049c0410efa1e0c2e583250646489c3be87810f0630e43e38c2509ca1ffc3db877f187615940ae80410ee6045417e82590f26034452485870b62052c049808f18a9045640a877d0f0602445ae878118721f1c61284e50fb61ffc3ec87b70efe30ec160856502ba01043b9831906220c1c08a87cf0de21b0c3c980d11492161c16d85b1176207e415180f10f1605140498c548fb71e0c3be85c7064a0c7c18281d9150e03bc3be87810f0630e43b987cf087e1bd23e3c77d0f0602445ae88150fb21dfc61d82c102ba01043c08c390ee6172c192832301a60354524879304b20b7c18381150f9e02f40528c1711d213ac0ec86f5150e10fe2f39206822b171c192831f01dd02463ec87b70f3e1dfc3be878318760b040ae80410f0230e43b985cb064a0c8c12e843f126e04542d184e5184a034c06a8a490f260b7c183814b00ce028447487c701211e3e253878e8f8f1e0c3be82ff011a052c0698a4881231df43c18781187204542728c250b461e7c21f893704ba1f643db877f18760b040ae80410ee6034c06a8a490f260b7c183814b0122315208ac77d0f061e0461c879f087e24dc2e38325063e045405380ee8f171ffc3db877f0efa1e0c61d856502ba01043c08c390ee6172c19283230d861e4c0688a490b0e16c40a28067011e028447441158efa1e043c18c3904ba1dfc61d868d0ee6205437a879f087e24dc2e38325063e03bc08a878a8f1f495400341158bce1df43c087831872082408a80410b960c94191831f014a23a401b8aa90f1e0634537478f8b96171c1cd800d067a033a3c5c5e70efa1e043c18c3904ba1dfc61d868d058215940208323063e1f1c62a818d03062a1a21fc25d02ba13cc05480e480831dfc3be878318761e0461c80330f1624dc0af84f304c601045ae926f0efa1e0c3c7887d23ce001a0e6c15f0aca02a46cb40418efa1e0c18c80410b820c943c7887d039a10fc00380270272273c014868923fa29240198821048e1e4a21fc0410f1e1df43c1887d087e001c3be87830b820c9418c8025004e00a409c925b139d10fe020878f0efa1e0c3bf8c3b10fa1e0461c85c70b820c9418c868b182e12cc0039133004e00a409c8c09139d074e3c0877d049219fc36d404183a61e3c3be87810f0630e43c5893704c613cc0af80330efe30ec43e80a70fb6001c01291f701d21e7c3d087850f0e1eac3ca8d97139e0114020804715ea23a456981d5087e026a8fbc7830efa172c1928323063e06340518a87003a23a20e9c78f0efa1e043c18c390f1624dc131887d063e0c642f381d3045e029c0038027005247dc90f8c16a3ef1dfc3be878318761e0461c87730b8216e434591f71a6e374422d851f0a9230ba90fc7810f061df40e9831f063208bc3ed80a718721e2c49b826309e6057c019877f1876030c93689ce83a707343c087830efe19e411085df0d6218240e9833d0efa1e0c3c7887d0b96170419283230632001c8998027014604e458fc1a900c9074e3c7877d0f0621f42e585c1000e00a490f83e715a507363be8783039a2a1c18f831903a608923edc77f0efa1e0c61d85650aba273c0618c1683a7029c3c7877d0f0647f4524878118721e2c49b826309e6057c3bf8c3b10fa1dcc18c831101ca001c3d080270f0e0a8c3ed8bb1056e0b6c18381d903a623a40218af4839b1df43c191fd14921e0461c878b126e098c279815f0efe30ec3b9831f24ea029c92982cb15ea0afc07280d90f4205d43c38b1f0fb60b8c0e68306a4a749d491280a70f1e1df43c0878318721e2c49b826309e6057c3bf8c3b10fa0394003879f008e1e144e780c90aca129c9295275863e0c6411251ab8f02) (ReplayFast.packedGroup 6 0x335a244cc69004631ec3bf877d0b8e170463984a9090230621ebc67d225d014e3be877f064a0c7c2e380ef1272008c3c08c3d0082007c3cd8c7b0f2e3172022c77f0efa0c942e585c706460c7c05188ed008a0f5c07789391242014a1ebc7910efa1dfc2e58323064a028c47687830f02299c2f083d7091218221ebc32306221df43bf85cb064a028c47685b9085e072c1eb44898f061df43bf85cb06460c9405188ed14ce1e442f087810c16179c0538331008a010422281db02c230f43b985c70b7218ac932866502ea202c5bf880d04b21e7c40d87a30fe646ec60c84eb0de61bd435e92110d1e13745b0845b01ca122449c855f016a27423c8c0450b961dfc3be85c107e248045fb4053991231740458cb0808b1dfc3be8881064a16e41888045149a055c90991b914b6014a022c77f0efa22043f48009241e1fa4053877f0efa01144e880330082172c1918325014623b422281db0f0617042dc8429181e01bc3c88cc701e203d40798c35176e153466283fd0e42193c667481787be00a402e47e98efe1df402289d10b960c8c19280a311da171c2dc831f01de24e440b8821196201bc607915b08511e6e279844503b605842f4801f01360e143cd87e30fd1205e3be877f064a0c7c2e380ef1272008c2e585c1072e12cc5ec8c19003e02ac62e405380461dfc3be85cb0b8e002c1cb87eb249a2f62022c77f0efa2204022800700aa014c40b8afa808b1df43bf8041008a011c57d861f17ed208605380230efe1df418f831910412486011877f0efa0c942e0831f0632029c09e8821845e27440548b60902f1df43bf8bf70c3e01023cbc0230efe1df42e385c10662121c3cb47eb80461dfc3be8781187a171c2e0831f063208bc2598b610d1e30623ccccbd0efe1df4468819f15f51e5e2598c1887af1dfc3be8c0f00822c94318877f0efa303c3c18b250caa01c4667429d900e1e62050c1db088a025a011c797053a1dfc3c083250b96171c2e0831f063203bc050802316de0e5c1128679048e1ac406e84d30955008e3bf877d0f0230f4192831f053a171c077893909e6098c34480230bce1dcc37a815f0142205c40c8801102a20943f58881066227244108921067a2fdc3cf8041087a1dfc3be88810ee60c942e085b9063200cc8dc813913a2158c2d883d7073a152461a85150a3234aa490c77f0efa220405088210ee61a2401185e7064a0c7c14e85c701de24e43c08c3d11d21e5c2e0831918320d6405589d1027a011c543482186820d1490647878ce61b62050c78100461e5c3c1860880470a743bf877d0f0230f44408041064a171c2e0831f0632008c09c813d004e03bc49c80a117b217a463b801f11da012c00340a18efe1df4192829d06321704011813d0272009c44091d9000d008e3be877f053a1e0461e8041064a172c2e38323063e0284077839b12722f642f4802318ed02863be877f053a02845ec80410efe1df43c08c3d0bd20c942e38323063e03bc63b89390047008c3c340a18efa1dfc4e8829d0f0230f44408041064a172c2e3831f01de0e6449c80a1001620845b49207151a2df449088ec904327243cb829d0f021dfc3be85c10b720cf41ef8c190d6202ac33a8cf71a1633c42a3851d18691e5e3bf877d24421df43bf87970d5e2d842ef85e30efe1df43c08c3d0b96171c191831f031a0e6c5468a6f02d6358a3cbc77f0f02177c2f1877d187a01042e585c711a22bec3cb839517b217a45ae47978ba61e5c3bf877d110248f23cbc5df0bc60a743bf877d0f0230f402085cb0b8e17042558c190f2e17a41cd8bd88f2f33e46d184831bad0a763bf877d1102172c2e09225053a17442e985e310420f9c004920e876319dc89d429d8f2e0a743bf877d1102172c2e383b107322f643f38357894e00341ab43b18f2e0a743be877f15f6489444087810b8e17042dc91ff1392129c0068c190d6219d433984dd18520ec461a845d17a7067c6ae43b18a8e0ec400347978f2e48225dac0b9000d2ec633987b58bbe17723cbd22500920024570479182c201bc2c580970f221e5c418880d0f6a1ebc0a482fb02352b863bf877d155322040034a6780821dfc3be85cb0b8e0c8c18f818d07322a3490b8bd8853b489405080330efe1df45338029008e0a7457d8ae115522d760cf8d6295c348943c187810b9617042ef860907160f9a554c77f0efa1e0461e80410fb30c8c18f85eb0f0f0634546429d80821df43ec9225014e1a2402087810efa172c2e0815d0aca0b0409187ad0c3a1e1c1f38af90fe20cc4253829d15c1299e1958a5b01430cac0508aa9244a455c5334aa9a41202841958aa924d12bd626980da9553299c543c7810efe0c7c18c8a87000e0d2c11286b4950f178c3c0877f0cf21ac41a5800694cf172c4e7c5c107e127262f19272926f19cc91b84750d6123a60af826309e6039492886f4918b20ac3d8c8070f61226e1a583f09043172c2e088210bb921f62f185dc8f1f1e3c4e489a901f225623c7c78f144e03d45d548218bc60fc23f7c32b0bb91f6e6528d2f022e33e23c5c33d07e10ece19586772231045608a82910516364a050c323063206b405041159a7e0a3468b40a1814200b408a40a18f160c8c1889209022a49a41d883ad076645940e585c106320c9409d80410efe1df405089d10fb318744bb40a1864a))) (q (q (ReplayFast.packedGroup 6 0x484625a84bd20be0dbe212836ea41310945e25205833e05ba5bfc1f716fe11925e2c02b178910c628e83a6885710c42db842aa4031dfc6f98d6b1b4a37b467e8731090e084c5a947c190621f028ffc01318f147f600a8cc096c31e043be86db04622d828fbc231181d47ce00a8cc6a3cf147c1d351df8e46472e28483a68f0b1d2c3c251c7802a333a5b0c1f716d21192244c77f0efa1222584cb0916d22d825c8c0410f061dfc5c8515b8e6237925b0c77f0efa2d825c8cb910e0a301a89dcdbf1b8636f46e28cf90e960102897c14d23bd44663bf877d0a8a19ec391416d841e05b2697d153045d092e12586da9a371e0c3c085cb0b8e184430585e1072d345e2e585c7067e0e525e5c7810efe2f543818bca864b0c942e58323014533e632d8dbe978317ac5364a698f0629a45e085ef0bd62efa5e0c7830f0230142f68bc0998b15041e04cb18efe1df429f87229933001c05d80da98f71b140fb4c738d1a49c261ccc391bdd29a63c1878114d130f62a2872294fb371461e8dfa94d71e0453d8a7d0bd229aa589c7830efe2c4c30e8b1698d3067c0ca4c5d802a36f261ec4bd1bc130e66df84bd1bb130ce106817295031e043be8041186617ac5404c2d8f061dfc0208c2d0e0a2e9261ac50908c92e8e3458a7897431cc438747d98f061df43ec4b8d8efe1df45c68b6917461c0c5d0489b8b96170444d4c298e961c42612c61b15a5307e1b8817f0c2130766978dcd1833148c1d34b8d8efe1df45c68b9e981f09e40fb413da4ae0c942e0831902792f26290846494f71e0c3c08bc9185617bc53d4c0d97b21b7a58acc0d162a18bc6024c09833a0652601c4ab0d6130060d9819697af373492383a696fb0fcc0d9865495171e0c3c0877f16f929be3c0877d008229bc54585ed17ad2fde0a680e0827b02cc09e4bed8c5e065a5cac80d0f061df45c8862f17292f6611881f694ef12f42324a758e060e9a534ca7514ee17a45344a8b8f021df45378a8a8c771d2c31d4bc5829a021a5dbcdf51bbe27246d64b8d983a1c1460f4b8b84f2065a5bfc6c50e212df661b8a850bde2f425b4c7090e0e008a5b0cb0918061c146004b258522065a584c77f0efa2e3c5ca870317252a5e1e38d1a95272a5c3168a92958f1df45638ad895c3063c3828b16958f172c1ce85c107da1e0c5638ad5152618bc4904aa98e062ae2546cb8b150f18745c64a67873a1f3c291882093a30f0c1d149cf86e60cda49cc1a3194d24861e68ca691db2ab43848aca91032acc3828aec90430f34656480d8c6618c4020480b80de01c44f847f58a460e923f9cbed17d6187456547eb95a61e0c3bf8bdb0fd318b4563861d17b91f665848bc50c5e2efa3e4c15d0156097c074469b8d361aa42ee47bd8b261dc23d2c59909b91e8616987448f3f113c2b485ce86af17642e883568ccb1dec332479d8efe09c435186fa8f37059409e47998cfe11ca3cbc5b1248a052a3c9c15d056a03dc08f4527828e149c92187bc891b083c1098fb8823719dc197849b08e1011601483ba8047046c3be877f004601140128aa88047008c004879a891319ec392411b86460c643c985cb139e008e022802315c2009401685cb0b820c8c18c848c8047008c3bf877d0f0230f419285cb0b8e1704191831f0632002c006813d014a08bc07789d111da2d8449c80a91a063174347801f18320d145ec40d187da0d4a029c7830f020e2c93340458f3201143bf877d11021e0419285cb0b720c8c18880530f2e0e2c05188ed0f36046c244815701a603445bf86df242231f40458cab097f00248dc44898efe1df45268053008a172c19183250f2e028c476806f181e0d9c61485870f0230f4272838b0f360c7c2e3811b01c201b459280a7008211140b0802311021dcc2e08319048e05d41138a8d23e62d842e98489017602dc254800711a227442398afb05720edc01a91cb07ce158c5fb44898efa1dfc0118781187a30643478d7302d6488208dc31f0646011402987970efa1dfc49c85cb064a028c476838b097e122401183190b82171c254879f044e07bc0458781187a13cc131879b014e05842dc8311048e03945bf80d90f3a1e840ab8831103203c43e487ad046e0bec16b811b176e03fc4e844bf8efe1df43c08c3d127213cc131804500a61e5c1c5879b014e01042e58323064a028c476844503b605842f3835b0ee616e4188845b09a6475c0728c2901b61e743d281571062201c3fa880f097e19942bd862b186a1504216479f8efa1dfc5b08939008a014c3cb838b0f36029c2f38781187a1dcc60c868f11d11e6e011877f0efa0c942e385c1063e0c6411780ef0fd612cc5b089391a0602b460c47978efe1df43c08c3d00821f643cb8323063e091c0c6817a8f2f008c6f28d630efe1df418f8319044e362c1078b6080a71df43bf80410f0230f45ec85e900a631dc3c08783008a18242f0877f0efa22041b684d30911014e3bf877d17b201140118781187a22040208783064a172c2e385c106460c7c05188ed02c2076c045801f0042014c49c8a8d031a0db41b5860909a6034c06a85d10ba617845268b7f0952096416f8c190f2e3264654848119411e5e020877f0efa1e0461e85e9088222042e585c10b720c6418880092372001c468802915f610b42a4862b0e4645ec15482b3176d1e466698ccd0dca) (ReplayFast.packedGroup 6 0x34448f286e50dd61bb47fd867510fa3fbc1e383a3074a100c1fc85090a161cb43f0874905ae1b328f2c6cb046205ec0bf85f70be60dc430f85a7a4b60daa119c1a10346066c1958d970c261c0490c82330b4e08c48f2903b1db212fc94c8fa48b4f1b34365877505ba1bb414987d10fa61f5c41985a70eb108ce13c81a10346066c19584610506119428a850b046612042428edb097e3e9a119c4650a1211841958613106208c4119817b02fe48ec396867520aa3b9c24184bf1f6548ee3a4864d0d8e0dac3bc86eb06e217d4330861f0fc20cdc6a148318e021b3436588310eea1d643768675107635b49135219a4fa48ec37286cb046247940bd8ed902fe07c42f9861d0d2947c60be817904621b343a486570ca2104461dc1eb236d305e0ca819304f206cc90c4217a57e12f460b8c3b03463b7410b81b3032e09e43e28ff1235f0a2c946903c8f8b49f4960904a842f4afc25e8c17187606840cd8d4b1a9e184c0be81790462091c0bf903d1d0207cc0fb86e50dda0a0c83191b310fa1f14825821722f30f1c241833a9877184c0c981b302fa05e4118817f1d021b94831887d20960f1c9214c17897612e425a92bf0c260cac1b691cd06e20fcc2088421074e0e8c28f850b08ba0f341e383c522f2066430f86210be217d437286bf02fe47c40bc864d0c8a305c61d84fd0ae21a6c6b785cea2f30cac3098195032645e413c81b305b205f40bc91af046205fc3a486c90bea1b94376866324ea3fec43e8feea4eb49d491d8247207549d613d923b1a861f8291dc87d255e3b9a90cd1af02fa48563a4923a9d031b242f98749243135860c1816e846b4afc11a8ff70a3e365c1d384b5097a0fcc8e6905e846b184c95f8e8120be12f411a9215208508d630992bf1d02417c25e84650a16145428484611ac2357c91e819b03460684771929720a20f1c23b83a307e60fd493a8805046a08cc1835297865221f425f9081090a3eba91ec195032609e40d9923d242308c40be4e818c264afc195929703463b8c25f8faf1d021184241848520a221f48404e81865612d490891cd1ede0fcc9448e80a52f4afc0ca819304f206cc8d7817d0e9208c436684b524be4a5c1e68f6ea5830f1c936d26d06754afe0cf9284a57b05e495dc17f02dd4ae66cb92b7874e12d493752b58a3e4ace8b8836aa56305fc0bc52af804e450a956c1c902f14aae1b88336a55310941b5519f83260e8c31381b3233d4a9e2428460a54b05f4951c1b303254a861188197036605f294fc371253b0fcc1b5473f8cea1cfc395529b83922f1294cc48308c14a5e8e6925f084a0f1c7405295841e07ca949c26f064d4a46123817ca51f09e4946c683048e081a945d28720854a261e383a2a50f091c8f2528582de4a0e0c9928182fe49fe0d98178a4fb009c0058329000d3dbe7b78ee290fb0ca443e4f6f8016494243ec67510f93a067b780111d0149ee2408460a4f3201441c527786e20daa90ac683242949d630981f70d9a09e43a487290c9e1cbc32c8622a4e708c43655271978a44bc0d98b8aa4df0fcc8e6526d88ba0e92933c6e5090a1a5a932c3c70675497e8e6925b87e60e8a92ac68305420812929c027024a0442928c32b237149361e683a2a43f0f1c19b5215854247941188830a35f184c90f86570a1245c28c6c683040945fe10481729b2f147c2324cc58012033a474c1e1014520c636684650e921424396452782b6149a068c32901a1209619791ae903305748bf480986524852403c02f19891f2627687c890071de447447e382ba365a3aec78123191bd63bc86f48de71de4379412182ba048208fc15d023d04760ae811c82470574091475b8eea1d6a3acc7750eb91d5e3ba87568de31dd43ac409582c202520afc7790de1026e0b0809a812f058404b40e982be03a2072c15f01c9039e0af80e68e7b1ddc39e47d58fc61f523d9c7e30f651eee40387ba8fe320643f847e590321f923e5c8190f951fe641287f88fa720943e947f790621fda2d8c8090b61200640185b08fff20042d847fd8ffe16c23efc7fd0b610c1e3ef83068fbb1f741835133865244ca0a3c15b028d05260ad81488133058404c414b82b6052a88cc61722311ef63be87bc8f431dfc3d048178016205a3ccc32f0f31011619680448143058405047938ab21e4a91fc329247d4836194920ca38b0ca48e251bb89fa46ea081c1650205463e194918e859709b41655173901a45ca052c1690149027e0b4809e814705a4051413982ca04e21aac32906a904de0b28136826b059409a413b82ca04ea1dec32d077919be3c1866e8cdb1e0c336466b8f0619aa334c7830cd10d4e194835286b30ca41ac446f865e11ba236c32f08d90d46194835086db0cac1b6436b86560daa238c32f08e111ce197847287730cb41dc43c1865a0f02077c16701dd0eee19683ba877f0cb41df47478efe1d1a37fc7810dfd1dc63be87708dfb1e0437e46fb8f021bea37cc7810df1055e0b181568edf1df43b7476d8efa1db23b5c77d0ed51da63be87688e8b1dfc3a247438efe1d0a3dfc8190f7d4916397872aa487189c1d1919f8cb20fcc32947e1860e16c48cf87e0a47b1b3423287490a12487a917c19f03251f5e3eb8306a44f0c1c3f187e0a4431424897521f8c261ca4397862524331964328436f86560dba909d12f1fe1)) (q (ReplayFast.packedGroup 6 0x12f425a8479257e0e741e683c71db6351c6a1904b065647341b683f308921f14315818520a20e3c64784bf25fa090407780db029a053c21647c5a57e11e425e83c7209612d41b691cd08920fcc1958d491a8a0f3476d9053042e4c14210838f0b9e1f14647d1e71fdd1f1601384bf0a6a4bf496a8241106111e664787c508f217d61fe83a288f3323c6a58d97257e11e42fa8d4f034648526a5cc8f257e1f1423c85f5097a47c46a54d5f84f246ba6a5cd4f03464b9c9094c8f991e11e41e183cd257e1f142fa85e11a95353e1948d4e9a9749d46a54d4f9dba4abc7f84d4b86b20d44005837125d23b72647c3cd07864afc23c85f50bc20ca425e8edd001646e41ac8ff108ea4bea2fac38b25be0dac1f985f507451bb630486c5889619b22fac5e1096a4b6223cd2bf06621f1423c85f50dda365c90a81a30d8a0e8c97886330366484436646ed879a4afc19887c508f217d4945819b0342187c0db81b91b2e1b141e283cb079a0f0c230846508ea0e7c31a86390eea06cc0bc817f260e17cc1b884e90dda0d4c3f0800b191d1b161948ff7255e3b8a2fac4bd097212ec82f8d4b1a9e061490981bb07460e947a683f30a12147c9388ff088f33dbc0d186c508f2365c3e292bf07460fcc1b583711abe196c97892810be93dbe362921508f31b141ad87c506624afc945819b0342187c0db81b908f24b842f181b7079a0f0c198846108ca11d41cf8359247e18d400587751dc6323c761847b030911e60db861f078a0f2c23c4d5f9ede3fda23cc46108ca11e41cf86350c721dd40d9817d04621b2c37486e51abe1f82970c35b1ada420437591e4a517064c0ca81b304f205f411886cd0e9218cc3179309074d1b1625a91cd07e60e8c25a836d06e247341f987c5257e4b8430f83a70c7218d428f818f0d8a1afc0fb85f125163fda970c4b506da0dc48e683f3032606541d381b3037609e4284851f02f24bb46b8c17f260d35b68408d6d1ae206123e2d2bf042e4b8498a92f91b2e4afc10b87c503464b8498892eb0bc20ca4230930d00264c4c7218e01068246e298ad30f20c14c4e230801308ea121491f8e2ea6233b746cb927d1fe14be695f82170f8a068c97085e1065212f476e800b23723fc428f83a50a3e0f0c97c530d88ea12148c7800b001a3b0a975c61325d548561d28193032a18a428481b304f21cbc0be92150e4d4bae43e923d8026398a3e2d2eb0f8a4afc986923d261f004c730530da47a4182985c61310f94bae10b92bf25c30e2c1b583f307460e2c2f083c3079a4bac1aa842500163ab40088e008f8b085c95f84b5097a4b7c830861325c240f40ca919f05160f347f887c51db94c2628487270e5e1892983c65b0be94c160e09303831205e2980c12902194bfe0868165025a173a3dac6750f694bf60bd80dd031603ba97dc51f08c54be61ac92f788ea118a97ac37106694bce313862303421cf292fc4b524bd484e1d183a5032e1014284851f04f2484c7a652f18cb618dc1d281970c461d2428482790e5e1c9a977c38706d51ca61c5836a8e4f1ca42eb8726a5db3fdc8978f52a5d70f0c1e6835500163b921c0c1bb032506de28a8401074d061632d81b70372066c0d083cb030906e60dc87550c6d06de32d81950326189431382d9036e158415b8185878a1f8440086ed0d7617c42f9818507014ba61fe8364a5cf0e8c3188626a5cb1eec18352e3a5123d2a970c68325ad4b7e1c5836ca5bb1784005918f06aa13d42b785cea5b713e437d52d9878649d41a852d7865217842ee52d5822247240968129001d4b4e28483a4a5a3067c0b9423583460f3411a8192a59f0f1c966c3a307e64b2e1b592c986e2487a91dc6cb24764b1e118817f02f54b160b3816301b535a64188d68a58700ac960c14d00fd4a5e1e3914aa4eb11d42305243878e47c628f83a490630a644184d698cea184c396872b0ece1d041934d65842207ca418c29f064d0fe62bc82d30f350dee40a88230e7908ce1f28358842f085c119427b833e3582119c233257e09ec83084bd1b2e3fe4230846508ea14241bd81a31dca0fe47d8800924a6049413c82a1019e411410481f487f3120c93e905286f74afc13d9061032a064c13c81b3097a05f4118837a84f74afc195827b03463b944188d971ff212fc7d8846109060fe2418c32b096a47341f983a70746147c1e38ff907f34abc829427ba57e06540c9827903660b640be8179046205fc13d837b8d9a1b2c3a486e30dca421c33a837b0ba20fe4123904487f311840f9847504121ada1bdc67510fa1cb482983778a1244c213dcd651ad212d425c84bb06da47341b883f3048e17dc2fa83a7208a1bb433186610a1609ec3f04235807a01c41d14233a57e41fa10bc235257e184c10b8d9704660fe40cd81a1187606cc0e48197106208c416b817b02fe48ec37286eb0dda0dec7fd8f391fe221f41bb916c86f71bb4375817b02fe06840d1819b23e211941bbc7790a2a142c1bb83c7248617d41b9837b1a961f82921c5e9066d0dde8258d431e961f841ff837706c948ee36385f30e92196430f9219a4b6193a8f8c329243120c613c86cd0d960b7437284650a2a20c261dc17d02f208c436687490cae194460bc44b18750fe610b923c846708d410b8d97257e184c60b819b034247c40d981c9032e09e41198f391a1a) (q (ReplayFast.packedGroup 6 0xe8c1d283fd0a12412c932847508e1094e1e28185257e0f1c12943c586ee061495f83c50326068c3768c3b8746187c31c46ed87fa101437643c586ee061495f81bb078a0e8c97383fd03461bb67a691331db90f161e68185257e324438b913300263b720c2c18500b60ddc6868d4d032506160d9817d04620ddc61d8377036605e40bf86ed00b64afc1e38d471a8a35246a183c5078e0d6c32d93070be60dc4277836b030a0fcc3a986348ddb016c68683770dda064c02d8d4d8c3e2c7c31c46ed86ee06cc0be82310dda30ee1d183f30c66473425a86cc8ddb1af402d8377036605e40be817f03760cc41ad8681257e18ac1e686ed0bce196c98385f306e213bc372836b07e60e9c31a85090ea611c424b8d6c8ddb1a0461d85e107164b7c394919f08ce1a04238819b091e125c1b392cb187617840c486ec98773d4c8998ee2878b0194828405ba57e016c93692bf00b612e41bb92bf00b60d6c6ac8d5b066230ec0c981a31dc2002c1e290750cb64bc431c83f308020dac0c283710dd617c261dc33106ee4afc02d835b1ab2356c0d9817902fa05fc1188c3b096a4a2c36586cd034618cc3a98ee10746002c1e291af20e930ee96f836d20ea0dc498344b9a59e413a1bbd2bf06ee41e434085fb0972414a2fdc3c71a9914e623a926489734afc1bb84b920c241e400a8f5522663b940d183cd242a14e41d244b986ee4afc83c92cf20a635ac6b386810d7a12e483f85fb08ea1264249848f092e3ec49759087070e1b941b68697096a082410886cb208a08c410145fb8d0211c49798509070e4aca032c4d323ae0db422480648973178496f838b09860dac25c8493092e4bac225860d0c12062c37d44b9a5e6111c1a8437786ee41e434092bf097230ec2fd85091a9e11c22fdc681065e184c2ee83a5074e0f1c1f9904b002a3d2c0e481790bf6194a61dcc3b1a9f11d4932825298771a04309847108de142425a83a518760f1c0e4904b002a3d2a25cd2bf0c2641e434092d710fa0ddc6b492110972126493784751a9e00547a991e51eae3a0434b81b30422065c9478f489a9f184c43e906320be353c3728d5f18023a02908c1c922663b9c9088ee2a4df3ea4761801522663c92648ce591c0244cc647c0151c3112e683c86810c264afc1bb92d708e211bc28484b51876072425c87178026323a25cce5922da38621bbd079257e12e438b929306ee11d493292fc86ef1a04238837725f11c5e83c8681065e184c2ee84b90bca1c5c354926f0e56066c13c84b5032e06cc61d47178d02134c23744b9a0f21a0419786130bba35a495f8c910926123c1a4834f068649bc1b584b90e2d324697686130d0211c428483a5074e0f0c1f9916506d64bcc1a384b98972324297ed2930c261a0496b8d451a92134c032c36d03360e3c285406180ca000403052f99a8a3524979c68108e211bc261850aa5db104497752eb8a16173c266819aa5c31cac39282f30f794b66396872305921d1a96ac175254949be284846724de0e9a965c26b0df54a4e20891d1871a0daa38bc4110c261a0438b91d10efe1c8a83cc05b257e41dc83c904f25120fcc965905d1cba49d61ba921ea4e30dcc90f523b82f2181432950798c26016c43e90791ad23b84005923b20ea0f14936d05d24bf004c72e43c58bc20e2c1e2836aa4771b9474081b30392064c7a8923b096a497c00a905ca4bf47341b683f306e20e8c30f85f0a427004c73752118dca3a060bc817d02fe08c47405209846207ca8f2cf530dca3d5a8cfc47106a2142489a4f6f851644e26b4c61303460f348cf4d4d874a1424238847506753446269836c9a1b0e8c58fc3f323ad1c5e1b5842106a60dac249848f0822173a29cc509096a066a296c6af0bc9142e29685390b9d12e6190831702ca05a458f43c587e627441aa429f80160d5210bc72b0e8e0c243b841a1892e11ba0cdc68108e5016e1e284b91b2e4afc0cd928907e60ff402d92cb1fe1016e1e2819b097206841d2846108ea1424944840507fa0fcc94c92bf251606640d192cb1aa23ea47a6805b1db9066e1e284b90342365c95f8701042e179c944921503360e9428a850b08c211dc240829f1ff234346888ffb0c261ed41958ff107ea1ff44008823132a1994979429f83420f141d28509042e12e494483f3257e4b3423084810e2d016e015829f024a002404e805a9a97062c0bc429f804e04940049253021a03240678299053e058c9494717879649c46a580151eaa3d5c65c8cbd0e2d352e6a68d5120c2418c38bd3051ad111e630987b4878b11e495f84b903420f146cb8fef07460e941f984050a1249c47a543c5a57e11e482984b90342365c7f7871720960f141d1471788f24afc6a543cb831609040bd43c587e60ffc94d8f4a83434afc23c83c70342094e82581b98026395a0d0c4b91b2e11e41e392bf03423fba0dbc12b0215068695f8479078e0f3476d832b1cae12fc7d384b91a8e350c7b791e520a20f141e5928b0336068430f81b703721184232801108ea121423d85091e9641543f0912f0cea177c3da825305420a6438b82250d7147961ad83c7251606dc8f291af8dd606127b7d2bf08f20f1c6a5c4b920a6352c6cb8fee9a97395c0088f4b039248223e2c20903e512e625c84bd08f24afc3e2926d2095323e0088f4c8f8b497c25cc4bb0972) (ReplayFast.packedGroup 6 0x2a6c6fd8a970dca1afc23a8df7139211846f04a6b964637024e0c9c114d6016c6da4a6b93820de402d8c6e938345ac6e1474d897e12aa21fc5e9087e17bc2f483710bce1d341e1862113824db4532c3c703260e9c9b8880d1b491e1e6ea83c71b5d1d361d280ff1baa17a41b885cb0b821d341f38a9708ea1e1c6e889c908c637223c3c4750f021df434486e50d1a374c33d86db0db212d43c3845f1b911e1e3c1877f0efa0c7c18c846709321c9c5ab81f904511d362f785e90bce1e0c9038a7088d329946e940ff86e21e0c3c0877f0b9617042dc870115d6010497b87030e6203fc3a6878707ce2fac2a38469074a47e46e844698f06172c2e083e70b722fac2a380410f021df423a8469246e1b645f386bf067636b23c3ca9715f229ac23a833113921e1c25a845f074a37223c3c0410f061e043be8c1b0d7e1e1c2318bb695f31c042e085b90a8e27245354a978b9617048d6835100160fb2535c3a51ba11d363c187810b9617042dc8c2b17de15341f6927d07cd03fe97b8aeb0f061e0431080ff11a22bc207fd2f715d6010438187010b8216e418c831101fe03c42a682a9185904163a58dec81ff179c1b88aeb07864bdc31085ef13821cc402087810efe03fc2c4874d243629ac1e3810515f23742535c04114ea366a082d2f70c420f1c0b98d5681ff179c1b88aeb07864bdc31085ef1382297453584ef08761cd43b987fd01fe45f40824a6b988a0f1c6234a5d952e349a4e0c78306aa29849038a56820b170438085b906e22bac02092f70e061cd439b85ef020a151c39885e70f021dfc4e083c7263a374433b86b1246e0db24e0c5c10b72151c02087830f021dfc3be8d9b1b520f3433b86b1024248dc36c89c10d7e486a082c5e7020903fe97b873509de1dcc21d87df248203fa082d20714d503fe97b8aeb00821c0c3c18a5d01fe041451e82e7028d29762f792f715d6010438283710bce481c52e536f83f2089297bcaeb087f0dc421f8a8a95f3082433986b295d74bdc9b785e90cb61874398861b15f21c0c9ba87010f02172c2e085b906460c640d48aeb159e0f9c4e4854695f31e043be8323063206a457c5375a67a37b2363c74b0d8d4dce3c1877d07460e941f98b691802195299ed33d26e31e0c3be819316fa0e9a97bd36d0bd20dc42f3936f25ee481c537536f8bce481c9b352f78e021e042e085b90e0618743988dd1139237242a38aeb14c24bdc8d6536d9b360df4637536b851a065a9b4c77f0efa477a9b3c3710f021dfc54585ed0bd22a2263cc37918f14d961098170a6c706748e95337a66e36a4581cb031b3e121467352378b8216e42338546986348dc6f04a81848e05ea53fc18318dd29963728dd08f8f29943e38b69150129963c187810efe29fc5b48703175e2ecc2f58a6494ff1dfc6168bcf0bd629fc3828a5e979f1e043bf8c310e0a2e9a5e6c77f0efa2e0c5e787051799446620f80151995122618c83110912446415153618dca1b1a658c68119614d7e19685c1063215040868471000e03043cd535d9ac232029adc7830efa105c327535999a600546e053578d2205ca9aac5c70b82119c25453538902117a9a8c31f064606340bc534f87920e8a9a6c197101a0e9a9a5cb69032d2c663bf8c2d0c5e2c64580534990461ff29a3c9950f5d4d16015810b009601fa9a1c4b524512c663178b18a6831b946f6533f80a6481a58dcdbd1b0d2c5658d87830f021df458a4b1d8c5a2c7299ecb6903294cee99291cc96331c1458c53398752151a99bcb031bba120c6814b038902121c67b4aff96062bfa99acd8f051634da999c4db23992c0e3c1877d16062c1a998c4db06d94cae2e3932aa65f377c3a58de0960718b4581532d863e0c641128b6ea6570e6c1b54d079a161d2c68353299bd61d2c6f3532789b61b7a992c0d701092a4e3c1877d15254c8e2e585c707314a160ce9284a6430e641aa531f8a1209e439347d987321f62591c6e51b852c6e40687830f021df458d862d16454c766e68db506e6366a54dcdc51b5e0dcc6f54a9396162a4c54d4b0f86460c7c18c83111ac6464c1b98d50961720343c1877d15aa18bc56c47d98f061df43ec880d161618b4587531b833a05ba98cd1ff1b7d36f614681f698ef36f40098c76a62f1a346f653158c9a1dc2989c26b0df90c160b088010ffe1e248a08099060a03a209bc13702760b3406653118b7a16d428084fb23794c362b3854c80ef4b9c03e807707794c2603e92e6a5fb078c33652f9945e03cc4db52eb8396077c0bd52e785ea055a95cc27301dd4ace27e84f506d14a3e32d8626a5171a042a184708c6b1d2431a526f810e078604081e1014949b60d9818f1d0148562ce8426a4230dc41b6415182a2071404351e581b213ec07751af8e7a208c8d9519f8cb617c435f8634a32f1014843c1bb187730ec0c9507f846205ea83cc0131c4d41460d181949f63429c772c0131ce53a065ec817c9adb150c0cd4d69963e4a226b3c32f2371357e19791d499431cbc6a74c9f9942327c1934d299a5634a41934d5b8dca17da6acc6750d5a1caa6a7c6e50d2935368bc90929a8f068c0c94d4589ba036a0f3c1e70cd9350e06c8d0d89f61372648c44b06d51bb68cb8758878b147c95c437788ea094e2848462830b11841b884b506d9016e1e28377030a016c34092bf04a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0400383a90a8211bc2e88cb10f06172c2e385c10b720c8c18c83110966029c8a98c99001202ec060815700ee06c405280dd08320e5c12382a9176e045454e89651562243c55a8ab7155a22e45558a8f04ba138c0e88441006e007c93141038baa174c18f831917222a442f18103045e02f45c68bb495232e442e88cb10ba60c641888b150d5e11c42a08a909723174465885d50ba60c64188820504060aa406b802f0a824d7c086800700aa0efa5c6c3b708e12c562e88cb10baa172c2e0831f06320c44117824723c60aa42a084bf005e0fc41df4ac78ba232c42ea83190622201c548c2a9048e478a081c5d50ba60c7c18c85e3045e003424c800708e203240148102904348bc6a8475786460c640d68ac71626068c0dd8ca68ddf0c8c18c81ad080a24e445e8071152111a66f783d71bb10fee39d87e0866b179c2e585c708d22c5419a83fb00161bbc41087570efa1e0c32786130caa06cc5c6801507ea336a5c6c77d0f06072432a482187f62c5423485e707e6274400585cb0b8e4c82377cb1507f6002c2f385cb0b8e1bbc3abc3c326411bbe19a84690f061df4377864f0c264dcc6e246efa4b611a21fdc33508d20a7c2e585c107da0fec1f983a30bf71e0c3be83cd0bf632b4309916b0ca10fee3c1877d0c9e184c1fd88210bf72edc99e43fb8bce172c2e383990bf50fd69a583a4866b0cd4234829f0b9617042dc84270eae0fb41fa8bb9079a326a1fac5e70f06172c2e383f507322e421fac323063206b43c0877f0ee6329c4908c4b0746068c56983f507f62b443778ace8eaf172c2dc8427066a2c54234829f0bce1e0c2e3800b07320d541e18b8d172247fa377c7310e721b9437792790ead2e363c1877f19f236fc5e88b8d177d2ee63c1877f19f236fc5f88bdb171b1cc440692f123c10cd62f385cb0b8e0e6419a8b1508d22e341e183cd06aa002c6544b8d971a37025c8c65b07fa2efa5c6c7830efa0e8c1f983fd1bda4dcc32786131bed2c56234829f0b9617041f385c70bce0e542fd8b1516371dfc3be8a650a12065413c8b690e4e1e1a58ac7830efe2c6a2fdc32306322c540d48abc866b0a7c2f387830efe172c2e385c1066a17ec4e483e7072a2c5458dc61f0c422f4258ac7830efe2ee430e8bbc8bf717ec12891aa8bf70a7c23483350bf61e043bf86b108ea067c6a88d771aba2a6e25e846093830ff46a847d98c3e30b22fdc7830efe1df42e385b906320c442eb86730cea19dc33c84dd054a17ec327865107e606cc1d183a7032e187c3108b6914fa308a2fdc5c10b72151c2f385cb084e44ec2fd865b07fa4ba45c88a7c8bf716e42e384dd0bf50cd614f87830efa172c2e385c10b720c6418883350bae19cc33a86770cf213742a382a5032606cc32884270fb217ee61c8b8d1be50cd6234829f066a0cbc4e485dd0b9616e40c981b31382109c3ec85fb1b4927063c1877d0c264cf432a878724b50cd63c0877f0d6211d4234829f0f061df419a933d032606549b881b304f2142432a872707e637141d183650f0e2a6c53e43358f021dfc358847508d20a7c2e585b9084e1f646ec819504f227046d283c7066927063c0877f0d6211d43be83290bba18644e084628fb3179c2e585c7032606cc3ec4469853e36d458a8dd308d20fcc58d8c791b9e1e0c3be8655002a07246634c79853e1e043bf865b260e01042f8817f0d821b946e886b302f608240f982471b0d2c6e3c1877d0bae193c6e7865b0be20104372874b1ba219d46ea4b1588d20fcc14f87830efa17042dc8319062221cc2eb867b0cfe19f43278dd5054a151c6e78d710f8d21ce3c0877d243911a66da829f0bce1e0c3c0877f0efa172c2e385b9162a109c6e7865b00822efc6028873180e0e5458d84690bae31e46e986d9096a0d9263cc6bf06c911a62ee887d08d12c6e6e78dd50c321d2c39885dd1ba619cc6e84b159b6a47cc5758dd5039205f4118824716352bae3099248853f1e0c3be85cb0b7203fc14f8aeb0c26193c924842895d703fc15f85cb0b72109c63c829f15d62c540d987830f021dfc32d8c3725e218840c94c7981fe31e46df4aeb9b6a0de463745a797164a3214fcaeb01ff0dc407f9237053e169c6ea429f9baa0f0c3c3829f10414bde1b684b509b61b2c6fd523786e24bdc3c1877d0c2619441b684b522ca0fcc0d992371b87370c6228dc8a5ef4bdc98f837106d60fcc8b5837106d60fcc0bc9289267e369297bc2bf06e24bda9b6c19f15e14c7e1b882bf25ee373a91bc68124fe0afc1b8923725ee016c6e752f78cb64a748d892810be548de340927f07ae48dc32d8deea4ff0cac8c0523786561a041eb82bf06e217cc2ee817f0c2637bc94e91f9a4fe46c28b5c1b31b871dfc3be8197263e0e9a622c77f0efa065c98f84649383142439348b58cf647ea21fc323063e0c64188819f1af10afe4e085e9008210fc2bf84ef0bde03fc1b885e70f061dcc2e585b906460c7c18c836b031a06a49b3817914ae155c15f8c6d176e22d40198161088607543fe85b1100a208c5f988390e7a025c37280670eae18ac21644698cf611a2618c0a51857035c03f4bb7833e068c6494b578b820c64012802b02752706575877d138219ec3c0921c964700341aa4af9a266333a575c0ff1b8a0de46404a9b939230c24e0c5e9008203fc1b885e71382) (ReplayFast.packedGroup 6 0x2a469518a6d94da1d342e887830efa2d742f085df156217440d985c10b8e01dc254889b0e9a174c3c1877f0efa0c8c18f83190622067c6b58d732326193c2408c150c3e2f941d4872318224d2c21f4a6d8baa174c2e887830efa2a4455a8651176e00a48a185e70b96171c1ca8a6d033e2c3a536c0230f021dfc3be8bd50bd629b40ba86db14fa2d9a55ac74d22412a463a685d10f061df45488ab18ca24482548c5e70ba62a440ba932315152a463bf87810f0630dc011877d0db62ddc53ec6c11555226e03b85d10e9a37649ad8db90efa1e0c88c864e8e9b01dc44d8bd30e99226e2e8874d152229f432d86230786226c5db8029077e142454a489b94fa196c44d80410e962aac3a64a91913629f432d80410e961d345488aab833e35da548c65b00821c0c54a4a7d91361d3453e85df15221cc40cf8d729553074c1134a919136008c3a585c114fa177c2e380770bc212a43a687830efe2a446fa8dad0902305430f833a9523226c3a685d30f021df436c84b516c2074c0cf8d40950f008c3c1877f163a2c5a53ecb5d0e9b226c543922314fa226c03b8a870082196c01187311522488c56985d30efa1e043a686d9096a17542e585c10bc2177c6d483f1253200a452d8d029523375c2ef8ddc950f01dc44d8a910e0217442e085b91552375c32d862707862a1c2a5802f1aba0ef41f98639250205ba554c07711362a4438085d10b8e17042dc8323063e0c6418885e10bbe12a46cf8ddd1aba1cc431483c307aa2a1c64f91d302e6152c67b8209153b002409280ce95231d34548889b152a1c0c3144a958ba61df43c091510db12a4644d85d30efa1e043a686d9096a17441e18c35150f1c043bf832306320c441df802f00520aa40d6888116d22aa23a6c89b0e0201dc2e8877f06460c641888a870786488c3a5932f0e9a0efc0178029055234ec0d6852111011d363808a8724464cbc3a5877f0b8e17042dc83230632152c3a68df50e622a3c2f08dad095212040d48ade951f379c32d86248e9b17543c0877f0b8e17042f18dad1aee0f540b98cab04121d3435a4a878f061e04487874b00461cc453e85e10bbe36a46b9816f183e0cda53ec0410cb61e043bf89d70bc6368c6b181730676293e10484750d69275e02080230cb6456a487d28f1bce18a42ef87311be9226e2e985d10efe1df444d8723121e18ac2dc832306320c44017802d005234fc0ab82a919b6072c65681ad0376068c4eb8a8f01f22a52487c5d30efa1dfc2e8889b0e460efc1e1843f121e1784527490f8efa1dfc2e985d111361c8c03b83bf078610fc48785df149f4a3c6f5490f9b5e37848a58df69137226c48780770ba617443bf877d0b8216e42a5872504f225960cb892783664a42487c0770ba617443bf877d0b8216e418c83111136451c2a5489b921e142403b85d5005e226c6f08dfb08ca118c25a8a7d000e0db48e6834706e20fcc6d7919f090237ac2ef8df6921f142403b85d30f021df436c84b5121e11946f0490f8ba61744244824b8f021df4125489b8ba617443bf877d18791f9e078877d0b8216e418c83110e021484148854b05522eac5f68c2c8fb706ec0cb45278b820c8c18c8009064a04e41d6c1a900c107760178541077d074621f8291033e344a03bc5d1196217541918319062201dc8b2880723ae0aa40ee81d1075a045429381cb0fb6471c6df47db972a2bfa293c5d122ca17542e987810efe1df42e585c70b820c7c18c802d077a001c1f892570012013c11291370a4e177c68d84b302ea480436d89270c3a008c3168b928a4f172c2e383970f061dfc3f38b850c3a2e1a1d6c077158d07460ee85d11962175403b880723ae0eb401483bd158e172c2e385d5072e0c4418c82a90ba2459408a800700ae074455585df0fcd0eb60ee85d119620c442ea8077100e0c6415487830efe172c2e0832307e206b45638115149d07762e88cb10baa01dc40391650bc6040c5db8ac703a30c6419181a906220aa43c187810efe1df418f8115044e2abc55d8ab5156e2ae454e862d262d040e01483df077901de2e88cb108b617543c1877f0b9617042dc8319062201dc2698103054a0744003802f005a00a41d683b7022a46940ab81dd027649a45db8aad1572259455989db0ac215fc38180f505ce149a0e8c07709a60c6418885d11962135408182a50f061dfc2e385c1000207443ed8467077e226c8dd805700aa002408884b3022a177c3f38b85170e187455547db83a20c6418885d119620a942e987830efe0c8c18f84710a820ea408a87db0bbe089c0d4890f149f2ad4556861b1571243e18c832303521dfc2e08bb724ae002409c8061064a107c900890f124f1e0c0208b99124e2ccc0568d06921f187c54347dba22a1f9c08a831906220a943c1877f170a2e1c30d8b8083a30c6418885d119620a942e987830b960c8c2f0834f00160d1c9038a6108e202945db8541022a2aac55a88b9242e293a03bc5d50ba611cc23783b7000e0d3c2e585c703a2177c03b86af87360db203bc5d308de126c35785df08e60ea42a085d119620c6418882a9040a045418c832303524c8c2e081390f06172c2dc831100ee46940ab83250fb501de18c83230352170409c85d10f0616e49a8807700ea1f6e070806102ea2edc5278965156a2aac2f687da83a317542e98473076e)) (q (ReplayFast.packedGroup 6 0x4d543914abf8f060c8c18c8abf17c218840d48ada957f1e0c3c087730aba2ad41e38bef100609842758c4d24052ade8ce87fe956b36a4401869114d318840b947558f061dfc011862d17e20f1c1e9d2bf1a9106060b583f3069201dc2ea85d30ba21e0c3c0877f0efa172c2e085b9063e0c646238d5714d2008c3168589186e2a141b5837114fe0f9c6cd8bf107aa32740c08dcd0bbe37440bd83cf182a1a3c240848716b637246788227097e07e423887250a990f3e03b922b1b3506063c1877f0b9601dc2e083e717e20f3c1e98781186e09842f381810bca48ac344877f0f021e0c61b80230ee6305435a84eb041220142d8881d02be1d540b981a5244d29fe03b85e114fe3732534c0771aae0fcc1a4816b0f061e0453485e10bc637346e8865b06d60d0c6378aaf83062e8c5414a6982d601dc2e585c107ce29a4554c62d184929a603b8d571b361e0c3c08a69154b37442f2861106e20cdc3108a9182e61a4419c4a6980ee366c2e585c107ce0fcc3c187810bbe373453486210bdf29c45f785ef066d29a603b8d9b1aae0d243c0877f02e6082435a8475104349dc19c434980ee05ac2e985d10efe1df41a4872504f2208440689c1033e06424e0c9c11aad208618c8323035201dc2e585b9084e05ac3c1877f0b82208456b8c070cb6187c5ee83e70bc22d72410c319064606a403b85cb0b72109c0b585c1104218843f583e7067e17845348b5c90431df43bf85d10ba60d24391850906320c8c0d480770b9616e4213816b0f06170456a865b0c361fac1f385e117ad0d2618c8323035201dc2e585b9084e1dfc3be83110692355c6ea819f02f6208456b8ad9048e1c141528aae904301dc1a48d57033e375418c8323035205ac3c185cb0b8e20243988dd10bc6177c1ca9247263a196c56048098f061dfc404434982d60d2440683fd10412026011862d15e50d2618c8323035201dc2e585b9084e05ac2e08a91161645cc21f86210e621fac1f3834d067e0d245348808952330ec0b54a6d963e0e9a44dc77d0efe174c2e887230a1218b41d048038f061e045f7868b17c11d36013812500c505ae6b5819f100605ac6f78d6b0e9a37cc6f180771b9e17042dc8b790f8e14242a383d71b7e45b444d83a515f224823a6c77d0ba617443bf872504f231a20b5c8031bc61e0c3c083230632226c2f18ded0dca1d340b586210c3606a4578416b9136200c6f18d6b0bc637b437287810efe2a246a7816b11a22bda3a6c8031bc6226c2f18ded0dca1e043bf874d067e29b46f9873126ce2f52536c0771b9e174c2e8877f0efa4b4c391474d9006378c44d85e31bda1b943c187810efe0c8c18c8bf50e9a2fba44dc0771b9e36941e385cb0b820f9c4018de30f061e043bf8d6b0bca499419b847526ce1ad4104817302e218742f78bee900717846d287830f0218441b88077243e373a3a6c61d03522b3a03bc8d10e9a1744536935b155237bc03b88030bc2178c9a08de29007226c2e88a6d26b61d345488ab50f06369455f8803159a2b8c1ea8ca700520ef41df83670a122b1c5604803957e1744536935b0e9a369403b889b155237bc5488ab50efe2b0c55b8ca707aa4a6456986c1154a035419d8337122212042f48802956f1d342e88a6d26b62a446d28ab711352b1e199845e95872b9c30d8ac8957f1744536935b0e9a369444d8a910b9617041f88ab7a53200a467e800915631754003407791361744536935b0e9a2a4455a85d50f061e043bf85cb0b822bdc578861b159e01dc6d283f1253200a452d8cfc80ef1744536935b0e9a01dc55a87810f062bc43bf8af70c362b3c6f1833f1ad62b0c2f6c5ed02dd2aa65368ab50e9a17449ad87830f021dfc5548af715e2186c5678ab10bc60d246b58ded26ae2b72558c74d0ba229b49ad889b15221e042e9877d0db608c46d2929919fa118444d874d0f021dfc23a84811bda2afc35a407794da2ad42e8935b11361d3403b87810b8e17042f085df1b4a12a46f6848115b92aa644d85d114da4d6c3a68a911552378c2f085df15612aa644d85d114da4d6c3a68a91156a2adc2f18ded08c21dfc18f83190d161a3c5548aa2956f226c2e88a6d26b61d342e987810efa1b6c1188a910efe36945588ab708ea120c35a8cfd157f082411081f31b192ade2e88a6d26b61d3455a8d6b156e17bc0b74ab78ba229b49ad874d0672369255ac74d0ba24d6c8904ab19b4a49ec6f64a918e9a1744536935b22421744536935b0e9a12d42e9877d0f021b646f791cd0efe2a4435f922315a60ea43918aef032a2da46f94a918ba229b49ad8323062212d43a691cd0832072c1b6837102f205fc2ff85f71bc529b63a685d10f061df45368dbf0ca206cc4104a6d91361d342e985d10f061e043be8a910ca229b436c81d3091212d46c68b611be529b63a685d10f061df4548865100ee29b444d85c70b72137461c912115c6186c5648ab10bc2177c6d2914b1bd92ac63c08ae50f062b8c6f18d170bd22afa548c89b0ba621cc9518a91097a2aaa548ca6d254618743c185b90b8e01dc2e985d110e613743108be70082067c3bf877d1522193c20f83a90e46306c00a870319b52a463a68d6a94db1d3403b85d10f061df45368ab115221942558c77f06320c4455881d3091236341528df3051a2ae2558c77f0b8e16e426e8c3915cd) (q (ReplayFast.packedGroup 6 0x36a453a84bf033e339c117821315450e863be85d10f06008432783f318320d242f283a11a26067c99e43f7834a2fba1e7c61f11010e8618c83230352002c2e887830efa0084328864f18da470a1c1c0f513bd0dfe3c1877f0fe50d261a4877d0ba21e0c010864f07e617ea1a6caa30c3e2d6a1a4c77d0ba21e0c90c8020827b0c8c18f831906220f341e38c96804304f401085ff240d0d1e12380d8830305d406c416b8b9616e41918311085a072c549413d80ee04f46ab819f2576008209ec0770b9617040b585e10bbe0f9c09e8319064606a43c0877f1bda35ac6d283c7033e2b441a48ace827b05ac18c83230352172c03b85c10bc20f9c2ef802102fe0d341e3837f06d604f49028d72827b0f1c18c83230352172c03b85c10bc20f9c1a385cb00ee16e421685c10bc20f9c5698319064606a40108bb7004a0604317861d14c601f403a817500c2017c09e80d886ff2b4c3c1877f0b9616e421387eb0fd210044e0434d82d60c6419181a90b9601dc2e085e107ce0c7c1889193033e0d1c18f831906460c448c9819f00ee2c6a0c0c5cb00ee17042f083e70bbe17543c1877f063e0c640c08bf11a5e200a1a4c68b06750d1e569878306872b34130c62d074506963c0877f17ea187456741818f061e043bf8bf117de1a345a1416ba40e008603b87830f0205ac0c0834300460d1c32d862f0042184461d8dcc80430d1c0b58343004618bc0c08c3b06e20d1c010861f02d60d0c32d8181069201dc2e987810efe355c6e685e10bbe366c6e883cf067205cc240868f1b92302c1b3846e804305ac1a3865b00ee1e0c3c080211b9a178430892ab1b3500860b5834300460d1c317865b0cbe06041a480770ba61e043bf877d0ee6172c2dc8021069a2f745888a7317ea10b41b3807d04c21b645f48a2f0d7e13942c2815b05ce35dc3798813103e20bc913875b034a243a1a6c0770b96170419f83e680430d0c011816b068e18bc0c080770f061e043bf85cb0b7218440108c0b15122c845ea842d00ea485c47540218f061e043088343004605ac1a3862f030201dc2ea877f0b9617042dc8021177a2f0c58683e7069a10b403d8006804305ac1a3865b18920d0c011862f0cba06041a4835b00ee1dcc27780210d76226c6f583a10e9e143c40040218efe172c2e085b906fe0e0c19883e717ba2c44539842d00ea00844704347868606041a4835b00ee174c3c187810efe1df42e585b9186e301c542842d04c2019c1fb86bd0db20d9c3088bd1151613bc6e686f310361aec2f7834717e117be21d83c706fd0fde2e580770b721dfc3c183430302301c2168781186e008c1a485c107ee178c2ef83e717e2486c35f8c2314fe44541e38a8b1b450fde03380770f061dfc1918319068e2fc42f783f700660f340d88d57034e2bca2f7c77f0f021e0c61b802300ee179490d86110d7e0d9c61143f780ce1dfc3c18a850f0230dc01185e107ee0d9c6118a790d7e35dc0c18c7c87ef17845458754868f01dc2e585c107da0f9c19f80330bc22a2c53c434383020d240b580770ba61e0c3c085cb0b820d1c1f38a570bde17943088343008229ec5418bef17b60d9c5f386bf1bea1cc41fb8dfa950701dc90d874b155e1e1a53dc7830f021df42e385c10db20f5c1b384a9180a2f6c5fc83c70d1636a21a1c3710b9601dc2e083e70ba61e043be83230632186c1a186d906ce06a43f543438c3a186c2e580770b820f9c5698a83068637dc6d78a911af50d0e2e985d10efe1df41a145ef8bde060452b861b074517be2f78a5703022aba2f7c0410bbe295c2e580770b820d1c1f38181069205ac3c1878114f64ca42f78a8380ee1d2c381921b074129ee02085df0b9601dc2e083e70f0616e41eb854714f6368c6f583c70e062faa53dc5c100ee16e41eb85470ba61df43c086d90082172c1f3878314f61c0c2f7cdaf0f0e17ba53dc78317fe0d9c53d4a5794ae29fe2ef816b00ee37340c091f894af01dc6ab83471b361e0c3c08aa4868f0d2403b87830f0217842f1834714ae355c6e68dd10e62375454a8dd30dca29fc5414a958efa1dfc2e885d30e46142403b87810db20f5c25a84651b91295e1a380410bc606041a4816b14ae2a545578df6952b1d2c3818df507ae2a546ee4a5782d606042f085e314ae1cc45578d7b087e4d72557c77d0efe174c2e891de94af37943988deb07ef1df43bf85d10ba61c9413c87230a124d321a3c5e30bc2060403b816b0ba617443bf877d0cb6186c6e68de50e6237ac1a1c7230a120e820c0c34902d60fcc1fb834703022aa419f836a83030d1c1fb85e30bc206041f98349155e0dac19f834314ae44cc55f8de5194a0f344014abf8f0623448998ab5176e0f345664a578f0629c431088d114ad2abe1a383f70bc617840b58181080a0fcc1a487830f0232f46668cd306d60d0c5578c58868f0fdc2f0816b0302101440683f306921e0c3bf83230622008c543862d150a0dac19f834717e20f3453c91a7156a00940e54ab59926060c62a4a79999a1d568998ca487ef0fdc2e583f326560d22200c19f15990fde2e580770b820f9c0c0834902d61e0c3c085e70bbe18441b8875515520fdc20083f306460c7c18c831114f2487c8c94a798b9601dc2e083e70f062b0455f8a7114f20f1c55a4ac1a43e174c2e8877f0efa36a43988daf239a) (ReplayFast.packedGroup 6 0x5ac1e69125124206ec64248e186460c640d485c1066a172c2dc842d23ae15248e684db0fe6074c1bf88e10a3e24e23f9c9c10fe60cd42e581d30b7210b44e891cd09b6016c66b49c18b9617041f383ed1382459a4e8c3350b96074c2dc842d13a2473426d805b1bdd295e2428462945f163417391c094570b9c3ac49d1880a274207fc3cf066a00843c187810c122eec07f8dea93830cd419585cb0b7244cc957890f08590e0e6f58c81030635ea062c5cb0b820f9c19a832b00421e043bf8323063248b433c8b6f0bba1ac4062847507ae28ac27281a9027228bc52b89b50e4207e41bf838314fa1e0c3bf89c094af074c52ac05b243528be0e9805b1a7528ae1e78daf0f0e0cea062c0210f021dfc2e385c10d621acc06284aa93832db430e8b6a93670cd42e385c106da11bc1a284b28eaf26cc51580f317111bbe2a1810c82d70c8c18c81ad0b9616e4188842d03961bbc6428ccf034605aa377c5cb0b820fb40e986ef0ead26d63c1877f13822a343c1877f25f2187451680f313692706556896901e6277a1c1c38312d124e60e9805b1bbd24de49e89e101ee276a487c33500421dfc3be85c10b720c64188927f11db1a0c34082a30a921c9a234c1d3066a016c23448e186460c440e585cb0b7210b40e98cb51a6610140dd8b131525226e03783a29007170418c800d00161e6a272c0210f021dfc2e385c1063e0c6411782250cea139460147f38b9617041f6913307cd1fa63468b408fb3159409147c7824202843c487ae8d97196c6ec44e58efe1df42a182a10e4d0f4e2fb92c70d950dfe3c1877f06fe2b2c576861b15d10dfe0cc87830efe445c1bf43cf879e0cd402983d3079e074c01087830f024b24304440180421e043bf893687eb008423a920d247e32a42428c88879f0fd41e7850916d21c04191831f080206545db800b09ca06343e34401879e074c3c1877f0b961704191831907ce100409e81ad15a61c0c5688bf1074618b49b989388d770f1c6cf440186460c7c0c6840089cb0cd41958319062247a2200c3f5079e1424010829f0e020cd419587830efe0c6418887c70552009c00391d908022f2c3818bc117a10f3e0e98701066a17042dc83cf14da151a1e7c1d3074a0f3c0e984e514ca09e43ec43cf8fd20f3c13c84e4879f0c8c3f483c30d760c640d6877f185a0f3c93446bb8fd21aec1fa870100161fcc90387c68fe70c641888d6705511aee01083c307ea074c1e686bb08ea2a5c1ac91d9240e298455a8bb714a91aee0e98323063e0c6418883cd0d76327c2728323063e0c64188829124fa34a235dc1d3066a4adc22f44e5832a188438743f583a60cd401084e507e6473425a83f50d761fcc1e183cd194a002c1ac84751006117c6eb4803a3ae0cd23f9c3f50fd30e940e946bb87ea074c8988da287eb0cd427283f306d6074c2e585c7073e14746eb83d707361c043c1877d1392379439880232652378c32a81b307e913960e983a3074e30741e383cd0a3a368c6528dd70016359a19ac5cb0b721aec213842915d613943f487810f06008419a860b02fe05bc6bd44e58fd200843c18781066a18242e585b90d7610a42138323063245840e484e5035244cc96185cb0b820fb438081d30efe16e418c83110552153493488ed14ce22023f5cdc5002632023f4c3350b9616e435d8429004245848998bb68d771aec19ac021066a31da35dc0210f061e04305877d22c21aec32a91650c2607240ba92a5176e10fc005819f03a61fa42188c191aba359c68947e99aa20ffc65e46bb86320c8c0d480210f061e0430586bb263227040cf92d515251aee01087830f02182c0bf86bb240a35aa35dc6bb03a51d5601087830f02182c0bf8013240a318a35dc319064606a43bf877d07460e9c28486bb04f22da4393843f1616064a35dc197032a18848b9464b834632aa0e9c02103a60cd46e687830f02355c2fdc60b0a1f05fc90241d398de074c6e7850f1b9a008414f93070306355a287c0531b36355c01087830f0218241b8860b02fe1dfc0b78171066e0ce4104861f0c4211d435a8c370d1e37420e9c1d302f205fc9028d5683a70cac010850f1b9a074c2ee927f0c9617ec8eb8dc88bf737540d985c10b72116c2a3819704f20a343e38d8702ea081a0e9c50f03661e0c3be85d70c9e0fcc0e98dd30bf61a043418d871b8612d41b6819703260a2c0d18d27193a476492845fb9b9a1e043bf8319062237542fd8dc90cee1a146e88d87054a1b94398828d176517ee6ea80211b9a0a7c2e385c10b72116c2a38197032609e41488b690346349c5e68c9d004e47648e441d38366074c2f78d8726d637522f7c0210cf649fa287c0210f061e0430581751aae13be0cf92a489cb172c2e38b2d22660e5a1a4c7810efa4c9a03bcba901e6271a010c077069200843be85d10f0619440d991268743300432843498ba21e0c3be80210c9e0fcc4e885d10efa1e0c010864f07e60e8c2e8877d0f06008432783f30ba619440d99369069210fc0c9434986320c8c0d483490ba21e0c3be80210c9e0fcc03b87810efe30641d085e30bbe0f1c9118a5d1b46352453a84e5033e47645798af70bd22b12272c5d523711006191831f23b2063453743a1874217843be85d10f06008432783f318320c6419181a9069201dc2ea877f063e0f1c9118a5d1a92)))) (q (q (ReplayFast.packedGroup 6 0xc8c18c81a903a60d0c039877f1572024c01780ff02d60d941dd416b8efe1e0c5798ad1087a03c43c08af7004601cc30a8c4b073a1dcc2e385c102d615fc2aa83830756002c00492571b4a33f448984f30fbe1fdc292845b090612ac56f43ab8efe172c1918ca707aa36944018975014a00dc461438380e60dfe017832d000d0d96284870e8497014c125827900e6008419685dd03a60814104807300420cb42ee8615069305cc6b5424b80e60cb401085dd00a601cc30a80ff04961cc46f68d8d0f0200843bf86b304120d2407f424b80a601cc30a80ff1b1a0a3418c8311054a092c3bf832303522ae21a1c3c30c51092e0e98073065a00842ee405380e60cb401085dd01fe014c5b4824b0e06010430e8073244a0eac191831903522c2c0c8424b849603fc0298b690f021df490e82bf81fe008c3a58aab0321092e07f802300a62da43c1877f06320c440d9862f175e4a44152405380a6092c15f4335a2e62a1a15fc0ff004201cc19685dd057e1d2c191831903522aac0b58b0b066a1c140c843358efe202456b42bf80e61df419183190082008c91281a90c3a0cd2029c0ff00a61cc4011874b06320c4415287810efa2e8414681151b221b6436d84b5057e196c3168d8b00421e0c3c0860906e2182c07f8319051a12d43bf832306ca360c0ba836703522b8454942bf81fe1cc4039832d004230b42a085dd1b120ebc9a9862508be35fc0d1847522ba0fd2029c0ff00421e043bf877d00a61b6415f86b304120d0c6c88349851a07d21a1c74b0082008c912861d00e60cb4010877d06460c642ee83af03522bba19ac3af15dd014e01087810efe21cc15f86b10d6611d410480ff0686014c146833480a7171c2dc8d911afe1e144e480531b150d0e07f80210f061e0419a828d1b221e143a58d8b24464bd4304405380a6137219ac0ff185207d46c842bf81fe37d48f58c2883a701cc30a912082d701cc1d583b506fd04f6039861526b503fe3f580210f061e043bf8323063e0c6418880ff1bd6182c304805302fe0dc46d7833706720f5423a8cad027a37dc35a820902e235e209ec0730052014c6d7832d090e296c68540ff81fe175c0b5813d03a637dc372824b1bf5074e01087810efe1acc6bd843f22fd04f60b5807301fe18546f9865b0082175c01087810efe364c09e8dfb0dca1b046fb87c50d6505ae03980ff0c2a05aa09ec0ff0bae47ea07fc323063e0c64188813d1b2603fc1eb8de1080237dc0e98d9303e608c41a441d3841e35e207fc13d1b2601cc9ad8df30cb601046fd80ff03a61afc3608335057e378219ac02107610afe3c0877f08c2293c0f941d380e64d6c0b5cdf30cb60c8c18885f106e20dac97b84190462072c0be40ff9bf60c64188813d054a01cc9ad8df30cb60cb401087830f0237dc3728bad0bba0454343880707e603fa09ec07326b637cc32d832d0042177433c867f1bee37ec37285f106e20dac94e80ff883246c40dd8cda818b0f048e680798a124542039c073079e0cd42e585c100f20f9c0298deb0786074c3c1877d087e04f203cc33500e60f3c03c878700a637ac6408323063e35ec0c683831ac21e0c3bf87ce80f301cc1e780ff00f203140b540ff80e603fc06283cf00e60dc40b5c3371b5d04f6313865b1be6064c5be83a2818b01cc1e7833500a61e0c3bf8323063e35ec0c6838314e229cc30e816e80f301cc1e780210f061e041b882bf0c1237aa039c1d3066a01e41a1816b07ae1aec52a833500f20d0c0b58319064604f40d480090d76489401085c107ee11a45b7932d09ca031409c852700c201cc8eb446980f20d0c19a816b027a002434085ee827b2edc19a8079068605ac1918319035a074c35d813d0efe2b443c18acd00421a0493f845b08d22aa41d146bb866a01e41a1816b0d0200344e485ef89a626ca1a1c5cb0b820a7e1f6800b07cd05ae03c81d300421e043bf85c70b8216e40b5800b001212ac14f8549068617bc8b485c70b8212ac99b8ddd1a6e147c5ef45ef8b8e170425587810efe0c7c18c8689160608bc5f287e917c50d0e2e085b9053e152403c816b0016074c191831914ba1aec28f81a906fd0a7e03c816b0016171c2e080090956074c01087830efe139492a8b6f266e0a7c1e38ce71b5235fc1088b4f0c362d4a14fc7810efe2f945f18c73168105ae1918319036201e40b5829f03460d0a1fbc7830f020fda1a1c5ef244a074c3c1834300b637bc92d91668bdf22d419a429f80f205ac912833503a61e0c5db834300b6329c2f78caa82d70cd40e980210f061dfc191831f06320c441e6813d193e014c530933f07ea329455a829f02d61f3e310861f150905ae528834514a501e63f983350656074c01085c10b720c8c18f83190622001c0b58025005606b447083cd0f9e04f41ac80790a92327c28f837e80f30cd42e3831f09a6475c24c807901de036a470c021066a0cac003816b005623b42ee890f06460c6401281ad16ae1fcc91281d30f0623848eb911b00f21c844da8c8d1a66068c1a148e1866a0cac003816b005623b48fd890f06460c6401281ad0fe648940e987830b8216e42a4837f223a0d0c0d188e091db1dfc3be85c10b720c6418888ec82d70cd40e9816b22ce243c2f783f324a24934470c1d300b632aa0b5c8e106460c440e5833503a60c649288325035a) (ReplayFast.packedGroup 6 0x16208ac31f00a2008c02986750632089c19181a900e6185c24480ff00421e0c3c08def1b222aac6bb816d041e05fc54f860b0cb6379a082c073004601443bf877d1b1607dc13c828b16ea1c9a062c0ff012601cc011861706460c440be81cb005a106406240ff8046459c039841f00a2041407f8cc0820b014403980230c2e4d6c07f80151b0503fe03980230efe1df430b87830ca206cc02880930912065c13c87270a8a4d6c1458c451a7612f46914093804601cc30b8cb100a21e0c3bf877d1b12024c32881b3032e09e414587270a8a34aa049c0730046185c65880ff1b7216e42e380510912137402986751bba377c0498dd70dca1e0c3c08dd90d9617cc2f88c2102fe0d748fc40ff80e6008c30b8cb100a619d46ee80510912377c0498dd70dca04f46ec86cb0be20dc41b5929d083246c40dd8cca81271e043c180210c1605fc03980230c2e32c402986751bba01446c48d5d00b3067c0b6405380a201cc01186170efe1df418c83110e461c942a282a280a301cc0118617065a00848c2402381260c64191807300a6175c02880230352459420f8021064a4d6c8b0805903a22edc01783df0016017a049c0530bae1e0c3be805125461942011c05901fe0a3403980530bae01448b2841f26b6008c8fe8d828047014c2eb807300a24d6c33c9165083e4d6402985d700e601449ad867f0cf203fc02c8b6904f21e0c3be8651036645943c0877f0e62008c049810514d630dc5e781930c3e0ea40cc81a4820b014c2eb807300a24d6c34280ff0e6216e42e3867f09ba19e48b2841f0f021dfc00a879119ae332c25e8c268127014c03980510bae459420f935b18ba333202cc0530bae1e0c3be83a100a3014c07f877d06460c6418881050082008c08a8679054a01446c6861d076101460828023008203fc039877d06460c640fe92250c3a01440d48ad90752024a028c0ff03a6014c08a8679020a008c02081910e6a1cdc30e922506320c44152877d06462aec38881ad00a2016429081bb0066235c3e389a883fb20340c8c1050046010430e8192822b03fc08280230756010401087830f02045430e89d70c1605fc0b78d72822b0414011873101fd04160e98053020a19fc33980ff022a1cc46c787030e0a1e043be8465096a303208ac115096a07f407f8b6908ca074a08ac07300a6041433f81fd022a00bc0c885d7047647b432d86230c4a0f0c1de83f3031e46c211dc7810f06008430581050efa1b7c02986730cfe07f48f580ff16d2064418c8311054a074c039877f06460c7c0ba81a9044e0cd458c83a914c60d34317914f186d07f607f81910ea21d3c18c831100a6041433f82a50f061dfc1918baf0c5e18b45828b930396019c03e8a2504a21dfc3c08bb30d7a2d9412c823b02961eec3e6419186320c4402981050cfe0a9433981d301fe1e043bf8ded1b1a1cc41468bb30f021df40fb82310dbe07d425a868f08c104160e980ff00a6175c03981911bde07f413f8679020a1cc48a485090a4234cc01783bf07864484314427f832237bc0fe86c104fe03fc0fb838283fb09fc0c880530f021dfc18c8311057e37b433c82a503fa2eca15fc27f0322074c07f8073065a1e043bf831906221cc45d982a9005e1a4c0038481090a36940068cfc84ff03fc0c88def03a6014c13c8b690e0a0a346c68679020a452412381ff04121a520fec19103a6014c07f87030e620d0c33c8dec832303fc029874b03fa37d433c8383051a06440d98e80832303fc3a58aab01fe1d2c02981fd1bea19e41c1828d032107f607f874b0f061dfc39881fd11a22aac57941fd81fe07f413f827900a6074c22d86890d0e1d2c39887510e9e00843c187810efe0c8c18c862f0cba197c1da860b057e07fc0ba81a915562a6215fc05308b61a2434380ff0e6201cc62780210efe1dcc1918319041207ec34c869508ea13ac8a2847f0fc2457412c81ad0c962a9a0fec05303a6116c344868701fe1cc43c1877f06ca07f415f8bae86cb074c07f874b00e6116c3f38d3b005e1cc41b283af079e0afe31782be879f1e0c3c0877f186e2d6c3478c14875f00843c187810c121a2422d80530bae03fc03985c70b8212a419e83bf0a122e821b2c0ff0e962aac54741d380a603fc0e983650cee19f41d78105820a37d21d7c1d300a60d9433e80ff0d0a0e0c1468731075d0ed632d932887070e0c6c643af86320c4402983650d0a0a940e9867d01fe1dfc19181a91572067c555874b1ad50d960e980ff00a601cc3c1877f06460c641888dd906ca19cc33f8ddd054a3624398828d17422ebc284862f0c5a1b2c5848b051bae072c20c87551b71074e011804101fe014c3be832306320c441d781d30c3a1cc46ee8679054a36241d8c28d03522aea0e9c3190622014c34282a50cee00843c187810c12008c02080ff00e61df42e585c70646489430e873123d62aec0d6804903a60f7c8d38396875f014c07f83af1bc6375c33b89d6875f010402980ff0d9619dc01180410cb60eae3988dec869b1e0c3bf834d168d0e0e3a58d9086cb4cbc6ec434980ee29021a1cdef16fe3632125c0f5134d074e53085cb0b82015c1f8416b960a2c1c3818b0081271df45b4870515dd014e07f8073065a00843c0877f00a6177430a80930e6237b4359820903a60d22049c24b00a601cc010832d0bba)) (q (ReplayFast.packedGroup 6 0x16ae0b38163125605260a280da823b058c0b28001003600240c08cdd021a1d542a1831d062e170c0b3811d0d1208bc3a189170d2224c208ec18102ce059447a811d0f5e1e243d687f10f5249043aa845b02c6240424585a30b561e140a482ff012d1e160b1816700d224023aac00102ca058c00d800903023374085810d02ce23d43b98ce50b9216ec2e18cf5095624ac2af8481023a1ec441587830eaa151a3c1c7010e3224c43bec2c10e791d560c0816702ca23d43b9801b001217242e184ab1256157c08e800102c63374085827912021d5403681968eab058c0b28001003600240c08cdd021a15140858167120216ec0b4830f195e020403f841f0efa1dbc3c2418180361dcc0c087548efb059c0b18901061e1ea43d792410f120524050858d125e24cc322871f09111d560b381631202059447a800102d21d54085892301e6317c00c8069121a32cc3c380d88eab0004004816702c624040b288f50efa043449680f5000205a40b1831700d232cc1a3875500fd1df60b3816511ea0c740b1831701b603640a2892b015e4dbc48b41818ee6060400b8c6683031e04000801b0012060400e877d068e0c740b283170f0631920c0c16302ca059c3c0895d03021e423cfc67904051e460b28163128e1df418e8169062e01fc4be806d068e32fc3c1c225041a260a3bec16902c605940b38c61003a03643be894712ba05d403f878312f91df60b3816318c2036400e816901521df452c89fd02ea01fc57e878380da32e23bec31d062e0d1c112401b8efa00040b4816302ce03643c18c530022006c64188b30f0f05d403f47838efa005c629477d82d2058c0b3888712021e0c3be891d122a05d4486801918a51e1617389328f07058c0b3877e8f0302ac19c477d800205a40b1877c828b17242e181448eff08c406c477d836601b403f8c828ee700040b4816302ca059c0058c530ee622444a388f5003a257406c817500fe1dfc4be47738016314c3be817f0ee51df6005800d190e000418e816902c60c5c0b3877d015203641a38225118e27f452c817500fe2bf43bfc06d19051df6005800d068e1dfa3b9c00b061e0c8418e83172316003400185c90b9a1dcc0c18ca30bc21834307817902f61df43bf8249259619e413f85dc8eff321c1878321063a0c5c8c58167044a325410689168efb321c18e8169062e02a400e8347044a231a3b9cc87063a0c5c0b3890d01520d1c1128a588ebb0df41b98c6a84cb09b4132817a8eab071415141af80560534897810b0ada1e6a0d5c1ab062a06ba3a8c1db088a19923a7c26309e6039c93080988e6f01b4171814a8e5b098c0af46d98a42118a365c5d70d7f05f40bd8203040e0bac0ef826d043e014227ec4fd09ea0db235dc5b30b7e10b2179c2f30b321b5c3b8469d805a10641de4655a39a194c32a8613057d1a562928c910cdd1a4e3388c91236d1a1e1b591cd09ee0e6a1d8c1e3076214941b5465f8c2a107c1de424d849a05f232ec44b0cd1192e2b587448c47113c8c883f08c4309a40bd461f8b261c7c3b645fb85ee117a2f9c7270e5a19d43a345ef8c9e173e32b81e3236d172e1b591cd01ff163c07f45c78b364b9a2e0d3490e7916e628e84628b5f15dc3cd452786fa0cda292c4530cdd142e0e4817c89cb15bc02943ef89b603721f5c3ef0b7e0faa244c59d0edd11fe3e5926a88d30dd419b445f8b3a4c5221fc27301b110f6303818c88570dcc19c44018a7e066a07fc4f701fd0fde1ee838900a50fd62cf842b085a112406b836c868f058c0b3834687af0a9408543cf801a03221dac68508dd0ec6225864503c619ba1d7c4f50757165c02943a18ec21b621c1c6510cae305c0bc4365846203721aec53f077d0d36341820286870b4409c4335805a185c1df432789f21bf2192c5a90b5a16bc38282dd235d0c8e26a867d08dd0c7e13a875c86330b5c12a91b286230974346815e857f166417986d70ed90ab6283827701dd00ee1568037007622ea156c96700722242155c4f70a0a037213fc63f0cd908ee8db866d045b1d14309822b8f6a1d1a0fec009018d079650980e483a71a7416785dd0c261d120e8c5690ade11c20d2c06300ba079405140658316090c0bd4021804201920c8c02125b905b601092fe827b008497941158042142a082c021106103fe010879e818b00848da4093804246fa039c0212351014e01085ce80a30084193404185560c241564023845a0c4c11540218f021e0c010802300a619d40628d73033e01040828de48083008c029867501fe03146f680730c2e01443bf877d06320c4494783c300821c9c1df802f05450106049805100e6008c30b848900a619d407f80c51bda196c0208d8f1bea14242a28465266a31ea062c0ff0046014c33a805100e6185c65887830f021dfc2e385c106460c7c18c81a9044e045406286e5027a35ac32d8af116b230dc5db86210d220fdc60983df095104f609e8115018a1b9418f80510046014c33a8319044e0c8c0d48781033e083c550413d822a03143728319064606a407f80510f061e046c68d410cb64db2062c05100421e0c3c080c51a8217ec6c54105a576182a062c073004600843c187810efe1df4082860b02fe016406281f704f20a2c39385451a2503163c087830042182c0bf80590462031463180131aa104166b18105258e) (q (ReplayFast.packedGroup 6 0xc848db8de91386196c0ed85e90bd6186c30e9227135a257c3ab896f1076207c378815f0fd20c443c7868913762624165833d095219fc10386d70f31052e15b87770e5e058c0b2895105b605a444a8305012a172418e81590b9a0c840a587270f1e0c048db86fd0dfe37a44e186bd0d12196c0ed86f1106620ec41192270e7a096c2ae89890d4e26ea180c09502ca05a444a8c7f003e00744d6860712bd08e600e8c7e82971cbc2e485bb063a0c3c0a587710eda1bec30986750e55052e0b18167047102562dd8163061e059c38080950eda052c11cc6d10d9e037a0a5c0950b860c5c380874502c605940a5823901f203dc383895684731c042dd830f0eda1af43b7816902ca1d7c11c8513060203d444784450872268c320899a8a270a0427982630b860c5c380874504961ddc28d851302d205640b285cd064205ac40285e7103a46dc0af87330fc2180c07a888f03b6268a301c16902c6228c0ed8a208473170c18b87010e8a092c14085bb061e1dbc3b686bd0c0608e23afc16302ca288c07a89a48497058c0b2824a8c0705a40b2830101ea0b8c447897b088a190c4d1430182d2058c4518445087228843208a188503058c0b2816711e603d447f423985fa0c0428d851302b213cc402881d0471052e38085bb061e02543b686bd0b860c5c3a2816902c605642e6832102ce052c8db88010502287c46a8ba9124a2e9c5d287770582098c27981db0c062fcc3d39227027e0a26050811701c90a060b4816302b20a04144830501e628fc52088a90ebe28f2400c16902b205940b389a1138e271444a88f713860a04144875f8eee098c27981db244e180e40f82398e62057a0a5c7010b760c3c04a876d0d7a1dbc2e183170e8a058c0b285e702960a3c14082890c0608e44e280f3147d08e618286bd02d205640b2877904c613cc37988131036207c92e8995244e1d7c0b5880101e6162c2c38895137226fc11c81cf0c9a1b5c4bc48018c5605a40b188a90ea2073c51e864313e11d7e315816902c61cd407988a90ea210e451e864114611cd6315816902ca22543a88439138619044dc46038b860c5c380874502c605941a48735138d0d26079856514810c160b1816502ce241407988f682d71de413184f3156e1bca0a5c62b02d2058c0ac816502ce287c46a8ba9134224945d387770aca098c27986f3103620744ca8751174a19045c7858b0872201204ac5c3062e1c043a2816902c605640b285cd0642059c3c787750692202450f88d517522684492858d0aca052c3af81d503b607640e78881174a297c0b581e7236e180c3028645174e2e0c5c784f3003e110c0378801060a1e2408b80948ebf05944d085c3062e1c043a28ba90aca0b040b18a1f0b1a0b9c0b3892502d223543ba81590b9a0c8441892271076207c3af86bd10e62e948db85e7110e2e9c3008b83088613c43f048878b860c5c38087451752059c49284f30e621bd2439c159244e20440b3892502d223542e4831d088a1d443f085e709e61bf45d3483182c6287c2c682e702ce24940b488d50eea172418e815904be095c131825b14be2d8c5d38b310fba2e9422288310dfa1f3435e86d3172e1d7c5cf84e124f120c62f386070cca2e0c40784f110091f762e683210c0646da0a5c5c3062e1c043a2816302ca1e3c1a4880913422ea41608a1f0b1a0b9c0b488d50eea1734190862b0cda2e9431781db088a05ac0b3892502d223540b18a1f02b20c8418781cb00ce052c5b1817514be007412f809981321e243ee414b84ae4b940a5480d89b6094406f434982c605943848705069120260b181650e06092e1258a24900f002c02e48039a4a0f3464547f7897a4a9a3f9c4fd00a51fc691a91cc8fd71fac7d9848320a91fae24084851f4d1abe3dc86ae8c7306ec31c47e989d61a2c0af47e78ada04ea3e7c76d08f21dc23e6c2710d4e1bfa3e5c49d0946014a3ddc2510a151ee61b6844923991ede1df844707811ebe00091dc8f5b120c19c47a9865a201c2a087918bae11ca119c00b04651e1e1ef83ba8f0b185c96c43af888e1a040e8868103360ebc2384783891e463a3c0c48308c5124624884c508d91dce30a83c08eab0e2c2f0860c8e871d84327461f82c6059c12880d88b5705a40b1808085f705a40b18181883202020a3c20d03e905160b1816715e9048e37b86b2823b051c92087a8803705a40b1816502ce00043b9801b001204744488887114a048c05588db258a051408688dd01ea1e0468c412382d2058c08e88a502ce221c0b28891003600243b98001061e316c9628181028a236c2af84ed01b20bec091861f028e33742c6810b0b56237a30fc16902c622940b28891061e03cc46985ab11be1634008814a8607450493541238f6e1ee48be914102460c0c07245ab8dae187a17dc2fb05fa0794091418182d2058c45281651122043446e80f519b9047600d80090302316c00b801b00121dcc0b1816502ce23d4480811d01ea24b42d5855f003600240c0877319ca04740b381631202059447a80f501e6248c3aa892d0e861e1438c8783126220ac3d887e28f0b059c0b288f502c6240408e80f101e6248c18b830f05511d0e18e83170b86059c3448481045e33d448b853f0d221d0c4984755a26233ba08ec16702ca23d400d800903021dcc000816319ba04342d5855f0239) (ReplayFast.packedGroup 6 0x2644358167124a05944d0816911aa058c50f80950b920c740ac83170b860ae4079825f04ae096c52f8b6316621f741428ba50f1e11142c6822b0e8e1bec18f80770d7a2e0c2b284f1145d08ae0b3892502ca26840b18a1f02b21a2435386a3172e01dc2af84ed0b81052e04c886b02c6287c04a8165062e17342e183210ef61dd43bb8c51174a1e3c03b8713045646da079c09905fa0ae40798167124a05944d0816911aa058c50f80950b920c740ac83170b860c8418391b3053a493c0ea882317060acc52f801d0f922e5c0a587470dfe01dc3008ba5088a187404d8ab3060300cc0d842b381320bf415c80f3012a0aca17ec86b02c6287c0b282e705be1e3c1428b628573059404c89a102c6287c18b85c305720b0459886d100ed0ace0b3892502ca26840b488d502c6287c2e48159060e46cc927882303aa2e0c18f814b172e13b405580e483ab493c14e84f10879052e34486a100ee159439e40f382d223540ec81db14be1f745d24099812a05a40b1815902ca0c140a580f3056a214445480990b4616b42d484ed09ce13c42798a39147628a451f81d503ce1e3c15982fd244e07640ed89d508be28f217ec5c902c6097c12d89d5140a1a9c18f42b38b920c740b1883b105a1d6c35e86fb0d121a8428d41e78b9216ec18e830f0d9e1bf43e786fa83ab058c428816505ae0b7450782850f1d02660b1814b01e605a44548851056a0c1404a831d02b2059418b81d513aa00740ec825f05661e3c04c8a3d0ef611140f382d7141e0a1451f85eb05fa498c04d80a701521e54502919d0dea1a2411742fd82c6059418b8321006600d40d8893683cf097c0ec801d060e079c14e8300813305a40b188a902b21734190866d0c8209fc518808513e210e440582d9187e0262159c30504be05a40b180f31152076400e82b502b21734190877505ba079c9138307022e20ec14e809b0b4a11143ac8a3d0c5619b20eac163029603cc0b488a910a20c1404a815902ca0c5c2e182b303aa0bf412b826304b6283c51f8a050fba28f422282850f1e162435e86d3147616143ad8839100a0d24368c6a30e8d16260b1816501e62144142878f02d222a422282b50b920c740ac879d0dfa4b2c1a48a410e4e179c3448df90e7a20a44158995100a1d4c3a842858b9216ec18e830f0da21bf43e792ca83ab0a140ea427f8b9a0c84321866c83ab052c07982b302d2058c454809502b2059418b85cd0b860c840ea81cf03b627c451e827f0cda117c31586450c8628a4518878f0be6110c2c487450eb20d2493c451b8e7a29020eac14b01e6058c0ea8a05060a05a4454815905660ad49359141060e0a7421e8a2908be28f418b85c30a361d1c3568587147107560ac814b01e60acc15a926b22820c1405481d501d1161e055801701d1146e0a580f302c6059418b83211482144e30e81a9126d117e2e683210c0a46da21ec01f08860c0e0748301822e026a159c1630ef61de451e87dd147d07560a5816301e60c140b480171151052e182831d02d2058c0ac8165062e170c190816712a2225416d814b138e1d1c0ea86a30d42262406589bb0562096c05684ed1882079c4af87dd1386076c935914101d2007c21e89ac83cf00740ec830301d107562e1831702ca052c4e387450e8e19d40b1895105b6212418285cd0642271413184f303aa46dc4e181e70e260acc15889890d561772159c16502d222540ed84f304c61de43448159244e1f5c183881f24820a7437a872d0bd226b4159816502c625442e485cd0b16161c4dc89bf06ce0e62159c30f0d7a05940b4889502c6254439b897f0326117c0d189b900de02820f3c16502d2225419085cd0296271c18289c504c613cc0ea91b71386076c3bc85c3062e1d1c344816312a20b6c04a81590f1e163413e92271076207c3ac865b0de907560b289c50ef2170c18b87450e8e1a240b1895105b605a444a884902b2173419085e708f21bd4336881f1386076c91382b3035225ba0dec5bb061e1c4c5d887ce8297058c0b2895105b605a444a83050b9a1cbc15b814b138a098c27983010e4e144c2f381bd03aa073c0ed896f12fe270c32181e6837b1cbc39384f304c61ddc0b28169112a058c4a885bb02b20c3c91387d7103e20443e086f30d7a1dc4315873522f6270c3208643137225fc03781bc8a271cbc13184f306021c9c3bb816502d222542dd81590b9a0c8418791b71386076c2229227060e207c14e924f0a261bcc8bd86bd0c561dc2289c72f0e4e059419085cd236e270c2f489ad105a207c0b48895088a13cc131877702c6254404a81590c361d5c289873d0b621a2c3468141014202c4072451389e617242dd81650b9a170c18787390aba1cb44dd86bd067a1dc41f383f1072a00a420b877286031ddc0b28169112a058c4a880950b7605642e68321061e0c043b6878f0b1a144c2f391b71386076c32d86ec8a27058c0b289510b1a1ddc0b4889502b2144c4e181db088a489c3f0881f0e721bd2289c16302ca25442c6877702d222540ac85cd064219b43158759106a20e441d919d244e1bd40e7873912fe2014322843913710c063bb816502d2225404a816302b2173435e83010bce1bcc409881f105e489c0ea81cf03b625bc4bf89c303ce190c31586f10f1d0c0635e80950eee05940b488950b92058c0ac85cd0b86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52c115c603002e07663d38bf3060504fe03b80e50ebe058c0b28099128a15644268281062e170c190857b0a32145c2be8a1d1432052c510813f03b2191c11580f30e8a144c12540f38ec203ca115c16306ce105c50a85e91b9503ce2e485bb062e170c26e86810e5603cc23841d989e6058c0b28945109a16ec18b85c3061e1dc43b786bd0daa075430b872b0bba1d1c35586890d5227ec3968a1b015247d20eac5bb0b9a109c2688dc6827f02640b180770afa28640a586030af6287414080e50ebe13cc1318169114605944a2884d0b760c5c2e685c3061e179c09f87710ede1af436a86f3103a075450a8367242a185c0c3cbb10e8e1caa09fc5e70132058c5108077050203943af84f304c605944a2855902d2228c42680950c5604643a8824b101e0b043d881410d121a3430e89fb027e24da0a5c5cd0642190433640e5839a058c04c884d00ee05940a5818701ca15ec2bf8a1d03ce1e3a0e6c1630132213404a8165062e17342e183210ef61dd43bb8c5114421e3c51291b7037a1d1a0c3c163013205944a2884d00ee0a042e4831d09da139c2788a1b143a28540f3878f01ea180c0d881870dfa1bfc3e686d30d4227ec506824b057602a412d82e11031061e07a860302c6052c0b488a30bce181c4e9801d04be026c3ca87bf030d06c60b18169114605944a285cd0b8600cc01b878b142d03d62e6832101e9052e0b181691146173419084450886288450a80f58c0246da072c07702c6059404c89450ab205a4451828102b2173419088050ffa16c4415917d17e61e9c0728a21236e1f7430089d3142a076412f843c81cb01dc0b18165013225142ac816911460a0404a83170b9a170c0ed80e50d121d1c125861b0c3a285c49b80f5143604fc4fd825b039a10f4019878b142904fe0b18165128a0b0418e8317027e00cc3ec8143814e08ba09fc317064206c207ac16302ca251418b832101560c043f140e582c605a44518165128a0c5c2e1877d144a1d1c35086a3143627ec12d8586813301dc140816902c605640b283170b86059c07a8581111e03943c78775027e268c22280990e8a1d1c2f986890c2e050c3af86a10d4626744c080cb0aa613b405687fd19de466428f848a8287170c18b80990e8a03942f986170ba21d1c344816902ca01dc07a888f027e268c22281630f1e1dd42c082810b9a098c279822b045a17a44cb814b02ca01dc07a813f134616040b180e50f1e1dd40b4888f088a0a04279809502b2201441c8bed028508b60ac8dcb0dea144455b422b8dc605a40b2888f134611140ac85cd0b86179c30486f5103a20140a5c5550aa62664895899c8133052c0b4816500ee03d4447813f134611140ed816301ca1e3c3ba80990b020a0404a815904961c9c2ab8df10cb637a4115875f04c613cc3f088050e76207437a422b82d205944478c7f003e00744cb860712b5052e0b4816500ee03d4447813f134611140ed816301ca1e3c3ba80990b020a0404a85c9063a056418b85c30c561d6441b8839132a19942f3815f0e8a092c2ab880509e61d7c0a586fe82bf0c5c2e186130be5052e3448833104620e40ac81650aae1cf440282bb09da2604353899c827f058c0b280e50f1e1dd404c816900ee03d444788470b020a0404a85cd064219b48db862b0bce04643ac824b0e4e20d441c883b0aae467409f875f0fba08e44ad413f82d20594447815904c613cc37a88050e7610e4913899b039e19144bd40e5813205a40b2807701ea223c4238581012a172418e816302b2173419080e5134619b48db827f0c8218f408c897b1336021409f824b039e01b421c8cd90eee1d8423c8cd50df633443af86e70dd20fea072c16500ee03d4423816302ce03940af814b0ebd057e0b4816501ea223c4bd84450ef61604140815909e6057c3ef92410e6d057e0b283170b86155c4d3822d0e89039604c807701ea16ec0b2830f01ca1dc43b786bd04561d7c0af8557134e08b6389813e82bf01dc14084f304c605a40b280f5111e11140ed877b013216040ac83170b860c843f08805103a057c34487470352473a115c16501ea211c0b1816702970a140f380de81cb05a40b280f5111e11143bd88470b020a040ac862b0c9219344cd806f027e03943af81e7133e139c3cb40e589e6039209fc165108e0c5c2e185570aa6269c4ce80f38d361d1a072c16902ca223c22281db0ef617240ac85cd100a1f7c40787ed0cca102c2f385e906b60e644cb409982d2059403b80f5111e211c140816305fe0b9c09f82e305be1e3c4bd898f04fe0a144d1875f088a005c3a7407782c6059404c8a1f01ca2e9403b82e705c61e3c13f8b0080ef059404c89a102c6287c43585cd064203945d2866d236e046403b82c10aca18ac0b3892501e62e9c2798263029605a446a809502b208ac3c7858d0eb220e441d8805244e10e40e78b8f0c8a2c02115c5cd064219b40b488d502c6287c0ac827f0c822c045c781cf0b1610e43f041438b1a28aa0a0c37b0de9046618b85c3045903960b38099124a03cc5d384f304c6052c0b289a102d223540b18a1f02b20c5c19081db088a046407282bd03522aca08cc167124a05a446a8163143e04fc17182df0e9e2c045b1801d02ea297a072c141088a076c3f083070232493c072414183b6050c0a08307053a493c14440f38296) (ReplayFast.packedGroup 6 0x12403b8439014209fc47e89f509e61a343fe809b13d502861608565063a058c0ac831702ce241c52284f30d1a1ff4503809ba2fa025e11480a7023d01de0b48163113e09fc455404985820c740b4816302b20c5c0b382d900e222b444182630d1a228411480a70f261ec40da83068073005c0b18165021e05a42e68321128a2544420888b0072254c33691b70232255c3838d3d0e4e09fc32080968073058c0b28951128a043c00b85bb0b9a170c18780391a6201dc4ab87070c36187469e8949127a1c9c3b8867b0e56185c69283ed00920e8c1f984050b5632ca04cc1b300fd01de0b18165021e005c01c8d310cb634b442083170b861d143a381bd12b217cc317862d0c2e30ec692403982ca058c00b810f007201dc4ab4097927e02144a5809580e232ca03bc5c3062e1d14309874702ca058c420816711de039434d8941129a032c0568cdc807319640b1816512a2251408780170b920c7439787070c3a34f449e87270ec2184c3958d390ba61a0c33a86fb1a6a255434686e51282007669682cb0c15005e2e4831d02d2058c0ac8165062e170c0b3809500ee025c07c80f711de222c00e89530ef6076c2228099007218ac00b878f02be0b743a2875912ae20cc41b882f0aae0adc41189950fbe1cf433284f30d12179c37f8954802f00e4315809902ca01dc04b80f902d2058c07b888b003a254c222877b1082056418b85c30142005c3a8880f100a155c2a98957129a1d143a387130d35005e03b809701f203dc0508039013205940b48163111600744a9844503b61dec0b388ef012a172418e8159062e170c2f380170d7a1d843a289570aae0adc30e87fd0ffe201449b8823233a1cf434486ff12aa098c2f58311060e24ec4a082d7059609244a140178bce02840b2816902c6222c22281db0ef6059c47785c9063a1bf44aa82630bd2251c04d816502d2058c4458167002e23ba04dc16502d2058c445816711de05642e685c301ce1e8c8a087890ffe026c2aa8553006625243c5894c807300e40b28077012e03e40b180f70b860c5c3a38957003a254c1908512814305940b1884102ce23bc27384f3129e079c4aa40398132059403b809701f205a40b180f7111600744a9844503b61dec420816711de02540ac86890072255c2ab82b70e7a20ac40284ed09ce13cc4a6894f12aa1a9c0f389410f1e096c19240398132059403b809701f205a40b180f7111600744a9844503b61dec420816711de056418b85c30e8a19d401c86a30d5a1aac4aa894d0bba098c27985530e2620143c782dd04fa0c1a01cc5c3062e1d1404c816500ee025c07c816902c603dc445801d12a6076c3bd816711de02540ac85cd06420c3c4a082b104b603a43c785f305ba185c1839227053a20ec3ac862f127e072c03380a100660fb40d68949007224da074c16502c625042e183170e8a19d40b4888b088a21040b388ef0b76056418787710e261af42ee869b0d3e253406589550aa602b40b5865b19f5026603b809701f205940b180f71082059c47785bb062e170c187857b0afe146428b857d129e1e3c4a580990ee21dbc36b86d503aa250c30b85dd0e561d1c35486ab129a25040658201015a07c4670409982ca01dc04b80f701f2058c42083170b86026415b82b112ae25043a380e58d56074a04cc09700ee03e407b816302ca15fc3c7857d1296193449f82d90c8e18ac0b388ef108215ec4a781e712aa098c0b4888b003a254c22281db02b245ec2f4894706ce03cc15f817c803b01dc04b80f701f2058c0b285cd064219b400e857f0afa1e3c320894a803b01dc04b80f901ee039404c816302ca21042e683210cda46dc08c8957056e155c3bb85e702d2222c0b388ef012a172418e8159100a16c43ff882b0f4e1f9439e8689003a251c00f8385066203a44aa86fb18fe1d8439340e98d12058c0b3816511de17242e182630d1603a4433894c803b1a24072816302ca21042e683210cda46dc08c895702d2222c0b388ef063a0c5c07a845f12aa24ec131868d003a25040a180e881cb058c0b3816511de13c4279894701ea255204cc09702c601dc07c80f702ca21042e683210cda46dc08c8957056e1ddc31581691116059c477809502b2169421c84431296251c0a5864501ea1e3c49f895505ba073c13186ec812f01dc04a816902c605640b283170b9a170c1908281013221344a288a3039a03943af8263012e1694222843914422864336814b0c8a08ec315878f13da092c17281cf05821bb204bc077050203943af84f304c607340b18165013225142ac8169114602540ac85cd0642025c3c7857f100a16c441c8bf30f4e04fc336862b0eb20bfc21e81d9142a007422f89d2827f01dc14080e50ebe13cc0ac816302ca02644a28559039a025c3c7857f0471025e03b828101ca1d7c2798263039a058c0b28099128a15640b488a302b21734190813f0b62025c336822a812f073403b828101ca1d7c279816302ca02644a2855902b204fc2d887a717e6201440e826302d2228c42685cd064208b450c825f236e09fc2f3811913da1bd412581cf00e21a2c21e8097143606c450a425f82c602640e68077050203943af84f302ca25142ac8159027e08e62d8826302d208ac451422d839a01dc14080e50ebe13cc0b18165013225142ac8159027e16c413181691146)) (q (ReplayFast.packedGroup 6 0x64a03dc16902ca0c5c19083ac8093177c37b860a807314741d2401d802e058c0b2810f0072012403d8085003a025419680970e26170c18b87470232019c2e48761063a1bf4696816902c60c5c19081a9113a27942f489dd01ca322c01b887d066e346204bc5c3062e1d1c698865b037a34b204ac16302ca043c00b807b010a00740338095100603a204ac317064206a42e183170e8e1c4c0b481650b9a026c0304067833e343a00ec039003a0ad4042807b0092058c0b2810f002e16ec18780951a621dc433d872b0c2e349404b80670c36028465980e901e7009492d85aa81d3058c18b85cd0b860c841f681ad13bd028620283a280cf16ec0b48163062e17341908a41115e279c2ac81ad00661f1c0338405085a28da04bc2b502d2058c190830f0c3a063c0d18a41115e27dc2ac87c700ce072a04ac039003a0ad4042874900f601240b18165021e005c62185c9063a05640b3862b0ec2184c69c872b0ba61a0c34086750df634d404a8d2d0dca198c3308a3f12121564364936105ae095c2bd84e70fc1025669a82b50cb205a40b181670bce182404b8095147e242450488ad0ab202a43a89347023d025e18e8317044d02560b4816302ce025452088af1216282c3a880a9101e1ec43c940958b92058c2e1861b0d1a1a2c4ff918914050076042807b009219640b18165021e005c2e4831d012a1d843098d39012e2894395861d0ba61a0c33a89db0df634d4511868d0dca00744fd4097812e01ec04a8613010a1d840b18169114621340248039002e059408785c9063a0c5c2e18747023234b437e8a230bd228540728c8b006e028450b40e58b9205a40b285cd0052205c1e08417072902862e685c3006621f41f8409780f602540b18165021e005c18b85c31a4a025c3a380e50142285a072c613078e21f468c40a18c2617342e1809b90fa0f9a04bc01702c605940878d2500f6025430980850ec201240b488a3088a00e450f855902ce23fc62185c9063a056418b85cd0b860c841878a250e560b0430d86810cea285c69486fb07da1454511803309e6466a04ac03902c6287c2ac816911462134042807b0092059408780170b7617342e1830f1a621dc432d8d2d012a185c3898d25144a0b0430d8a1707460fb420280330f8d025633d83170b86061a042c07b0092005c0b18165021e0c5c2e1815f0be61c9c6988617010a289c317809713d902160b18165021e005c024807b02be0c5c2e185f30c2e00e40b48321061e0ad404a8559010a22c404d81cb00ce1f1c0198035035a27a204dc163062e0c844fc818f035227a2042cd25010a34c204bcd311a4a0c8418781cb012e16ac012880304c1025e1908d310cb634b42e183170e8e175c2e886590b76058c2e68427012e0e2c3aa860906ae05d43518cdd0402343c0d48d15041a067c4ec40979a4a34641e38260812b34c4692816314860216317862d187501ee0b18165021e005c69e807b0092187418b8321010a1c1c0d489e0810b058c03d80490c3a0c5c19081a913b501ee0b18165021e005c69e85c3062e1d1402480391886290451285590e120ad4526807b050e058c0b488af03b6056418387b1024200d401b862880f7059c0b1890b10aa095c1318a11050a292a03bc1b302d2058c1f980948093005c0b18165021e05a418b85cd0b860c8402487451a7a01dc336807b148228944578709149a09fc32080a1012a27da03dc3210b9a058c2e1831700921d1400b8165021e34f403b91b70cda16ec18787311a6a021450f884d0e0601ec51340858b76058c18787070e0a2144521807b8eda18f45d84077944228f43838a468093058c0b2810f002e012403b808504fe28cc326807a810b01dc0248163010a27bc0a589f2810b01dc0248039002e058c0b2810f062e170c0b380850c26025c050890710a6291c04d87468143058c2e68321236e19044278119146d025e309876102c605940878c430b920c740b48159062e059c397856505821cac34186750df634d405086411432240c4538a3505b2073c131868d060e025c50040a18582159418e816902c6056418b8167120e28844558a4505b2073c131868d060e281c04bc7b1012d021603b8049002e058c0b2810f00f718d469840778092005c0b18165021e16ec0b483170b9a170c190815f0be619b430b8a21146610b403b89f300fe063c01281ad13c501de692816902ca01ec1d183c3078e200c4038d18809300e400b816302ca043c18b85cd0b860c8418783f3009202140af85f30cda34c430b8a3d149218cc69289f3073e072c03b8a2c810b0fcc0b481630b9a0c84050866d236e09fc0428cb301ca22bc03889f681cb05a40b183170b861d1c0728071107a0462072c84b08f102861f9816902c622ac5238713014227cc04ac085012902862e1831702c6291c3a3885302ce241c3a48165036618dc698809b81ca1a6c50380cb01523372024c3f3002e058c0b2810f0b7617342e18321061e1cbc39380490cda34c43b88a3d0cf61cac30b8d25073e10145168cb300ef0fb401285aa80931cbc39383f3002e058c0b2810f0b920c740b487610c261cac34186750df6012465981c9010901260b18165021e005c69a8039188605a403b804911462884038827f13d901de0b48163115228f413f880a80930b042b2831d02c6056418b81670afa) (q (ReplayFast.packedGroup 6 0x39aa37ec0131cc915fe30b857e88bf185c22f46f1849e07140be46ed8c1e07ac33646e98026399a373c4bd21211b96290851f21e51b561fe91e68da3148487946cf8e961c2a366c1e901451b262cc87688d5b004474f46ab80223a72142c20d05090be617c87708d4f3d6c0088e668d4710548e646a18a92005a34fc51d0f0115662e485c309521562260d17509811a7628e92b724510a9e28e915883430c3c2e18317054e068234dc21103311a6614682dc8ccb1cbc3584663802239ba330c5990edd19662908655852230a22fcc4192399109621292ad07ce17e4302836a8c9316fc2db844f0a960eea323d26d25e118de33986368c83120436c463d89061fc231bc6f70d6d18d60088e5c8c670e34336462f8a660eea316c6172309180e17687708aeb15d41f84601a0fa4c1c9638dbc8bf310940e486550a1517de35c86b104e20c9a183c617060d063e30a818e80db185c03645f58422418a2f9c1bb164917b617b864d091117ae268836c8b9f12040e945b1802239822d6c3f3251116ae7f882df207916a60d18ee88b4b0b7c7f845a3a53e4c1a2c6c1830889162613282248b0f108c20980528b0b135c21191cc8b0710141d34581884247322bfc545077d15660b3831702ca0c7411380ca862314c439f4307860e14f4298831087cf0dbc21281c90a164ab41f39324860f0f0418383be83cf02840f34185890606143d6455787864a3a257c3f3095d0df61be8183260d069e1ea81a7251d154e1c78551898e0db20f3c69d0832079a2a7c0131cd9146e1f9808686bf0d7c19b451986c6365a28ac48125f5144e83785df20d514462f18fee89e7068c8914349833a0f541a444e785164142259c3d5067512c6241836186c21182257c1b3236108b6290822c88bf15141e04445841a05c2221c1b300f510f628492450d31102e0cf80c287f7406c145909e87ef14f4217426782fa099c0bc43e783d20eb21edc28b03290f4e12884ee875f17442f741cd890207321d6c17902fa09040c6434986920cda1d5c73d0b064d221d0c25102f50e7e0cf8c32870b16cc2df842686f709ec725435d84264b421abcfcd18523f421a4c5ed0c4d0d0e2e887610b9e0462192c50914ad0c7e27a84aa8633164498643118052061c029840d07790c1e20a8186860b089c16680c88607147c6cb8363074d0bfe282839a85fb067c5ec92a485770a2c63441ad85ee1b6a0c3c3db0359017e1a1805e82db05b40c3416b857605aa15fc2e9057d0b9e2e982e685f706cc958817085cf130c27e846e85cb03ac06a817b05c705f4170c1df03190b7e14582dda54207da16dc3c70be90b661e087b707550b2e120843f02f50afe175817c857b16cc2da84b2857716fc2e284b285731b9459a40c782ce0594063428985123cd41068f66856f130c1c7836c856b0b1403042b385ee1dba14ec5d30ba20b4c0498724839b083c0e64289841e084c7934287841e0a02142c28b03e90a060b8817f20fe07ca13fc7171c3109862e982510ec203940bd86db099617f413a86fe84bf130c1b6425b871e092e264836c847712a428080c68473159c2b783be845b1cc4147870e84531744114422b882e4732114c38f0bf2014c2c9864e8403105c8eb41d3a46a074a0f3c5cb0781076629f80e9075e0f020eac3710671074e9088338839f12c42de84ae839b0cec5348698837b0a3463441b5851a44f20d8c417266506b61f080528343152c00b4199851e07d20c7c41706d647341de80ff0781061e79784871f15060627d836882db12042418f3482d7009c0b6415f85620c620acc38707ed02462238090829719dc0d041438c26461a09fc5650ef904762f1800d094e46b208cc6130e8503e61c9878281ef00b40c040f580121d32079c0290f0d03a630b835c81cb19ec8c140e38cf60e82050c02d05f5026e28292b881331a1410340978af21e8204ac37d067102462df85c508920d541a9808f8bc612b2046c5510b66153a042c1c102f901ee128817c80ef1c84152406d8d021772034c029077d019e37281830bed017637283d2806f06740b9401d8e961b3200bc16302ca043c00b8067062e0c840d4805d006600dc00b8165003a05a445c88c1111a0b6c2c08559056a0474090405d806e005c0b18165021e05a418b85cd0b860c8464581ad034601741f68803117901760b18165021e005c01b8321062e06b464581a302d222e4460805d0e02223415a8559003a160416d8167110a0c741ce86170a521fec3ea87b30526047c0f780a7015202ac45b88bf1ab208a202ec169062e170c3a28d3d0e0e230a01bc01702c60594087801d00ee01746928037005a01a201bc3c302d2059418b85c306420c3c1df83bb0c2e18543a28d3d09120eb40b48165062e0c8464581ad006e068c048896f0e0625d202ec3c302d205941ce83c710063464030800b03320174012806d196501de0b18165021e005c033801702c60594087801d0b9a170c03b807b1a4a0fb444d80f3196501a60348cb280f7058c0b2810f002e01ec6598193005a05a40b1809880f70074036c06d032501de00b816302ca043c00e8c4302b20c5c190816700f6322c0d6896912222b2c55685590b020b6c15a80771a4a021438083350a5232cc3fd87f9011a023c3d992270ffa038c08f4085862e170c3a28d3d0e0e2b4203bc3a300ee) (ReplayFast.packedGroup 6 0x5c028416984a205ec36e85fd04ea1a9427f86fe82a700ac0a9926e82cf05345fb816581b6058e13480ee8293147c89f41458bf61c8a06fc3fd18310346975817c818f00b432f40a1833a0f6a01dc2791851006e33d86dc802f00ec00b8317061e006c0508347054502860b181650eb9006e00d80a1068e32fa050c01b068e031a030c19f0c5100ee1a3803b0142006c0308d7d1b0a06a428480d1001644fc64a40d1803605a40b291a1192a0f3496940a18a8215143774061803600ec0308c950a12476c6c240618a1205a40b18165062e0c3c013810b054a15140d48d85226a018201dc03b0ab2006c01d86a1014232fc063c01118c901de0ce80c28077006c0a28d810026319201ac19d1865006e00d81a1028a058c0b380d9046200d40088c6a806b07bc6618035225a347a01ac02b07ad006e0d0832f0036001c2e685c900ee0514063839500760de42e180130f2600940d483e9006a314a01dc01b0e0a1e4a00dc5cd0b9201dc0d08145018e0e541a281ef0b7605a40b18317064200043c9842701020f5c29f83a906f2006c180801b006b05a40b2803b1356236401a8abc818f06840a28345018e058c0b380d901a2000435b40d1846214fc0098dbd18fd031e1a281a1065e07bc2dd816302ca0c5c2e1830f02ce031c06d84670192001c3af82a50f2616ec18b85c3035e1c142a640c783420d140b1816502ce034406480c708ce082490480de81a306841a2853f00ee05142e4831d02c617341908167072e052419180d90f2603440ba81c90cda183430885df0df503460bc817f01a211143d18d0482930d1403b816302ce05221a2c317002e07bc18782a302c60594086802b0f2503466ba805b1aa501de0d080d1028a17242e683990f2617840d083cf01a207bc0b183170b9a170c0b380db22660d1430f846b25ae01dc0d786d3000200b41f64077862e0c3c03b461f862e0c3c00b84710d020a921a2c16303de06840b380db061e0cbc18b834508ce47543c143cf82ca059c24c83ce81a306840f7816302ce187c06d879300020c5c2e685c3061e00ac012870505461e2c068461f8c3e1b4e0d08145065e058c0b380d9000e08c400686d30d6d0d2e1a584708da707cc0fb8279002e14fc369820d1a120a3c66e46d3863a0c5c190830f1af20a3c68746b7884e1e4a30fc1ef07ae06860d0835b0ab3187c3c741a182c6059c06c8787034233ac2ac877f03de0c740b1831702ce1e3c33980db0da608943c4847509061adc2f18d948f1f17242dd816302ce35120d0c5590efe07bc0b1816701b2036c3ca8231096a1e640d0879d0dde1e843d3878f1b311e9e000837f225a34623d0c77f0f0e058c0b380d90f2a036c25a82310f3a4a640f786ef1a0a1e843d1c05b19dd1e86000837f225a33723cec79d0f4230d400b47a183de0c5c18782a28f3b058c0b287a0834307bc0b18165034249f43ce87a1986a04323cec1a10bc617342e18001005e0fb61f683588f331e643bf41a18f3a06823c3c77f02c6059c06c82310f3205940b387c5019515663bf81ef02ca059c3c38559001a03243ccc4750f13058c0b3923501b51e1e3c38d0102c6059c06c8231252a337a3c3c78702c6059c90480d88f0f08441068d6e8eff058c0b38db70efe1e243c38cc90142303c3cc4789865607bc0038789014200ac35046ef8342058c0b28317061e1bbc152802f02151e7643e86170d4106862dd81a08f3300042dd816302ca170c00b810b0a911e560b1816710191d76015810c86f30de43ae8d948f2700540098c5686f31d746d0837918cd1e3e02d8daa8ddf16ec18b85c3061e0a942a380168d4316ec18b85c3061e1a821ebc16302ca0c5c18786ef07ad1e3600185dc8f17119c00b46a185461a8202bc05724151e26638801119911e1e0088c708ebb1d7463a83751b7506a618b83210351109e2dd816902c6173403f80810392109a3c1c2a3002d128607684a10191127e24f84a500a51bce3c686f28efb1dcc0be82f500a11dd628080de8ee705ec0ef817c8ee307a4052476f85220a347f6475f804e00a42a6475b85de0bac1858309045e089433c820685e30bc406e421584aa07c410a4297852e4632368c75b203a1b44875475b8eb243e4291901e8eb3147c28e90248a531ff43fc8528890f1d646ce8cf3090e376a3acc75919c612146d347598902120c67f46bf8cf21afa0e3c1c704991d5e33c82048ea71d4c28f852121c11d4e872852321b51d3e3a78fff1fea14747f9474fa32a148c290906887eb0fd42cf92e702f91d363f9842e8e93112c32292fc875315a41d4854c8e8f15a42a6404d809a001a337cffd0e963fe222bc4570cdd15e62bc813a8df319dc238426b8a061be2072c4c901de0362071c0e30286039413585e10dfd1d162b384f50b1e014a3a1c36b09b903fe8d6835901fe11c239fc597085913968d6835509ea139239dc38d1922182239cc3df06a91cde3db857707e102fe02a80bf0b5d19262248648853b0c5414e406d865a01b2316c32d0c59076630b81d88247177c091457f805e15fa22fc02f08bd060628281808e6b0494085473388ea2a72396c54524a51c86195911e8e2700a40c7470b83d61a4a383c32d0e0d1c26118912c8e0f185c3da4705865a492a0f3c02d03cd048e339812286670ff423092e906660e8a381cf5f0022)))) (q (q (ReplayFast.packedGroup 6 0xbd417780d88c0f067c3f64139862a04e22fac5970b32193a225c44b0859131e2638052891b140406e42638bea42a4246903c8283098c0a0445780263a8a0f6c1ed08ad17b60cf8ee08b9b067c2f642b181de0372149ce6500b6396a10ac2b105ae08540f887c30fa20a4a0afc2d702bd04fe09f85650b9917d62fa820d041e3f3a2fac5f51f51180e0b1846e833704540cd44c189821f7a29dceb907aa3dc2245c5990c050fa62ae848a81ff003424c868501fd093e3f182438a76014a0bbc52f092a11b205cc2470056053416580d9048602e414d805102ee06fc0f4807e817307fc05c83e88487049c14a810a80374cc499984db04a201ec1d080e10c0e0bd436f864d0035087e127824300a1086e10d821f00a11fc630b853f07711fb60d18eac8f6300b40c74719879a4a3a325c1bb26d5187e33e8472889348fc5918449068912262db86150c95006e99984db0036122436f434787160d1a1afd289078e0d7a1f1c0010bc60f8a130c261028515862da85bd2671152e1dc83bd005e152a12bc2570c3d121e0b0815d090e224a2afc5610e3215742af89b68e3315844d8856517c915862ad85610ac626f2325c41b0bdd16ee38c864a817f0b3405f44f18b7613c204cc685048e02620c8c00b03211b761ec8052855b185c081873922ba11243d840bb84a21b7406e80bb055901d6051807503d205e23f4c3b9064247323e0c67d0f811b6e24b86f88cc31034977409984061f6404c42ed8dba1b6c17686608fb30b0c15f87730fb113962f084e483fb04940fe47e5805a07623f1c47308e21f8626687dd8926014a3ecc26500a1166e945859b0afd0206224845501010fb620783bc868f17841b6836b07da17841a3434b8bc6125c33b8351069646b23ebc5d308dd1f56365912f0f370b1c3cd442180520f7c1df4411884210423e9c00d094a03323e7c2a903fd1f361ff8430889b04cc0284075889a01d23e5c2210f3d1f26384817a8f8f1bc43b98050849b071412647c58b1e15322cac3ff210d132e06c84cb01dd08fe340832f230108662ca92e6838708fc10c81fe836f00940a681c300a204140db41c3804a070c04e807e8f8313443dfc4730dff11bc8e687b90b22159c27e805282bf0ac40f8815f0fa60a4a245c73d23de122a183c029060d18ce2c8844700a5183e22a86fe8c17183c319860a868f165c1a345eb871617aa3dac02903b11ece30b887c8f63185c151833d0a7a0efa0bbc1bf02ed1eae1ea81a30c511ea696f872907161e8e2cb87a28b3715041ef83d907ba00bc24c848f00a616bc2cd859f0f5116be089810d058e16ba234c3d508d101d603a88e883f706740c941f983f207ec97047a783d2027a32fc36b239a0e2432f47a3801a0d548d6844706891e86298871b00a6114c327479d8c2e19d43f74799a5ce03823cbc07f0d4a021a3cac46f044f0b9406680c904ca089a3c9c2e5060b0c140664227859a089a02ec4b500b91e3e082872a8f170f5419b41698ba613540b483228937126c9454137826e0322047c08f0955047e29f8470815702ac2af811e8b97185c2e544f18aca0b0409040e7803e095c27880e68f13171427c836d085d0c26184831503951e1e1c5872925be096c2cb840d0546014c1ee83508eff1644216475f85ee1db23a6c20d04223fea214c4930efa11b42df85bd0b660d9c3af823306b211c43a680010bae0efc1c2877f08511e0e186876c8eff4c1428581c918611d7e249875e8efb0d443afc5d308e10eee1dc83bb0ba200041ac475d8bc245343aa827525b64b7a3a6c39906a10016002818e847713dc0294003865e0ca4001823b019d1d163bd877710f51c4e389885d0d1a21da389c6910d162182387c677093611ba292c1eb0c0a149237ac25d0de907960ed85e922f5047e0f2811e8dff0c4c18a8505014a03bc05186d38012447a308c19f0c2101be0ad843900de1b4a377c0ef00a609a42cb80e08da7162c3cb46cb8f5e4752283c44f00a50ad616382b484ef141c13b86fa8d7f067c0d18edc8d6f0b0c1758050802f091c00b41f583ea118c348870e875f0ebc1ac46a5889a1dc218ec7b709a6063c20c841508da08e418e46a189f20372336c4670d71197e26c80528c3f02ac3d544118822014a178c2f102ad161e1ea85868c23068c76545ed83463b0a2e6c8c5023d172e29883be8b9317241068213218517267f1820f1f79170e7df820f1fd116ee462813e8b0f3b6c1e38ede8ab3053408544e5801a126407f449f8b224732002c0052301058e06d80e10a02058a213c14d01b50ace12884db239a0db40be817b05661abc303801b0bda1b7a159c5b50a06006c36f864d05650fb6223839106a90c66237831908e50f8e33b849701fd06462f0835507c606421f4d1a3040d0f5e27a84dc879f40b41469004872f185c0f340ff81fe11ba08cc44908a604621cac53100a50de61038203057e0b0c0284017802e1afa07fc01701fd0d1e00b84e4868b005c24f42d9802e0b62190c0170e890c7600b874c862f005c3be430f802e161a183c017060d076600b81d8830f005c0c34229802e08a2180c0170e25063e00b818e8547005c3e541a9802e172a0d0c0170d95056600b81588043005c0104191802e064209ec0170279045600b8114820b005c08240c5802e0312039c01700e5014e00b805280a3) (ReplayFast.packedGroup 6 0x10dc084414180a20abc069818d0baa164c2f385ff03561d0c019805709be13c42af88f10282262a084c5d503be0144157817501ba0b842f080ef0356121c26f803300ae13c42af83ab130d010e02687150bf6010a04dc5fd05c1023e057859302ea17ec06c80e1080e0dac2ff82e50135010e0218b4c809b02bc17b87bd03921c7c2c9871503be01442fd81750ace013408480d901c21dd4203808f0e8608a417241098ace17540ba82190212001c1a782ab011e0c7c246401f815e175417b87bd03921c7c2c9871503be01440ba8689003e01340ad82190212001c1a782ab039d056e2b380e10eea101c19092ed095101362a184670b42038200fc1750d1205b417b87bd0c861c7c38a81df00a20abc018801f009a01be0ba85930bf60bdc3de81c908aa0dac20380af0baa1c7c38a81df00a2028c2e287a505564ae406e404d887201bc08a869117362dc4609804d11c5045621c8b7b186e2ecc475804d84aa0132037c68f0d1a09744728b9d16e63054026c1f102c2076c16b847e803f1a2401885fb02ea05b438a8817015e175417b87bd0c860724315871f0b26077c02882af086e010c037801f01360dac203821908be04240808535000e0b54077804d031a17142f0829f090e045430d401f85ee1ef40e486430bf605d4344816d0e2a205c21b85d50c561c7c2c981df00a20abc06c80dd043203c4084810105aa01340c685e10bfe06ac243874300ae137c2af811516a22ca44c58811119a246400f8256822b1a2c5938b2f169e2ce446482d704b20792037c0af0baa0bdc3de81c90e3e1c540ef805102ea01bc15580d880df05d42fd8715006202bc2ea82f70f7a072438f859303be014407682ab01c208543a14031815e0bdc3de864303921c7c38a81df00a217ec0ba854308de131408f85a1022a03640778215006211643d38131198900c62ea806f006208dc1f5406f8262015c16a404385ee1ef40e48643086e1c5421c80af0c561c7c0ba8b5316b62d7c59b8b2b04b20b5c03785430b42282c0ad85d503be01441578215167e17a40f2917b119e075c3d38aa30086013210ac5ff031901be0ba81df05ee014415787150f7a0724595825904ee1c7c59b82d709d6190c5ad80af0baa164c2fd821501da0aac070840714161d0c0d4860f168e233c2ad806e8557086408084bf03560b5213bc0d912360864080898d01e202aa10acb2b01360dac59f84070bd2034c37986c316a902be17b87bd03921c742c9871502ea17743f78329065e101c10c81010a6a02bc3448003039e05b4389821510c505b60b686fa842b1c4c43c868f10fd05b613b86a0815f0bdc3de81c902ea164c38e87ef0bba0cbc20382190a6a040407883290e3e1c54380816d108e2164436813f014e02bc0548869107e1404255416d85ee1ef40e481750b261c743f785dd065e101c10c8535020203c4194878d0e2a1c040ef805102da137c3d280dd042a0f5c255886305a2210a10ac4df065e0cb435c84030df6026c10a84e909d621c210ac86f09c621d20b6c1df05ee014438a81750b261c743f785dd065e1ef40e48643065a1e3438085fb02da0f5c35c8403042a1e94158421585ee1ef432181750556152406e84f90c120b82056c0ad042915260ba82ab03be0bdc3de864304ee2062203c0d91a1a0382201c0cf0266049c2a443d7865e0ca4196856707ae152406e80e101e2040428084ab014e0854432813f108905b63a2832f06520cb442d843710be218c0b6856707ae152406e80e101e20404280884309560b46053813e82db218c1978329065a0abc35c885d1026157430e885705a2210c067815d02da1704203840321dd10e63bd87770ef230da21bc437086a10e459d845511952066304818c8c372d7c5ac861b16891dd627a8774902f205c5a48b4b0d162d3240bc819102e2fea40cc68f0d22302a40bc68d17f91ace33a87410d6516862d082f903924b9a409d0d521be0ffc7b94811978e2cf43488bd4901f0b14028449f89b2127a406c0131c05202e1f981b317890a8610d823c817f000415092550afe151405f8110901312f45e4480789020d82379c2590de50f261e492cc900b06cc0fd4379848e0de20fcc209194207e23d4c7a9040509be1378bb501dd027e0158086809b013404f4735804e1cd23d1c32d241d0de63b985d306f20994101434d86d61e8c1b6423d852e0d3411e805090071074029480180223d2212fc38904bd1ffe8e990a88aa30e242a8462184e618823fec7fd217e148c85747fd8a3e148485c45a386120eb21f2c17d02f606cc0bf85a323610d4e1f28352887b174c2e8843d08c51fee185818c8ff3067c1c047f39eba004473447ed83461c623efce5700223d2a376c6ed0c111f46295805280bb47341b8805c8f87083c0b844ff8d661ae427f93128f531f6410340e581ca03823c4ceb7033a3d423c3c1bf043e1f1a39cc25101c1140e0068499231d05c60c1817081c70ca407141f185ae07c2156c029055913b62818788815713b405541538b6e054a09fc2c1027d18ce2f08786853b0c4c14e45618ac218ca08fc681023d1b7e2f087a88c9b002c39c43a98b220ea231bc5df0c6d16ee16485ba8c6715a431942f98b420be2114c38d04510b3e37b86730bbe1ac4167863688ab115436643b1876205e211bc32922ad07c60f8823685df)) (q (ReplayFast.packedGroup 6 0x18fc30542498cfe09243d442e1a57e3fca110c38b266100ce00683290bc6088401984a7019e0b1c91f8047000d05a633e832f064609440b4861f0dc217742c9871d2619089616782250c6d0b5e26884cd0986178c24b81610266014a168c6770dfe0eca15ec6850563134c3df42af85f618ea156c5df0fdd0aae0bc92fd00910a7e0098e42852f390c14b80131fe10a5e14f82971e710a7e28885d103ce4b3c7f942978022390a13bc7d9040504ee1df87b70ae9011e2bb8047027509a6269846c8477163c11d425d833a0966146819484af16743b44255a046090e0098e5084670bc406d422b8e520fcc218422989a6059210cc0ef04d245ba10bc2d30af107762f1849d22b9038626d80e0835306a40ee42158f220772100c40f1005063e269800d09321f5c1ac40af831e02ba0f8c6850f7d079629584290775066e24987e10336093c18c8368831f123c1c482e706a102be0f28661031e02a420a80ae83cb06442eb846f091e124c1b683870d46014a0b2c16501c1078639890b883bf075c227833d0712090c23641db838212642b485912379075e2b4856f08d9013e0f48451009e02920eac48f0151073e0e7828b052242b20e7d003051a40920e0c49908d906c6239846d0cee0af20d4c5d708e1068627a87dc8323064426684c301ce10341b387e101521df20c8d2ef099a130c07387e101520eea0c7c66101520ee20c0c1a30bd905b600587a282c3178c33b85f70ad61b6a0afc05302ba057c2f0839882bf002c249835282bb124c119415b871606420a0c5bf0b8a12b4099c38706a2111c9774121a5b2122c10b411989ae131a08ac38b0bc21bb2084c38b069504062f1800b0559039e1ee86dc81a7163c2cb83b8819b00b41f640af8852014a047c02b03c22f12037c72904b60c3a035c2910199007e3dc808f06d900163d88615082e001400f836b031e06c48e684d906020dc4017806f096a114c05780e700d6034c0808bc90f163afc0088e128203105c180836b036201bc057818f005e1844951817881a7034c8e684b502f6091c5e490590576427a073c6930f0617ba066c5210e2102be302870a803f00140c7802f003e080420b836b06e200a4066878b1e3a102c76840ad840e0b0c101406f800a105c30a86530c9e01bc3af401f8402007a054c5370fa1007e20b8615003e0ee400283bd0456163c2a585670b7e00bc01481b1015a105c30a83b90456163c1b58005015201ac1d7875f0eda194c1868670803f08ac002841706d6063c180801f005e02b68728efb2026068c06140ab87f60a441469000803f01ac0ac85990911001600f841706020dac1158005015e02ac07385cd0159039e0ea848306e203340cf80ac819b1e2c77040ad8f6613dc30a8195032609e40d9865308a60c4405640ab8602105c08f80ab0fe102be20b836b065a001423c861506021ecc11584f70736114c0578652800b185420b830104560014035836b09ee4a4c056853107720f0c06640d39e7a004472340cd86d60dc419b836b247602be0d980ae815b014c1f8858f0771001620b836b045613dc30a8005015a198419f85ef07721d941ca40ad8bca001620b836b0c2a001406683b9089e02b42f7876502b1033620b836b045613dc30a853d0f4102b620b836b0602188a00fc417015a1ec430a836b077214c429e822b09ee014c229864f0ece194c054801f070e0e3422f85c70e3e0cb438d85dd03820b2c9468051044614b43c940ad8786105c05487b106d6473426c84c901a60c0405581590aee03241b591cd01aa0dc419b84ef0fbd026e0088e62803f02a420b809b062602b406680cf03020b1c1698133003e0dac0d4844f0e4e1d9402940d386d6473426c8506803f105c0c08615077214f41b5822b00a6114c08c86530c9e035438d801f02f502b614b8313062a105c22f86150f6211d4959830706d608ac05684b501561fc43f48387031a05ec11880d30fe61184896901281a7105c41040ab86d60cf4055409b8152026c20b861506d6034c330833d0fd1034e054809b082e4acc183836b06e211d430a80ab0fd2114c32981b3067202be0c981a3033e3b6a055c36b089e02aa056c4170c2a01ac94987e9015715bc1f840a98002063a04dc41708be185406680cf03020c1c09d87e70aee0ee2047c38f00a501be30a85f5045501ae20b872880af0f9c1c592a8809b091c0d04043a2fe18da019c2210ead00c60ae85650b81007e0268031009a007c05785d505ee1ef432181c90c561c7c38a81750e02077c02882af0bf601bc0478219055603c408082d5013610e435a804301ce045403580dd05c2179c07781ab09be00cc02b86f50abe205440d917d132a048444c8751139901ae069806b137a23ec4d380ad132501ae12e815d021202a40558f3511ca01ac5fe4109925224d448f888903b6057a073c2f70f7a072410c809b020203c432181df00a20abc2fd81750212034c0c685d50b26179c2ff81ab0e8600cc02b84df09e2157c39e8827233a450437a8897135e23e407389908213175431581df00a20abc0ba80dd05c2179c07781ab09be00cc02b84f10abe1cf44138829233a265437a88970ea2272a021c04d0e2a0bdc3de80af011e072410c809b0d6a190c21c85d503be014438f810105aa17ec07882ab00de007c3808043028206ac01984f1130a) (q (ReplayFast.packedGroup 6 0xef41e0853d030d0746014841d0402061c2e541398616055a051c1a50272028a0d6c0131c15068629f868122ed058634083d90ade14fc36d8401034216643c2413780121e8a062c00b07be040c03485e1018a0d52098c475064103b637184750cc903860ca817304f208248c640d58026385a02ec6fb259609c41014039807206b4170807b02d206cc026805d0492035407080ed0026394c21883fd07fe39343dd8e1681db4dac81240e1879e065a06ac24900ba013406a900f200610c418883ff20121eec79d40d58492401202ec04d00f606cc02e922f1fe20d9c7fc405d86524c2c130404d80f6094499980e10b3e4c2201cc05d04aa0174026824300720354173845b1fda3ffc7fd876f0e9e07d206ac0390486013402e82e1035a0d3c06a80ed069e04f408e902d036a40a208ec00d05ca12642e9923f044e0f0c96981c081ab06b4121804d00ba00e41a780d501db0ebc1d181b51f2e400c9b18ecd22660ed206ac243009a017401c834f06f606b400683cb0bc20b84026805d0072126428180f9247e0c141c883c3074a14240e084cf01aa057c0be81b30c22064a01cc243009a017417081ad03a2058401c83010bc6003408e84a7046e0d6422783990b7a03b425081370262011a01cc039060304f41cf8f9906023e8a15cc0131c5900e618f83c300720ea20b0c24300ba06b415c816107290ae60e881ad009a017415c8319200a0e7c7cd4319835a090c0e885e30cee052c24b83190df212d41c8823b0ad6067c35892a50dc649ca15cc23707c60e520e8c34f00bb013412181ad00ba403481c828d1ffa39440088f45032a06741cd405d809a0b8412181ad00ba07441b482b9074608ac1c342b9814e1b7c15c8431253e0d8a1b4c45b048601347ff874f1ff61dbc5d041d180ba090c02682e1035a07441b4869d07473e8c1cf900e86d3178c05386df094e48fc1e180390573394c819818326360f5c1f341d1835a090c02e845b011a013402082e11ffe1d3c721876f0772015c1b4405d848601340d6805d03a20ae41bdc3cf200a44f481442b985c2134c0ed91d704be1ee40b283f30b3e014c249826ba39609a20e8c1ad0486013402e80411fea3fb47ff8ffb09a634440ed876f25be09ac0118f951fee1d3415c405d821240b434c9004809b090c026805d03a20d4e12384ee85af091c3d441d185c23fc47ff87cd06223ce47fc81c3848e142a02ec04d035a0b5c04c805d203d019e0bf8a8080bb091c0be801503663cfc0fd91331da101361708243035a017481c809920561474026903700ce40e428e8a5703863e82033c6df14ae3e8202ec2e1048606b40e8805d06a60dec03381ad06a60dec12181c3848e05ec3b9818d06160c4c15481c286f71d743948749252101761a9837900b90d4e02681ac83a3090c0d6804d05ae0d4c0e883ed07450d4e02683470eba1ca400587490c224af20e8c1d10dbe0c361bd9026809b178c026406786a60fec28e830d14ae0dc47ce80671c590fee7298fa3075640ca02ec45b05c206b47ff874f1ff60fec7fb8a5708623e541f9805d06990fee36f8a571f290fb604c8e4b1f36409c1d5c18326c90e8e04c902885af02647fa404d8cf201343f7410982120b5a121c1ad05c209dc121805b1ffa408c80683a3206a4c2c143903687470ff42ca83a31e8a0f341cdd1331da90b9e09e8287075d090e13b82e71ffa40340cf82431ffa06b436f903104f639421c3c38707360eac109926687573e5c3e18e2c8737401c2e48280870f402c727902f0b1a3e7a1b1c353050e0d8a1a9ce4f205e00440c18f4326360d4a1b1ce4500ce401a172c00d09ca12643ca424398663e820d6c2e51fde0f4c12140498cf6012437b85df03121acc0d642e585c20e1c172824306c6004c00a8e1686c71eec19983aa85cb0e1c17082e506c60fea172c2e5070e090c17082490566400c1e3819f1a3a348438092a50462499419b9289074a4a540f9847708fa15f421a820b0b8218a21b1c2b304850b9612182b31fe1090e1c382e505c2090c1cd903905c214741d3836324510e6e180839a84870b8402d824286c306fc981433387fa0ccc1b0845d074d0b961c382e105ca40441f683fb8eb244c21f6c2e720450b961c382e105ca406402d869d20350fae2028430812b120c04a43e79e8e004472943d79dae0cfc7d143bb843a07fa1dccfff0cde0e9c5d583f30d9247320b4c4d502d109de341824704ee4a321dac0151e750ebe81080131c9d0e1e95f83868757004c72643a9a04a0e6e0098e52872b407c0098e4a871b143c95643879fea0d3c7f78d6905c10da60088f3886cf0ff461d4353a2663b4a1a7c29f1fe10cfe0048720867b067c021c53900850c8689a8358863f129c8e241db831e0ca426981db23ad0746342818f093245dc0e883b5099a153218cc4970696052c1a8858f0e8d04261c585e1092e042439483a906a10c461fe843082c3125c0a586db02c21f1209ed00300263912099c13302790b5e16b814a861b4d0c1b64301897a48a217dc33908ea09a217bc4d305a10bc634082b085cf016c17042e5a59e0b82167c0d90b8e0372151c6f70ce6178496f82a10e76019426b8189035a0a8c16742a18e5205e43a48754843f091415041ad843e01440d6817c809301240bc42ad82fe0e82024c67300921bdc2ef82ad03c6) (ReplayFast.packedGroup 6 0x42dc81f90b521660abc11982130da63eea057c1d705e2008426980750796096c19581630da603bc1b280ae82c71a6405040db89a60cac06d822902c64c4413440759ad2134c0f8807483af0bc426980210cee0ecc387846f093e4c340a6816280eb075c01084d306de1f04178839d00ea096c8eb830f02ee00e414783cb04bd0a3e84f909b016e42720bbc17702cd097e8eb83f300420c3c15a82f10042134c0b380ef01562f6406e41d7873a06c401084d3239a097c1f9830f03ae472c21441b189a600848e6836d0d5e108c2de84fd0a0a109c41240a1a0e6028478a419184f24142099c523227d04be0cb83a70366146a084c12f022101d60998021056e0e541c592df0322042403a846b06950426084819180420adc1ca814f0e51060e36482572399047613c82dc815f36f48858d651fb901ce1d191cc804300840578073004102be0c880af06da473420a8158804710348e84021857a008408e8005036240fc3e090b7051e134c1b682f700460dc485a90b11ab6060c736428f8042047400281b1207e00e4178840b217106c6010811d000a06c47a782f70479093e1478bd88433004472d421580223a6a0d8c699023a0014010801105e23a6a08ec219023a0004269832b0361047600084d305621ee468891d70bae105410a8541023a02a20d8c2b10f72475c127842d04d2167c64c81b0849f11ac8e687b90efd0666106819884330864178824f05a241247a4904506fe1dbc3ed42d185a21e8c9428ef285a30cac1bf87a3000e0e6c17d80ab0fb5093e178824f05a21a647ad42d1849e086417887a30d320b069428ebe849f086419582c1049e414c68891d705a2001a127c2c104320bc41bf864b049e3ffa160c21905820cac1bf87a3000e0bec80a80a11df90b0610c82f106fe1e8c34c82c085f734448eb82d186e20edc17d42c1849e4a1476b424f85161f6a122c39f1e5108f61438f848433008410c82f1047a41b481f8f4f0c9641ca11ec0210466134c1b691cd0f720dc43bf846d08ea0ce47b690dd0c964382119d2851ddd08666b3803905e2134c8e687b90efe11b423a802109a60db41b88219067243742f990e084333d8434c8f8682731dcc0bd87fb25d501ce03984d30b0204e2039c4d30f7234448eb813904be01cc35d859f03b61bbc06d42058c32177209cd1d71a22134c12f80730466076c10c813901dd07e618a85a282e308140fc820680430af4010411d8a0a08ca010c2f10041016602d8f5880430084122805905ee093c7a492cf1eba047411e828902e109ae1188dbc849f0bdc34c8f5b050e3e4a122c245002235a411ed1d707e634441ce8e791cd201cc11e424580221a6417b8e67050e3a9a11ecc19007100862f3802100b100c6160803083df07bc1cc4215863a475a0f2c2450479077e2da84ec836b150410a418f87ba07920abc44b0e51053e3ae81150d8a0c6c37d41078022395a02cc2bd00b102de291865480eb093c29787e280b30e7408384d3239a0fcc03a80390f923064353817f09a60b4405b8059222102de26987bf0bae1f041b68605016e071c2c081570eda45bc0ba8650816f134c14591cd07ea2f648b7407589a647341b6839d00e6063c05b826b0047134c16887b9239a01d401140b7873a134c1b691cd00e60fcc3dc877f085a09a40a781b101b602dc087827925c64a243ed9052831f0e74269836d239a01cc0da826a80e7134c12f81df031e08a42cf807284d7134c8e683f30d5e13f413543a38f7210b42da86ae836b134c16891cd07e60db41b887b9073a0cbc96f807500461dfc2168269029e06c423a80db097e02dc0878279036a4b3c9268f00836b0ce40da8f730fb6439a1ccc20d0b85041e269810720864b7c8e682d58b5a40ea083c4d3073a041c01c82d5239a0fcc1cc90c50be63d921ccc4d325be30646b4909e85ab475c1f982d51832431216ac4d323ae4b7c16a8d6921350b5626982b707e616040e384110466055c10c82b5892a09aa083c1070c560e7426991cd0f7210b40a785b50f820cbc11484bf0731041e68884d305a21ee48eb839d00ea041c8608581056a077c039c0730a5e10a215ad2cf2131041e1f984d3073a0cbc96f8023085a1dfc84d81b1269e12fc77940238796134c96f82b7065e4c1420881c70a5e05dc0eb805104d2008c114812f0ae20ad400781ab000e041c16a42b5804e0ad4088439987320e6e9428eae873310140dd81fb1dee18ec77a42ff8056136c99884270f72141417f823702cd0e5620992ee8727150c945830181820c021c3cfd7067e3c42098c13108c50dee27084c086ef0f1401c4369805608da060d1d501821b2a1b1d13306031b2c2b987d480df49f41c583290056053403785350b5e1b2c2b983008633381c70783191c19023e0a6808e86ab09e491043518e46122c395434f857600e2190c4bd1b2d0c7e284912886330cac23c419b86760ce4230819b08c50c2e54e837724a5066e2bd855509c610ec29441338d024b5c2f085eb0716184c0998497091e1d740cd86670d8a1ca2182c61325ad0c062f0835085cf0e2c95a42e58bc20e4c3264271865a15142bf8255a3aa0154365424b8cf64b5a121c2370fa9089e006837e817f00bc05f40e78afe117c20a80e702b2092a05fc32d017e001a101cf4d000a3d520fac0131ca90746014861703a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc1008699023d0246300907480e31ecc374828d20a20b42034c3e303b2178c24b915d00e201a477584e71ffd01a62f1849722ba01c4146905105be3b2a02fc05f00d601a4048861701460b940e880c481470ca491e925f002a02fc016823701d209e4141815d019902462f080d1001619341c8923d002a1c1400583df005202447ad81a5014608b40928f3881a304d400680d10e0a02fa068c64b037602a66a38eea812341f43258f5080d301ac048800d0152185c068802907be040c034853d15621122068c0a9001a0ca492580d11ea63b8c0d1838081a3196c0768607251e0f6c1e1857f1e7102a60548029046d02a600683292496047c146864b0c0e0652048c05f00d60ca41ad80a90c2e024406880e904f20a0c14580f902ba3ebc2e680d31f29057630b82111aca4a9c24287f7087a12dc34b91870de616a417840f99fea060483a80d38aae15fa068d0811dce068c94783db078615fc7fd40a980d603e409a40a3851a192c89c87051e4901b68ae84750db1017e035805f001a1c1405481a1023e0a34325819502da181a02fc06b06b603442f0806d026a00a41ef800b05ca034c0ae864d22ba0e440ea815f034a03cc2cb81b50146017a09ad23d031e03a689c85cd0329034603580d100520f7c07480f981a603e408f828d0c9644e4792411fa10a3d6c32d80ec81f3423c3258f5681a7002c38240d180d603447d78fb30b9a196c1ed80f91f2a166c7db40d1826a185c20086810a7e047c3f281610926034c09087850dae1d8c0684135826a44e40c7c28d0dd104d6773908f0346096207fc52122a901ae03581f4803b12f400e40f98e621892054c00d0a06126407c8391031e014c05484cf038101c62a086da80d7092409a800d00e2178407f81cb0e0a18b40f281e3002a3ce47ad82bd00d5079683b8ff51ea217cc83e41cb844e04d612481350132072c03841e39ff24224404908a83971784316925f0dfa4c3c374874b00d60a7a038c35b00e104d61ad80710796091c00b813502fa1dcc18481cb045e0a6c0ff41358796091c0a691e517ed01c6038800d0e0a045e0098c8e81db102431c407185c603b403840cd802638ba05fc0131c3101c635e80bf013201c483a90851f5e3fdc25e92a72102040410f8ee303560c5418d8117034604d44b68327251a091c4b9848b12c61b044bb4071817e0264038930f097a1ba430b80150026390c2328a9b0a1210842328509019a0cd47178e01078613ca066c4650a1a145c32d8f25197632dc3038ead254e11ec94781950c4a0f4413e85c080e341dc83e86170cb601c4048c02907be002c8998103077e02441fb40718c2e3fd47d681ab1dc2060408b80710cd607944b882cd026901c67fa8fad1dc2045c18a813512e207b432e866903c622344b583d9019a25840388f5081db03b4171c0bf01320b8c124909120f6185c7da82f707be0404034832521190bde84190890cb6185c7da8ffd1dd206ac08b81a305e2423410f8315026a25c40f6865d0cd2078c446896b07b203344b080711eb10bc652b928f070214241e183351eb10b8e05f809904923ff483d8fb50a420a4452b908d0bc6118c23a915522ba3ba205fc0bf04921bf437480ed81da004c72f40ed81320b8c2f1816d0cf2004c7308e5d1c0212f432d81a308c21b1c076862485c7004c7178e630fee3972168c0131c010af67ad874b1eb10ade15882b504a20fba15ac62104a20b8c1d042b183b60adc1a3800b0dbe0ac400c82b504563fac01a8f22856b00640ed82b1056e0e741738039056a00441a3800b07160dac1f986df074e14240c5806f1d7a0a3c7c842b7873e0e7400c81db05620ad400882b7078a00e4015823704f63f9215bc27b1f1d0ad6158839d00320cac1e2839f007238fc25f92851c210ac61cf82b100b6076c00c839d06560f1401c8699250a0ad479b91331d910ad600684bf23aa3afa158c0110561062e000832b054211e40c58189020a044408983f905f21c9a158c05b073e00641ce9285078a00e419586991c2612fc72042af9d620a3e0ce916283b74b3c0ed4269a25e053424f805684bf0a3411a41db80320e7419583c5073e00e40ed8fc3250a12fc77f41db80320e741e280390656016c0ed84bf0d32093e9428f00846b147461441f1897e00e20edc699073e3f1402d8fc283af3a0c0c28e3a800300041a340578a8e15b408540198042006472e81d703b6015c36f80111ea205341e5806f01ca09ac83e405783b6008400c81f11dc2397483a80111ea2015c3f6907684531e5c0bc41f183ae49f40edc021097200660ed81d703e2008493e81811866004411483cd007a006498d4229a4fa3b1c1b48eb683e3075c010832b259e067c6198fc1097e4a1477d41db83ae00840ed8e7f00420cac0cf8c331c7212fc00691d51c1608d471141db80420cac1e48e0b097e0e7c71c41d7873a06c616f803882ef05343cb4163804218d20a5c28d1851036e0ce8380815f120c7da40a18a3a476a03ac5bf24b60d0a010c2bd09a600842fc80af00ea028417040af89a6008421391cd06da1ee4211850502ee014a050c0f100ea134c057814b25be076c050903f216a42c473683ab1f75028607881db01b60084269913300ea0bc48e6807d0142093c0be40af80421f0417881d700ea134c1b7832b0362475c1f980af2172) (ReplayFast.packedGroup 6 0x5864938b2482b7079c2eb82d682af147c2c140ff81fe007c037806b20b6092403640ff80d601bc00f80ff1e9a06ec2d340ff80d601bc82e8fa901fe412c241825322be0cd207fc06b00de007c8998edd03224a32037c06f00d60682037c06b1f524174037904b0906419c06e86d91fe10376048801e80df01ac00f81a120ba3ea483391331dba02447f8829101fd007e035801f004203a202bc62100a1007e03781a900ae063c00f806f003203740088e2f22f2395a06ecf2522f23d2a057c5cf1ead015e02b818f00de007c05791971c3102be05780dc82430ec40f5869481bb00447a9805b07ca09447ac40af80320e741c585e125be1ca4173859702b60fcc01c8157085a0e9c30481410a121bdc0c5401f803e0754037818f00ae07e40e081cb005e0584183857f0a8a00bc1bf8055021a044413c80dd17b20c5a00fc18f03aa01bc02b81c10e0e007c0578e431c5e3dbc731401f805e117c2a2857f02c2105438380230c2e0c1c1f081df0aa60e3c00f81210ba61bb20eac06f031e015c0e080e703970344057c01101d90206012812e80df01bc0c7805701020e5c81f805b03b102060c78057072e06c4037c18f00ae0e5c037903f0102016c15990468103063c02b8397207e016c040904680df063c02b806f072e07440e582b3072e074402d9057015e49920e5cfab030a41320d7c02b029a0b2c8978229037e0412037d13300ae063c0d7806f0396016c3f683e504a23ba20e5c05b05fe420a0d7d133072e0e54015806f029a023c83584af0451063e03580e99cb21c5c03580570b5603a40b4c14d04a21ce416584ca81d301ac074906502d2016c82d4169865a1514382857f04aa003a074d133029a063c14c80e90742094421f87c681d301ac899814d01d205a20c7c14d01d206bc189818f04a2132c39c418f80d605a682d806d80b6419202bc06b00ae00840b4405780ae06a402b86990d4d015e0368057031e072c82081d5207e1dbc11a81d9809a411a0ead0411fda148420c876f18524ccc82341d1803241a20e5c699031d06e61b586490d0d06d60d18ede831f412483e80571ffe01b4035828b078a41cc0c7816d20a23baa036c06b20ba015c7f890671f5214840368781209501b6035903d1f52417402b8ff100da01ac833905b0b7211d434d90630bc606d40058359078647c2036c06b20ce015c7f881b500d640f47d4906720ba015c7f8869b20c6178c03641b58d7e030a06ec6210992090406e4161801e469a05fc5910a8d020611082fe80af06d404080570352006405f86a70a3a1f7c2dc8583037102fe00c86a704be1474115858303f23d6412884db02c1015e0408057017e41047d290490d3e40ea05fc057017e06d2057c0af20ad015e0da8081072a015c82090490a3a44cc8b8808e80af02040da839d072a00ac899814d011e0b2c21180e5046207dc13c8057225d06d6040806b207a01ac833828d20ba14742c18f4d074e202c0cb4081810206d20e0c2191e9d02fe34c80be8373120c79241b58d4e1a640d4c8011ca9053e39486610c66088412d814e834b00bc19680070cc247341b584c909b20d04317805283433d340acc0111cb102fe83e9059030a3eda040c0bf010241a47d5904d090601ac0e9905a8103056420c91cd06d6012e196802b029a012c0408533047505660358159031f419c83e90591f6e106431e40bf80d602fc82d903f20e60a340a682cb17b203920b4d06702b31a6481e40bf805601ac899818f034210641b580bf02b218bc0b441a1a07a1afc12c418fa266419c20c8661011d05a620c866106d60e2402941618e720374310831682bf163c2a385bd09b9040e032822481b3413c82c90570cb23fba035c06b261d01c6197816901764752022c32f24960114081807081a70c7c0ae406b81a60b6c035404ba3aa053489786cb00960b1c152800f05d202cc06c415d865e44bc3658135858e04b615f82a4823f0cbc1c94071805a0cbc2a0814d0b5e0c040d4406b80d601c2025c14d004a44bc36582c700960a94175807e80d701ac04c806b00be045c382812d026a047c022c32f0a8201143d74135825a1c140078103023d04b63f286e8817719f426a80bb0645047e3b782dd03e9040e016832f0a820c043d7849108da11c409485d705b1011612a812d036a0114262820081f3117c03e80e881e7086c3cf40ed85be3ce2074c02f0afe15142d7406ba61e01ac069801306663972069c05f037101ae035805f24be06e40698013048e092473284bd24f6398c3e592991c5d034e0098e5501a30b7c721406b80e2045c048806a819b05346a18bf680d701ac08b40c586ea1eb2035c05f065a475403580090026395c72e84b11c5d01ae0a6802f0026395411481b3032e09e4146912f0a8a399a02fd30f00d6017c04c81f4817f49f40a940918172091c0a68bf70596479202fc05f00d6024408b83fd017e00e40b480131cca306402d8e66817f0ff46af800d002638bc05f8e63227209e4146912f0a86399a05fd1cb0db5028e194802b048616fc1c2808e8123017c038406b80d6017c038805b06ce06cc009807b1cc901c60098e5a80d7017c92f86e900260c4472d405f80be4c3a034c25117ed017e035805f00d21c1c00986991ccd01a602f85e300d601a4038810103ba4574326847509460dc404884630a12)) (q (ReplayFast.packedGroup 6 0x4d672380132021012e86c80131d0d001e001806f000e012c046874f0082109401c80d981b21dbc02680d903062eac1e290710e9641b206cc3c520e5012e38285f9001a12d47f78bc920b1001e001806f0082012c012913300123fbc0558705000e1d4c046886a809703643dd806f0006012c0358ff120963b74290800d0e0a44fc82d40d980de000c025876f01721d3c06c850b007208c407a80fd021b0c846de904681fb36f481e40f582ce416a06cc06b20c230a483240b9800601bc382800d009e0364829404ba0ce3ffc82c806b001a142c38290731b2e12f41289090800701bc05c8002803b013c3824003803a01bc015823700060cfc025808f01ea42bc84b83c91de103d600c9107017f0974787408f83a24102025c04b00070074092806f0056053409a800303924a6c0e38267013a027c2b083610e6a203c07a400380de04d40a6808f017e043400180fd0e6904360868164811f00740478125a426428a059c1e721f1023e037802b065a12fc0a68191003a1c1402782cb049a027c0df8051024e042c13c82c90d6e023c1d080fb02fe048c05940cd83024a92059c07b263644f478c408f97b2033203dc06b20b9018e77b83c921710076037802b046e0074212833f014e0acc0a681350452012c284849f036609a42a382790b7e023c1f9806300f60e9c859863b216d01ee1d390b880c7109403181db00f201ec614825d070d01ee12e8f1280f34a1478a406380c610c4836863b20e1018e1d390728007000c09a401d803a053409a80790e71007603d806f003a018c7d881c903f2099c1b0814d026a093494d873500a2158416280f480c701bc00e84bf065a0494004802b046e01ec0a68135049a1cd42848279054a0b0c1628a9d00c611d41e180b3215630a485640b38676427c1889094803b01ec0a98fb1026a0434066807b003a40f49428eec803b08c400e407b826a057c0594003897e176c0928009029a0b2c03d82510f761cd407d878705da0b0c37b800282bf14240a691510e7102ce09a806f016612fc196815f029a2fdc8fb87348167054c09a810d00de033405980bf02cb151c2df808e81670534284802b0e0a2f6413c80b282a70724067c14d013d000e0678567000502fe1c280be825b0824140410d8b22054a04fc02b013e01fc352817881fb09e407e409d875a01fc04e822881fb057c5ec8bf681f701ec1d082cb037e0632059c10b0166454421340dd8a9e4282063c52305221d2c60c819707e618c40d9836b185e14940bc40ada50a3c72048d0b3216e42e43a58291175502061438e3c80df4afc0378425003e422c040815b0122062a040c06f084a007c84586992089012e20c836b0bf20694025406f82ca0204124806f20ba43e47e480c7214501be0ef81650102092403786bd025a00e436881cf015a03747e98ced19d2365c07d80fd18321fd42dc85630b1610cc1bd40dd8492037403b81bd1dda44cc6a640dd850a42b2056d0f3037a4282037d06700de40f4135850a8103077c0b2808120ba43e487b8fc9018e428c08680390da20a4461481c321e90206040850b048e05940ef80ad007202042858231033244b47dc40ad8102142c12380dc8103077c0b281ed010202b401c86d105220d5c148807702aa0a448bc820718523c2489990d2840f3c2c89990d682ab43b461490f0815b024410840818422077c0b281ed21e63f4c04886d114ae43f433c82472462081c056820904f20aa401b815501023c32108c1df02ca08440cc8fcd1fa23ee412f8fc6833308440ef816503da037401c86d100ee118c24181990443424c8998eec842305940f68fd3073e42b20f6d06700de142c1188dbd048e40f20b2c1df03da04b40b2803924be1eec124821104423f5406f8fde84430664909421184923f841cf90be8403146460c41ed83be04b40b281ed00720804181824904221a647dd42118332153a100c249060642e41cf8fdc83db1eec035416583be04b4100803924be05940f68211002638e2108c50b048e004c1cf8e6e83db079c06f81ec82cb441c148896502c908060ef812d0422070c0ef812d0401086e894911284230804285803904620c0c89690b7101242e2100c20100720c8436a845684030b8410080131d31080625e8bc90401059e839880920e104d60a6802b026a44ba0b2d1071faa031c857412d82d2043604880dd829a00ac0ef80dd02ce44bc0b2810d025604b2100c0131d3507e695681c900560eb40f492c082ef4ab40e4802b226605da0fad0cb073e3f9a0f6c0131d3907ae9428ed083cf004c74f41e5848e05ec0be8773031a071418982650f9d077e382804f03be4afc03741e3873e0aec7cd41df8e0a013c95f806a80df01bc83040c7851a051a027c02d083e072402780c683bb38d413d8fca803b075400e81d9802639e20eac0131ced013e041804f02f104d609a810c8127044c049810c8397351c7604191805a16dc20e926e82cf057c2a385b502cd05960a6802b225e1e6c08640dd8b6616f426e8164803f03743158099003d03fe02d907a81bb18ac06e8277003d03760c880dd01fe007c0e5815b03aa092483d41d5a0d241f405b8ff481bb03740e54191839606441ce80ff01ba0dda0c8c1910397007c123929125d60afc3ad81fe8383091c09c9290832303fc00f8091031f056c839818b8072) (q (ReplayFast.packedGroup 6 0x18a037d22114ed019e016804b00de019c0fb839f03e609e47ed8209061501be03392851e25019e53b835503ed018e8948456809701ac3dd8003005a012a02fc1c904ce071c0db4057a25a00e2025c013052500b6016804b0249013e093811080971c14027802d00f6015c19686d30096000c0c0832d0da60aec02f870700f20c3202fd20502fe05e40b981b3041e351c78c405780961c14001800f04e2078a025c0030e0a003403181e2805b019c0258705000600b402b92851dda39ac0048fb9033e017c38387fe80bf09ec85240578e0a015c004805f04c60a0202fc707073e077202ac0550221015e35f805700f20bf4145819080af017c17e8c3305163e62016c04b000600b40468705001201dc40380570e0e01ba02bc0131c62120c02b408d805a019c00992851c0501de0098e6880af10ac738402d85be019c025802d0006015c382800904e2391480080c51f2d015e04692851d9900b60338705005a0024001839f04e20ae2016c0030096019c03b80570502082430b867b005a02842a2809102760d84032878e81431844156816e8123185c2a2857f0f6e0fc411c8129056a032a02bc28700ae01da046c545035d020e165810480af1c14027805700f2393c80b84691da501e601686170a8a117c2bf80cf0f6e01f498083f080af0a041048617065a19d42ee80790c2205bc0bf817902f607140df823103ee09e497082170e821aa402b80ca80f300b430b854508be033c09d814480ef0e7c2e6816f02fe05e40d980f90395019e382804f000601ac81e85a5005a151422f832d0e0a013c830801f0da640f4067807d023a044a025c705009e003402583d300ce1c14027800d0096000c3d991330e0a003415d807721520d747dc407780de01dc24282130fee02c477a4077802638c2037c0131ce9019e382804f001a012c0018705001a018c09e87b3073e0a1c7cf4063a2661c14006805f81f2033a025c05f01d24182020c7090a15001e12b81510ed5000e0378003000e010419f84250096018c01c80670492060c04680ad0522020c9428f17018e3c6a033c039011a01340c1806700ee006485d80c7217901de05f90ae80cf441c00c90be80c7000c003804b00720234020842520fa023c83b90690492060c063907a80970104037833f000e000c382802d083217e4006836b037219241b080a501ee035c066404180f2000c003804b007201bc02081c300ce010407e829100ee018a041cc091e1d019e02080fd00ce3c72020c08d0082020c05486d301420242054d2ad02fe142c118931b225a3bc2041c04101061b4c048808d01430a4443586990ff9024616f90be810702cc03b90eb1e0a1b4489f407780ee3c3c06f8f1680f3000c003804b007201ec2858231048e41f414881f72081012e003800300de1c14027807b065a1b4c05981eb0522012c031cc091e09012e94281ac800f000c037804b067e020c01c80a9000e05841e28078800f001c05480030096020c046806f067e00e40208063009a1484212818301220ac40508ef3018e3bd2048c1830d320242031c33100c601340ed80788153012c041800300720f14001804b084a020c0c780390e9e023402080d88107012c037833f000e0cc4001802d0832056c2fc836b037219241b080a501ee020c06b81b309de02a43b781968097012c0e1804b000602e4003806f02be03d401c80fd02a903d6003806f0006012c0af80b9007203d43689159246643f207ac0f501fb059c36940f5849204d2025c00301720234003806f0096142c0208039046203d407e86d1039e21ac3698165031648e477640fd81ea02e4001804b00724ab40bf8041011a01bc07e87bb0a420434369829110d50436100880926363c4a07ec0b90006012c01c850b04620c0c89690b881eb012c285823101ea03f483340f58172000c025850b046200e409887bb0072043407a4131a0e6365c3dd86e68097000c05c808d000e01bc020804b02621b4401c81cf10d60594369818b05be3bb20c5c25d23b642820b2d0f323b61b4c7864131809602e40018041011a01bc09880390a420a4443586d302ca01dc1818f1082cb0c4434c82328263001c05c8003007204c419982df217104c618191088097000c02540b9800e000c03787050012013c098815f02ca062c2908249052202e49428f0918523c2a0c5c18b03234a14767418ba50a004c6ff41658e0a0024124816500ce3c320b2c0131d52091c25e87cb24f63a9a0afc06b1fe2419c2909159048e1f2c83141318e0a013c00192bf009502e614888091812004c708404b80d616aa003c00300de001c025833f02b600e405c8131049e0f1403b8ef882631b7c0f240b98006001c025815b06ee001c0258003031d012e003800300de012c05c803903860924098816502be433c86980b721ad057e0b386d302bd059e2ed82d682cb436487086d521d104c6124800d226604c40aac52104920a440af815502ca3024785416580ee02dc784415f8492057c03b880906223c7a0afc291101230247894131826a43cc3728379026104d609a851f0642086a09acf1500cf019c98d40b98006012c00382490e9e02e40e18039049201ac8309065016e416a05cd09114ee419a025c0070492000c037832d0e0a00b452d800d009e012c05c81350a420a446048efd18523bfa003d2bf000d) (ReplayFast.packedGroup 6 0x403c8048f970e621d2c00686d30e1a02ac3d58ecc808b00740008021050e01ac830906720ca01063a5828d0e621c32001c0030082011485a800120de0cbc1cf82bb1fb200e4369811e808b41bc85a81bd2215010600087e5003a00840208047219a067c06180452015011e000839f0fca0cbc0de8fe90da64a14790404180d6418a01fc06b20b5000e0238041000600fc000802101b90106001803f000200840268041073e00e424d8fc6809b00041a7801309360e7c71b4047800600fc0008021207e416c035823f2616144c82682df139e00e402f8586807f1f940004003807e0e34001403f800600742858231207e00f66de9072806b01140004031800219dc19785e30409000e95f8002805b0e7c0de8fc480070004010806b20c2419c81e9065003e046c284814a800300b4000804d09b601a2000c035006200040018067005a000c1cb803d00324b3c84b403da15e0e7c9428fd5067e3c3a01ac031000600b41cb8277011d00c695f80030e0200b41cb8425000200c402d9089003e0cfc77481a3000200b42129089003e0cfc0018701072e00c4001802d072e0f140468038806341c4826906d1aaa007c053833f036a3b7c25983d50f56120423b8337007e189c2208031027e12ec28b8464800300d41e9802d084a011c0008053006a067c0169133254a01bc70583cd249a00f46a383f3011206cc99d406f800609ec02d910c80a7011c001802d084a00d41cb8e91000209ec87f4047800600d4899804704ee00b4001839704660f1403f8038808f44cc016803500a60adc0234053805a00d400d805280bb14d4082810880a700b489982b1008f000c01683970656011c00691d50361011e1cf92851d89000689983950dbe0d841c58729022a1784362860d04ea00040ba807d01c900d6037802d072a10940018397065644cc0d5805d024200d412485850de21544822903f1db2410c02982b5003e196c0d183cd00f6129411b800d23aa2b3418a8046806b000c016839700de09dc01a405d805a0e5421280030dbe0d8496f8115003e13e482286830492087c02e406f800600b41cb806f036101ee00683450fa60324132844c80df000c0168397084a00ac11b801f20da016c0b49088808f011c0644001872a05e43b8817d25be00046154067833e0382016c00304ee00b201ac06f207d00b6016838d00cd00b60338035005a1eec83480ff0005019e01a807b07a600d403d802d0006028c03380a1013a027c1439102814742ec85190af07fa493477891332512425a033c03500f600b40018067014343ac02d90f680cf0274033809f8006016c88782db21c5019e34480030e02440488290db033e0aec1cf817300723f54105806721fe196c1b9842b0c4a17c437583e880cf4a140338f0e813b067c04e83db00710276899807f833e0232027c3f32396024a021d283263500d601a802d0006010c956817f009e481481e404f809e072404e805b00fe4ab40bf81c92266027c98d8ef4813f184c33d876125ae0e0a04ec61300de19ec3b083830cae0c1416a407f8f76016c1af909c80df016c823404f871a40fa021c035005a000c06e8043009e42a402d90ab00de00e428a8149044101be03792972125013e001804f060600e2027c04f00fe426c94b90c6809f016c0274043806a00b406e804300720c0c0a48eed2266490c8494043806a012c001802d01ba010c853805b2156067c0379093078e0cf494790a4808700d40258003005a010a027c02b046e004c0b48e7680870374027807f2136016c938819f2192010c860407f80fe110c1b3407f80b60b6c84e404f81ba44cc77291290a12028a025c06b207900d601680350361010615d905a806b01040168003006a1eec956817f0392099c015814d00fe07a4082804b009e01b42228082809f416c2228fc68097053439a8152806b01040168003013a00d4025809f0152029404f819f0142013c284913122c64352050c19f014102a60159133046e1afc050c26302e5027e0159061003e08dc82583c7074a1424050804f8de200ac1b0806500a20414027404ba0b60a1c8774035806a027c037804b014b02940cf839f078e4a149528231074a07dc284827901524a3c7e692531e1102a678392531f950296868827b1cf5012e378836100ca01443a0804a813f00ac830801f046e412c1e3809f0143417c323928e813f1bc41b080650dee177c02882230d6500d6078870120b636cc6d8819f006a433c9428f0302e60e7c0cd82090e663f1a01ac02b226608dc78180351f8d02760168041005602740508003013e029402d929721f5028682d90ef039a0e7c86782371f8d0276050800300c719d4015814d049a0b2c04e81bf031a018c082805102f61ef40858741059a0a7427f40a18006010433a809f0142000a052c05b21ad02861b0802b029a0f2c03c824d00c6041402891d50f7a042c16985d90e49027e89986bf011b4a8c067408380b63f4203cc361005605341e5824d020a014408581270256003a025c12d024501060168003009601dc020803880ef05340e4805f013d01be015823702d1019e1b0814d0796041439a4063829a020c897404b805a000c02581b100c6053407d406386c2019408283610de20194028802b02d2049c2ac404b805a06c40258063046213ba031c06703ee09e4037912f0a12)))) (q (q (ReplayFast.packedGroup 6 0x2e010832b0016003c00e802b08f2177c01682b1078a019437b85530072012439d8027097e0aac2c4810303120174255402d86563db40c2802c8057008419582b7005600b615d81f11e590076303801d05620adc0278172801f0cac11e83c50072003c25f828925a1003e01685cf07923aea005c00f261600d4005927d068e00e43848030806b00f415b801da50a3ad2007c00f001649f41a38039078a38847c287c31f05003e00782b1056e19ec1828036801f3e141478eb480130034010800f1ea200243838f89033e3584711400980423d447c5801d0f4600241cf8f2e803b00847a8878922c5003e002800d001e3d5400e80350e0e3d4c07683e506fe47dc0214035815e3d2a00ec0e701d9003e006801d000a00d433a8707001e1e8c0048245030a3854799837d1e61003e0028031046207cc104803b001e00fc713853b0a4e3e3201fc2df007d003e002861706fe15142bf802f001e04ec311809106a20db201fcf41034e3aaa01dd2851d6100d601a87a300120a241404035850e4a1475d402d855e3dca00ec005005a1ecc073803104624a540fb828b1e85003601080350076007400c800c803b00d401d801d0022395c9678e5a803b00d401d8045003a00fc008832b009a0adc15d8e7d0072061425f8e36807f0044344832b007e11e418c8e8307923a5201fc2b7250a382200ec03f00220cac00e83c5007212fc020403f802200fa022c045008e012c008804d86560aec01c84bf00a606140268e3680a70e7c719404b8022012a027c06504120122025c04b250a3824026c33d0561012e7028e7d080a4932023c0450022007400dc01b05610116315807300620adc25a80d7046207dc13c828b007201140138c35022501160088e7d1d260d24704403b8076058c01d800500421fe43554043805e15fc2a28055008500ee01d80470e0e0112023c005006208c4022879d0b62007c0fb827905160a5c3968042808b026c2e781068087185c2a2857f005e1cdc088403b802200ea020c081030a0a1c742403b800a00ec3d180090ff2075a01dc03b0e0e00fe14392851c1d00ee0028617006208c494a803b0cea44b401f85450afe00bc09d86230e460bcc1b6403f8ff2393201dcea101b6383a01ac035007600fc0088e5b26160cac02d82611cc900fe0088613007e0ac412582b6807f4c2c00e403b8076004473091971cb500ee008803b0ff23a5415882a3056d00f628782a0807700dc15b801c806f008436f85e125be1ca40a0873e806b039c002802d006208c43d9816d006a00440684035802207dc1458e4f051e37fa018c13902f900b6002814e805738847b68f81012a3e0a00ec2871d2d00360088e90800f004474440038002000c0388003000202ec382400380060004010800d003a001c855401d801a0754001800780b6001a006c003073a001c00681b1003a0004010832f2516150c89780c104f2051c041401d80020084036400d801a000c1ce81b100ee001a006c003073a001c0068039057601aa006c0012516357c00e849700f2018a003c00700020084006802b214a39ac000802104f640f2015c00d005a00ac95681c9075a07a4001839d03f200e400381d90a460a440ca819d101a45c489b402d80060e74003802d007200d40ec402d8006001c00080d31dc900ae016806a801b000c00380010042003481e802b0392067c0ca8279039e357c0a6934502a500ae01090a7004242ac85680b7200600ac1b08037079609340ae80510a1200c201bc0cf100a3bb2006c00d255a05fc902802d800e000c1ce90491caa49d481d913302ee3b640998038801b000c1ce8007001a00b401c80358a4644a47724031825600ec2ac402d80020574284836107960934028814d005601ac0038003074e44a41f98bc5025e06cc13c81fb0ab204ac779400d83b2001e001800d073a00dc001839d000e06c2006c003073a06c4000800d004200b401881bd007d00b6000800d005a00c6197803c805b003401681bd006900b600681bd001a000c1ce803103ea0b6c016403f873e3f4a003c0070002003401f828d18d2003201fc32f006a00f6369807e806b07bc968400d80060e740008021065e003401a80378a1608c40fc8056806b01ac830905f003e1fb43698edc801b000c1ce80010042003401a850b0462015c00080210006003401a850b0392352c1b0802b029a013c043403580d6418483290670082418a012c01f20c10036001839d00020cbc33b85df0bba1864285823100ae001e001839d00020cbc33b85df0bba18640e48d4b0a160d840158d5f019e05349a280930b760ba40288001065e1b4c0128677029a057409585590c060b0c33640038006003401b92ad02fe00d40038001006e000c2858231001a0b7c0fb803904f2150c89740378002000c0068021007e0a1c000832f033e474c7dd86d300863bba00ec32f1ada4a2c2a1814d023e133c26280c106c605aa003c003001a001c28592ad046205fc00e8035a40a40fa00ed2950079001e001800d0002008401f801d216e42cc85c874b03c21c3413c86cf0a120cbc0cf829123a60b847dd802b000e0444369809703562bea00ec001041e0cbc1cf81bd006e3f743698f14801b00043f2800100420074022804b0e0a0cbc0cf91d3006a0034061804721590036006900c808f067c06181d8801b) (ReplayFast.packedGroup 5 0x390c7658fff1ff6022c3a5848111cd0096592905924f6423a00cc02b002601ac003801920ba4184012905b250e0fac8334025802601ac11380248057004c003801900d641747f89061004a06ec0199063164a419c015815720b500ae341806b0056185c96b905e805701ac832819704f20a4483386830c2e05c2014c099000d009e9488247001e096c97582bf05de09bc0ff4021848e071c1e593050042014200cc007001e053c00c40098fa60022010c2950775005e3949291002e19143ae401d971607fa00dc249000d006600b803680270d4c003400f8382001e0078117000d003e00380210032003c003801b00260d7c70e401b8032003c013801d000e00ac009930b1c4e0ff493e924d1bf900660078027003a001c00d80190052004c715828d04ba37f40a381371c2900a6383857f0786004c70e89cf1c49006e00780070032009c007801d000e00a400d802a8053009c007801d000e0d6c31580290057004c715825d24fa37f2014c02f0cea151422f857f0c2e1edc21783c30b3a1c8c3978060804f001c0098015050e38a200ec01d000e008600780131c350076003800f0576035200dd30b20f100660098e20801f0054003400b82fa0b3c31080ef0b6a13ec3cc4007801606a434c8006801b1a7472d4007800e1a9c005c00b0e06002c003800d0d323dfa006c00700161a640088e8e801700340058007001e3da47b080210d3a3d8a007c0211ec60e6c0b68f5d026e3c9c241802103a63d8a005c00d0042198c006800f0016004434e8e6c80170014008819f0015003e003800d002239e2006c699001a001c19582df073e3d1c79b84bf05810036003800d0d32004400782b70429003600380190d32001400640198032192c00d4019837a0b7c00c401b80421ab40c28011250a390409b8e1280330e7c0088e871c82089c729400f80363a6a006c0111d49001e95f80070351002e1c08e728013104432f4007800e00240d0400780160024003800d1eea003c02d819f1efa0cf47b581730412083431b84a71e55003e7bc827b1c3d00360048007050e3dea003c00b0012001c02d819f254a00441288e8c801700240058f4d065a0a1c7bd87071ef24a1475987b5005204047bb8f6b1c3e025452d8f2a801700240ac800900160aec0088e4908be15fc0cf841b02e630cc1048e35001a061c54e850103f900369428e06801700443fc8e8a801300840068009001600647c0400b80163d3c00782b300b1003e7a783c51e7249f4756800f261601643038f5505461c647a9400f9e9e0cac00785e1006e050c02c400f9ea63ab41958059079a1fb42a88f5501c64bb40a180750231)) (q (ReplayFast.packedGroup 4 0x3c00980070016041c10c8247038e1dcc079801100421fac932400b88b6003c00381c7048e05f43b9800b03660b3c0758051043a0072002c0150026003c00281a08013004c006827f0026003400c8f4f001e3d4400f8f5b0a3a001c00b8247038e021400480f31e4a295c7ab401f8026016200cc00d001e004c3158117040500360068013002a0682006c0130c6a001c009800d001d0026976824706f202140bd834d031a0e2413682730011003613b800c8023091c042929102f606cc0c6826d003900360028011001a399a007c01300d600647a68f511eaa0cac00f800f1e96008c7a78025097e0f24756402580260092011c01300d63d3401180131e72004c003929104ee06cc5928f5a801f004c00c8f55003e01ac7a686df001d00961e28f388033004c03581a1002616c4009800700320094195801f097e091c94881c103660c2497583cb062e0afc17781ff016a043c2848583036a064a012c019004700bc1958027000d00660098635002600640038247252209dc167874f0c420c2418b915124b1006600c8013000e091c00581372522003c13b817b0f9606cc97582cf0046060c36682bf05ea07fc92c80bd096a009483b8ff520f63b8472e907d01161d2c14888d6804b00ac01285b08057415c8488ffd0c824232012c0251fde) (q (ReplayFast.packedGroup 2 0x160098007000a002c04c8f508017001400980290c6900160038249002600147a5800b1e72004c0038277048e3d6c3d486410cf23d5a005c013000a001c22d800f1e963d640e382470ee603cc7ab84811536004c0028f4b08b6003c0e38007048e1dcc0798f57250e3d6c3158203054e3d3a002c45b000a) (ReplayFast.packedGroup 0 0x809900060012000c001000b0014014801b0011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35526 : (runProg 6 (evenMask 217) (s35526,get4 s35526 0) p35526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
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
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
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
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h73 h75 h82 h83 h85 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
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
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s35526 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3760,Z7434,(R u65 Z20 65)⟩,⟨(R Z1302 u81 81),Z5239,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z1991,Z5830,Z1991,Z1991⟩,⟨Z2671,(R (R Z6717 u68 68) u82 82),Z2671,Z2671⟩⟩,⟨⟨(R Z348 u67 67),Z4732,(R Z7554 u82 82),(R Z348 u67 67)⟩,⟨Z1476,Z5411,Z1476,Z1476⟩,⟨Z2144,(R Z6028 u68 68),Z2144,Z2144⟩,⟨(R u113 Z2936 113),(R Z6842 u68 68),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z648,Z4927,Z7799,Z648⟩,⟨(R u32 Z1631 32),Z5537,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2281 112),Z6222,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3105,Z7000,Z3105,Z3105⟩⟩,⟨⟨Z1002,Z5116,Z1002,Z1002⟩,⟨Z1840,Z5708,Z1840,Z1840⟩,⟨(R u48 Z2405 48),Z6498,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7145,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z160,Z3873,Z7458,Z160⟩,⟨Z1343,Z5264,Z1343,Z1343⟩,⟨Z2020,Z5857,Z2020,Z2020⟩,⟨(R u54 Z2754 54),(R Z6740 u68 68),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z403,Z4771,Z7697,Z403⟩,⟨Z1511,Z5440,Z1511,Z1511⟩,⟨Z2178,Z6076,Z2178,Z2178⟩,⟨Z2984,(R Z6878 u68 68),Z2984,Z2984⟩⟩,⟨⟨Z695,Z5001,Z695,Z695⟩,⟨(R u96 Z1655 96),Z5584,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2314,Z6315,Z2314,Z2314⟩,⟨Z3151,Z7035,Z3151,Z3151⟩⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5143,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z5741,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2437 112),Z6546,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3434,Z7200,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z275,Z4124,(R Z7515 u82 82),Z275⟩,⟨(R u83 (R u75 Z1394 75) 83),Z5305,(R u83 (R u75 Z1394 75) 83),(R u83 (R u75 Z1394 75) 83)⟩,⟨(R u48 Z2047 48),Z5887,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2821,(R Z6763 u68 68),Z2821,Z2821⟩⟩,⟨⟨Z503,Z4808,Z7719,Z503⟩,⟨(R u32 Z1535 32),Z5469,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2214 u11 11),Z6128,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3006,Z6902,Z3006,Z3006⟩⟩,⟨⟨Z739,Z5060,Z739,Z739⟩,⟨Z1751,Z5618,Z1751,Z1751⟩,⟨Z2339,(R Z6360 u82 82),Z2339,Z2339⟩,⟨Z3191,Z7076,Z3191,Z3191⟩⟩,⟨⟨(R u83 Z1181 83),Z5179,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z1923,Z5765,Z1923,Z1923⟩,⟨(R u112 Z2479 112),Z6592,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3536,Z7250,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z297,Z4460,(R Z7535 u82 82),Z297⟩,⟨(R u32 Z1431 32),Z5369,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z5974 u68 68) u82 82),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u54 Z2852 54),(R (R Z6802 u68 68) u82 82),(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4874,Z7747,(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1579 32),Z5493,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2243 48),Z6190,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3051 u115 115),(R Z6952 u82 82),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5088,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u3 Z1774 3),Z5652,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2362 48),(R Z6379 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3248,Z7120,Z3248,Z3248⟩⟩,⟨⟨(R u96 Z1235 96),Z5217,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1959,Z5798,Z1959,Z1959⟩,⟨(R u113 Z2551 113),Z6652,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3619,Z7277,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3764,Z7440,(R u65 Z66 65)⟩,⟨Z1307,Z5244,Z1307,Z1307⟩,⟨Z1996,Z5834,Z1996,Z1996⟩,⟨(R Z2675 u115 115),(R Z6723 u68 68),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z353,Z4749,(R Z7562 u82 82),Z353⟩,⟨Z1482,Z5415,Z1482,Z1482⟩,⟨Z2158,Z6036,Z2158,Z2158⟩,⟨Z2946,(R Z6848 u68 68),Z2946,Z2946⟩⟩,⟨⟨Z659,Z4934,Z7814,Z659⟩,⟨(R u96 Z1643 96),Z5543,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2295,Z6230,Z2295,Z2295⟩,⟨Z3121,Z7005,Z3121,Z3121⟩⟩,⟨⟨(R u83 Z1022 83),Z5122,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1846,Z5720,Z1846,Z1846⟩,⟨(R u48 Z2409 48),Z6508,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3335,Z7152,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3877,Z7471,(R u65 Z227 65)⟩,⟨Z1356,Z5272,Z1356,Z1356⟩,⟨Z2025,Z5862,Z2025,Z2025⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R Z6745 u68 68),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z471,Z4779,Z7702,Z471⟩,⟨(R Z1516 u85 85),Z5453,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2183,Z6092,Z2183,Z2183⟩,⟨Z2989,(R Z6883 u68 68),Z2989,Z2989⟩⟩,⟨⟨Z704,Z5010,Z704,Z704⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5595,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2319,Z6322,Z2319,Z2319⟩,⟨Z3155,Z7043,Z3155,Z3155⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5147,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1899,Z5745,Z1899,Z1899⟩,⟨(R u48 Z2461 48),Z6560,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3451,(R Z7206 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z283,Z4172,(R Z7521 u82 82),Z283⟩,⟨(R u83 Z1401 83),Z5309,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R u112 Z2061 112),Z5930,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2828,(R Z6784 u68 68),Z2828,Z2828⟩⟩,⟨⟨(R Z507 u73 73),Z4831,Z7728,(R Z507 u73 73)⟩,⟨(R u96 Z1549 96),Z5475,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u75 Z2224 75),Z6142,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z6916,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z748,Z5064,Z748,Z748⟩,⟨Z1755,Z5625,Z1755,Z1755⟩,⟨Z2343,(R Z6364 u82 82),Z2343,Z2343⟩,⟨Z3211,(R Z7084 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u83 Z1193 83),Z5186,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z1931,Z5779,Z1931,Z1931⟩,⟨(R u112 Z2483 112),Z6604,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3572,Z7258,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4528,(R Z7539 u82 82),(R u3 Z305 3)⟩,⟨(R u96 Z1445 96),Z5374,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2115,(R Z5992 u68 68),Z2115,Z2115⟩,⟨(R Z2887 u118 118),(R Z6829 u68 68),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z591,Z4900,Z7765,Z591⟩,⟨(R u96 Z1599 96),Z5499,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2253 48),Z6197,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3056,(R Z6957 u82 82),Z3056,Z3056⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5093,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1812 u115 115),Z5671,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2376 112),(R Z6387 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3258,Z7127,Z3258,Z3258⟩⟩,⟨⟨(R u96 Z1244 96),Z5221,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1972,Z5805,Z1972,Z1972⟩,⟨Z2645,Z6670,Z2645,Z2645⟩,⟨Z3660,Z7291,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3832,Z7444,(R u3 (R u1 Z89 1) 3)⟩,⟨Z1317,Z5256,Z1317,Z1317⟩,⟨Z2009,Z5845,Z2009,Z2009⟩,⟨(R Z2679 u115 115),(R Z6729 u68 68),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z359,Z4758,(R Z7566 u82 82),Z359⟩,⟨(R u21 Z1486 21),Z5422,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2166,(R Z6046 u82 82),Z2166,Z2166⟩,⟨Z2965,(R Z6856 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R Z669 u73 73),Z4957,Z7841,(R Z669 u73 73)⟩,⟨(R u96 Z1647 96),Z5557,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2304,(R Z6295 u82 82),Z2304,Z2304⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7012,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5135,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1856,Z5728,Z1856,Z1856⟩,⟨(R u112 Z2429 112),Z6528,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3392,Z7170,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3881,Z7477,(R Z244 u85 85)⟩,⟨Z1360,Z5287,Z1360,Z1360⟩,⟨Z2029,Z5866,Z2029,Z2029⟩,⟨Z2797,(R Z6753 u68 68),Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4783,Z7706,(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1520 32),Z5458,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2187,Z6104,Z2187,Z2187⟩,⟨Z2993,Z6891,Z2993,Z2993⟩⟩,⟨⟨Z714,Z5019,Z714,Z714⟩,⟨Z1712,Z5603,Z1712,Z1712⟩,⟨Z2329,Z6334,Z2329,Z2329⟩,⟨(R u54 Z3163 54),Z7047,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5158,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1906,Z5749,Z1906,Z1906⟩,⟨(R u48 Z2471 48),Z6569,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3456,(R Z7211 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z289,Z4236,(R Z7525 u82 82),Z289⟩,⟨(R u83 (R u75 Z1406 75) 83),Z5317,(R u83 (R u75 Z1406 75) 83),(R u83 (R u75 Z1406 75) 83)⟩,⟨(R u112 Z2071 112),Z5951,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2835 u115 115),(R Z6791 u68 68),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R u75 Z544 75),Z4848,Z7735,(R u75 Z544 75)⟩,⟨(R u96 Z1559 96),Z5479,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2229,Z6158,Z2229,Z2229⟩,⟨Z3032,Z6939,Z3032,Z3032⟩⟩,⟨⟨Z764,Z5068,Z764,Z764⟩,⟨Z1759,Z5635,Z1759,Z1759⟩,⟨Z2347,(R Z6368 u82 82),Z2347,Z2347⟩,⟨Z3226,(R Z7088 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u32 Z1210 32),Z5192,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u54 Z1940 54),Z5784,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u113 Z2507 113),Z6620,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3589,Z7263,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z310,Z4580,(R Z7544 u82 82),Z310⟩,⟨(R u96 Z1452 96),Z5386,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2134 u73 73),(R Z6002 u68 68),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R Z2892 u118 118),(R Z6833 u68 68),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z618,Z4908,Z7774,Z618⟩,⟨(R u96 Z1604 96),Z5503,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2260 48),Z6204,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3075,Z6985,Z3075,Z3075⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5098,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1818,Z5690,Z1818,Z1818⟩,⟨(R u112 Z2386 112),(R Z6391 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3262,Z7133,Z3262,Z3262⟩⟩,⟨⟨Z1255,Z5230,Z1255,Z1255⟩,⟨(R Z1976 u118 118),Z5812,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6698,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3710,(R Z7402 u82 82),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z3861,Z7451,(R u3 Z147 3)⟩,⟨Z1336,Z5260,Z1336,Z1336⟩,⟨Z2016,Z5852,Z2016,Z2016⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R Z6734 u68 68) u82 82),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z378,Z4766,Z7691,Z378⟩,⟨Z1502,Z5429,Z1502,Z1502⟩,⟨Z2171,Z6064,Z2171,Z2171⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z6861 u68 68),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z678,Z4988,Z678,Z678⟩,⟨(R u96 Z1651 96),Z5579,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2310,Z6310,Z2310,Z2310⟩,⟨Z3141,Z7019,Z3141,Z3141⟩⟩,⟨⟨Z1095,Z5139,Z1095,Z1095⟩,⟨(R Z1869 u68 68),Z5734,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2433 112),Z6538,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3397,Z7193,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z263,Z3885,Z7488,Z263⟩,⟨(R Z1383 u11 11),Z5293,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u48 Z2039 48),Z5870,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z6757 u68 68),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z499,Z4802,Z7711,Z499⟩,⟨(R u32 Z1531 32),Z5462,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2192,(R Z6114 u82 82),Z2192,Z2192⟩,⟨Z2997,Z6897,Z2997,Z2997⟩⟩,⟨⟨Z720,Z5056,Z720,Z720⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5610,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2333,Z6342,Z2333,Z2333⟩,⟨(R u54 Z3175 54),(R Z7068 u82 82),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R u21 Z1163 21),Z5167,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1918,Z5757,Z1918,Z1918⟩,⟨(R u112 Z2475 112),Z6576,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3463,Z7239,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z293,Z4428,(R Z7530 u82 82),Z293⟩,⟨(R u32 Z1420 32),Z5342,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2079,(R Z5960 u68 68),Z2079,Z2079⟩,⟨Z2840,(R (R Z6797 u68 68) u82 82),Z2840,Z2840⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4859,Z7740,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1574 32),Z5487,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u75 Z2233 75),Z6166,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R Z3046 u115 115),(R Z6948 u82 82),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z777,Z5072,Z777,Z777⟩,⟨Z1763,Z5647,Z1763,Z1763⟩,⟨(R u48 Z2352 48),(R Z6373 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3233,(R Z7093 u82 82),Z3233,Z3233⟩⟩,⟨⟨(R u32 Z1218 32),Z5209,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1951,Z5788,Z1951,Z1951⟩,⟨(R u113 Z2516 113),Z6640,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3615,Z7269,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z341,Z4668,(R Z7549 u82 82),Z341⟩,⟨Z1466,Z5399,Z1466,Z1466⟩,⟨Z2139,(R Z6016 u68 68),Z2139,Z2139⟩,⟨(R u113 Z2928 113),(R Z6838 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z634,Z4918,Z7781,Z634⟩,⟨(R u96 Z1608 96),Z5507,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2274 112),Z6212,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3099,Z6993,Z3099,Z3099⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5103,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1828,Z5704,Z1828,Z1828⟩,⟨(R u112 Z2390 112),(R Z6398 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7139,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1281,Z5234,Z1281,Z1281⟩,⟨Z1981,Z5819,Z1981,Z1981⟩,⟨Z2666,Z6710,Z2666,Z2666⟩,⟨Z3735,(R Z7407 u82 82),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3761,Z7435,(R u65 Z23 65)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5240,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z1992,Z5831,Z1992,Z1992⟩,⟨Z2672,(R Z6720 u68 68),Z2672,Z2672⟩⟩,⟨⟨(R Z349 u67 67),Z4734,(R Z7555 u82 82),(R Z349 u67 67)⟩,⟨(R u21 Z1477 21),Z5412,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2145,Z6030,Z2145,Z2145⟩,⟨(R u113 Z2937 113),(R Z6844 u68 68),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z653,Z4929,Z7800,Z653⟩,⟨(R u32 Z1632 32),Z5538,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2285 112),Z6224,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3108,Z7001,Z3108,Z3108⟩⟩,⟨⟨Z1005,Z5117,Z1005,Z1005⟩,⟨Z1843,Z5712,Z1843,Z1843⟩,⟨(R u48 Z2406 48),Z6500,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7146,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3874,Z7459,Z161⟩,⟨Z1352,Z5265,Z1352,Z1352⟩,⟨Z2021,Z5858,Z2021,Z2021⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z6741 u68 68),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R Z404 u68 68),Z4773,Z7698,(R Z404 u68 68)⟩,⟨(R Z1513 u85 85),Z5441,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2179,Z6078,Z2179,Z2179⟩,⟨Z2985,(R Z6879 u68 68),Z2985,Z2985⟩⟩,⟨⟨Z697,Z5002,Z697,Z697⟩,⟨(R u96 Z1656 96),Z5585,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2315,Z6316,Z2315,Z2315⟩,⟨Z3152,Z7036,Z3152,Z3152⟩⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5144,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z5742,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2457 48),Z6548,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3436,Z7201,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z276,Z4140,(R Z7516 u82 82),Z276⟩,⟨(R u83 Z1395 83),Z5306,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u48 Z2048 48),Z5895,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2822,(R (R Z6779 u68 68) u82 82),Z2822,Z2822⟩⟩,⟨⟨Z504,Z4811,Z7720,Z504⟩,⟨(R u96 Z1546 96),Z5470,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2217,Z6134,Z2217,Z2217⟩,⟨Z3009,(R Z6903 u82 82),Z3009,Z3009⟩⟩,⟨⟨Z740,Z5061,Z740,Z740⟩,⟨Z1752,Z5621,Z1752,Z1752⟩,⟨Z2340,(R Z6361 u82 82),Z2340,Z2340⟩,⟨Z3207,Z7079,Z3207,Z3207⟩⟩,⟨⟨Z1184,Z5183,Z1184,Z1184⟩,⟨Z1924,Z5766,Z1924,Z1924⟩,⟨(R u112 Z2480 112),Z6596,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3563,Z7255,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z298,Z4464,(R Z7536 u82 82),Z298⟩,⟨(R u32 Z1432 32),Z5370,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R Z5976 u68 68) u82 82),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u54 Z2853 54),(R (R Z6803 u68 68) u82 82),(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z581,Z4886,Z7752,Z581⟩,⟨(R u32 Z1580 32),Z5495,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2247 48),Z6193,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3052,(R Z6953 u82 82),Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5090,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u3 Z1783 3),Z5658,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2363 48),(R Z6380 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3250,Z7121,Z3250,Z3250⟩⟩,⟨⟨(R u96 Z1236 96),Z5218,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1963,Z5799,Z1963,Z1963⟩,⟨(R u113 Z2556 113),Z6660,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3620,Z7280,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3829,Z7441,(R u65 Z68 65)⟩,⟨Z1312,Z5245,Z1312,Z1312⟩,⟨Z2002,Z5835,Z2002,Z2002⟩,⟨(R Z2676 u115 115),(R Z6724 u68 68),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z354,Z4751,(R Z7563 u82 82),Z354⟩,⟨(R u21 Z1483 21),Z5416,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2159,Z6042,Z2159,Z2159⟩,⟨Z2958,(R Z6852 u68 68),Z2958,Z2958⟩⟩,⟨⟨(R Z665 u73 73),Z4935,Z7816,(R Z665 u73 73)⟩,⟨(R u96 Z1644 96),Z5547,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2300,Z6232,Z2300,Z2300⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7007,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u83 Z1024 83),Z5124,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1847,Z5721,Z1847,Z1847⟩,⟨(R u48 Z2410 48),Z6512,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3337,Z7155,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3878,Z7472,(R u65 Z231 65)⟩,⟨(R Z1357 u82 82),Z5280,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2026,Z5863,Z2026,Z2026⟩,⟨Z2787,(R Z6747 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z472,Z4780,Z7703,Z472⟩,⟨(R Z1517 u85 85),Z5454,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2184,Z6096,Z2184,Z2184⟩,⟨Z2990,Z6886,Z2990,Z2990⟩⟩,⟨⟨Z705,Z5014,Z705,Z705⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5596,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2326,Z6324,Z2326,Z2326⟩,⟨Z3156,Z7044,Z3156,Z3156⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5148,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1900,Z5746,Z1900,Z1900⟩,⟨(R u48 Z2465 48),Z6562,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3452,(R Z7207 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z284,Z4200,(R Z7522 u82 82),Z284⟩,⟨(R u75 Z1402 75),Z5310,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u112 Z2064 112),Z5938,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2829,(R Z6786 u68 68),Z2829,Z2829⟩⟩,⟨⟨(R Z508 u73 73),Z4834,Z7729,(R Z508 u73 73)⟩,⟨(R u96 Z1556 96),Z5476,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u75 Z2225 75),Z6144,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z6932 u82 82),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z749 u11 11),Z5065,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1756,Z5629,Z1756,Z1756⟩,⟨Z2344,(R Z6365 u82 82),Z2344,Z2344⟩,⟨Z3222,(R Z7085 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R Z1198 u85 85),Z5187,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u54 Z1932 54),Z5780,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u112 Z2484 112),Z6606,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3575,Z7259,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u3 Z307 3),Z4536,(R Z7540 u82 82),(R u3 Z307 3)⟩,⟨(R u96 Z1446 96),Z5377,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2121,(R Z5994 u68 68),Z2121,Z2121⟩,⟨(R Z2888 u118 118),(R Z6830 u68 68),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R u75 Z594 75),Z4901,Z7769,(R u75 Z594 75)⟩,⟨(R u96 Z1600 96),Z5500,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2254 48),Z6198,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3060,(R Z6958 u82 82),Z3060,Z3060⟩⟩,⟨⟨Z894,Z5094,Z894,Z894⟩,⟨(R (R Z1814 u67 67) u115 115),Z5676,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2377 112),(R Z6388 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3259,Z7128,Z3259,Z3259⟩⟩,⟨⟨(R u96 Z1245 96),Z5222,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z1973 u118 118),Z5807,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2646,Z6672,Z2646,Z2646⟩,⟨Z3672,Z7292,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3858,Z7446,(R u3 (R u1 Z92 1) 3)⟩,⟨Z1327,Z5257,Z1327,Z1327⟩,⟨Z2010,Z5847,Z2010,Z2010⟩,⟨(R u113 Z2718 113),(R Z6730 u68 68),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z360,Z4761,Z7688,Z360⟩,⟨Z1489,Z5423,Z1489,Z1489⟩,⟨Z2167,(R Z6048 u82 82),Z2167,Z2167⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z6857 u68 68),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z670 u73 73),Z4964,Z7851,(R Z670 u73 73)⟩,⟨(R u96 Z1648 96),Z5562,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2305,(R Z6296 u82 82),Z2305,Z2305⟩,⟨Z3133,Z7014,Z3133,Z3133⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5136,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1858,Z5730,Z1858,Z1858⟩,⟨(R u112 Z2430 112),Z6532,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3393,Z7171,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z247,Z3882,Z7478,Z247⟩,⟨Z1364,Z5288,Z1364,Z1364⟩,⟨(R u48 Z2032 48),Z5867,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2807,(R Z6754 u68 68),Z2807,Z2807⟩⟩,⟨⟨Z496,Z4789,Z7708,Z496⟩,⟨(R u32 Z1521 32),Z5459,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2188,Z6110,Z2188,Z2188⟩,⟨Z2994,Z6892,Z2994,Z2994⟩⟩,⟨⟨Z716,Z5020,Z716,Z716⟩,⟨Z1723,Z5604,Z1723,Z1723⟩,⟨Z2330,Z6336,Z2330,Z2330⟩,⟨Z3165,Z7049,Z3165,Z3165⟩⟩,⟨⟨Z1148,Z5160,Z1148,Z1148⟩,⟨Z1907,Z5750,Z1907,Z1907⟩,⟨(R u112 Z2472 112),Z6571,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3458,(R Z7212 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z290,Z4240,(R Z7527 u82 82),Z290⟩,⟨Z1413,Z5320,Z1413,Z1413⟩,⟨(R u112 Z2073 112),(R Z5954 u68 68),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2836 u115 115),(R Z6792 u68 68),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R u75 Z545 75),Z4849,Z7737,(R u75 Z545 75)⟩,⟨(R u96 Z1561 96),Z5480,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u75 Z2230 75),Z6160,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3035,Z6943,Z3035,Z3035⟩⟩,⟨⟨Z765,Z5069,Z765,Z765⟩,⟨Z1760,Z5636,Z1760,Z1760⟩,⟨(R u48 Z2349 48),(R Z6370 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3228,(R Z7089 u82 82),Z3228,Z3228⟩⟩,⟨⟨(R u32 Z1212 32),Z5197,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u54 Z1941 54),Z5785,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u113 Z2508 113),Z6624,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3591,Z7264,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z335,Z4636,(R Z7545 u82 82),Z335⟩,⟨(R u96 Z1456 96),Z5388,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2135 u73 73),(R Z6004 u68 68),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u113 Z2921 113),(R Z6835 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z621,Z4910,Z7775,Z621⟩,⟨(R u96 Z1605 96),Z5504,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2261 48),Z6205,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3077,Z6988,Z3077,Z3077⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5099,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1821,Z5691,Z1821,Z1821⟩,⟨(R u112 Z2387 112),(R Z6392 u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3264,Z7134,Z3264,Z3264⟩⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5231,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1977,Z5813,Z1977,Z1977⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6700,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3712,(R Z7403 u82 82),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z149 3),Z3862,Z7452,(R u3 Z149 3)⟩,⟨Z1337,Z5261,Z1337,Z1337⟩,⟨Z2017,Z5853,Z2017,Z2017⟩,⟨(R u54 Z2748 54),(R Z6737 u68 68),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z379,Z4767,Z7693,Z379⟩,⟨Z1504,Z5430,Z1504,Z1504⟩,⟨Z2172,Z6068,Z2172,Z2172⟩,⟨Z2978,(R Z6862 u68 68),Z2978,Z2978⟩⟩,⟨⟨Z692,Z4989,Z692,Z692⟩,⟨(R u96 Z1652 96),Z5581,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2311,Z6312,Z2311,Z2311⟩,⟨Z3143,Z7020,Z3143,Z3143⟩⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5140,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R Z1870 u68 68),Z5735,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u112 Z2434 112),Z6540,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3399,Z7195,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z267,Z3886,(R Z7512 u82 82),Z267⟩,⟨(R (R Z1385 u11 11) u19 19),Z5298,(R (R Z1385 u11 11) u19 19),(R (R Z1385 u11 11) u19 19)⟩,⟨(R u48 Z2041 48),Z5871,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z6760 u68 68),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z500,Z4803,Z7714,Z500⟩,⟨(R u32 Z1532 32),Z5463,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2201,(R Z6115 u82 82),Z2201,Z2201⟩,⟨Z2998,Z6898,Z2998,Z2998⟩⟩,⟨⟨Z721,Z5057,Z721,Z721⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5613,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2334,Z6344,Z2334,Z2334⟩,⟨(R u54 Z3176 54),Z7071,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u21 Z1164 21),Z5173,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1919,Z5758,Z1919,Z1919⟩,⟨(R u112 Z2476 112),Z6578,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3465,Z7240,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z294,Z4440,(R Z7531 u82 82),Z294⟩,⟨(R u32 Z1425 32),Z5362,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2083,(R Z5962 u68 68),Z2083,Z2083⟩,⟨(R u54 Z2841 54),(R (R Z6798 u68 68) u82 82),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4861,Z7741,(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1575 32),Z5490,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u75 Z2235 75),Z6168,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3047 u115 115),(R Z6949 u82 82),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5077,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1765,Z5648,Z1765,Z1765⟩,⟨(R u48 Z2359 48),(R Z6375 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3234,(R Z7094 u82 82),Z3234,Z3234⟩⟩,⟨⟨(R u32 Z1221 32),Z5211,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1954,Z5792,Z1954,Z1954⟩,⟨(R u113 Z2518 113),Z6641,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3616,Z7270,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z342,Z4716,(R Z7550 u82 82),Z342⟩,⟨(R u21 Z1471 21),Z5408,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2140,(R Z6020 u68 68),Z2140,Z2140⟩,⟨(R u113 Z2930 113),(R Z6839 u68 68),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4919,Z7794,(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1627 32),Z5508,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2275 112),Z6218,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3101,Z6994,Z3101,Z3101⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5104,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1830,Z5705,Z1830,Z1830⟩,⟨(R u48 Z2402 48),(R Z6400 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7142,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1284,Z5236,Z1284,Z1284⟩,⟨Z1988,Z5820,Z1988,Z1988⟩,⟨Z2667,Z6712,Z2667,Z2667⟩,⟨Z3741,(R Z7408 u82 82),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3762,Z7437,(R u65 Z30 65)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5242,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z1993,Z5832,Z1993,Z1993⟩,⟨Z2673,(R Z6721 u68 68),Z2673,Z2673⟩⟩,⟨⟨(R Z351 u67 67),Z4736,(R Z7556 u82 82),(R Z351 u67 67)⟩,⟨(R u21 Z1480 21),Z5413,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2146,Z6032,Z2146,Z2146⟩,⟨(R u113 Z2939 113),(R Z6845 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z654,Z4932,Z7801,Z654⟩,⟨(R u32 Z1636 32),Z5540,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2286 112),Z6226,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3109,Z7002,Z3109,Z3109⟩⟩,⟨⟨Z1009,Z5119,Z1009,Z1009⟩,⟨Z1844,Z5713,Z1844,Z1844⟩,⟨(R u48 Z2407 48),Z6502,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3331,Z7149,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3875,Z7460,(R u65 Z221 65)⟩,⟨(R Z1354 u82 82),Z5266,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2022,Z5859,Z2022,Z2022⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z6742 u68 68),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R Z405 u68 68),Z4774,Z7699,(R Z405 u68 68)⟩,⟨(R Z1514 u85 85),Z5445,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2180,Z6080,Z2180,Z2180⟩,⟨Z2986,(R Z6880 u68 68),Z2986,Z2986⟩⟩,⟨⟨Z702,Z5007,Z702,Z702⟩,⟨(R u96 Z1657 96),Z5586,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2317,Z6318,Z2317,Z2317⟩,⟨Z3153,(R Z7039 u82 82),Z3153,Z3153⟩⟩,⟨⟨(R u54 Z1113 54),Z5145,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z5743,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2458 48),Z6556,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3437,(R Z7204 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z281,Z4144,(R Z7518 u82 82),Z281⟩,⟨(R u83 Z1397 83),Z5307,(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨(R u48 Z2050 48),Z5914,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2823,(R Z6782 u68 68),Z2823,Z2823⟩⟩,⟨⟨Z505,Z4812,Z7722,Z505⟩,⟨(R u96 Z1547 96),Z5471,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u75 Z2219 75),Z6136,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3018,Z6909,Z3018,Z3018⟩⟩,⟨⟨(R Z746 u11 11),Z5062,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1753,Z5622,Z1753,Z1753⟩,⟨Z2341,(R Z6362 u82 82),Z2341,Z2341⟩,⟨(R Z3208 u118 118),Z7080,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u83 Z1191 83),Z5184,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u54 Z1927 54),Z5767,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u112 Z2481 112),Z6600,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3564,Z7256,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z299,Z4508,(R Z7537 u82 82),Z299⟩,⟨(R u96 Z1440 96),Z5371,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z5986 u68 68),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2865,(R (R Z6804 u68 68) u82 82),Z2865,Z2865⟩⟩,⟨⟨(R Z588 u11 11),Z4887,Z7753,(R Z588 u11 11)⟩,⟨(R u32 Z1581 32),Z5496,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2248 48),Z6194,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3054,(R Z6955 u82 82),Z3054,Z3054⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5091,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5661,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2364 48),(R Z6385 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3251,Z7122,Z3251,Z3251⟩⟩,⟨⟨(R u96 Z1241 96),Z5219,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1968,Z5800,Z1968,Z1968⟩,⟨(R (R Z2574 u82 82) u118 118),Z6664,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3654,Z7281,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3830,Z7442,(R u65 Z70 65)⟩,⟨Z1315,Z5247,Z1315,Z1315⟩,⟨Z2004,Z5836,Z2004,Z2004⟩,⟨(R Z2677 u115 115),(R Z6727 u68 68),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z356,Z4753,(R Z7564 u82 82),Z356⟩,⟨(R u21 Z1484 21),Z5417,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2162,Z6044,Z2162,Z2162⟩,⟨Z2959,(R Z6854 u68 68),Z2959,Z2959⟩⟩,⟨⟨(R Z666 u73 73),Z4942,Z7821,(R Z666 u73 73)⟩,⟨(R u96 Z1645 96),Z5549,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2302,(R Z6293 u82 82),Z2302,Z2302⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7008,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z5125,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨Z1850,Z5723,Z1850,Z1850⟩,⟨(R u48 Z2411 48),Z6520,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3339,Z7159,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3879,Z7473,(R u65 Z233 65)⟩,⟨(R Z1358 u82 82),Z5281,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2027,Z5864,Z2027,Z2027⟩,⟨Z2795,(R Z6749 u68 68),Z2795,Z2795⟩⟩,⟨⟨Z475,Z4781,Z7704,Z475⟩,⟨(R Z1518 u85 85),Z5455,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2185,Z6100,Z2185,Z2185⟩,⟨Z2991,(R Z6887 u82 82),Z2991,Z2991⟩⟩,⟨⟨Z706,Z5016,Z706,Z706⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5597,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2327,Z6326,Z2327,Z2327⟩,⟨Z3157,Z7045,Z3157,Z3157⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5152,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1901,Z5747,Z1901,Z1901⟩,⟨(R u48 Z2466 48),Z6564,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3454,(R Z7208 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z285,Z4212,(R Z7523 u82 82),Z285⟩,⟨(R u83 (R u75 Z1403 75) 83),Z5312,(R u83 (R u75 Z1403 75) 83),(R u83 (R u75 Z1403 75) 83)⟩,⟨(R u112 Z2065 112),Z5942,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2833,(R Z6789 u68 68),Z2833,Z2833⟩⟩,⟨⟨(R Z509 u73 73),Z4835,Z7731,(R Z509 u73 73)⟩,⟨(R u96 Z1557 96),Z5477,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2226,Z6148,Z2226,Z2226⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z6935,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u75 Z761 75),Z5066,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1757,Z5630,Z1757,Z1757⟩,⟨Z2345,(R Z6366 u82 82),Z2345,Z2345⟩,⟨Z3223,(R Z7086 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u32 Z1203 32),Z5188,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u54 Z1934 54),Z5781,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u112 Z2485 112),Z6608,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3578,Z7261,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z308,Z4548,(R Z7542 u82 82),Z308⟩,⟨(R u96 Z1450 96),Z5380,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2131 u73 73),(R Z5996 u68 68),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R Z2890 u118 118),(R Z6831 u68 68),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u75 Z595 75),Z4903,Z7772,(R u75 Z595 75)⟩,⟨(R u96 Z1602 96),Z5501,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2255 48),Z6199,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3061,Z6983,Z3061,Z3061⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5096,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5678,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2378 112),(R Z6389 u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3260,Z7129,Z3260,Z3260⟩⟩,⟨⟨(R u96 Z1247 96),Z5224,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z1974 u118 118),Z5809,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2647,Z6692,Z2647,Z2647⟩,⟨Z3680,(R Z7400 u82 82),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3859,Z7449,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1330,Z5258,Z1330,Z1330⟩,⟨Z2014,Z5848,Z2014,Z2014⟩,⟨(R u113 Z2719 113),(R Z6731 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z375,Z4763,Z7689,Z375⟩,⟨Z1498,Z5426,Z1498,Z1498⟩,⟨Z2169,Z6058,Z2169,Z2169⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z6859 u68 68),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z671,Z4969,Z671,Z671⟩,⟨(R u96 Z1649 96),Z5563,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2306,Z6306,Z2306,Z2306⟩,⟨Z3134,Z7015,Z3134,Z3134⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5137,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1865,Z5731,Z1865,Z1865⟩,⟨(R u112 Z2431 112),Z6534,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3394,(R Z7188 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z261,Z3883,Z7484,Z261⟩,⟨Z1373,Z5289,Z1373,Z1373⟩,⟨(R u48 Z2035 48),Z5868,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z6755 u68 68),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z497,Z4795,Z7709,Z497⟩,⟨(R u32 Z1522 32),Z5460,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2189,Z6112,Z2189,Z2189⟩,⟨Z2995,Z6893,Z2995,Z2995⟩⟩,⟨⟨Z718,Z5052,Z718,Z718⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5605,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨Z2331,Z6338,Z2331,Z2331⟩,⟨(R u54 Z3166 54),Z7050,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R u21 Z1151 21),Z5161,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1911,Z5751,Z1911,Z1911⟩,⟨(R u112 Z2473 112),Z6572,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3460,(R Z7213 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z291,Z4248,(R Z7528 u82 82),Z291⟩,⟨(R u32 Z1414 32),Z5322,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2074 112),(R Z5956 u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2838 u115 115),(R (R Z6795 u68 68) u82 82),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u75 Z548 75),Z4854,Z7738,(R u75 Z548 75)⟩,⟨Z1570,Z5484,Z1570,Z1570⟩,⟨(R u75 Z2231 75),Z6162,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3037,Z6944,Z3037,Z3037⟩⟩,⟨⟨(R u75 Z767 75),Z5070,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1761,Z5641,Z1761,Z1761⟩,⟨(R u48 Z2350 48),(R Z6371 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3229,(R Z7091 u82 82),Z3229,Z3229⟩⟩,⟨⟨(R u32 Z1215 32),Z5203,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u54 Z1943 54),Z5786,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u113 Z2509 113),Z6628,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3596,Z7265,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z336,Z4652,(R Z7546 u82 82),Z336⟩,⟨(R u96 Z1457 96),Z5393,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2136,(R Z6006 u68 68),Z2136,Z2136⟩,⟨(R u113 Z2924 113),(R Z6836 u68 68),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z622,Z4911,Z7778,Z622⟩,⟨(R u96 Z1606 96),Z5505,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2269 112),Z6206,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3078,Z6990,Z3078,Z3078⟩⟩,⟨⟨(R u83 Z967 83),Z5100,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1822,Z5692,Z1822,Z1822⟩,⟨(R u112 Z2388 112),(R Z6394 u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7137,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5232,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1978,Z5814,Z1978,Z1978⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z6704,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3716,(R Z7404 u82 82),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3863,Z7453,Z158⟩,⟨Z1339,Z5262,Z1339,Z1339⟩,⟨Z2018,Z5855,Z2018,Z2018⟩,⟨(R u54 Z2749 54),(R Z6738 u68 68),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z382,Z4769,Z7695,Z382⟩,⟨Z1505,Z5432,Z1505,Z1505⟩,⟨Z2176,Z6072,Z2176,Z2176⟩,⟨Z2979,(R Z6865 u68 68),Z2979,Z2979⟩⟩,⟨⟨Z693,Z4992,Z693,Z693⟩,⟨(R u96 Z1653 96),Z5582,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2312,Z6313,Z2312,Z2312⟩,⟨Z3145,Z7021,Z3145,Z3145⟩⟩,⟨⟨(R u21 Z1101 21),Z5141,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1871,Z5736,Z1871,Z1871⟩,⟨(R u112 Z2435 112),Z6541,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3432,Z7196,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z3984,(R Z7513 u82 82),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u83 Z1388 83),Z5303,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u48 Z2044 48),Z5872,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2815,(R Z6761 u68 68),Z2815,Z2815⟩⟩,⟨⟨Z501,Z4804,Z7716,Z501⟩,⟨(R u32 Z1533 32),Z5464,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2203,(R Z6116 u82 82),Z2203,Z2203⟩,⟨Z2999,Z6899,Z2999,Z2999⟩⟩,⟨⟨Z723,Z5058,Z723,Z723⟩,⟨Z1749,Z5614,Z1749,Z1749⟩,⟨Z2335,Z6346,Z2335,Z2335⟩,⟨Z3181,Z7072,Z3181,Z3181⟩⟩,⟨⟨(R Z1173 u19 19),Z5176,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z1920,Z5759,Z1920,Z1920⟩,⟨(R u112 Z2477 112),Z6580,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3467,Z7242,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z295,Z4444,(R Z7532 u82 82),Z295⟩,⟨(R u32 Z1426 32),Z5363,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2084,(R Z5964 u68 68),Z2084,Z2084⟩,⟨(R u54 Z2843 54),(R (R Z6799 u68 68) u82 82),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4863,Z7744,(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1576 32),Z5491,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2236,Z6174,Z2236,Z2236⟩,⟨(R Z3049 u115 115),(R Z6950 u82 82),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5078,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1770,Z5649,Z1770,Z1770⟩,⟨(R u48 Z2360 48),(R Z6376 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3235,Z7118,Z3235,Z3235⟩⟩,⟨⟨(R u96 Z1229 96),Z5212,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1955,Z5794,Z1955,Z1955⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z6644,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,⟨Z3617,Z7271,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z346,Z4720,(R Z7551 u82 82),Z346⟩,⟨(R u21 Z1474 21),Z5409,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2141,(R Z6024 u68 68),Z2141,Z2141⟩,⟨(R u113 Z2933 113),(R Z6840 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4923,Z7795,(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1628 32),Z5511,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2279 112),Z6220,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3103,Z6997,Z3103,Z3103⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5105,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1834,Z5706,Z1834,Z1834⟩,⟨(R u48 Z2403 48),Z6494,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7143,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1287,Z5237,Z1287,Z1287⟩,⟨Z1989,Z5821,Z1989,Z1989⟩,⟨Z2669,(R Z6713 u68 68),Z2669,Z2669⟩,⟨Z3758,(R Z7409 u82 82),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3763,Z7438,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5243,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z1995,Z5833,Z1995,Z1995⟩,⟨Z2674,(R Z6722 u68 68),Z2674,Z2674⟩⟩,⟨⟨(R Z352 u67 67),Z4741,(R Z7561 u82 82),(R Z352 u67 67)⟩,⟨(R u21 Z1481 21),Z5414,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2156,Z6034,Z2156,Z2156⟩,⟨Z2942,(R Z6847 u68 68),Z2942,Z2942⟩⟩,⟨⟨Z658,Z4933,Z7802,Z658⟩,⟨(R u32 Z1642 32),Z5541,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2287 112),Z6228,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3115,Z7003,Z3115,Z3115⟩⟩,⟨⟨(R Z1014 u19 19),Z5121,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨Z1845,Z5715,Z1845,Z1845⟩,⟨(R u48 Z2408 48),Z6504,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3333,Z7151,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3876,Z7468,(R u65 Z225 65)⟩,⟨(R Z1355 u82 82),Z5267,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2024,Z5860,Z2024,Z2024⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z6744 u68 68),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨Z459,Z4776,Z7701,Z459⟩,⟨Z1515,Z5452,Z1515,Z1515⟩,⟨Z2182,Z6088,Z2182,Z2182⟩,⟨Z2988,(R Z6882 u68 68),Z2988,Z2988⟩⟩,⟨⟨Z703,Z5008,Z703,Z703⟩,⟨(R u96 Z1658 96),Z5591,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2318,Z6320,Z2318,Z2318⟩,⟨Z3154,Z7042,Z3154,Z3154⟩⟩,⟨⟨(R u54 Z1114 54),Z5146,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z5744,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2460 48),Z6557,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3439,(R Z7205 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z282,Z4148,(R Z7520 u82 82),Z282⟩,⟨(R u83 (R u75 Z1400 75) 83),Z5308,(R u83 (R u75 Z1400 75) 83),(R u83 (R u75 Z1400 75) 83)⟩,⟨(R u112 Z2058 112),Z5922,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2827,(R Z6783 u68 68),Z2827,Z2827⟩⟩,⟨⟨(R Z506 u73 73),Z4828,Z7727,(R Z506 u73 73)⟩,⟨(R u96 Z1548 96),Z5473,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2223,Z6140,Z2223,Z2223⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z6910,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z747 u11 11),Z5063,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1754,Z5623,Z1754,Z1754⟩,⟨Z2342,(R Z6363 u82 82),Z2342,Z2342⟩,⟨(R Z3210 u118 118),Z7081,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u83 Z1192 83),Z5185,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u54 Z1930 54),Z5771,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u112 Z2482 112),Z6602,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3566,Z7257,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z300,Z4512,(R Z7538 u82 82),Z300⟩,⟨(R u96 Z1444 96),Z5372,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2110,(R Z5990 u68 68),Z2110,Z2110⟩,⟨Z2885,(R (R Z6805 u68 68) u82 82),Z2885,Z2885⟩⟩,⟨⟨(R Z590 u11 11),Z4888,Z7763,(R Z590 u11 11)⟩,⟨(R u32 Z1582 32),Z5497,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2249 48),Z6196,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3055,(R Z6956 u82 82),Z3055,Z3055⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5092,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1796,Z5670,Z1796,Z1796⟩,⟨(R u112 Z2375 112),(R Z6386 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3252,Z7125,Z3252,Z3252⟩⟩,⟨⟨(R u96 Z1242 96),Z5220,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z1971 u118 118),Z5803,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2628,Z6668,Z2628,Z2628⟩,⟨Z3656,Z7289,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3831,Z7443,(R (R Z87 u68 68) u82 82)⟩,⟨Z1316,Z5253,Z1316,Z1316⟩,⟨Z2007,Z5837,Z2007,Z2007⟩,⟨(R Z2678 u115 115),(R Z6728 u68 68),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z357,Z4757,(R Z7565 u82 82),Z357⟩,⟨Z1485,Z5420,Z1485,Z1485⟩,⟨Z2164,(R Z6045 u82 82),Z2164,Z2164⟩,⟨Z2962,(R Z6855 u68 68),Z2962,Z2962⟩⟩,⟨⟨(R Z667 u73 73),Z4955,Z7828,(R Z667 u73 73)⟩,⟨(R u96 Z1646 96),Z5550,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2303,(R Z6294 u82 82),Z2303,Z2303⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7009,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u21 Z1044 21),Z5127,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1852,Z5727,Z1852,Z1852⟩,⟨(R u112 Z2428 112),Z6524,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3341,Z7161,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3880,Z7476,(R u65 Z238 65)⟩,⟨(R Z1359 u82 82),Z5283,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2028,Z5865,Z2028,Z2028⟩,⟨Z2796,(R (R Z6750 u68 68) u82 82),Z2796,Z2796⟩⟩,⟨⟨Z478,Z4782,Z7705,Z478⟩,⟨Z1519,Z5456,Z1519,Z1519⟩,⟨Z2186,Z6102,Z2186,Z2186⟩,⟨Z2992,Z6890,Z2992,Z2992⟩⟩,⟨⟨Z707,Z5017,Z707,Z707⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5601,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2328,Z6328,Z2328,Z2328⟩,⟨Z3158,Z7046,Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5154,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1905,Z5748,Z1905,Z1905⟩,⟨(R u48 Z2467 48),Z6568,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3455,(R Z7209 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z286,Z4224,(R Z7524 u82 82),Z286⟩,⟨(R u83 Z1404 83),Z5316,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u112 Z2067 112),Z5946,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2834 u115 115),(R Z6790 u68 68),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z510 u73 73),Z4836,Z7733,(R Z510 u73 73)⟩,⟨(R u96 Z1558 96),Z5478,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u75 Z2228 75),Z6156,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3031,Z6937,Z3031,Z3031⟩⟩,⟨⟨(R u75 Z763 75),Z5067,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1758,Z5634,Z1758,Z1758⟩,⟨Z2346,(R Z6367 u82 82),Z2346,Z2346⟩,⟨Z3225,(R Z7087 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u32 Z1209 32),Z5189,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u54 Z1936 54),Z5782,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u112 Z2487 112),Z6616,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3579,Z7262,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z309,Z4564,(R Z7543 u82 82),Z309⟩,⟨(R u96 Z1451 96),Z5381,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2133 u73 73),(R Z6000 u68 68),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2891,(R Z6832 u68 68),Z2891,Z2891⟩⟩,⟨⟨(R Z617 u68 68),Z4904,Z7773,(R Z617 u68 68)⟩,⟨(R u96 Z1603 96),Z5502,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2259 48),Z6202,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3066,Z6984,Z3066,Z3066⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5097,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5679,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2385 112),(R Z6390 u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3261,Z7131,Z3261,Z3261⟩⟩,⟨⟨Z1254,Z5227,Z1254,Z1254⟩,⟨(R Z1975 u118 118),Z5811,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2648,Z6696,Z2648,Z2648⟩,⟨Z3708,(R Z7401 u82 82),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z3860,Z7450,(R u3 Z146 3)⟩,⟨Z1333,Z5259,Z1333,Z1333⟩,⟨Z2015,Z5849,Z2015,Z2015⟩,⟨(R u113 Z2724 113),(R Z6733 u68 68),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z377,Z4765,Z7690,Z377⟩,⟨Z1499,Z5427,Z1499,Z1499⟩,⟨Z2170,Z6062,Z2170,Z2170⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z6860 u68 68),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z676,Z4981,Z676,Z676⟩,⟨(R u96 Z1650 96),Z5564,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2308,Z6308,Z2308,Z2308⟩,⟨Z3140,Z7018,Z3140,Z3140⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5138,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R Z1866 u68 68),Z5733,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u112 Z2432 112),Z6536,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3395,Z7191,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z262,Z3884,Z7486,Z262⟩,⟨(R (R Z1381 u11 11) u19 19),Z5290,(R (R Z1381 u11 11) u19 19),(R (R Z1381 u11 11) u19 19)⟩,⟨(R u48 Z2038 48),Z5869,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z6756 u68 68),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z498,Z4800,Z7710,Z498⟩,⟨(R u32 Z1523 32),Z5461,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2191,(R Z6113 u82 82),Z2191,Z2191⟩,⟨Z2996,Z6894,Z2996,Z2996⟩⟩,⟨⟨Z719,Z5053,Z719,Z719⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5606,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2332,Z6340,Z2332,Z2332⟩,⟨(R u54 Z3167 54),Z7052,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R u21 Z1152 21),Z5163,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1912,Z5752,Z1912,Z1912⟩,⟨(R u112 Z2474 112),Z6574,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3462,(R Z7214 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z292,Z4320,(R Z7529 u82 82),Z292⟩,⟨(R u32 Z1419 32),Z5323,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2076 112),(R Z5958 u68 68),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2839 u115 115),(R (R Z6796 u68 68) u82 82),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R u75 Z557 75),Z4858,Z7739,(R u75 Z557 75)⟩,⟨(R u32 Z1573 32),Z5486,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2232,Z6164,Z2232,Z2232⟩,⟨Z3044,Z6945,Z3044,Z3044⟩⟩,⟨⟨Z774,Z5071,Z774,Z774⟩,⟨Z1762,Z5643,Z1762,Z1762⟩,⟨(R u48 Z2351 48),(R Z6372 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3232,(R Z7092 u82 82),Z3232,Z3232⟩⟩,⟨⟨(R u32 Z1216 32),Z5208,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1946,Z5787,Z1946,Z1946⟩,⟨(R u113 Z2515 113),Z6632,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3614,Z7268,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z340,Z4664,(R Z7548 u82 82),Z340⟩,⟨(R u96 Z1458 96),Z5394,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2138,(R Z6008 u68 68),Z2138,Z2138⟩,⟨(R u113 Z2927 113),(R Z6837 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z628,Z4916,Z7780,Z628⟩,⟨(R u96 Z1607 96),Z5506,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2273 112),Z6208,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3080,Z6991,Z3080,Z3080⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5101,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1824,Z5703,Z1824,Z1824⟩,⟨(R u112 Z2389 112),(R Z6396 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7138,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5233,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1980,Z5816,Z1980,Z1980⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6708,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3733,(R Z7405 u82 82),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3864,Z7454,Z159⟩,⟨Z1340,Z5263,Z1340,Z1340⟩,⟨Z2019,Z5856,Z2019,Z2019⟩,⟨(R u54 Z2750 54),(R Z6739 u68 68),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨(R Z400 u68 68),Z4770,Z7696,(R Z400 u68 68)⟩,⟨Z1508,Z5439,Z1508,Z1508⟩,⟨Z2177,Z6074,Z2177,Z2177⟩,⟨Z2983,(R Z6868 u68 68),Z2983,Z2983⟩⟩,⟨⟨Z694,Z5000,Z694,Z694⟩,⟨(R u96 Z1654 96),Z5583,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2313,Z6314,Z2313,Z2313⟩,⟨Z3147,Z7032,Z3147,Z3147⟩⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z5142,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z1873,Z5738,Z1873,Z1873⟩,⟨(R u112 Z2436 112),Z6544,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3433,Z7199,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4080,(R Z7514 u82 82),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u75 Z1389 75),Z5304,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u48 Z2045 48),Z5883,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2817,(R Z6762 u68 68),Z2817,Z2817⟩⟩,⟨⟨Z502,Z4806,Z7717,Z502⟩,⟨(R u32 Z1534 32),Z5467,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2211 u11 11),Z6126,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3005,Z6900,Z3005,Z3005⟩⟩,⟨⟨Z738,Z5059,Z738,Z738⟩,⟨Z1750,Z5615,Z1750,Z1750⟩,⟨Z2338,Z6348,Z2338,Z2338⟩,⟨Z3190,Z7075,Z3190,Z3190⟩⟩,⟨⟨(R u83 Z1180 83),Z5178,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1922,Z5764,Z1922,Z1922⟩,⟨(R u112 Z2478 112),Z6588,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3510,Z7247,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z296,Z4456,(R Z7533 u82 82),Z296⟩,⟨(R u32 Z1430 32),Z5368,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z5970 u68 68),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u54 Z2844 54),(R (R Z6800 u68 68) u82 82),(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4867,Z7745,(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1578 32),Z5492,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2242,(R Z6178 u82 82),Z2242,Z2242⟩,⟨(R Z3050 u115 115),(R Z6951 u82 82),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5083,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u3 Z1772 3),Z5650,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u48 Z2361 48),(R Z6377 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3236,Z7119,Z3236,Z3236⟩⟩,⟨⟨(R u96 Z1232 96),Z5213,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1957,Z5797,Z1957,Z1957⟩,⟨(R u113 Z2550 113),Z6648,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3618,Z7274,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4724,(R Z7553 u82 82),(R Z347 u67 67)⟩,⟨(R u21 Z1475 21),Z5410,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2142,(R Z6026 u68 68),Z2142,Z2142⟩,⟨(R u113 Z2934 113),(R Z6841 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z647,Z4926,Z7797,Z647⟩,⟨(R u32 Z1629 32),Z5534,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2280 112),Z6221,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3104,Z6999,Z3104,Z3104⟩⟩,⟨⟨Z989,Z5110,Z989,Z989⟩,⟨Z1839,Z5707,Z1839,Z1839⟩,⟨(R u48 Z2404 48),Z6496,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7144,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5238,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z1990,Z5828,Z1990,Z1990⟩,⟨Z2670,(R Z6716 u68 68),Z2670,Z2670⟩,⟨Z3759,(R Z7410 u82 82),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35526 ok35526)
