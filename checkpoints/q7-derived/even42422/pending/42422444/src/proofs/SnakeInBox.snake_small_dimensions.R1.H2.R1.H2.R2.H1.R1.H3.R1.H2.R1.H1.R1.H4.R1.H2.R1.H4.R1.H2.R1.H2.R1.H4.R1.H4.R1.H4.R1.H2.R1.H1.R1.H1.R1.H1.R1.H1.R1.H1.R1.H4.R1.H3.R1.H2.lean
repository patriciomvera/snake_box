import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s41820 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3277077) (lf 7748380193164053757978) (lf 286731)) (node (lf 3288703017) (lf 7600959357463881646096) (lf 3288703017) (lf 3288703017)) (node (lf 5436448843) (lf 9371927874227233570870) (lf 5436448843) (lf 5436448843)) (node (lf 128108474212521) (lf 90169349013516) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1140973581) (lf 3227973) (lf 9224471005331995918372) (lf 1140973581)) (node (lf 34638307581975) (lf 8043537106642709839900) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410953392339) (lf 1319041) (lf 120410953392339) (lf 120410953392339)) (node (lf 1080995317913600174) (lf 8781325797102559870990) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 119857371906203) (lf 3162487) (lf 137455463252086) (lf 119857371906203)) (node (lf 1126004373065261234) (lf 7600896314765679738910) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973286937) (lf 909815645481811990) (lf 5973286937) (lf 5973286937)) (node (lf 140204444672243) (lf 8781695092272004923406) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1324087980348203042) (lf 963865983540641827) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1515697) (lf 8043600166933097791534) (lf 1515697) (lf 1515697)) (node (lf 6376087631) (lf 909824992068845618) (lf 6376087631) (lf 6376087631)) (node (lf 16980599029) (lf 1071967769371164692) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 145140367032344) (lf 3440925) (lf 9224263834251578359834) (lf 145140367032344)) (node (lf 32439284441139) (lf 8043483061248158040088) (lf 32439284441139) (lf 32439284441139)) (node (lf 52232104534031) (lf 9150566947541339553850) (lf 52232104534031) (lf 52232104534031)) (node (lf 2056427) (lf 127552744914956) (lf 2056427) (lf 2056427))) (node (node (lf 46732801187861) (lf 3539277) (lf 7453376409769309945894) (lf 46732801187861)) (node (lf 135801968418983) (lf 9371765730346996776988) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852499029) (lf 1098966829160628236) (lf 7852499029) (lf 7852499029)) (node (lf 16577896691) (lf 7748371179367729233934) (lf 16577896691) (lf 16577896691))) (node (node (lf 990895282853224588) (lf 3342715) (lf 9003056040948131495986) (lf 990895282853224588)) (node (lf 12685107373) (lf 8043735266125826129950) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195803) (lf 1157562553523453978) (lf 67626341195803) (lf 67626341195803)) (node (lf 113643749955258445145505848) (lf 945838390622994452) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 97318121824421) (lf 1080980466318344227) (lf 97318121824421) (lf 97318121824421)) (node (lf 179226167279687) (lf 8043735274921919152174) (lf 179226167279687) (lf 179226167279687)) (node (lf 14966972575) (lf 945866983227408458) (lf 14966972575) (lf 14966972575)) (node (lf 140204310257855) (lf 7453223278585886048278) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 42334217805837) (lf 3375401) (lf 108862657576996) (lf 42334217805837)) (node (lf 33538661834789) (lf 7379508360984463310872) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781650092566125297862) (lf 9372026963314640552008) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980418765) (lf 9076689873965052117004) (lf 16980418765) (lf 16980418765))) (node (node (lf 14429708439) (lf 3408225) (lf 127555295051826) (lf 14429708439)) (node (lf 3825639449) (lf 8043735265026314502172) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003847) (lf 909815644944941070) (lf 65426781003847) (lf 65426781003847)) (node (lf 1675407239156768852) (lf 111060204470286) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 8191210140627843104918) (lf 927820693310300176) (lf 9224480031222948347974) (lf 8191210140627843104918)) (node (lf 4228309023) (lf 8043618178033072422952) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066907) (lf 909818394999078950) (lf 122610245066907) (lf 122610245066907)) (node (lf 68727731871803) (lf 945846087204503572) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 97318390243469) (lf 6420169578360718196752) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906183) (lf 9371765743541136310324) (lf 128107668906183) (lf 128107668906183)) (node (lf 1810649) (lf 1157559260625666158) (lf 1810649) (lf 1810649)) (node (lf 3187075) (lf 135249997512726) (lf 3187075) (lf 3187075)))) (node (node (node (lf 43433863553039) (lf 3424567) (lf 7453376408669798318116) (lf 43433863553039)) (node (lf 134702591025317) (lf 6420178592157042720796) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448525) (lf 9371927890719907987540) (lf 14027448525) (lf 14027448525)) (node (lf 62129856700463) (lf 909805195020632078) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 17044376608779) (lf 3342697) (lf 135253487173706) (lf 17044376608779)) (node (lf 33539064487963) (lf 7600842271570151194654) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804116164759) (lf 1056788) (lf 135804116164759) (lf 135804116164759)) (node (lf 134705544077493) (lf 7748524301755060109326) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10773132750418941878306) (lf 981868287690563608) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 516157) (lf 9371900844932887904296) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 17248632906) (lf 8389369941) (lf 8389369941)) (node (lf 140204578791611) (lf 16375513108) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 91277957943850287122137102) (lf 8043537100045640073232) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 58829174300683) (lf 9371927873127721943092) (lf 58829174300683) (lf 58829174300683)) (node (lf 1908965) (lf 1098955282677137420) (lf 1908965) (lf 1908965)) (node (lf 3383707) (lf 8781695096670051434518) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1630351) (lf 3211543) (lf 108861986488346) (lf 1630351)) (node (lf 7583703081) (lf 7600977371862391160848) (lf 7583703081) (lf 7583703081)) (node (lf 12249052440094493458444) (lf 9372080996614564446262) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136904835670185) (lf 9002749775282748817420) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5436219409) (lf 3162439) (lf 111061815083046) (lf 5436219409)) (node (lf 93694038668630720082395158) (lf 8043555121041219354652) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1089990970954121427) (lf 88520081440780) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 13577380161132323012656) (lf 6125012664882062114830) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1286173) (lf 3309943) (lf 8781541989675883348018) (lf 1286173)) (node (lf 1126004372998078618) (lf 8855274911780210950174) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711885015) (lf 1107974029086474262) (lf 16711885015) (lf 16711885015)) (node (lf 136905775308983) (lf 9003083042754686468110) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12282355879) (lf 954863182198259747) (lf 12282355879) (lf 12282355879)) (node (lf 2105521) (lf 8043618181331607306286) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 1107983375673507890) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513900345000124) (lf 1126015363751493652) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1812062219) (lf 3490079) (lf 9224443978236673507354) (lf 1812062219)) (node (lf 102816619602099) (lf 6862900447727854010392) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929465358) (lf 9372026955618059157562) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250187) (lf 137448349712396) (lf 16846250187) (lf 16846250187))) (node (node (lf 1243039680132513813) (lf 3195219) (lf 8560199068592405823526) (lf 1243039680132513813)) (node (lf 135801968320663) (lf 8043618171436002656284) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206611) (lf 725164211931660302) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846348531) (lf 9076536752677232869390) (lf 16846348531) (lf 16846348531))) (node (node (lf 52228882915351) (lf 3473789) (lf 9224443991430813040690) (lf 52228882915351)) (node (lf 12685058205) (lf 9298140884738121613342) (lf 12685058205) (lf 12685058205)) (node (lf 67626072629275) (lf 11006910500) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905775456473) (lf 1107967979624251412) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 128105521160359) (lf 1144031961552699427) (lf 128105521160359) (lf 128105521160359)) (node (lf 14430052551) (lf 9371900848231422787630) (lf 14430052551) (lf 14430052551)) (node (lf 778321) (lf 1107996569813041226) (lf 778321) (lf 778321)) (node (lf 9445881521099197104318) (lf 9224110709665224228886) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 112711552868493) (lf 3457325) (lf 130852890460196) (lf 112711552868493)) (node (lf 64324987412517) (lf 9371765728147973521432) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125265038) (lf 9371873843126332932172) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135039063198040268) (lf 8560235083095773691916) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 1253401) (lf 3514795) (lf 137450899849266) (lf 1253401)) (node (lf 8120639513) (lf 9371927859933582409756) (lf 8120639513) (lf 8120639513)) (node (lf 65426780905495) (lf 1071945231530573838) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028083) (lf 134149948997646) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 270367) (lf 702645107102547992) (lf 9003056054142271029322) (lf 270367)) (node (lf 8523341855) (lf 7822320299542938452008) (lf 8523341855) (lf 8523341855)) (node (lf 120410684874907) (lf 1157560355305472038) (lf 120410684874907) (lf 120410684874907)) (node (lf 67627146502203) (lf 909818389160312852) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 12684992677) (lf 7822122127965194256400) (lf 12684992677) (lf 12684992677)) (node (lf 127557845983430) (lf 8043618184630142189620) (lf 127557845983430) (lf 127557845983430)) (node (lf 1777873) (lf 639588114242846732) (lf 1777873) (lf 1777873)) (node (lf 3252619) (lf 7748434234160559046678) (lf 3252619) (lf 3252619)))) (node (node (node (lf 43433863667727) (lf 3473723) (lf 8560199067492894195748) (lf 43433863667727)) (node (lf 1098981675520925874) (lf 7379409283991684235292) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14027432137) (lf 9298140915524447191126) (lf 14027432137) (lf 14027432137)) (node (lf 13503584177088541573198) (lf 1098956382188765198) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 32437673615371) (lf 3342703) (lf 134154512400466) (lf 32437673615371)) (node (lf 67624193450035) (lf 6715425577628246376478) (lf 67624193450035) (lf 67624193450035)) (node (lf 8191327264458147414166) (lf 111061479538708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9150688575524852891828) (lf 9076689875064563744782) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 99517413531813) (lf 1143997876691820568) (lf 99517413531813) (lf 99517413531813)) (node (lf 466993) (lf 9372026945722454507560) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 17248698450) (lf 8389369885) (lf 8389369885)) (node (lf 9372081034555501134042) (lf 909824986230177812) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 131403384938639) (lf 7822194185559232315408) (lf 131403384938639) (lf 131403384938639)) (node (lf 12175328513094859710474) (lf 7822320307239519846454) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1876133) (lf 82472767504396) (lf 1876133) (lf 1876133)) (node (lf 3326217) (lf 9224443976037650251798) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 108862792450190) (lf 3408153) (lf 130852219371546) (lf 108862792450190)) (node (lf 16174686383) (lf 9371873810140984098832) (lf 16174686383) (lf 16174686383)) (node (lf 121509793849485) (lf 8043699252721969889338) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117020815994978472) (lf 7453232280287582666764) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 792721505079378060) (lf 3293511) (lf 134151559610406) (lf 792721505079378060)) (node (lf 101717107957911) (lf 7600842270470639566876) (lf 101717107957911) (lf 101717107957911)) (node (lf 133055538446547) (lf 17248124940) (lf 133055538446547) (lf 133055538446547)) (node (lf 16175194321) (lf 8559982882616152113166) (lf 16175194321) (lf 16175194321))) (node (node (lf 85837127663781805736280084) (lf 3424633) (lf 8560199075189475590194) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 7600959365160463040542) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 10335035418) (lf 14564368537) (lf 14564368537)) (node (lf 1144050661371822262) (lf 9224470993237368012814) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 31338833174565) (lf 954865381221548067) (lf 31338833174565) (lf 31338833174565)) (node (lf 178126521466952) (lf 9150485876150976970798) (lf 178126521466952) (lf 178126521466952)) (node (lf 14967070935) (lf 1157536168196784198) (lf 14967070935) (lf 14967070935)) (node (lf 69826975227999) (lf 1126034055449444372) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1155085) (lf 3309861) (lf 7305658340891777351716) (lf 1155085)) (node (lf 102266796671155) (lf 8043492068447412797464) (lf 102266796671155) (lf 102266796671155)) (node (lf 131405666967751) (lf 9150512912042392404040) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980467885) (lf 8560090967907697573900) (lf 16980467885) (lf 16980467885))) (node (node (lf 47832447000599) (lf 3342675) (lf 8560235097389424853030) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 9371783744745506291740) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134154915848402) (lf 9529729038) (lf 134154915848402) (lf 134154915848402)) (node (lf 16846315699) (lf 7453232281387094294542) (lf 16846315699) (lf 16846315699))) (node (node (lf 86441664369572614550798358) (lf 3383707) (lf 8560199086184591867974) (lf 86441664369572614550798358)) (node (lf 16980091037) (lf 7379481348182792060968) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439179) (lf 1044925284308811812) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302006923448) (lf 945840589646282772) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8560118009301034123428) (lf 6198790635077291409424) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436416071) (lf 9371927869829187059758) (lf 5436416071) (lf 5436416071)) (node (lf 1056857) (lf 1157559258746617938) (lf 1056857) (lf 1056857)) (node (lf 1056893) (lf 8560036930209727168534) (lf 1056893) (lf 1056893)))) (node (node (node (lf 112161729937549) (lf 3162419) (lf 7305712384087305895972) (lf 112161729937549)) (node (lf 64324987297813) (lf 7896107267041817853976) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965263) (lf 9372062994310682837068) (lf 7583965263) (lf 7583965263)) (node (lf 1135035764260307116) (lf 9076897039547911536652) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 5972893717) (lf 3228003) (lf 130855172161606) (lf 5972893717)) (node (lf 16711622839) (lf 7379454321087469649950) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748119) (lf 1157562552718147598) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028069) (lf 7453286324582622838798) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1319071) (lf 783709901133471768) (lf 9076897073632771997770) (lf 1319071)) (node (lf 17114325179) (lf 9150485872852442087464) (lf 17114325179) (lf 17114325179)) (node (lf 8191345281055680184474) (lf 17248436274) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13946297033705294348346) (lf 1107976775717404692) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1433647) (lf 6862900443329807499280) (lf 1433647) (lf 1433647)) (node (lf 50033081294923) (lf 9371864822732938641460) (lf 50033081294923) (lf 50033081294923)) (node (lf 1712289) (lf 8559928838321111941132) (lf 1712289) (lf 1712289)) (node (lf 3318163) (lf 8560181045397803286550) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9961593105864873598986) (lf 3408193) (lf 9224281854147646013476) (lf 9961593105864873598986)) (node (lf 1499191) (lf 7895918118056491204636) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 9298239996915272777818) (lf 14027399313) (lf 14027399313)) (node (lf 140203907735759) (lf 6051207674188580175886) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10404224882845128286218) (lf 3457393) (lf 134155988795496) (lf 10404224882845128286218)) (node (lf 103916399648923) (lf 7896017198347805163550) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798001593970114710) (lf 141303619682324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827109511255) (lf 8781559984283183562766) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1026919682631073957) (lf 954849988058570782) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1564857) (lf 9371765739143089799212) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 17248927854) (lf 14832853149) (lf 14832853149)) (node (lf 9298289549712696230074) (lf 1107983372787269652) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1071961176731410574) (lf 8043564121643404345360) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 129207314784459) (lf 7896134305132256542774) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642281) (lf 8559964867118130970636) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293453) (lf 6125057707475405668378) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 4899282969) (lf 3244315) (lf 7305712378589747757082) (lf 4899282969)) (node (lf 11879653521) (lf 6715317487938654404632) (lf 11879653521) (lf 11879653521)) (node (lf 990906280989769868) (lf 8043744288718243676218) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8255299691) (lf 97865930522636) (lf 8255299691) (lf 8255299691))) (node (node (lf 936845490254913676) (lf 3293515) (lf 7748434242956652068902) (lf 936845490254913676)) (node (lf 105015642841255) (lf 8043591149838238384156) (lf 105015642841255) (lf 105015642841255)) (node (lf 7852433491) (lf 945832893064945676) (lf 7852433491) (lf 7852433491)) (node (lf 16175145169) (lf 90169483231246) (lf 16175145169) (lf 16175145169))) (node (node (lf 121506572230797) (lf 3187075) (lf 8781596032871411892274) (lf 121506572230797)) (node (lf 4094009373) (lf 7896134291938117009438) (lf 4094009373) (lf 4094009373)) (node (lf 9150562459341049888920) (lf 909815645750247450) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2039929) (lf 10066509844) (lf 2039929) (lf 2039929))) (node (node (lf 57728185999399) (lf 963880277192015907) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630279) (lf 7822347324439237607470) (lf 1630279) (lf 1630279)) (node (lf 14967038159) (lf 1157552660871446598) (lf 14967038159) (lf 14967038159)) (node (lf 140204578889967) (lf 8559982887014198624278) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 42334217674763) (lf 3227943) (lf 8781397866791225835556) (lf 42334217674763)) (node (lf 133053390700723) (lf 7527046284777389129752) (lf 133053390700723) (lf 133053390700723)) (node (lf 131406606491851) (lf 9150539933640156676168) (lf 131406606491851) (lf 131406606491851)) (node (lf 16175112365) (lf 7453376395475658784780) (lf 16175112365) (lf 16175112365))) (node (node (lf 1252047979033067543) (lf 3391835) (lf 9076843010646034153510) (lf 1252047979033067543)) (node (lf 3825655849) (lf 7822338307344378200092) (lf 3825655849) (lf 3825655849)) (node (lf 48934106587207) (lf 801729253887852558) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727597867093) (lf 9002758783581515202574) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 105014032031895) (lf 711647908310794256) (lf 9002956972751445442630) (lf 105014032031895)) (node (lf 4228341807) (lf 7379508369780556333096) (lf 4228341807) (lf 4228341807)) (node (lf 121510733373595) (lf 1157562554194542628) (lf 121510733373595) (lf 121510733373595)) (node (lf 69827377979483) (lf 11006148628) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1044936280432255140) (lf 7822104113566684741648) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7047028807) (lf 9372062977818008420398) (lf 7047028807) (lf 7047028807)) (node (lf 1827033) (lf 1157555961688080488) (lf 1827033) (lf 1827033)) (node (lf 2105597) (lf 115458787917846) (lf 2105597) (lf 2105597)))) (node (node (node (lf 25839664226315) (lf 3326259) (lf 8781451909986754379812) (lf 25839664226315)) (node (lf 134702591025331) (lf 9372026936926361485336) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436448785) (lf 9150666037728258162766) (lf 5436448785) (lf 5436448785)) (node (lf 62129856929871) (lf 747675606019375118) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 972878685320454294) (lf 3178857) (lf 115462277578826) (lf 972878685320454294)) (node (lf 16711622825) (lf 7527046288075924013086) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068499) (lf 91270269943828) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905641205941) (lf 9002812826777043746830) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 303139) (lf 900803493189935128) (lf 9224471042715391262824) (lf 303139)) (node (lf 12819226783) (lf 8855364989270316662824) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 17248600134) (lf 6241869901) (lf 6241869901)) (node (lf 139105067229403) (lf 13556596756) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 61026049777679) (lf 6346436645261274316816) (lf 61026049777679) (lf 61026049777679)) (node (lf 50032947060747) (lf 9150539922645040398388) (lf 50032947060747) (lf 50032947060747)) (node (lf 1925349) (lf 9395404812) (lf 1925349) (lf 1925349)) (node (lf 3449251) (lf 9224281846451064619030) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13892837519) (lf 3522881) (lf 9224317882944665042980) (lf 13892837519)) (node (lf 34638307680295) (lf 9297870667660967264284) (lf 34638307680295) (lf 34638307680295)) (node (lf 1522266157846528083) (lf 9372063014101892137072) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140203773485231) (lf 7305586271203111387150) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 120407194837147) (lf 3178869) (lf 135255903092846) (lf 120407194837147)) (node (lf 138001528610995) (lf 8043600158137004769310) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385289) (lf 17248206870) (lf 5973385289) (lf 5973385289)) (node (lf 1684415537923154006) (lf 8560235084195285319694) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1368103) (lf 1080956277062172707) (lf 1368103) (lf 1368103)) (node (lf 1548473) (lf 6863008546213539004462) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 17248993398) (lf 16980353229) (lf 16980353229)) (node (lf 14020102025499227619388) (lf 1071965570347876372) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 3288719405) (lf 7896026197850478526480) (lf 3288719405) (lf 3288719405)) (node (lf 128656686547147) (lf 8855392018564662329398) (lf 128656686547147) (lf 128656686547147)) (node (lf 1621357445551554600) (lf 84671790792716) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3490065) (lf 9002749782979330211866) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 17314365450) (lf 3293461) (lf 8560036932408750424090) (lf 17314365450)) (node (lf 3288702993) (lf 7822320286348798918672) (lf 3288702993) (lf 3288702993)) (node (lf 5167996941) (lf 9150666024534118629430) (lf 5167996941) (lf 5167996941)) (node (lf 136905372803273) (lf 7453223273088327909388) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3288473615) (lf 3260741) (lf 9224480012531250675748) (lf 3288473615)) (node (lf 65425170161703) (lf 6862963500321660567580) (lf 65425170161703) (lf 65425170161703)) (node (lf 133605092925651) (lf 111061479989322) (lf 133605092925651) (lf 133605092925651)) (node (lf 1144046262788145326) (lf 9002686725987477143566) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 981886983952629915) (lf 3211639) (lf 7453376416366379712562) (lf 981886983952629915)) (node (lf 9224227824150620029082) (lf 7822257243650597011486) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901657) (lf 945844442500841494) (lf 8120901657) (lf 8120901657)) (node (lf 136905775538359) (lf 9003056021156922195982) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 100617059377319) (lf 954862082686615587) (lf 100617059377319) (lf 100617059377319)) (node (lf 1515681) (lf 9150404811357684154414) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 1157536166854606898) (lf 8523604059) (lf 8523604059)) (node (lf 16980599005) (lf 1098989367538040852) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1006739467) (lf 3473693) (lf 9224281848650087874586) (lf 1006739467)) (node (lf 1378131176279400482) (lf 6198817661073102192664) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 61028197556239) (lf 9298140900131284402234) (lf 61028197556239) (lf 61028197556239)) (node (lf 1925323) (lf 130851279847436) (lf 1925323) (lf 1925323))) (node (node (lf 1243022086335823893) (lf 3359055) (lf 8560181054193896308774) (lf 1243022086335823893)) (node (lf 135801968418967) (lf 7379535384781250838556) (lf 135801968418967) (lf 135801968418967)) (node (lf 7852433429) (lf 88520215658510) (lf 7852433429) (lf 7852433429)) (node (lf 16846332147) (lf 8560027918612425900046) (lf 16846332147) (lf 16846332147))) (node (node (lf 1302559) (lf 3375485) (lf 9224416969833048768562) (lf 1302559)) (node (lf 12685107357) (lf 8043744273325080887326) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 747687708901818404) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955257345633878072) (lf 1044917583901540372) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 101716168335525) (lf 1117009263874179107) (lf 101716168335525) (lf 101716168335525)) (node (lf 179226167328839) (lf 8855392014166615818286) (lf 179226167328839) (lf 179226167328839)) (node (lf 17114587295) (lf 1044946175029739594) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099734106334) (lf 7748371183765775745046) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9887652997286160605194) (lf 3375405) (lf 111061680865316) (lf 9887652997286160605194)) (node (lf 33538661834773) (lf 7600869289869380583448) (lf 33538661834773) (lf 33538661834773)) (node (lf 8191291231262545068174) (lf 9298276015816687157320) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980418733) (lf 8560199054298754662412) (lf 16980418733) (lf 16980418733))) (node (node (lf 118209782210711) (lf 3440993) (lf 130853829984306) (lf 118209782210711)) (node (lf 8120639541) (lf 8855419025868775440412) (lf 8120639541) (lf 8120639541)) (node (lf 47834326425623) (lf 909805198712061966) (lf 47834326425623) (lf 47834326425623)) (node (lf 1675407239156768820) (lf 115458251046926) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 8191210140627843104910) (lf 963849490866135056) (lf 8781596046065551425610) (lf 8191210140627843104910)) (node (lf 8523341879) (lf 9297996775047603634216) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356811) (lf 1157536166049300518) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827243630683) (lf 1098968476816801812) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 11879686309) (lf 6862891436130552741904) (lf 11879686309) (lf 11879686309)) (node (lf 1044953874766045382) (lf 7527109350565335220276) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1810641) (lf 1157562559160598638) (lf 1810641) (lf 1810641)) (node (lf 3195139) (lf 137449020801046) (lf 3195139) (lf 3195139)))) (node (node (node (lf 25840603750411) (lf 3522871) (lf 9002902910864219226148) (lf 25840603750411)) (node (lf 134702859460773) (lf 6641539521041959993372) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448521) (lf 9150666041026793046100) (lf 14027448521) (lf 14027448521)) (node (lf 69826438324303) (lf 945833992576466958) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 32437673631771) (lf 3211631) (lf 137452510462026) (lf 32437673631771)) (node (lf 67624059232307) (lf 8043564129339985739806) (lf 67624059232307) (lf 67624059232307)) (node (lf 135804653068439) (lf 2105364) (lf 135804653068439) (lf 135804653068439)) (node (lf 9298276040563618513108) (lf 8560181040999756775438) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1315075283132653602) (lf 1080947480969109528) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 516153) (lf 9298140890235679752232) (lf 516153) (lf 516153)) (node (lf 6241820701) (lf 14093533217) (lf 6241820701) (lf 6241820701)) (node (lf 140204578660539) (lf 16509747220) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 97318524477583) (lf 6420241635954756255760) (lf 97318524477583) (lf 97318524477583)) (node (lf 58829979607051) (lf 9372026952319524274228) (lf 58829979607051) (lf 58829979607051)) (node (lf 16443580645) (lf 1107962482066096140) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 9224416954439885979670) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1368215) (lf 3277079) (lf 111061009776666) (lf 1368215)) (node (lf 7583703057) (lf 7822338300747308433424) (lf 7583703057) (lf 7583703057)) (node (lf 14027432139) (lf 8043681238323460374586) (lf 14027432139) (lf 14027432139)) (node (lf 1117024664621449416) (lf 9076536751577721241612) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 82209907429036952849072140) (lf 3211591) (lf 115459861659686) (lf 82209907429036952849072140)) (node (lf 93696104730989123407855654) (lf 9297933718055750565916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119861130461395) (lf 141296639574028) (lf 119861130461395) (lf 119861130461395)) (node (lf 111225898279995991730552880) (lf 84671925010446) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 15944730714125) (lf 3342711) (lf 9002902918560800620594) (lf 15944730714125)) (node (lf 4094124085) (lf 9150422816960100646942) (lf 4094124085) (lf 4094124085)) (node (lf 14564384921) (lf 1157560354231730198) (lf 14564384921) (lf 14564384921)) (node (lf 140204310421719) (lf 9076870019049658892302) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100067236446375) (lf 963870381587218467) (lf 100067236446375) (lf 100067236446375)) (node (lf 2105505) (lf 7600959373956556062766) (lf 2105505) (lf 2105505)) (node (lf 6376054815) (lf 1157560356110778418) (lf 6376054815) (lf 6376054815)) (node (lf 2089087) (lf 1071984262045827092) (lf 2089087) (lf 2089087)))) (node (node (node (lf 5033287691) (lf 3178789) (lf 9224470999834437779482) (lf 5033287691)) (node (lf 133602945179827) (lf 7600770210677578252312) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929432590) (lf 9298276008120105762874) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175161549) (lf 7305712370893166362636) (lf 16175161549) (lf 16175161549))) (node (node (lf 1237015) (lf 3227987) (lf 9002920926362240368678) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8855274910680699322396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269854716114) (lf 738678859104550926) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16577880275) (lf 9224110705267177717774) (lf 16577880275) (lf 16577880275))) (node (node (lf 34636696870927) (lf 3506557) (lf 9224471013028577312818) (lf 34636696870927)) (node (lf 16980091061) (lf 9371927861033094037534) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357961290) (lf 17248321572) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775456441) (lf 738675003700232212) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 128104984289445) (lf 1135043453861691427) (lf 128104984289445) (lf 128104984289445)) (node (lf 14430101703) (lf 9150548926545760272430) (lf 14430101703) (lf 14430101703)) (node (lf 761945) (lf 1157560357721391178) (lf 761945) (lf 761945)) (node (lf 9445881518900173848766) (lf 91269531746326) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 112711552966797) (lf 3522861) (lf 134151425392676) (lf 112711552966797)) (node (lf 64324987412501) (lf 7379535382582227583000) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092016033906830) (lf 9371900864724097204300) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063198040236) (lf 9002956940865608237068) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 1677910037) (lf 3539297) (lf 111063962566726) (lf 1677910037)) (node (lf 12416639157) (lf 9372026939125384740892) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215052822) (lf 1157555955648282638) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641320629) (lf 135249460641806) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 270365) (lf 711652306357305368) (lf 9076843030437243453514) (lf 270365)) (node (lf 12819325111) (lf 7896107275837910876200) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855771) (lf 1157562554328760358) (lf 138003407855771) (lf 138003407855771)) (node (lf 13946306041455445885018) (lf 945847186716147732) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 11611185293) (lf 8043483056850111528976) (lf 11611185293) (lf 11611185293)) (node (lf 1044953874766045382) (lf 7600959377255090946100) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 2105561) (lf 5534662810227242549260) (lf 2105561) (lf 2105561)) (node (lf 3260675) (lf 8781451902290172985366) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9961448981879765196810) (lf 3506491) (lf 8781559996377811468324) (lf 9961448981879765196810)) (node (lf 1098979476296319140) (lf 7526983236581629083676) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16174948557) (lf 9371927891819419615318) (lf 16174948557) (lf 16174948557)) (node (lf 13503584176538449985582) (lf 1107963581577723918) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 50029859659787) (lf 3375473) (lf 135254024044626) (lf 50029859659787)) (node (lf 67624193450011) (lf 6862999530218191224862) (lf 67624193450011) (lf 67624193450011)) (node (lf 9076798002144061571222) (lf 115459526115348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298262528114529304756) (lf 9224263827654508593166) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 125906229469349) (lf 954848888546943004) (lf 125906229469349) (lf 125906229469349)) (node (lf 1056825) (lf 9372062974519473537064) (lf 1056825) (lf 1056825)) (node (lf 14832853205) (lf 15570575464) (lf 14832853205) (lf 14832853205)) (node (lf 9372081034555501134010) (lf 945853783786012692) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 855780697969049742) (lf 7379481334988652527632) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12175328519691929477130) (lf 9371846809433940754486) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 16443547813) (lf 6567716507153875517452) (lf 16443547813) (lf 16443547813)) (node (lf 3358987) (lf 9076897045045469675542) (lf 3358987) (lf 3358987))))) (node (node (node (node (lf 2751668241) (lf 3424537) (lf 134150754304026) (lf 2751668241)) (node (lf 11879686313) (lf 9372026932528314974224) (lf 11879686313) (lf 11879686313)) (node (lf 13758980237) (lf 9371864826031473524794) (lf 13758980237) (lf 13758980237)) (node (lf 1117024664621220008) (lf 7748380185467472363532) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 936836693155233932) (lf 3342663) (lf 135251071254566) (lf 936836693155233932)) (node (lf 135802102669491) (lf 8043564128240474112028) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 801717702841606156) (lf 1744981) (lf 1744981)) (node (lf 16175194289) (lf 8781343811501069385742) (lf 16175194289) (lf 16175194289))) (node (node (lf 85837127663781805736280076) (lf 3449251) (lf 8781560004074392862770) (lf 85837127663781805736280076)) (node (lf 4094074925) (lf 8043681222930297585694) (lf 4094074925) (lf 4094074925)) (node (lf 16711885001) (lf 10805788698) (lf 16711885001) (lf 16711885001)) (node (lf 1117028513516011702) (lf 9224480000436622770190) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 2751782949) (lf 1116994970222805027) (lf 2751782949) (lf 2751782949)) (node (lf 21743894600) (lf 9371846805035894243374) (lf 21743894600) (lf 21743894600)) (node (lf 14967070927) (lf 945864784204152902) (lf 14967070927) (lf 14967070927)) (node (lf 115457138711704186634747998) (lf 6125012669280108625942) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 42332338626571) (lf 3326245) (lf 7453232293481722200100) (lf 42332338626571)) (node (lf 1089973376620331187) (lf 6715371531134182948888) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 122609439695047) (lf 9371873840927309676616) (lf 122609439695047) (lf 122609439695047)) (node (lf 15772262573) (lf 9002812825677532119052) (lf 15772262573) (lf 15772262573))) (node (node (lf 47832447049751) (lf 3391829) (lf 9002956955159259398182) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 7527172387765978988572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134155184283858) (lf 10805690382) (lf 134155184283858) (lf 134155184283858)) (node (lf 16309182643) (lf 7748380186566983991310) (lf 16309182643) (lf 16309182643))) (node (node (lf 86441664369572614550798350) (lf 3441023) (lf 9002920943954426413126) (lf 86441664369572614550798350)) (node (lf 9298010295745849426076) (lf 7822203205952626606120) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003542139091) (lf 1157552658589745188) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854496202495295672) (lf 1044919782924828692) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1044931881915957412) (lf 6420151563962208682000) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5973286983) (lf 9150666020136072118318) (lf 5973286983) (lf 5973286983)) (node (lf 1056849) (lf 1108000967859552338) (lf 1056849) (lf 1056849)) (node (lf 1056889) (lf 97866601611286) (lf 1056889) (lf 1056889)))) (node (node (node (lf 112161730035853) (lf 3195187) (lf 7453286336677250744356) (lf 112161730035853)) (node (lf 93091568025198314593337364) (lf 9371864807339775852568) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436465169) (lf 9372081008709192351820) (lf 5436465169) (lf 5436465169)) (node (lf 1135039062795190444) (lf 675618010907705358) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 84628054252200188107210772) (lf 3260771) (lf 134153707094086) (lf 84628054252200188107210772)) (node (lf 12416622761) (lf 7895963155152276619294) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415303) (lf 88521021014036) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028053) (lf 7748434229762512535566) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1319069) (lf 810731499300347928) (lf 9076843034835289964626) (lf 1319069)) (node (lf 12819292335) (lf 9298059825442386935848) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029675162) (lf 13288128545) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13946306040904549089338) (lf 1125991174495322132) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 26941189316623) (lf 7379409277394614468624) (lf 26941189316623) (lf 26941189316623)) (node (lf 58829174317131) (lf 7822347327737772490804) (lf 58829174317131) (lf 58829174317131)) (node (lf 9445732885817342951584) (lf 9002650696090946486284) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326211) (lf 7748542320551616135190) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10671497359) (lf 3440961) (lf 8560235096289913225252) (lf 10671497359)) (node (lf 31339772796967) (lf 8043492070646436053020) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948497) (lf 9372026973210245202010) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735727) (lf 6124994650483552600078) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10404368998033204142090) (lf 3482023) (lf 135255500439656) (lf 10404368998033204142090)) (node (lf 138001394393267) (lf 8043591150937750011934) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973401685) (lf 137449758998548) (lf 5973401685) (lf 5973401685)) (node (lf 69827109511223) (lf 9002920913168100835342) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 125355869667493) (lf 963857187447529502) (lf 125355869667493) (lf 125355869667493)) (node (lf 1564849) (lf 8043618180232095678508) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 16375881844) (lf 14832804045) (lf 14832804045)) (node (lf 9372076526007534436538) (lf 909835981346619412) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 8781505959783715618958) (lf 8855220860888101011472) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 129207314800843) (lf 8855364996966898057270) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129453998121) (lf 9002686724887965515788) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211535) (lf 90170288537626) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 145138219417616) (lf 3277083) (lf 9224173762259030786074) (lf 145138219417616)) (node (lf 16174686377) (lf 6862891440528599253016) (lf 16174686377) (lf 16174686377)) (node (lf 1695823) (lf 9298122885732774887482) (lf 1695823) (lf 1695823)) (node (lf 7449960523) (lf 108861046964236) (lf 7449960523) (lf 7449960523))) (node (node (lf 29139004497941) (lf 3342667) (lf 8560090982201348735014) (lf 29139004497941)) (node (lf 105015642841239) (lf 6863008536317934354460) (lf 105015642841239) (lf 105015642841239)) (node (lf 5704933397) (lf 945832896219463692) (lf 5704933397) (lf 5704933397)) (node (lf 16175145137) (lf 6567779558648170446862) (lf 16175145137) (lf 16175145137))) (node (node (lf 121508719730843) (lf 3219847) (lf 9002956961756329164850) (lf 121508719730843)) (node (lf 8389107757) (lf 8043708244528061857822) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 1044923634571608090) (lf 1794139) (lf 1794139)) (node (lf 66528440393833) (lf 801723200399654932) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7046766631) (lf 1117002666804314147) (lf 7046766631) (lf 7046766631)) (node (lf 47834058006599) (lf 8043708253324154880046) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587351) (lf 1107994370789785670) (lf 17114587351) (lf 17114587351)) (node (lf 140204578889919) (lf 9076491721079005593622) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 24740957921293) (lf 3260711) (lf 9002758795676143108132) (lf 24740957921293)) (node (lf 1482805) (lf 7600842268271616311320) (lf 1482805) (lf 1482805)) (node (lf 131405532717199) (lf 9371900862525073948744) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980517069) (lf 7748524300655548481548) (lf 16980517069) (lf 16980517069))) (node (node (lf 1252047979033116695) (lf 3490139) (lf 108863597101106) (lf 1252047979033116695)) (node (lf 3825655833) (lf 8043699236229295472668) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587159) (lf 1157522970298957838) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727597867061) (lf 9076545759876487626766) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 122606218076311) (lf 756683904920084496) (lf 8781695123058330501190) (lf 122606218076311)) (node (lf 4228341791) (lf 7822230227550390878248) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139035) (lf 11141390374) (lf 138003542139035) (lf 138003542139035)) (node (lf 69827377979451) (lf 801730896981164052) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1417261) (lf 7895891089861657165840) (lf 1417261) (lf 1417261)) (node (lf 7047094345) (lf 9372080992216517935150) (lf 7047094345) (lf 7047094345)) (node (lf 1827025) (lf 1157559260223012968) (lf 1827025) (lf 1827025)) (node (lf 2105593) (lf 127553416003606) (lf 2105593) (lf 2105593)))) (node (node (node (lf 43431850270731) (lf 3391797) (lf 9002812838871671652388) (lf 43431850270731)) (node (lf 103915996995749) (lf 9372080980121890029592) (lf 103915996995749) (lf 103915996995749)) (node (lf 7583965257) (lf 9372026966613175435342) (lf 7583965257) (lf 7583965257)) (node (lf 62129856929839) (lf 9529622542) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 972878685320454294) (lf 3211625) (lf 127556905664586) (lf 972878685320454294)) (node (lf 16711622809) (lf 8043555122140730982430) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631447) (lf 141298384551956) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905641074869) (lf 9076599803072016171022) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 319523) (lf 927825091356811288) (lf 9076897093423981297774) (lf 319523)) (node (lf 17114325167) (lf 9150512894450206359592) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 13556596769) (lf 8389369947) (lf 8389369947)) (node (lf 139105067229371) (lf 14093533204) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 11142112670088899641358) (lf 6420223621556246741008) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 58829040082955) (lf 9150548929844295155764) (lf 58829040082955) (lf 58829040082955)) (node (lf 1990885) (lf 801717702841499660) (lf 1990885) (lf 1990885)) (node (lf 3482023) (lf 8560235088593331830806) (lf 3482023) (lf 3482023)))) (node (node (node (lf 113811198828687) (lf 3547567) (lf 9224416962136467374116) (lf 113811198828687)) (node (lf 30239992635415) (lf 9371657643955939688476) (lf 30239992635415) (lf 30239992635415)) (node (lf 185823237144659) (lf 9372081028500401651824) (lf 185823237144659) (lf 185823237144659)) (node (lf 140203773255855) (lf 7453160223793056235534) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 120409073885339) (lf 3277173) (lf 137454926381166) (lf 120409073885339)) (node (lf 138001528610971) (lf 8855256897381701435422) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901717) (lf 1157522970835828758) (lf 8120901717) (lf 8120901717)) (node (lf 1684415537923153974) (lf 8781596013080202592270) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 30239724216359) (lf 1116985074618007587) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548465) (lf 7600878309163263246382) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 16778535034) (lf 14832738461) (lf 14832738461)) (node (lf 114852675792889672658288700) (lf 1098987168514752532) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3288719401) (lf 9371765723749927010320) (lf 3288719401) (lf 3288719401)) (node (lf 128657491853515) (lf 9371900852629469298742) (lf 128657491853515) (lf 128657491853515)) (node (lf 1621361843598065704) (lf 6567734521552385032204) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3522833) (lf 9224110711864247484442) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 1237135) (lf 3326229) (lf 9076545766473557393434) (lf 1237135)) (node (lf 7583703085) (lf 7896107262643771342864) (lf 7583703085) (lf 7583703085)) (node (lf 5436448781) (lf 9372026953419035902006) (lf 5436448781) (lf 5436448781)) (node (lf 136905372803241) (lf 7748371178268217606156) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3288473613) (lf 3293509) (lf 97867675353126) (lf 3288473613)) (node (lf 65425170161687) (lf 7379472334386467536924) (lf 65425170161687) (lf 65425170161687)) (node (lf 133605361361107) (lf 134151224172660) (lf 133605361361107) (lf 133605361361107)) (node (lf 1144045712696787118) (lf 9076473702282449567758) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 119859250954395) (lf 3252619) (lf 7748524321546269409330) (lf 119859250954395)) (node (lf 1126004373065261210) (lf 7896044219945569435678) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384981) (lf 1157540563022135318) (lf 14564384981) (lf 14564384981)) (node (lf 140204444672215) (lf 9076842997451894620174) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 11745435815) (lf 1116991671687872547) (lf 11745435815) (lf 11745435815)) (node (lf 2105529) (lf 9297978763947629002798) (lf 2105529) (lf 2105529)) (node (lf 6376087583) (lf 1157540564901183538) (lf 6376087583) (lf 6376087583)) (node (lf 16980598973) (lf 1107996566926999572) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1812045835) (lf 3490077) (lf 9002956948562189631514) (lf 1812045835)) (node (lf 1378133375302656034) (lf 6420178589958019465240) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 61028197523471) (lf 9371927876426256826426) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846282987) (lf 134149814779916) (lf 16846282987) (lf 16846282987))) (node (node (lf 1243039678521868309) (lf 3457359) (lf 9002902911963730853926) (lf 1243039678521868309)) (node (lf 135802505322663) (lf 7527109337371195686940) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632852) (lf 725162012908371982) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662547) (lf 8781388847497343172622) (lf 16443662547) (lf 16443662547))) (node (node (lf 17044242358287) (lf 3391869) (lf 9003083062545895768114) (lf 17044242358287)) (node (lf 16980091067) (lf 8855419026968287068190) (lf 16980091067) (lf 16980091067)) (node (lf 50033349713947) (lf 1157516374705487908) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775554793) (lf 1071939182068416532) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 128104447402149) (lf 1144030862041055267) (lf 128104447402149) (lf 128104447402149)) (node (lf 118211393167559) (lf 9150539919346505515054) (lf 118211393167559) (lf 118211393167559)) (node (lf 778333) (lf 1157555959674814538) (lf 778333) (lf 778333)) (node (lf 9445881521099734106302) (lf 8781388851895389683734) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9887797121270329483274) (lf 3391789) (lf 115459727441956) (lf 9887797121270329483274)) (node (lf 64325524299827) (lf 7896017195049270280216) (lf 64325524299827) (lf 64325524299827)) (node (lf 8781587041621250719886) (lf 9372062992111659581512) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15369609389) (lf 9002920912068589207564) (lf 15369609389) (lf 15369609389))) (node (node (lf 14429905047) (lf 3473761) (lf 134152364916786) (lf 14429905047)) (node (lf 3825541145) (lf 9150566931048665137180) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003799) (lf 945844441963970574) (lf 65426781003799) (lf 65426781003799)) (node (lf 1675405039931916340) (lf 127552879132686) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 8191210140627843072142) (lf 1080943082922598416) (lf 9224317903835385970762) (lf 8191210140627843072142)) (node (lf 4228243487) (lf 9371783751342576058408) (lf 4228243487) (lf 4228243487)) (node (lf 122610245001371) (lf 1044926383820439590) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827243630651) (lf 11140382740) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 11879686285) (lf 7379400270195359711248) (lf 11879686285) (lf 11879686285)) (node (lf 118761216090310) (lf 7600896326860307644468) (lf 118761216090310) (lf 118761216090310)) (node (lf 2105565) (lf 1126035157578367094) (lf 2105565) (lf 2105565)) (node (lf 3219847) (lf 7305712376390724501526) (lf 3219847) (lf 3219847)))) (node (node (node (lf 43432789794827) (lf 3359035) (lf 9224263839749136498724) (lf 43432789794827)) (node (lf 846777897163571364) (lf 6715326497336932417564) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16174948559) (lf 9372026969911710318676) (lf 16174948559) (lf 16174948559)) (node (lf 69826438324271) (lf 1044913185855012878) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 50029859676187) (lf 3244399) (lf 127557442535506) (lf 50029859676187)) (node (lf 67624059232283) (lf 8855220868584682405918) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804116066455) (lf 97867339808788) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298276040563618513076) (lf 8781541969884674048014) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1315079681179164706) (lf 1116976278524944408) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 516145) (lf 9371927866530652176424) (lf 516145) (lf 516145)) (node (lf 8389369933) (lf 14094180434) (lf 8389369933) (lf 8389369933)) (node (lf 138005018534075) (lf 16778215444) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 131403519221927) (lf 7379472327789397770256) (lf 131403519221927) (lf 131403519221927)) (node (lf 12175328519692063703115) (lf 8043618185729653817398) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 15638241445) (lf 5682272791614206427148) (lf 15638241445) (lf 15638241445)) (node (lf 3211529) (lf 9003083047152732979222) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1630359) (lf 3293463) (lf 115459056353306) (lf 1630359)) (node (lf 11879702701) (lf 9371864802941729341456) (lf 11879702701) (lf 11879702701)) (node (lf 114912724082829) (lf 9298059835337991585850) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664621449384) (lf 91268860657676) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 97316511015053) (lf 3227975) (lf 127554489745446) (lf 97316511015053)) (node (lf 93696104730989123407757334) (lf 6862972507520915324956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 133055269994707) (lf 1157509776025010188) (lf 133055269994707) (lf 133055269994707)) (node (lf 13577380161131920359472) (lf 7305604285601620901902) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 51129237069845) (lf 3375481) (lf 9076689894855773044786) (lf 51129237069845)) (node (lf 4094124077) (lf 9297996769550045495326) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 738678859909857306) (lf 14564368585) (lf 14564368585)) (node (lf 140204310192311) (lf 9224443971639603740686) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1384489) (lf 1116992771199516707) (lf 1384489) (lf 1384489)) (node (lf 9445588753034933305504) (lf 7822320302841473335342) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6375989279) (lf 1157562555134066738) (lf 6375989279) (lf 6375989279)) (node (lf 69827243729007) (lf 1099005860212703252) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 5033385995) (lf 3195173) (lf 91270471270436) (lf 5033385995)) (node (lf 133603213615283) (lf 7822131139562495524888) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858300615) (lf 9372062984415078187066) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175161517) (lf 7453286323483111211020) (lf 16175161517) (lf 16175161517))) (node (node (lf 30238650343447) (lf 3277139) (lf 9076707902657212792870) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 9150422815860589019164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120960776315090) (lf 747686058359308302) (lf 120960776315090) (lf 120960776315090)) (node (lf 16577880243) (lf 91268994875406) (lf 16577880243) (lf 16577880243))) (node (node (lf 52228882915343) (lf 3539325) (lf 9224480020227832070194) (lf 52228882915343)) (node (lf 12684992669) (lf 9372026940224896368670) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961242) (lf 801730904430362660) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812360888) (lf 10334978068) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 128105521160357) (lf 1144050653250650147) (lf 128105521160357) (lf 128105521160357)) (node (lf 117661570236615) (lf 9371909855430677545006) (lf 117661570236615) (lf 117661570236615)) (node (lf 761937) (lf 1157562556744679498) (lf 761937) (lf 761937)) (node (lf 2105473) (lf 7453232285785140805654) (lf 2105473) (lf 2105473)))) (node (node (node (lf 94568470151309) (lf 3359023) (lf 135250937036836) (lf 94568470151309)) (node (lf 64325255864357) (lf 8043618169236979400728) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465229) (lf 9371927886321861476428) (lf 5436465229) (lf 5436465229)) (node (lf 1080992568731861164) (lf 9076743917160580661260) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 31337759301653) (lf 3162467) (lf 115462009143366) (lf 31337759301653)) (node (lf 12416639145) (lf 6715371534432717832222) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748167) (lf 1098966829294845966) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664576213) (lf 137448483930126) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 270361) (lf 756688302966595608) (lf 9076870052035007725642) (lf 270361)) (node (lf 12819325103) (lf 8043681228427855724584) (lf 12819325103) (lf 12819325103)) (node (lf 138003407790235) (lf 11946696754) (lf 138003407790235) (lf 138003407790235)) (node (lf 13946306041455445884986) (lf 1044926379994693652) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 12684992653) (lf 6198817656675055681552) (lf 12684992653) (lf 12684992653)) (node (lf 127557846040777) (lf 7822320306140008218676) (lf 127557846040777) (lf 127557846040777)) (node (lf 1777825) (lf 6124958620587021942796) (lf 1777825) (lf 1777825)) (node (lf 3285391) (lf 9076599807470062682134) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9961593097067841052682) (lf 3350935) (lf 9002920925262728740900) (lf 9961593097067841052682)) (node (lf 1098981675319574692) (lf 7600770212876601507868) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14027432081) (lf 9372026971011221946454) (lf 14027432081) (lf 14027432081)) (node (lf 140203907735787) (lf 1125977980355641358) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 50031738740763) (lf 3408241) (lf 137453047332946) (lf 50031738740763)) (node (lf 67623924949019) (lf 7600869293167915466782) (lf 67623924949019) (lf 67623924949019)) (node (lf 9076770979996205891734) (lf 141301337702420) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9298276040562678857908) (lf 7748542316153569624078) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 125906229502117) (lf 783713199668355102) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788214909369626001440) (lf 9372080988917983051816) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 17248878696) (lf 14832853197) (lf 14832853197)) (node (lf 9372081034555501002938) (lf 1044932977064558612) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1071961176731410598) (lf 7527055287578597376016) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12175328519692063694858) (lf 9371864823832450269238) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1908841) (lf 7305586270103599759372) (lf 1908841) (lf 1908841)) (node (lf 3457291) (lf 9224470997635414523926) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 4899151889) (lf 3490073) (lf 135250265948186) (lf 4899151889)) (node (lf 11879686289) (lf 9372080975723843518480) (lf 11879686289) (lf 11879686289)) (node (lf 14027432077) (lf 8043708259921224646714) (lf 14027432077) (lf 14027432077)) (node (lf 9150666052578913616040) (lf 9002758782482003574796) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7674638256168252850316) (lf 3195211) (lf 137450094542886) (lf 7674638256168252850316)) (node (lf 135802102669479) (lf 6862999529118679597084) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385299) (lf 801717708143345676) (lf 5973385299) (lf 5973385299)) (node (lf 132507192074417) (lf 9002704740385986658318) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 85837127663781805736230924) (lf 3506553) (lf 9002920932959310135346) (lf 85837127663781805736230924)) (node (lf 4094074909) (lf 7600977379558972555294) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 17248239642) (lf 14564270233) (lf 14564270233)) (node (lf 1144050661371592886) (lf 693636807732150292) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 57727112241189) (lf 927851479636181027) (lf 57727112241189) (lf 57727112241189)) (node (lf 21743960136) (lf 7600977388355065577518) (lf 21743960136) (lf 21743960136)) (node (lf 17114587355) (lf 1157540566243360838) (lf 17114587355) (lf 17114587355)) (node (lf 115457138711704186634616894) (lf 84672461881366) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 24740957888523) (lf 3162407) (lf 7748380198661611896868) (lf 24740957888523)) (node (lf 133053122248883) (lf 7822176175558769311768) (lf 133053122248883) (lf 133053122248883)) (node (lf 131405532717255) (lf 7896161336625625464904) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980517093) (lf 9076599801972504543244) (lf 16980517093) (lf 16980517093))) (node (node (lf 1252030385236410391) (lf 3539287) (lf 8781695105466144456742) (lf 1252030385236410391)) (node (lf 9076653868811560468630) (lf 7600959364060951412764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134155184308437) (lf 9530515470) (lf 134155184308437) (lf 134155184308437)) (node (lf 9224480056519836713138) (lf 8560036925811680657422) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86441664369572614550765582) (lf 3539327) (lf 9076707920249398837318) (lf 86441664369572614550765582)) (node (lf 1564735) (lf 8855220874082240544808) (lf 1564735) (lf 1564735)) (node (lf 121510733439131) (lf 1098968479837356068) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 1125984577425457172) (lf 2056315) (lf 2056315))) (node (node (lf 1044936279962468516) (lf 7526956208386795044880) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7047028807) (lf 9372026949020989390894) (lf 7047028807) (lf 7047028807)) (node (lf 106390194915959185433296928) (lf 1157560358258262098) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 1056881) (lf 108861718052886) (lf 1056881) (lf 1056881)))) (node (node (node (lf 918828892453732493) (lf 3277107) (lf 7748434241857140441124) (lf 918828892453732493)) (node (lf 93091568025198314593222676) (lf 7822347312344609701912) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436448841) (lf 9150548944137946316878) (lf 5436448841) (lf 5436448841)) (node (lf 1957999) (lf 693632409685622798) (lf 1957999) (lf 1957999))) (node (node (lf 101165808427158) (lf 3309923) (lf 135253218738246) (lf 101165808427158)) (node (lf 12416622745) (lf 8043537107742221467678) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415255) (lf 141297579147284) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104933028021) (lf 8560090969007209201678) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1319065) (lf 819738698689306648) (lf 9224444009022999085138) (lf 1319065)) (node (lf 12819292319) (lf 9371846801737359360040) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029609626) (lf 13288874054) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204713140467) (lf 11945787412) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 61026184060967) (lf 7526983229984559317008) (lf 61026184060967) (lf 61026184060967)) (node (lf 43435877294091) (lf 7896134304032744914996) (lf 43435877294091) (lf 43435877294091)) (node (lf 876579) (lf 693631310173995020) (lf 876579) (lf 876579)) (node (lf 3350935) (lf 8781559988681230073878) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11745239183) (lf 3473729) (lf 9002956954059747770404) (lf 11745239183)) (node (lf 31339772698647) (lf 8855148809891132719132) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 9298276025712291807322) (lf 1728595) (lf 1728595)) (node (lf 132507191861423) (lf 82472901722126) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10404369013426366930954) (lf 3506545) (lf 137454523727976) (lf 10404369013426366930954)) (node (lf 138001394393243) (lf 6863008537417445982238) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401673) (lf 1157516373765963798) (lf 5973401673) (lf 5973401673)) (node (lf 66528440148023) (lf 9076707889463073259534) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 125356406538405) (lf 1116979577059827742) (lf 125356406538405) (lf 125356406538405)) (node (lf 1564833) (lf 7527172396562072010796) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 17248977012) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 945864778902454292) (lf 2072701) (lf 2072701))) (node (node (lf 1071961176664227982) (lf 9371729694952907980816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1053962173398221003) (lf 9150512902146787754038) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66527500509225) (lf 9076473701182937939980) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244303) (lf 7453223280784909303834) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 145140366901264) (lf 3375389) (lf 8560181047596826542106) (lf 145140366901264)) (node (lf 16174686353) (lf 7526974227183351070744) (lf 16174686353) (lf 16174686353)) (node (lf 61028197556295) (lf 9371909862027747311674) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255266891) (lf 111060070252556) (lf 8255266891) (lf 8255266891))) (node (node (lf 46731190542357) (lf 3457357) (lf 9002812839971183280166) (lf 46731190542357)) (node (lf 135802505322675) (lf 7896026204447548293148) (lf 135802505322675) (lf 135802505322675)) (node (lf 64327135158293) (lf 1044923633632083980) (lf 64327135158293) (lf 64327135158293)) (node (lf 132506789224625) (lf 7305649321597894688782) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 990879889489084556) (lf 3244411) (lf 9224317890641246437426) (lf 990879889489084556)) (node (lf 8389107741) (lf 9150512888952648220702) (lf 8389107741) (lf 8389107741)) (node (lf 52232909905995) (lf 1098966830100152346) (lf 52232909905995) (lf 52232909905995)) (node (lf 66528306077753) (lf 891795194289242132) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7046766629) (lf 963886874261880867) (lf 7046766629) (lf 7046766629)) (node (lf 1468220762757857351) (lf 9150512897748741242926) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038111) (lf 1157560357452955718) (lf 14967038111) (lf 14967038111)) (node (lf 140204578824383) (lf 90170020102166) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 42333143965709) (lf 3309863) (lf 9224119724561060380708) (lf 42333143965709)) (node (lf 31339638579237) (lf 9371729699350954491928) (lf 31339638579237) (lf 31339638579237)) (node (lf 131406606491847) (lf 9298140907827865796680) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980517037) (lf 8560181039900245147660) (lf 16980517037) (lf 16980517037))) (node (node (lf 10671562903) (lf 3318163) (lf 111062620389426) (lf 10671562903)) (node (lf 8120639543) (lf 9371864809538799108124) (lf 8120639543) (lf 8120639543)) (node (lf 65426915254343) (lf 891801246435426318) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528305913909) (lf 97866064740366) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7010483411371519295630) (lf 783705503086960656) (lf 9076843028238220197958) (lf 7010483411371519295630)) (node (lf 8523341883) (lf 7896026211044618059816) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066955) (lf 17248337958) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727732002907) (lf 891802890870751252) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1351112876781576204) (lf 5829873768000938803216) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 860233) (lf 7600878312461798129716) (lf 860233) (lf 860233)) (node (lf 2105567) (lf 1157560359734657128) (lf 2105567) (lf 2105567)) (node (lf 2105585) (lf 130851950936086) (lf 2105585) (lf 2105585)))) (node (node (node (lf 25840603766799) (lf 3424565) (lf 9076599815166644076580) (lf 25840603766799)) (node (lf 134702859460787) (lf 6198817663272125448220) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436416017) (lf 9372062995410194464846) (lf 5436416017) (lf 5436416017)) (node (lf 69826572574799) (lf 801718802353127438) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 118759605141657) (lf 3260777) (lf 130855440597066) (lf 118759605141657)) (node (lf 9150418326558640242840) (lf 6862972508620426952734) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804116164807) (lf 270356) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461525) (lf 9224173755661961019406) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 417827) (lf 954846689523687448) (lf 9224471046013926146158) (lf 417827)) (node (lf 17114325151) (lf 8855392010868080934952) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 13557309514) (lf 6241869853) (lf 6241869853)) (node (lf 139105067032763) (lf 15570108436) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 11142328850567662002214) (lf 7379454313390888255504) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 58829979639883) (lf 9150566944242804670516) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990891) (lf 891789696731086860) (lf 1990891) (lf 1990891)) (node (lf 3514795) (lf 9002956946363166375958) (lf 3514795) (lf 3514795)))) (node (node (node (lf 927837191354318991) (lf 3178821) (lf 9076870031144286797860) (lf 927837191354318991)) (node (lf 65424633258023) (lf 6862945485923151052828) (lf 65424633258023) (lf 65424633258023)) (node (lf 185823505580115) (lf 9372081032898448162936) (lf 185823505580115) (lf 185823505580115)) (node (lf 1144046262788374734) (lf 7748308128972945932302) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 120409073901723) (lf 3309941) (lf 135256305746036) (lf 120409073901723)) (node (lf 138001260109979) (lf 7379535385880762466334) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973385241) (lf 891801246972297238) (lf 5973385241) (lf 5973385241)) (node (lf 1684412239320891446) (lf 9002956941965119864846) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1324083581899038754) (lf 900815587817930787) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1548449) (lf 7822239238048180518958) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 17249026170) (lf 16980353181) (lf 16980353181)) (node (lf 14020102025499227422780) (lf 1107994367903711252) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3288719377) (lf 8043618164838932889616) (lf 3288719377) (lf 3288719377)) (node (lf 128657491869899) (lf 8855401025763917086774) (lf 128657491869899) (lf 128657491869899)) (node (lf 132506789388489) (lf 8559982881516640485388) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178773) (lf 91269800181786) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 1368207) (lf 3162391) (lf 97866870046746) (lf 1368207)) (node (lf 3288670225) (lf 8043681215233716191248) (lf 3288670225) (lf 3288670225)) (node (lf 6241755149) (lf 9372062982216054931510) (lf 6241755149) (lf 6241755149)) (node (lf 132506789159081) (lf 8560027917512914272268) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5435957261) (lf 3342661) (lf 108862791794726) (lf 5435957261)) (node (lf 65424633159703) (lf 7822194192156302082076) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605361377491) (lf 725157614727577612) (lf 133605361377491) (lf 133605361377491)) (node (lf 1974385) (lf 9224047654872394416142) (lf 1974385) (lf 1974385))) (node (node (lf 119859250970779) (lf 3277175) (lf 8560181060790966075442) (lf 119859250970779)) (node (lf 1126003273486450842) (lf 8043618172535514284062) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14564384969) (lf 1157552657650221078) (lf 14564384969) (lf 14564384969)) (node (lf 140204444672183) (lf 9224416950041839468558) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12282306727) (lf 927841584031383587) (lf 12282306727) (lf 12282306727)) (node (lf 1450145) (lf 9371765740242601426990) (lf 1450145) (lf 1450145)) (node (lf 6376054863) (lf 1157559256599134258) (lf 6376054863) (lf 6376054863)) (node (lf 16980549821) (lf 1044950569250865172) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 5033271307) (lf 3359007) (lf 9003056027753991962650) (lf 5033271307)) (node (lf 1378133375436873762) (lf 6641539518842936737816) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 61029271330831) (lf 9298239979323086733370) (lf 61029271330831) (lf 61029271330831)) (node (lf 16040943819) (lf 135249326424076) (lf 16040943819) (lf 16040943819))) (node (node (lf 1243039680132481045) (lf 3162451) (lf 7748542329347709157414) (lf 1243039680132481045)) (node (lf 135802505322647) (lf 7822257242551085383708) (lf 135802505322647) (lf 135802505322647)) (node (lf 134704738771155) (lf 1157507577135939598) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443662515) (lf 9002749776382260445198) (lf 16443662515) (lf 16443662515))) (node (node (lf 34636696870935) (lf 3416479) (lf 9076870038840868192306) (lf 34636696870935)) (node (lf 12685058221) (lf 9150566932148176764958) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694811) (lf 11007172644) (lf 67626072694811) (lf 67626072694811)) (node (lf 136905775554777) (lf 1098960780235292692) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 128104984289447) (lf 1117010363385823267) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893181639) (lf 9298113871936450363438) (lf 13893181639) (lf 13893181639)) (node (lf 778329) (lf 1098989370558283850) (lf 778329) (lf 778329)) (node (lf 9445881521099733975230) (lf 9076536757075279380502) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 95118293082253) (lf 3440941) (lf 127554355527716) (lf 95118293082253)) (node (lf 29140480991253) (lf 8855256894083166552088) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125297806) (lf 9372081006510169096264) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980222125) (lf 9224281840953506480140) (lf 16980222125) (lf 16980222125))) (node (node (lf 963870386419859607) (lf 3490145) (lf 135251876560946) (lf 963870386419859607)) (node (lf 8120639529) (lf 9298140883638609985564) (lf 8120639529) (lf 8120639529)) (node (lf 65427317907479) (lf 1044923633766301710) (lf 65427317907479) (lf 65427317907479)) (node (lf 1675407238955171892) (lf 130851414065166) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1318945) (lf 1116971880478433296) (lf 8781695125257353756746) (lf 1318945)) (node (lf 8523341871) (lf 7600959370658021179432) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855819) (lf 1157552658723962918) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243499579) (lf 801731996492808212) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 103915460010125) (lf 7600761199080276983824) (lf 103915460010125) (lf 103915460010125)) (node (lf 127557309112518) (lf 7822257255745224917044) (lf 127557309112518) (lf 127557309112518)) (node (lf 1810593) (lf 1157562559697469558) (lf 1810593) (lf 1810593)) (node (lf 3227907) (lf 7453286328980669349910) (lf 3227907) (lf 3227907)))) (node (node (node (lf 43433863536651) (lf 3391803) (lf 7748542328248197529636) (lf 43433863536651)) (node (lf 9002857885867424759972) (lf 6862900449926877265948) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448465) (lf 9372062998708729348180) (lf 14027448465) (lf 14027448465)) (node (lf 69826438094895) (lf 1071934784021889038) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 50031738724379) (lf 3285391) (lf 130855977467986) (lf 50031738724379)) (node (lf 34638576115739) (lf 9371729702649489375262) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076798002144061571270) (lf 108862456250388) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298276040563618382004) (lf 9002902898769591320590) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1315079681447600162) (lf 1134990677302861848) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 499761) (lf 9150666016837537234984) (lf 499761) (lf 499761)) (node (lf 6241755165) (lf 14093918290) (lf 6241755165) (lf 6241755165)) (node (lf 138004481663163) (lf 891810587452260372) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 131404458746023) (lf 7600833256674315042832) (lf 131404458746023) (lf 131404458746023)) (node (lf 12175256455500821782538) (lf 9297996782744185028662) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2007269) (lf 6124994649384040972300) (lf 2007269) (lf 2007269)) (node (lf 3293449) (lf 9076870023447705403414) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1630375) (lf 3326231) (lf 127553684439066) (lf 1630375)) (node (lf 11879702697) (lf 8043708236831480463376) (lf 11879702697) (lf 11879702697)) (node (lf 14832738507) (lf 9371846811632964010042) (lf 14832738507) (lf 14832738507)) (node (lf 1080992018976014504) (lf 7305658327697637818380) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 114908697059469) (lf 3260743) (lf 130853024677926) (lf 114908697059469)) (node (lf 101717107957927) (lf 7527055294175667142684) (lf 101717107957927) (lf 101717107957927)) (node (lf 133055538430163) (lf 10805673996) (lf 133055538430163) (lf 133055538430163)) (node (lf 16175194345) (lf 7453178238191565750286) (lf 16175194345) (lf 16175194345))) (node (node (lf 51129237069837) (lf 3408249) (lf 7748542335944778924082) (lf 51129237069837)) (node (lf 4094124061) (lf 9371783745845017919518) (lf 4094124061) (lf 4094124061)) (node (lf 16711885013) (lf 747686059164614682) (lf 16711885013) (lf 16711885013)) (node (lf 1144050661371822294) (lf 9076897040647423164430) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 26940786663461) (lf 1144014369366392867) (lf 26940786663461) (lf 26940786663461)) (node (lf 5704884297) (lf 8855337970971087274030) (lf 5704884297) (lf 5704884297)) (node (lf 8523603999) (lf 909835987185123398) (lf 8523603999) (lf 8523603999)) (node (lf 69827243728991) (lf 1108013059601661972) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 9814001127880497659915) (lf 3260709) (lf 6567788577942053109796) (lf 9814001127880497659915)) (node (lf 133603213631667) (lf 7895918115857467949080) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405666967755) (lf 8855365006862502707272) (lf 131405666967755) (lf 131405666967755)) (node (lf 16980467917) (lf 7748434228663000907788) (lf 16980467917) (lf 16980467917))) (node (node (lf 47830836387863) (lf 3293523) (lf 9224281855247157641254) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 9297996768450533867548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269854716114) (lf 1157516373229092878) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16846315731) (lf 7305658328797149446158) (lf 16846315731) (lf 16846315731))) (node (node (lf 52231030431771) (lf 3359103) (lf 7748542346939895201862) (lf 52231030431771)) (node (lf 16980091053) (lf 9372080983420424912926) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 945846092506480676) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812229816) (lf 801725399422943252) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 828759099802173604) (lf 5829855753602429288464) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1646665) (lf 9298140893534214635566) (lf 1646665) (lf 1646665)) (node (lf 729169) (lf 1157552661676752978) (lf 729169) (lf 729169)) (node (lf 1056895) (lf 7748380190965030502422) (lf 1056895) (lf 1056895)))) (node (node (node (lf 112160656195725) (lf 3457327) (lf 137449960325156) (lf 112160656195725)) (node (lf 64325524299813) (lf 7822320290746845429784) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436465225) (lf 9372026965513663807564) (lf 5436465225) (lf 5436465225)) (node (lf 1135039063197843628) (lf 9076870017950147264524) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 3825410069) (lf 3195235) (lf 127556637229126) (lf 3825410069)) (node (lf 12416639129) (lf 6862945487022662680606) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415315) (lf 1157560353694859278) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664576181) (lf 7305712371992677990414) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 270353) (lf 774702701744513048) (lf 9224444004624952574026) (lf 270353)) (node (lf 12819325087) (lf 8855337967672552390696) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675210) (lf 11946434610) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13946306041455445753914) (lf 1098969576328445972) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 846773498580074636) (lf 6346391609265000529936) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1663051) (lf 7896107282434980642868) (lf 1663051) (lf 1663051)) (node (lf 2105553) (lf 78074720927756) (lf 2105553) (lf 2105553)) (node (lf 3293443) (lf 9224173760060007530518) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9961593105863934074890) (lf 3375425) (lf 9076707901557701165092) (lf 9961593105863934074890)) (node (lf 1098981675520925860) (lf 7822131141761518780444) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16174948553) (lf 9372081014206750490710) (lf 16174948553) (lf 16174948553)) (node (lf 132507192090831) (lf 5682272792713718054926) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 50031738707979) (lf 3441009) (lf 130857453863016) (lf 50031738707979)) (node (lf 11585104751533025091610) (lf 7822230222052832739358) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9076798002144061472918) (lf 127554154201108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 8560199055398266290190) (lf 2023543) (lf 2023543))) (node (node (lf 98967590600869) (lf 927828389891694622) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564861) (lf 7527055302971760164908) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 15973228654) (lf 16980353243) (lf 16980353243)) (node (lf 9372081034554964132026) (lf 1098976173398310932) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1071953480082833550) (lf 7600842263873569800208) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 120410416455883) (lf 7822347328837284118582) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 7748308127873434304524) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244301) (lf 9224480004834669281302) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 4899282961) (lf 3522841) (lf 137449289236506) (lf 4899282961)) (node (lf 16174686381) (lf 5829873772398985314328) (lf 16174686381) (lf 16174686381)) (node (lf 14832738445) (lf 8043735281518988918842) (lf 14832738445) (lf 14832738445)) (node (lf 1925227) (lf 9076545758776975998988) (lf 1925227) (lf 1925227))) (node (node (lf 936845490254913678) (lf 3244363) (lf 7453286337776762372134) (lf 936845490254913678)) (node (lf 135802102669463) (lf 7822230220953321111580) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241820755) (lf 891801246301208588) (lf 6241820755) (lf 6241820755)) (node (lf 132507191877809) (lf 6125057700878335901710) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 103914386186381) (lf 3539321) (lf 9224281861844227407922) (lf 103914386186381)) (node (lf 8389107765) (lf 8043699237328807100446) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 891801247240732698) (lf 16711884953) (lf 16711884953)) (node (lf 1144050111280234678) (lf 747680004065902612) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 57727649128487) (lf 954873077803057187) (lf 57727649128487) (lf 57727649128487)) (node (lf 21743960140) (lf 9371864819434403758126) (lf 21743960140) (lf 21743960140)) (node (lf 14967070879) (lf 1044943976006484038) (lf 14967070879) (lf 14967070879)) (node (lf 115457138711704186097745982) (lf 7748326147769501958166) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 42333143932939) (lf 3211559) (lf 8560036937906308562980) (lf 42333143932939)) (node (lf 133053390684339) (lf 7895963151853741735960) (lf 133053390684339) (lf 133053390684339)) (node (lf 113813078204559) (lf 8855392028460266979400) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175112397) (lf 9224173754562449391628) (lf 16175112397) (lf 16175112397))) (node (node (lf 1252047977422454807) (lf 3359067) (lf 9003056034351061729318) (lf 1252047977422454807)) (node (lf 3825655861) (lf 8043681221830785957916) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 17248141326) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8781397854696597929998) (lf 2007157) (lf 2007157))) (node (node (lf 87421577519247) (lf 684626310546522128) (lf 8560235114981610897478) (lf 87421577519247)) (node (lf 4228341815) (lf 9150368779262130241576) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139083) (lf 1157559255659610148) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827377979499) (lf 747687700647411732) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1044936280432255142) (lf 7600743184681767469072) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 598087) (lf 9298276001523035996206) (lf 598087) (lf 598087)) (node (lf 1827037) (lf 1157562557281550418) (lf 1827037) (lf 1827037)) (node (lf 2105599) (lf 111060741341206) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1171471) (lf 3309875) (lf 8560090981101837107236) (lf 1171471)) (node (lf 101716973740197) (lf 7896134288639582126104) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965261) (lf 9371909873022863589454) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574827) (lf 738668406630416398) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 118757994471574) (lf 3342691) (lf 137452242026566) (lf 118757994471574)) (node (lf 16711622837) (lf 6862963501421172195358) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 90170758299668) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905641205973) (lf 8781451897892126474254) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1319057) (lf 837753097467224088) (lf 9076897078030818508882) (lf 1319057)) (node (lf 17114325175) (lf 9371864816135868874792) (lf 17114325175) (lf 17114325175)) (node (lf 6241869909) (lf 13288611910) (lf 6241869909) (lf 6241869909)) (node (lf 140204713140411) (lf 13288128532) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 34637770711055) (lf 8043492064049366286352) (lf 34637770711055) (lf 34637770711055)) (node (lf 58829979623499) (lf 8855392017465150701620) (lf 58829979623499) (lf 58829979623499)) (node (lf 23757406242) (lf 747674506507747340) (lf 23757406242) (lf 23757406242)) (node (lf 3416479) (lf 9076707893861119770646) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13892722831) (lf 3506497) (lf 9076743930354720194596) (lf 13892722831)) (node (lf 65424767508519) (lf 9150296715071022415900) (lf 65424767508519) (lf 65424767508519)) (node (lf 50033618231379) (lf 9372063002007264231514) (lf 50033618231379) (lf 50033618231379)) (node (lf 140203773485263) (lf 6567716508253387145230) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10404369013426501148682) (lf 3539313) (lf 134156391448686) (lf 10404369013426501148682)) (node (lf 105015911276699) (lf 7896026205547059920926) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973401625) (lf 10805755926) (lf 5973401625) (lf 5973401625)) (node (lf 69826975031351) (lf 9224281842053018107918) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125356406571173) (lf 954855485616750627) (lf 125356406571173) (lf 125356406571173)) (node (lf 2105535) (lf 7822338316140471222316) (lf 2105535) (lf 2105535)) (node (lf 14832803997) (lf 16510099574) (lf 14832803997) (lf 14832803997)) (node (lf 14020102025499227619420) (lf 1044943972181000212) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1450033) (lf 7822230214356251344912) (lf 1450033) (lf 1450033)) (node (lf 119860593524939) (lf 9371873831031705026614) (lf 119860593524939) (lf 119860593524939)) (node (lf 1621361844068098088) (lf 6125012663782550487052) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3457297) (lf 7748371185964799000602) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 145140367032336) (lf 3391773) (lf 9002902905366661087258) (lf 145140367032336)) (node (lf 1466419) (lf 7895909108658213191704) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 8855419042361449857082) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958123) (lf 115458116829196) (lf 1958123) (lf 1958123))) (node (node (lf 46732801155093) (lf 3490125) (lf 9076599816266155704358) (lf 46732801155093)) (node (lf 100617327796375) (lf 8043600157037493141532) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852466261) (lf 1098955282677243916) (lf 7852466261) (lf 7852466261)) (node (lf 9445818464106941382832) (lf 7453223274187839537166) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 990895282853224602) (lf 3277179) (lf 8781695112063214223410) (lf 990895282853224602)) (node (lf 12685107381) (lf 9371873817837565493278) (lf 12685107381) (lf 12685107381)) (node (lf 52232909840411) (lf 1157560354500165658) (lf 52232909840411) (lf 52232909840411)) (node (lf 113643749955258445950812216) (lf 909809593067159572) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 89464347826477860678582308) (lf 981901273039798307) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 179225630408775) (lf 9371873826633658515502) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587343) (lf 1157562556476244038) (lf 17114587343) (lf 17114587343)) (node (lf 140204310388927) (lf 6567779563046216957974) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 42334217707533) (lf 3326247) (lf 97867541135396) (lf 42334217707533)) (node (lf 64325255864371) (lf 6715425574329711493144) (lf 64325255864371) (lf 64325255864371)) (node (lf 131405532684431) (lf 9371927884122838220872) (lf 131405532684431) (lf 131405532684431)) (node (lf 16174915757) (lf 9002902897670079692812) (lf 16174915757) (lf 16174915757))) (node (node (lf 12282224791) (lf 3375457) (lf 115460666966066) (lf 12282224791)) (node (lf 3825639465) (lf 8043708243428550230044) (lf 3825639465) (lf 3825639465)) (node (lf 52232641470487) (lf 909805195020738574) (lf 52232641470487) (lf 52232641470487)) (node (lf 68727329169461) (lf 108861181181966) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8191075032088930599054) (lf 900799095143424016) (lf 9224471024023693590598) (lf 8191075032088930599054)) (node (lf 4228309039) (lf 9371765736944066543656) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356819) (lf 1157522971909570598) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727732002875) (lf 909817289648668692) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 11068316686594672459788) (lf 6198808649475800924176) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 128107132035271) (lf 7896026217641687826484) (lf 128107132035271) (lf 128107132035271)) (node (lf 1826977) (lf 1157562558757945448) (lf 1826977) (lf 1826977)) (node (lf 3162371) (lf 134150485868566) (lf 3162371) (lf 3162371)))) (node (node (node (lf 43432789811215) (lf 3359031) (lf 9224173767756588924964) (lf 43432789811215)) (node (lf 134702322573477) (lf 6346391615862070296604) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965201) (lf 9372081009808703979598) (lf 7583965201) (lf 7583965201)) (node (lf 69826572574767) (lf 891790796242714638) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269787) (lf 3309929) (lf 134153975529546) (lf 1269787)) (node (lf 1531963) (lf 7379481342685233922078) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 1318932) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664330421) (lf 7453376396575170412558) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1351717) (lf 963853888912646168) (lf 9224480053213180903534) (lf 1351717)) (node (lf 9371806279240076607646) (lf 9150539916047970631720) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241820749) (lf 13557047370) (lf 6241820749) (lf 6241820749)) (node (lf 140204578857179) (lf 15972810772) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 11142328850567662002190) (lf 7822176171160722800656) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 50033081278475) (lf 9298140896832749518900) (lf 50033081278475) (lf 50033081278475)) (node (lf 16242262244) (lf 945832893064839180) (lf 16242262244) (lf 16242262244)) (node (lf 3547567) (lf 9076743922658138800150) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187857) (lf 3195205) (lf 9224443983734231646244) (lf 1187857)) (node (lf 65424633258007) (lf 7379454319987958022172) (lf 65424633258007) (lf 65424633258007)) (node (lf 185823505596499) (lf 88520082333708) (lf 185823505596499) (lf 185823505596499)) (node (lf 1144046262788374702) (lf 8559964868217642598414) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 102265185861787) (lf 3342709) (lf 137455329034356) (lf 102265185861787)) (node (lf 855787295844221082) (lf 7527109338470707314718) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120901705) (lf 1157533965952270358) (lf 8120901705) (lf 8120901705)) (node (lf 1684415537855774774) (lf 9076743918260092289038) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1324087979945549858) (lf 927837185984806947) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 2105533) (lf 7896026214343152943150) (lf 2105533) (lf 2105533)) (node (lf 6376087639) (lf 1157533967831318578) (lf 6376087639) (lf 6376087639)) (node (lf 14020102025498824769596) (lf 1044946171204288532) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 7583703087) (lf 7527172381168909221904) (lf 7583703087) (lf 7583703087)) (node (lf 1679437) (lf 9298140897932261146678) (lf 1679437) (lf 1679437)) (node (lf 136904835899561) (lf 6125057699778824273932) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195157) (lf 6567788572444494970906) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p41820 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbf407f524f803e493641a87e392321f8a601c7b90f6e1da42a58614907f20fc60183a0a4970e241bb9249801e00240f5524784f60602922c38906ee002c00281eaa48709440b352418f6e167c2e9523f8c0a1cca545d23f06220c34545523f95060c6c557523da44621ca91dc153023d48e60a9832306960e32512c06100be289291bc6a30bbd48d60c281aea4671aa415752318ae61062588c3ef088528ae515805d147521c6438836c95bf2c44030805f15bd2c46588805d1715486690c836ca45f1c5438886ab075213a2916c6a10e2148ae13d8f50a4531ab411b52278fbe232a912c1830555488e3ec8910a44321c490fc927108948760c281ea9167249c45948c78fba231c2da521b874e004244fc8c9113d4866437892f926224ba404c91b101141e683c852520e1216e493885aa42f06dc00783caa42b03dc4558819920a2062909c6210ca1484617c8299241f1ac411c520d8c121cca905c6210c994826109832702d2073a903c15523ee172c1c6485d92262172902c6a90bbd480e0b4832704cd336e2f085de81ab055406a4cd999b2336c1c652019aa235341c651ff9a7634f41c651fd86960bfa8d3d1a71011338e66f8ce3071947ee35885dea3f3055428a80daa3ef055406d51f5869a0c1209ec151069e04f241bd1a7106d47ce03891ef111947c641c91ef920a1fd28f6c7990e2d21964988864a3d718942ef51e9924e207a8f3c36d11e223cc43a51e5924e23b28f1c8ab23c3241448e51df8b6a22dc49888bea3b317ac2ef51bf8d5a177a451c931114546ce8e2817ca363233c2eb51859076202e473880aa2cf076465b48d38b9e0e2c1c480490129215635591b28c2b05e43de87b707120ddc46986250c2a1ac433e867f083607440f5843f0bbe056c6ac85e90bc235b48b383b510a91f463e8839e912322f44484d7f8f76172c2e286b7096a128c61c47d58faa20fa68fc83f0746300e3ea88928c2b234c312817902b61ef43dd87b90f6e17142de86150d521da43b591b30cfa1c3c388851b05be154420d84b704e210d46018227237a214c6ca8ced8f8a222c1d14c039b0a47546bf461591a618943dc87b706fe0ddc30a85db237d1fce48d87f297df173c2de8547001a110a30ac8d30c4a1ef43db86150cf906060ad91b1030118561bb88d30c4a1ee43db837f0c2a2fba42ac39f02fa1f4644888bd1079185620d918502f20ddc1c282ad11a6056c3de87bb23b2151c21d84351ab2185468f8ccf00521f0c3e2888b073e0ebc1da860b1b791856312815b0f7a1ee43db827d0c2a1f14429822704460b7c3b586a30cfe07440c0883d0fa222441d184c11b62092c676461582b61ef43dd8837111605fc1d1839f031a13041d78c030c2a36ba3e6c8550f9a47763e58002a3b30ddc46986250f721edc2e285bd06fe47642a84c038f7a1eec2f985f51805461646986250f721edc1bf8377230a36148ecc6af237d46166c588d323ba461423a85c50b7a146c8ec8550a3bb18948edc7bd0f6e19f28ecc41b086a35fc8ebc4c123ab0e8c8e9c47f23a3222c8d3c91b1151461646986250f721edc1bf837717df0bfc3b74897920a225a469c7b90f6e0dfc1bb918511a61dbc3b486b105fd2d9e1cb87c190fa1f043dfc7bf00052d860ad91a6966712bc5fd48d396ce2fbc4698d7090671f5441948d39ad217142e585e7095617a40bc8377071207b428d87b7070a17840d88d7522ce12644698b610cca2cca469c15b0bae234c3e688ad08fa12646ba4bef97de46142ef86b11aa1473e8c688a6a303000c8c081668ffb24643fe51cd804a042c07a4bf38cce197c5f951b982b646e28e5c6bb0d7208948e4d1bb08f922be45e88aea387470c2eb51c78bae11f48e1c8d32383239c4564bef96ce46148e086a30d5235a46ba85c50b7a15448e18179043e0ddc1c282ad1ae2176c0bc87bd0f72172c2e2838906ee07b432483ef095612645f751c58bae20dc48d88cea38709f46bc51c1843e46143dc87b706fe0ddc8dfc2ff0ed546f623f8227237722bc45e8856a37307640c04b67a30a1abc2a38b66a36f06540bf51b582b609f48cec5d7233a089a8d9c7bb0f6e0e141bb870f0e22138415551b1906e1f14429822697df2fbc5be866117f146be08580a8a35b45ac42951ab8446214c3e2883702fd46a613d8d0aa34f09f411351a591a6175a8d1c919105546868cf919d0bad467e1248224a33b234c8cdc8e710a91f1e48287c6a3331bdc5dc51978dea31728cac7bb0f72097c3724b6ba3220fb25b3c5df16ce35c244cc8bd11312d9e0bc8377071207b42e785cb0b7a0e142f385e90bc206c45b3918b08820f0c6b091671ada356420e83b5168d2d9e8b38385071205e40d88d7916ce35d438d8d6c96cf1ef43dd87b716d62d9c32f8b368f930fac44b87c923271f1c0015191a2ea225a8c7d1771129463648c887ca3171eec3db84dd0e1d46260c0917ba2f620da8c2c6291ac2461468a51878bae23543e7c7d10f9e000a8c2c02d0c2e460e0ad85d711aa1f443e7815b0005460641589190f7d45fe1d1917d911645ee3e287c38f86000a8bcc8cf22ef246c44551758f92234646885d6a2e71c3c15184e8a2e317748b7c4df092145b648288d0a2d7246c41b516982b634f28b3cd6d032a34aa8b2c15b0301458e0ae8222a2c30e241c281830361) (q (ReplayFast.packedGroup 6 0x1b9425b8271047611ec8dd8222989b17ac3724c4b8f761edc1c2837705560ab435084e50e1d31260ad91aa97d70ef45f54c138132284a603c5eb02e930163dd87b90f6e31f437a8c6e98030e241c2837f06ee002c9034beb876e36625e8c7bd0f6e29645b4801918812e5e6c591a91a912d5e1e2860a957b0e5c46781648ff71f7c3fd4a53a2f2175a506c7bb0f72172c2e286e50dce1a942564845a3ca2112488c5cf0b960e241c292168fb31eec3de860c8ca717943de87bb034a18322d7c2ad058f09f418d4209919a175a0b6c7bb0f6e31443de8c4f0f72193c10482c702da179c904860d16ae17c46b6416d84121ee43de864f07120dfc2d781cf0f6e1eec62887b918a61ae462582c704121ef43278c4f02d205b45ab86490be22fac6b645af858e08243dc87bd0c9e1edc3dd8c51189e16bc0b4816d16ae17c43068dba858f1ee43db87bb18a2314c5e882c724d516be3dc87bd1802193a163c7bd0f761ee42f386e50bba1922104c7bb0f6e31443dc8c5304121aec3298bd084131ee43de864f03961edc1c48385058e06e41048b56858f1ee43de864f00621edc62787ad0b9e16f41c483770bda178432492530c42188c1638abd008e28340a7820b08be1a3447a87dd0ff2022c02b81f1088e2e5c0308c48858f1edc3dc8c530f5a17142de837f06ee052c2b4831d0efe24ac3ee88250226037c18285551826039c62642098f721ef432787bb0f6e31446298c4f0f5a0b1c10485f10fb2011c55e8569063a2fb43bf85af12521a34478c7db11e11f663dd87b718a21ef462785f104120b1c3d685cb07160e14506845f0d1a23bc3ec89110e46140c06e8a528ca71ee41c287bd0c9e072c1bf86b704dd193e32985d90c9d30061c4837f039d2fee1c2837f04dd1bb63dd87b70e211b9e37685db0dcd2fde0e5864a96e31ab43884b338bc2182a40bc00909dd0d9e8c6888886371edc3dd8c070f7230242e585c506ce0c6c2f085e716e236ea18dc7b70f76301c2e585c5102e0c6c27d84ad17f52a86105845f0d19292618b877e8637205c3de87b90636192432587b70b8a0e2c1bf8b3314922a84025812094930d9c3db87bb180e1ee460487ad0b960e2c1c28bed059203745244b338f6e1eec60387b91812172c2e286b70d722cca5f6c31d0ad21c8c3bf8b3f921e27ee4938924902f1ef43dc831b0c92192c1b387b70f76301c6028c090f5a17141c5837f102e2cfc163820917da2fdc391890f12221f5c3ec892511de1a342d6845f0efe27ec18e804924b52fde3db87bb180e140c92e8a4897db1ee43db87bb180e30242e585c50d6e2dc635c84b517f5233e4188885917a221240bc7bd0f720c6c32587b70f76301c6048385119e177c3598b7086cf0c6c1b388171783179c467c6a50bbd205e40b87b70f76301c3dc8c090f7a30142f88b3f070a0c6c467864b16e3480c9358bc0919f205c3db87bb180e1ee4604838506fe17a41338bc10d76361c92c8d36902f0d9c3db87bd180a1eec60385f1167e17b418d838506fe1acc11a88170bd209ba40bc7bd0f720e241c2864b02d206e22b0c16904dd0d9e1b387b70f76301c3dc8c090b9617142558bfb0d7215846d847c58fbe205a2b0c49b19e10d9e3de831b0f72179c32585df0d4e172c2e284ad0f6e1eec60387bd180a17c459f87b9070a0dfc376816904c90c6e3db87bb180e1ef46028389070a0c6c1b385ed0be206e459f43678ac20dfc18d83850bb21eec2ee87b90c42499437282650dc61ef42e585c50f8a182c25680310d6e0dfc1bb8239060a037c3db87bb180e1ee460487ad0b9e172c1c5838501ba0f14524814d0592140c391890f12221f5c3ec881f124a23bc1b380fb154215a418e811286cf1edc3de8c050f7230243d68c010922156c1d2877f17ee0d9c228868c8f8b0e143db85cf0b960e2c1c480dd03720f349338a488ac317643dc831b0c461ef42e785c507120dfc0e784190ca50c6e3db87bb0bba1c44311861f0c2e263c60387b9181249b418d86b70d7215845fd8beb16e236f46dc85d724be233c3e28903000a002437f8d07099236625b8c7b70f7230243dd8c0706361ae45fd86b70ac249b431185d90f7a30142e785f116e22cfa5f5c6230bb21ef43dd87b90b9e18345b8c1692462194a18dcbed02be17643db87bd180a1ee460487ad0b9e172c01881cb16e22fac102831b037e211442487d70fb623b4494877f0b5a1a34937c5ed07992fb693686230bba17643db87bb180e1ef460287b918121eb42e785c507160dfc0908aa10ad20c743bf89250fae23b46ba86e32462194c5f6816908ae2cfc10485f10d1949b62ee85d90f6e1eec60387b918122f04372926b8d7635d25f5c7b70f76301c3de8c0517d649a630585ef1ad9499e5f58019167d15862ee80310f6e1eec60387bd180a1ee460487ad0b961714932815f03962dc4102831b037e212425a87db17f624a435c85610efd49963db87bb180e1ee4604838506fe09bc5e086bb1a6e33c412382351b0d498e1c9887d8bae21f4930c9191199497e3db87bd180a173c2de838906ee19540f88447170e19845fb525d8b960e2c1c280dca4b704845505259848e33c2601c6af1805495e35882fd0471495601583e89b87367c20e8dc2a32b17ac3539194a4a71ef43dc861f0c9122b623f87cb800622b447387caa4a3) (ReplayFast.packedGroup 6 0x2cfe1c68257039d2cbe06382d501b92cb6356849095970c743be4ac98c3e1a12558c14b063200ec08a4a5b849209447b347f78592140c2da87f701a5036628580d8942b1aa43b540db81b600243db87b90b9e172c1e28c47107f0edc6ac4817907e05fa1c5c6ab2315036e3dc87b7102e311c1c585cf0b960e241c28097142a2ac400680db002a296a558cacb0f6e1ee42e783890716025c50a88170f7a1eec2de83770c262ac42248ac9030a07ca564c7b90f6e317c0398bbb0cc22b22565c7b70f72205c5f58c4695631ef43dd91ab0c25205e40b83a72351205e3db87b923ca285462f881715624914564c7b90f6e317c3de8bbb0d0601846654ab18f721edc62f881723ca28543de838b0b9616f41c2837701b6051452d8b2f00be332c00986831b722db253dc8f50ff323243fc48178f721edc03987bb0b9616f41c483770caa19845dd81f318020624005800f14b63024917881694b3082c22f808a902f13bc40b4a1389020402492c6a11223178c2ef490f8ad233c4431877e902f1ee43db8c05102e31ba431c92b104b2324412481f8d42177a40bc0b11a1505b60b68ac9156203b453d416d82da2c3c0728c24902334546be82ed1aa11f763de87b90faf179c32547ada3ce1a3227dc0730f761edc61685f1168905b607380e3165501ce3de87b70b8a0e2c1bf807302da0484565416d80e61edc3de85cf07160e241c2837f06ee20440558099240e284c52c84fb02da00f40658c8a89f7173c03984fb0b8a106227dc811102e1ef43db84fb01be218c3dd8c7907120ddc1bf8385102202ac9038a590592140c2e7838b00e6026450987dd18e615242a687b918f60c742b4814b0f5a172c2de80cb002604445b4881f0fae243c48885ed0e461c8435b86bb0dde2f8c35a84eb0456361a431c7b70f7a0e241bb837f070a2044055920714b2173c1c580730132284c27d87dd18e615242e585bd00262da46a484e9176a31b40578b2c902f1edc3de838906ee0dfc1c280ab240e29642e7838b00e6026443147dd902202ac3db87bd0b7a0e2c1bb87dd0b02161462d8b2d00f205123eec51b09f60424082851b09f6037c40880ab02121ef43db85cb0b7a0e2c1c28377124a2cfc080814501b21f7452c809b17c608a4116831b016231b43dd87b70b9616f43888816976b16f40558377071605143de87bb0f6e172c6298009000e2964274870f1b152cfe1bf837706011f7640880ab00e61ef43db85cb07160e1406c8c8b0fba2962492c51b09f6204405587b90f6e1ef42e585bd07160e141bb82fd0c521da435486af055e13ac18d8c6d0162249227dc811015601cc3de87b90f6e16f41c5838506ee050459684fb18e603942c28c8d176a2964056831b0fba026c5f18b3f1a4218a43b78769045248ca59fc7b90f6e1ef463d837f06ee1cd43a08c2904520c0a3eec7b70f761ef463c85030f7231ec18e8569029601cc3d685cf07160e24088881f0fae23042da8087182513ee40880ab0f6e1ef42e5838b070a24943db87bd09f61f74632809d19a913ee3db87bd06ee16f440880ab07160504596837f0252038c6148b3f18ca2ed452c809d09f61cd41824bb5902202ac69b4b3f8f6e1ef440880ab0716172c1c287dd124b036452c47dd8f6e1ef41bb85bd102202ac1c58141165a1ee463d87bb18f21eb42e585c50a060b240578c6d090213ac2a986ef0e6a1f7435b84aa8fbb0c742b4877b167e1c7a27dc7b90f6e1ef463d831d0ad2052c03987bb18f21eb42e7838b07121ae427d877b124a24ac3eb87dd118220942da8cf1080a05b41f78c5b08a6304a408c8110fae2f4435b87bd0f6e2ed46328c418b96171425a4bd18f7a1edc40887d7124a1ee463d831d0ad21eb43bf4bb58f6e1ef449287b918f60c742b487bb18f21eb435c877e90231edc3de814b00e61eec63c87ad0b9e172c2e2838b07122044487925d14b2140c16480d3013a02646328a13002a31041e684b50d6e17b43914b71829a15a404d8cf0921b1eec3db82a116e121ce3dd87b72459204e4898812904f12b437347e190e60db208fd22106d901d691e836c80e736c48f2800519f21edc3de8db124ba29648f28073165a01dc62d858d00ea2ed41a28009000e2f442f6800500ae1eec63c82c90a06053401887b918f61eb42e2838b070a0dfc1bb8d8b015a1bbc18d87210556243448787e10fae209c40f813301be047c565856901c633c4614809b04522f8a8f2c5cf07160e2404b4db18f6e1ef4509925d14b236c400a8c40a3571ef43dd87b707120e1430585d90bca48d433f4db18f6e1ef492e8a59142636c46a491a98b96173c1e24db987120ddc90e4d498f7a1edc3dd85bd07160e241c28377001a00240078145036e06bc59685e51a92182c63683a7015e316c02f8ca69b631edc3de8a1324ba29640098b6897a3173c2e58389070a06dc1e58bd09b171ef43db85cb0b7a0e141bb84ef0566361e63680b1063535263de87b70b9e0e2c1c483a9012e218e620801514251f7e48b828d0fbe218a42fc93110bd34de1c583850b96036240ac8c91029341e3de87b703d219fa678c31d0229292635d8a4898fb1ef43dd87b90bce1b8c2ee864a8fef204c48988c28fb71f6c3fb4c538b960e1405e91f698a324c44134c4f8dfe214c481c91b1205088e0ae87bb0f721edc350870f0e22))) (q (ReplayFast.packedGroup 6 0x142439751b78a3611fa433c86710e146ce1248166a35709248b151a983262f428cfc3b90741467638d86c4a33329242eb51978742462e8e8847aa2f3032c8bac0b9101647728b9c7cf22db215c8b14f4385e608da6cec2f51b3936f613081a3180d36e68b1809f08f536c612591629b4b11b404b4d9d85f60e326ccc7550bbd0cc62be8331024136568c683909b1721648b14d8786aa0512022c0810089352620f917e9a7f08ec3744d3d876e0e8269bc49b1e8534860ce81629a1709c492b4d05915e20c260cc1d1183133fe24e824b08f646ec8b14cfb83a233c6343868099ab126c4f94cd18102464c3f7804499970a7c92b4cbba362323648186fc98bb18944934bed893211ea59fc84f0fd52b2e35882fd046d2926457847a94571f0c512d177074127ce23d8931a39e0e5a493c6a323b1246e3c586f89233149423f4913883e0e8a487c689120b23c445f48fb864e2cfa333c66713e51fde0a687f691f3052c48748f38f622fb2473c15d2395236e5128a2a91b3215462e48d58f622b2a464c7b3149122f63dd923e91770b34912487b8f764832391c7b30e451c863d987208227052c08941118296044208ac14b02291e563d787948f2f1ebc3cb47938f5e1e4a38fc7b30e3d1de63d8877882c705640b1416582b205920b0c15902c1022e0a7808a8d1b1ed434640d3829a034a3bdc7b10ef51dfe3d8877e8eef1ec43bb477d8f621df2344c7b50d11212e43d884a90db232445d4829919220a2001c86d000521664368858901f21b4407480590da20123f4c86d0fd1203645e880c900722f440147f1917a1fc23f3c8bd0fcd1f4e47987d2914b23cc452489d91e62272427c8f3109d2126479884890c3244c43048b9924e22e2433c92710cd00be498802e916f24c445b48cb91ce23ea40dc8e71035200647388008fdf24143f748c59236236a3f2c91b0fc9230e48c88f89183246446c45d791aa175a2dac8cb0b6922fe46285b490ef230c2da4875918216d23f6c8bf0b690db643b836c8fd721d41b6402f8fd600ba3e9c7ed005d000e3e98002826305240984133829204ca645c15d233d08960ae822482ff056c0bf417d82b605f209ac149026931963148c649623164c5884bab8f6e2eaa06cc15501b129660a78a5895431ed45504c7b82b2490a63cc2d3240502660ab80988127055c049409182ae024204bc157012d02560ab8094823b054c08e414582a205120a0c15102811a7e3de869e81bb055406e40d782aa035a399c7bb0e651eae3db87aa8e631eec398472f8f761cba396c7bb0e5904fe0a8813e828705440a147a98f6e1ea23d3c7b70f4d1e963db87a48f471edc3d147898f721e221e4c15707913066343841b0d0121e61b685b5244e21e2466c5d718322332437c86f06d931ce1b6887b10f1239609b81068897056c8db44458bae45b447241f5889616ec22241ef83de0dcc0fa4b7f8c322dfa5c8cb9114122db2638c1df11d62136498884c98df45dc4164c6d85da1d4a635c15b102d31560ae91bc97eb1eec3db85cb0b7a31525c8cbf50f761edc5c84c698c3218746d24a158f721edc50a4c658f721edc2a686a90ed1317e8bb885298bb1eec3db85cb0b7a0e141bb82ab09d21c5262dd17d073d2ffe0ac8bfe98b317941374c5789920e8a62ac6ad22e61c42508cb1f00ba28423e3c0290f8d2fd63dd87b717ea465c18d4bf58de21bdc5fa4c31980634f2617c71b0df92d663de8b59186217d42f88c2e98631ef43dd8c590be630c2629c54907f9311e3dc87b70a8e1da2619c6fd111e241e473890682cf05640b3491f91ce247a30ac54d0c292fc64fa805f15cd2e465f88c56966b1eec59a4b598f7a1eec5ac4af795ee35e259bcd991b7a13046d74b35966a2e4459b85ef166130b669e81d91ae12bde6b484c11ab127e64fc805d15ed089e0ae82269117246c445839e97ff059c415c5d724c220aa55ec15915792d963dd87b700e631dc2f88b64858f0b1c6684be397c62b943dc831b17c61cec5ff4c298f7a1ee40398c710e76307a60ecd1f22c92e2e3de87b71715306e3e8916497cf1ee43db8be715ca307439c8c1a984b24144724c19923220ac0b14c13a2d621fa5f3c7b90f6e2f9c60c491da2ea2472604c15d23392cd63de87bb16692eb65d68c131b392eb65d68c08973b31745ce865f18b12fc65f886f318a9304e6ca84c519fd2eb626084c91a092e5e5d68cf5172e09fc69f4c099b6a130c6854b918be217cc5c84b3597662cd42fa8b8e858f0ddc1c282ad199632bc6678cbb0f1a0b1a602c73f0e8a036a600d1c308fd2eb65cb827d050e33ea5add1c502fd16be6bc838906ee0e141bf91ff0b5e48025accb5916b617bc5a34b7f8f1a19aa5b6c7bb0f6e2db45d686f30de22dfa5d6c7b70f762db418d86f51759238e48d88e297cf31a439d8c6a91af235c2eb4be38f720c6c5f2873917cd2b963a3874101b527ce32e89f300be2b92504c6670cc201ca4f6c9ed141201a44ea4bd182b646ca4f8cbbb13ae01a44f84bbb80be01845714bb58bae45e41cf4b8b971630cc32f8c2e8feb2b7c50047c7824a01c400187c70fe91b7636686dd0bbd2eae2ca87aa9707166c2734b6d970646645d543c988e6087404b43c7878e17241e44b1188c22c425b4c4690ada174a345c7b50d152d163dc82d70daa1cba090c1530241) (q (ReplayFast.packedGroup 6 0x177a039cb531ae2120c5a98c690e6a0b1c5a887bb0f6e01cc1c58afb0dd901ce6168483058e2d445a98073075200241c583770b9e16f4223800d028a27d4114800f063647942d78caf199e0a1c65349f586ee0e1411a800f056516be3db85af17e22e7a2d7c7b7141228421d4c377058e2d445a987bb0f6e173c2e585bd07120e142d78009001a003c22391f7012e0acc8b3870f147a27d41d48015171527e64fd88748b5f16f41638b510f761edc2e587110b5e234e00684ea8b5f0b1c3dd87b70e222d440078b530012171439a85bd0a9e1edc2e7844722ce2e445d88dab0a4636d206dcaa114f62962039c48316a631a41638b510f761edc6b0807307161bb438782a11ad212dc8b489f880e7120c16382391af201cc2418b5318d20b1c3de87bb0f7209c406d8d750bce1b8c8ca84931a5605648d285d7120e221437d8395075e49a206dc2711af235845a98c690e6a0b1c5a887bd0f761adc4698d6d0bc2182c62080db1ad2148c2d740db891a123c06d87b7096e12041d286ff16da241c35c89a5234916be35b87b70b9617142de854f1ad212ac24c8c6089071cd45a884831896003c2d7448386ee0dfc1c283892402358439a8301058e2d443dd87b90f6e17142de838b0dda1c3c2a78d6904e212dc2918c2918aa11fc458885922c608ec2418c771aea179c37244838cbe120a506c5e714192df62ef86211af92de60ae85d696db2ecc3de87bb0f6e2e7257dc70f054212dc6b08d7d22d246948e08d69148f148c23f49f98a463002469cd790f761edc38d878d0df626b448391a4890b003c5a844838e762eba163d2450f7a1ee42ed85dd0c9619245a88b530b9e172c2de838506ee0024006800f11a605148fb8b790d5e0e2c35982af172e0b1c18d8667090612145bd844707de0eac2454485863600342e5838523ee00242de8377028a003c3de81d917e6197c67a83ab148e2ff2241c6b306ee0e141578b9706361abc3de8483090a2db44fc81d90cbe33d4523ca47015e2bea5b6c31b0f722e145c08b6d0e72371a5bccb51001e00245bc92450f7a1ee42ed85dd0c922d4c3dd87b70b9e172c2e285bd09562df46d7916717462e945d38b991752111c1f783a71742182c5c687390bde36fa6d7cb7925c12fe66d784991b752df62e285cb16f212ac5a8800d070a003c92287bd06ee1aa435882af172e0c6c9708bf90cbe2df2970cd7525bf12646b44b998f7a1edc5d48ba30cba2e6296ec26902e94b6e30c92d984f6302296bc88507250116011804499a3008c668516787120e141bf837722ce47fa625cd7d185b1e346bc4b798f7a1ee42ed85dd0c9619242e785c50d4e2de420c81cb141b0e141bf826514192de635086a70d4649145a88b53001e2de40068b9696f30dfc1bb83010f72312c18d8c2d16f22e1439d8d7c985b0c6c3de8c2d17e610dc16352d58cae175a969c00f035d31de3dd87b701b631dc35d86b92392458a473c73b11cd4b46416916b02fd4b3e46285faa59b45ec0bf52cba2d64a221f4c3e92593222c44a4bb59a5605645da4b5196ae2d42963c39f258b1fa44494bb394121ef43dd87b7176619745dc4b8f8c42249a5a8d2450b96173c1e18b530b7a2d442208b8ea48b2d4c6b84b938c46104c1fc4b5196ae2d442e585cf07862d4c6b88b8f97d62e2a59acb3514122d625c5c7bd0f6e2e2c5048b8f0cba2e4a6e0c5d7110a2fac1c94b578f7a1eec2e785cb0bc22d5a6a3c3b51a4934ce1b3839e96a32d4420d8beb1ab234961cf924511112fee1da926296a316f42e78b530892188c3de87b907fe19242f48b51000e2fec692819b1a652fee0c9819d1a8d2d4e3de87b70c3e19fa5a8c5cb0b9e0f0c3de87b907fe1eec3db843b0c4619242f485e7258a2fac5fd8b3116aa2d445a98b4f1672197c35d8dc0a58b0e241c281b8a587187c33e47d98bc21f62960c67b0f554afe1688730a57b15ac2aa52bb801e07ba95cc50d0a0a0eb295bc6af0a96123a95ac71b0bed4ace26083a2a56313148bc52af93f621c2956c4c508f54aae249851b091d4aa613e817ea54f0a1c0bf52a5896e21b6249848c90d721b443552a389261222950c54b24b54a7e1bd838104d14a7613f8226a5370c9c106838ca5331c6c2fd52978d461b7c3b8529584fa458a949c18d02f94a4624c8f4e9e871ac412d8f42a51f14448fb528d847605d291ec17f031a48f2945c907107548f691e8174a51309c40bf5225898a4892943c4c10741486690c8796a50b225c1f5528385a606da940c25f046949fe10b8172a4631314918527d835a49ee1308c06a4f3146c23e5277896e0e8a93ac00f00123aca939c271046949c6357848f091a133429f526d8ee21dac1ab8baaa4d70b44397526787260ad6467816285630ad41b882b0897b0ed41c943b3876612f41d05265850e49860cd817ea4bf146c25b925a8a7f14cc29f85d2a4bb0a1c225525b8d5e124292cc08d009949168c68392a4871f041c9523f883e22441d1523d8476458a8c8d19107d148d63c586fea46704040a981190ba548c624e847aa45f1a8c488522d84fe46aa913c7190c19489614380ba8edf0b2443c476d8ede17743b652218326058a90ec41d074548361439164a40f202405d520390520db28f3c51b07d947668c783ec9493292448451cb905221aa452c8a5117d294e52983a0a387) (ReplayFast.packedGroup 6 0x1c3c3888b371b3e12dc138841b183920fe50a8223051a01cc3dd87b70b9e17142de838506fe13ec2a7838b0d560c6c38784e1107e2cdc22181e911b227d61378236907f20fc039487380e60e241bb861f13e9088e2f6828d00e61eec3dc87b70b9e172c2de838906fe0ddc2f386a110e61c3c37184930f8e187c31081ed030624341808b5109f636b46c682231b6e0e2c1e184411b862d625a8c5c50b7a12042a747c78d42282230ac90d087e2fd21d3c28d0f761ee43db85c50b7a1f1c23a86150c420e9c2f386a30ed61da437186e505be146c2a8849304760bf46a88993a39208921d3c9930f8e185423a85ed0f76173c2e585c51af235d438d8b510c3635c459b84ab093230e41d383c296a335d431087bd0f722d4432483ff1aea11d43dd85cb0b8a12ac24c8391134621f25a8c5e91a56056424c83a896871f5447046158c2a35f23e3c6150f8e35f259bc7bd0f6e4b0a3e3cd690c421abc3db87b906fe0ddc3b4854b0636300c03981d10f7a0e241c28d2b1a2a47fc0ac8b371ae219f4683841b196e1f1c5f78cf8966f01cc1c483770caa283600381f09413179c2ef49ab84e208ec11a4993851a3582499c18d2519218630f85de89f7218427d443f80e61ef43db838906ee07b40f5861f087e19f227dc4fb15ca2d92430c7bd0f761ee44308ae50e72309c61585f1168521863dc8c2910c217c45b1873b168121863dd87b918ea1cec61046158c2a01cc1c483771af221846ba89f50bda173c2e583c30bce494c1ff87b70c3e1ef433e841b051a358430e8389070a0dfc1bb843f196e177c92a86a7112e48040ae88d090c30a346b0861d00e61ef43dd87b90f6e173c2de871b10c21e346b8861f0cfa106c49981e9088632dc1d2802b141205740ac89a71356354469586f70e760c6c4c6822f132528261468d610c3a1ef43dc88d1234a464444b88cb07fe0fb4324851b0e72148c2ed86c1254635a2499c41b07120ddc0f59169087e175c5088d5890c31c6c03987bd0f761edc1c48377135a175c448883f0c3e19f420d886103d610fc1cf8d5890c31edc30f87bd0cfa0a3403985cf0b7a07a41d38442907f0e241bb89f48f271ef43dc85e917ed1cde504864e8c2b185438ed24b00e5195e3dc87b7181630fc39d8c3c8c2b0a342f68389070a0dfc1bb86151ac235d430e85e70e3a48040ae8209231a195c50681cb1922100c6e0471d8f761ee435391950dc634ac24986ed82b20ea232bc7bd0f72193c63e83ff09260e4230acd790e360e241c2837f06ee35fc671428d8f761ee43db85cf0b9618543768b5707862db41468b5317d635b46bc871b18861cdc622428d96da172c2e786ed16ae0f0c30a86b70c4617142de883f051a36fc5a884ab09ce2cdc5fc8c34851b188c1468b511af90a3641f8b5316da01cc31186ed16fa05e42e585cf16ae0f0c30a86b70f7a1eec3db85c50b7a12ac2738b85186a30ec61c8c37175a162438d871d0cae17c40558793169224cc0c1886117d20d0c1464b85a5be185241fc6ed107d2e068c583a296db188c3768b5717d62db48ed8b8096db01cc31186ed16fa24341bf837716da0c045a985cb0b9e2d5c1e187b90f6e2e146028c0f0e6e30325c2c41b00e6188c3768b7d121a2db46c68d9f073e22248d1918d058e185431187bd0f72193c32481bb0bd246cc69c4b8196a62e0430c8d70970301cc3118b7d121a2db46be4b7d8f7a1edc1c4837703da07ac21d867c96db0dfc1bb8a1518ca0bfa5a9c6150b96173c3768b570786188c3de87bb0f720e241c2837f06ee2d4c2f4864907fe2fac6b68dc102ba45a44cd9201121a1c6c6bc4b538dda2d5c3de87b916a6193c1ff8d2b17d61afa5a9c6ed16ae0e241bf81cf1726106c6ac8beb17691be638d86f896a31abc6234b35824a01c257bc4b509191bb6039862315ee1bb257dc393119e059a57bc7bd0f6e10d433e4a1191220e7a504c1bb02c51afe0ac92628c2b18546ba862300e60e241bb86bf23b627d60f887dd800e07b2376c38906ee002400781f28d7f01cc1c483770d7e10d421b81f08d7f188c3dc87bd0bce19241f7873506fe0ddc35f86a706021a8435285cb0b7a139c57b8be68c2b188c3de87b91aea179c3ee8649082618546be46bf8c461ee43de85e70c92104c3ee838906fe0c6c0e7461587120dfc49381ce858f0ffc1c9407393ea01cc2f38d7480e72d4c6b886bf00e6188c16387b90f6e0e241c2837f06ee282430c8d791afa1bb43b5876918ca47f430a890d23fd28265a882c70d7e28240ac87bb0f6e175c4578d7907161c3c6b484b717d91afe5a98d710d6e27d42f080730c460b1c3dd87b90f6e172c2e286bf0c3235f46b687690a8e1c6c2558d690932319c3328ba48d7f01cc5a886bf14221c6c5b68437001e459a508c9f50bc235b235fc9f50bc235b437787bb0f6e1c6c5b68bb918961ee43dd8bb714121adc0398623058e1ef43db85cb0b8a1da42a383ef0956193c5d281bb0d7e2ffa504c2c700e6188c18d8d2a93eb01cc31182c70bbd1f6648f87528b5f07640be448580521f3a1d4c87d072901ce1638b530b9e172c2e285bd07120e1492283a900e6188424285af035e1f641e685df0bce12ac4fa844722ce2cd45fc8b9893eb00245a845af890a01cc3108c308907300c8ff407380e635f21d4c073058e17a45be431b8bd2)))) (q (q (ReplayFast.packedGroup 6 0x24ea4bcc85f108125be6b4896d92da108c212910292db444c20f9108928b0edc6924941928a309c4bc493d87721c6c4cd493b810224dc49f8019127524e649e896f12da24e249ec97f127a01a44a0497f80ba25b44bf4d699dae3b3c20e8ed09ac306942f282d702e935660ae815b2109354624c8bfc9a9716543b187a69a87167c1ab87a69a73100c1c9496d80c2017c4b64d2b8a4611f268ac57b0241341e2bb812099f305dc169817299eb0ef41c94ccf8a0a13ba65dc00f217532de040801e995f0ffc4d64ca788de1a7a648cc43003d31f61db910698ef1c6c37b4c75872a128c7aa4c6981963d52633c173064e05d2632c1a502e531864248868989705640ae903e988f14243994c458b3e1ea2621c7e9110d26b61db8392931b167c96046f7931a269c37b89ac9883119c04b4c3f8196008261ec71b18772f9c2fd4c37876a0e5261ac54724b530c61d18c2d97ba02e2615c42307d91c0e16892bf0e661c0c5044c298ada1062613c01312c5307619180fb2475306e1668c0c81870d540618c0f8b3a0512421c84d108530361098321060d30162518394980706943084b1182ae054c6018c8f009e0e1c0ad837507060df48ff8ce302ae05440a98155000e002c0078cb319ee032c49b894b024a017c689895b16220402601c38702b60dd41c1837d23fe338c0ab8155000e002c6598cf717ff032c040893697fb2fd41cb4bf9916211ea5fbc3ff072d2fd68e7847c94af130c8ea4a2f860203fa4ddc15702a2055452b89bb00be28ba5f9c6b309192fc6325864d06562fbe2bc878897d7119433a82110d3d2fa61da85f9073e2f9e44888de97c711ac34f4be18b3a04fa5efc0bb07462f764078892977314145dbc59906112ed63cc870e97671ac411b4bb1869e165c07e8140975f187429483ec975b45ac8bb83a10dea05fa5d4c6b104692e9e0ad827b25992e96196923a97470b4493587330e062d4a5d0c70924d52e7e2848730973b141424084ea973318949174b9789c21aac246487b85b221ea542d21f0379279628b82db01b927164e2803d008227924e2ca85007e27125c8c21d01312d0e0cd85fb168605fa5c6c51723ed180630085de971717940b84b858a8e0fea5bec68f16da0d6c33e4b6d8d1e1a025b4c5c30b8216dc003800f09de13a43558b6516c615c42bb848e96cb15b42b9848e96c7014c0278215012d2d66347864c96af189c20883f896a7188466d407380e64a6a5a8c07324652cde03992708a7f01cc29f4b3580e6367247dc07316d1174e03988fa871b01cc91c430980e6174a183c073071909b6183836f061109ae136837904d52cce28d841b07f92c3e1ff8ae588360fe23dcc7b916512abe0728aae95b7008c3e74ad78d8e11f445788fc9577341423e491d923a1d4250fc3951433233c0b24a15831a05d2486c6b30921239e40580b491b312644f9482b90560e5a466ca71015a287a45dca65015e286243ec92f0f2d21de55d8b1701c63042439c54b0201215652f8adb01ce2b5a41fc3d9230d20ae0ac887c902f056c5ad4811833605f23dec15b09920a1c40b47bb84f6458a3dccc2301c62b1a3dbc029166901be3f9806e8e3b056438e4793a346059238ec6bb1056059235fc52508f9195e9118876888b11145bf4653875e0e5230ac4990729173e8d285cba336458a2e2c885072916f61ff8052856b0ad41ca44fb82b647148dc44838a920fea21fcb0515ea02c451443a78e722c3a1c5c41f259249521c4c49307290e1613f8cba86ff003c27740738e3a01ca1bbc19502f901ce6ac837700e60ee46b6437780e60ebc3de87bb16650a36128816480e701cc6b687bd0f76173c2e585e10c160f1414683ff087e194c2f087bd0f7618340c687b906fe185c32581bb06ed0dfe14683ff087e194c35f8d2a86ef499c695428d8f761ef42f0860d087e194c0c687b90c9e19240dd86171a56056446642238be230da039c28d1ac20e9c439838506fe285410f82230bda01cc3de87b907160ddc2418d7d09f6060c8b088550bd21e4c32592090711120e1bf8a1504461ef43dd87b90f6e1c442ed86ab0c9635f410f84fb18f20e266ba8d690f761ee4291838918421aec611437787160e9c439838506fe285410f82230f7a1eec3dc87b71aea0ddc38885db0d56192c6be8ae517c635a4110838918f213ea1c4c7bb0f721edc5ee8bdf11ce2f821bbc385043e0e9c439837f142a20441c5807307120ddc2418183117623940f54483870a0e9c439837f142a0e2c27d8d7c87170e9c439838506fe285410f828d00e61eec3db85c50b7a153c355885503121c421bfc21f02ba1eec3dc87b706fe0ddc16f830105fe1aa43b4870f0e22146c2a584b704e246f46b4438590e60e9c146807303a21eec3db838906fe0ddc1c5838511b20c0448686ad03da10fc3888b3704e20c6c20d84831b22306c6a144838c3a2ed46ac438587120e141bf83770cae243424186148caf0e241c2837f06ee48021c5c3a700e60e241c2837f06ee0e2c0f6890d24010e2e1d38873142a236441f828d00e61eec3db85c50b7a2cdc5a8843f0716060c486854f1b0a1c546c18523074a195a5a8cb37074e21cc50a88d9107e17b414680730b9e16f41c4838506fe0ddc22181e903620c6c356920091b301cc0e887bb0f6e0e241bb8d8d121a1ab40f68d4b087e) (q (ReplayFast.packedGroup 6 0x1fee0a881530206344a097c617230d04a60a883a5086a2bf42f78da2821b04a422f820b10f20db4086810f0ff2205452c812501a504a610581288257082c28182c9063a04ac094c12f025a04a41b687f9102a2b12095c31d0ad2117c1058503059221e42da812b024e1fec52c810b0fed4c7e0a88b0702a60d241a0816d26422f9297cc5cd02a20b141608ad515e61b6c43d4dc58b9a0e0c0a88935125a1e54377872f0d6e1b4c98f47918b9a16fc1c183750e0a1cc497c872e8ef705440a98337067a2be4990816c89e305440a980e3264205b40ab89d708be0c3c2e68383028e2d14398926b26262ca43b685ed0d6e37143bd8929125623c4463879109e14c862e685bf07060dd4383873125f249aa98fc77b16514c7621a91d0965b1ab411c870d16594c6e36d8ac0a63305440a980ed01ce1d0453c531782ae05444e8820b16112ab60a88153161603945564aaf82a2054c5574ac782ae05444e8845f08a62c243388b00943705440a98155143603945144ac594b2042c06942e582ae051c0a9815515522b1c56289cb14422b0c17282eb0f620b24105845f262b31cc47b8688964f2b140718b26a627038c2b48b28946305440a981551462038c51046578f660b2428186570e414c463ed87eaa61f02b415d9203026931660a881530e8e1cec3dc4b0d82a2054c39c8aaf955e2c32119c2a10d5a08d435682a10c4a1e64119871123da0b5c28485df0db23164399530d8d5a08e2119c2f322c20cac119530b8d6208e45d9835726130b2c1595307a5e6224c1cf53058412230c12586c50dea173a981c571247534de24c8d36a60315c45d247cb8f9611f297fc2f1046d4bf640c80f294a70ed452952fb85aa144406e52f98f4e2e643d5404b8096345297bc2d70db61cca04cc21501314bd60148002a5e7056c00152f18c3600ac97052ef8d5218843b94dbf9b7e149c90a52ed87f611841fe52eb8c421a8c3c08770a5d30dec1b980fd06094b9e462882ca5cb119434f52e38d4a0c6a970c42316d54b7e44d83eca59b126c1ca88832382492a964c5a30f4d4b0612f86a70dd54a8e62985490bba1242938c237059608e260dc34b02ee306c6034bb988c21abc5b286af24b62ee4247526787260f4c1cf524b893611f2904c6ab0a7a137418492b90919474631383fca3970be414e823896972004417413386760bbc8e5813287e3146c2e385bf241211d41f885510a9e2d2c0a9815124a235340a9800519ee054407f82df000e002469d92331aa933b60d2860e96970fc48fe4a5199da22a24efc3a323a211e21f8c3f107de28d491c800513be0fc420d92090a3647542618cf6946b055c0a9804e93bf277c91c80091aa9277e0ab815307e20fbc02744e993be005451a43f1a4e217349049267001200141c383f124960e0c00381b70ba20f2c2744a058f3219f2274c5cd08ea16fc2748cf71aaa130c1dc815702aa2814528801316954a6e2f39254a51b097c603527187e2492c6b5526985be0892933cb9324710fc60ab815307e2189c3ee804f24711f760ab8151070e0dd43ee807ca497492c2df920908ea178c2e3922f0bbe154c3539244a4c7131466a52558d4e177a929c0c7001a139a91cd239191d342626084c31a11492e1fc83ff2412146c6a88d72a48b05440a9837d06ea28ba91cc023196548ce261827b18a9482640e815702a635942a48d13004a323c209804ea403055c0a9804c903b20748fecd5d005632ca40ec81d02ae054c02791daa3f31c9437251e58d56177a8edcc8f239f009c6ae481d800e00241ff815702a617442e38419009a06ec0e5881d106222141c98c51876e355240ec38306fa0e1c1ba8d27244247fa088c1110262314440e51c987060e1c0dc51bd8b1e0d2409951b3815a33da8cac6a704691f363e68226a2d346348d18395013e05928b3c09d0136287a8b0c6b105e61daa884c4a31b8f0ef438d839518d217ea6e1c1cb02ed37061db87bc9b7f149c23f4dbb860e0bc41574db7826e23946dac0ff1b5f15c409046cb8c1a183c28982d70d961cbc35682689a8335041438d009b5b0b2c2f4817489e3082c22f868a89db13c42dc84ec9b570b341078183036d04f62d1814481871acc0618239027a0d3c0a184db1b55030e35983550186050c6d5c5970921367e293847c9b3b1c5c38884d30e6536462b885529ab307240e18306838f07040e383068123356400780909b1b126423d8d85a39e0e526c1c3570b361c343d54c69910a237a625c43707f102466ac8007012126563c0876a92fb18a4902493f8c4e10ec1fc4091989617a4625809102ba42ec6ac8c6902e606941e38c691ab2312c0b981a102ba069486083b9132a24fc1cf8889231a0b1c028493f9ab2312c0d0815d034a43041dc8995127e3af4030818512f926560ae8ebd012e119c4ca841f172642f26bfc7e3003d35f6261847a98d3072c625497f89460e540538805110d02460ae8e19189635640488ebd010242ec4bf8d7d02ea35fc0058fb323f231a449b4d7f9ab2057416a8f55126e032c6134d7d82ba42ec75e8e1918963564048897f034a0f1a048c091034235e610a8172932b11c423389949aeb119c6b8c593089135b620981cb00a135a62f281a51863072c0b94c2780163eca4f2c4c9186125fe6ac8c4b02ba020449f83b9218217940d28c0313ca) (ReplayFast.packedGroup 6 0x19543d4409d82ae05443fd809b01c6275c187815308b2117c43b8ac30c7e215401d8a8481371fec1c1815702a2051c0a985d1070e0dd40aa8b07149a27f40708127013a045457a87b30a06026c2f392eb0ef205b41a4858f021a307c1b485ed0d3e195430f812b182a2fac5c487c70bbe07f402e86a70fd64c3c4278a9b03c205e4156412b828e1fec0a88b0702ae27f40aa8a4d022a2bd43d98503013a03840a9809b0bce4bac3bc816d0692043460f858f024e114c02f810f04062dcc31e87b90ad2231c495877e821f1fac43c87db021e022a04dc155149a045457a85030f660274070815713fa054458387fb028e054c1be85c70136307c095810d18460d241a283410f1205b45c48a9b0c421d5400980151682302c3008daa8137054458387fb0b7e054c2e8838706ea026c1a4834502da2e24339869f06d71ea43d581618d522d4a04dc155149a045457a85030f66027409380e102ae27f40a381530ba20e1c1b485ed0d3e026c6398161125a2dcc01d8ca100aa18ec3dc85690efd026e0aa8a4d022a2bd428187b3024e03840ab89fd02a22c1c3fd814702a6080c0fe8b731712026c31f86730f7230440b685690efe11642c789f886d31ecc47987231846245c31e8c7304062dca08ac09d024e03840ab89fd02aa29343fd85cd0706051c98f8115190a1ccc2f687ad1046307a08ac7fb263e027409380e102ae27f40aa8a4d02a22c1c0a381530bce4bac3bc816d0f5e045460f820b021a31cc2d584fd125a305c3bf86d3184504562f39338813b049c070815713fa05545268151160e1fec0a3815306d60aec16482c115362bd45e4932102da163c08a86d50db61ee460b856909fa02743bf88f9125600ec01e88c716e621dc22f863f183d04560aa8a4d05922bd415d8a9b058a2d041b485cd07060df42e388bd1746307c3c481150f71049e0aa8a4d0b9a0df42e386b70cea308c3c4812705760b2454d8ba315e9049e2e386b702aa29342e68127013a158218ac6af0bbd049e0ab89fd062a2dcc10180e102aa29343fd8147024e16c42d5850315622bd4412931f06d9049e1be85c70d6e19d461187890c42055c4fe8155149a17342e880151816049c2b18c1700262d041e684ab0d5e1802093c15713fa0554526831516e6005460582030d6e03840a88b070ff617340a38ab11042209400988131682034c43d812715ea1ecc1b646758d6e055c4fe831516e6080c08a8c1f02aa29342e683830cea2bd4411c8bd267519d635b85cd0b8e1ae42b0c4b5182d0c5635b815713fa17341c1837d01361ee40b0820704162d0460f88bd15ea1aec2b08bc882c3026c3dc856902ae27f40a88b070b7e174408a8c1f0c7e304422c803d02c21f6c44e808b0812015c02e805f079e2e2460a8675088d05860ab89fd01361ee408a8c1f0c7e304401e8155149a0e0c1be882316e22f2413781cb191d04562b487b101c2055c4fe8155149a054458387fb0b9a0e0c0a381530256117c57a8733263e17b455088f711e231cc00982bb16822a6c43d9321181605b4280858f117d026e070815713fa0554526837d0b8e18f431886470f12190c60f8c11007a159c0b08823022a0c5404d8bc8862b0e0c1be91fb04d105860ab89fd08be082c2df85d10fb622744788a5908121a2402b8423079e19542238c1481c31fec0a88b0701c2055c4fe8155149a0e0c1be85c7070e0c6418a831d16e62f246118631002600540b08b4118161adc0b48c790f1206e4358860082c32dcc3188bc902ae27f40aa8a4d16220e0c1c38013002a2d0460587cf02d220c40dc81610c021b3c69a47ad8416117c3d646cd82aa054c51086a70d9a1b3c5608a99013e33923bcc5bf06ea1ea43d386a110c11dde22f89051541021e0a881530ff64bac3bc84a501ca4cdc0b685830f5e055c4e8855d14361adc0a386d3160613f404e8086894b1fec3bc8a1b25d61adc0ab8151028e054c4e18a67266e16140b687af0eee1b4c36a8aa7152a155c27e809f010f33cc294852719d212943118b2b1166322404388748eef05440a98a67069216140ab89c3143617341c18aaf161a156c3bb8923125224bc47887950dde1cc42f68aa115561814531c01314f91de697586b70ff617341c1815702a2054c0aa80e701da26f450b933702da1d1c2c1833d14c629e41888779124624a449788f10f2a1bbc39885ed154229d4302933d80262972531c15102aa054c50b86d30daa29bc5318b25813e33ca561c15102a62b0c0718b24940f1fec2e683830e6228c40ab86050c064cf40098019140d4cf60a881531502038c56a5339a67217341c1873102ae27f40aa8a4d0c0a4cee0098b40a67317441c386a10e4a218434f53378b7e0dd43d487a71843187c3e34af58ff62bd461047b98ff605440a987b8a66b17341c1837d0b8e027404d8269095e2f1a5f2d1ad02fd2c9e8d787fd0f7d2bd60a88153164d2a6e3fd815102a62f9457a80e515354cce31086411b314cc63b8876d0d5226325cdc5e10c421a3c66d932f0eaa1922507c15702a22c6c507805d17354cbe30f868f0cfd4cb635584dd09214cae30f8cdaa65310ec8e8532784161a22487c20b08be243a3b7c5030edd4c963c686fea647188c595c41307f52b162f187250c1520562f187250c191d061c1837d04d10e9e1d387410e762caa1d3c3a7160d))) (q (ReplayFast.packedGroup 6 0x2c3418e877f124624bc04d8365262e1e5c30286550d3d026e35b80850ff6020c07380e502a22c2c0438aaf063a15743bf892911e2248c49781530bce4bac3bc816d161a160c087815713a217341c1811506c61e5437787310bda181404d868d1611045635b80850ff6020c07380e502a22c2c0438aaf063a15743bf892d02a6179c975877902da1ebc087814718e604541a18a9a822b1ebc2f3815102aa28a40ab89d10b9a0e0c0a3838706ea00546398afd068e182456e873103061a8443081ec821f020c3fd808501ca054407381551452055c4e8809d80262b3a04dc45f08ba2c243018afc810b020c3fd80850136286c0ab815314c6270a04dc0830ff6055c0a8815302aa03b44de933d142d02163fd8083010a1734252887b0136055c0a98a1b13860054551409b81061fec0ab815102a6055407689bd142e0054534408582a2054c55680ed14ed020e04d809d0ff6054c55481571396082c561815302ae272c1038a8103fa2a4c1018a8902aa28841c185d1070e00540428083156e181c0dc81b70d3e072c0f48c86813b054c04d81551442055c4e58aa90ff60e0c1be8387013a043c18682e106162a2454c8631002600545408ab702d206e413786cd0c01043e0f081530136054453981571396049c02e8a930ff604b402b809d155203a419d815514422c441c18147070e004c00a8a81156e1f3c0878af50f660b2443787e1125e488c08a8621057606fc0b642bb82a60e1c1ba87950f2e1bcc32a8a9f030607ca0f0c1530136054453987fb013a2aa40748b1106fa171c0f04127813a054c04d8aa90ff6054453980e916220df42e3812703c31cd43c485e70ef205b43a29186824f054c04d8aa90ff6054453980e902aa28840ab89cb1622004c54087cf1062049c186830b1512058c54c81691a4d049e0aa81530136288404e81571396004c5408015156e043c57a82c90f662aa43fd815114e62c4407487cf06760e0c0a3838706da21bc3f08829125e488c08a8621024e06fe3aa8601026b0c6c0dc41278c42054c04d8aa902a229cc19d815514421fec1c1814706ea05b497787730b1e1ac409a930f01560abc54f411582aa054c04d8a2115022adc0878af50592140c46f8aa902a229cc19d87fb16220df42e387890d6e179c3bc872302da163c3cb92d50bf1043e0aa8153013628842e6887b25d61b543698a99164a2b0204ec15301362aa43fd815114e603a43dc809d0aca05540a98a2102ae272c070cb11002a490a04ec15301362aa43dc83110f6203840a88a7306760554510815713961fec0a3810f0e7605b404e8abf00be1634987876f153e4c8457a409d8e6a16fc1ba815102a61fec3dc809b15521cec0b687a70f5219542e68383013a19dc3e382e50e661c0466d410f82a6026c55483110f6203840a88a730676055451087fb0b9a0e0c0a3877d124624ac496892f18e60aec16482c1153e2bd454c932102da163c3ca88c70dde13f498d872e81c3054c04d8aa902a229cc19d81551442055c4e587fb0b9a051c2d985ad08b2117c229887715862afc31f862b0c761ee4545809d0efa24b463982c505760b245408a9f15ea1814381409d8ff616fc0a8815306ea1cd439d816d0ce21ea204dc7fb0136038c0a8815713ae28c4070810f013a0bac08a93130f72235400a8b13125223c419c8ae3066e2be40098ad51b5617b43038aa1158504563fd809b1462038c070810f013a1dec57a850302a2054c19e816d06722b8c19b8af902ae275c18785bf028e174408a8ac308be049c42a8647162e00f42b381bf11ea1fe444f88c7011610242108057079e2c6c33d8446837f055c0a889d708be0e1c1ba868d264e17c432a8ad50257060c0f6412788be00ec0de921f11da1a3400985ed1b562b5208ac15102ae275c0a9863b0c7a2c5c02a803d191d043e0ab81510ff6026c07189d702a61ed43d88ac3165218ec31e8b1700aa00f463f40e182ae05443fd809b01c6275c2df815306ea080c0fe820b10aa2b8c561862d0c7a038433987a90f560436354877081c3055c0a887fb0136038c4eb820b1586054c10188550c7a1ee43b683a71af502760a887fb0136038c1878a31028e054c1be85c7013a169c2d584f709fa140c2808b2316422bd4589879125f205b46398dc50e6a31643698788813b05443fd809b01c628c40a9809d05760b241608af915ea2bcc990816d01c21ee49898c5911aa24ac491892f021a16245918709140e13c4561410d82ae05443fd809b01c6275c0a388c708be1e5456186ef140d03862e6837d0b8e2d1436a92ef0f1102760ab81510ff6026c07189d7061e28c42e6814702a617443f58c7310e2212444e88f1125a47a400a8b13013a004c070810d10f24c4c2b388770c762b0c1e685ed0f5904363fd809b01c6054456a8b1302ae275c18785d1070e169408686891586181c34f810f0f721df41d386710ce62eec58d410f82ae05443fd809b01c6275c1878a3102a618f442a803b037e459c558410d8b4a015c0a887fb0136038c0ab89d70b7e054c2e883750caa109c58d844708920f3c31183a5164616240b687a90f561aa43b89333162e00f420440e1828e026c1878871013a31cc49687eb11e21f6c0ab81510ff6038c4eb85bf02a60dd4087808b0b4a00ec01e885510ee191c31f87b915861df49938735074e) (q (ReplayFast.packedGroup 6 0x18ac33993310f51026e04287b30ff6020c04380e701da05440aa8153142e140c04e8361011205b419b8a6506722984094811510960d940ab89bd028e0e1c1ba809b117e23c40938a6b025a215431e8a75121e043c070412d807e06f2093c09b02a2054c31d812714e904a60a8815306fa171c2ad85590aae29e45358a6f0c5e4ccc36e8788824f054c0ab8151137a0e1c1ba810f0d12038652e8655025502760a881530ff602240b680850106021c073815501da285c2818157137a1ecc2df8375013a23dc0708855061a080c08a85ad0ab6156453c8a6b0c7629d4344865526661ea208ac92d02a2051c0a985b50efa026c53c40e182a6055c0a889bd028e03842da845908be29ac31f8a7481c305440a98114813b02143fd8083010e039c0a8815502a603b450b82c902ae26f43d9814701c2215404e81158ab6156453c864714d502763fd815302a2020c04380ed028e02143d980e702ae26f40aa8a170592038442a808902da140c2df8375013a29e4318863d0c8629d448786551b321ea2070c30d040631ca04ec0850ff6020c04380e702a205540a980ed142e0b242818157137a1ecc0a383110efa31cc495820b0406231c53a885508b218fc5354089810a1fec041808701ce05440aa815301da285c164850302ae26f43d981470e8e160c19e808914f2156c188877d125624b44638c7308b2117c1018a6b14ea18fc42a4089810e0cf404185830e8e02143fd80e702a205540a980ed142e0b240ab89bd0f6617340a385d101121564535863b0c8e29d442a820b061a1eb463985ed0bde24d453487970f2a197437883c314da0e9453840898ff6020c04380e701da026c19e85830e8e02140a8815502a6285c28180ef0f662c440a3808914d21fb449788b70f2e1e5437786f114e2027423a852b0c36461a04ec15102a62c442e685bf09ce0e945368663230d026e0a9815702a226f422c845f14d618ec53a4089810e020c3fd80e702a205540a980ed142e055c00a89bc810f020c3fd815702a2286c04480e513a2005404187fb011203940a88153010e179c975877902da160c2ae80851436054457e815713a2140c3d985cd0ba2004c567809b079902263fd808314362c440ab815102a6270c53380eb002a02242ac92428113020c3fd815102a6299c58881571386286c07587cf002a004c04385e725d61de40b683490b0a1adc04282c90a061ecc0a38089013a245448b88c718e6116422f8aa5155618fc31d8a8a813b237c16485030f662c440a387230bf24b54487408982a6055c4e187fb0106286c00a8aa3002629f40a88a67010e179c975877902da0d242c280850a061ecc0a3820b040607f40448aab15062a343f688c70c0e18f442f892b155e2324093408782a6020c3fd808701ca03845418157138602745558585010a286c28187b30b9a051c2e88015154604545578647154a15649378776822b020c3fd808701ca054c50d81571386004c53e80e115060274555845f0416161404282c90a061ecc1c18147070e156c3bb85b5022a17b463981b9062e05a454a40e181061fec04380e501d6286c094855902a6055c07089c28253055c0a980830ff6021c07289c3013a2aac22f820b0b0a03ac0428a1b0592140c3d98b11028e004c48787770fda231c53e85ed10be04541b68313024e2a3432d9186824f020c3fd80eb010a286c1648b1107060e1c0db8dab0f9e05e454d8857015a08941444115810a1fec0418a1b0a06055c0a9808701ca270c04e8aab0f6616140a387770bda004c53e834506822a346d58a9a813b054c04187fb010e039450d809d14fa055c0a989c30b9a174400a8aa30c0e0f3204ec7fb010603940a981571386004c50d40878ff6020c50d815702a22744043809c821f17c4550408782a2055c4e887fb02a617441c38087262e080c0fe885515ba18fc57f8459024e043c339869e810f020c0a8815314ce15740ab89d1010a1fec50d82c90a061ecc0a3808702da160c00a8afd01360454093845908be114c57f8b09160218fc31d8beb10aa2abc56e83190efa0d1c95741278ff6020c0a8815302da04542c18a670aba021450d85030f6617342df8383028e0df42e3837502aa231c49588d5155e1e2431092ef0ee61ac435793350fee02ac15784eb087d04561be85c70e6a1e24586409b82a2055c4e881470bda181c08a4087810605440a98a670aba055c4e880850ff6286c28187b3028e021c04d85ed021e04563bb8b08821f16fc1ba868f06d5026e0a8815713a217340a385d1070e0454584869f01361954563867316021fb456e88a300c210ac00a8399021d04562df8383028e0e1c1ba890f0caa1eac3d486210d5204d2043c1510ff6020c50d80850b7e0dd428f85810afe2c04582808701362c2408a87ab0f521c2c310831b239104560a8815713a217342e88129002a043e1e58afc813717441c386710d3d021e0a8857f160a16a42df83750bda021c3468b090d1e1eac3d4870b16a5021e2f681510b022c04290815314ce157450d82c90a0616fc1be85c706ea23b447789fb244623543908aaf0dde1e24999898d17361eaa042c0830ff617340ab815102aa021407280e713a228a4585810f010e21ec00a8afc810f043c04187fb010a03940a880e7161615740a985d1070e1adc2f392eb0ef2021c0b68aaf0b06) (ReplayFast.packedGroup 6 0x934127811f823e06f2317c2511cc515ce2b5857307f5043e7648e990d82176c317810f114620fc47685cf0926128c47c848d09be394a47cc5db091a12dc2f08ec511ef0654369473791e622c448c46c19d9218bc74c810f1d7e3b2c75688ef050e178447b888711c223fc1cb83ff1d8a065438d817f256a1b0441a86870eea468c39b48f78faa23d60c9817e87cb146c1f248f3805a000a478c5e11d8923be0068e748853056421491988da70a1c0bf928b185d17f62ec85fc8b9f1b4c2e78efc8da7126436948ed9dce128c72f48d584924a522fec3c10bfa0c242ca867c9193146c1fd410f9d3218bc410810e918f164427748bd885e10341fc48b78fc622241d048a39e1e128c735489f97264c8c20d851b23a921ee44887e1915e0d061d182c188360ad68db83fc821f21ec2f088a3113e043c7818195076a0e5443f88c50681043e2f08ec10caa3b140ca83b50f2e1f8415a82c1049e0a0c08748a38bc22e4c20d876f11490ece2f088a3113e13041d988b3076a0b92459c4291ddd227e7878f05113e1e5a451c5e10bb2104c5c988a30836130478288ad876a2296699839490470edc2c0c39506ce0e82214c159104611ea1d9c4c102b246942eb882b2382224423c83b3250e0e8c2ac83b107a216042148cc3197e2292451c3fb07f2146c20d89de913f0944735487b9d763ae42f08eb5076a0e5444188cb233a094472c4829876a0baa3cac54708422ee41fe462f8c5e1e5474c8821105120fe3bd8eb8905320a42f085db0bb23afc7608ec5107e217c30e8ecd1d860e9c1d287038e0621de287848c90bf056442ac5d710872214162483f89ba3b0a414c5cf0bc23ab476088291d8a06540ac88370c3a1ddc7668397074e4b2c43f483782b220ac41f91c69053056425b847b114e46341cb87772331209641b847a9047229c8c68777072d208672d84a31d91204e40480b88fdb0e5c1ec847c8f7709243dd44b383261e4c42844b18966170425847959d92178431786551d5a3a643ca87ec8ff700b451547f982ca1af42fd47f7832a09240b247ed9d823b140ca83b50fc21e5c16082b5049e0cfc08747e1876a0ddc3edcc1307291b7636e86c68f731874766477787ae0f6c3e546dd919620ba32ec5230c3a471a317c65d0eee1ee43ed87e10dba1fb412485d91d7e10d41fc83ff0fee128c651862f1d851fde0c98abc8fdb3b9c666862f1df91f8665c8ed30c5e3b3a3edccad1d5e18bc75947b98cba3ab47648e991d7a09243ca85e10f5b3b143cbc195076a287a3cac4a31cb51e4625b82710e321c4a3bfc4a31cad1dee2518e588eef1ddc33a4779864a193a3bbc5cf0bb2104c1fd83f90a36106c23e88a90bc245dc1cf876f876a3b123adc3b70326287a3aac2ed0a4e3152208c41106111d1e2a980828e47092436645b1898616c2366c2ed0a4e264a32ec65d0d991b7674e8cab0c5e3a82369c4a31cc51a3618284130d191b362ed823524520a7436686311d851b362ec841307f61a3418285491d851a361bd832106461a262ec83f91882015233dc50b0759197632e86759d7e198e21a8b928cbb05b42e785b1098639d22d8c5d90b61195e1fc83fd07fe146c5fe45ad87f216b41fe46438a36354231ec8b11b3d18c62a393228c5f176421a84dd075a0fe45ab83fd08d24822315c51b0c030ffc1fd45cf8932126c73445b3893216c623d88a9114e45dc8c68397161e0e8a2d6c51b07fe3542087c1f9021d16ae30d92e08b5305742e7438582ba0e122d3c15d115916961a58dba8b0700ac6a4456382b24682096c203025915860a686568ab7057497a452b8bd6306a105c1590f9d022e105808a821b07fc08640878642021a290c2cd1b591406312920489fb002c5b4445f88be4c9a0dac5eb258106ce0da8381036513de3128a0489e31aac8e544a58c3e2db222ec5911739114e30f8b7c887f1794632442b805a2eba213c5e5180510863148b84874f1aa48f643a58d522ed21b6c56911a90cb62f48c3081370d4404d404b865a012a1b5c50f25ed0da62f48dc286cb0d74964413d86ba04f21b1c50917410d862398b9085b70b6c5c6434786a2352a1a2c6b304710d0e359823686830ed418bcbad0bf50c3e1ff83f885d71264172d2870982462a164c51b096e1242162c3bd07290b060ad83b502fe20f48b58891110a46c41cf83d307210aee347860c85130c7c137420782ca09241238e6883fb3994751828d1e0507a61b98381055507862af84088117117c0458a7b264d06fe26483a082db1ab41518234826b1a9c37441298ade1e22093c20d03d50456192875b0f11043e0ef884303790436330868a81c33b8c780841d1ddd02761078353030607aa04dc763011316543d440878ece0c02042c5cd070617441c39216810716fc0a8815306ea1fec041808701ce03b4044816d013a02142d285a90b0229b404d8a7906221df449488f101c21ea43d58621021903860a9815702a226f432a8671264e29d204dc15102a61fec044816d0106021c07680e702ae26f404d86210eaa4ccc2ef8a6b0c86215402a803f191d026e1be85c7013502761be85c70e6a4c6404dd3370f1102160a881530ff602240b680850106021c073815501da285c2818157137a1ecc2df814706ea02741b0833914c204a404d8a790efa24ac463845908be114c5358a7514da))))) (q (q (q (ReplayFast.packedGroup 6 0xccc18380d705ba06340b28831147f200c518c0cb014d0cce0e6833294572ef457680ad148528a62ec867d0c7228fa1e8cbc515d62f2454a8bc301ca0f4474748c78b62011c2ed848e8a67176c2ec867d0c6a1da2023c0db021e16c42d285e11d32243c04885db008e14cc0fa8a31118e270c286850f145229845328a2b1dce397c7748ee514c63b7a532ce831ca63a147408e7b14c7186c9824a619d9e28ac73b48c783ea243c4634a45910e0e52518c1f5121e12042c88bd309de3afc0708507076a2f32299c90f0bc2176c2998a31138617242dc85110886291452ec5d9028a04f41ac8684948b243c73a8a611d7e29141cd84c9143e06747824a45948a032c72d4a3f8792015233acbbf15d202bc51f413f8b2e04fa299c5e1090216442778507179a14cc1db8ee2808f036c08785b10b4a3a6448785db008e28c42b589c30b9217342dc85110a1e110c387813d14ba39d433a8a6197aa2bb40578a4294bb176c3898295054a09c41d28555149a0c1c04b81cd022e01541ff8397110e362c75e4a4d8bb21a4c0f286809463176c246404781b6043c2d885a50bc23a6448785d90902011c513c1f5118f19d45e947799d1e3a4c20e8e8c8ceb3b0475f841d1d8d14ce1e383bd1799011e2678591090219d40238779118e14d4299826c8ef31054348867d09ee1e7c18081cd0ef1011e267859109022f1c02385c30a6a15c41e1813f152e2f3457780e31d220ed474640478cea195446384150d2219f427b8bd7027a155404589f701fe011c08b87890c9d19d632a84430d22119c5eb808b13ed036e08785b10b4a3a642ed8b93264614f406d8a270ce927ee4fd8af1015a2912513c90f0bc213bc240850917b228847738ee90e363b8a06dc10f0b624c8c2988b930b4a14f42f08e99121e176c06d8675938617242248b930cea288620d8a1b876e229206dc481099e231c233846508c627dc5eb8bcd01b60ed475f48c787860c245e683bd198d16962f085db0686002c11a828f03aa26341a583470e5a286c4638bf313fa15ac28685c90b9a1a3449a85a51442289c5148ebf145639fc7408e7b076a10745e54a2b89923c1477a8f0b076a10744524a29979e2f6c5148bd4918f17842ed800b03aa286c11a828f0e5a26341a183470696231c24085c10b921734283868d126a16945108a2717b22f345e98a2981c20ed4773871b1dd1289e72d82511d9128862ec86930cf9286e74e8ea31ce23aa41da84c90b01281e16791f693f702cc0588a26938712344fd84908b4b0d2c18385a505e6270a346c5470a921a32502c3590289231e2ed800b03aa231c4c6490f921e39a41238ed8840f0594103890f1db127f65f9890d13f715ac25a49df899e0c224ebc805014d27460b285cb8b9620ba4e5c0ff0aa9270e2aa85b90b222bda4c6c90d091e141425a85b709dd24d622185930b322432497c1cd038a0c1a496c2c51dc524ae2cc844892471e2c38845b1821e003c2d8490f8492094472e45b18b623b0a459cbf5072916c60878e990b623afc2f0883710ab05642618d7d121e21544594915a496241645388a3a3464634461816510bf0e542fa86c490ab0ed46c245b19d7e043c2d88837801639d23bfc7990e211dee23d91a7017118be261847b115245dc31783a087cb0a7c11a41d5854208d2087c5db021e0754249877f0b9e07f40ac877b1d723c24779861b234a175c46b8907112222641f28ee7091a12dc26e84df1e1e3a0c14388f3264a3a5495b8f1087cb186c249841d243a0e7c25b838f07ca12223bdc4a310aa1dec41b84a302b2124c2ed8e67234a235c8cd8907091a12dc26e84df114605647308e53050e48b447993251cba39545658e6c906f128c41b88559cce186c73048378946056424985db1cce175c448848d096e397c90e8e608eff07f441f85cf0efe215441b84a31e12186442f48378c6220da42ac1590926176c42a8f09234a241c24684b709ba137c7878e83050e4c9442fc6311e2121560ac84930bb6128c73391a5120e123425b84dd09be39ac7298287264a18c4736477f8c621dfc41b84a31e12186478848379cce1864736477f82b2124c2ed85d71122123425b8b9308360e8c75f41fd8efe3a9a0eac1d5120a24540ea810f106e217c0ea810f106e241442a81590bc2235c419819303f921560ac8eb10c36178442a8eb4920b043c76348379d2e3a9474f815b0c36175c44285e1058a3a8a317c3b50bc23a8a0eac1d5021e3a643178ec70c32104c2108ecc8c5f178442f8ec487670edc1ca41d5821e3ab40ad81d5120a0ecc77d8efd1dda186c31743b3876620dc763891512460034741492382b6178446b8833001a39fc0ca828d1ca520de763891502b6176c41b91a511ae3bcc8cd87d50f763b4411a819325110ece1d98915106e3b02214c4c123310ece2148f091dca3a042f083b31e0205b43cb82491dad10a60ad8429121e245630d8ec0921f20dc8cc84c31dbd10a67788ee5098610a2482c15b1d4a3a8474f861b07b3175c46b8885238e0e5c1ec80028d8309448d285d711ae232c44288330d8a0e54360828c91f320c40b241d59d5a3a640ea8ec28c5f46942eb88d71196221441983950c5e1b140b286c18bea178477c41d59d92043c76385e12646146c23e88a9114e45ac8d18ec5196a32c40ca837702ca05fc0b181d5067e) (q (ReplayFast.packedGroup 6 0x307e075847e983743dc2f190ee982f434c2f190ce982b1c4c1ab8c44982309fc9924c0b8772032c0cd80209807127423e4bf5805a107c97a92de85a30b443994beb898623625edc41f23b2244a1efc4c307bd2f6686085e321890f7e2eb8891115e294423f83df230d22fe44e88be8bef1ed43d985f697af2ba41134bd5898624625e9c49923312eee5dd85e50bd645225e7c3b50da12f2e2f485e720952f262f085e721e12f1e2f090da978b179c2f08f8c978745f43684bbfa08e178c82546bf89321afa5dec7990ed50b3e16780d4976f12645db4bbba0da178c8344bb789463d6a5dac2471eb12ebe2f285eb21e12c2e0928b0a974b30cc0df4ba38946228a5d0c41b24ed2e765618195106a468c5814b9b8bc238825c8c5e71c492bae5758716964f00940ac8251164d2e360128002959f126c5674b898da22abc444851b231a0b1c1fd4b85893612646f04b7d8c56169a5b9cb6700060ffc458927907f52dc624e8d7c96db09241238f6096d3126461b4b57804a1f3a5a5c7bb168b46b4561406d8fe601b25a0c85704492cae8f9839e9653132413f8bde964b16542a94b239f2a29e47964b218bc2403a58dc5e121c92c5e9688b02962706dc0b74b0d8926286a585c4c901752c2641e9164960f1ca45584b058a9a0ff2581c24702c92c061238aff84f62bf60c98af9a5a2059257bc029230d2a961ff8aa495cb0ffc572839e95eb0ed44498887073e2c3c25e4aa78a8e0ffc5534af395863cba578c7190bf52bb60ca81648cc71304331487b898209f40bf887b10792b0e0ca8ac295d71e2c3354663a52a214c331885695d3481c4294ae38a36264a56ec2c707f12b568db83fa959f12647c64ac7831a4aa2561c27b02fd2b0611d8164957f224c458834085830b041ce4ab784fa31aa558c4d507492abe26191d30da12ab682b819b205d1fe60ce87f894f3032c53c48b3893222ca555c8a918aa2024554c0e901752a9e1fe8aa58836351a551c49b048e2af2549c251093a2a4a550c24b014d248642c8920953f22c423e4a9b833a23e610588f8953334141464a958196094424e819d1527029c5a5828c951b0edc6024a8b90660a3239bc4c30e6d2a261db8a8389321b4a540c3b709361b4a53ec3b7073d29ee1dc92c714cd29e61db897e94ef12643e5c525005a1f2a53ac5270c32471a539c49b1ead29c624d8a6f833a032c1de82c518860082534c2a10e25299e1dc819d187d294626183a29487126424d8f7a922b130c5288d7c921f126424d8f6091e3106c45247c18f820b12440d285110120fe24d87e1876a1b4e1ca83670da3130c1d046898936396a331d1770fc116c6368876a8af714142564479809a01442bd923a808f16c40078046882f105c18443d18b264af2133c02d1d1507f61ff882a808f16c42ed8267008e124c24684b709ba137c0fe883f11e206547658e750da63b22023c04704763a647568193143e0ef447842678b9e011c2d882671d323ab40ac85e10476064c50f8abd02ca20c48d188af04120f441eb83bd0bc211f477c43d1877a3bba133c5cf0bc2198c991823b1d323ab4344819302ca20b4418916b110a22bc23c800d02fe09c413383d1050e243a133c5db0e2e1c4c04d82d70472099a23cd3230a3612dc23c8ec291db3bcc24c8eec8f5b3ae424c8eb28ef301346d280528b63011c2d887ac8edf0b5c399462f8c9e0f2402845b18bc218bc2ed85b10926123425b823b03fa23b41db83a11112468c0b28e5b033a128c78145b18b623afa346c3bd122916c6317868d0bc209ac0058e9902b216c43bc826f05960d144c682fd1d163b043b78a42931b1ee476047798bb60dbc194831f068a09c41508779131a03fc2a08144922b067450f468d8c5e1a24991826b04de0dc4147868d06891a26209837b0652073434448ad863e0d12208c329064e10441bd8329064e025c02648558a0a12d2317c5cf0c5d1b063f388308c5f3afc2f08915001618bc0ac88551dfa398c77c88ad1dda0ed436083e107a6490a42ac8551ce918be750862f1ce1298e150818a922b4c8c28d8b930836178411d8a631d3a3b9c7708ee3122a397a531ca63115b22b477c48219afa0edc6c247ad90423afc3d6804687530ed41d44a6598de0e7a3bfc5db0efd1eb674c85e104761eb47564a63876e22ca530c2a324ad29768dd847a949b0edc50f40479042011a521c02d11e6461c449888724cd28ae44983a094533b9c24c8ee0944f0d6c388441180a611b4026440d881a1042087cba500a1011e087800f008d243e1628f048ebb1d7419287888ef305642f08e751d163b044798ec91d8a3b2c48584c9185d16c60ac85d70b4b22141d943d19d0639fc74282dd833a371a073cec10c363b1a06dc3fd25da2eda023c10f0016043c2d885a51d32176c06d804705ba039c24841c5a2c602c405340e7921e17842ed8a270a0a0ccc25a8b650aee15d40e2869f0c9e06ec0b38831105e200c8cd8ebd044a0b7c0828be103ea0f4473a8e5b0152029c75e80c922c609c40568a2b15e6039c3bc41c5838a01541e4864e85bb011c2d885db05ba1242463c5b70b7212d2199c5c30b9212d216ec10f0b62011c06d85a51d32243c2ed85d9118e141425a85b70b86171c5b285770aea13bc2218a5d16a20b7413687990ed10b765268e751cb628a4386879f0e0a) (ReplayFast.packedGroup 6 0x1c3c165902e8f5b126423a90a500121eb490bc029243d300630c852702ba300253ad38314ea438c0ae90d70012485c458888711ae492c1cb86170c554e0e7b28a7582ba29d29c0c00f267d4dfe97a8ecca3f31a848fc52138f02484a5c0c4c1170224c29bec68f0c152b964488ae4a6f7094498c537991e224c29bbc7cb21c147ce31486a323e54dd606480c69703106c5c04a5d898229723afc3fd0ebe19f256ac3ff15a94dc63ba9370a6e722c44438499186d4dc60dd8650a6df1a8c977536d89864db41f083e314ad4db60ae917f07ba169a679c62919e52c163148b04a6d709ec0ae84c3234a175c8c38c090b52202c448830b017629442c68065026548d63b5890324694da640580ed01754d9e1da8b8895d3130c13f930f155603bc0758ae925392aae2618aab08fd415e11d91ae8ccb20f448490d10cca459252eca5d08f622a4458916b10b2415c94a486590ca0bba9b2c7190c2148f613d923ca6c7052c9b150578476088482b5363829a029252ec4c114ba2d829b0c5050e25217e311904290a305d40bb81a3038d159e31190ca8ac3009c70d41498292053405a44bf8496217c6d841c58936092c67f81c51b6212fc42b88511006221446180a9014e0e54362856708aa15829afc7af0f621d3269fc80f0faa34fa627c4c508fe1d243a18c4f044d4d76260847aa6b710ec25253598a364c8a9abcf0d0c363bda9aac38f07360f9a9a9c02d0a4a169a554c80b15514d46313881ea42b48547a2534fa09a0da4713534d8c4624929a5c43b1261247648e93498d421c943715347a5e629129a2cb931c014d0e86b93418c3a432a99fd0d70c32434299ec4c30a4610748ea533b907a16ba814c4c52375307e60f87cea047408c30e9028a67318748ae51298c3618748945337804e37e299ac219012d4cce2cd87a28a73188c29c477b8936032c3bd53318a46492a993c15b1f554c8630d90c2a63f18747e1531b8d1e183a8f9c78123e54c66251919ca37b0da41968c498476063462442438c36439a066c27b02ba131423d88a9116220248b5890310b2000c91280b9241a05fc37f9295253a052419d80cd00c607ec3d791bd0486480a60fc4c5183d4c5e1ae87aa983f20344578c1e8ccb199437f5313898a126452e922ca3e71bac372857323e54c3e262827f02ba47742d3880b233602ec076929ca37718648dd4385898a09fc0ae8384a60b1a8c5a952f982ba2e9c3e68b672486169c0cb819905ce0b841dd899f897e267a464c8c924953e6e3c08f9b25d524c624d893107f14bde24d8437189624c61fe83ff0a3624c2977c7810dd54b8676689271d914b7e13e91b8a2f745ec8dc52d5804637a2498c93124954b460e884a49b2309ec6c852cb819602e2964c55101054b1e84a8619211d4b06876861921cd3bb601680291dd94ad686c861d21d94abe2b78648a50b049407b5279893249de0ae87caa4df438c30c90dca4470fec041840f06111f360ae87cc9e13410c7849088a43f05748c991dd0b4e321640c919b1909408e30d8619204514e621684330612103c29c83fa96b7057413d819316b5485e2ad8ecc8e4712643915215848e482624d86cca40f12648e348b38a4e22ca3a3c3750b8e0df41818746a3f718647e14fe99fd2187430c8fd49fd33f6430d8fe8a3e7143c256471f8f561da203ac0750e3d47b62cd87a8a3d73eac13f90929df709fc77d43158c4a0c522e5c5cb1605307e60f9224a3d300a409291c523b9476687d86a321ed0e1662a85a9070a124c4c8486b8a5e21ac17751d384e2031a48ec7751239472e29382ed18ff00a40928c7f23b9305660a870e904b48342628824a393131413f815d234a302440591c1244a03b423f46e98e321ba26c8c8a9116245ac42c817f12664a5269fd225241a018c001499f892e125443c49918e3234fa4b5c971132203b4071899f1b2225aa8e2c80b017546ee8d28907264931e624c8c78a36f18a41fe51ad898a297494e51a780563ab20e2c49b0389468601580271b99462e35091898e4a1ba26e9cd511ba545f611d80a6a2e70ef40cd82c5188630fa8b3c7250e1d071612581c4a2931ac48f550638c5247ea82bca1502fd40be1ab82aaa00b0574784d1c51e113e6e3b48f2f86a21eaa787c02b1d853c2613d85a9126605fa781c2d7173d2bde0ad8af69dfb00b48c34efb9f3609ec80242c7875e0b1a774c2ed209d3b9631483149dc309ec8c44edf8bc2433a76cc24b20c53b5e42888c323393ace24d87c09b3305640ca8d989d5f0b7c1134ea784f645ca750c1d900e1217e429885710a245ac44288c310be05fa3e6c27b0f993a561de924287130ebc1c44e93849616a2747c4a31ee9105e20a84169cd3179c7254dc58bc238f26e1c4a3235d36ee30d88d69b5b0ef461f4dab833a2c0a6d2c4dd074d36668bd85ae9b17056457b4d85833a20c45814d7d8a9a4c8a6a5c403072d35260238dd28fdb221445787ec910322041cb4d3382b2461a682c61b0bad33ce2a683fa99ab149c8e344458c321112666c5e721a5228e12488a2996318ac9254cab907a05fa650c1591e7132260149242990b03dc059822698ff206c07b41c599aa0e5c443880510b2071263cc4c504fe29265248c2e98cb0d4c0f54c59824a485423e4c55898a466261bc397186718ac23e4c3184f646e2611c2ed21ad))) (q (ReplayFast.packedGroup 6 0x43d48788bc90d524bba25fc4bf211203a487044bf933e422407790db04f628a482184bf21be249c2f58adc897f126425f8f5894532e747ac499fa112438c1768c5925b2387430b87c70cca28a248cc0ef133e2f5c3c882df05da433c86a90d7098a09fc63c891921a622a431087810d4648d24cfc15d133e00a42ad875111622f5c29287910d7e0b7c86b90d30b561aa43c08621177a4342600c7810ed1267e391899e97af04bc865499f825e03bc0ae90cb005a14943c882e705c2421c8678d571aa624845d392f90f964d4c15f81970802267a5b9c15d1dc11e46292802d02ba4d4c8c98c8523b916c69308c13058904be2d8800f025d1dfe1de819d196d04be3bf812f00523afa097c15d025e29cc0ae8b728eff001c2d8c5b10efe1e440048b7d17774c3c8494791a10e1dfe2d880ef01d2435487980091d9600a45eb45b182ba1dfc3c885b117761764004902d0bd63ab4014855b1162424424c8c3316cd2eee2d8879112fa00247568751212916c63c8877f01de2eec0048c1f0b6230040ae87c322d617a461bce991862412260fcae917ae300601485e91d312f5e0cd8ba6977725f43bf879116ae00a45dd84350c4e0ff41fc80090a360ffc6a8881f1d912eee0048ecd1d8e0bb496d4b578f9a24845d389331dd12ba6762875121e91e463c8877f0bd241023c8d0870efe410447680250f2123b64908933174d1e463328e1a8eff2ba45dd80090efe3ab42ad88b111fe00a42ed815d23ba466c3c885e7212116c62ec80090bb616c23bfc5d9001223b45ab45b1886a1e6427b8685042207ac1b88353069a36742d8877e96af057c0ae8bc91586065441e8ba716ae00a42f38d489777421c57485d911da3332574c97d15d12df60148eac968b2e747ab4ae981de2ba45a2909501de48545a2cb4521ea06545d3802900123b325a2c27b05da1d441138853001245ac5618ec495d303bc86b82ed210e09ec1138b45219d199613d91bc81df03bc3328ae915023d8a077c66502ba1cdc0778aab95023d62077c5e101dd29de5408f6093e72df464440ef8cca25f49a680ee8d9b2a2482540ef95120edc87f8527155d03ae261827b0d9a2aac07780eb17ad1b3613d84c302ba47742d393690f991996332800f0d991d560ae90fd14ee43823a8c15d23951b360ae86cd098a09fc8f486650e47001c75f46cd8d9a4352332c7230d9a19943a884c501d21d549a990888eab248c07484c504fe1d5484a40e9898a057460f930f10ae4a7407480ef101222a423f4751a126178c3a890e1180200b424989210f9a08ec176936f22011d463a89101124718a4917475182ba149c1768c7f00123b2a332c7230d9a4354262827f0eaa435c5cc90d5210e09fc262815d183e19948e4472392461d4424c87230d9a17b493b89f31802131413f8cff1eb127ce24c815d0c522eec262827f235a11ec4f991e911520ffc4048c4b01d23ab2600c15d26ed2eee849827b038a3d8a476c49911d9248e3a884990d9a435426291ad08f622a4843880901d34894074930e8ea31b3486990fd02ba131413f91e900123b22391c4750d9a087c35a87230ea2126493c89230bca177c30b862321c6057466a49239dd246b482647238d9a1d44391931322011d4636690fd098a09fc3aa90fe8d9b05845dd800f0d9a149401692791246178c35092770926126c8c48751047624847a94923a4ee248c24d8f909247149401689228ea318743a84bbb8d9a149401683cf24f22eec9a192770926435c3a8c5e305da1d425ddd13f12470bb490f492182ba3a9a366c6cd0c26248400789230bda30042f28bbb206609ec37781c51e7d300649186a90bbe2b7630b815d1e11248e00785ed178e1aa42ef861716b64222490c6cd0c26432a3c8c49904921b1423d879122c5184e2f0897c85570aac1668612923b22c44438c3691db1eec42b87ad910a22bc61b46cd8d9a1eb48718627124a435c476849921fd23b6004815d11564dfc45848ab886a11f428d91d08e9f365445346cd8bc20bb429387ad124223b435086cd09261d4430b85de8d9b1c9435082ed0a4e367c36688ab116208ec8f0885923f2089c3ba827112461d3a476cadd11da29d448e80071d8123b6176815d08ea300424c90ab04f6089c42b8009090a23b2600c2ed1b3e24744588859044e09ec0048eb094530bb4514849921561f3401480091de528a60048a2895bb44cc24c86cd04963dca490c627103e248400780091802126456e827b21212b7621a862705da1d5411384b710ae0eb444283af15b930061768d9f0d9a24744588859044e09ec75c824b1cb128a61768d9f123a22c442c822704f63a5c3918eb892430bb429384751242001c600921714513006366891d1dce092c72f49219802248262cc0250f99300652182ed02ba367c36688b1047621641b4822704f62e34707492185da248413d822710ae22bc5218d9e8f5b17843d64a75893612647c14921a0621c8c85247ad8f5a43ec3d68921001e4342490c2ed0a4e2484249849921ee1d4430b892492430bb46cf88b110b2089c13d908e923b0bb4293802918b11eb653a849b1eca1eb453a47518d4246249a4823b0eea089449087508f5b1eb400787ad05da149c24c849302ba001c63f8619123a3b9a3d6c2ed0c324b6429384930156087c60084b70f5a1a8439291890e26) (q (ReplayFast.packedGroup 6 0x3ace35382369d4f066c88449fb98b20d0c0ba817705220a6c606467593f619d274bc56b0b2a0c2272cc1e5034e062a6cfc029250936766ce8ffb1fee148c7fa4d9da0f214a429390669b2b1acc24888551b231acc247486b8ae621aa6abc56d07de15526a4c257052631624c7c5e90c95260612f85eb02e125ce5cb84e1054605b437bd2fb018d1bc637b86f10dea263a4a1c973130201744a14cff8d5a0a8438b4cd5868a4c241a14c85990a4a447a54c858946126c8594c7981fe316e1aa823897f30c2c5fc4c598d6608d2627c4730d3d30de35686b10f49306e2bb923a97f30afc4374bd386f648ea04ac21d01292ef64af898b015a25ca5abc6a704be2ba611a852b8a5608da50cc7e3032645a401049f38d4a123a339c7250d42001c0c481850e222054339835b042207c24cfd16310a645dc0df48d3834a17940ba470b8c5a10fa272c04f08ce01dc5b140e9896e17941cc859b11a61c2c38684e51f56032c0748b5310c21ea2074c35d06a208e4842847b01d2229c7fe87fd014a042407f48d38b361e2c25b9093133e11ec454890311a61eac37f8351001a4c2c8f5908491a7166c23a88d2933f166c23a87a311a7234c2838509115717849be43a982b20ea2435c50501b5216e1dc8c5a8f97009c20183ea8e97148c30e874a8f5b126c7a2458da122128c7a2449794320e4a227c15b004645ea19dc1d9218509562f19254833317942ef40cd82b603340cc86170bb2235c2eb87d511222b0c5e790050c4e2ef48204199819a4d9c0cc81970bd223b20ccc197019a09ec0cc819b077a498441e87e7110a199400f83930066386a0ccc0cd04f6002493087d5123a126c3328198844f0ef49308c4b107a0ffc96b41998f9637620cbc0cd04f6056c1138921000647743e68ba716e60c2c4058195032e066419c81491a5221c448e885b0932126c12a4227819a089c19d8b4520810cee066827b086a0ff41fc851b07fe2d5c41e9260844f03341138b4b0932195c48e8c37047b10dc8204227819a09ec075815b047a410480490d3158620ec8b5919b2362089c99f82df0a9a4baa11ec0cd01d6056c11e8009089e235c19d8ff31d322ba41c2433b82b6033446b861908ea0cea227c7d5158630da19dc27b032a2e744e88f611eca08ec15ac5e723e508f60669049173a3d7a0e2c4371609033611e80cd056a185c0ad84c317a6235c3ea885903890ad62618abf0faa216415a830f876e465a15ac499038b2ebc91e40cd819a08f42ec86172009060603c8106819b03ac0c081c5019a03ac0c0833b038b10d4187823d175e10d40e284c51b220ad20e2c43503890c3e24c88ab114e46341878396838b24c47b0881f1ec50606075818106760336066827b038a3d5a19dd0cf133e03360668f568303002413d818109320cec22791b90f5a20f2227c0eb089e033472d444f84f6071472d433b830212640ad8ec70676131469f8bf8867709ec0e28f5e830308f40af827b01d6056c1e7844f0b1a46e40ec883d107645ac0c08b73101a22bc8cd91b10046458c30c823b061617a419d84c5269e177c350886b21e10cee19d849708f521ae492897d21fd16367628ec9124a4b848148eca889f09ec0ad90ef1d8e43dc60d89250bbe43e48ec8d3f1162313c46b43858046380219dc0bb08fe0cec2c2886a819b126c066423d84f603ac0ad89f30986316430b85d90bba2f4c11e904720960e142d49199209a08ec249918a847b130c13d815b11ae16a48d8936b1812466440787d5048208f4123917705d2125c24a80bb029245940bf83a3074207ec227858d19c221e262cc9f318b2130c13d80eb157e203c42c80bb044e048c16f8ff3020e146c62ec3b7155d30de3ea8c3698b3130c13d83b7032631aa023c031008d31260ad8eb297b700ac5ed46cb8bb61b2a619c3cf2045307e00484108f2b18a43ca4bd78bc647e25e5c5e326912eee35581d484cf00ac133410d88a2043215dc5e1057522f631388bc93e727cc0ae90411776185c31388d7177b1f540048c36977703bc0048bbb086a0ff41fc851b1fe6349c8238e990a8a26541d684b70b4e008c9a24bbb81de00240ae8ff31d32412461b81d90faa2dcc0118e0111ae2ba630c8d7d209d27ce51489f304f6064c574843507fa0fe428d83ff19562d5e44288af07262d5c23f467b8a2a19ea5abc4b7075e0eb2574c27b03262744123824902ba05fc8b591b11ebe08ec23a861917923d848f98f6495bb008c7644a2984f6064c2d589d093e7185c5ad499fa1aa24948694995878223ea48cc51b020d1f2e0118e5a8b57091c7ab40ef81d203ac2d580eb01d203bc0ae873721b516ae1da883f155e14947ac40eb81d2130c0ae85ab01d51e460148ec481d703ac07484c301de05740038ec515d20edc014862913e51d561238f5c81d703a4261815d01d616ae1da8bcf14a62abc44486170a36463430084bc81d703bc07480eb211904be0bb8c4902e503a60978919001e03a225fc6a30c422822074c4bf005a16ac5dd84bf0b561e44176802d01de057407488f30eaa1f0c87991011b7645ac87c8ac318ba41322d5c79105da0b7c292802d02ba1f2c84a86a924ee1264848899f0b56423c31287991329267e0048eac8f971e44176802d01de057449087cb0f8608ec249849922d6267c56191871796185c9028b56933f) (ReplayFast.packedGroup 6 0xcd41a882f7069e0d3406587111ffa253c4a889691296182430281f9024a25644b181db08b6197c42688eb0d15000604882db162205641f2902f02d600040d281a700163e74050830705320d1417b834f000e3fcc74c81251296032c65040a182b200040d2800f2082069c0058f9d205e0f94048869d209a13240c4820d068631641c68ca10196257c4a489530a0a02844ae420d81220564195825d1942412c065895f12ce142428289650d7225720c4c15900020694007904100163e74048869d209a13241f286b31942032c4af84ef0b22166c4b0896903120c7c0c38238831302440ac834310ea0c94827873912cd0006007887702b202445888215205e0004183869d209a002c7ce9041041a41240c480071d321094456818b04e242aa456c0910d660c7c650823904e2032c4f2469d854222b45dd420d8122078e359932a8313024410a8a0d000321dc04883e502b2000434e81d1041a07940f1821120923a640c48c592576002c8208f9d084a24ac8268673127a17845f8860f0c460ebc0fa8b2b130e02b44ad493d81221acc5a9492b884a02440ac800118ae22348f78c2500e22dfc89f418983121a7643b809102b2002c531818b1f3a4134003800f04e23a6482084c90bc224f434a869d043a41242128bdf024624e44958942927b1324307860d075e1c645d24877812208548178b110bca2d5c0b98c6702ea0c1c039821714c6062c30782130c19085614c88770689084e289926a82d70b6c109809102d606844d3820d14c608541b98b11205e071c27e83e5000e2d5c899893c93531654486493d927a251a4d3c16b03423b9a4c5c90d1b2214142cc84ee92ff3efc7128ec917fe3d8249ec93d07e61c6c762893b1c4125ee4d3898b0de626a24a3cecb1276389a49ece2512763b221f9c965128e004c4bd437f8016062c150837e82d705ac0488c5906862c44817834b060e0c840c3816e82d740bc04886b3162208ec12f825b060e0a64908834505ee0d3c1a6800b127a17042e485b907e614146c8855502d6001c04b89391cea3b147648e5b077a032c4bf43f3927a16e42e485c1162240bc048825b060e0a641a2834d069e0bdc1a8921104be13f45cf86b3121a1554623816b87e6062c0b585de988f001c04b89391d8a3b2c63b8ec8927b024412f86b313860244588902f04b60c1c14c8345069e002c1a6800f04be13f45cf84ef0b76166400383cb012e24e47628ecb1d9224f475f4b9fa05e02443598b1105422eec388834504b60d4418344fd8d66141c5dd836b04be311c5f9421385b640bc04886b31622084c28382a1177613f41a2831f060e06e443bc34d0315141e3988b9f10ed13f61bd8373012205642ea82a117760d141b58007001e36445f98e992082146c25b850917b61dbc82186d912fa1524182421382b2411c16d902f01221acc58885d50a0e0a845dd87110e260d143c584b709c2133c26e831f06a2410418380071d3204f41dc83a1111222343f18c250426062c0e881e520921094335421382b2001c74c8b11031a083c1098219003e24e40408e0109fa014423092408a0f056416d904d208e0f94005800f1f3a410483384c9031a32840ac800f2082411c1dc800b1f3a032c83c89590a0e257a89fd04f024a495c7f95133801e0f1a4bac71b12e944260079040a15713240488159084a0e8c5ef888f024a241c7f993251596413a852c7ab1756166c486506789920ee41d088890fc630fc650502f87ca0244359828f18b240bc005809104ae32840ac82d305ae3e74833907982b2411c007904101960ee44b2894d12b217c41e5846f12c5419e0ac809104ae3e748238ca104b2412c16982d7051e032c0ac8965129a17d438d8959209a141c389502f81220a3c62c82d305ae0e041b8818b000e0aec0f843e581220f94147902985aa31624cbc50b0a22123245cc71b134d0f9600580d485b702440ac904507ca3d6c12d825f04ae056c8458b1111723ee406a80cb05b606840d28307132e0a643568ff520470d4411c4ff58d5a1c4467f8f098a121dba4c2c239069a01cc77343e582b241140ad908b012226140d18f0907ca1a9c7fa498582b241140ad908b012226141478ff782ea176c11a4f099f723d6c78480d50196254a4c2c159208a3c240ad908b0122301c0ba90e90bb6179411a90e5054243ac396871b13093c26784823b1feb0564822815b211602447ad82db034a068c45c8fb901aa032c4cb8f538d5a07524cbd0e521d243ac396871b12c922e60ad800b21151456606817685b73c2445c815b211612c44bb800b1f723d6c0ac904502b6422c065895d05b6035c4d18515084e265c2fa90e49e1305648228ef3812231c65888b5695d302443538b1115d122e67ad84a302b241140488b1116ae43a2086c661021a07fc63842658a0a15d4184414386a60d341b8836f04de099435382388283050400281428dc709a413286a50bd61b8a129c2b70442094a43ac2f3176514be43a88b90a5d3b9e2f481729b5f084c0e7409588e60252655cadb195514ae353825f0a552286194812090970ca468344a9824236bc2bb8d9088af12a44f94205832a05641da8d4717d20e7c452888922ee157c8d1816506264c1c01c820507b646c2102c457040a1024450884b03793b8630f869317e13ae6930819b249a36b255bc4c1156d)))) (q (q (ReplayFast.packedGroup 6 0x5ae0d2843f0c7e1b2a0a0c15b1e8a3284000847501222c440a0820d1ec605ac16d8299045e3acc7b084b1121e268c38d8f5d034a35645c5422f845e0f947b0422f85b60244117820d02b63d1414c816b0282328458885eb189a0c9418381a11ab205c21f2c20d1ec600040ad8f4501220b6c14f8f19098a11d435b849909620e364ce8349801e13b216dc20d02d63d8c00084750122175411a8ba904621a9c7b282df1ec212c448789a31306262435d86f50de611ec8f1874c841b056c7a28f53012105ae0a0815b1e8a328457488d30e5905060ad8f451942024414781a31fed0376378897a81430ee42fd8be70741000604882db02b60564000902d0142095c2908c588143056c0008159205a02440508c7121210286106823b02b600040b584930142423406e814121260a2e8ce884311f9050616d8091054613840a08344841b00040ad8159205a2c4406e82db012217a44fd416b81ba056c00080a1211a0564816809105b61acc5f98b97096e137c2839087076a0e84444918d072a04d42c640dd82b60564000902d01220b6c359932701ba31641a2823b04be42447a2815d094608346c88bf3131225745d8828b015a05aa106c00102b642447a284a30142423404882db0d6608341d7850d072a270c441828b11964674849420d80024c9c0ad80a1066a423206ec00101ba024416d82b3041a24346c88493051508360ad800101ba0acc7a28159205a0b6c048820d0e12120414584a3212204d612f85eb0269083604882db0d6612340ad8001041a3d1499380a1211a05648168b110a56270c286833581960ef44ac428b82b60004050908d05b612dc26e9087042b0ed42c0420d81220b6c359815c821b100c44040dd85b60244359810d132e0372086c09105b607dc1b9815b000202848468159205a1acc588810d264e25cc5ab800d000a424c28381b72122421c38d83f30772025c238899a821b056c000810d1e8907de359834f18b505ae0ad80010142423404882db0d66424c2838974821b0dcc00080a1019606dc0ad800102b240b4196836f00020b6c048815b1c1a04342548948821b000404882db0d66056c084810b1ffa0bdc63c40a182b60564000902d01220b6c35980a1046e08e412b825b1e8a0434843800d00124c9c0ae8ead019605ac1b9835306aa25444a5806900ba256c620893682d7056c0ac902d0bca2c448ff81ab02d605cc49b81c701023832086c00102b602440ac902d05b602847a286b3046e096c12b823b047217942f68b11073207dc8ff81ab02d605cc0e38073042e383410684b7091a124c97d8941021a001405f8ead127224ec231850d078904361cc93270022032c518805712ae254449b894d0ffe0ce4086801711150836000815b0122056481682db0d66028411b825704b647fc2f281ab02e6085c588807302d63d1412f8239042a0574106421582b6001405f80c512863ab2106c15b02b240b42f293270196257c1b1860c83ef00040ad809102b240b416d86b3014208dc12f90911e8a08e4138823b05360a7499390930196132405c8807094606263fe8a3082d717940d58d7882bb265c8fb40d997ba0e82050c15b000202440ac902d05b6036462c8f4504be4244050932702ba137c84384b71a7a0d9c54640d98002056c050932705b6057426f9087096e03648498159205a179404886b304e208a41db8d3d1e8a2224447918d120e0e5454686fd09261ba4848415d80020284993815b02b240b42f2809105b62c444fd814181220b6c359848d121a2c44114815d0b2e03f41a7814082bb2cbc28880c681b30004050932702b6056481685e501220b6c3598d4902da25cc27085df04b60d3c486876725d247fa050c09105b61acc05084b7121a03640b5815d0e1d05ae06c87250e52024416d80a1096e27f206cc09105b61acc05084b7091a24340ad8159000240b4849834702d6095c12f822903121bc2050c15b02b20004816809105b61acc05086ef02d6095c12f822901b22434246834712f60626287872e81b3056c000809102b240b40b58f450452097c12b86ef0156179416d91c301b2062406581a792aa25943798968831302441a890a50b3645243d3416b8dde02ac0ad8159000240b42f2809105b631641a582b3059a05d2050c15b02b2000481682db0122424c6a480a104e20a74114816b09ba1c2484381a70742223c40581890171069e0ad8159205a179458883af0a2a18420cfc0cb12b905ae000815b02b240b4048909305b61acc6a480ab02d61c3c39491f712be06260658f4482d7024416d890d0d660572050c15b00020b6c04886b321260284486871702bb4cac04d40a18122056c0ac8001205a0b6c62c825b0bca1acc84985df1a9202ac2f680d909b202840b591ff02ba1c4430687610d2a1ea20aec00102b6024416d8159205a424c6a48c590bda02ac06c80a102d63d1412f909104761c64382815d1762364424986c5147e23f20aec00102b6024416d8159205a424c6a48c5904b647fc0fb8f450bda0574065894d12d2252c4aa82b9033e0d240c4416b82b600040488f45066a0bdc1a7834d1ffa05ac09280cb129506264bc828a82d7056c0008f45019605640ad894d12a225540fd82b9033e076c42688408143056c000809102b240b416d8c591e8a096c6a485ed0d662c440d58169060e) (q (ReplayFast.packedGroup 6 0x8320d3c3ff01d2171c2e8841906fa18cc322815102a60dd40d3834907de020c080830520c60bfa1a4c3fd07e208320acc15702a205620d3c37d070e03a432281cf070606d40db81750b9a17441e685c7083218cc323863f034e056c006822d07fa0e0c1be831b075a121c1a48268845b05440a9837d06ea0fbc0418101063608b417f43498b9a16fc1d691bf09d506d61ff80e90b8e174420c837d070e18cc32286470c7e069c0e785cd036a0ebc1e28009247208360009242836b171c2e884190b9a0e0c18d860b0e5e1ab435586a90691069e1c3837d039e08340d385cd0b8e05a497184ad056a06d41a4420d870e0df40e7820d251a2e3c97183498b9a16fc0a8815306fa17442e383750602488c19ac0ff0aa508362e683830b8e05a440f92e30e62209a0d3c1750d960c6a0cfc0010f9d05ae0008b6682b70ef41db8d9682b32b7c0ac89eb00d2274a0acc15702a21fd2074c0e908263572074c5d10b8e0f3c20c86330c8a03a2076c51b05be020a074c5df079e03a42df815102a60df42e3837501da05043578301139505062df815102a6171c2a8854f0eca03fa076c5cd0b7e05441be85d106ea020c5a882fe81d317342df815106fa17442e383750d621acc2a7808316a20c1206ec7df0e41024600088871106221442c88cb0bae089439f86c68003056c048800102820374074827101da0a441499327212613143bd40ed81da0504000847509360fcc2588335001a05aa076c0e902b6056406e902d0282000423a80910546126c07685eb033d03b604880e901da48a414e815b02b203748168b1102ee30340ba40ed81ba024407482a3264e09c40ad8159205a0504000823b04be08a4848849d01aa28c406587ff0ffa255c40488a7016a11f4091851b01da041c7fe418996e20624453419f896205ae06e9327028203540cf40e982b603740a0800101d21c640b5908707e6424424e820d034e23f44428a8c841b05ac048822f066905ae0a080010936056c0ac80dd205a02445888b57069205ac074871901ba05040008475012212c44c4899d046a08ec0d388fd1006029c058820c869305ac000847501221a9c35684b101ba056c8498001069226720b5c0e90e32056c0ac80dd205a000404884b708f6229c46181a702d6176c35386ad23860b640ba41a782b6056406e902d012208ec12f86c5212103a60ad815901ba40b40a080010122069c35684a92122127427687130e2212dc23d88a7231a03a41ca83bd211913b606e815b210e00040a080dd02b612a4848849d0122069c3568713096e11ec453918d151912a604881a70d5a056c0ac80dd250240b222dc3510609069e0ad815901ba40b404881a7071b1a9c94041a7834e0504000815b01ba126c8498159205a11d4258838d1312268c84686f30dea26944ce850b01d22e0a0d3c0dd066a069c10643f382b6056406e8ef320590e360a0800102b6037424d8475212212c438d89a2866b0504000815b01ba126c8499087061f130418741a782b603740a080010936424c262847b114e46341ca83af02b240b419a80cb211a257c07481a686931314106c00d264d05ae11a809081bb024458880dd16ae003c0ac904102d60504540800082d7056409ac00b1f3903760a0800102b20374825849d00163e7409a800f01964104261899d12be144406b41358016000423a8349096e056406e800b1f3a00040a0904b093a11ec09a88a70ffa28c411d822f0121037610681410002024409a82db02d6037424d800b012204d416d80d512ba0fcc048813505b603544ae89a31312000423a838d1622024412d813505b60c1c0d08977134626243568711000e298c09e8073042225c421f89a1015a17c47dd43f3934604d404883f30d5a408c38843f3826a26240008475071b0fcc37a838c87e705040658fc081bb024409a82db02d6000423a8b111fee06941f985db0d5a08c422d800b001e05dc06a84ed01ba303222dc141093600021f9c091026a08d216dc1a304ae3fda0b5c135012205ac7fb816b026a02440d2872d045f1ab411a416b826a0244588825b02d606940d0872d1fea0c1c356902282d7024412d820d026a05040008475162208bc39691c30e5e179421f85c10b9216e42898517031601cc007860f0016001c16d834d03ce0d64908870b079205ac224832d07f204844bf89470a9e041424e83f312d63e52117c091026a2c44356898514c50836000847509610376000820d01ba0d741f98fbf1f6a08bc7dd43f3800213145de420d80023f0486a87e121e504d6000809104e20a7c15083f31f8204d41068fbf1f7612a426083e5801e3ed209ac09105420a7c1f98fc108b60f9400084750d4e097c09a8c4d0aea12b42bd850d084e003c7dd8fb5076a13044cc43f381220a8400083f3098a130c283c00f21a90fce04882a1053e0a3c0a083f30001083622d83e5034a1794106860c89530504000849d1491116e048828f054205648268001053e3e74262814107e711d406a80cb0692257a1f2c09105420a7c13881410002056438c83e5209a3e7426286fd1212203496543e5962202445ab809105420a3c396872f034a1794289860f041b05d40488299051e2c4412d820c85b706940c5834d04710506650815b1e8a02440a0825f1ec20004005800f1e322a247ab422f898222e2106d27f060d) (ReplayFast.packedGroup 6 0x23cc92941f3843e13f447583990b9a16fc1c185d1070e0dd44a083c3001600140ad81b70bce140434f844903e605646568cc9198e066c5a78b310cc22d1a4a0c21f0bc621de27e897d10ed23ce1c1837500160ab2475c00d1aa9235e31087c6917305440a9849d01fe040416f8ae2915b000c458474782a2054c54b8aef01ca038c4c946798ece48ba333c19f10ad18e692284fd8b7e1d1a213c00314550dfe336860a83ab369c43a8ce882d3055c0a8816903aa0dfc02089cf00d2278a1bfc15702a2054c4e08069137907560a88153007e017c01e8a5e82d305a401e894282d3055c0a989e70082271a093c3b7192d00560938015084e22b42e685bf070618e433385011256235c35682a109fa46fc0ea87130e2205a433c837e8ccf17642ed86668c7322b42f28127084e14044a0892a824f005421388ad070e0dd44a481f1024e069453188eb0c7224aa093c1270b9a22b42e888f3079616fc220894923fa055c0a98cc1198e33240738cbd11720ee40e583e914022ad401e8c86824f0e1c1ba88f3129207c40938d549293001c00a49398d5218b2479c00f002923ae35586a91271109e00a8007084d235e2df815102a6171c0a0854f0201109e00a800f002a002c8fe842711ae32946808cfd1a06107c684851691af005400584270b9a16fc27785d10886235c47591fd11e633a4651841f0a2d23ce47580cb137632ca475c4c3099236ca46bccbd1b36339c6c980cb098a26ea213c4270b9a171c00a800b0b7e13bc5f984b5002a22b4946825f030e3162213c015001600540078d5519ee47f42138d811972362420f84c90a2d109e8fe88ad002a35dc13f84c9084e18ca40ec1a50315049e0938d6a884f45dc48186fd0e3220741d083af0772109c663481d92260e841d783b9084e368a093c5cd0b7e17441cc83b908860f2c0ac40858e362d0a00ac127000a34ec0428d55103a00540a8815311d6252407f8cf711ae23cc3598cdf0c661f94605932b1ad5252647580150b7e171c0a085510c4a2522475c01502a2054c1be83750106040417f81410d6223aa4a4c6af0ccd235e16f851b11ae35949198d4c928f05440aa917722d60e8c8b284b723a5250e0a8815315220174536438b873e000c4494127810a16fc2e8844306ea049c00a88ad1aba355465989430396055c0a88c8f0716100c4f6438b8c3e0e2a4a1c943083e05440a9805d14da072c647861f007a0e2c58a4943883e072c0ab89ef02a62a44647861f007a2e541c5c63f0d01005604288ad0b7e0e0c0ab815306fa17441c38375088207b43ee81cb1aba35bc8ff8cb3191e22e40ec8a9113de00f41c3837503da16fc2e884410706055c1be81551aba35bc8ff8d551966186c45c81d9071628ec00a89ee91d718943334085810a050445688eb10ee24ee357862c91d722b40428609028316fc1be85c706ea23aa042c93b115a02146b7893d0d6605024a0c6ad127b187c18d493b91e6050445649398b7e0df42e383750602153c04149378a361b2a43bc5bf06fa171c1ba8876828316fc0a881530b8e04042a781410c5923ce0a8815306fa0dd44398a2e91d70c142aa80828c131ac43164085810a181e0048cb2810b0e1c1ba865503da16fc2e88057088e181c47980850c1224dc04188d105fa23aa49bc5bf02a2054c2e388d701fe1542304c6ad0b9a174426e83ad16a60f32042c60711e61ab42df85d10caa015c22388ad02a2054c2e383750f5224dc26e83ad0e2e1c3c48685550cce03fc2ec822902ea1824042493786ea16fc32a85d100ae111c1c381ed0b8e153c4688d5d1aca148c6bd48f39256181c35486388ccf0c6c4564639915a18b6310831a8c0f16fc2e8865500ae111c45685cd07060df41c3800d0cce1a7c31c862d063623cc49586a30d5e13ac1d6860725b924ae2df815102a60df42e383750602272c04148f38b7e05440a9837d0b8e0dd435986b10a9e020c080830491d735746b285251a25235e2df85c70aa20bf42a7466786ea16fc32a87ab11ae174402b8447070e07b41c1815102aa0acc3338a3b15c246cc5bd48d787060df41c3837511ad199e1c183750566055c0a884230cce36a46a08b8691af07648ff48d182ae05444f88a0e917310742118cbc915b069c1c3837d146a073a445c41f073d21de17f92c890eb128c0b54001800232aa42dc00115b52136000885a8853000421443d980020f62420c0011a7d209e0008b8c900f00048dd465d80021972401c0011df91ffe0008e948ff7000462a47f5800236ea3efc001240d1f3e00091e88f93000468247c3800232223e0c00117e90f7e00083de8f7f00045fd477b80024602242c00109091dde00092f48e9b00045e1473980021f0239bc00111e51cc600087368e5b00043fd47098002294a382c0010eed1bd600091868b0700042c146f180024bc2374c001238d1b2e0008b6a8d7700048cc44458002111235cc0010f911a5600092b08d1700048c84647800245d2322c00122f118ce00087c28c0b00043df45f18002464a2ebc00123b9175600088d68b1b00048d24209800208222bdc00111a115d600085d68a5700048d840038002000a28bc00122fd145621283a28a17000463f4509876e0832276c19d0336348a254c00119a10fce1de8d6a836b00644dc41a781d206d40d380072472003c0ad834987fe))) (q (ReplayFast.packedGroup 6 0x26f20eac087002a12cc00a8169004a07542018d7310ea337a0eac5cd0b8e12d4012815702a633a46d381d50216128c18c89c88967179c9094087810e0cd60748c8e82d3055c0a985cb191d021e2c28031010e05a46ae840323b60cd428d80871aba100c6bd861d0062476c35c43359b22124c0b541699aba476c6bd8d650a460cd2043c15902a2054c04381691aca040428d83f101ea189c1fc843511a2355207acd7b1ade03ce30c86f4810f254449f8d1312a21f7420d80250be22064413889312a212cc01880f30012146c07a808718a20e7a4a8cd1301e605641be8375060a32cc041851b0a15252e262866c807b055c0a8815315b2297c01e89ce8c730edc98344b386fa0dd404184b306090cd66bd8639191d03ce0a98157009e0b7c2c2815102a603fc0798d3b1a260b7c19a83450542020c1a1823b07e2146c0ac838306fa0e1c1ba8ce3191e042c4a580091966253e09292fd0be1252e02e85cd0b7e13bc5f98493129d03ce51a82df010605440a9833501fe16fc2e38555068a09c416f808307e217c440c80f3129600243ee841b1aaa3144983494b991e32cc2278d6e81e70b7c04183f10a3605641c1837d070e0dd431383f90876344c6718c8f1966042c09280f2866b020c2df815102a6171c19a492b80064dca468c4c30cd91fbe24988808b0b0df41ba830102a2054c07f85848c733574201861d0d7116161be83750602353404183f10a3605641c1837d070e0dd46bd8d1305da142c3e68cb3000e47fa2aec6230ca1010e3f780428aa30ebc10644ed8bce2182221c8330ba90f2e0a881530c72040218cc03f150d07ce00c839482d31524259415980ba33da0a0d16b0a5504c68d1828c824f1f8c3024111a49e05fa072c7771125033e2498bf2818b064c0b2405d818a017400a9201191d03160028cb3024e017400a80c501560e0c0ab8151028e054c1be838706ea055400581eb035e32048ff8d27032602044f089bf136227344ed89d90aba0c64072858503f2075c0888131019e480a093c00b00ba005406285cd0b7e05440a985d10b8e0e1c1ba810102820e641e28005240207ac221841902b205a4093415992560564643414180ba00541c1838702822c4c02e80150bca05da0b4c169196505061be80c501060dd417f805d02821ac42e685bf0ba2171c1c3825f001a12d400284431b1e32f468b848f03d623442928d92810f339c0858c9680bb031404185bf02a2054c1be85d106ea0014043800b001a040418286b10c520fec1fe8449265601741c18387036e069c773415b805221d202ec5cd001a17440028087018a020c1ba837d02a2054c08083050d6218a41fe85bf08924cac1e5838300160e1c0db81eb02b601740f984ed1a8901760a8815315a229fc5a6805d01ca32a202ec15702a22cc4568805d13b907ce0c9819b1a6103160f9808706fa0dd42a886b3001a15242a38305047235544a880c5129525460058d3a929715241ba837d0a8e0c144a58342929f46bc4a6c7fd0c09252e5f9849304761acc2e6875b1a4e097c4e14949833e20f22a8c15502a2021c2a884b7001a031c1518d651aee13046aa4935950e00f44f445519aca0fc428d866c82d3055c0a8815302d227b42a88b6f00762a3a2a8c05d00c22c520f9c0870b7e05440a985c703e61544928854e912b47042c641f39aba003400a808700160fc428d838302ae05441be85d1070e0dd40aa8d5523fe001449a81eb1966107c4a483e703e6225425b917722d6031c1cf827102fe005c00c89b69293055c0a983ff02d201546474947833e2c224a1d1770a55021e0438d4c8c7315242a6863881d3055c0a9920101d2013a336c8ad08fd139e8e688190be1021e0068d550706021c006866d0016056c27383f1043e05441ba8155128612dc06382ad172e124c0018a4492870034336815b09ce0fc4213492b82ae054c4e28ab313fe00ec5ba48b9833e45b2336c08709ce22e40aa81510cda031c243821f0bc2177c311892a91d707ac342466d801622e4043800d0ba217341e2821f0b7e0e0c1ba80c5055a1aac4e189250e4a2b14387866d0f5122e6043869f8d5e2d4a2e5c01500a9139e10f837d06ea020c17f84b382a2054c08044af944a214a1e1c2470b9507ce20f8913231e0f9a043cd6503e623ac1cc821f0b9a0e0c0a8815306fa171c1c383750d3e002c04384af04d212cc16f808301fe0fc41e184e719b2335c3b3c2490e8f064c47c474189322932273c387070606bc24e824b0e8e2cec68781931a190f0e2e685d10bca139c1e1815b093a092c5e644b3810e0014005869f03e623ac1cc821f0b9a0e0c0ab815106fa171c25782690966127412588b90e8e27dc1128aef1a1e32a4429805f00ba251a259c38306fa0e1c1ba8cd909ce335c12484b31915139e1ba837d070e0e0c66c85cd0ba217941e1815b036e33bc24c819b1691021e34f84e703e6087c0a8815306ea1d9c07f810105be0fc43a088b911e6335c0bb8087240a18e2479c667191522e612588b88e83087c3a04767843e21da2d3c5a7033e146c42b8eaf01051a7e0f98d7287d3186c20e83e889cf23ac1cc821f0b9a16fc0a8815509ce23cc06341f3843e17342df815102aa1a7c0f9815102a61a8407f810112861d9c5044943843e18e24a0c19302f907ce10f85cd0b7e05440aa81f30d3f) (q (ReplayFast.packedGroup 6 0x29a421f838d0e6507b616d835b030607b410887610eae263a4f5c3b5084d060e1ad828f030630dc16d823704b607541078ee683070d6c14781e503aa096c11b835b051e07940ea825b0bb627ac0c1823093d70a3c0f281d504b60e1c0b845cb8046172a16dc35b051e0e1a0f6c2f303aa07b4147c28f05b527a6015819e93cf00ac30d8c2a80db008c040806d0c65139e01284e693cb18642ba49e38d5613744e149e1848e277e24d911a93bb164c230822c93b7144c397437d869605dc0ba82cd06f92766287936093ab143c1d249d3915a11ea4e7c52508fa00b445649cd84963b5c94a415d82ba1444503902893970dbc1bd81ea938f315c62f929c938b1aac247848d0a62133c11649c1805204942618dbe8b3b16742d092a28647041c08083231a2926fe10781eb06e206da115c71b259e14aa114c229045649b2030c06102f926f614a82a5038d26ee13e9260936b0ee45328d208d831b0400f49b1a58a00824d3c3b7077a40724d2c3bd01090d3e080834f0209268e34089710cf926861de819d02ca4b9c2fd408584fa02124cec4b7133721b41ca49998c3a43fa3f7c48d0a361fba24bc3b70326125a4cac41d14221f224c9c3bd033a125a4c4cb05154a33ca4c3c3ff19e52616448888513070e7c58783928b8b49845a1883d0d7a17124bcc5db0a9225e4248497fa54a30ba4bdc8c3041125e62ed85d90a9214e4247406180c2007a4bbc547091d25d648685391b2105a631383fb0d562d940b4467f81fa030c4b945fd8f32189433f45698c5217f218ec2f90ee60d5c11c41138ad20c7408949538b26111a468c8d112a63c5a4b8c35b0f4d25ae123824b1ff125a601680251c39259e01685290c3a1b2a4b2c19312c709f458b4961804e05aa0a5c14b0ad227e41b6434f869e0512024c46d009102b64b080ad146e02cc51940ad815a02bc59e496195a6288c0588acc92bf0c7c1a681d492bb1ab4430495b8d1e4b0a4acc943250d1f663ec858c92af178498d49558a26118c116495384fe48aa4a8cfcd1f4e09247f5492f955a064c0ce909a84a70c2c12948fb877a31f2468c27b04fa3ca2466c943073d21de295917723060f541cf4873876e2862435c7771d952146218822c9033146c08247dd82ce233c1ca479584963ce2336cd3720ea128c7a04607893244722fec53707f5174e7c18247222917462e8824704a244822e8cf8d04923db22e6c6710ed1035616a80d48b97042c4a740fd92e6138404c80fd1219171e08083230601165e2cb859d121916fe8b29185017513ee30c84fa8b4f214c4548db887a312341e884908b17148c36545859a3e05f22a8c8bd0a6e08b229fc19b1b8d005600a8b5684cb00541324539802a21aa06dc01501b513f600a8e96897700544ca4487802a214220bc015082d103600a853887e700543ca43f1802a10321f7c0150bf90f2e00a892e838f00540e34387802a35621c1c01517710df600a8c0c80e700540394375802a2cda1a4c0150a7d0cd600a8b348613005447d4307802a174a181c015248108b600a830883ab005418341a78056000a0b4c0150d560ff497684910872277a04cc2a326190126024809882b30e5c0a9d18d0411054630d86ca81eb188490240ed833e215c94e40eb89ba4a82074c8cd1539021e0018abe8107250c528405d8c4e177a01ec627237d00560a88153007a01749288083002a069c1be85c7010e09542f087890c961a3c01e815102a6494408083f101e9021e00a815102a600f408083f107fe0fcc10640838c4603b202ec0ed079600f6076801506fa0dd40438623007a075466d805d0d5e1acc181808307de121c1d6405d807a03b4311805d245e0d2202ec05d02be075401e85e1010e05a42e68383070e1cbc969861080bb075401e85e1010e03b43118015034e01742e685bf01d205a427583ad045a05da074c0eb002a03a41ff8d351a5e12640b540eb807a0cd4076862302b212ec69780eb04aa34b225dc9270693095427e403d866a03b400a8413010e00240748349193a331c01e810b19dd0d2600a83ff01d21ffa19accd3002a0ffc07487ff1a3603b431188751a3a336c91782550d4a13f217fc0cb0bae20040514087810e35520eac0e9002a0ffc2a8416981da188c2f08168810f03a4043416999b646fc3558876810f0edc0434147876a0832074cd1301d2009464740ed8ba2171c00a80e90831021e1a48014807b05642eb881b01d90056043815906fa0e1c1ba801519e60cd40188147004605a4092803d039e075425d82ff0106146c4a7810b02b233940758cea897700540a3833502b205a4092803d010e0e1c1be8031039e0c662f4906283ab17a4772808682d3021c00a8cf31a25051e043801519e6344c19a8025010e0054314842107f2106c0a38cc50012364c0abc00302ab224c53e41478c0e05640a384c31aa9051e00a80870c520fec28d8335004a19b2078c4c30a2d00560b481d5239e021c39a81590b9a051c2e380f1080610142038c831a3233a400a803d0966000c25a8da711624adc2518da108f6492c2c584bb0a5d03c60ea808702b20054078803d015e02b4689815102a621cc9288d650b4e353201ec319007903c60a98155143a055c0aa8a39007626d2076c12501e203b44a7431982ae05440a9831914d600ec4ea431982ae05440a98041007e) (ReplayFast.packedGroup 6 0x47c43db4bb9801637c2299ca250f3213dc26785330d220d225dbc5e11c912ec61db8614975f178471842bd8d8a037619b82bd01b92e960158157883e055a5cfc47707cd2e5624d891c971f1f5441985db02ca26ac0bf4b8b8bb605b41518b8a971b131446c470b85a6257a236c76308b50b3616682d318b1024e23680928b8b176c11d92730b8906a60d485d90e561c2c3064b5989262fda4a3c61f0bc22d622dfc413127d01a61de8cb680cf01a42df80bb17be202c03385d680d32e3444983a300d201944a34b8d8faa4bcc031916497171e641d38501162a1c424e3d2ed07f6103c1164489894e133c24445a785be271a05cc5a701712e0e014820a96f73a240168eb096f3187437a41a7834e1fd25b5c19516d52dd6262827f01752dc601185d696d72dac5814b6f88862c0a54cca9918052dae10588308f93067c3e44aeb84e22baa5b3c27d032a2f948d54b5784fa2bf25a8c5d7100228c25a7c52311292d360cd85ae968f14c41164b43897e21f2044c72515c61c4c1ab8088967b092459546eb8d4613b2372c6e50dd6143c95f4b3790ea3d6a18bc3b90336231418b4b3595a606b40d581d48f571ea435487aa89fb143427e4b319bf238641768e28965f15c460e4611846e0df4117446f8e4a178c40a861108de0f12596c02708061ffa595c19d02c92c5636c8f08929f00a44a74ad18d6e2b42588c6ab0e250846166821083070b2c0c1415d8d660572584c49d13992bc61508ff495b3188456c4aef81563bea1b1c5e706c507b61b881ec95d318a42ef431d8d620c722a8c5430aa12b965d78bbe95c71a848b349778d5e25da570c5931aad27762f1918a8ebb15b44ee456f8ade1d722d1c5a3262d2b7e4fc8d6295b705346a9475f8c4e1d7a56cc6a31f350fbe1df83ee8ce719cc0c5459b8e26166c3884ad384c61e1c5eb4a078a1a1aac26e83bf22ce13f424849b18772066c4d8919e93c3032c50348f789861c2238fc6b1063a1c7a44ac89508fd1d8612889e088e711cc3b048d191a23dc47b68f3b1e3623dc7a34ad189461e22566c49b08512b161248740942f285c8858a5b20a12aee6fa827b1c69087610e8c4e956b09ec1e14ab398de058a437cfdf04fa3f22432c86510dd2ab62628fb4942f285c12382491ef5285e76c8f3c936f067c5bc49b3848e3d6a4d7c59b1e5d236e3b885950ed50c0e23089dd06062872156c22924da0d2c1564073869a01ca45dc5c10b921062074c56d0b2208b2059c8db136e26bc03489b2816303a445d80b30162285a526ca4d1e711ec60128de882971ec40a54aa78c42177a552c4250c322a764a183a2952f13741d64a9185460264270809b151f1acc38b4a8b8f32116a543c59109de17042aa46f18a4a1bc212ec2a5052a075212cc25904ba075253fc54b256e2b2c17e92570dbe4a5c3b683570c4a2cb485243f58c52151c1fa4a6d886610b4116850f138929ae3558490941b28349b88abb18f50b5616a928e94d30ed43df8ae50ae929961db841d0715297e443883310fe45ac4fdc17f02ca09c44fd48cf84f63ae2107ca8d119e0a32095c20f06a604aa52cc4c901960ee461681be855f0abc0ea82171029294e2a4848307ee1774219842d091e12441a785050aee08b2140c4690a260f1213ac19b0772130c3688c6b11120a0413a87e32346230400f8d2102ca17e41018a5906264c423ebc7810fad29462108629154d293e355886086b30d646074a4d832606747a64a4994923c9c24d8fdc949312642518f20940706742e847af83ce1a120dac943037d005e3d792188027004c0da8a028027005c0098a4e948b076473a48c3a53e05c2361c2490412230c361487d976e243c87447899ed612647b7433d8f5e0cf443e8bf88d931e2436484ec947f12f41b3919e9477009c35c4a3984a246740ca8a8b11fd28de12580a8946b009c37a4a338c520fd2517c3b5180928ae0ca8af8944b0e94610886106c60e9a50ec6a30c423002508c62318a51c0e44887c886c717842ed85d906c61c0a507c7130e220d448f6497b92f64672506c49d04a22b5a027c04f26020142504c2a124ad2806054810924d204124f8cbbb054208cc11c809b1fe9266e2ed88b7876a26748cf43ed829a00346a9407b8b4201ec502414d87da34440a68a0d029e0edc00e87e713f2358c45b857513e212dc1f0841b14010fb60a68a0d029e0edc00e87e3111200b46ad83ed0bba283c20d8a7c87db27e46b18a09029a053c1db801d0fca21fc4cd439d876e499c1ce83ed096e146c1ca84930915283e0a6814f076e00743f2887f195e0fe2506c14d029e0edc5034a09896e22da503c127003928069518d5a8b1718742c549ff95e21c4a428c43d10a127f630e841f0b1522de0a6814f076e22dc00e49f999ba126c4fc880111060e5c1ff89f90ffa229c402849b0baa11f430b83d70a360fec6ad49fb847646524fcc49b26c527de24c865c93e305340a7801d13df4b1453e455d88261572466c3b51199267e13f899e93db068c14a818a8f4b0ed4943476188da19321e4c61f07911d5e6a481c6879317a45c98413039635b421d83c90c990d6e0ea81c705b706ac0b94211856606840ea41ed86e60a640db4183855e0dbc134416f83da060c1ad828f03ca0754190895f030a05ba0f6c2db06b630dc14781ed0f5247b43d285b90542)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65448a44598bb61f3c164850a877700a437a43118e260c7c279420397ca016602c8b908117124c162405983c22e6c10183111c320034007839908b201641dd8def09ba2fcc24987b480b307845cd82030622386422c849f049e23841428195077a0b142fc87f90baa20b48d187e522d6007c1bb865b0c0a0164045424f90661f54127449f801e384c26e8bf309261af222cc4990ede0b14142c87f110e45ac419824f8bb60654225824d93560592101c5e71736078418885db0ade32546498e331c6a1c6c4948e2f001a37ac1de819d12fe268416e85650bf62404127824d0926128424f828511be2384247848d0fce22144198659096e007c67a8d211c6e1be422c82030f1e21e2494ce3309320b722b7cb9b033a2e440f0800d0ade2e6c4948df5152a378a494c4991b8e2e6a2b7c56f173607847348e4d1252003c709497f9182468c1de819d0ff2371a494c1951252059441788cb2632377a494c2511bbd17161de85c5134115be5cd819d0add1dbe0078e0c8e5b187448a456f97360784713800d0bce176c494856f04e208d411d872d0e362682396cdf3050e38522b7c92903c21cb45cd876f1c4e176c24784b7001a179c4bf8df31c2a4a9c41e8835110a468c46083bd07260ffc2b7497f985e240448591a30faa0a340bf8dd69253003c0f045658e3615942fd4915841217548d188dd8faa22fe0b2817f113b08ec1388c588fc318742ea476f892607840068b9b0ede37d45378de28edf078400684930bce2e6c3b782dd17351cb60f0800d0bce2e6c5f9800f09261cb470a82dd1c2d1cb62f38b9b0e5a39443dac3bd0b8a1a32396cb9b0bce1cb43b7cdf314de3782396c53f17351c7695386fd93d220f235eca6f1bad161e2ed823704723354165836f04dd113624c84c513a50786226858703c22edc6e28bc9093217642f08bb9122a130c5f5841b0d761c1432b8e428d232cac637919e83c31af42c3844d0bce0784725800b1be62e143f041e18d7a1a442c3844d0622176c37e8e2f1936326472682a1046a08ec59591a31066078410446fd876a17b424c8a830dfa002c6f546fd8bb6002c6fa82a1046a08ec38e46bd8d22161c22683110bb638ac7208e3b0bce0a8471f8235093208ec34646918b0e113418886bd1c5638ec2f3800b1c7e37b438d8499098a4ab445488a71206468c37e82710d211af62c3844d0bce0ed435e82eb001637bc38d872c8d7b0ed42ec8e4b001613046f98a3f11ee1d3455783ff07b6146c1fd8e448b0f179c2c38e248adf176c0b281630bf208ec0dd8687046e15bc32745878b0e389c2f0844d06221dbc5dc86bd1c560ed43be88fd26f6376a3bec5db112222144ce83a08d7b002c6f683b50d7a224444283a1019f0e5425b80ce8d7b0ed438d88df0d791dbe2f08e210e36386c396c4c901411af60ce85fa8d23176c11a823b165502860ce80a08cb3152c2a38dfb0e6e38b22c3c6910622161c5d78e2b077a067416288a510fe1f94462801f0bf21ce41d4805b0cb2022a2c3c691089a2eec11d80070b0e178435e872d0d1a3742396c02911f20674710471d8d1a37c235ec68d1bf9161e2268bbb0d3a161c68382a10bb6276400385e700161784578876f027a284c38946918926161e2ed848d09b2133c24785e7089a057c2f085870d7a0a845dd869d047208ec578812906a247b45458535045a1a441378381060e193c1ff89931c411af61888e188b0f176c24684b7091e179c18892b712ee161c7168dfb175e38ac330c3b50e59161e2ed89f0889b113470645658bb6237c46e8885120e25fc1ca444d973611342b2844b0bce38fc0ca883523460a346ee4565889a2e6c22588351182468c41e88850faa06542f383b502ca0e542fc85fb0f6a1af464f81e10ba911362268b9a8abf2e3c44944f385ae09ba226ce0d0622179c13881950bb613cc11a8e331c560ed4226882d10fe05945b483951c5e1af461d899a89e7065411d8165105a386c226d16b02fa074446291770bb617641da919f073e17ec2fc84b708361c645d686870cc21c4c3408e4e83c3221c44983b5073e0e8425e9267072a161c22681e10abe13cc45f431186222e42204c02b083e0e2a188c5e11c422f940ce83108777379c0068e0e86230c442498408862317847108be5145e2f9c1dd824913a20594417919b1916232c41888850bb6159423a848d15760c44251800f1bb915965fa84098bc238845f28a2f17ce0eec1248165105e466c64588cb10622214188c3970d8a1b1c188871d0e7e15943be8929113a10241ed819e97eb128c24c8dde97cf09244e88165105a231441888850c2a287c2498be7001e386a5f3c2710bb62aec2468e1304fa17ec38c8bf695772aec13d827f1c1e384c26e8e1695772aec71d800d1bdd2aee55d800d172e383c13e8e409577087c6f38ded04fa137455d4a2f97ca178471083b517ce0e542498a2f0c2a176c5fa8bfb096e12346ef4bfb895e46aa5facbe50bc238841da8be7072a124c30a824904e206740b2882d22ee23142fd87190e362fd45fbc5db0e2612347264bf5896e467a5f3cbe50bc23884443883316792f962ed85d9063638025efc20513692f5e0ca828715f12f3630e8e1c86ff17641bf4bc38d6208e43b8876d0c4a360a425cd910686212c0824bbf898212744e94bbd89822afa3dbc1d91862) (q (ReplayFast.packedGroup 6 0x2732372c61706350df61628c1310210c9646392bc842331641be834283db097c2f586a7071a1b940f6829f04220c9411b450f9156256c38c891a842b124c10a42d18f320e9428782d08f87128c14547b382fe0ed43ed40e181c21ecc8a3841f22751ece21284232261171e2e381068e9f09ec7e0470b9b6a041a03ac7b30492090403a46e7848e3cb2371ce8b083e402a34bc2ed1d1519f61d786ec8cf71aac247853914d519d61dc87d110210476355811c8bff17fc58a4659943a167c56c46459f6a002473a40d7932e035a2cbc59725790b4638782d10e2d18ee00680d68b9f1aac38784fd14d5172e35589c50a7a123a2ddc3510f5116463ba86488ae70bb4112456d8c9a192419781288a6f422c0ec8ec2886b152424183f722e210d202fc5bb00bd13de4198b2a89a7189c1fc83fb085e13aa255c4ab217512ee3558a6d182912b635289108957308c8044435886e294a218c4310c4a1d8c33e86850d2e4922206c2d72385102e1f990cc868f02c48664309832a258a158c2650ee103a60498623138e0ac41fc40db81b6188c20683f881b7188c207840b01d2036a158c42d09d50a1642c929c82b71a94276411d89ba1fbc99640b1801a00d2056c74f08f900d601a84350c4e02b44988f18815b00d421a8627001e02b44988f44815b00d421a862707f20ffc8e8851b08ea033405880ad10fa2ff2058c035086a189c4988f54815b10d431383f907fe00d412a80150d4e177c4988f391eba0a1467a4035886a00d48e8408584720c7c11a4035810a10d431383f90ada00d495c84ac80d3003c8454035886a189c1fc83ff001a003c0428009172612ec205805f012600d426983ad075e01a47d78e7d1bde3f6c0cd8081192233d2034c4350c4e0fe425d840b00be024c01a84d3075a0ebc5c98085001202b421a862707f20ffc007808519ea21fc8b588c5016201a493a881119f61be2058c2031c2600f4930827b1c5d01a667a887f0fca008c040806913c2066c7a540ad9c923be4011808113c23e1a02fc5b90b220f341d64035886a189c1fc8009172615b4006808500be154c01a8ac9027a1e9c1a3836f1b6900d621a862707f2024c08e863710c218ec31f84bb07fe0034007808503a200d40568faf1fb620446098cf4815b10d431383f909762e4c1ff800f010a002405683bd19ea21fc8b5881124ea384c011808113c23d2a056c4b72162454c7248ef9050e008c3228f86806b002450284350cf6047434984bb1726021402f8627075a0ebc28980350ae631944df82f7046205cc11d80b1015a056c858819320e5056e0ce904481633f6c4c98fa2806b281435a82b10dce08ec01a8faf1cfa37bc7e4886f004622e201ac23b03a2228407f80b105be1c2c4af927b02b600d482a9247206900d657d80350419056e72489931c09047602f84350c4e1a0433e865912e1021602f84350c4e0024629800d02b613dc98e853d0a6204fc00783f906121724266867b095627145f9848d075e0f0428982b10bb62e4c08e80b10d4a14dc4d18b9317e6189c349863f0c7615cc1b783710dc606dc33a8177015a2934501892f021638247058e07010a37fa2b9c7a711d514de0068bf3056215cc342867d0d2618fc31d81eb17e60dbc1b885368ae72fcc4b887a70d020dbc1b883730c7e18ec29bc6e3036e19d40bb80ad149a25ac49744f7886a00343138c5307f20ffc18485c909560ebc5c983931f2a46343d88604861310d48e8853d0c4e0fe402f84eb061211ac54b89a289d714f45a344ab886a189c1d684cd23a203a41fc4093881e024a0adc4350c4e4ae48e883f90ae614f4049c40b0459017e2e784350c4e0fe41ff83f3001a2c14004805f1e423e5c73e86eb005221d47ee405f8b9e10d48db85370a8600341f9862707f213ac116867b07fe146c5828009027e12ac5c984bb0dd6024c0ad805f12fa18dc27b415b9f0e3cc473183bd0f85017e065815b00be24a477f405f80be128c72585cb2049173e2e7849b139210d458283f3001a46dc29b85430c4e0fe4275822d0cf60ffc28d8009027e12ac0078b9309761bac04988630196017e5168a5500be26e2431c49b10c63a448b98e8890c726740128dd28b9f10d458283f30c4e0fe41ff800910c639545c986eb1b92173c012816a90c710d45828b9310c610d431383f907fe12ec375820d02d60ef456749c9886a2c140068627001227247298f150dd600a44958f26939310d4582800d001e00244e48e731cde2e4c25d8dcb1cfe009462449c9886a2c14006800f13923e4c5c984bb1bca3e640118c48939310d431383f907fe00a44cec49b02d524a677c8901850e3ae20adc00f216649d40ad900090f30a1c43c920c91c30a1c9538879a5161bfa431c02300523752275c5c908d611a427b84eb07591e3e0a983928edf128c0ac475f8ebe00a45be8ebd1d86033473a475fa00e3e5480680cd1ff91be60cd85f88d7b0b6c0ea44ab886a4ae431383f30ae61bac25544bb886a1784252895b0d1e196425d89710ebe2ba225dc43512b619642f0862723a20fe443084bb0e0222aa32cc4350b2a47422b7c1a1034607521b6c1a1034617ac243811384c60752020c10900a900fe1b68863022500ee01d89c9007e2ae201dc03b0082282a2b2c4c1122514365218e8f227113ce2b9850d045912860148dcc893f) (ReplayFast.packedGroup 6 0x28fa423c00f20111fe63558b528dc7250c90e42318462050c8058847201e40241da84090dc51bb64d3852b0baa15d43be86ed118a20cc80e87f9203d143e20d83af0a1d08c64238a13028608c480a46e3800e3a2a118d00b1522002c00390091f2a15d4371889118ad045608a823092d73234295485d93d215d2423c00f02851fde13f88b88daf067c41846858d56282a0a1c1431ff9170624686d70749140e8b591770f3218940bf817d04e207441d38ba10d0907fe462852a804306541dc8b2b00421be42fd850303fe01d2221c4431679155613889fe89131aac2e085b90aaa12223bac1d917a11d2e13889c48cfb063447c4635833e2d022ecc6170de9020e20e8082897b4b1461f43638d5a283c11c425389262e5a0a1c3630cfa1d2c3ba8143201625ac12985d90c6a187410485d50fee463497984bd119918d60ca901b2056408424c82490c6a2af2129caa71459050e0a1867d06c61d2c8058ab9202e187429182090b1a468c8e0924b201e06545768163148e12dc18981950c3a15d444c87cb0a5645ac35086b706ee205c0fc8271037a1c5c423878b10ba094c3ec4aa78a461874295858d22d64704925800d1e662bcc78a4775828619f41b1900b0eea25ac516900b0c3a2a3e3568ae892d711d48058ffb1b3a2a3c7fc47758e9619f41b1900b1572405c30e896a8e970d8c33e814320161d2c516900b0a461874564474b95b218742ba857b115e478432e8a47092612dc5e58ae30eea1e2c3a54a2d8e0a40aa4fec02b13f927c60ca89f0939302641518a0e8cfb0d8c0a18ff30cfa2724806900b15221aac5538a2d149e13b43fb900f076a1df42ba4a2d945a403a553d00b1522127c8074a2d832a402480889f1876a10741cf820515652726806805f89ba1aac99683d1091a017c95e467d82860d8c7f985e10cfa2724527900c9393402c548852b22ee272233ec67d145a27c252ac003110d27c6803901304922bfc4f84a2d8d4213b4505900c8cfb1ab48058a91201a13745f983d1092619f454b4a0b89ba0224996499b847605b21b1ca5506c518d61da863507a6229231ac3a90fed176638290268b0b186c808455f8932282a1b1c363201912f61ea84bc86931aa43cc8a250a6612dc267841b0b0a0d240e885fc86c7050c5098ff306c61aa455388d7145a1e6451284b7099e14cc1a485fd03a2403c2af899b06ed0d262ec863508ca0d243b4455f832a40242af919e8a671aa42994a2d91ae28b23fbc4430fed28b68058a2d201d266e41e8835112222148d1899b0fed165e2708596945b06548049011076a10741cf855f14590d8e0a18a131fe603d426e932d0012402c1b18267201e06544f88ba7200d0d8e354891104e20d8c3878763138a48a2516d013200e09241db8a2d01892c563598ae895f706349b24ae98baa20cc0c9824d13992aee30e8aba95b33cd4563c49b07b127ee2528d43265d050e4fd8ac7028525ae807819512d52b4e35384ec958f402c563901695931f7c8094ac78a4618742c691c124963cb255cc4752016367455c4abb89822d3a55ccffb0c3a16348e0924b1e552a3e30e87de8287050c80a4a6d876a26fe43b87be858f06ec4ab82c7128d19a60e88a6c828727ec80581431ffa19a41388ff31522280c80746699fe6403c80690170fc220cc3ea8aed04763164803827d151d050e80589fb028619a47fe48e38cfa0eb2334cff30bc209c454890170fc214ac3ea88e3120626fc804817f15720634808878d083a19a437d8687244d26fe80b87e10faa00347ca8193254d050e0a18ffc8dcf02144df4143a016050c3734ab9a2ca05fc54ac1d1031a29b699782bb0f161c6437d46e7a01a2a442ea885914da401c13e86e694db31641a2831f137f0c141b8826e8dcf404c8038db11e59050e80589bf1fe6050c53686e693934044804841d14f926fe8058ff3137e2724373ca910dcd27264df89c89523187480b4a6d9fe627240a1c27d200e1a9c8ca8085047208ec182845b02864cbc61985d5106605940bd90172022402420e84448dcf401c37385a893f7295480a8a6d097e27ea51dc40314764aac41549fb9fe63ff43108a9113f6177c80790130b8b1c6c2e24a918d5e4032547c44b201d051e2018027028d29b65098a55a01612fc809870589320f661ec870502d60f8c5fe4a538f2e403a517c6b116a51fde80e901f0fee40624fdc9fb202528b63be883094271a7c8064a0b897e404a502c287102d280e0ca881693f7401c5b3900e93e300347ca49e1880605aa4e8c24916ad27360c98816939340347f98ffd18b2271611d8afc937f00341438f9493030a3c1c38980937306ec4a349b1898234f2109c95704260aea437c4c310dd268e26083b9187a467a4cec4c5050e4b2c8c292a6932710940ec8584932309f445c819f047620f45638c068cb7196c2fc48158c2a31a494c469b95a62cd40ea869b10290bae1db82ea92e7064c4b5c52b041245ac8d189fa8f87092c3e1495f82a62a32494c4c9037e2f74965491b83262dba488c90d17e60d14547859501361e6495e4597921a2fcc54882a312e60e9c2cb4853a5123162409c24904fe1324916899f13a2214c00c881291d7069423748a18142264434847458e8a1bfa039c81d00e610fa437c0cb1361218e69e8c6f01891fbe4a18d3c8fb725248dc47d18946))) (q (ReplayFast.packedGroup 6 0x18a4011800326e618a480890131b3248bc80747ff902233cc1ff800d0c523afc70d802312561c7c3ff90d321a22e648674a2188ea008c40a4811856a2042478c00d217502fe2a6925705fa02fc0834811801a402215ac0210c52204415a486b89364de2408cf3909360edc9bc440b9442195a15ac47508160ad2236c00920810ad62368021056a3a623cbcb0f071511b623680210ec600843cb827b170a3a623cbc0210df11d8e82080b120911be6820865f801a3e722d6c0030c521e4448e446d804211b481f4341915e224426083408aa300147ce446d88da154226ac3b7130911b643584d50042037c2d6879707320f1c0bc81b30d6218a482383b50336261441e88df1022498437c81d104e21a1c11c80850cbe412421d846d2651197e1da865f16aa1d8c99147978b5a1e5c43545ad90d600842f68629076e2c1c8269205124a2b9433688f10b592c1e1db8abf8982465c43dc49b1e7121ae26a840b8012102a26ac0211d32135415ac62900520ad226ac0211d32008401484d520aa414443580b120b205e4497864090d718a4917892b20b5135651780290042067c41e9041208e02c426a4797804238048238827076a221c1ca8791897e19b22a8c021208913565a6904888170084820404f84b21a4c3eb402187e6013c010840b0c52064c1db89851062119e5818f5a856b0edc2848b0f260d013e010840b164e0fcc85f40218c52102c02782b508ce064c10f83b7130a20c441e88df160605f40bf8f5d00421fa457a42b58c52119c3148193076e0ad2233c19310f5025e5b18bd3012d0ad64c28831160605941248c0c809f102c02782b515022c9c1f8c0051f650bce2f09204856b102c5938f54809f102c31482f3009e0ad4261849b107e1e4428b8b0f02d50ad631484c318562afa027c2f30c52102c15a8c2d07e218a424d84d5009e119c280862900521ddc2a8863326e612dc28183a7032a3eec1518bd8809f013c233ce751d8a3af44cd8796809f0e6431480df17060ffc1fd83f90a861124233804e89ab21ac48e43f185e618a42058c2d18662dbc2808f5517163c62179c62908160ad461682f309860fc426a9205124a126c023855180522e0c587851689ab130c4358abe87e3102c31482b5185a3d8c902892507e23032179c40b181e18a49028925056a0bcc7df83f1a6e61ddc02342f38c52249415a82f307e24c8c583855087e318a475e802917cd0bce354862902da026415182f304de0b5c2cd87110e261d8c26a83f107f5303e6078629185a21ac3148b94981f18a46168c2b181d30ce5938f70985b2ef45c08c2b8eee396a063c123018d307625f90c4982b091c609c27d1171053625f90e880430cfc0a68f551eba09cc0104baf82f229347c785031f150ad615a8baf07e6387a5d7c2b5081607861cc86291bb22e040f08e268f6706543cb89ab0f6507860f092049703126c5c042b588162ebc0128bf505692ebe01292f308ea18a45a1891c964f18a40c983b7130a20c441e8baf01890ad601285d710023d6c5a182b5164e43a215ac2b51686415a607d373181b3d8c4928f6098031c7c7c54bff897e17425fdc17f04e22ea411d8746976f064c5db4061832629f41db806097eb30d44bb84b70926145c5fa816a97ef42fc87588d521d12fd620d83ff07e92fae0cf88571d963af446a8ec8902b2d0c0b54759893212fc764464180521902205cbf508161d645f58193001202c45fb8ec5077a12fc7648815008e25f47654bf78c5200a425f8be697eb102c3ac8beb001218a4006922f016211d40bc80df17ce00a43af804720c52f9e001937317cd2fae205875900122e8400180b10c524dcc25f8be79d921c7c87b4ba1804a00a46e74b6f9eba3d7c5c88e5a94b7126c3dac00312391d663ac840b097e1ed45d090ba8f6b418c86990cf09321ed23acca5b081618a49178a2f16a64c8c20985e10eb219440dd90d3217609240b3883326e5296e5178b6f0e8e296c5cd4be5915a11f25eec83312392f2e001862926e62e6a5dcc195176f067c47c883d175f08ec0bf827117512eb621d89311ead2e8686790d3049212643464b9b897e434a236c46d0d052e460148d98970b00a43ed4b83805205aa5b7c0251c352d464a4817e969f151c3148974968f09f4227440b88160fcc86680091d862d065c1819326751c7e0c98641929216ba216cee5186a135c2a3932d12ee18a438f82650c8210b41fa4b35a19a02c4873440b881602c487380090162151c0068c35265a12dc76390f91f7a0a1c3e74b2b832a0ee434889ab18d52bce14882348107186c0414ac1889609c45608ba895b30ee44ca4865861a2192446c88d15930f841ed8d46954f186c553425384a61e5a55ec23b04e228aa50cc3b714fa28644444ab9928629f2553c41d0ff12a4630e885c947f00ac4a54a2d84fe16a2509c27f1811282e347864a93ff13244e2d23f0ae9269e1288b50912f09242d4488d8006224c302918d076a499c37a467d8cfa298a0a1c14320162b1c796414382864032118c8a5073e124c446848f112e479a0a1c2310286402c7f989a7000e099a4d3ca911a65235e8bb8a7c8a671c9413742318a6608c23fcc51724be1b2a376c3b51a6616161c583d3041914ce3fc900b02863fcc4238621240a235c00786ab0dda16148078a250a6612dc20d851707b6) (q (ReplayFast.packedGroup 6 0x9c4565823b14562b1c7ae49d5845224163c0890493271ecc51789930bc20c5485f87b3145e2b1c7aa499393263af24cbd2eb135e28724c9c02b26421bd22b2c9430ac92526950854b14fe2b2c92b82fd17860b2c482c78504dd027604e821291333edc04c90e08f67008403881430c2642f235fc525005a054620e815080e3008435f80710f66226476040a18e36028244cc02d0d5e21b61db8003084e221c25b886d076521360168bb68ff3039c37a47b380e21afc0108ebf03261a7c00687b30ff200b40cf8831107a213458181930c661f9473b8dad1da921367298e5d158639923fcce611cf63bbc5ce8ed08f672c3c760475584923a0a31dc02d177117464a492a687df0fbc54b445990a22a5a038c7b3120a00a435f86af000618cc44984590ba2107c3aa891311161fe425b861b091a124c03883b9175d1746014819f106218cc8b585d103261c7c31d8b3d15862dac4268899001a1bac79348999ef630847be484d9ef20034792463b833e20c4357863b0c4a177c581816504922f1231dcb0318011166014863322d61ecc4828459083e064c426874702fe08ec1388ba917fd1166014863322d605e448281b30d7e064c31d84591132498413890bb1b4a0034014863322d6064c4a9d0c7254e3eca44cc19f10623db41468bc9062911660148bb9219e4524006874704762ea41a1827105be11647dd463b80521c7c86180290e3e064c35780df01862ee489d8c01001a3f8409280cb1446265c31d47f3a2921abc26e85c10fe51ece48280290042254c44c863316822acc0c987b291330084482889892a700a444c8633033e45ac418819316063dcc7bf800d15863c7a44cc029102b205485e45af8b5e264c41e84b71132124428d89e68fe71abc26e89e313aa12323dbc4dd265a278c24685c912a64ae2071c4230f6d01c6014819f106218cc3f985d7233620041238b03015222e411280e302f601c22e8c63322d6087c13e92df255222e40ca82470ba21bac7c54755805218cc8b5827d255222e40ca8754964f2f242ef4ac1a5be3f02559c63322d62acc0ca92a916d63e12559cf7f182a452a551cf59182a4382529c195083e0ed41028ab31115288699590c2920b1a7c35f468b8c361a2a3ffc195106220f456047b38a061eca163c18d058d1ece8a38b6b1f01013e310804e8d7f1afc76180210d7e3bb43d987ff217e43940ca8b9111f2439c12486eb21d11ffe01086bf0f663bb401090d921ca27a441e8a208f67188477685e1145e48bc90287b28d7f00843ff8a5315462c3c7628ebd097e3b2435f849904922412587c0df04ce2ee47624aa380421ffc7604a538c423b04517922f0bc2188490280df04ce2faa46ac00d1f6d1ffe01087ff11aa2d0c4e74a21832a2fea46ac029033e20c446a90db217a2bb45c8824921ba1bac86f48d5805220565dc90da8fff18842f09205245e28bc01485d72382067c41e87ff102a064c95486bf21f9205635f90c48fff00a40cf8857217a438446a90de8f67067c42b8bf68eeb003473b475f8c361dd23a5c77f188633d22afc4031029118630d8d32806b100c24d896080430fcc01080352089112e0ec8b7285e735fc302402188c215345828cf307060ffc0108437083600d44a290cc80430fcc01a802105e635f480642f3806a0bcc2af8b0519e6153405f83831d8642fc70f8fb904f6216c41e885708961eec872892321d1157e01080350abe40346fc8e8b00462fd22afc2f30042157c7ca85ad1bf2065c745455f804200d480685ad2012401c32a842c85e700d41798461160a33cc2a6841b07fe0e0c6a383ff1d86387c872802312462cdc8744461804200d41f9900c85e700d4179854d160a33cc1c183f5801a4332179c0350042403480485470d5e45ba15acc3507ea134426d809280f303347ce4035806a35f403c4067898609ec0334079856a3fcc15a807905e61ecc510407988c20ad401a80791726106c31493230abe146c45291d70ffd16b680480b1202101e623a817920123a2c058855f202207641be871f16420034831875e806b00d42d6874b030240fc679854d019a01e47ce423d847a2c123a5c2b5006a3fca2d6c03508ea3a6470080230b5906062a68b0505fa0602309cacb0e96495a03cc137064500d63098cf3006a2c142a68079064520464198af48c272a8c40882b50c262886796849b200e091c52946138c262042179c62905e62882551c811056a184c3d9c6b11e5a403c24d87b28c27184c15a862914433cb45c09014902300d4230c2b50c52402421b89311e5907866bf8888806b11840f0803488c3204467983ff160a118420d854d144200d41cc8629161e008c0668d471cea3b141918e5b027621ac5518449075e06344ab4b0f87fe000c443847516860e5a05fc54d160a18a405f4a21902200d42a68b050c5228840118ebd017f02fc5874a21960a106c2a686290006145c26084c314422c3c7d94a218c5202fc8638af526e62f649024811806a0ad47458023000622c444386290abe4d741ca87ffa02a0ed45909204832f09ec2274035806a20443ff8629032e39d45108de890231ffc4088034961f1ac417e8b070b3e1dca408cb050a9a20442198b071c32288475e4b07a4ae0bf46c38106944333cc1ff8a2090233afc70d8023179500d63ff82b5201237e415a80351d16) (ReplayFast.packedGroup 6 0x10b6058842c900f188c4e34597805a4cda07ec0fd0b2d1f5e31087d68303179467640bf830202fa0c8c15f03211ffe24e8a0c855b0b2c15647bd880625823d9c6ab14491dfe34287b68eb7003c3a7cead0c772a4484a45358a6a18ec6c8464784fe201a31dc577069d115e29a84568aaf008482143498c36412205cc88f22ee202c05c409f898a09ec4908647013e274a13ad045032309d41a4819100b23d740c98b17000a09ec7dd430984e231aa13ac059000a09d431d8f1884eb016413a800506920644010855684eb09d41a48309048e18ec02c802116d600b40a192a1096e00147e080eb0d223ed213ac05904ea1da431dc34903220084055855706922b0c41d919b107a2034448827b032a2e9c5ce8275004200b40a18f5b0a964a8425b80bb0246041c16f929d233e1dfa280c0cb00350d263a7863b0f661d6c0c88021217a43040ca83b513e21ef486190c7069214023a7c9530c771d6c01087b30e9e1ffc31d87e714ce3d623a7c74f04ea064401090d90c7643923d9c7b3109a42ea4a9c275217d21360108059144618ec3dd474f804225240a18191109a436a309c4bf21bd09d613a89530c2626bc4568059032a001478c8ad9048e2c0c7de874f0a0620b24d7c61312a609d40c88059115a28e24a9c95304ea016402b800500122d14322495384ea064402c800500123f445808f768c2709d40c880210c26279a40ac24709361a32309c0ab0aad0f9e4b18f5884eb1d6c0c880590042184c02b89f91a9e430485e8195001242ec1f3802704e90f9e26180ab033e18cc28b883d083a0f9c4a946138042184c5db802d135d184e4fc875b0322016402b802121b6357c40a86130286009413a87ba9447064402c8009219d1d6e4f3875b144522562608894947300147dd475b8eb618ee010863b14711d6e0c8875b1f7528e60a18acb157a495a511c3f100b12876685814293cf0164010886291e323c47d949df87b242f24e7caed1f7526be309814283bf2cfc0ef49198a4a00b436547898f122b444ef46e38c361b8a2c8c0270b21064634f81908e9f064c5ab874f15f122b69b683de90cb3d6c0c98b170f9709ec3b4c0051f7117f60138de887b70f841ed8944842749640ea41918322084c7ad824716ae058487542138322084c30990be8323084c4c9819087cf140c86141918042037c39a8adf1abe3d640c8849b15960f9c11d88310189064656f90bd21b2357c0c88f588ab30bf456581371b6e0ca492842138d3e084a121cbb516ad084e10980210286156486c802d217e090c16382490299090e1218d32842700840a1855921b200b40cf883d097e17f4163868f042517f6016819f048615d2109c23b175209c48b2817f03a206342fe8212858f000c443877b058e23e237ec769135e1dc22c8c0031136100c3e592ab02d515662ac802102861bf42c889cf26a600b497988871136224c292918326aa499a2c8c6fd0ab200840a1805910ca18945cc85250012434c12484991aa217843478ad707fe1642432c865005a11843b390f690cb1adc0048b9a8dfb1bf42ac8021097e437c12481930e81218e0028fb68dfb00843dd80588ab300840a18559145e1bf47aa455980423d642ac90bc897b12f436847bb8012432a2acc02109361ecc2ac90ca8f67002402c475b800a016237ec525005a22b4925455983260ecc1078a5f21bd155e86d8f59173a3eda297c02b21b111560118e1c87c7130c2c1407187c60f848eb40598a5e016437e802100e2050c22a85571d864adc2498e5b048e1d6a2abcebf1cb63b0c075824716ae3b2a22acac71cb5016601080710286016437e855908aa00ac2ab82470e8d155e4f4883d0aae1ecc5618f5c8aaf00ac018873508ea27a442b8557048e279a22ac4551eb1156602c86fd00e214bc01580310e6a27a442b8559048e155a3bfcf5b1ec603ac7ab4559805627a442b80310e6a155c5b68b990e3e3d7a2abc77b11f222e4112818f04f20c340de8c6105dd14be010807102861bf42978455848e1cd46ad8d5f0322436495084b710c62d5c86580eb21c10646123849b07ce20c442b8b0302ce06440c784548a5f00847ac43e7910a22bc1cb839508f60f9c23e4455a2c6089413c88648763357c43340598dfa00840388059004201c40a183b100561152296c12312311156201816b09264adc5a143b18dfa1dfc0108071048e016442d83b110622bb486d43e78afe156427a84550a5d0ec601185ed178e03d4551438f883e00ac1ec80030812160c44d838f173d016670e83b11c42065401588f90dea092430b8e2500b248da1d8c3b10d3e387a1d8c02b0e6a11d41f38e1b08120f641c783b087cf067c42b83e71c4a1eec27cc00d1bd10f9e91786171a650ec656f84f90006226c20f858307620f9c2bf84770aae14b46b391de8eff3764010877e8f67288c50e477f8046000c30288870fc63d643bf87b31eb9288e5298f5c943b3d5c7ad8f1909be4a824f3cf5b13272d0c1ec47b388064c1434f887d072d1bf64f38ebd13ce1ecc4c9802100e2050c37e90c1143a42fc0758a22943b42fc86392b7092612fc8628a391ea91bf63d989e7143a1bf437587052189288e52990ba943b279c4c990c0926f186c21189368dfb0cec37e837693cf264c3d9802100e2050c565925704e208ec4a48a2b21ca01c4010814324ae)))) (q (q (ReplayFast.packedGroup 6 0x93e1ba808b040e005c35983cf10c22634127849f1e0d093e35987e11476011c1278dd086eb0dd41e083d1888a21721e0cad3002d0efe1e8838886eb0efc1ba885d0c3618748af437581160aac1df8017088a0dd435983c104e20a1c11a823b001a175441989ce86eb41241ba904e888b186c30e90fa878314ac40b916b032a46e487743bf87820efc22284618c3a4402222c08b002e0aac1df86b310c2175412790f28803127c87943bf802e0034155808b077e100498f800d093e3eea200c6b310c2118430e85c521e90efe00686b310c22f240ca83bf0e5a3fb21dfc1950e390aae00b86b310ba185c66d420783c6005e0458179002e1a941df800d040e0aac2008e771daa397426e848d087b124c8b9440182b61112155c00d03d21a12103c2070802117404583bf002e1a1400682ab077e081c00b84010d0a022c21e84c708bb0f3c22e42ab855639c2263c195001a175427688331606394a1dfc3bf1d7a100422283bf840e005c2008e99011600341df8195098e20cc3ea8b031586394a1dfc08b001a1a9435b83bf09da3a1413e89cc89db2d6c045440182b6005a103c01701161004352800d09da081c0158195174e1d7c7de4401802e1a9435b885d077f185c593420790ba186c30e907e802f022c1df801708023b5476e8e9b0c3a06542ea8833040d1116894885c8803005c31d4149908615d200bc017077e022c20081490116003421e84c7088a3a94738861b055709ec15544c78fea175430e8f0c888b065441987d502ca2b0c3aa443d801a022c73f8f0704f6187415541498292185c42e41498d5600340a485de8803005c355800d09ba022c527848d0926052402387bd040505264f4814903ae15d20a4c9e9107a00ac0a48ac307af2de47e141498ece2f2200bc3bf0116005c0068149225217543ea885d1db63b5474d925d1ced05260a48401079e3fa442e4017877e022c00b83d71db63b5476e8e9b032a1f843ea92a70ee90f5e1df80170116003401583d716f2417a1ebc3d7032a217430e8fcf0e3a44b21ebc02b16f2448a00bc3bf001a005a1e0c85d03af187482740178116005c0a4c43d07ae18747838f1116963aaa00bc02b0caa005c37a861d1fde3ea47f18b671fd9005e015827b12421f344f48633061620f4484880902921bd45d38b730c3a0afc0fd81d7078241ec84190810e3630bc37d84c7002d0f06561824922b10efe1df86ab079e178452787b6877f003404583c1088a0efc1e783c1088a3fa4045885d1d0a3a0c4e88e70888b0f0404584452252217476d8e9b08c30a1c4e644458782022c1e78401088a117630e9356888b0f5c045440184f600ac3ed89212092092499c86f487830f047d983c10116100421ece851d0639c4743827d049218742d444018782022c015840104fa10f430e8fa913a23fb221ec5d50a56205c3ea8903031a19a48b244019f4e254416343c181160f0421e8edb1dba18743f0852b0faa240c200443d8782022c01586f50c3a44b44f48431907a2424200c287241a2a5495343c181160f3c1e0898d07ad0fbe013892087af09ec45143c1811600ac4f4883d04f62e9c8b2818d03a2255c15d932f094a0f04397843d06e21e9a1dfcfcb1cee3f3c7e683758846076422242ab8116175440b87d50326498475141e98d560aac2ef84dd265a12342b581e92436214433787290c1507a699686ab09ba123454b83bf09fa173c38b860303d2319434142ab89ba1aac996848d0ad60dd490d88510e52276438783570ce20aaa1bad32d0d561374246856b07dd022e007808a863b0cb41b4825b0add03de013802b1b9d022e3a784bf079e022c3a780f70fe60a4e35987b682971acc2a592a105fa495c6c1877281ef03dc2308eac81ef1d3c25f808b0e9e03dc00691490d6636441ba84310c5a161a07bc08b0e9e0a4c4b080f702960034312849308ba0c7466a82df0526258435983cf13ce3eac756850b02d60f5c37a414b97e6124c39c40f781161d3c14989612292003439a86b312a63ad47d88f4d200627a409280030bae23f45e488871002206c31684bf094621d460290370b0e100412882df0d8a1b1c05480f709fe147c0a542938d6618b44a440fb866627645b1829301f6045c4fa49c38d662fcc95c89c293cf24f40a149c9840621821c4cbf307120eb24b0c3cf12c123468d386f48cef1acc2c8408b801e022a223c59f0cee111a451c5a91d92092474c47f7801a3f0a3d9c4df0de91d6e30e90f48c77217426fc61d2191022e0458eac85a31aac168848c811718ec357862d011511860d3908e81170f3c3ad846101d6050c016808b09ba194c3d9861b1d6d022e230895301164232230cead205a118425f875a88c3118401584df213a18144068f4689bf11843ad89530fee12dc26f9091005627a43028857101a23448d547f78d5e00ac302848d0926228c848446180561d6c4a99037213642e43fb84610dd642d23fbc02b12a642dc12487f7001a3ec2329c6ab09ba4cb4246851b09261b2c001841b110e194c54b408b80561aac26e8003110e022c24649c78c3a42521bfc6ab0332137400a89e30f6e1ca41e0837f0e1d26be0068faa92c300ac5bd49538d3e1d6a0f6c1a503d912ee05884ba8a6b16dc29a48eb8d5a2722168c6a905a1213600788ea88630be4218480d84a22e8a308c6ad0c21) (q (ReplayFast.packedGroup 6 0x3872223c00f002e00bc15590db001a005c84481951f6e2b4c95390df12fe20d2155c00d005e1acc00b82ab1292111c8358e9f1f42003c81981d90b8241bc26e8bf309260df43bf90688b8325241ba9070888f00bc15589490d66005c0078611002e437400b8fb7005e0aac4a48447002e1acc2e090e10efe13745f9849303b20df486d45c1802e00bc1558949001e111c35990ad09ba1dfc5f984930b81111e0078017005e0aac4a486b3088e18467788eb11dee182e30c8ae8888f005c86e80170d66111c31d8fac888f005c871837521110f0e00b90e0855700bc00b8143055641ac74f800f20660f0c83784dd122209c45c243c39f42003c81983bf850e2e12155c143005e005c007844707863bc477a82ab09ba3bdc1df861902a50f0e0a180290eee221c1e183bf09ba453438f90ac877f1acc1df4447801e005c3058ef11cf60aac7588ef7050e111a305c00f002e182c308463b9fd22ba2308c02924de1bd2305c01707870644844402f802e00bc1e180b12179171600b8ec08ad7199c5b043c3878600bc00b80b111a90f0e01780b1002e410c055802f0162005c2b5817904f617141e181e90c071374355848d0926173e2d890da878709ec058819307863e122e2c0b1048515ae2b5802e8b8342a42c3ca6f1e9115ae00b80b108b3003c84443ab83b218645e843398c323b32017c4592186116475e8459207e1164007802f00b2432419c83aa89ff186457b43aba192186416883ab1ffd1166007802f00b20e6422c87631d32413c81683250cbd03b601482ed01d91166007802f00b2116476390fb211e13fc2a48979265a00342b58fe707562d5c30b82490bbe1a947f2456b84f625e41d58afd0c2e09242ef86a521ed13fe27f851f801a3ef227fc3990b5a13f601482ed0f9913b6123857289af186434b92d8898f089424fd19b0b191166007805908b23b3430c800d1d5a14ac8b5849e8757152421a83ff1056124c247848b0bba0eac629449f9cea09ec47a4459801e00bc02c8459093e00342638fab0673186419c44c7886a0ffc2a4932d064a1864849852b10561e3413f890309261bfc25b848a893f1864006849f0672362c7c9449f8c32127c26e86ab265a123429884930976238a24fc49f00522bbc27d8ffc893f18646994459801e00bc02c87f708b215249969101212a09f422793231c51116684a901704f62e12225c9db0c190dfe2518090832f1864509402f801e005c017819720d6414c7018e9f2066008c0ec8b73001a3e820cbc00f00b2005c1bf80171d82065c00b800f00b2112c86e80170c32003419c8fac889700347ec4197802e00bc0078059032e3ac477b8ef104f6111e30c89cc832f005c86e8017032e18642ea86f50faa008c6188e10832f42bc8a781971c8d00be00b9043001e016400b802f06ff425c88b91131da218640ec837e87a300347e3437f802e46a484b4375850e13ea017c02f031d0ce60ec91a8831f005c46a402f8062003c02c801706723ac46618cbf1dee3bc413d86190b52302437a881705da0ba4017818f17f10ce602c800f002e438c84490dd064b09ec27d42d18c320eea15fc0291d810aae75881911d3d016600b83f3001e410c02c908885271b9c11a424f921a0c945f94207849640ea09fcf3704923d3a045cbe1027e496a02fc27d025d005e02f88ef00be02ac1278017011600b4745854b2542135c583408b879e017c14987f8802f0f3c00b824f0526081c155808b00be117407b8ecb065a0a1c0c6881685570a4c02f845d0de90a4e00b811d049f022c02f801705261abc2f488611d7a093c1e787f88527017c3dc80170116017c37a8ebd049f199407b405f80be1abc3168016840f0054149405f80be0f420efc37f002a13745f986b3237e184419989c306d6111c387405f80be005c08ec6b3127903ae5608fbc81c7054c1ca405f80be217430e87f680bf0f4400b805f0d5624f202fc63b002e24f4045802b002e017c5bc910080bf00ac490823b0bb627a441e8a15254d005e045801703223a6402f80170116064432f405f81160f3c00b80e31292050c092802b0be247bc0ef805f03224122071c02b0116017c00b81910d5e0f3c08e84dd01d600340a180e31f3e3e942ad861b084607643ed88e915d5038e1e780eb028600ac0c881250be247bc0ef80e320b1077e01584231d41038e1e780eb028606440719048823b022c02f8017032200ac357811d03be3e9c83e893722dd077e0c8903f005609f40ef411d8116017c00b81910056047414381df8fb6412208ed05d089641f202fc0170116017c0c88e98821b07ec19c830b057e077a02fc017001a022c0c8805f1f3a04340c889e9107a41349329046821b0c5435784dd0b820b4202fc69f002f005c127805f021a19fc73a84dd17e6124c0458ec522e6396a086c017049e4cb426e8bf30d660f3c1ba82070f6d017e127805f088a116207dcf5f1eba07641be405f802e2b4c1558017049e00ac33f849f263e0f3c00b824f00be4cb426e8bf30ad6124c28d86b3023a04341ff89c901f612d224fc017049e0aac26e8bf30926022c22c861d21ea45cc7b244598056194a1e0c88707110dd62b584dd0112281c2538458849f0dd474c808b06ea093c22e8b15002d093e00b8ad3001a0dd40458207049e3aa47558e711d461f8414387d524c1) (ReplayFast.packedGroup 6 0xf461da80ce879b024c1fc43c39c02009406743c1884a076433a4389a08e0ee42ba885f13090dd64c28574819f1814213918d019d053e0138dd881a70d3c1cc8389001200340a781930322034c7898fef00562e9a0a7c34f079e09f41ec849903262734954883d13d20dd2069c3d9092a2b1c0c9861d0a4608244e685750b1a2f443f191a304f209ec13988af123e03149108a47048208840fc87d926be162426588b50f8a31cc069814f00350efe2918a3e8713003c1a78ac71e890dd6073898d0dd63b22096c19d077a348467a801f0bf204b4422845e869f005c8228017069e422c00b837510ca3c3a1bac9b30e8d0d3e0bc801700d10cf695a86f4859f00ac16742378a4608da16ac49b0cb90b3e211868a8557187430d9154846f100c5fe41fb83f60cf211ac61b211d005e0048016840f43840138e26828b0ebc0a241ef804e38320efd1c50bad046e08d8104814704240514197979a38a20a2c5d50faa0a1c9538afb12d504fe12490b681f71ecc85e40f3894a25c44ad40e9827e091c10340db8eb6436a061c1d7208502d64cc90de81671abc950854b256e1884057c8550f061bf2017c4a3134d005e00680af005e005c1cc80b30b5902be01780b31d16003c059802f1f2a02d407d80e9005e005c05880c3202e111c0578ffc816703ec00b854901b62432057c0af202900be00680e9002e02c40798ec701d203cc00b80b11f7a00bc07d80290d6602cc00b80b101d203cc0078029033e20f484790f924ca43ba079c0f31cea03ec00780f3002e1acc0ae8ead1d963b144808e5a81e700a401780fb0d6603cc059c5e5016503ce0a28029016a03cc7e14145801e05145c282870c82066c8794145816a005c2c380fb801a005c07d80b11d8e03ec75e80fb032e07bc0a28e75002e077c76684d71d59065e0cb80fb03de3a2a0cbc19701f63af20cbc0fb032e005c0588ec6832f03ec0a2823505da18640cb8e85236a39ca0cbc2ed01be065c26b8eba846b03ec05a8ecc828b03ec0bc814481f708dc07d800d046908de00780fb016a003400b80b11f563ef427f8fc2846b07bc7ca40fb81f603a626e86ab002e02d4996848d0a6214f425d92b901d103ee05581ef01f6405405a800f01f6431c01480170162067c41e909309fa30c48af40fb802e02c405a800f015607bc07d8ffd202e0dd480840fb801e02ac0f780b5002e02c4014819f107a03ec842833b241903ee13f80ed01f642520f7c017005e152421a897901b64a8c24884330d4a0d3c0258cf902ee0ca413440db81b6005a0f4c0231bf1077e26e8c34831f05ac0a5c0231c19005e00b85c482834a842a58996816b24ec01740639eb2092c86f405985da15aa00bc18f00b200bc0a585e5002e050435981df0bbe185c87082870baa15d47ac880f0faa067c06580b500c648320a0c0ab0282016411a802f0296005c0f481ef21c107a600781e883df438c85e85e5200a1994218885b179905060c7802f0296003c0f78017046a01642f2814103be111c05590e321ba43847ac81d9050e1e340658b87059e28f20a0c017028208d634f814b802e23540a58059005e005c11a86b3078613745f980150926278c4ec82710b9d08d60a58059002e438426e86ab046a4444246843d1ed108d613d86028283016485e926f04f605048dc90dc829700bc0a5811d002e01640a5815b217a436c86f87d11eb1052e00b8059029608d446a414b80b2005c11b800d1f6e0a1c86e91b922d614ac86e861702960b5211bc01705560f4402c827d046d0aae00b82ab21790b561df900a855701641438237805e005c86e91b9107a20ec8cd916304760da42e04235a1ba0dd487140b38bb2177a02cc01708b100be0598e99005e0aac059823500b202c476386b30c15016605980591d9908d60598145801e3ab2059c2ab0166051411a8549265a413211ac02f055602cc11a8145209a4cb40108531209a3fcc26e84bb0eee0f020a2c399005e0aac05880c3016608d40a2865f00421bbc2238763015f1864057414581660aac11a8021209d030e35980c303ee16742a4916f028902be14380ab02f21acc0ec878d237221e441c84b723c224345f9851b0ea60b7c11b82d503de28f40578ae6846b00bc15580b3001e10b481e80b12072279444282351fe2152421a8b591b2108d6059802f055610b4007903d01620b4481c40b3805e1acc15580b302bb188c66d40fba02e2e1487d40db899a036a059c02f055601640078235071218ec0598549265a25d430b8400816702c40f780c3015602c432984dd265a2fcc298849309762a5c95c815d01f60f3423880cb0165194e87c90f3172240521c4c235001e0164155802f0712152499690928713424c7fe84dd265a1ddc298888709760e2211ac02f0556016400782350c77016400789af0fee18ec0068fba8c7700bc15580b1032a245430c851e888f4ccc4d487a2846b02ac37780b10d66111c2c38375050e43bc5158195046918462a489748b0f02c496385d50eee3ff42a484351b220ffc2498158888f1bbc05586b321ea42540ca8bd7046b08ec11a834306960acc1bc83050a9225d430b89148557005c8218017055600bc359800f088e4cac00685870d66438486d84dd17e6124c2e789ab0d19161e7d690a9215a13745f984930b0d111e01782ab0d664cac22345c190b6))) (q (ReplayFast.packedGroup 6 0x43b2275c6b709d613ce1c7814c89d7050c272d0d901de0e760058fb685c307cc0b4814305c2156c443889b112600a427284eb083e0e72275ca8d1eb1139601490df083e182a173c00b1f790b860f981690286121442b855b110e00a41cc8adb0716092464591ab0ef623e417382e104020ae45d890d91ace0edc4388d3915090e2e0ab90de82d3196c27281f302d20e2c1db86a50c4e12b42ef877d10621a520b4c65b09ca07cc1db901304920e2c313800b1f2a204c80a816923ca14f440b81e9117a172c27584f30a223cb413580cb1481205e1248a9b16410e2e1db9011084a21441c5917703d214ac99185470a59196e0f9802909ca196c342c6a510d9196e2ad80290a120ffc210889310a2175c40d880b090a215c418800b0cb6092459e81670ae606ec87a894721f5196e1f98fbf21fe43dc342865b102e43f2272c4e5201a139442a81f290bf2a9425f901690ab21140058f94908b2a0479644e583e6002c422843180523ee41db8509024a10c41ff90e70c4e0fec1fc851b0836253c036810909ca387a422c00b0ab6221c1d9849b108921462128a7c908b03bc78c40b780ca02da215c41f0855205e28d816883e7442400790bb001e07cc75f47ff899e11ba263d3430de907ce40b800f03e64d0c105c85d219507ce0078f5704161ffc0f98817001e091c311841302b6120c99f84ab098d210e0058fb49077152429cc6a50a7227ca0f9c20b001e3d5c31193230a364334123849b2496247445388051066463405381f316051ffe007820b10761ffc3118413090640223ffc00f0416188c20993230a36434c12490cd1eae21f43468edf0ffd20ee40b800f184600a447990d28417003c70d800f108620ec011820b13ca43442d582c69087003c40b90d69077003c70d883b219d00ce1de87e7110a007c0198cf490770ef441cc19d05e7008c179414181ea0502179c08105e5205e40b8cba834f069c8684817902e4422412c3250ec5205e40b800f1d7e3d5c865802b00163ed40178b9a902f18a40078f57048e002c1f98fb5219a032c24d89d7123920460118e1e8ff725f486547f9883a2dfa3fac13701fd1fce8fd8fbc8fc31cb486147dba202186487c47d9a1fe186487b415382a633d229dc08d08f1046e29d833502351f46192906a8f8b1bfc481852a8f6f1a4486d47b393d643ba3d3c0271c311e8e4d890f88f2f2044690478d848e126c5ee81668f0700943bfc3b70f2e14223bad01505d6404a3adc49307651d56192907e8ea733d486742ab8556451430c914289bf137c85e474f9c56441c59691028e5b1864864472b888a49ba394c0cb11ce175a38fc25114611bc619290488d2b403c8038dab1e59036606c92ca8897112c307465fa3f615d2296c619202d13ee2f483870c9911b660d8d90864b0c9400b86550e1d0c968228655064a11b432f869509f640b474c904300561bc450e87da88db195423641df898a077c296894a8d2b195427d8021205a197e32a871a8c7b1ddc31e4287850e1a5227dd045064a11b438d84330e1e3ce48278e99205a076424d84fb01c609c41d7865f0d76413425b86ad0e2e0eb411c83511889197e24d88250cbd1c7624d87fa864b11b419281a71d310c963878325001e410c37cc021205915c600b90408a9f15c42a7432588da1c6c81f84cb209e40b474c83250df11c6e26591088e1f132c820446d899611b2381c02d154d1bf61db8403004e0fa237dc3b70dcf26144f2467b8992304222cc4591002370a164c02b0b060b2436546758a9219ea2d3c5a70ce91a5e24d8e568b831704389468b977a203c5ba468584fe2c2a341c275206901be011806e8ceb295c2968b288cdf00a428b4669883a259a265c4cb209102ce0a080b28c770ed4320460b9126226c443839c8997132c30586af07e6410c30d841d119a2d4c823460b899610cc305863b0ccf1acc329463b8c76413a32dc2ed1b3d18ee81f863b0d56194e1db86408c8f3ce4749904a8c8314ac8bb83a1254a038a31dcf9d209a1324323460b800a10cc74c8603884a2ae2057c6210d5e496c2478997015d17666c88ccf121916661db80ce89df152424784910a0a13bc2cc8a1086eb0edc1ba45398a7212422e2d2a1256e12dc249858084b309648ca4517884a145a2e0c4b7232d167631187c68b1333cc2a683228997412482284cb1f3a21ec41044cb899615ae20e870314f9132e1db856b1fe610c4265456ba0860edc2b58a7d111245dc8c6852b0866161e4c383928ad7109426544ff876e10c226ec6230bc246fa26bcb0519e6106c1ff894489a70edc21644cd89c229aa265c0051d3101be040806f0c65117e212802301e102e613d86d1098602e2149c29304710a26475816d01321cac39282888713109495942a387120a8c83090310042419430c876285470a8c82144358336268a151c389054640fa1e1c61710d50a8e21a83c308be0a8a25dc3b508e3126c172445fa08a411c1da8c2106232afc82642a3886a0f0c8229047209619b41da9197150612dc2608f9d209a05b415180990d5a0c4222cc0250bad111e5df8f388787411c1da86170c223fcc06783c3005216fc74c443d8126134a21ad02d004210ca1bec37d11be196a219d04f0c324122218c42500520e2a216c49b01c5108e79c886f0aa110061fb841b15390e2682183892081) (q (ReplayFast.packedGroup 6 0x33cc20d83ff1a8e411a2b1c0a303e63fcc2ad88930ac604d22bdd0450f4a411a2b1d045179e411a292d04f208a3fcc7ce82ed1381143e827904d1fe603b47ce4447a08a111c82544eb8b06410a25cce1d0c36388a232c98d10063b02231cec11d9a2aec765445d88ba4d5c30c8ef0861b0ce47634303a1be13ac87042e1805240320ded3212179055e5d08e8a821f438461090de8147028c75e81f3174a07cc0518157021e06f485e861f058106f60ab810f03e6028c1cc83b7097225b48898851114a224424992b7037a15d2087c0a3021e42f405190bf03e6028c30f82e117264c8c20d851b14ae309a170c65b1c31021e2618086855322444838442821f028c0ab81f3021e05a4186910e82d3188c1ba410f83e6185c1db810f0bce12fc0de84d5103e20c40b483ff072621fc8bb885105c105a61db839907f20fec2a2844908c6119432681bb0f2e058c0c6860f0552447a087c3b7021e05a488c91251512002c7e54169884a186445286072255043e1db8399021e29f4444918d0b0e05a20ded1130c32445a087c41b160a25b2051c1bd021e028c18181f289cb29541d941418bce056c0a04303897e1ee42ba888511221bd41db8a7d07aa0e4a0dec0a3037a055c08781f31d821a9429241bd821e028c0f981bd1d863b047638627076e167476584c1060506f608781f3037a3b0476686230df506f608780a302ae07cc32a81bd1d81043e0f98ba5021d0b2620f82c8821f028c087815703e613940ad850f0d4a4374292c9790bbe185c329450f8d4a186432944e589ca1a9429284250a1e438a292c4e521c6152458689f28a1f43ec279c97900b913961f992a11eb212dc2158247095a1eda19bc5e70d461534582805d01ea19620edd2c1066d043e0f980a3021e0f3c4f481db071e13920edc6b709e5043e0f981db021e43641cecaab0739110e26092b30a1e4a1a186c3b70aea224442886d100163f52087c0a303e6043c186862706e9016e2ba88910fce016a1d8c00b1f810d06875892521c90c36087830d066f180c873430d821e16742ba8891061a214487c430d87121e8a087c201021e4b0461090eb076e3d6c123899f05df002c7dc410f8046185c177810f0bc624941868b932646104c347841b0a3619348eb8f6303761e32186c6171c4e13041db830393622224447918d23822b541c9410f8caa30840118617061a0c0c879819d021e06ec2f38b930826193420d868717d10c3630b8e211c4e0ee41a08bbd09824a1c41888df0fd21a444448241231a04b2181c4c1113d0bbe30b85e7103e0ae45c993230836146c8eb87da857338a430c8e228403185c3bf41dd8e924a720edc4bf0145016e0ce83b9003e016c1cf41bd960a18a42a692ed19e60e6422485b70b720c0a087c9b51a4206741dc805b0d81028e0ee81bd021e055c0f98ec91d82092406f8399076208242b185a90ffa468c19b827102ce05940dd8201061a0ae417781db08861bd47638ec501ee39640058e5b0ef239d406580a283b709242d482092346059415c856302ce0c3410083370a5645dc2bd8c25073205e420e8adb196a3b3463987eb0886245c42786e3073e076c27a866b0ff21c8439d86c285df1cd41778adb196a219a1d8c2490c3a3b3495084b70d3e0e2e3488ec486ff3c945278f2883bb07cc0ee81bd057b107c01580030c1507760ab81bd021e07cc0ee82bd21c63d64124837f15190af61cc92b70762124c2d241dd821e437a0dec1bd1d8606f441b81bd03e6043c4568ec0837b07cc087815701be05e415e802b083e27a442b838b0492217464591ab0ef623e43e4861d066e080418682ef10d2212442781bd03ba01ba1c5c02b07150af686f90d902f20af21d8c7350492037c418885702ce059464591ab04020cdc18682b905de2b6c1d8410f82ae07cc08784b988560b061db8c530906106c1ff8d24821f07cc08781791d860af4764410f858214940f9810f0c4605e415e83b721da092437d90e7082621f434687dd13724392087c62302f20af412490ed1c3e1bec011810f21ce0b1c87242bd876e09243a08bb109322a241758d8d033a221c44184b910b2232c64582bd23550b0687481f3076e188c43e83b310fe220c8bb91c10582130c342c00b1f7d196e011877e8a4b055c26b81f28a2306340c542e1a23226c48934169a22a2ec4887415782d2401c0b48ebd02d207cc170802902ae42f2170c1f302d20b842928511217d18c6014886c8a4b1ddc44989b10b3a431a170c16905c207ca215c6170bba194a1d3c3b71126221c4c142e1a18a0edc3bb888718e90aa63739122821f0ee441c4097812e043c5b1416982d20aa474541cd928e19240e68128855305a40f982e11d82099c2eb91c1123e10ac76482a91d86299434242a99d824d4c5ea85250d7e12dc2608e751d8e3b2c35082a9074e1c5c766898d0f1631b2215c6052346175c8cd8249167a15cc7628ecd001639d4398869f1d850b860b481f308560b843188ecd0cb61864342c15b1d8d196e2ea885909da396a318c92314a23b12170c16905c110ae0f9816905c23b24124842b1d9a15cc42b8885151a396a215c631174223e40ce869f1d890b8676180ef106d05a60f9816902860b84215851180521a12275c9dd21b510ae17081f302d210aa272d2b50ae910ae0a1855b113613ac272842b071e) (ReplayFast.packedGroup 6 0x22c0a190a5024a2c2c58f8b1904e21bcc62c8345163a3c0c20686db0cf236420d3c02f0992016c0d383bf099201944a48143005214ba0d3c02f00b601941f981a703b7188c30841a789921acc0d38aa50c6240420d3c4c9202e19bc87d402f80b6005c005802f1f6903c6150834504661a745dd86b309e601741828a8b03ce33fc38885ff14c500be0d3806500b603c400b81db0056056c869802f1ead076e0ed8735073a1acc27981de83b7005c1a381db0466435a0edc01707e645020d3c1db00b601940d380f08417104497f41a7879e069c00b9343002e0f3c10541db80ca016c078801721961acc02e84f3002e402401486051dbe25fc66641a7802e252418a83f3028600a43028edf199a20347ab4155802e432a078c0f100b6005c0d340f180b6076c078806500b6005c0aa8231226a2eec34e82a106c608ec38c82d7134214cc898423182aa02ac078805b002e01940ef854921aa07f64868d910a0a14d45dd82a106c61b6c25a41df802e43548048bbb0d3a0a84014823b068a23e4182818d069a298a0aac0f100ca016c00b90cb002e4cfc37780ab02aa15246c8898b092607f41fb40f181e2016a0edc0171085055600b933f046103c600b80e587e6432a02dc05b1d86039402d833d03b603c402d80e500ca43640aa8143141243aa0aac41f0eee05520edc1db01e213242c1805b01ca43620edc05b05dd03c602d845e81072b2c08b832b24a204f48b04071883a2ae202dc25903b6077c02d80e501e201940388ecd0c3a1cc447b814308c63b1435682a11cb208e417b8a89089901c6038845d0b4a020c78540f183be076c038805b00ca03c41198eca81e3077c0ed807100b6039476580e70b4901c61ef807112960f74078425980b620da0efc05b0a1d076e02d80e51d81016e0ed825907c600ac3e480e500ca077c356800b050a161c98f932b00b50a1600582331f79077e0ed825907c6077c1d8425981ca002c7db80e503be076c1d3828500ca0a84356823905be08bc11d84c307ca0d1c4e087b702862a2472c82f704b2437a1f2c4c3077f438c55290dc850b01941428a0921ba13fc0a143a783be039487041db874e077c072806503b60efc015800f098d0efe1198506874f03941cec00f21950d1e8718285846643820efc1df0982160c072839d03bf03940ef82850c0d077e00583e500ca0394007834724ae0bf413890cb0056077a1a3c00b0dde003c1d3428581561bbc00783be83b70a14072c06501ca076c1a38627086243ac150803d045e08ec58d84f789ee2bd2218c0e505de019407281db068e132456983b710fa16020edc0e51d86076c07282ee83b70394032851703b602fc05584312019145e072845f801e4332226c2591d91039622680e500ca117c28b84990a4a002c7e082a1045e08ec34684dd1f75149626086270b65145e569868488bf11340728627098616cc22680e50c4e01949b38bc900ba1a9c53b444d81ca02c442180650162189c56990d309324dcc402871f1ead10a61ff8752874f43548048fb50052131453989d281cb03942268065074e10a400582a1045e0d8c11d8e751512169c3928ec888530c34765868908510e9e072844d00160e9c7de8a811ebd0e9e0058425074e3f0c30c8ab8874f130c22f8425154a47549ac8e2881cb113403280e5054208bc11d800b074e169c73a892315123b221d3c00b0c5202fc28b8f950eee0e9a28bc629017e130c422877700524dcc28b8563124643da072c065089a039441b8629145e4d9c76240e580ca149417380bf00163f040728f948a4b02fc30790f90a4a4042307c4c30a2e00a442f8774889b0194226850f0542003c005860f06c63ed4007864d21a61c947ab8a71219d193600782a1045e08ec24c868d09ba433a307c2a1045e08ec00780bf0c5225f480480290eee2a6c9b98c16889b143c226800f1086141c007933f0e3a3d5a226c065089a181e0078842889b02fc2268029108d1136283844d001e2e6a1c4ce5903a9039607283888a5b14b4808405b801621747db90db0986016c4f544439126242c22142a98aea0aa42c64603a63e3eda230c46121c1169e7628e7509861a422d2c06500163b1c7608e75083a246499e814314123b322c3d0dd13fa43ea2b1c5170f6514be2c1851721b9149631487771779143e0078ebe877f435c86a90cb077e3ed204ec09d13f50cf6297833c857b008c70d4285801e069c865423187764022051c3b50461019603280a3207d07ce34b882080cb028c74c80a3050a01940f982bd208513ae8258e011e72008c43a428583e6028c265862700ca0b040f980a300ca13ac1428ff309961aac02e848510ae3ba42ad85b7044a1e54572428589d6028c005850e80cb028c03281f30b0e4112032c1f3014613ac2b19045026a132c3138065124a1b32032c4cb0c4e149482682850b4e1a2c13f82df00ca077a257c4c9095e4a722b1c1f3014641142b180a30269158e265862726ce411a292c0ab0a490a161428bbc89d7158c34f856303e6028c2d28603254212dc27546038ac607cc05185a50d5e050c2ad90470b6f221c44988b68b4b0fcc2b1c1f30146158c2d28ba52085169682289230b4a33cc0b083ff209a130446c904a8b4b3fcc07781348ac7028c82381f30146158c1da84092085161e1c790428ac707cc0518563160a))))) (q (q (q (ReplayFast.packedGroup 6 0x422203ac15f01a501ae01481e880b300b415f4047800e00ba00fc2c300e9007674c8047208a00bc816801f20821bc402c86eb0162410c058801d000622c4827887b1a55016602c80212086011c33683d880cb4bcc4588c0280b30164061801d0de90166412801f808e4114017902d003e016425f809280b3155c02380592086019403584cb070a000c221904c80cb0194035d3231726146c20d91d7209901961c2904d0006224c2bd4059803e132c1cc802f00ca0a8c2f1805880cb16740354059a6a2410a00fc047005e007c341805900c9028e4438b6880b30e3c2ab801f808e411402c801f00d7007406189b6803f011c26586270cda102a00ec02b2085006e25b82710c0a1f8c2f891ef0102006c1cd801f003a05ec06480c700d5006e13880230c0a1f8c040806f00da05ec09193750035028694982ba80b30e64023802f00b2411405083cf0546137481f40a1a086024e20f802b0b16413a02cc02f073201641e782a30996189c02385e1037241341c2844680b710e434785e10c4e0aec4ab851312aa024c957880680b3011c02c80c3208a132c154805a80b341dc83789fd2105011e00b9041005e011c37c8059008e1abc26590432656411c1da888b112617142ad814280b3011c35784cb208640fc015932b07a2411a023c0a3005e016435584cb2656218406180a1208e25e40238ff28147016435580f080b3413409a80a300ca185c265903f209e030c09285db0d4a069c0dc838500b23fcc0a8848283731a3c20981cd2645069e82589a5208d05461ff84ea824b0494827802900b104d6051813500c905162648145036904d681f904d04fa194c3528646824b3fcc4bc85de81e3132c995863b208d028e01784cb043e1acc33380a1802e075c04dd32b05450196017902c808f156c2db402f805e3a64023802f208a0194017857080cb00bc09a802f0996026c03280a10d66049405190430c4e0fcc8268ff300521ddc3198893101203c2051c125079e00ac05141258d66132c4a484f3018641344ff904281e3315c585841b04e208e4042845b0f5e0c12051c143083e1ddc30540a1805e011c822409b805e3a6404d8047005e15c4822409b80ca00bc26582330d5a011c82280f10186410c20f802b01464cac8234047805e019400580471ce2003c0f98e9c808f1c6c09a910907c6410c313804680b715944ac83b520d1011e366936704aa411a017c06500b600bc023809b177608ec15086b3002e4cac09284b707163afa04dc05b002e0194359802f008e026c25b82a1014225245dd867f0d3a0d1450781fd09020b5c13787250db23afc4508ec48143011c03282a100b60d140508bbb01361a748fa8a63031a00bc25b823b002e059441691771a7a3afa050c05b005e0fcc0a180171d8e3afc3818ec0808f019402d802f008e2524050898d016f1acc00b86531d7d0286308842b0115011e017883700b6011c0a1802f00ca119404586b301423b2c76084c90cc24cac76240a19d823b1c1338aa6808f0194017805b0d66028402e808b1d961324569932b008e3b140ab89ea8143019401780a100b6022c359830d0ca502860328b4f00b5022e00b8ebe805f019402d80a105420d1434e8bbb011602dc17b802f096e2fcc58882d707120daa017c02f00ca016c359808b01422eec11d80f10b064cac3db412597e60dac58840b780ca016c04580a101e20a841a28bbb047608cc34e83050286079c014867c8143019402d808b001600bc3598125129213cc050860305923eda050c0650116049402d86b309e600bc05080b709924384015841f01464cac87940b781420194045812500b61acc279802f138a4384295857522ee202462b8f59033e032c05b40a180ca022c092805b0d6613cc4a4802f08c213240ad932b016a028406d4125824a019402d808b02a212dc5f9849300163f04359815b26563efc16e8fba82a300bc092806500b6022c00581a71f8104960a8808b005e019402d8125028606e425b84c9121a146c87084610f8106e601486b30b064cac1e890da824b0544045802f00ca016c359805d024a12dc2648bf3121a405488084930a361ddc285848511fe0b7c1a1823b0dc243f4363873f0ae90496017806500b6022c0a886b300ba049480a815b164202848094125805204920a8c06500b600bc1f981510285069e00586b302b64cac7df80a11f75054601485988117002c0458fbd011600bc02d8065034e25240dc8fe903be12dc486851b1f6e00ac0a841b98a9224340058fbd096e1454448865e834f016c017808b034e050c0dc800b1fd20eea0efc9430a2906e6173802900162a9c7db41a78116002c7de808b00ca016c0058b4f1f2a0b447e141258d661f3c1388c59068a021411d830511f20d34288408b815600bc032805b01162eec34e82a10476049404d84b7034e050c4a481fd06c61cac28d82d704de1c945ed87b6834f0a841a282df0a161ddc28d88870eb6364204dc2a1068a243404d8cfe824b019402d808b015604941f9854903f904965dd82a107e60d8c16b83450d3a0c141b9834d14c614cc0dc408b805e019402d86b30116069c092894921c21cac16441a780b601940ed8125811600bc032805b0d6618c480a408b805e016c26481a7079e107c489888f1016022c26484451389022e00b81f5099202ac03289492422) (q (ReplayFast.packedGroup 6 0x4ca413d933f1d26434c2b38538806f00dc85f8f55217602c431180091d7a2dc419d91c100de2ccc9254037806e03aa19cd0d3269a433a075c0030dea185c07580b12582033400687f281d743345ca8f56806f00dc07543179cb60ba6002819681d7008c075861705d2195430c8339267e4b0497b8f6485d3185c59a82a9054624c4058843706190aa67ab80b11ebd0a8e30b90cd1d7e4d2c99f4169804605a40a3cf570012396a075c0230baa15d43ea814703d203ac0048ec281d702c4066800901d5065e7ad80cd1e31051e0a38169910a0aa445783ff001a0f3c86685671191051e0068f56806f008c0a38655006e4cfc004830c806f05a42ea8575100a0b0c0cb80371f76033487240378aea22142ea8805006e0e5c9a6887c806f05a401b934d10fa02a4052824b01960a8a161c19b0065065e442819705530e5c24d83f4832f02ac01b859d10fa28dc15141699eae3d6c066814d801a3c620a3cb35019a0b0c0a380b10c4e2eb475f4147801a434200dc147003605341f98e1d05520f6c28483d30c7105360a3801b029a3d540b483f3062a06f20a6c3b7032e0fcc0a683b7000618e4284888707a60e547ac84a30c25065e1db82e70dea053601380f102363d6400292a1029a3eda0a3c2e9028e006c0cb82a885d30edc0a3801b05d23d5485e84df12be009c20190c50f7e0fa43528a2121810ba618b82e8867b3d9430e8f58862f1cac527846104fa0cf40cf86330c7220f418b841b22ca4b4406d433d8e56293c230827d076e0f6c0788f591252218a044c6a501121242174c6f50aea194c01388850d4a3d6454690de828f006c0a38e1905d2185c19e8b3123ca389c5b084d510ad0ba60a3801b055337644af8e2504b31a9432941478036051c7aa82590c2e0cf43f09007149e009441390c70c66221c18b8a8d218212b486242599eaa257c3118bc12189051e17386170efe0cf4012806b05d214b441e8a4f2652405429e89bb028e403a0a6c27b096e036209bc0051f7d00d67aa8e19006a42f200dc01b026e387c7ad90bf076e09640a683db004a436426b900c829b4d1c251814c84b30edc1b58b430292096486c802708060aa212cc621168609641a0900d004a264209bc01b026e3d5424d83b706ca0f0c4ef43659eaa05a64af8c1c826f0edc0b4813709360f0c05c83d9268e0a147db41379bb20d9c7968365019a04dc78c4367904e221c5a18394826f162409b838486cb3d64013840316860aa6001888707210a5e28d83ff146509661db8b0519e6106c1ff8a7d06ce0e420b4c3b71686038a0a3c43b01e5006e00d82591c3e3d6c87690bf028e403401282ed0c72139c20d851b0a52436431183fc828f0edc85f8f5b028e185c95a84d50716215c0028fb904f6036446784c91b620d048744147876e387c1b5816921b2009c2018a65028e000c31c90e721ca226c443841b07d60e444ad84530a36124c2e389dd06c9096612c8f55076e0a5c1e184de852f0edc7aa849b05ca431c70c895f02924314860934d052d096612c849b05520d8c1db8821268e0a143014297876e20840a4919705ca12dc1cd8003110e0e442018fb721b64384350872515c61c4c1ab82970d350e6e078802710c50aa626982599bb23d9412c861d1eb203341cd838a84b305a412c8f58803708ec154839d256a137c00d80050c062a049b68f5880370edc0cb80f1131a22e44908427071e006c7db439d8c2e08ec1c5839d217e135442b87cb22c50e761c5836309363d54066839b800a3c621c5c617070a0e2476188110efd0e2624d8362870b185c6ec865b1cb50d8e30b840a85530d8c1c282a9000a0e247aa90bf218220fc7d94389876e00141c2862314d243947ae80b91f750e1611d8005070a0e2470f90d907de3ee21c4c49f22c609ec78c8de9006a3eda154c2a91eaa42fc24d83b712be0b94862934d218d0aa62f683630476188c154934d000a0e247dc8341076e267a1c4c0cd0cc63f02154c62305520daa1c2cf55217e2a047d9436b9eb6257c874436382d20b421a6c37b06422c4a1a3d31f00ee3eda19ec61705810bbe2708b9706d61c52174c42b09a90b9e215837485bb1aac0cc42db80d61bd2168c0f10de903fe1af810701fe1e842a742cf82923c12164c4990c79034e06990ba85873ed40588fbc857f0af475f42a9819a15d444282a909321f7c28d8601072d0aa67128fbf10b6001476442a39f7e00348694285800a03c2122c1cb050a0da211fc4e3082e19420e9c49921c638746af90cb0466000c0b588b1110e10142038bed08fa185425b857f075e13d400680090b6a0eb47db8ec1083624843e6806f047e091417481d318e50a1630f868f17e1099e05a90ff21d2437c71282598806009c29186b883e7437c2c88e2480ef07cc5c980771ad909564ab89db057508ce00480f084634b5473a40eb81d639d20ffc1c702e507f68798ecb169a43e20fad0fd23b22d1c76441f387922e4c6b68d75264507a686680cd1f69077e2f2838705b607aa0ecc41700a5075e10d81b682af0ee40ab41cd870e1af20dcc4c91f6d069e8028fb482f700b4821415781020784445415183fe17e209ace2303b2373a092d0cb21a20b3c75f411b92d2165c80540f181ee115476040d3a17a02c486140c986f2046a044c6a1011101ae0358156818f005c2ec409383de) (ReplayFast.packedGroup 6 0x204437a40c1803200f4960836a807b02141e48103010a195401e8f6105520bac0858f62807b02140588103003221f4313803d000a04e448e838b05460af4001403d810a02c42f4803d027206240608255031a0d8c86a899d1f6906261c481b68273189c0944103810a0064874887d0bd200f48758655166a3d6c0bc8a8d143614fc43f841b21ca45ac0378102825711cc99a412982b2049631586e88233188c18d410b8bd200f207ec1390e15021600a810b01fa006486c8f590936438c04290cb00123b040068fb722e6436c2f2832d048a06341d590dc810b03f486f801921b23d6424d90e3076e2084175895f11663edc87088990e56402c0b682f705e217a412b808503a9042e00c80fd21b217a486f8f5902161cac08c90cb12ba4384119828711a9046624d8821151a3edc44382850005042e86f8f5912be099c86540fd802a03f400c887d07b103f600c92b506d6433400480f99e1e1bd2067c527201503062f28257035a05d203ec49d0311006603e801901820bf42a5884a818300640ed801701824d0c865807d0cee386a060c01903b601f406080150d6602d40f940c18d66006435b80cf018201f4359811d0e5619041da8f5d1c42436c201876e819f18442a48617121a365425b8b650801030600c86b30bca030403e821104ae07340fb82f70e15030612d92fe811b38f44bd8e40810b070c770401980fa005c042801920123cb40468015202502361db8a8d10fe45dc69e84b7186a046c0674019802e023400c801521a50236042807d076e033c1f9811a8033005c03e8e1b004a3d5c2eb8801033e20f497988870216128c6028dc3014a08ec00c8852810b01f400b8179002a0234042823b01f203f470d8f5721a6030480440fd8b3203e6002806a818325346e1408584221794042408d802a01f400b85e9042208ec0468e1b1eae434c22c9008811b16640468b232025023601287b11bb229e47124085868631641a5830480fb005407e807d0d660bf495b854b2542188419988c7056101f607e80150d66005c0bc807d000a082c0f48227010a152409485e9065a0da40e5862f25060ffc77081250e56194a042c90d1b2a030408c810080fb03f400b8179002201dc196818d00fa02149a18fb5140a4352042c0fd02f2005c008807d065a063403b8667068e3704230407d86d2096c19682cd0396005c03b85e903be257407c808503fa07542a0812b082a023492c844100f903f607e801700ed03f607e8f43065a072c16681f503b2075410c847883eb005c0bc8011065a0b340c681cb002e03f47a1821303ea014c23c82f907fe01fc1a2827102fe20f43f38885135a3d5c2808fb483b31acc14d82f9047106de7ab90d3219e3a9c86a40fd81fa005412780c709b613441b481cb082e096c109805281fb06dc0bc80fd002e3d0c6a484f1058506de07e8d49002e05e40db834506860a7418b41b783b235240bc829706e606dc19641d9802a1794108825b0426089c278824f099e13640ec4305860a0de414b431784b60b0e0fa8010852f0c1412d834c83bf1acc14e81de844f1794108825706b507660e581d884274c0c23640c7818e005c543824e818f364446380c683fb014c0288117011a0752042c6b304720214597821281f3001400a86b31b2236544638b650aee031c3ab805280fb03e403e41f5838e14ec0ea41eb8746467c07041e9802e0bdc008829b0689077e17b82388337128c36340af862a02ba0b4d0e10c3643e20a3c8111d85027e002809e821f0ee41154103894a114c0ef838103d503ae71480231d99028656e8e24813f17f47db406fa65610ec994935b12b607442ca89710e020282032c7730b46040a01bc623107500d6087872a803717a400d8037013e3d5470c90bb002e42fc24d8035079e034c03290c103360ef462482c306fa0522032c0b10c52005c85f8009245e3af48628023067601bc43a806508360a5a01ac017006a42fa04fc037003607a400b809f01d625f43148017028e05a40fa8023062e02c424d8931123a10dc3ea8ec5137607f20fac19f107a296c7ae89bb1ec505a600b90eb06ce439413e8226828f25f43148017001248bc0fa887d06ce03343da80230462051c765827d02d10d9e59a90eb168e3b0a0fac97d016218a439a80090bbe48bc0fa409f802e027c6ec8e1f158e387204fc93904660d9c00b86f50c2e027c1c2855f1eb10e1624d8c4913c2436a04fc017245e21f44f08f59001a027a1b3c01721b2009c2af426784661bd20f4ce1b1eae099c865862906ce435413e83f3219a07a424d85b1219e05a48698b9921a2113c75f891d10b2209c5b0900905be15344724169849636c445c816910ad0d9e7ab87fb04cf009c20188751735074e2708088806f006c01b8e1b1c5238646ec80171c3e126c0e9865d1c39074e00b80eb9c3e033427c4037803600dc07590c91eaa42f485d8027002e42fc001849b0a462a7a075c037003603ac00b9343146a432a075c037003603ac00188b106ce074c133409f9f6e027c87042678dea4ad4230833d013e003430141d395be1bd430b92b5067a1f1c24d826707b2074a1b3d0cd1eae435c99890ca81d7009c3dd80f0806f006c01b801721763d5c075819f107a0d9c86a8c1312664aa21b3c6f506cb185c8f240eb802e0f3c01180251d7e402400285491f6a))) (q (ReplayFast.packedGroup 6 0x187c941837300ca00141ff8f23263e054a028c019007e006c0e585eb00a2293c02f809080a30044028803f097e1cac7ab8f5d01730ed44668995083e399a048c0111ec5014600c817900360cb41b481cb000a4a0c10c805107fe02e402f809081730064008803f003612fc39586651e461efc78e4091802200fc2f586550cca0dfa00cc01100323d52008c0b900360244008866511a902e607c80918036004401f80b9097e024406086650012126c07d8be50a461fda07dc02b11dd0306196818d02f200fc2f68017018200244c8863322d605f429b83410c3e439a048c03f002212fc00c80fb093600248648ebd0a46024207dc0170221030600b80091e1d02e600c8011073200fc0bc80b90056006c1b4832d039612fc941821900a200341ff80c10cca1912060c4df02a6430205cc011001a00fc00d832d097e063405c8ba707ad02e600c80fa802300448658113017204dc097801b0022066c01f80c10172044c1b4823b039617ac3508725054e049c0bb87110b361e6c2dd835d01fe402c871920921b103fe15380fe825f006c0e5811300be004409786651fad04be00d819b007e02e408981cb002217ac35087250cca04bc7e9827109360edc2e0419b8036044c0e5803f0172004425f805f0d6e436c86c83b5093600d407141778d42187c3cf87110e2e1c9c36a823e8173006c0e5811300be0044870803f0d4a02e4995893b03a605da05cc01b0396044c02f801121c2044c00d81cb06d205e401f85eb149e02e40bb84e1099a2e5c097827105de1bdc2ca835d0f5105de00d8113002219947db4137802200fc2f590d921c2126c52e412786a6289a089c01101f3006485e4011807e12fc00840c1a4fa17ac0e381ff02ee06ac08940b98bd618843c08369065a072c325826103ad02b639286a315621e641d2846f0e2212dc0c68308811f124c0f44011811e00449a1857513d23afa047c0c100224d0c002803f0bd6069a008c011011e02b45d28ecc815b187407c849b0159023e00d80c100220edc047849b0172049c056c3b70a4634ac0568be511520f5446b408f8cca1da2008c0c1003600fc3528137011e0edc204801103964cac02f81d31d9500460bc8010811f00fc35280050bd6066c01686651f2a072c995845700be04bc7e082710e4a02242cd84cf082e08b40478050833700fc2f58a6511da4cac7de41378182006c09b8005076e10244c689bf1d8904de09b90f5119e3f0a09bc3b70c3a26fc3328fba8183030400c8137219242fc24d89fd10420fc475e4137826e006c01f80190d4a066c7d980051d7a0cb4995818d0b5e430a0cdc019076e00fc352832d265606348618c3f083a27ba09bc01909be29b48604111803242fa060c0192175017e01f85eb00bd02a6521816a812300ac5f240638496128c1cb8d51110e146c4028859140100fe01f804d80ee006a01fc01b06d2006419682d304d20cac18f8329039617a401f90df1eb2128c85e8063009a436404880c10152017c87040c1826e3d62054c6170e56194435483ff0c861dc2048c4a30c3e194432583ff0d1e0e5c6a890db0122146c58490e30ee21aa4870404d803242f40e585e90222185c02f91e521c100fe026887d007e0f647ad403f809a21f400c801b006217a41b4832d039608ec16982690656066c30b861d0ca20ffc01f83d921d100fe1cb8887100a02a444188cb0d8e030401f419b8036013400c8369065a0b4c134832910fa04460e58110809b077c00d804d0bd20cb40e58665031a3c640028e5b0ebe3d7c527805f1ec501362f4801b006200641b4832d039608ec16982690656013430b861d0ca20ffc0cd893b0169066e2518397110e220c40288cb0152066c01f802d25e5013600d8369047601340ef801703e63b24869802b083e160c3658c13096e146c53590fc83e7006c1b48019065a0b4c1348329026f072c25181118b7a0562026c5e90036077c00c817906d20cb40e5929f031a0b4c134832906560134029928300fe0ffc088876f00be185c30d864b05ba1a3c87c4111802e434c1db811104f604da0efc0191eaa431425181df07b242fa0f4c41f1435077e00c8017217643147aa801b06d20cb40e5818d05a609a4194804d00fe2a341db8c9083b315cc7454127800a3f0a01ec1271815006e00d8019807a12fc00c412b9c3600948044019807a0c6400c406583aa1a4c27d4019807a1884095806506d2096c0e5832d02f24a0c10c8479007a072c2f4832d02f20da4941821b24160ffc00c887d007a495c138832d031a05fc41e8885072d019601e8a2f00c904ae358819880cb076400c887d00ca046c00188870dea12e44f08395077a436a032c12b03b2006443e803d0c421ac492b8acb05fa09c40ef82290662019428d86e909721ef42e741df927200f2095c01910fa00f449c812a83b300f4358893c836f095c5794189a02a00947134139a19e45cc7da412ba1d6439429f90e8821717940d58173042e112a081c2f90536483a060c02d10e902161988361007624d201ec015007a01dc042403d810a006401e80c110fa188c0818f651ebe186409441038c46042c08182b9267e4bdc186802325e62472085c3890207188c09440c1810a030403bc5e900ee35b419681cb0c46002409540c1803200f496090e91eb6021406090cd0c461dbc1ff8c4b1d86) (q (ReplayFast.packedGroup 6 0x287c4cd90d48347185c76f90cf013a177a040c0190146001400e8047210a068c1e7865501a6064c75e90c7010238645c984130836251c5ef90c081030f3c32a80d30c2e020416083b7217e078494341a3879e19540699085003a064c30b859d0cea068c70c8ebd01021e241db8c910765068e30b86750b3a42140c980b10826251c0d983c711f63d54258826b16721d845a44157804202fc09040a38032185c051872b037a2b2c92b8a610522275208ac2352111028e00c82330032055c05181910345028e006801902ae00140d580930326185c9a181cd256a028c2f0894707fe02741db8497072608ec52f92ff038d02764a386170bc2282c2bc868f0d5a1a9c04e8bf10229028e9a180db01461ab43538461086a02d2051d34301b6064c30b8ad30bbe02d45c780a2839b00640d5809303c6090406d41ad8c2e08142ef41ab800a00ba0d1c01919962b2c4a4823b211607ec3468a2f2119063e8d3908882af137c81f81910243011c84240198016006207ec0770c2e4cfc70d8f570caa001c75f8023049a2cd401b86110cea084c86990bb21aa1f0c86740198022185c00c807701fa02c400290871d5a052c3bf410189ae421a07ec01900ee004496383f319e602be1ff908b09ae07ec84381c5031e3ab200cc0190bd2004404980af01fa072c1b4832d03560cd40808117039a040c25f826882031fd43bc40fd815e004404980190202070c0e4833501f904060088093003202bc2f4817303560cd408080fd8bd203f40e641018bd2185c0648785131e194434c841881cf001475640af8022024c49d908b001a12fc49c9091211a424c414908680db152c0574019802200640c681a305a606b41b4800500da3ab40738e0d211a00340ab908681cf00448548369002238440068267214101b600c82d306d2068c008806c803300441968019001601b2009c0b100b612fc1e384b1190a004c2748b4880db3d1470680e7258e2c142c480050836048c0368eac81cf185c0588005210e3ab4160814b049a422a00cc01100160064049c9c721110066008832d0016001400c81231d5a024c49d908a8127024c844861b1e8a383484785d700da47041ee8c030dd6424200cc32d0016001400880930bd20de430b8101021204842be8d151a0e192432884bf256e06ec64280190d1e422c00183d9110e0b1485440198126039c25c80810031040619683790e1604043b2862c84cf0ee41794257800e01aa12acb7d0efd094e0af804684a317ac6de836d03fd093e1db85848307060c0ba40878c2e021a126c61714b500860088020848b1abc1228333091d0916357848f24b6231c132403b807624d45bb40ff942e03a407f410d83220044010810d208508160ca8617076a16dc3be88330faa237c0b183770bf2306410240518c2e085c0288bc10fb1014600b933f002210cc35580510fc22d2c12482530fe509063598050847f0ed40ca861715ea261441987d511be2bb40b1837702fe17dc2fc82b7040a0c4c0fc833f08a24c52119c005003908b632a90cf21aa16b40ca85d1025600a42df8ebe8453185c3ec929b0fc1089e7af86191ec9086e563833c8433094454c828d0e7a1b7210bd0ef0c3243d2109c0b10bd201740d289570576358428989db078a1c04217895a842306643548199034a1a8c15d8d6104a9082e0fd83d883fb0fcc84541fb893207de25f909083eb42340b0909283e73eec1da89951f6d07a6023902c83bf069c1db88770f1d04360d381d3032200440ef9045099634a41cc8adb0caa007402b87350a5607a48268503021a09ec2a8410d8a5645ac604810d0b5107a62c6919b0a5645ac13e8895098246d4954929522ca14740fd87c4821b04348b241df8d5e069c32981d38022064400e87350012044a0d3c61d034e074c08981d7802206440cd41d383a6069c0c8801109964114357932b111a411a0e9c1a708ea0644008879107b1069e0d384450c3a0f3c00890d70186074c87a8f65048e0f6c16341d3879e004406181a70c3a435c56486ec838f282c5f78946834f1114008834f0c3a069c03a8c210c3a2b1c3828f90834f004482740eb81d61bd20cdc009003905de171824104490536002898c826f004479c412f887215148e84129802209d2093c0110322411a089c0112082064486b4111898a210450288e111621d0c23f40ffa1323d1c84f84bb213503ee015908881f33ff40778faa819f0fec6b883f88183126409440ad802e0d3c853409b919a0f543df409181223a240118df681230094250406589aa0192044ca8f0d5a00440bc809b0112024400890410d5a03043cc83b70e0a412c39280ad15c61c447ce84b704e2036479c40c18022413c4fb8ad3209502460448011208e4104008842300390226008904500221ab4329904080e32d444d588f880cb20f44188193117d017e3ff808880a306542db883311b901360ca824d1405010e29180ce807f178c02e401b8e8e22745a84011809a004200cc0430be100460088f59007e006c00880190cca053201fc03f097e004400d805100be1cac7af80711ead017e0e5803f06d217ac30f8a0b0d9e4caa028c01b02f2004401f84bf00320144332809100be3d5c060861d00c903067c4838f1cd9019672d841f00c90246008803f097e1cac7af8f57083a01964668f5c80bf0da41308263065a) (ReplayFast.packedGroup 6 0x2c432a808f00ee0074025809100520b842d6805b1e5902467618ebf1cb6016e1db92cc8097016c025408f808a015400986170002002c058893f07f2106c32a806b0096004400e805b80b6093450c90cc80b7185c3bf82a88027002c0228055127e004c30b83fb0a620fe42178001012d004e30b805507f6011400980b1127e146c000806b011e0074048805b0326402470d8f5709ce006c2554091808a015449f800100d60802047c04500aa24fc000806b0c2e00443bf805b8162421a02ac00508260ffc02280b10026000430b806b00aa016c8668003041a05ac44383af09261d4c4558957172e0b645e0872f238616e42458ae101e5016e209800100d60ffc28440558026011420783ff0002185c23a805500b6251420d83fd164a256a02dc5e1082601ac058840f07fe185c75f90091c36435c25482c9041a06ec86983af141622ac3c386c880ab0114209800100d60ffc28480b114aa1d4a022c013013a0e6400980050002185c26a883d00aa0fe41fd80cf0836164c2e18a7d1436154c4498493172e01140178433258e064c032817f0fc209f43ed404580ee011202ac3b7002600041ff84130726221c022c52d104e0ae2009c00b0025006630b8018803f1e1413440138042185c1f9908b00260fe41fe83ff0a3635440fb401380420fcc845841b00261e048488045086e126400f40458042004c3c0909100023ff41f9908b0c2e2df44954013800200840228ffd00263834012800d0093185c3bf90868027004c00084130aba15a432785e1043a4b945e98054808b008400080b1008a24fc02540458042104c05880010c2e01148a482031ffa1e0c84340458026012400080448093185c2a386af056a496c2478383087210bc13285cd0c9d007e50d9086802706ec01080010c2e0fcc00981c3008e40b484580450d6207ec48e88331a420574846401387e6004c00f80488097185c025404987e601dc02393230a360004024404b9ffa095484340498042422c7fe8b4316fa2f9200fc02107e601dc0238b93086e422c8438b4306c5004e009801f0002002c022c0210c2e422c8428ffd03f624741b186570ab6421c21b8eac803f1ac408181b7070d00663bf90cc8027073c190832f064e0de41b781bb07e62ecc02381af002600140108001008e0244006801d0a86011c0dd80210c2e1dec0cf883102c6348400c908d0bc205845d5876b0d46112c31f8699019d0066023802100b612fc09f892e8027008400080470c2e46dc975876d0ee2167c35487ab00b602c421d801d012203fc3bd40018002007c0228cf30092185c2a692ed1afa006458283f30042011c002804b06460034082813b017a112417a8daf00250116047801f0032011c051812f008a06340ce8193211a016e30b85e10d1e255c306805b0a260f32022c0010376023c0b18831003e028c05880050c2e011426a8ebe808b00040dd808f02c620c400f80a3016200640238617008a13548434045800206ec04781630146007c30b8045082602bc9914045803e028c00081bb011e058c416916b10621fc43f29177016204041ff804500c2386a080c01f014600040dd808f02c6185c1fd80af8906146c0588655106222bc416916b0fca45dc03090cd24960aa2051c005011e0064023800103760c349639221105a45dc3f2916b001a018499f408f803208ca040c021038a040200fc0190466007c00081bb244220b48b587e522ee06440a68191001a01849a1401f8032011c8168019008e00040dd801f012642243588acb05fa252408192710476422c1e581671c1a20c444281fb1a95007e00c8047012600640239089003e006402381150032011c000800d03760204843908d136a34841f086d68103178418a80a32115007e00c81208003006404080470002007c0478093015e4ad40b2800d268505960c981a7076e2adc5628034815f064c0d380af09262e5c1f38460815f005c9a183b70326069c5da8a1e811f00640408001008e043484480051d5a028c1a7908b210e023c95b40a3821a082a00fc0c3021a07a2000c0190002007c219801d099608f200fc019003e00841f98cf31afa011c057401f803202041f68001003e0276006933e803f185c1cc804702ca4b1c0c980a309aa0edc9608831107a237c55b8363244203140bf817d0fb6126424a81f904f21f6400f89250bf6085a000c0810032185c058812f000a011c00e816d000200dc62985490cea10f420d84d116da122c5ab849314364352000c081000a006400e804702da02c432a83ed013a0ffc2098001047e02c400081930c2e13541db8945107a0e4c20d817d10fe07448bb87e5094a0184762400183263afc70d874b0002008c13e87670672435204ec081000a006400e80b10caa251c04e90cd219e2054154409d8162001400c801d008e05b44a3861707f2106c0d183ed013a28647ae41a39d7e2f7c762416d8162421c30b82c121161eb41b1416580420402051c617002e0b0499f40818032028c0ab80810fc2185c30892c1001a4cfc1db83c3044d02761e0823e8103006405181570c2e001400e8081005e184456981a3013a0594846908b212206744d1909302da08ec27b4165813a0fb456986550c2e064c26a823f106243c4872816505d6266c879409d813a4caa0d1cad30162421c86690d30346064c24c83bd0a7e)))) (q (q (ReplayFast.packedGroup 6 0x3ed400c847515a629241b14035806a010c0228a812701011630b8019005217a402191bf006a01dc058800715a6084c022806b00ca03f2022c4750bae4704925804510fa11ea022c4c3098a11dc39c913c808700a400d803d258e02c40224035805201dc01a80432582005c02440438c2e006401485e9237e01dc01a8003110e224c058805d15a61acc86683b7151a06fc8ab40358052006430b803d04ae1844003814680530064014803500861cac02c80550096229c3fe806f00e2047495a4071893a005405a406f8196006c04980a704760da4033c00701e101562eb91c100971cac2f48617127a2b4c8df86b3016a118491892b4808700a419e40358052006c02540298052011c010c0190d621b9200cc019001e00d200cc0210032015480585e900ce1cac9a184df00b20edc03784af08c2293c95a8aaf0086438a037c2ed21c5019e00c80550bd20004037807100ce1a7c18a90db219606f40b483b9133e3eda038c23b0032008402a8369023601bc2f4800100ce1a7c18a90cb02d2436c0dc89ea80df24e402a406780020064010900b1f6e42f407790d88033008401a8067008e006449c800100de401c7ca901504fe0edc4948f2c80df006449c8077000208040c480250f6213241db8e191a7a12bc13f8aa9111d006603b800102563ed485d900901de000c00c88870d3e10a42104067806a011c2f480210002001c0338fb52176402486b8ebf0ea203b4866836521a9019e01a8021008e01dc12b82008093080499f4021806a00840248067000e00bc03b82be80cf011c03b800700cb000430b8231076e0b045c4814680930164865804900aa019449c90e080cb0edc02487350042037c0df888f120e202c2648055217a267c13f84af047602ec37f830b06d2163c07880570265012602a934309be01641db8049099206fc13f84af111e241c3a290e28093118439585e9149e4ad45448c210169008601080550bd201243959343076e0164213874d09924ad4527846080b300047db4055808e00d2024c0210092000486590d9076e1d347db404980421a7c95092b721b612dc10a90ca804300d430b804900aa080499f8007005e17a40cf800310ae221c010821321a61d4c9b980588043435c0008fb5267e185c0ad881f219a008486a405987fe120c86640558c2e1dfc1f98cf307fe0cdc05480188093000402483f319e60cdc0ab83ff127208047e2910522162e3488640498c2e1cb43bf80d2806b00d4024802880a3006c84340498036185c02280170162422c963800303f62472022c01b009100d600d90890036000401e9085006a35f4209842101f2422a01ac03d003600d201ec01b258e02c400086171f56421c0228ffd00a2052c756843b2652314c28d803d2115014600d86171726104c991841b0906146c52b908a808b006c0128b7d0b7e383201ec01b00023eac62e9086806b052c7068ead004a02047fe402980364222010c1dd1295006e010802903220cf400d8035005206440108e5b1eae089c01480350c2e135441e8adb0322008432a806f047e3d7200dc02100023c64014819100423d9401e801b1eaa13f457f8f2d006e2db200dc0290326008430b861100363cb201ec021006a3d5c01481911eca064c7ad84c300ce04447aa8f6309ba1ab45958f5c806b00a40c880210162089a014c137004300440148325006a0d24219802120d500d60148035002201140618735021a40fc028801703c625240898127028605ec01e4051802200a401a804520862b1c8224045803a0c942df9329127e1d8c70083ff0a122a0401290450a923fca01ac01100023e72014c029000201440c887f3006a064c7dc8fc3008a3efc2f3935115a63f044b18fb280a3014401a80290326064402a92c101622b4c866820f21d10156065819315262c040c882290196064c549899d00a200d40588ad321a643f443784dd21e101465808035079e00a40c8872d01a62a0485f4045893a086201ac02903224ad401a8ac721c500d60c88029256a064c000861d0c0626740658a93006900a60c88017008a00a4359805126861cac0f181ad01b5014630b80450052184400b81910002014402a933f1f6a078c11640558c2e0192028c045005213740c880510c2e01140148193000218444ba853d09ba1acc00b81910022308421e82930b9209c42e5817f092620d44398138808b064c0c880010c2e2c5c581896504f620bc8cd8fc31f82180c27686751f2900a600b90bb0052064c10790c48053185c5e0401b8052006a009c4bf1909000602a8013008a0004009805520163d6400890430322438c0389341002e4364021849b001201645f240718022410c4398605000a016202ac61d011e005c02a8071012f0f6c12740718226421a02ac08f002e187402a80130002016c0ad8315016a405c19e9343094601c2048c05b0629023e009808f0436264c047c01300024ad4806802d011e04a4845408f80264ad45a180550c2e011c108873921c901c601684e480ab004c02a800b0229015600981790022015404780130002004430e8143005a069c3aa9129032601c400d82aa811f004400987d103221caa038c02d0326064430e861b00e21c14353915c80b717a40234055822a0644378404b808e024a022c00b2111004e02280550026185c1fd80010016146c1fc841b127e) (q (ReplayFast.packedGroup 6 0x451a411b80022b32060c0010181026e000809a811b000404641158002054a089c00105cd0446000876e821f00040a2410380020dd2080c0010e3903fe000814881fb000451640f980021f12079c001036903c6000865281c7000407140ef80022812076c001123503ae00089cc81c300044b940df80022ba206ec00111ed036e000822a81b300040ac40d780020ea2069c0010fbd03460008e92819f000444040c380021efa05ec001105502e600085a8816f000435d40b580021632057c001181102a60008ab8814f005c84340a3800210b2049c49d10022a82048c001112d0226000849e80fb000425183a904922a344438883100a21644658a31014e08948b186c501a2037203dc00109a501ce00085d480df00044af4025804a0062035cead00460062032c06516be2d742f78b4880cb019463185f3187101962fa822280b342c48518f4d15023ec2025c00117a1010e0008d32807f0004401403d8002217201bc001043e0222017c25b04be1ab40358af1008608e2014c02f007a01940148ec9007e00dc00780591b7a012c0d280731d7e3b1c75e8ec100de299201ec00f007a3afa024c38d03da0a644c0403d9d86016401780291d9236f401e80730b3a0edc0248ec709361b4c00581f280e7069434d82a50ce500f600c80291d9200bc01e80151d7900f61cc8059012200bc10f806f031a069403980771d8e002c01e8fbb1e0e3bbc99e8ef880e700040788ec50c4629a2037c02f0bd20cb40ba823b001608c41db807a8053002c000850f005201cc02c802f076e15d4448839f0742106c25b809300de01f2049c0770c46314c054406f800201cc03280290aea224428781bf0a5623141cc8059005e03844b78ecb0d5601bc1b4832d047606342aa85a880fb39ec73f8ad91d0101ee4cf8eca8053002c287802f034a0cb4039805900f63b1c014807d0002019455c858d085602a420d841d120e314c7688e7b0cf63bd203ec00101d501ee0008073005e069419686ab02320b42039c0010a1e15d44428bb11d8501ae14782a10d5a08bc039823880b3003c75f80a31d9201ec017806b034a063430f85e900b2293c00580931cca3be473f807d049646fc76a40938002024a02cc00100f600bc03581a5031a187c02c8f0501270ee404940598002028c764806b031a043c017806b034a3b1201ec0591dfe39ac01e8e8480b302bc7318ed300b239f2057c00109821c22051c15b005e01ac0d2818d001e002c7628e751d863afc01e8e5a8127233420d8cf1014501ee0c2806b816a00bc03d800b0bd202bc196809302e6070c1c3825d051e27b4180817504760b5c05b870b00d6175c8cd8ecd03b23af205bc13d06b21c5205ac02f0bd2319a03dc001015e00bc19680930c3e17a405a818b00160794633817302ea24f40ea830704c20c0435a80a90dea1c2c078807b18a502d601780af0bd2319c0b9852103860752057c02f065a0dbc0f3818b06aa0d2c38580a980020b6a051c00102a10276000878e812f00042954093801e00a4048cebf1d860edc000875901c5023e0008208811700044684087800215d2040c0010fdd01c60008125105501be078819e80cb000405b405d8002199a028c015005d012e01f80370d4a24f402e8493009618148c68017125a18cc8bb8003002e0edc1cf85b701c1012e000805d094e124c0088ead007e002c00b86a5006e03c475f832d06d2072c0c386df0db618bc20b859b00960144167405d80223ab401f800b002e1a9449e8037091a12dc02e80f1065a063475f81eb11121f8c1db8e5b187e39d202ec63322ee07ac75f40498002399405c8e60807f00fc02480290d4a005c06b83c700ba3bac72f8ecf1dc639e474683bd01960bb41368a4a80bb000412c404b802e012c767405984fe2962028c3b7004239fc02a8e64807f012401480111d5a005c75e803f00a23bac7368f131d0e0edc02ac4c904fe0362028c0511d1500fe0d286a5002e213402f803f0911014617680111d5a0694603823b0c6a0cb4035404b80423b52024c01100163ab2022c29f0719010e0b783510ade298a01ec3b9097900d600084a3075100a6045869f00521abc01e80010baa00d420e86e3096e4a8446687371d2100f60108f00806b0fcc7604029806a00a401786af0c4a066476240358d5e0082014c0010dea006c1f991a71d610086000863a803700440c8801c80331bd4000c0190002186c1e7801b0042005c9a1809121a10086010801b0032117a010c0010c3a0f6424d8f6500020f6423a8b428037006400083cf0036271c08a9087002e1bac84590910e0a000200cc0970003010c0148001008e006c00c802103f60d8a010c0290002008402380b10036421c00080470036422c014801912ee30d424984b7104500660148001008e006400d803d008600d42cc908a808700a40008021008e02c40284035806a00040148047007a021a01ac001008e010a010c0010036008402392c680430004023801b005207f400d8019005202fc7fe80430052006c30b81fb1042247432b9087000610dc5be4001808a008401a802900320004113865515a63c6443e82a910423d6a022c02900321acc08c40358bd200a400c90630069010e00d80011f5500d62f480290032000401a87f300860114359805c808b00047dc4043800200d401487f30162) (ReplayFast.packedGroup 6 0x9ec016805f002e006a02fc0110ae100b6089802c809f00b408980a6805b00b400b9087002e00448208a290139006e00d8f56805b027405f804f02b6077c00b908f076e299420e802d03de29f47fe88891e8a1f8c02a8c3f21260634032832d00be132c53d908c809f02740278011076e03cc849807d8d5603c2027c21f0172030c848804f00fa3d12061c27b018502fe04e8089211209ec05f80c920da034479f40c9843e02442e98afc8187087c0758058813b02747db81130185027606183b7015200641ea809c8187005c7da40bf8d4a005c07890ca8173005c8168059208100060398833000102b6439808e80e32924038409b8d5a037a04cc299047100b60168669154e4252044c0112111021656d801715bd020e0038f0e800701cc0a3800280db04c404740638f26023a02cc0112086077c81f40538022421a00fc0870136067a00dc2470171004e044801b003e01b43108053002601642f092050106424467983ff0932018c1878f508107188402c85e10112006c00f806d240a2c142a680be803f014c009839900b217843108047003e020c1088927240a021404c820722a229948ad4099a1be0edc00c82e50936053a042c499061e081c00c401b80260e640298059003618840428047003e020c10889270132023624c808c8133449471986fd2229021600d80892109004e044801b00264214044801300a6006c3108047003e249c042800f0105021604c8085001e440a04cc00f1c5502162018109001e442a029c0590d3e014c00d90be80a7014c02c85e10036188405681990422481435185e1010a069404c8c670165020e02c85e1034a33cc041863f02e502b604480ac817f2e6432c40538112011c02980ad83fa01b2029c01b00b2178402380890c42014c84c4059815a075c02c801b015a0e640099084815b016405681d3210d02b60448059015a01b44c4908c815b006c02c9084812b3ab40a580188113064400d810d00b7004481f405980b2011c19b8939001e05e400583f319e60ffc582841b00b6030c04b80d922ee29245678c5722a5016e00d8013220a3f147b392632219016602d84bf00b2003c023801f02f2022443e808d876e038a044c01b00261d3a042c1c30342230a00fc5e90036072c1968369003e33e40d08335010a09a40038410810b0cb40d081cb087e188404a406da112019625f80130c42019400c809b211a422c2f0805280cb424424c830f0032026c0fa4053a3ca01b2009c0650026014c00780092112468400c401380a6005c007801319e60ffc06c406580a6003c6be908900ca01d400d84bf033617a40e5836919f2307c134406580a6003c00d8d7d2112005c0098621127205843e380ad036609ac25880e91676293400c87ed03d236148464053a10e014c25f806519e6432a032c0650c7e011c1ff85e900b20224041c1a503020a04306406580a6011c2f480590106021406480bf19e6153458280650c420c8c08285a10662192c046876d0ce21eaa042c62107fe33cc2598651241638e489784b114ea0212064c0470c4206642f48059017e0cdc04440bf80a6432a041c0470bd201640298077003e020c897408d85f61db41ae810680a712fc029801b00b6011c0e481c30c4202340d2821102c20264059c00702ea07c41b882688133069440e800b03050236029805b00b2011c0e589390a1a03642018e3f1bba092c046405380a6100c02d8059008e12fc21f808981b2027452183bd226d019616f82f505f615bc044817080b30c5407a80b280a701641ff80650106026402380531eea044489c409982824332041c3ff0036188402385e9065a0da467c843f03420cd404180958d461e0412887d70ed61e745f14083948609a45fe81171031019602c83ff008e045421f8e3c80b312cc00f8e3f00ca011c71d8499087e0162032d2b70d3e124c02cc0ff1c79007e00d8047096618842f483690ca233e400f4053a56e4a8428285e90036072c1b484bf19f24a7c25a80c904d1013e13f80908077158400c401b9596495c16580bf0d620bf4310812f009e179c2f485e104de011c4828329064e458409988db0a3600ec029864f07fe105c02c87f50036063c8448013019d01665659257059609bc1b7812f008e12c415980830e1a1c1c06a851900120f1a029c63700a500ee56592570596013c2f489050c42179c1379161064e0ca41bd836f025e011c25885e105fa080c02c863700ca1fd415987990e1a087465392e5075a1c3c0c8803a80cb006c04a803b802600ea02cc621025e013c2f480470266178456592570596179c137837b036224148b0832706de12c405f86b105fa193c61488bb0eba11a4399805905660ab42ac89cb0249016602380990f321c341d6870f0322004c0328058809f18845659257059602fc3048133120a013c09b8327097e09ba09bc6510c9611ac614404fa4ae188417e86b115960b2c30489050ed60d5c023813705660ab4565925705960f2c002804f082209ba09bc621237d04ce3108acb24ae0b2c35882fd25d61dcc3b8878504de17a408389390d6221842d1412f8d620bf453f854b048a1dc2094c0172175049e3d390bc811308ec04441258c4a1a02044c08904490486039873707e64222035c00900d5042624c80d8809b0b7c08281070212048c17f82210e510006000804c823b))) (q (ReplayFast.packedGroup 6 0x11c009800d0006000407080df008602842ee80c0801b057c0238013016200040068057008601cc01187d5026a2502006c15f008e004c00180091d7a033401640078006000401a81268007005c0008003002e057c0238013004200147dc8193156a01b485f80e121d100060af80470026001c0478025000200ac0068873003d00ae0af8047002603b47d94025800200bc018815f008e004c0c88085000e01cc04b87e910661f5442c91771eca338478c8f5502ee00941e780430056064c0759221128209cc13c81f90fd61f4c03083ab055100960438f5913d2001472d4007804a1ab40af804701be004a000c03b02be011c009802f004a001c01e80350d5a000426e8f5c807b057c02380130156005c7ac81971ea9001e01d815f008e004c1e780071eaa09ec075403b805e126c03980bd0fd2201441983ff007500be012801700e620cc0af80470026064c07580c504e208ec1178467217d009600b803102be011c0098085004a359c875807310661f540759221018a25041418277062607e408f402582be011c0098191004a44040af8047002602d48e081911eca126c08d92ad0fee007a012c03d004a3d8c01e815f008e004c0178fc1001a02b400f402f82be011c0098193019a032c8638a9301c243f2012c15f008e004c01f8025005e01042ee80de804b3d5400b815f008e004c0c980e101be009407785dd00e1010605a91c10936046c95688f0807f057c023801304fa03aa01ec15f008e004c01a803d21c2090c85e403d806a00f416a8f62807b2aec16a801f00ea3d5201ac03502be011c009803d007e3edc080809b21c100fe006849b02be011c0098191007a007c18780d721c2436c01b8288807b2b1c003403b82be011c00981930196488428080a5037601fc0204035800e3d62012c15f008e004c070808f121e46341d98024805b02c40c9804b0a3e0034522402b802e02d48e0852701a6492c04384851cb63d8407082e91ea9004e0af80352112004c01f8142802700d4844802b002600b47a240358c4600ac0178f44805b126c32e90948057005c8454025801a007e0128047003e421a012c02b005a0044843801500163d5c24d80ff004a433c01490d4805b005c8668053001600b48698fb51eae032c04980b4805b00b485d402f816a470424d8cb101b100b60168053004e4352016c0531486002c012caad016d007e00890410326007c01290ba803f0044820819301c2007a015c017219900a602381a5001619cc14a82a511a6098c157843e804f011c150802f1ea5001e01380070022038479c4027800e00440108f391ec206444fb8f64800f00840138f45008e001c48780291eca08dc6ec81cb087e03fc7ae4029800e3d84023828f242228245658f4303aa3d8c11d810b05163d72013cf59007e3cb2010c0171eb5006e1da8087110a3012003c00700a1005e00b805d0035007e869806d1ead005e00d8017003e004482086b301bd007e00b8029003e0084865401f814e011c00f801b014e009c0248077005500a6053801f0036009c35983cf005a012418e80290057002c015402d808e029a00fc0170076007a015c01b005a031a014c2f70131009e1508bbb005e011a00fc01f02aa00860ed801a803f005c09580188037005c00f802100a6007c01081290036005c8439041004e1784043802921aa47942b389e9000a3afa014c01712ca3d5a013c017219e0654012c5ab00c5008601e801f8042007c0124021804a008401380b90036022400280110115009e013801d002201dc0138094804b008481f8029217a188c03b8e190152106c6298025200d00a6054802100b6421420f80070051008601a80212186044c2b590bc804300d401580210d4a1aac86290c7009a43040ca83b501b5013601a802b010e224403987d50fd201340308ebc809b00d401580210d56431c2ed810f07e1008601a932b0042430201ac02b01e21a9401a827d12ca02447b040358d561a9487e806f1ec500ae0af8047210a00ac2f085e7211a424401a8f44805700ac0169095016a466c0bb808f1182021c442807310661fa432a861f076602041db812d01e2124c25b8393211a1a9424583ff0d1e15b201ec01f025100b631086af063600f400983f3005a050a01ec0470322004c09083f3028500b60bd80188057007c847801b01ce10940544027800a006a00fc00b0037087c00d80470056007c01385e5034a10fc8f281a918ce07044de81ff103a19cc0f380b2804f007c00d8027008e1aac0158007005201dc01684090042436a016c3b7004d007e04e801b004e011c015801f04fe132402680fd0476121c0ba8187030a01cc07c80af101e1e2c16f80bb02460d7a00fc01b008e00ac6b4801b004e001c01e8f05005a007c1da80870bba261477a403d804e013c2ee83b7007a021c4c290e0809f03c4013404d804e176c078402d80423c12015c019004e005c015807d005a13bc2ee82c0805b095c00d402b80ce006a013c017004e386c0158077005900ae00d8019002e432c003802b1d7d00b60168570804f013400c8017004e0392026c04d0062005c01d90ca809b005c00d804d00461c8a026c017013a067c42b804f0a92017c86a929d009a3d5a02fc3cf002e159c33a404f802e067c42b802d2082027410f84ab253a43543558118805b094c00dc09d009e) (q (ReplayFast.packedGroup 4 0x1400681a5180e08ec00a80290012001c00f80031042126c7aa899f1ec50036006800b0012001c00f800301ba028c78c400d8016001c00f80031eba2a047dd4009800e0edc00f4005800e007c001808d000e007c1db800100224244001808711221b4434240018012000400e81e9000e007c001903f00b2001403c4009800e007c00083b700060c4400080070e1e00dc0f44007801e001c00880091d5a003407d8018801b001c008800d00ee3832006c007002201aa003c0010335000e00b8001208a0044845800321d2003c00f806f1eb5000e00b8001208a0044845800b002e000c85f8fb9000e007c1db8f5b00aa43ac00c800d0b3a4362006c0170002411400880832115001e00b80068007005c00090450022422c001801700024114008908b001a43940098fb9008a3d6c00d90e88027005c00690e5076a000482280112116009c07990ea801b005c00090450022422c01390eb034a002c7dc8f5b076e032c49481bf04e222241c68ff70ffa21f48be40078002411400880688007003c00f4001801a000c000815f008e004c01a80071c32387402180f701d609ec04f400782be011c0098193000600340218073011e021c03188330faa4634019823b244200e41cb811d000e042424992a906050036006801f0c46040a006c00902be) (ReplayFast.packedGroup 1 0x200440028f450006001c03d801e800b00040028015000e007c001800900160034014800f1e3211c47e0400f8002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41820 : (runProg 6 (evenMask 217) (s41820,get4 s41820 0) p41820).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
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
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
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
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h21 h34 h50 h51 h57 h67 h74 h85 h98 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u4 Z141 4)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s41820 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3417,Z7416,(R u1 Z13 1)⟩,⟨(R u32 Z1212 32),Z4860,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u34 Z1925 34),Z5701,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2670,(R (R Z6947 u21 21) u85 85),Z2670,Z2670⟩⟩,⟨⟨(R u4 Z354 4),Z3635,Z7565,(R u4 Z354 4)⟩,⟨Z1377,Z5083,Z1377,Z1377⟩,⟨Z2110,(R (R Z5907 u21 21) u85 85),Z2110,Z2110⟩,⟨(R Z2836 u115 115),Z7064,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3850,(R (R Z7687 u21 21) u85 85),(R (R Z666 u69 69) u73 73)⟩,⟨(R Z1514 u85 85),Z5260,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2260 48),Z6262,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3026,Z7159,Z3026,Z3026⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4397,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1652 96),Z5527,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2403 48),Z6502,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u118 Z3189 118),(R Z7268 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z3454,Z7460,(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨Z1255,Z4916,Z1255,Z1255⟩,⟨Z1992,Z5744,Z1992,Z1992⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z6976 u21 21) u85 85),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z478,Z3679,Z7597,Z478⟩,⟨Z1401,Z5137,Z1401,Z1401⟩,⟨(R u34 Z2153 34),Z6090,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u113 Z2921 113),Z7088,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z723 u74 74),Z3872,Z7720,(R Z723 u74 74)⟩,⟨(R u96 Z1547 96),Z5293,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2311,Z6348,Z2311,Z2311⟩,⟨Z3077,(R Z7181 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z1016,Z4657,Z1016,Z1016⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5567,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2436 112),Z6602,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3256,Z7312,Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z267,Z3508,(R (R Z7503 u21 21) u85 85),Z267⟩,⟨Z1312,Z4981,Z1312,Z1312⟩,⟨Z2024,Z5785,Z2024,Z2024⟩,⟨(R u118 Z2777 118),Z7007,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u67 Z556 67),Z3759,(R (R Z7637 u21 21) u85 85),(R u67 Z556 67)⟩,⟨(R u32 Z1425 32),Z5173,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2203,Z6138,Z2203,Z2203⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7110 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z773,Z4017,Z7796,Z773⟩,⟨(R u32 Z1578 32),Z5368,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2334,Z6418,Z2334,Z2334⟩,⟨Z3115,(R Z7208 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z1133,Z4754,Z1133,Z1133⟩,⟨Z1852,Z5597,Z1852,Z1852⟩,⟨(R u112 Z2477 112),Z6692,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3318,(R (R Z7341 u21 21) u85 85),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z310,Z3575,Z7531,Z310⟩,⟨Z1348,Z5059,Z1348,Z1348⟩,⟨(R u112 Z2058 112),Z5846,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2797,(R Z7045 u74 74),Z2797,Z2797⟩⟩,⟨⟨Z620,Z3800,(R (R Z7665 u21 21) u85 85),Z620⟩,⟨Z1472,Z5227,Z1472,Z1472⟩,⟨Z2231,(R (R (R Z6187 u21 21) u74 74) u85 85),Z2231,Z2231⟩,⟨Z2992,Z7138,Z2992,Z2992⟩⟩,⟨⟨(R Z905 u50 50),Z4101,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u32 Z1627 32),Z5402,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2360 48),(R (R Z6464 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3146,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3146,Z3146⟩⟩,⟨⟨Z1173,Z4794,Z1173,Z1173⟩,⟨Z1887,Z5646,Z1887,Z1887⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6914 u74 74),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3341,Z7384,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3424,(R (R Z7425 u21 21) u85 85),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u32 Z1219 32),Z4868,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1948 u54 54),Z5707,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2674,Z6956,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z372 4),Z3642,(R (R Z7570 u21 21) u85 85),(R u4 Z372 4)⟩,⟨Z1381,Z5097,Z1381,Z1381⟩,⟨(R Z2130 u97 97),(R Z6034 u74 74),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z2864 u54 54),Z7069,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z671,Z3856,Z7701,Z671⟩,⟨(R Z1518 u85 85),Z5264,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2274 112),Z6286,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3035,Z7167,Z3035,Z3035⟩⟩,⟨⟨(R u67 Z979 67),Z4485,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u96 Z1656 96),Z5537,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),Z6526,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3207,(R Z7277 u74 74),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3465,Z7485,(R u1 Z205 1)⟩,⟨Z1281,Z4926,Z1281,Z1281⟩,⟨Z2001,Z5749,Z2001,Z2001⟩,⟨(R u113 Z2724 113),(R (R Z6981 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3699,Z7606,(R (R Z484 u2 2) u9 9)⟩,⟨Z1406,Z5143,Z1406,Z1406⟩,⟨Z2168,Z6110,Z2168,Z2168⟩,⟨(R u113 Z2930 113),Z7093,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z737,Z3877,Z7729,Z737⟩,⟨(R u96 Z1557 96),Z5305,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2315,(R (R Z6355 u21 21) u85 85),Z2315,Z2315⟩,⟨Z3086,(R Z7186 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z1024,Z4689,Z1024,Z1024⟩,⟨(R u67 Z1800 67),Z5571,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u48 Z2458 48),Z6622,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3261,Z7319,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z289,Z3531,(R (R Z7508 u21 21) u85 85),Z289⟩,⟨Z1316,Z5001,Z1316,Z1316⟩,⟨Z2028,Z5795,Z2028,Z2028⟩,⟨(R u118 Z2781 118),Z7016,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z565,Z3763,(R (R Z7642 u21 21) u85 85),Z565⟩,⟨(R u32 Z1432 32),Z5186,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2209,Z6154,Z2209,Z2209⟩,⟨Z2973,(R (R Z7115 u21 21) u85 85),Z2973,Z2973⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4049,Z7805,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1582 32),Z5375,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2339,Z6444,Z2339,Z2339⟩,⟨Z3125,(R Z7219 u74 74),Z3125,Z3125⟩⟩,⟨⟨(R u118 Z1139 118),Z4761,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R (R Z1868 u68 68) u98 98),Z5603,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u112 Z2481 112),(R Z6884 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3322,Z7346,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z320,Z3594,Z7540,Z320⟩,⟨(R Z1356 u74 74),Z5063,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u112 Z2067 112),Z5855,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2808 u51 51),(R Z7050 u74 74),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z632,Z3825,(R (R Z7670 u21 21) u85 85),Z632⟩,⟨Z1479,Z5235,Z1479,Z1479⟩,⟨Z2237,(R Z6202 u74 74),Z2237,Z2237⟩,⟨Z2996,Z7143,Z2996,Z2996⟩⟩,⟨⟨Z920,Z4117,Z920,Z920⟩,⟨(R u32 Z1636 32),Z5414,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),(R (R Z6468 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3152,(R Z7240 u74 74),Z3152,Z3152⟩⟩,⟨⟨Z1193,Z4806,Z1193,Z1193⟩,⟨(R Z1894 u33 33),Z5665,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z6920 u21 21) u85 85),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3359,Z7394,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z3433,(R (R Z7430 u21 21) u85 85),(R (R u67 Z139 67) u68 68)⟩,⟨(R u96 Z1236 96),Z4882,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1959,Z5720,Z1959,Z1959⟩,⟨(R Z2678 u115 115),Z6963,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨(R Z400 u68 68),Z3649,(R (R Z7575 u21 21) u85 85),(R Z400 u68 68)⟩,⟨Z1389,Z5107,Z1389,Z1389⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6056 u21 21) u85 85),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u118 Z2869 118),Z7076,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z694,Z3860,Z7706,Z694⟩,⟨(R u32 Z1523 32),Z5269,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2281 112),(R (R Z6301 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3047 u115 115),Z7171,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z991,Z4525,Z991,Z991⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5548,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u112 Z2428 112),Z6572,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3228,(R Z7291 u74 74),Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z247,Z3495,Z7492,Z247⟩,⟨(R (R Z1301 u73 73) u81 81),Z4932,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2009,Z5765,Z2009,Z2009⟩,⟨(R u118 Z2769 118),Z6986,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z522,Z3706,Z7612,Z522⟩,⟨Z1410,Z5147,Z1410,Z1410⟩,⟨(R (R Z2186 u74 74) u98 98),(R (R Z6121 u21 21) u85 85),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R u113 Z2937 113),Z7099,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z747,Z3881,Z7770,Z747⟩,⟨(R u96 Z1561 96),Z5330,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2326,Z6378,Z2326,Z2326⟩,⟨Z3103,(R Z7195 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z1037,Z4735,Z1037,Z1037⟩,⟨(R u34 Z1819 34),Z5580,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u48 Z2466 48),Z6644,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7326,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3553,Z7513,(R (R Z296 u66 66) u69 69)⟩,⟨Z1327,Z5015,Z1327,Z1327⟩,⟨(R u48 Z2038 48),Z5815,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2785 118),Z7034,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u4 Z580 4),Z3769,(R (R Z7656 u21 21) u85 85),(R u4 Z580 4)⟩,⟨(R u96 Z1446 96),Z5198,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2219,Z6168,Z2219,Z2219⟩,⟨Z2983,Z7120,Z2983,Z2983⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4065,Z7815,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1602 96),Z5379,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2343,(R (R Z6452 u21 21) u85 85),Z2343,Z2343⟩,⟨(R Z3130 u57 57),(R Z7225 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z1148,Z4773,Z1148,Z1148⟩,⟨Z1873,Z5624,Z1873,Z1873⟩,⟨(R u112 Z2485 112),Z6895,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3326,Z7364,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3615,Z7545,(R Z326 u3 3)⟩,⟨Z1360,Z5067,Z1360,Z1360⟩,⟨(R u112 Z2074 112),Z5864,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2821,Z7054,Z2821,Z2821⟩⟩,⟨⟨(R Z639 u9 9),Z3829,(R (R Z7675 u21 21) u85 85),(R Z639 u9 9)⟩,⟨Z1498,Z5241,Z1498,Z1498⟩,⟨Z2241,(R Z6224 u74 74),Z2241,Z2241⟩,⟨Z3005,Z7148,Z3005,Z3005⟩⟩,⟨⟨(R Z931 u81 81),Z4225,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1644 96),Z5453,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),(R (R Z6480 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3156,(R Z7246 u74 74),Z3156,Z3156⟩⟩,⟨⟨(R Z1198 u85 85),Z4821,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1905,Z5681,Z1905,Z1905⟩,⟨Z2646,Z6926,Z2646,Z2646⟩,⟨Z3378,Z7398,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),Z3445,Z7435,(R u4 Z161 4)⟩,⟨(R u96 Z1244 96),Z4909,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z1972 u98 98),Z5738,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u49 Z2692 49),(R (R Z6971 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z405 u68 68),Z3668,Z7581,(R Z405 u68 68)⟩,⟨Z1397,Z5122,Z1397,Z1397⟩,⟨(R u34 Z2144 34),Z6073,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u118 Z2878 118),(R (R Z7083 u21 21) u85 85),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z706,Z3866,Z7714,Z706⟩,⟨(R u32 Z1533 32),Z5286,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2292,Z6318,Z2292,Z2292⟩,⟨Z3052,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z998,Z4565,Z998,Z998⟩,⟨Z1765,Z5559,Z1765,Z1765⟩,⟨(R u112 Z2432 112),Z6580,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3248,Z7301,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z257,Z3501,Z7497,Z257⟩,⟨(R (R Z1306 u73 73) u81 81),Z4957,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2017,Z5771,Z2017,Z2017⟩,⟨(R u118 Z2773 118),Z7001,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3735,Z7621,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1418 32),Z5158,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2191,Z6126,Z2191,Z2191⟩,⟨Z2958,Z7104,Z2958,Z2958⟩⟩,⟨⟨Z762,Z3981,Z7779,Z762⟩,⟨(R u32 Z1574 32),Z5342,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2330,Z6400,Z2330,Z2330⟩,⟨Z3108,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3108,Z3108⟩⟩,⟨⟨(R Z1041 u68 68),Z4744,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u4 Z1828 4),Z5585,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u112 Z2473 112),Z6660,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7336 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z303,Z3561,Z7518,Z303⟩,⟨Z1337,Z5053,Z1337,Z1337⟩,⟨(R u48 Z2045 48),Z5832,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2790,(R Z7040 u74 74),Z2790,Z2790⟩⟩,⟨⟨(R Z614 u74 74),Z3793,(R (R Z7660 u21 21) u85 85),(R Z614 u74 74)⟩,⟨(R u96 Z1457 96),Z5213,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2227,(R Z6182 u74 74),Z2227,Z2227⟩,⟨Z2987,Z7125,Z2987,Z2987⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4081,Z7841,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1606 96),Z5393,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),(R (R Z6460 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3137,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3137,Z3137⟩⟩,⟨⟨Z1167,Z4784,Z1167,Z1167⟩,⟨Z1880,Z5635,Z1880,Z1880⟩,⟨(R u113 Z2507 113),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3333,Z7376,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3619,Z7551,(R u67 Z344 67)⟩,⟨Z1371,Z5071,Z1371,Z1371⟩,⟨(R (R Z2105 u9 9) u33 33),Z5870,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2828,Z7059,Z2828,Z2828⟩⟩,⟨⟨Z648,Z3842,(R (R Z7683 u21 21) u85 85),Z648⟩,⟨Z1505,Z5253,Z1505,Z1505⟩,⟨(R u48 Z2253 48),(R (R Z6248 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7152,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z936,Z4297,Z936,Z936⟩,⟨(R u96 Z1648 96),Z5521,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),(R (R Z6488 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3180 u54 54),(R Z7261 u74 74),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u32 Z1203 32),Z4843,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5689,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6934 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3397,Z7408,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3418,Z7417,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u32 Z1215 32),Z4861,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u34 Z1931 34),Z5702,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2671,Z6951,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z359 4),Z3637,Z7566,(R u4 Z359 4)⟩,⟨Z1378,Z5091,Z1378,Z1378⟩,⟨Z2112,Z5923,Z2112,Z2112⟩,⟨(R Z2838 u115 115),Z7065,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z668 u69 69),Z3852,Z7697,(R Z668 u69 69)⟩,⟨Z1515,Z5261,Z1515,Z1515⟩,⟨(R u48 Z2261 48),Z6266,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3029,Z7160,Z3029,Z3029⟩⟩,⟨⟨Z967,Z4441,Z967,Z967⟩,⟨(R u96 Z1653 96),Z5529,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2404 48),Z6504,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u118 Z3192 118),(R Z7269 u74 74),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3455,Z7467,(R u1 Z195 1)⟩,⟨(R (R Z1278 u9 9) u57 57),Z4921,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z1993,Z5745,Z1993,Z1993⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z6978 u21 21) u85 85),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3680,Z7599,(R (R Z480 u2 2) u9 9)⟩,⟨Z1402,Z5138,Z1402,Z1402⟩,⟨(R u34 Z2156 34),(R Z6102 u74 74),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u113 Z2924 113),Z7089,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z724,Z3873,Z7722,Z724⟩,⟨(R u96 Z1548 96),Z5298,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,Z6350,Z2312,Z2312⟩,⟨Z3078,(R Z7182 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z1017,Z4661,Z1017,Z1017⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5568,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),Z6606,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3258,Z7313,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3527,(R (R Z7504 u21 21) u85 85),(R Z268 u2 2)⟩,⟨Z1313,Z4983,Z1313,Z1313⟩,⟨Z2025,Z5786,Z2025,Z2025⟩,⟨(R u118 Z2778 118),Z7010,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z557,Z3760,(R (R Z7639 u21 21) u85 85),Z557⟩,⟨(R u32 Z1426 32),Z5183,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2204,Z6139,Z2204,Z2204⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7111 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z774,Z4025,Z7799,Z774⟩,⟨(R u32 Z1579 32),Z5371,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2335,Z6420,Z2335,Z2335⟩,⟨Z3119,(R Z7212 u74 74),Z3119,Z3119⟩⟩,⟨⟨(R u118 Z1134 118),Z4757,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z1865 u98 98),Z5599,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u112 Z2478 112),Z6700,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3319,(R (R Z7342 u21 21) u85 85),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z314,Z3579,Z7536,Z314⟩,⟨Z1351,Z5060,Z1351,Z1351⟩,⟨(R u112 Z2061 112),Z5847,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2801,(R Z7046 u74 74),Z2801,Z2801⟩⟩,⟨⟨Z621,Z3820,(R (R Z7666 u21 21) u85 85),Z621⟩,⟨Z1473,Z5230,Z1473,Z1473⟩,⟨Z2234,(R (R (R Z6188 u21 21) u74 74) u85 85),Z2234,Z2234⟩,⟨Z2993,Z7139,Z2993,Z2993⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4105,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u32 Z1628 32),Z5410,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2361 48),(R (R Z6465 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3147,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3147,Z3147⟩⟩,⟨⟨Z1180,Z4799,Z1180,Z1180⟩,⟨Z1891,Z5649,Z1891,Z1891⟩,⟨(R u113 Z2550 113),(R Z6915 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3351,Z7387,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3427,(R (R Z7426 u21 21) u85 85),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u32 Z1221 32),Z4869,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u118 Z1953 118),Z5712,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R Z2675 u115 115),Z6957,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z377,Z3644,(R (R Z7571 u21 21) u85 85),Z377⟩,⟨Z1382,Z5100,Z1382,Z1382⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6036 u74 74),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2865,(R (R Z7070 u21 21) u85 85),Z2865,Z2865⟩⟩,⟨⟨Z676,Z3857,Z7702,Z676⟩,⟨(R u32 Z1520 32),Z5265,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2275 112),Z6288,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3037,Z7168,Z3037,Z3037⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4489,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1657 96),Z5543,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2408 48),Z6528,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3211,(R Z7279 u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3488,Z7487,(R u1 Z207 1)⟩,⟨Z1284,Z4929,Z1284,Z1284⟩,⟨Z2002,Z5750,Z2002,Z2002⟩,⟨(R u118 Z2763 118),Z6983,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z512,Z3701,Z7609,Z512⟩,⟨Z1407,Z5144,Z1407,Z1407⟩,⟨(R Z2183 u98 98),Z6114,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u113 Z2933 113),Z7094,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z738,Z3878,Z7731,Z738⟩,⟨(R u96 Z1558 96),Z5306,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2316,(R (R Z6356 u21 21) u85 85),Z2316,Z2316⟩,⟨Z3087,(R Z7188 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z1028,Z4721,Z1028,Z1028⟩,⟨(R u67 Z1809 67),Z5574,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u48 Z2461 48),Z6624,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3262,(R (R Z7320 u21 21) u85 85),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z293,Z3534,(R (R Z7509 u21 21) u85 85),Z293⟩,⟨Z1317,Z5002,Z1317,Z1317⟩,⟨Z2029,Z5801,Z2029,Z2029⟩,⟨(R u118 Z2782 118),Z7019,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u4 Z567 4),Z3764,(R (R Z7652 u21 21) u85 85),(R u4 Z567 4)⟩,⟨(R u96 Z1440 96),Z5189,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2214,Z6156,Z2214,Z2214⟩,⟨Z2976,(R (R Z7116 u21 21) u85 85),Z2976,Z2976⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4053,Z7806,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1599 96),Z5376,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2340,Z6448,Z2340,Z2340⟩,⟨(R Z3126 u57 57),(R Z7220 u74 74),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u118 Z1140 118),Z4763,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z1869 u68 68),Z5609,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2482 112),Z6885,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3323,Z7349,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3595,Z7542,(R Z321 u3 3)⟩,⟨(R Z1357 u74 74),Z5064,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u112 Z2070 112),Z5856,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2813 u51 51),(R Z7051 u74 74),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z633,Z3826,(R (R Z7671 u21 21) u85 85),Z633⟩,⟨Z1482,Z5236,Z1482,Z1482⟩,⟨Z2238,(R Z6206 u74 74),Z2238,Z2238⟩,⟨Z2997,Z7144,Z2997,Z2997⟩⟩,⟨⟨Z924,Z4161,Z924,Z924⟩,⟨(R u32 Z1638 32),Z5416,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2375 112),(R (R Z6470 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3153,(R Z7241 u74 74),Z3153,Z3153⟩⟩,⟨⟨(R Z1195 u85 85),Z4816,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z1896 u33 33),Z5671,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u113 Z2557 113),Z6921,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3361,Z7395,Z3361,Z3361⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z3434,(R (R Z7431 u21 21) u85 85),(R u4 Z158 4)⟩,⟨(R u96 Z1238 96),Z4900,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u118 Z1960 118),Z5724,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R Z2679 u115 115),Z6964,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R Z401 u68 68),Z3651,(R (R Z7576 u21 21) u85 85),(R Z401 u68 68)⟩,⟨Z1390,Z5110,Z1390,Z1390⟩,⟨Z2136,Z6057,Z2136,Z2136⟩,⟨(R u118 Z2870 118),Z7078,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z695,Z3861,Z7708,Z695⟩,⟨(R u32 Z1530 32),Z5272,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2285 112),(R (R Z6302 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3049 u115 115),Z7172,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u4 Z992 4),Z4541,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5550,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2429 112),Z6574,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3232,Z7294,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z251,Z3496,Z7493,Z251⟩,⟨(R Z1302 u81 81),Z4940,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2014,Z5767,Z2014,Z2014⟩,⟨(R u118 Z2770 118),Z6989,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z531,Z3708,Z7615,Z531⟩,⟨Z1411,Z5148,Z1411,Z1411⟩,⟨(R (R Z2187 u74 74) u98 98),(R (R Z6122 u21 21) u85 85),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R u113 Z2939 113),Z7100,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z748,Z3883,Z7773,Z748⟩,⟨Z1570,Z5333,Z1570,Z1570⟩,⟨Z2327,Z6380,Z2327,Z2327⟩,⟨Z3104,(R Z7196 u74 74),Z3104,Z3104⟩⟩,⟨⟨(R Z1038 u68 68),Z4737,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u34 Z1820 34),Z5581,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u48 Z2468 48),Z6646,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7332 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3555,Z7514,(R (R Z298 u66 66) u69 69)⟩,⟨Z1330,Z5028,Z1330,Z1330⟩,⟨(R u48 Z2039 48),Z5816,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2786 118),(R Z7037 u74 74),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z588,Z3771,(R (R Z7657 u21 21) u85 85),Z588⟩,⟨(R u96 Z1450 96),Z5202,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2223,(R Z6174 u74 74),Z2223,Z2223⟩,⟨Z2984,Z7121,Z2984,Z2984⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4069,Z7821,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1603 96),Z5380,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2344,(R (R Z6457 u21 21) u85 85),Z2344,Z2344⟩,⟨(R Z3131 u57 57),(R Z7226 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z1154,Z4774,Z1154,Z1154⟩,⟨Z1874,Z5625,Z1874,Z1874⟩,⟨(R u112 Z2487 112),Z6898,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3327,Z7370,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3616,Z7546,(R u67 Z331 67)⟩,⟨Z1362,Z5068,Z1362,Z1362⟩,⟨(R u112 Z2076 112),Z5865,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2822,Z7055,Z2822,Z2822⟩⟩,⟨⟨(R Z640 u9 9),Z3830,(R (R Z7676 u21 21) u85 85),(R Z640 u9 9)⟩,⟨Z1499,Z5242,Z1499,Z1499⟩,⟨(R u48 Z2243 48),(R Z6230 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3006,Z7149,Z3006,Z3006⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4229,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1645 96),Z5459,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),(R (R Z6482 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3157,(R Z7257 u74 74),Z3157,Z3157⟩⟩,⟨⟨Z1199,Z4822,Z1199,Z1199⟩,⟨Z1911,Z5683,Z1911,Z1911⟩,⟨Z2647,Z6929,Z2647,Z2647⟩,⟨Z3384,(R (R Z7399 u21 21) u85 85),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),Z3446,Z7443,(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,⟨(R u96 Z1245 96),Z4910,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1977,Z5741,Z1977,Z1977⟩,⟨(R u49 Z2693 49),(R (R Z6973 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z471,Z3670,Z7582,Z471⟩,⟨Z1398,Z5127,Z1398,Z1398⟩,⟨(R u34 Z2145 34),Z6075,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u118 Z2879 118),Z7084,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z707,Z3868,Z7715,Z707⟩,⟨(R u32 Z1534 32),Z5287,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,Z6326,Z2295,Z2295⟩,⟨Z3054,(R Z7177 u74 74),Z3054,Z3054⟩⟩,⟨⟨(R u4 Z999 4),Z4577,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1770,Z5561,Z1770,Z1770⟩,⟨(R u112 Z2433 112),Z6594,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3250,Z7305,Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z261,Z3503,Z7498,Z261⟩,⟨Z1307,Z4971,Z1307,Z1307⟩,⟨Z2019,Z5773,Z2019,Z2019⟩,⟨(R u118 Z2774 118),Z7002,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3739,(R (R Z7634 u21 21) u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5160,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2193,Z6128,Z2193,Z2193⟩,⟨Z2959,Z7105,Z2959,Z2959⟩⟩,⟨⟨Z763,Z3985,Z7783,Z763⟩,⟨(R u32 Z1575 32),Z5345,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2331,(R (R Z6402 u21 21) u85 85),Z2331,Z2331⟩,⟨Z3109,(R Z7204 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z1095,Z4745,Z1095,Z1095⟩,⟨(R u34 Z1830 34),Z5586,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u112 Z2474 112),Z6664,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7337 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z304,Z3564,Z7519,Z304⟩,⟨Z1338,Z5056,Z1338,Z1338⟩,⟨(R u48 Z2047 48),Z5834,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2791,(R (R (R Z7041 u21 21) u74 74) u85 85),Z2791,Z2791⟩⟩,⟨⟨(R Z616 u68 68),Z3794,(R (R Z7661 u21 21) u85 85),(R Z616 u68 68)⟩,⟨(R u96 Z1458 96),Z5217,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2228,(R Z6184 u74 74),Z2228,Z2228⟩,⟨Z2988,Z7126,Z2988,Z2988⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4089,Z7849,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1607 96),Z5394,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),(R (R Z6461 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3138,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3138,Z3138⟩⟩,⟨⟨(R Z1169 u21 21),Z4785,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1881,Z5640,Z1881,Z1881⟩,⟨(R u113 Z2508 113),(R Z6906 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3335,Z7377,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z346,Z3620,Z7556,Z346⟩,⟨Z1374,Z5072,Z1374,Z1374⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5871,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2833,Z7060,Z2833,Z2833⟩⟩,⟨⟨Z654,Z3847,(R (R Z7684 u21 21) u85 85),Z654⟩,⟨Z1508,Z5254,Z1508,Z1508⟩,⟨(R u48 Z2254 48),Z6252,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7154,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z941,Z4301,Z941,Z941⟩,⟨(R u96 Z1649 96),Z5524,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),(R (R Z6490 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3181,(R Z7262 u74 74),Z3181,Z3181⟩⟩,⟨⟨(R u32 Z1206 32),Z4848,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5692,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6935,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3399,Z7410,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3420,Z7421,(R u67 (R u65 Z125 65) 67)⟩,⟨(R u32 Z1216 32),Z4862,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u34 Z1937 34),Z5704,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2672,Z6952,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z365 4),Z3639,(R (R Z7567 u21 21) u85 85),(R u4 Z365 4)⟩,⟨Z1379,Z5092,Z1379,Z1379⟩,⟨Z2115,Z5943,Z2115,Z2115⟩,⟨(R Z2839 u115 115),Z7066,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3854,Z7698,(R (R Z669 u69 69) u73 73)⟩,⟨(R Z1516 u85 85),Z5262,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2269 112),Z6268,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3031,Z7161,Z3031,Z3031⟩⟩,⟨⟨(R u67 Z968 67),Z4457,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u96 Z1654 96),Z5530,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2405 48),Z6508,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u118 Z3193 118),(R Z7270 u74 74),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3456,Z7471,(R u1 Z199 1)⟩,⟨(R (R Z1279 u9 9) u57 57),Z4923,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z1996,Z5746,Z1996,Z1996⟩,⟨(R u113 Z2718 113),(R (R Z6979 u21 21) u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3684,Z7602,(R (R Z481 u2 2) u9 9)⟩,⟨Z1404,Z5139,Z1404,Z1404⟩,⟨Z2159,Z6106,Z2159,Z2159⟩,⟨(R u113 Z2927 113),Z7091,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z735,Z3874,Z7727,Z735⟩,⟨(R u96 Z1549 96),Z5303,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2313,Z6352,Z2313,Z2313⟩,⟨Z3080,(R Z7184 u74 74),Z3080,Z3080⟩⟩,⟨⟨Z1019,Z4669,Z1019,Z1019⟩,⟨Z1796,Z5569,Z1796,Z1796⟩,⟨(R u48 Z2456 48),Z6616,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3259,Z7316,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3528,(R (R Z7505 u21 21) u85 85),(R Z270 u2 2)⟩,⟨Z1314,Z4985,Z1314,Z1314⟩,⟨Z2026,Z5787,Z2026,Z2026⟩,⟨(R u118 Z2779 118),Z7013,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u67 Z558 67),Z3761,(R (R Z7640 u21 21) u85 85),(R u67 Z558 67)⟩,⟨(R u32 Z1430 32),Z5184,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2205,Z6142,Z2205,Z2205⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7112 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z775,Z4033,Z7802,Z775⟩,⟨(R u32 Z1580 32),Z5372,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2336,Z6426,Z2336,Z2336⟩,⟨Z3120,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3120,Z3120⟩⟩,⟨⟨(R u118 Z1137 118),Z4758,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z1866 u68 68) u98 98),Z5600,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u112 Z2479 112),Z6710,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3320,Z7344,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z315,Z3589,Z7538,Z315⟩,⟨(R Z1354 u74 74),Z5061,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u112 Z2064 112),Z5849,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2802,(R Z7047 u74 74),Z2802,Z2802⟩⟩,⟨⟨Z622,Z3821,(R (R Z7667 u21 21) u85 85),Z622⟩,⟨Z1476,Z5231,Z1476,Z1476⟩,⟨Z2235,(R Z6190 u74 74),Z2235,Z2235⟩,⟨Z2994,Z7141,Z2994,Z2994⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4109,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u32 Z1629 32),Z5411,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2362 48),(R (R Z6466 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3150,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3150,Z3150⟩⟩,⟨⟨Z1181,Z4803,Z1181,Z1181⟩,⟨(R Z1892 u33 33),Z5658,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2552 113),Z6917,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3352,Z7392,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3428,(R (R Z7427 u21 21) u85 85),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u96 Z1229 96),Z4875,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1954,Z5715,Z1954,Z1954⟩,⟨(R Z2676 u115 115),(R (R Z6959 u21 21) u85 85),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z382,Z3645,(R (R Z7572 u21 21) u85 85),Z382⟩,⟨Z1385,Z5104,Z1385,Z1385⟩,⟨(R (R Z2133 u73 73) u97 97),Z6044,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z2866 u54 54),Z7073,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z678,Z3858,Z7703,Z678⟩,⟨(R u32 Z1521 32),Z5266,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2279 112),Z6294,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3044,Z7169,Z3044,Z3044⟩⟩,⟨⟨Z989,Z4501,Z989,Z989⟩,⟨(R u96 Z1658 96),Z5544,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2410 48),Z6532,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3222,(R Z7280 u74 74),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3489,(R (R Z7489 u21 21) u85 85),(R u1 Z212 1)⟩,⟨Z1287,Z4930,Z1287,Z1287⟩,⟨Z2004,Z5751,Z2004,Z2004⟩,⟨(R u118 Z2764 118),Z6984,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z518,Z3703,Z7610,Z518⟩,⟨Z1408,Z5145,Z1408,Z1408⟩,⟨(R (R Z2184 u74 74) u98 98),Z6118,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R u113 Z2934 113),(R (R Z7095 u21 21) u85 85),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z739,Z3879,Z7732,Z739⟩,⟨(R u96 Z1559 96),Z5309,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2318,Z6358,Z2318,Z2318⟩,⟨Z3100,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3100,Z3100⟩⟩,⟨⟨Z1030,Z4725,Z1030,Z1030⟩,⟨(R (R Z1812 u97 97) u115 115),Z5576,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2462 48),Z6628,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3264,Z7324,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3536,(R (R Z7510 u21 21) u85 85),(R (R Z294 u66 66) u69 69)⟩,⟨Z1322,Z5007,Z1322,Z1322⟩,⟨(R u48 Z2032 48),Z5810,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2783 118),Z7020,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z568,Z3765,(R (R Z7653 u21 21) u85 85),Z568⟩,⟨(R u96 Z1444 96),Z5196,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2217,Z6158,Z2217,Z2217⟩,⟨Z2978,(R (R Z7117 u21 21) u85 85),Z2978,Z2978⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4057,Z7813,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1600 96),Z5377,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2341,(R (R Z6450 u21 21) u85 85),Z2341,Z2341⟩,⟨(R Z3127 u57 57),(R Z7221 u74 74),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u118 Z1141 118),Z4768,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R (R Z1870 u68 68) u98 98),Z5610,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u112 Z2483 112),Z6888,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3324,Z7351,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3613,Z7543,(R Z322 u3 3)⟩,⟨(R Z1358 u74 74),Z5065,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u112 Z2071 112),Z5859,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2815,(R Z7052 u74 74),Z2815,Z2815⟩⟩,⟨⟨Z634,Z3827,(R (R Z7672 u21 21) u85 85),Z634⟩,⟨Z1485,Z5239,Z1485,Z1485⟩,⟨Z2239,(R Z6208 u74 74),Z2239,Z2239⟩,⟨Z2998,Z7145,Z2998,Z2998⟩⟩,⟨⟨Z927,Z4197,Z927,Z927⟩,⟨(R u32 Z1642 32),Z5417,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),(R (R Z6472 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3154,(R Z7242 u74 74),Z3154,Z3154⟩⟩,⟨⟨(R Z1196 u85 85),Z4817,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z1897 u33 33),Z5679,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2628,Z6923,Z2628,Z2628⟩,⟨Z3366,Z7396,Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z3437,(R (R Z7432 u21 21) u85 85),(R u4 Z159 4)⟩,⟨(R u96 Z1241 96),Z4903,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u118 Z1966 118),Z5727,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2680,Z6968,Z2680,Z2680⟩⟩,⟨⟨Z403,Z3663,(R (R Z7577 u21 21) u85 85),Z403⟩,⟨Z1395,Z5116,Z1395,Z1395⟩,⟨(R u34 Z2138 34),Z6059,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2873,Z7079,Z2873,Z2873⟩⟩,⟨⟨Z697,Z3863,Z7709,Z697⟩,⟨(R u32 Z1531 32),Z5277,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),(R (R Z6304 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3050 u115 115),(R Z7173 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z993,Z4557,Z993,Z993⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5551,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2430 112),Z6576,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3234,(R (R Z7295 u21 21) u85 85),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z255,Z3498,Z7494,Z255⟩,⟨(R (R Z1304 u73 73) u81 81),Z4945,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2015,Z5768,Z2015,Z2015⟩,⟨(R u118 Z2771 118),Z6990,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3724,Z7619,(R (R Z533 u3 3) u9 9)⟩,⟨Z1412,Z5149,Z1412,Z1412⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z6123 u21 21) u85 85),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z2942,Z7101,Z2942,Z2942⟩⟩,⟨⟨Z749,Z3886,Z7774,Z749⟩,⟨Z1572,Z5336,Z1572,Z1572⟩,⟨Z2328,Z6390,Z2328,Z2328⟩,⟨Z3105,(R Z7201 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R Z1039 u68 68),Z4742,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u34 Z1821 34),Z5583,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u48 Z2471 48),Z6648,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7334 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3559,Z7515,(R Z299 u66 66)⟩,⟨Z1333,Z5029,Z1333,Z1333⟩,⟨(R u48 Z2041 48),Z5825,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2787,(R Z7038 u74 74),Z2787,Z2787⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z3773,(R (R Z7658 u21 21) u85 85),(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1451 96),Z5203,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2225,(R Z6176 u74 74),Z2225,Z2225⟩,⟨Z2985,Z7122,Z2985,Z2985⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4073,Z7829,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1604 96),Z5381,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2345,(R (R Z6458 u21 21) u85 85),Z2345,Z2345⟩,⟨Z3132,(R (R (R Z7227 u21 21) u74 74) u85 85),Z3132,Z3132⟩⟩,⟨⟨Z1155,Z4775,Z1155,Z1155⟩,⟨Z1875,Z5626,Z1875,Z1875⟩,⟨(R u49 Z2501 49),(R Z6902 u74 74),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3328,Z7373,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3617,Z7549,(R u67 Z332 67)⟩,⟨Z1368,Z5069,Z1368,Z1368⟩,⟨Z2083,Z5866,Z2083,Z2083⟩,⟨Z2823,(R (R Z7056 u21 21) u85 85),Z2823,Z2823⟩⟩,⟨⟨(R Z643 u9 9),Z3831,(R (R Z7677 u21 21) u85 85),(R Z643 u9 9)⟩,⟨Z1502,Z5247,Z1502,Z1502⟩,⟨(R u48 Z2247 48),Z6244,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3009,Z7150,Z3009,Z3009⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4241,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1646 96),Z5464,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),(R (R Z6484 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3158,(R Z7258 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R Z1200 u85 85),Z4825,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z1918 u97 97),Z5684,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2648,Z6930,Z2648,Z2648⟩,⟨Z3385,Z7403,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z163 u2 2) u3 3) 4),Z3451,Z7455,(R u4 (R (R Z163 u2 2) u3 3) 4)⟩,⟨(R u96 Z1247 96),Z4912,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1989,Z5742,Z1989,Z1989⟩,⟨(R u49 Z2698 49),(R (R Z6974 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z472,Z3675,Z7585,Z472⟩,⟨Z1399,Z5132,Z1399,Z1399⟩,⟨Z2146,Z6078,Z2146,Z2146⟩,⟨Z2885,Z7086,Z2885,Z2885⟩⟩,⟨⟨(R Z719 u74 74),Z3869,Z7717,(R Z719 u74 74)⟩,⟨(R u32 Z1535 32),Z5289,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2306,Z6338,Z2306,Z2306⟩,⟨Z3067,(R Z7179 u74 74),Z3067,Z3067⟩⟩,⟨⟨(R u4 Z1005 4),Z4649,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5563,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2434 112),Z6596,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3252,(R (R Z7308 u21 21) u85 85),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z262,Z3505,Z7500,Z262⟩,⟨Z1309,Z4978,Z1309,Z1309⟩,⟨Z2020,Z5781,Z2020,Z2020⟩,⟨(R u118 Z2775 118),Z7003,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u67 Z543 67),Z3756,(R (R Z7635 u21 21) u85 85),(R u67 Z543 67)⟩,⟨(R u32 Z1420 32),Z5164,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2197,Z6134,Z2197,Z2197⟩,⟨Z2962,(R (R Z7107 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z771,Z3993,Z7785,Z771⟩,⟨(R u32 Z1576 32),Z5357,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2332,(R (R Z6404 u21 21) u85 85),Z2332,Z2332⟩,⟨Z3113,(R Z7206 u74 74),Z3113,Z3113⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z4751,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u34 (R u4 Z1834 4) 34),Z5590,(R u34 (R u4 Z1834 4) 34),(R u34 (R u4 Z1834 4) 34)⟩,⟨(R u112 Z2475 112),Z6668,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7339 u21 21) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z308,Z3566,Z7520,Z308⟩,⟨Z1340,Z5057,Z1340,Z1340⟩,⟨(R u48 Z2048 48),Z5836,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2795,(R Z7042 u74 74),Z2795,Z2795⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z3797,(R (R Z7663 u21 21) u85 85),(R (R Z617 u68 68) u74 74)⟩,⟨Z1463,Z5224,Z1463,Z1463⟩,⟨Z2229,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2229,Z2229⟩,⟨Z2989,Z7127,Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4093,Z7850,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1608 96),Z5399,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),(R (R Z6462 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3141,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3141,Z3141⟩⟩,⟨⟨(R Z1170 u21 21),Z4789,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1885,Z5644,Z1885,Z1885⟩,⟨(R u113 Z2515 113),(R Z6908 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3337,Z7380,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3632,Z7562,(R Z350 u69 69)⟩,⟨Z1375,Z5077,Z1375,Z1375⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5872,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2834 u115 115),Z7061,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z660,Z3848,(R (R Z7685 u21 21) u85 85),Z660⟩,⟨Z1511,Z5258,Z1511,Z1511⟩,⟨(R u48 Z2255 48),Z6258,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7155,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4381,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1650 96),Z5525,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),(R (R Z6492 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3182 u54 54),(R Z7263 u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u32 Z1209 32),Z4854,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5694,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2666,Z6940,Z2666,Z2666⟩,⟨Z3412,(R (R Z7411 u21 21) u85 85),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3422,(R (R Z7423 u21 21) u85 85),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1218 32),Z4863,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u34 Z1942 34),Z5706,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2673,Z6953,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z366 4),Z3641,(R (R Z7569 u21 21) u85 85),(R u4 Z366 4)⟩,⟨Z1380,Z5095,Z1380,Z1380⟩,⟨Z2121,Z6030,Z2121,Z2121⟩,⟨Z2840,Z7067,Z2840,Z2840⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3855,Z7699,(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1517 u85 85),Z5263,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2273 112),Z6272,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3032,Z7162,Z3032,Z3032⟩⟩,⟨⟨(R u67 Z970 67),Z4481,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u96 Z1655 96),Z5531,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2406 48),Z6524,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u118 Z3202 118),(R Z7272 u74 74),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3460,Z7476,(R u1 Z201 1)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4924,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z1997,Z5748,Z1997,Z1997⟩,⟨(R u113 Z2719 113),(R (R Z6980 u21 21) u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3697,Z7605,(R (R Z483 u2 2) u9 9)⟩,⟨Z1405,Z5141,Z1405,Z1405⟩,⟨Z2165,Z6108,Z2165,Z2165⟩,⟨(R u113 Z2928 113),Z7092,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z736,Z3875,Z7728,Z736⟩,⟨(R u96 Z1556 96),Z5304,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2314,(R (R Z6354 u21 21) u85 85),Z2314,Z2314⟩,⟨Z3081,(R Z7185 u74 74),Z3081,Z3081⟩⟩,⟨⟨Z1022,Z4681,Z1022,Z1022⟩,⟨(R u67 Z1798 67),Z5570,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u48 Z2457 48),Z6618,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3260,Z7318,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z287,Z3530,(R (R Z7506 u21 21) u85 85),Z287⟩,⟨Z1315,Z4998,Z1315,Z1315⟩,⟨Z2027,Z5788,Z2027,Z2027⟩,⟨(R u118 Z2780 118),Z7015,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z561 u73 73),Z3762,(R (R Z7641 u21 21) u85 85),(R Z561 u73 73)⟩,⟨(R u32 Z1431 32),Z5185,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2208,Z6146,Z2208,Z2208⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7114 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z777,Z4037,Z7804,Z777⟩,⟨(R u32 Z1581 32),Z5374,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2338,Z6428,Z2338,Z2338⟩,⟨Z3121,(R Z7216 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z1138,Z4760,Z1138,Z1138⟩,⟨(R (R Z1867 u68 68) u98 98),Z5601,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u112 Z2480 112),Z6712,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3321,Z7345,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z316,Z3591,Z7539,Z316⟩,⟨Z1355,Z5062,Z1355,Z1355⟩,⟨(R u112 Z2065 112),Z5851,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2807,(R Z7049 u74 74),Z2807,Z2807⟩⟩,⟨⟨Z628,Z3823,(R (R Z7669 u21 21) u85 85),Z628⟩,⟨Z1478,Z5234,Z1478,Z1478⟩,⟨Z2236,(R Z6198 u74 74),Z2236,Z2236⟩,⟨Z2995,Z7142,Z2995,Z2995⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4113,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u32 Z1633 32),Z5412,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2363 48),(R (R Z6467 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3151,(R Z7239 u74 74),Z3151,Z3151⟩⟩,⟨⟨Z1192,Z4805,Z1192,Z1192⟩,⟨(R Z1893 u33 33),Z5661,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6919,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3357,Z7393,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3430,(R (R Z7428 u21 21) u85 85),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u96 Z1232 96),Z4878,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u118 Z1958 118),Z5716,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2677 u115 115),Z6962,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z383,Z3647,(R (R Z7574 u21 21) u85 85),Z383⟩,⟨Z1388,Z5106,Z1388,Z1388⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z6054 u21 21) u85 85),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u118 Z2867 118),Z7074,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z680,Z3859,Z7705,Z680⟩,⟨(R u32 Z1522 32),Z5267,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2280 112),Z6298,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3046 u115 115),Z7170,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z990,Z4509,Z990,Z990⟩,⟨(R u34 Z1723 34),Z5547,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u48 Z2411 48),Z6570,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3223,(R Z7281 u74 74),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3493,Z7490,(R Z218 u21 21)⟩,⟨Z1293,Z4931,Z1293,Z1293⟩,⟨Z2006,Z5764,Z2006,Z2006⟩,⟨(R u118 Z2768 118),Z6985,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z519,Z3704,Z7611,Z519⟩,⟨Z1409,Z5146,Z1409,Z1409⟩,⟨(R Z2185 u74 74),Z6120,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u113 Z2936 113),Z7098,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z740,Z3880,Z7769,Z740⟩,⟨(R u96 Z1560 96),Z5312,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2319,Z6374,Z2319,Z2319⟩,⟨Z3101,(R Z7191 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R Z1036 u68 68),Z4734,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1818,Z5579,Z1818,Z1818⟩,⟨(R u48 Z2465 48),Z6632,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7325,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3540,(R (R Z7511 u21 21) u85 85),(R (R Z295 u66 66) u69 69)⟩,⟨Z1325,Z5014,Z1325,Z1325⟩,⟨(R u48 Z2035 48),Z5813,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2784 118),Z7032,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R u4 Z579 4),Z3767,(R (R Z7654 u21 21) u85 85),(R u4 Z579 4)⟩,⟨(R u96 Z1445 96),Z5197,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2218,Z6164,Z2218,Z2218⟩,⟨Z2979,Z7119,Z2979,Z2979⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4061,Z7814,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1601 96),Z5378,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2342,(R (R Z6451 u21 21) u85 85),Z2342,Z2342⟩,⟨(R Z3128 u57 57),(R Z7224 u74 74),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R Z1142 u85 85),Z4769,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1871,Z5611,Z1871,Z1871⟩,⟨(R u112 Z2484 112),(R (R Z6889 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3325,Z7352,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3614,Z7544,(R Z323 u3 3)⟩,⟨(R Z1359 u74 74),Z5066,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2073 112),Z5862,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2816,Z7053,Z2816,Z2816⟩⟩,⟨⟨Z638,Z3828,(R (R Z7674 u21 21) u85 85),Z638⟩,⟨(R Z1490 u21 21),Z5240,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2240,(R Z6210 u74 74),Z2240,Z2240⟩,⟨Z2999,Z7146,Z2999,Z2999⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4221,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1643 96),Z5422,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),(R (R Z6478 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3155,(R Z7245 u74 74),Z3155,Z3155⟩⟩,⟨⟨(R Z1197 u85 85),Z4818,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1899,Z5680,Z1899,Z1899⟩,⟨Z2645,Z6925,Z2645,Z2645⟩,⟨Z3375,Z7397,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),Z3439,(R (R Z7433 u21 21) u85 85),(R u4 Z160 4)⟩,⟨(R u96 Z1242 96),Z4904,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u118 Z1970 118),Z5733,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2681,Z6969,Z2681,Z2681⟩⟩,⟨⟨(R Z404 u68 68),Z3665,Z7580,(R Z404 u68 68)⟩,⟨Z1396,Z5120,Z1396,Z1396⟩,⟨(R u34 Z2141 34),Z6066,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2876,Z7082,Z2876,Z2876⟩⟩,⟨⟨Z705,Z3864,Z7711,Z705⟩,⟨(R u32 Z1532 32),Z5280,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),Z6314,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3051 u115 115),(R Z7175 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z996,Z4561,Z996,Z996⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5558,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2431 112),Z6578,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3235,Z7300,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z256,Z3500,Z7495,Z256⟩,⟨(R (R Z1305 u73 73) u81 81),Z4946,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2016,Z5770,Z2016,Z2016⟩,⟨(R u118 Z2772 118),Z6991,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3733,Z7620,(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),Z5152,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2189,(R (R Z6124 u21 21) u85 85),Z2189,Z2189⟩,⟨Z2946,Z7103,Z2946,Z2946⟩⟩,⟨⟨Z761,Z3973,Z7776,Z761⟩,⟨(R u32 Z1573 32),Z5337,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2329,Z6392,Z2329,Z2329⟩,⟨Z3107,(R Z7202 u74 74),Z3107,Z3107⟩⟩,⟨⟨(R Z1040 u68 68),Z4743,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u34 (R u4 Z1822 4) 34),Z5584,(R u34 (R u4 Z1822 4) 34),(R u34 (R u4 Z1822 4) 34)⟩,⟨(R u112 Z2472 112),Z6652,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7335 u21 21) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z300,Z3560,Z7516,Z300⟩,⟨Z1335,Z5030,Z1335,Z1335⟩,⟨(R u48 Z2044 48),Z5827,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2789,(R Z7039 u74 74),Z2789,Z2789⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z3774,(R (R Z7659 u21 21) u85 85),(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1452 96),Z5211,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2226,(R Z6178 u74 74),Z2226,Z2226⟩,⟨Z2986,Z7124,Z2986,Z2986⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4077,Z7830,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1605 96),Z5389,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2349 48),(R (R Z6459 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3135,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3135,Z3135⟩⟩,⟨⟨Z1165,Z4779,Z1165,Z1165⟩,⟨Z1879,Z5634,Z1879,Z1879⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z6904 u74 74),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3331,Z7375,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3618,Z7550,(R u67 Z333 67)⟩,⟨Z1369,Z5070,Z1369,Z1369⟩,⟨Z2084,Z5867,Z2084,Z2084⟩,⟨Z2827,Z7057,Z2827,Z2827⟩⟩,⟨⟨(R Z644 u9 9),Z3832,(R (R Z7682 u21 21) u85 85),(R Z644 u9 9)⟩,⟨Z1504,Z5252,Z1504,Z1504⟩,⟨(R u48 Z2249 48),(R (R Z6246 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3018,Z7151,Z3018,Z3018⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4285,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1647 96),Z5474,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2387 112),(R (R Z6486 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R Z3179 u54 54),(R Z7259 u74 74),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z1201,Z4831,Z1201,Z1201⟩,⟨(R (R Z1919 u69 69) u97 97),Z5686,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6933,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3395,Z7404,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),Z3452,Z7458,(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,⟨Z1254,Z4915,Z1254,Z1254⟩,⟨Z1990,Z5743,Z1990,Z1990⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z6975 u21 21) u85 85),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z475,Z3677,Z7586,Z475⟩,⟨Z1400,Z5133,Z1400,Z1400⟩,⟨(R u34 Z2150 34),Z6089,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2891,Z7087,Z2891,Z2891⟩⟩,⟨⟨(R Z720 u74 74),Z3870,Z7719,(R Z720 u74 74)⟩,⟨(R u96 Z1546 96),Z5291,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2310,Z6344,Z2310,Z2310⟩,⟨Z3075,(R Z7180 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z1011,Z4653,Z1011,Z1011⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5565,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2435 112),Z6600,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3255,Z7309,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z263,Z3506,(R (R Z7501 u21 21) u85 85),Z263⟩,⟨Z1311,Z4979,Z1311,Z1311⟩,⟨Z2022,Z5782,Z2022,Z2022⟩,⟨(R u118 Z2776 118),Z7006,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u67 Z555 67),Z3758,(R (R Z7636 u21 21) u85 85),(R u67 Z555 67)⟩,⟨(R u32 Z1424 32),Z5167,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2202,Z6137,Z2202,Z2202⟩,⟨Z2965,(R (R Z7109 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨Z772,Z4009,Z7795,Z772⟩,⟨(R u32 Z1577 32),Z5362,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2333,Z6408,Z2333,Z2333⟩,⟨Z3114,(R Z7207 u74 74),Z3114,Z3114⟩⟩,⟨⟨(R Z1121 u54 54),Z4752,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1850,Z5592,Z1850,Z1850⟩,⟨(R u112 Z2476 112),Z6672,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3317,(R (R Z7340 u21 21) u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z309,Z3572,Z7521,Z309⟩,⟨Z1342,Z5058,Z1342,Z1342⟩,⟨(R u48 Z2050 48),Z5837,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2796,(R Z7044 u74 74),Z2796,Z2796⟩⟩,⟨⟨Z618,Z3799,(R (R Z7664 u21 21) u85 85),Z618⟩,⟨Z1466,Z5225,Z1466,Z1466⟩,⟨Z2230,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2230,Z2230⟩,⟨Z2991,Z7137,Z2991,Z2991⟩⟩,⟨⟨Z883,Z4097,Z7851,Z883⟩,⟨Z1624,Z5400,Z1624,Z1624⟩,⟨(R u48 Z2359 48),(R (R Z6463 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3143,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3143,Z3143⟩⟩,⟨⟨(R Z1172 u21 21),Z4792,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1886,Z5645,Z1886,Z1886⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z6910 u74 74),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3339,Z7381,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z353,Z3633,Z7563,Z353⟩,⟨Z1376,Z5078,Z1376,Z1376⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5879,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2835 u115 115),Z7062,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3849,(R (R Z7686 u21 21) u85 85),(R (R Z665 u69 69) u73 73)⟩,⟨(R Z1513 u85 85),Z5259,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2259 48),Z6260,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7156,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4389,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1651 96),Z5526,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2402 48),Z6500,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R Z3184 u54 54),(R Z7266 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u32 Z1210 32),Z4859,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1924,Z5700,Z1924,Z1924⟩,⟨Z2669,Z6946,Z2669,Z2669⟩,⟨Z3413,Z7412,Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41820 ok41820)
