import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s34634 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3522863) (lf 1126010965705195594) (lf 286731)) (node (lf 855780697969049742) (lf 6862891436130552741904) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197556239) (lf 9372062977818008420398) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846250187) (lf 675618010907705358) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892968591) (lf 3539297) (lf 13892968591) (lf 13892968591)) (node (lf 34638307680279) (lf 8855148807692109463576) (lf 34638307680279) (lf 34638307680279)) (node (lf 64327403610195) (lf 10805583892) (lf 64327403610195) (lf 64327403610195)) (node (lf 1675407239156768820) (lf 91266713174036) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 102815008792731) (lf 900799095143424016) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094009373) (lf 9297996768450533867548) (lf 4094009373) (lf 4094009373)) (node (lf 50033349713947) (lf 1157552657650221078) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372081034554964132026) (lf 8781388854094412939290) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12080971941) (lf 819750794189783086) (lf 12080971941) (lf 12080971941)) (node (lf 1671368) (lf 8855220874082240544808) (lf 1671368) (lf 1671368)) (node (lf 17114587351) (lf 16778272890) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 7748524314949199642662) (lf 3178761) (lf 3178761)))) (node (node (node (lf 145140367032336) (lf 3350935) (lf 145140367032336) (lf 145140367032336)) (node (lf 7583703057) (lf 6420223621556246741008) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491851) (lf 9372026953419035902006) (lf 131406606491851) (lf 131406606491851)) (node (lf 69826572574767) (lf 8560027918612425900046) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 936845490254913678) (lf 3342703) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12819292327) (lf 7600869289869380583448) (lf 12819292327) (lf 12819292327)) (node (lf 12617996333166656798742) (lf 1157552656979132428) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 16712098007) (lf 108858899480596) (lf 16712098007) (lf 16712098007))) (node (node (lf 85837127663781805736280076) (lf 819738698689306648) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228341791) (lf 6420223629252828135454) (lf 4228341791) (lf 4228341791)) (node (lf 122610245001371) (lf 11006148641) (lf 122610245001371) (lf 122610245001371)) (node (lf 139104664395965) (lf 801725403315453978) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3288670247) (lf 1080966172667043898) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 9297942734051098345516) (lf 5973286983) (lf 5973286983)) (node (lf 663585) (lf 1157555959674814538) (lf 663585) (lf 663585)) (node (lf 3195157) (lf 137450899849266) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9887797112474236461066) (lf 3195211) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 102816619602099) (lf 7379481334988652527632) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965263) (lf 9298239979323086733370) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262788374702) (lf 7453376396575170412558) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1252047977422454807) (lf 3449251) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416622761) (lf 7895918118056491204636) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 945844441963970574) (lf 1777753) (lf 1777753)) (node (lf 13872528070710125068344) (lf 90170020102166) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 86441664234464075638292494) (lf 918820090991370268) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 17114325167) (lf 8043564129339985739806) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 141298385125414) (lf 6241820749) (lf 6241820749)) (node (lf 17114816703) (lf 111061680865316) (lf 17114816703) (lf 17114816703))) (node (node (lf 1044931881915957412) (lf 1144027563506122819) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 58829979607051) (lf 8855274919476792344620) (lf 58829979607051) (lf 58829979607051)) (node (lf 9445732885817342951584) (lf 9395404812) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375389) (lf 130855977467986) (lf 3375389) (lf 3375389)))) (node (node (node (lf 43433863553039) (lf 3342675) (lf 43433863553039) (lf 43433863553039)) (node (lf 93091568025198314593222676) (lf 5829873772398985314328) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027399313) (lf 9150666037728258162766) (lf 14027399313) (lf 14027399313)) (node (lf 2007283) (lf 9224470993237368012814) (lf 2007283) (lf 2007283))) (node (node (lf 118757994471574) (lf 3383707) (lf 118757994471574) (lf 118757994471574)) (node (lf 138001528610995) (lf 6862972507520915324956) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885013) (lf 1056788) (lf 16711885013) (lf 16711885013)) (node (lf 13946306041455445884986) (lf 7453376400973216923670) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 270353) (lf 774711499381112872) (lf 270353) (lf 270353)) (node (lf 1548465) (lf 7600959365160463040542) (lf 1548465) (lf 1548465)) (node (lf 1826911) (lf 14094180434) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 9224317882944665042980) (lf 3195139) (lf 3195139))) (node (node (lf 103365905588364) (lf 5756068777307456864272) (lf 103365905588364) (lf 103365905588364)) (node (lf 59928820162635) (lf 9372080991117006307372) (lf 59928820162635) (lf 59928820162635)) (node (lf 132506789159081) (lf 127552744914956) (lf 132506789159081) (lf 132506789159081)) (node (lf 3309861) (lf 8560199075189475590194) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1368207) (lf 3309875) (lf 9224416987425234813010) (lf 1368207)) (node (lf 8781505959783715618958) (lf 7895909104260166680592) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929465414) (lf 9298077846437966217268) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792478765) (lf 1044913185855012878) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1140973581) (lf 3260771) (lf 1140973581) (lf 1140973581)) (node (lf 11437260579666835947542) (lf 6641584554839210524696) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 12544308438262711230484) (lf 137449759055994) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 139104664576213) (lf 14093533204) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 102265185861787) (lf 1080943082922598416) (lf 102265185861787) (lf 102265185861787)) (node (lf 12685107373) (lf 8043699236229295472668) (lf 12685107373) (lf 12685107373)) (node (lf 104575551798932480008470554) (lf 1098966829831716886) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732084845) (lf 97866870046746) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10846928735012546469922) (lf 927837185984978990) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 47834058006599) (lf 9371765736944066543656) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 1157552659529269298) (lf 17114587295) (lf 17114587295)) (node (lf 3293449) (lf 9002920926362240368678) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1812045835) (lf 3473729) (lf 1812045835) (lf 1812045835)) (node (lf 16174686383) (lf 6641602564839673528336) (lf 16174686383) (lf 16174686383)) (node (lf 122609439662223) (lf 8043699252721969889338) (lf 122609439662223) (lf 122609439662223)) (node (lf 13503521126143666798638) (lf 111060204470286) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 46732801155093) (lf 3457393) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 9372026936926361485336) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 141296773791758) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114751191) (lf 111057922768916) (lf 17114751191) (lf 17114751191))) (node (node (lf 990895282853224602) (lf 927825091357073432) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8523341879) (lf 7895963155152276619294) (lf 8523341879) (lf 8523341879)) (node (lf 138003407790235) (lf 1157522971775352868) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606779068) (lf 891797395863027738) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 7046832169) (lf 927851479636181027) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 7527082324569524437036) (lf 14564270279) (lf 14564270279)) (node (lf 1827025) (lf 1157555961688080488) (lf 1827025) (lf 1827025)) (node (lf 3326229) (lf 13288439878) (lf 3326229) (lf 3326229)))) (node (node (node (lf 112710479126669) (lf 3342667) (lf 112710479126669) (lf 112710479126669)) (node (lf 133053122248883) (lf 8043564121643404345360) (lf 133053122248883) (lf 133053122248883)) (node (lf 5436448785) (lf 8855365006862502707272) (lf 5436448785) (lf 5436448785)) (node (lf 1974385) (lf 9002902898769591320590) (lf 1974385) (lf 1974385))) (node (node (lf 100615985504407) (lf 3187075) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622825) (lf 9297870667660967264284) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 141296774512654) (lf 5973401625) (lf 5973401625)) (node (lf 16712114393) (lf 9224110709665224228886) (lf 16712114393) (lf 16712114393))) (node (node (lf 87421577519247) (lf 1134992876326379548) (lf 87421577519247) (lf 87421577519247)) (node (lf 516129) (lf 8043600158137004769310) (lf 516129) (lf 516129)) (node (lf 6241755165) (lf 11945787425) (lf 6241755165) (lf 6241755165)) (node (lf 140203773386943) (lf 130852890460196) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1417261) (lf 1117010363385823267) (lf 1417261) (lf 1417261)) (node (lf 99740291233316286277107722) (lf 8043681230626878980140) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1990891) (lf 82472767504396) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 130857453863016) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9961593097067841052682) (lf 3359063) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 134702322573477) (lf 6715317487938654404632) (lf 134702322573477) (lf 134702322573477)) (node (lf 12470404365078758056002) (lf 9372081009808703979598) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 2056435) (lf 1125982378402168852) (lf 2056435) (lf 2056435))) (node (node (lf 1269787) (lf 3506559) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 8043591149838238384156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711884953) (lf 111061479538708) (lf 16711884953) (lf 16711884953)) (node (lf 140204713140459) (lf 9224281846451064619030) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1319057) (lf 1134999473395925027) (lf 1319057) (lf 1319057)) (node (lf 1515681) (lf 8043708244528061857822) (lf 1515681) (lf 1515681)) (node (lf 6376087583) (lf 17248878696) (lf 6376087583) (lf 6376087583)) (node (lf 3260675) (lf 9224443983734231646244) (lf 3260675) (lf 3260675))) (node (node (lf 26941189316623) (lf 7526956208386795044880) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285802504204) (lf 7600959373956556062766) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 131957033337000) (lf 137448349712396) (lf 131957033337000) (lf 131957033337000)) (node (lf 3227943) (lf 9224317890641246437426) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1630375) (lf 3359031) (lf 1126027458379612264) (lf 1630375)) (node (lf 3288719401) (lf 6198817656675055681552) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967755) (lf 9372026952319524274228) (lf 131405666967755) (lf 131405666967755)) (node (lf 68726792233005) (lf 9224047654872394416142) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5436219409) (lf 3211625) (lf 5436219409) (lf 5436219409)) (node (lf 12416639155) (lf 6420241640352802766872) (lf 12416639155) (lf 12416639155)) (node (lf 16443416787) (lf 1157507577001721868) (lf 16443416787) (lf 16443416787)) (node (lf 136905641074869) (lf 16375513108) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 119859250970779) (lf 1134986279256612880) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685058205) (lf 8043744272225569259548) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139091) (lf 1157516374034399258) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 127553684439066) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 100617059377319) (lf 1080959575597277230) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468220762757849154) (lf 8855364989270316662824) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 778321) (lf 945864784204152902) (lf 778321) (lf 778321)) (node (lf 3211535) (lf 8781695105466144456742) (lf 3211535) (lf 3211535)))) (node (node (node (lf 5033385995) (lf 3162439) (lf 5033385995) (lf 5033385995)) (node (lf 11879653521) (lf 7527046280379342618640) (lf 11879653521) (lf 11879653521)) (node (lf 8191291231262545068174) (lf 9298086856935755857978) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192090799) (lf 130851414065166) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1243039680132481045) (lf 3178869) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 3825639449) (lf 6420178592157042720796) (lf 3825639449) (lf 3825639449)) (node (lf 14967038163) (lf 10805690382) (lf 14967038163) (lf 14967038163)) (node (lf 139654621708470) (lf 1126027458379579412) (lf 139654621708470) (lf 139654621708470))) (node (node (lf 17044242358287) (lf 1116976278524944408) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325111) (lf 6420241643651337650206) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029609626) (lf 1157562554194542628) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69827243663423) (lf 9224416956638909235226) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 101716168335525) (lf 1080976068271767619) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044953874766045382) (lf 8043591158634331406380) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1810641) (lf 141303619682412) (lf 1810641) (lf 1810641)) (node (lf 3293463) (lf 115462277578826) (lf 3293463) (lf 3293463)))) (node (node (node (lf 112160656195725) (lf 3359055) (lf 112160656195725) (lf 112160656195725)) (node (lf 29140480991253) (lf 7600959357463881646096) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448525) (lf 9372081006510169096264) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279994892218925104) (lf 909805197302775822) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14429905047) (lf 3277179) (lf 14429905047) (lf 14429905047)) (node (lf 67624193450035) (lf 8043537106642709839900) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901705) (lf 1125988427059118094) (lf 8120901705) (lf 8120901705)) (node (lf 136905641238745) (lf 111060741341206) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8191075032088930599054) (lf 837756396606275614) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 401441) (lf 7600896314765679738910) (lf 401441) (lf 401441)) (node (lf 16980353243) (lf 13288128545) (lf 16980353243) (lf 16980353243)) (node (lf 1056893) (lf 8781451909986754379812) (lf 1056893) (lf 1056893))) (node (node (lf 11068316686594672459788) (lf 1135026961187029059) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 129207314784459) (lf 9371864818334892130348) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642281) (lf 7453223273088327909388) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440927) (lf 16375513196) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10671497359) (lf 3490139) (lf 10671497359) (lf 10671497359)) (node (lf 9002857885867424759972) (lf 7600761203478323494936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 120410953392339) (lf 9298239996915272777818) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315699) (lf 891797393312530452) (lf 16846315699) (lf 16846315699))) (node (node (lf 50029725442059) (lf 711647908310794256) (lf 50029725442059) (lf 50029725442059)) (node (lf 1548349) (lf 7379535384781250838556) (lf 1548349) (lf 1548349)) (node (lf 67626206978075) (lf 137449758998548) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578791643) (lf 9224443976037650251798) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1351717) (lf 900814488306286627) (lf 1351717) (lf 1351717)) (node (lf 2105505) (lf 9150566932148176764958) (lf 2105505) (lf 2105505)) (node (lf 8523604047) (lf 15972810785) (lf 8523604047) (lf 8523604047)) (node (lf 3326211) (lf 115459861659686) (lf 3326211) (lf 3326211))) (node (node (lf 11142328850567662002190) (lf 9297843639466133225488) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 13758980237) (lf 9371864819434403758126) (lf 13758980237) (lf 13758980237)) (node (lf 7449976939) (lf 891789699281633292) (lf 7449976939) (lf 7449976939)) (node (lf 3375401) (lf 9224471013028577312818) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 4899282961) (lf 3359035) (lf 4899282961) (lf 4899282961)) (node (lf 3288702993) (lf 7526983229984559317008) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967695) (lf 9371846809433940754486) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788191944845393964) (lf 7748326143371455447054) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 114910844559501) (lf 3244397) (lf 114910844559501) (lf 114910844559501)) (node (lf 105015642841239) (lf 8043555118842196099096) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761367) (lf 10805673996) (lf 1761367) (lf 1761367)) (node (lf 1117027414004367540) (lf 97863783038996) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 51129237069845) (lf 756688302966595608) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091037) (lf 9371927859933582409756) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066955) (lf 891801247240732698) (lf 122610245066955) (lf 122610245066955)) (node (lf 114852675792889672121417788) (lf 137449289236506) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 100067236446375) (lf 918836583665786938) (lf 100067236446375) (lf 100067236446375)) (node (lf 14430101703) (lf 9372080988917983051816) (lf 14430101703) (lf 14430101703)) (node (lf 761937) (lf 945866983227408458) (lf 761937) (lf 761937)) (node (lf 3457297) (lf 127555295051826) (lf 3457297) (lf 3457297)))) (node (node (node (lf 24740957921293) (lf 3293511) (lf 24740957921293) (lf 24740957921293)) (node (lf 32439284441139) (lf 8855211853688846254096) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 8855419042361449857082) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485263) (lf 8560090969007209201678) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 47830836387863) (lf 3252619) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639157) (lf 7379409283991684235292) (lf 12416639157) (lf 12416639157)) (node (lf 14430134423) (lf 891801246435426318) (lf 14430134423) (lf 14430134423)) (node (lf 2039929) (lf 7305604289999667413014) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915343) (lf 711654507528044572) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819292335) (lf 7600833264370896437278) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 17248337958) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186097745982) (lf 7453232293481722200100) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 128104984289445) (lf 1080977167783411747) (lf 128104984289445) (lf 128104984289445)) (node (lf 58829040082955) (lf 9371756731943835041836) (lf 58829040082955) (lf 58829040082955)) (node (lf 2105561) (lf 6051171644292049518604) (lf 2105561) (lf 2105561)) (node (lf 3490073) (lf 134153975529546) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1171471) (lf 3195219) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 9371864802941729341456) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432137) (lf 9372026965513663807564) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011731804336) (lf 8781596013080202592270) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 31337759301653) (lf 3473789) (lf 31337759301653) (lf 31337759301653)) (node (lf 11585104751533025091610) (lf 8043555121041219354652) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384969) (lf 90170758299668) (lf 14564384969) (lf 14564384969)) (node (lf 69827377979451) (lf 130851950936086) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1318945) (lf 1080950779503992862) (lf 1318945) (lf 1318945)) (node (lf 1564849) (lf 8855274911780210950174) (lf 1564849) (lf 1564849)) (node (lf 14832803997) (lf 13557309514) (lf 14832803997) (lf 14832803997)) (node (lf 2105597) (lf 9002920925262728740900) (lf 2105597) (lf 2105597))) (node (node (lf 103915460010125) (lf 1144046255204073539) (lf 103915460010125) (lf 103915460010125)) (node (lf 128656686547147) (lf 9150566939844758159404) (lf 128656686547147) (lf 128656686547147)) (node (lf 1621357445551554600) (lf 97865930522636) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3178789) (lf 137455329034356) (lf 3178789) (lf 3178789)))) (node (node (node (lf 113810124972175) (lf 3440993) (lf 113810124972175) (lf 113810124972175)) (node (lf 1098981675520925860) (lf 6420178589958019465240) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 133055269994707) (lf 9298276037806919712880) (lf 133055269994707) (lf 133055269994707)) (node (lf 68727597867061) (lf 11006148628) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50031738740763) (lf 783705503086960656) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107771) (lf 7896044218846057807900) (lf 8389107771) (lf 8389107771)) (node (lf 67626341195851) (lf 17248206870) (lf 67626341195851) (lf 67626341195851)) (node (lf 138004481663163) (lf 7305649328194964455450) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1315079681447600162) (lf 1080958476085461027) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 680003) (lf 9372080983420424912926) (lf 680003) (lf 680003)) (node (lf 14967070927) (lf 16375881844) (lf 14967070927) (lf 14967070927)) (node (lf 3482023) (lf 134151559610406) (lf 3482023) (lf 3482023))) (node (node (lf 131403519221903) (lf 6346382602065745772560) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 9298140893534214635566) (lf 1695823) (lf 1695823)) (node (lf 7449960523) (lf 945832894810177548) (lf 7449960523) (lf 7449960523)) (node (lf 3506477) (lf 9224281872839343685702) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 548875) (lf 3162419) (lf 9224471026222716846154) (lf 548875)) (node (lf 1071961176731410598) (lf 7379400270195359711248) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 61029271330887) (lf 9372080992216517935150) (lf 61029271330887) (lf 61029271330887)) (node (lf 137454927306954) (lf 9529622542) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 113811198828687) (lf 3162467) (lf 113811198828687) (lf 113811198828687)) (node (lf 30239992635415) (lf 9371657641756916432920) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135158293) (lf 2105377) (lf 64327135158293) (lf 64327135158293)) (node (lf 1675405039931916340) (lf 11945787412) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 120407194837147) (lf 900799095143686160) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107757) (lf 9371783744745506291740) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694811) (lf 88520753250326) (lf 67626072694811) (lf 67626072694811)) (node (lf 9298289549712696230074) (lf 9002749782979330211866) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12081004709) (lf 900815587818102830) (lf 12081004709) (lf 12081004709)) (node (lf 1736904) (lf 9150368779262130241576) (lf 1736904) (lf 1736904)) (node (lf 14967038111) (lf 17249026170) (lf 14967038111) (lf 14967038111)) (node (lf 3211529) (lf 8560199068592405823526) (lf 3211529) (lf 3211529)))) (node (node (node (lf 145140367032344) (lf 3375425) (lf 145140367032344) (lf 145140367032344)) (node (lf 11879702701) (lf 7527028265980833103888) (lf 11879702701) (lf 11879702701)) (node (lf 122609439694991) (lf 9372062982216054931510) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129856700463) (lf 91268994875406) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 936845490254913676) (lf 3375473) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819292311) (lf 9371765728147973521432) (lf 12819292311) (lf 12819292311)) (node (lf 12617996332616565440534) (lf 141296640294924) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17114800343) (lf 1098987168514752532) (lf 17114800343) (lf 17114800343))) (node (node (lf 85837127663781805736230924) (lf 837753097467224088) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341883) (lf 6715371534432717832222) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855819) (lf 11007172644) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975708) (lf 8781451904489196240922) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 7046766631) (lf 1135009369000796218) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 6715425585324827770924) (lf 7047028807) (lf 7047028807)) (node (lf 106390194915959185433296928) (lf 1157559258209747018) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227925) (lf 111063962566726) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9887797121270329483274) (lf 3244363) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 133603213615283) (lf 7527055287578597376016) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465169) (lf 9372026955618059157562) (lf 5436465169) (lf 5436465169)) (node (lf 1080995317913600174) (lf 7748524301755060109326) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1252047979033067543) (lf 3473785) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416622745) (lf 8043492070646436053020) (lf 12416622745) (lf 12416622745)) (node (lf 5973401685) (lf 1044923633766301710) (lf 5973401685) (lf 5973401685)) (node (lf 13872528070709319761976) (lf 6567779563046216957974) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 86441664369572614550798358) (lf 963856087936163868) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325151) (lf 6862999530218191224862) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 1157555957258895398) (lf 8389369941) (lf 8389369941)) (node (lf 140204578824383) (lf 115459727441956) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1044936279962468516) (lf 963886874261880867) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 99740291233317385855918146) (lf 9297996777246626889772) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 876611) (lf 909804095509004300) (lf 876611) (lf 876611)) (node (lf 3391773) (lf 134154512400466) (lf 3391773) (lf 3391773)))) (node (node (node (lf 43433863536651) (lf 3391829) (lf 43433863536651) (lf 43433863536651)) (node (lf 101716973740197) (lf 6198808653873847435288) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948497) (lf 9298239990318203011150) (lf 16174948497) (lf 16174948497)) (node (lf 16846332147) (lf 693636807732150292) (lf 16846332147) (lf 16846332147))) (node (node (lf 972878685320454294) (lf 3408255) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 138001260109979) (lf 7600842270470639566876) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564368537) (lf 2105364) (lf 14564368537) (lf 14564368537)) (node (lf 13946297033705294348346) (lf 8560181045397803286550) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1319071) (lf 783718698635870248) (lf 1319071) (lf 1319071)) (node (lf 1548449) (lf 8043681222930297585694) (lf 1548449) (lf 1548449)) (node (lf 6376087639) (lf 17248698450) (lf 6376087639) (lf 6376087639)) (node (lf 3219847) (lf 1071946878650515492) (lf 3219847) (lf 3219847))) (node (node (lf 103365704188044) (lf 6198790635077291409424) (lf 103365704188044) (lf 103365704188044)) (node (lf 59929625469003) (lf 8043618181331607306286) (lf 59929625469003) (lf 59929625469003)) (node (lf 136904835670185) (lf 9396125708) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326245) (lf 8781560004074392862770) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1630351) (lf 3326259) (lf 1126015363751706706) (lf 1630351)) (node (lf 1071961176664227982) (lf 8043483056850111528976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364644900102929465358) (lf 9371864822732938641460) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930637) (lf 1098956382188765198) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 26939175854093) (lf 3309923) (lf 26939175854093) (lf 26939175854093)) (node (lf 11437260579666835849238) (lf 6715371531134182948888) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14564368595) (lf 725157614727577612) (lf 14564368595) (lf 14564368595)) (node (lf 139104664576181) (lf 15570108436) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 119857371906203) (lf 1080943082922860560) (lf 119857371906203) (lf 119857371906203)) (node (lf 12685107357) (lf 9371864809538799108124) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961242) (lf 1157559254720086038) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084797) (lf 108861986488346) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1324083581899038754) (lf 963865983540641827) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 12027664488512367419458) (lf 8043618178033072422952) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 9371950412022486253726) (lf 1157559256599134258) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326217) (lf 945847188461338662) (lf 3326217) (lf 3326217)))) (node (node (node (lf 5033271307) (lf 3506497) (lf 5033271307) (lf 5033271307)) (node (lf 11879686313) (lf 6715389541134645952528) (lf 11879686313) (lf 11879686313)) (node (lf 131405532684431) (lf 8855355991966666555450) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503584176538449985582) (lf 115458251046926) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655849) (lf 9372080980121890029592) (lf 3825655849) (lf 3825655849)) (node (lf 14564384967) (lf 1157507577135939598) (lf 14564384967) (lf 14564384967)) (node (lf 16309215415) (lf 1098989367538040852) (lf 16309215415) (lf 16309215415))) (node (node (lf 8117414157133615939724) (lf 954846689523687448) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228243487) (lf 8043537107742221467678) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675210) (lf 1044925284308811812) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609204125884) (lf 9002902905366661087258) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 7046897705) (lf 1080973869248479267) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 7600869300864496861228) (lf 15638012103) (lf 15638012103)) (node (lf 2105567) (lf 1126027460996972648) (lf 2105567) (lf 2105567)) (node (lf 3162391) (lf 130855172161606) (lf 3162391) (lf 3162391)))) (node (node (node (lf 112711552868493) (lf 3391821) (lf 112711552868493) (lf 112711552868493)) (node (lf 133053390684339) (lf 7527091316375616405520) (lf 133053390684339) (lf 133053390684339)) (node (lf 7583965257) (lf 9150512912042392404040) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 9224263827654508593166) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118208171548823) (lf 3195259) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622809) (lf 9371657643955939688476) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 1071945231530573838) (lf 5973385289) (lf 5973385289)) (node (lf 16712114361) (lf 91269531746326) (lf 16712114361) (lf 16712114361))) (node (node (lf 122606218076311) (lf 1144000075715338268) (lf 122606218076311) (lf 122606218076311)) (node (lf 1056831) (lf 9371765731446508404766) (lf 1056831) (lf 1056831)) (node (lf 8389369885) (lf 11946696754) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099197104318) (lf 134151425392676) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 26941055082509) (lf 1135024762163740707) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385788735498) (lf 8855337969871575646252) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1982698) (lf 6051225687487578062860) (lf 1982698) (lf 1982698)) (node (lf 3522845) (lf 134155988795496) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9961593105863934074890) (lf 3424599) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 134702591025317) (lf 6862891440528599253016) (lf 134702591025317) (lf 134702591025317)) (node (lf 1522263958689046594) (lf 9372026969911710318676) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1990867) (lf 738675003700232212) (lf 1990867) (lf 1990867))) (node (node (lf 32437673631771) (lf 3539327) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261210) (lf 6863008536317934354460) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1794139) (lf 115459526115348) (lf 1794139) (lf 1794139)) (node (lf 140204713140443) (lf 8781596017478249103382) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 303139) (lf 783720897659125804) (lf 303139) (lf 303139)) (node (lf 2105529) (lf 8043735266125826129950) (lf 2105529) (lf 2105529)) (node (lf 6376054863) (lf 884769) (lf 6376054863) (lf 6376054863)) (node (lf 3285391) (lf 97867675353126) (lf 3285391) (lf 3285391))) (node (node (lf 34637770711055) (lf 7600743184681767469072) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432139) (lf 8855337970971087274030) (lf 14027432139) (lf 14027432139)) (node (lf 136355079848104) (lf 7453376395475658784780) (lf 136355079848104) (lf 136355079848104)) (node (lf 3260711) (lf 1044932977333436466) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 108862792450190) (lf 3408183) (lf 1126030756914511980) (lf 108862792450190)) (node (lf 3288719377) (lf 6346391609265000529936) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 9372080995515052818484) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788193594314408012) (lf 6051225688587089690638) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 82209907429036952849072140) (lf 3309929) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639143) (lf 6641602569237720039448) (lf 12416639143) (lf 12416639143)) (node (lf 16443449557) (lf 725164211797442572) (lf 16443449557) (lf 16443449557)) (node (lf 139104664330421) (lf 16778215444) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1286173) (lf 1143993478645571600) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 8855419025868775440412) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439131) (lf 10335035418) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329235005) (lf 10335649818) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11745435815) (lf 1135002771931029550) (lf 11745435815) (lf 11745435815)) (node (lf 118211393167559) (lf 9150512894450206359592) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056863) (lf 1157552660871446598) (lf 1056863) (lf 1056863)) (node (lf 3244303) (lf 108863597101106) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155085) (lf 3211591) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 7600833256674315042832) (lf 16174686377) (lf 16174686377)) (node (lf 8781587041621250719886) (lf 8043735281518988918842) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140203907735759) (lf 134149948997646) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1243039680132513813) (lf 3195253) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8120639541) (lf 6641539521041959993372) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631447) (lf 9530515470) (lf 122609976631447) (lf 122609976631447)) (node (lf 136355683942582) (lf 134148204101652) (lf 136355683942582) (lf 136355683942582))) (node (node (lf 34636696870935) (lf 1134990677302861848) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819325103) (lf 6641602572536254922782) (lf 12819325103) (lf 12819325103)) (node (lf 9224362949183415074970) (lf 11140382753) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093889002893577404510) (lf 1071941381092376602) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 128104447402149) (lf 1135019264605519907) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 8855247897879028072492) (lf 1663051) (lf 1663051)) (node (lf 2105565) (lf 137449758998636) (lf 2105565) (lf 2105565)) (node (lf 3326231) (lf 127556905664586) (lf 3326231) (lf 3326231)))) (node (node (node (lf 112161729937549) (lf 3457359) (lf 112161729937549) (lf 112161729937549)) (node (lf 64324987412517) (lf 7600977371862391160848) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448521) (lf 8855365009061525962828) (lf 14027448521) (lf 14027448521)) (node (lf 132507192074449) (lf 9224281842053018107918) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 963870386419859607) (lf 3309947) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 67624193450011) (lf 6641602571436743295004) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973286937) (lf 88521021014036) (lf 5973286937) (lf 5973286937)) (node (lf 9445854496202495295672) (lf 115458787917846) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8191210140627843104918) (lf 927828389891694622) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96718788214909369626001440) (lf 7822257243650597011486) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853149) (lf 13288874054) (lf 14832853149) (lf 14832853149)) (node (lf 1056889) (lf 7453376408669798318116) (lf 1056889) (lf 1056889))) (node (node (lf 11068532865974057410572) (lf 1144034160575987779) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 129207314800843) (lf 8043708252224643252268) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129453998121) (lf 7748371178268217606156) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473695) (lf 16778215532) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11745239183) (lf 3318163) (lf 11745239183) (lf 11745239183)) (node (lf 1098981675520925874) (lf 8043483061248158040088) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 133605361361107) (lf 9372026973210245202010) (lf 133605361361107) (lf 133605361361107)) (node (lf 16309182643) (lf 1044919782924828692) (lf 16309182643) (lf 16309182643))) (node (node (lf 50031738724379) (lf 756683904920084496) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124085) (lf 7527109337371195686940) (lf 4094124085) (lf 4094124085)) (node (lf 52232909905995) (lf 1157516373765963798) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204578791611) (lf 9224470997635414523926) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 29140078370853) (lf 918828887084204067) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445588753034933305504) (lf 9298140884738121613342) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6375989279) (lf 15973228654) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 127554489745446) (lf 3350935) (lf 3350935))) (node (node (lf 91277957943850287122137102) (lf 9371630615761105649680) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432077) (lf 8043708253324154880046) (lf 14027432077) (lf 14027432077)) (node (lf 8255283307) (lf 8781541968785162420236) (lf 8255283307) (lf 8255283307)) (node (lf 3375405) (lf 7748542346939895201862) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 4899282969) (lf 3391803) (lf 4899282969) (lf 4899282969)) (node (lf 7583703085) (lf 7600770206279531741200) (lf 7583703085) (lf 7583703085)) (node (lf 122609439695047) (lf 9371864823832450269238) (lf 122609439695047) (lf 122609439695047)) (node (lf 1957999) (lf 90169483231246) (lf 1957999) (lf 1957999))) (node (node (lf 792721505079378060) (lf 3211631) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12819292339) (lf 7379481339386699038744) (lf 12819292339) (lf 12819292339)) (node (lf 47834326425623) (lf 17248124940) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135041812513849524) (lf 909835981346619412) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 51129237069837) (lf 774702701744513048) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564735) (lf 9372026939125384740892) (lf 1564735) (lf 1564735)) (node (lf 138003676356819) (lf 891797397272313882) (lf 138003676356819) (lf 138003676356819)) (node (lf 114852675792886373586534460) (lf 7305712378589747757082) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1384489) (lf 927843783054745658) (lf 1384489) (lf 1384489)) (node (lf 117661570236615) (lf 6641611587432091074604) (lf 117661570236615) (lf 117661570236615)) (node (lf 1056861) (lf 1157540566511796298) (lf 1056861) (lf 1056861)) (node (lf 3490065) (lf 11946262578) (lf 3490065) (lf 3490065)))) (node (node (node (lf 42333143965709) (lf 3342663) (lf 42333143965709) (lf 42333143965709)) (node (lf 1378131176279400482) (lf 9150359758868735950864) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1712209) (lf 9150566947541339553850) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 801718806245687310) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47832447000599) (lf 3375481) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639145) (lf 7526983236581629083676) (lf 12416639145) (lf 12416639145)) (node (lf 14967038151) (lf 1157533965415399438) (lf 14967038151) (lf 14967038151)) (node (lf 66528306077785) (lf 8559982887014198624278) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 52231030431771) (lf 774704902311346204) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819292319) (lf 8043555122140730982430) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 891803996489564198) (lf 6241869901) (lf 6241869901)) (node (lf 14093889002892771967038) (lf 8781397866791225835556) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 128105521160357) (lf 1080977167783411779) (lf 128105521160357) (lf 128105521160357)) (node (lf 58829979639883) (lf 9371765739143089799212) (lf 58829979639883) (lf 58829979639883)) (node (lf 1777825) (lf 78074720927756) (lf 1777825) (lf 1777825)) (node (lf 3522841) (lf 137452510462026) (lf 3522841) (lf 3522841)))) (node (node (node (lf 43431850270731) (lf 3227987) (lf 43431850270731) (lf 43431850270731)) (node (lf 64325524299797) (lf 8043708236831480463376) (lf 64325524299797) (lf 64325524299797)) (node (lf 16174948557) (lf 9372062994310682837068) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011731607728) (lf 9002956941965119864846) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 3825410069) (lf 3506557) (lf 3825410069) (lf 3825410069)) (node (lf 103916399648923) (lf 9297933718055750565916) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711885015) (lf 141298384551956) (lf 16711885015) (lf 16711885015)) (node (lf 68727731871803) (lf 134150485868566) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270367) (lf 1080950779504255006) (lf 270367) (lf 270367)) (node (lf 1564833) (lf 9150422816960100646942) (lf 1564833) (lf 1564833)) (node (lf 16980353229) (lf 13557047370) (lf 16980353229) (lf 16980353229)) (node (lf 2105593) (lf 9224281854147646013476) (lf 2105593) (lf 2105593))) (node (node (lf 846773498580074636) (lf 1135043453861691427) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 128657491853515) (lf 9298140892434703007788) (lf 128657491853515) (lf 128657491853515)) (node (lf 1621361843598065704) (lf 108861046964236) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3195173) (lf 7453376416366379712562) (lf 3195173) (lf 3195173)))) (node (node (node (lf 113811198713999) (lf 3473761) (lf 113811198713999) (lf 113811198713999)) (node (lf 1499191) (lf 6862900447727854010392) (lf 1499191) (lf 1499191)) (node (lf 133055538430163) (lf 9372063014101892137072) (lf 133055538430163) (lf 133055538430163)) (node (lf 66528305913909) (lf 909817289648668692) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50031738707979) (lf 783705504496336912) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094074925) (lf 8043618171436002656284) (lf 4094074925) (lf 4094074925)) (node (lf 52232909840411) (lf 1157522970835828758) (lf 52232909840411) (lf 52232909840411)) (node (lf 9372081034555501134042) (lf 7453223280784909303834) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 99517413531813) (lf 1080958476085649452) (lf 99517413531813) (lf 99517413531813)) (node (lf 14295867593) (lf 6641602578033813061672) (lf 14295867593) (lf 14295867593)) (node (lf 17114587355) (lf 17248977012) (lf 17114587355) (lf 17114587355)) (node (lf 3514795) (lf 137450094542886) (lf 3514795) (lf 3514795))) (node (node (lf 131404458746023) (lf 6420169578360718196752) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523106831) (lf 9150666020136072118318) (lf 44535523106831) (lf 44535523106831)) (node (lf 8255266891) (lf 8781596011980690964492) (lf 8255266891) (lf 8255266891)) (node (lf 3359023) (lf 945864780647383110) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 141841429446666) (lf 3195187) (lf 1044950569519480914) (lf 141841429446666)) (node (lf 1071953480082833550) (lf 7526974222785304559632) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 52232104501263) (lf 9371765743541136310324) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727060930667) (lf 801718802353127438) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 927837191354318991) (lf 3195235) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 34638307581975) (lf 6346436649659320827928) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544200349672429731860) (lf 1319041) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1675407238955171892) (lf 13288128532) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 120409073885339) (lf 927820693310300176) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107741) (lf 8043681221830785957916) (lf 8389107741) (lf 8389107741)) (node (lf 67626072629275) (lf 141297311383574) (lf 67626072629275) (lf 67626072629275)) (node (lf 9372076526007534436538) (lf 9224110711864247484442) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1368103) (lf 918829986596020270) (lf 1368103) (lf 1368103)) (node (lf 1736908) (lf 7822230227550390878248) (lf 1736908) (lf 1736908)) (node (lf 17114587343) (lf 891810593559330866) (lf 17114587343) (lf 17114587343)) (node (lf 3227913) (lf 909818391442309158) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188989886728962064) (lf 3408193) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 11879702697) (lf 8043537100045640073232) (lf 11879702697) (lf 11879702697)) (node (lf 131405532717199) (lf 9372080996614564446262) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438094895) (lf 97866064740366) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 29139004497941) (lf 3408241) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282290327) (lf 8043618169236979400728) (lf 12282290327) (lf 12282290327)) (node (lf 119311441748167) (lf 1071945231396356108) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114800311) (lf 1126008766681628692) (lf 17114800311) (lf 17114800311))) (node (node (lf 121506572230797) (lf 900803493189935128) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228309039) (lf 6862945487022662680606) (lf 4228309039) (lf 4228309039)) (node (lf 120410684874907) (lf 11006910500) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975676) (lf 9002812833374113513498) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3288670245) (lf 1144016568389754938) (lf 3288670245) (lf 3288670245)) (node (lf 12101532535098593321030) (lf 6862999537914772619308) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1827037) (lf 1157552661676752978) (lf 1827037) (lf 1827037)) (node (lf 3277077) (lf 115462009143366) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9887797121271134814221) (lf 3260747) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 102266796671155) (lf 7600842263873569800208) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436448841) (lf 9298276008120105762874) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788145326) (lf 891790798793261070) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1252047979033116695) (lf 3506553) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16711622837) (lf 8855148809891132719132) (lf 16711622837) (lf 16711622837)) (node (lf 5973401673) (lf 1157552657113350158) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955257345633878072) (lf 7453223278585886048278) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 86441664369572614550798350) (lf 981870486714081308) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516153) (lf 8043591150937750011934) (lf 516153) (lf 516153)) (node (lf 6241820701) (lf 1157559255793827878) (lf 6241820701) (lf 6241820701)) (node (lf 17114718431) (lf 127554355527716) (lf 17114718431) (lf 17114718431))) (node (node (lf 1044936280432255142) (lf 1135023662652096579) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 99739700883462732043010058) (lf 9371783753541599313964) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 876579) (lf 945832893064839180) (lf 876579) (lf 876579)) (node (lf 3440925) (lf 137453047332946) (lf 3440925) (lf 3440925)))) (node (node (node (lf 43433863667727) (lf 3424597) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025331) (lf 6346382606463792283672) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 9372026966613175435342) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 10066509844) (lf 16443662547) (lf 16443662547))) (node (node (lf 972878685320454294) (lf 3441023) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 855787295844221082) (lf 8043564128240474112028) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711885001) (lf 108862456250388) (lf 16711885001) (lf 16711885001)) (node (lf 13946306040904549089338) (lf 7748542320551616135190) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1319069) (lf 1080956277062172707) (lf 1319069) (lf 1319069)) (node (lf 2105533) (lf 8043699237328807100446) (lf 2105533) (lf 2105533)) (node (lf 6376087631) (lf 15570108449) (lf 6376087631) (lf 6376087631)) (node (lf 3227907) (lf 1125990074984267812) (lf 3227907) (lf 3227907))) (node (node (lf 846773498580074636) (lf 6346364587667236257808) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 59928551710733) (lf 9297996778346138517550) (lf 59928551710733) (lf 59928551710733)) (node (lf 136355549880520) (lf 130851279847436) (lf 136355549880520) (lf 136355549880520)) (node (lf 3162407) (lf 9002920932959310135346) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1368215) (lf 3391797) (lf 9224444009022999085138) (lf 1368215)) (node (lf 1450033) (lf 9150287701274697891856) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 8855364995867386429492) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930605) (lf 82472901722126) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3288473613) (lf 3342691) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 7895963151853741735960) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832804051) (lf 76974471151628) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028053) (lf 884756) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 981886983952629915) (lf 1116971880478695440) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091067) (lf 8043708243428550230044) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357895706) (lf 1125988427595989014) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732019293) (lf 111061009776666) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1324087979945549858) (lf 963865983540813870) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1468216364308684866) (lf 7600959370658021179432) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 778333) (lf 909835987185123398) (lf 778333) (lf 778333)) (node (lf 3195149) (lf 8781596026274342125606) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1812062219) (lf 3522881) (lf 1812062219) (lf 1812062219)) (node (lf 11879686289) (lf 6862963493724590800912) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491791) (lf 9371864826031473524794) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203907735787) (lf 127552879132686) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1243022086335823893) (lf 3506545) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 3825655833) (lf 6198817663272125448220) (lf 3825655833) (lf 3825655833)) (node (lf 14564384919) (lf 725164211931660302) (lf 14564384919) (lf 14564384919)) (node (lf 17114521783) (lf 1126015363751493652) (lf 17114521783) (lf 17114521783))) (node (node (lf 990895282853224588) (lf 963853888912646168) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341871) (lf 8855193846986918133790) (lf 8523341871) (lf 8523341871)) (node (lf 8191345281055680184474) (lf 141298250907684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2089087) (lf 9002956948562189631514) (lf 2089087) (lf 2089087))) (node (node (lf 89464347826477860678582308) (lf 1135017065582231619) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15638077641) (lf 7822230229749414133804) (lf 15638077641) (lf 15638077641)) (node (lf 1826977) (lf 130852689133676) (lf 1826977) (lf 1826977)) (node (lf 3211543) (lf 134153707094086) (lf 3211543) (lf 3211543)))) (node (node (node (lf 112711552966797) (lf 3457357) (lf 112711552966797) (lf 112711552966797)) (node (lf 133053390700723) (lf 9371765723749927010320) (lf 133053390700723) (lf 133053390700723)) (node (lf 5436416017) (lf 9298239987019668127816) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279995991998988336) (lf 7748542316153569624078) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12282224791) (lf 3219847) (lf 12282224791) (lf 12282224791)) (node (lf 1531963) (lf 6641584557038233780252) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 1157555955648282638) (lf 8120901717) (lf 8120901717)) (node (lf 16712016089) (lf 97866601611286) (lf 16712016089) (lf 16712016089))) (node (node (lf 122606218076303) (lf 783713199668355102) (lf 122606218076303) (lf 122606218076303)) (node (lf 499761) (lf 7379535385880762466334) (lf 499761) (lf 499761)) (node (lf 14832853205) (lf 11946434610) (lf 14832853205) (lf 14832853205)) (node (lf 2105473) (lf 137449960325156) (lf 2105473) (lf 2105473))) (node (node (lf 33538124849165) (lf 1144031961552699459) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410416455883) (lf 9150485875051465343020) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908841) (lf 84671790792716) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 137454523727976) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9961593105864873607183) (lf 3359067) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 134702859460773) (lf 7379400274593406222360) (lf 134702859460773) (lf 134702859460773)) (node (lf 1522266157712302146) (lf 9372026971011221946454) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1990835) (lf 10334978068) (lf 1990835) (lf 1990835))) (node (node (lf 50029859676187) (lf 684626310546522128) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126003273486450842) (lf 8043600157037493141532) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 67626206978131) (lf 141302814277652) (lf 67626206978131) (lf 67626206978131)) (node (lf 139105067163867) (lf 9224317875248083648534) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 319523) (lf 810742495423397932) (lf 319523) (lf 319523)) (node (lf 1450145) (lf 8043744273325080887326) (lf 1450145) (lf 1450145)) (node (lf 8523604055) (lf 1319020) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 108862791794726) (lf 3293443) (lf 3293443))) (node (node (lf 61026049777679) (lf 8043465042451602014224) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 9150485876150976970798) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664621220008) (lf 7748524300655548481548) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3309863) (lf 9003056040948131495986) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 2751668241) (lf 3506487) (lf 1126034055449444460) (lf 2751668241)) (node (lf 7583703087) (lf 6862900443329807499280) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967751) (lf 8043618185729653817398) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314407980) (lf 84671925010446) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 97316511015053) (lf 3342697) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639127) (lf 7527046284777389129752) (lf 12416639127) (lf 12416639127)) (node (lf 16443482325) (lf 1157509776025010188) (lf 16443482325) (lf 16443482325)) (node (lf 1135043461982863572) (lf 909824986230177812) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 15944730714125) (lf 702645109250031640) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 9150566931048665137180) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139083) (lf 10805788698) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419772) (lf 130852219371546) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282306727) (lf 1144009971319988270) (lf 12282306727) (lf 12282306727)) (node (lf 13893181639) (lf 9298239969427482083368) (lf 13893181639) (lf 13893181639)) (node (lf 778273) (lf 1071965573770756166) (lf 778273) (lf 778273)) (node (lf 3408145) (lf 111062620389426) (lf 3408145) (lf 3408145)))) (node (node (node (lf 15944059559947) (lf 3227975) (lf 15944059559947) (lf 15944059559947)) (node (lf 16174686353) (lf 7895981161854204739600) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125297806) (lf 8043744288718243676218) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735727) (lf 137448483930126) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1237015) (lf 3277173) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 6715326497336932417564) (lf 3825541145) (lf 3825541145)) (node (lf 14430134471) (lf 17248141326) (lf 14430134471) (lf 14430134471)) (node (lf 139654621479094) (lf 6051225692985136201750) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 52228882915351) (lf 1134990677303123992) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325087) (lf 6862963501421172195358) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956382669815962) (lf 11141390374) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093889002893577404478) (lf 91270471270436) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 128104984289447) (lf 1135019264605519939) (lf 128104984289447) (lf 128104984289447)) (node (lf 50033081294923) (lf 9150395803058917769260) (lf 50033081294923) (lf 50033081294923)) (node (lf 1810593) (lf 1126030759531855982) (lf 1810593) (lf 1810593)) (node (lf 3408153) (lf 13556875338) (lf 3408153) (lf 3408153)))) (node (node (node (lf 112161730035853) (lf 3539279) (lf 112161730035853) (lf 112161730035853)) (node (lf 64324987412501) (lf 7896125277042280857616) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948559) (lf 9298086866831360507980) (lf 16174948559) (lf 16174948559)) (node (lf 132507192074417) (lf 8560235084195285319694) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1253401) (lf 3391869) (lf 1253401) (lf 1253401)) (node (lf 67623924949019) (lf 6862963500321660567580) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901657) (lf 84671052595220) (lf 8120901657) (lf 8120901657)) (node (lf 2056315) (lf 127553416003606) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104910) (lf 963857187447529502) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564861) (lf 7896044219945569435678) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 17248600134) (lf 14832804045) (lf 14832804045)) (node (lf 1056881) (lf 7748524313849688014884) (lf 1056881) (lf 1056881))) (node (node (lf 90673421238059478307602444) (lf 1135039055815114787) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1053962173398221003) (lf 8855364991469339918380) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66527500509225) (lf 9224110704167666089996) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490079) (lf 134156391448686) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13892722831) (lf 3375457) (lf 13892722831) (lf 13892722831)) (node (lf 1098979476296319140) (lf 6198817661073102192664) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1089990970954121427) (lf 9298276025712291807322) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 2007157) (lf 84669643309076) (lf 2007157) (lf 2007157))) (node (node (lf 32437673615371) (lf 756683906732064784) (lf 32437673615371) (lf 32437673615371)) (node (lf 4094124077) (lf 7600896313666168111132) (lf 4094124077) (lf 4094124077)) (node (lf 67626341195859) (lf 10066599958) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204578660539) (lf 90170288537626) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1315075283132653602) (lf 918828887084392492) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 581699) (lf 9371927861033094037534) (lf 581699) (lf 581699)) (node (lf 8523603999) (lf 17248927854) (lf 8523603999) (lf 8523603999)) (node (lf 3416479) (lf 11140956198) (lf 3416479) (lf 3416479))) (node (node (lf 97318524477583) (lf 5829873768000938803216) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738445) (lf 9150512897748741242926) (lf 14832738445) (lf 14832738445)) (node (lf 7315742795) (lf 7748542315054057996300) (lf 7315742795) (lf 7315742795)) (node (lf 3391789) (lf 909835983628353606) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 145138219417616) (lf 3473723) (lf 145138219417616) (lf 145138219417616)) (node (lf 3288670225) (lf 8043492064049366286352) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717255) (lf 9371900852629469298742) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826572574827) (lf 6567779558648170446862) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 936836693155233932) (lf 3244399) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12282388647) (lf 7600842268271616311320) (lf 12282388647) (lf 12282388647)) (node (lf 12617996333166656897094) (lf 891801246301208588) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1135043461982617780) (lf 945864778902454292) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 85835946946058649289785356) (lf 783709901133471768) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4228341815) (lf 9372080982320913285148) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066907) (lf 1157562553523453978) (lf 122610245066907) (lf 122610245066907)) (node (lf 139105067245757) (lf 7748434236359582302234) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 2751782949) (lf 963872580610580538) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 7600842279266732589100) (lf 1646665) (lf 1646665)) (node (lf 1056857) (lf 1157552661139882058) (lf 1056857) (lf 1056857)) (node (lf 3522833) (lf 130853829984306) (lf 3522833) (lf 3522833)))) (node (node (node (lf 42334217707533) (lf 3424585) (lf 42334217707533) (lf 42334217707533)) (node (lf 1378133375302656034) (lf 9297933711458680799248) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 5436465229) (lf 9298140900131284402234) (lf 5436465229) (lf 5436465229)) (node (lf 140203773255855) (lf 8781451897892126474254) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 47832447049751) (lf 3408249) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639129) (lf 7600770212876601507868) (lf 12416639129) (lf 12416639129)) (node (lf 14430036119) (lf 909815644944941070) (lf 14430036119) (lf 14430036119)) (node (lf 66528306077753) (lf 693636813235109910) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 34636696838159) (lf 783712101566103580) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325175) (lf 6862972508620426952734) (lf 17114325175) (lf 17114325175)) (node (lf 8389369947) (lf 1157540564095877158) (lf 8389369947) (lf 8389369947)) (node (lf 17114816751) (lf 97867541135396) (lf 17114816751) (lf 17114816751))) (node (node (lf 828759099802173604) (lf 1135020364117164067) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 50033081278475) (lf 7379535393577343860780) (lf 50033081278475) (lf 50033081278475)) (node (lf 2105553) (lf 7305550241306580729868) (lf 2105553) (lf 2105553)) (node (lf 3244315) (lf 127557442535506) (lf 3244315) (lf 3244315)))) (node (node (node (lf 25840603766799) (lf 3277139) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 9372026932528314974224) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432081) (lf 9372081008709192351820) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464106941382832) (lf 9224317870850037137422) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84628054252200188107210772) (lf 3539325) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001394393267) (lf 9371720694350722990108) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384921) (lf 270356) (lf 14564384921) (lf 14564384921)) (node (lf 69827243499579) (lf 137449020801046) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270365) (lf 1116979577060089886) (lf 270365) (lf 270365)) (node (lf 2105535) (lf 9297996769550045495326) (lf 2105535) (lf 2105535)) (node (lf 14832738461) (lf 17248632906) (lf 14832738461) (lf 14832738461)) (node (lf 2105585) (lf 945846088949710884) (lf 2105585) (lf 2105585))) (node (node (lf 103365905588388) (lf 1144052852273938467) (lf 103365905588388) (lf 103365905588388)) (node (lf 128657491869899) (lf 9372026947921477763116) (lf 128657491869899) (lf 128657491869899)) (node (lf 136905372803273) (lf 111060070252556) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227941) (lf 8781541989675883348018) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11745353871) (lf 3490145) (lf 11745353871) (lf 11745353871)) (node (lf 31339772796951) (lf 7600770210677578252312) (lf 31339772796951) (lf 31339772796951)) (node (lf 133055538446547) (lf 9372081028500401651824) (lf 133055538446547) (lf 133055538446547)) (node (lf 68727329169461) (lf 11140382740) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10404369013426366930954) (lf 819734300642795536) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094074909) (lf 8855274910680699322396) (lf 4094074909) (lf 4094074909)) (node (lf 67626341195803) (lf 1157533965952270358) (lf 67626341195803) (lf 67626341195803)) (node (lf 9372081034555501134010) (lf 7748371185964799000602) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 98967590600869) (lf 1135001672419213347) (lf 98967590600869) (lf 98967590600869)) (node (lf 14228750536) (lf 7379481348182792060968) (lf 14228750536) (lf 14228750536)) (node (lf 14967070879) (lf 16778215457) (lf 14967070879) (lf 14967070879)) (node (lf 3547567) (lf 7453286337776762372134) (lf 3547567) (lf 3547567))) (node (node (lf 131403384938639) (lf 6641530507245635469328) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556295) (lf 9298239972726016966702) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846282987) (lf 9002956940865608237068) (lf 16846282987) (lf 16846282987)) (node (lf 3457327) (lf 8781695123058330501190) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 1237135) (lf 3277107) (lf 9003056058540317540434) (lf 1237135)) (node (lf 1071961176731410574) (lf 7600761199080276983824) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 61028197523471) (lf 8043618184630142189620) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722712141) (lf 909805195020632078) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1187857) (lf 3228003) (lf 1187857) (lf 1187857)) (node (lf 11437260579666835947558) (lf 6420223625954293252120) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 102762974726248130400632852) (lf 17247862817) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641320629) (lf 13556596756) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 120409073901723) (lf 963849490866135056) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107381) (lf 7600977378459460927516) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357961290) (lf 1071945232067444758) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072701) (lf 91269800181786) (lf 2072701) (lf 2072701))) (node (node (lf 30239724216359) (lf 927837185984806947) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 7896026211044618059816) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 1157540564901183538) (lf 14966972575) (lf 14966972575)) (node (lf 3260681) (lf 8781559997477323096102) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1006739467) (lf 3440961) (lf 1006739467) (lf 1006739467)) (node (lf 11879702673) (lf 6420241635954756255760) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491847) (lf 8043681238323460374586) (lf 131406606491847) (lf 131406606491847)) (node (lf 13503584177088541573198) (lf 108861181181966) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 46731190542357) (lf 3441009) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 9371864807339775852568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384979) (lf 88520215658510) (lf 14564384979) (lf 14564384979)) (node (lf 16711868599) (lf 945866977925742612) (lf 16711868599) (lf 16711868599))) (node (node (lf 990879889489084556) (lf 927825091356811288) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228309023) (lf 7379454321087469649950) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855771) (lf 17248321572) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445872513900345000124) (lf 7748524308352129875994) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7046766629) (lf 918844280247222307) (lf 7046766629) (lf 7046766629)) (node (lf 14027399367) (lf 7379508371979579588652) (lf 14027399367) (lf 14027399367)) (node (lf 1827033) (lf 141302814310504) (lf 1827033) (lf 1827033)) (node (lf 3293461) (lf 127556637229126) (lf 3293461) (lf 3293461)))) (node (node (node (lf 95118293082253) (lf 3293515) (lf 95118293082253) (lf 95118293082253)) (node (lf 1089973376620331187) (lf 7822203192758487072784) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 7583965261) (lf 9372062984415078187066) (lf 7583965261) (lf 7583965261)) (node (lf 1144045712696787118) (lf 8781541969884674048014) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10671562903) (lf 3539321) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 9150296715071022415900) (lf 12416524441) (lf 12416524441)) (node (lf 8120901719) (lf 88520216379406) (lf 8120901719) (lf 8120901719)) (node (lf 16712114409) (lf 8781388851895389683734) (lf 16712114409) (lf 16712114409))) (node (node (lf 86441664369572614550765582) (lf 1134992876326117404) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 516145) (lf 6863008537417445982238) (lf 516145) (lf 516145)) (node (lf 8389369933) (lf 1125991177113255974) (lf 8389369933) (lf 8389369933)) (node (lf 17114718399) (lf 11006738468) (lf 17114718399) (lf 17114718399))) (node (node (lf 1044936280432255140) (lf 1144030862041055299) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 99740291179273090748661770) (lf 7896107278036934131756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 194620672196642) (lf 1125976880844013580) (lf 194620672196642) (lf 194620672196642)) (node (lf 3473693) (lf 15570141288) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9961448981879765196810) (lf 3539285) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 103915996995749) (lf 6420169582758764707864) (lf 103915996995749) (lf 103915996995749)) (node (lf 50033618231379) (lf 9372062995410194464846) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 82470620020756) (lf 16443662515) (lf 16443662515))) (node (node (lf 118759605141657) (lf 3473791) (lf 118759605141657) (lf 118759605141657)) (node (lf 1126004373065261234) (lf 6862999529118679597084) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564270233) (lf 141300532297748) (lf 14564270233) (lf 14564270233)) (node (lf 140204713140467) (lf 8781559988681230073878) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1319065) (lf 1080956277062393896) (lf 1319065) (lf 1319065)) (node (lf 1515697) (lf 9371864810638310735902) (lf 1515697) (lf 1515697)) (node (lf 8523604059) (lf 15570575464) (lf 8523604059) (lf 8523604059)) (node (lf 3252619) (lf 9003083054849314373668) (lf 3252619) (lf 3252619))) (node (node (lf 1433647) (lf 6420151563962208682000) (lf 1433647) (lf 1433647)) (node (lf 12249052440094493458444) (lf 9371783754641110941742) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136355549880488) (lf 134149814779916) (lf 136355549880488) (lf 136355549880488)) (node (lf 3211559) (lf 945853785531105330) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1630359) (lf 3424565) (lf 9224471030620763357266) (lf 1630359)) (node (lf 3288719405) (lf 9371648630159615164432) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300615) (lf 9298239976024551850036) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722466349) (lf 7453160223793056235534) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5435957261) (lf 3178857) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957911) (lf 9297915701458217795608) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206611) (lf 141296639574028) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028021) (lf 15972810772) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 119859250954395) (lf 1134986279256350736) (lf 119859250954395) (lf 119859250954395)) (node (lf 12685058221) (lf 8043735265026314502172) (lf 12685058221) (lf 12685058221)) (node (lf 121510733439179) (lf 738678859909857306) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732019261) (lf 115459056353306) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1324087980348203042) (lf 1080959575597105187) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1468220762355195970) (lf 9371864816135868874792) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 778329) (lf 1157536168196784198) (lf 778329) (lf 778329)) (node (lf 3244301) (lf 9224317884044176670758) (lf 3244301) (lf 3244301)))) (node (node (node (lf 5033287691) (lf 3547567) (lf 5033287691) (lf 5033287691)) (node (lf 16174686381) (lf 7379472327789397770256) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125297862) (lf 8043708259921224646714) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090831) (lf 9530343438) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1243039678521868309) (lf 3539313) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8120639543) (lf 6346391615862070296604) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631495) (lf 9529729038) (lf 122609976631495) (lf 122609976631495)) (node (lf 139654621708502) (lf 1071984262045827092) (lf 139654621708502) (lf 139654621708502))) (node (node (lf 1302559) (lf 1080947480969109528) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 9371702681051725103134) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675162) (lf 1125990077601628196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69827243663455) (lf 9003056027753991962650) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 97318121824421) (lf 1080976068271767587) (lf 97318121824421) (lf 97318121824421)) (node (lf 15638143177) (lf 7896017206044386557996) (lf 15638143177) (lf 15638143177)) (node (lf 1810649) (lf 141303216980076) (lf 1810649) (lf 1810649)) (node (lf 3277079) (lf 137452242026566) (lf 3277079) (lf 3277079)))) (node (node (node (lf 94568470151309) (lf 3490125) (lf 94568470151309) (lf 94568470151309)) (node (lf 1482805) (lf 8043618164838932889616) (lf 1482805) (lf 1482805)) (node (lf 7583965201) (lf 9372026963314640552008) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991730552880) (lf 8560199055398266290190) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 118209782210711) (lf 3244411) (lf 118209782210711) (lf 118209782210711)) (node (lf 67624059232283) (lf 6862945485923151052828) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385241) (lf 1098966829294845966) (lf 5973385241) (lf 5973385241)) (node (lf 16712016057) (lf 108861718052886) (lf 16712016057) (lf 16712016057))) (node (node (lf 7010483411371519295630) (lf 783713201077731358) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 466993) (lf 7527109338470707314718) (lf 466993) (lf 466993)) (node (lf 14832853197) (lf 17248436274) (lf 14832853197) (lf 14832853197)) (node (lf 1056895) (lf 8560090981101837107236) (lf 1056895) (lf 1056895))) (node (node (lf 59926403915789) (lf 1080983764853276707) (lf 59926403915789) (lf 59926403915789)) (node (lf 129206509478091) (lf 7600977387255553949740) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642313) (lf 90169349013516) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408159) (lf 15972810860) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9961593105864873598986) (lf 3391835) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 846777897163571364) (lf 7526974227183351070744) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1522266157846519874) (lf 9372081014206750490710) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 16846315731) (lf 801725399422943252) (lf 16846315731) (lf 16846315731))) (node (node (lf 32437539397643) (lf 684626312694005776) (lf 32437539397643) (lf 32437539397643)) (node (lf 1126004372998078618) (lf 9371765730346996776988) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51133398212635) (lf 17247862804) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067032763) (lf 8781695096670051434518) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 417827) (lf 837764093187670060) (lf 417827) (lf 417827)) (node (lf 2105521) (lf 8855419026968287068190) (lf 2105521) (lf 2105521)) (node (lf 6376054815) (lf 2105452) (lf 6376054815) (lf 6376054815)) (node (lf 3318163) (lf 111061815083046) (lf 3318163) (lf 3318163))) (node (node (lf 11142112670088899641358) (lf 8855121781696298680336) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14832738507) (lf 9298077843139431333934) (lf 14832738507) (lf 14832738507)) (node (lf 1925227) (lf 8560181039900245147660) (lf 1925227) (lf 1925227)) (node (lf 3326247) (lf 1098976173398786098) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 4899151889) (lf 3522871) (lf 9224471046013926146158) (lf 4899151889)) (node (lf 3288703017) (lf 7379409277394614468624) (lf 3288703017) (lf 3288703017)) (node (lf 114912858267791) (lf 9297996782744185028662) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429734148749316948012) (lf 7305604285601620901902) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 114908697059469) (lf 3178861) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015642841255) (lf 7822194189957278826520) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098999269854716114) (lf 9395511308) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135043461982863540) (lf 1044932977064558612) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 33537051025429) (lf 711652306357305368) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091053) (lf 9298140883638609985564) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139035) (lf 17248239642) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658288700) (lf 134150754304026) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282355879) (lf 900822184887869498) (lf 12282355879) (lf 12282355879)) (node (lf 14430052551) (lf 9372026945722454507560) (lf 14430052551) (lf 14430052551)) (node (lf 761945) (lf 1157555959406379078) (lf 761945) (lf 761945)) (node (lf 3440913) (lf 115460666966066) (lf 3440913) (lf 3440913)))) (node (node (node (lf 42332338626571) (lf 3260743) (lf 42332338626571) (lf 42332338626571)) (node (lf 1466419) (lf 8043555114444149587984) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 9298122885732774887482) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507191861423) (lf 7453286324582622838798) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 30238650343447) (lf 3309941) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639513) (lf 6862900449926877265948) (lf 8120639513) (lf 8120639513)) (node (lf 118211661586583) (lf 801729253887852558) (lf 118211661586583) (lf 118211661586583)) (node (lf 139654218825910) (lf 84672461881366) (lf 139654218825910) (lf 139654218825910))) (node (node (lf 34636696870927) (lf 1143997876691820568) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325179) (lf 7527046288075924013086) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 11141128230) (lf 1810525) (lf 1810525)) (node (lf 14093889002893577273406) (lf 6567788577942053109796) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 128105521160359) (lf 963883575726948387) (lf 128105521160359) (lf 128105521160359)) (node (lf 58829979623499) (lf 9297969755648862617644) (lf 58829979623499) (lf 58829979623499)) (node (lf 1777873) (lf 1126034058066739316) (lf 1777873) (lf 1777873)) (node (lf 3424537) (lf 130855440597066) (lf 3424537) (lf 3424537)))) (node (node (node (lf 918828892453732493) (lf 3162451) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 31339638464533) (lf 9150503874056812068880) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448465) (lf 9371927886321861476428) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011731804368) (lf 945833994321805326) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1677910037) (lf 3416479) (lf 1677910037) (lf 1677910037)) (node (lf 11584834534455804051482) (lf 7600833263271384809500) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564384981) (lf 141297579147284) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979483) (lf 10067214358) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8191210140627843072142) (lf 981871586225709086) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564857) (lf 8043618172535514284062) (lf 1564857) (lf 1564857)) (node (lf 16980353237) (lf 13556596769) (lf 16980353237) (lf 16980353237)) (node (lf 2105599) (lf 7748542328248197529636) (lf 2105599) (lf 2105599))) (node (node (lf 97318390243469) (lf 1135039055815114819) (lf 97318390243469) (lf 97318390243469)) (node (lf 119860593524939) (lf 8855419034664868462636) (lf 119860593524939) (lf 119860593524939)) (node (lf 1621361844068098088) (lf 91268860657676) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3522847) (lf 137454926381166) (lf 3522847) (lf 3522847)))) (node (node (node (lf 96217938927759) (lf 3408225) (lf 96217938927759) (lf 96217938927759)) (node (lf 1098981675319574692) (lf 6346391613663047041048) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 119861130461395) (lf 9372063002007264231514) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727597867093) (lf 1098962979258581012) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50029859659787) (lf 774698303698001936) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094124061) (lf 7822257242551085383708) (lf 4094124061) (lf 4094124061)) (node (lf 52232909905947) (lf 10805755926) (lf 52232909905947) (lf 52232909905947)) (node (lf 138005018534075) (lf 6567779565245240213530) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1315079681179164706) (lf 927836086473162787) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 614467) (lf 9372026940224896368670) (lf 614467) (lf 614467)) (node (lf 14967070935) (lf 16375513121) (lf 14967070935) (lf 14967070935)) (node (lf 3449251) (lf 130853024677926) (lf 3449251) (lf 3449251))) (node (node (lf 131403519221927) (lf 6198808649475800924176) (lf 131403519221927) (lf 131403519221927)) (node (lf 990906280989769868) (lf 9298086850338686091310) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8255299691) (lf 8560235083095773691916) (lf 8255299691) (lf 8255299691)) (node (lf 3457325) (lf 9002920943954426413126) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 145140366901264) (lf 3522875) (lf 145140366901264) (lf 145140366901264)) (node (lf 7583703081) (lf 6346436645261274316816) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 9371909859828724056118) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574799) (lf 7748371179367729233934) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7674638256168252850316) (lf 3285391) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12282388631) (lf 8043564126041450856472) (lf 12282388631) (lf 12282388631)) (node (lf 12617996333166656897046) (lf 909815644810723340) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 17114800371) (lf 1044943972181000212) (lf 17114800371) (lf 17114800371))) (node (node (lf 85837127663781805736280084) (lf 783709902542848024) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228341807) (lf 6346436652957855711262) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356811) (lf 747687708901818404) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067049149) (lf 8560090975604278968346) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 57727112241189) (lf 981886979388497978) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436416071) (lf 8855220876281263800364) (lf 5436416071) (lf 5436416071)) (node (lf 729121) (lf 1071967772794011722) (lf 729121) (lf 729121)) (node (lf 3178773) (lf 134152364916786) (lf 3178773) (lf 3178773)))) (node (node (node (lf 42334217805837) (lf 3162443) (lf 42334217805837) (lf 42334217805837)) (node (lf 1378133375436873762) (lf 9371720687753653223440) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 5436465225) (lf 9371927876426256826426) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788374734) (lf 9002812826777043746830) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1252030385236410391) (lf 3424633) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16711622839) (lf 7822131141761518780444) (lf 16711622839) (lf 16711622839)) (node (lf 8191327264458147414166) (lf 1157536164438687758) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872528070710125199448) (lf 9002704744784033169430) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 52228882882575) (lf 837755297094647836) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819226783) (lf 7379481342685233922078) (lf 12819226783) (lf 12819226783)) (node (lf 6241869853) (lf 1044926383820439590) (lf 6241869853) (lf 6241869853)) (node (lf 17114816735) (lf 108862657576996) (lf 17114816735) (lf 17114816735))) (node (node (lf 8560118009301034123428) (lf 1135020364117164099) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 58829174300683) (lf 8043618180232095678508) (lf 58829174300683) (lf 58829174300683)) (node (lf 1712289) (lf 693631310173995020) (lf 1712289) (lf 1712289)) (node (lf 3277083) (lf 14093746258) (lf 3277083) (lf 3277083)))) (node (node (node (lf 43432789811215) (lf 3293523) (lf 43432789811215) (lf 43432789811215)) (node (lf 93091568025198314593337380) (lf 9372080975723843518480) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948553) (lf 8855392031758801862734) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011328954544) (lf 1125977980356362254) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 101165808427158) (lf 3359103) (lf 101165808427158) (lf 101165808427158)) (node (lf 105015911276699) (lf 6715398554930970476572) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368585) (lf 1318932) (lf 14564368585) (lf 14564368585)) (node (lf 67627146502203) (lf 7453286328980669349910) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 270361) (lf 1134993975838007326) (lf 270361) (lf 270361)) (node (lf 1548473) (lf 9371783745845017919518) (lf 1548473) (lf 1548473)) (node (lf 16980353181) (lf 14093533217) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 8781596025174830497828) (lf 3162371) (lf 3162371))) (node (node (lf 96768634421388) (lf 1144052852273938499) (lf 96768634421388) (lf 96768634421388)) (node (lf 1679437) (lf 9372062976718496792620) (lf 1679437) (lf 1679437)) (node (lf 136905372803241) (lf 115458116829196) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260709) (lf 7748542335944778924082) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13892837519) (lf 3514795) (lf 13892837519) (lf 13892837519)) (node (lf 31339772698647) (lf 8043492068447412797464) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 9372081032898448162936) (lf 1744981) (lf 1744981)) (node (lf 1675407239156768852) (lf 1044926379994693652) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10404369013426501148682) (lf 837748700024881168) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8389107765) (lf 9150422815860589019164) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694859) (lf 1044923634303172630) (lf 67626072694859) (lf 67626072694859)) (node (lf 9372081034555501002938) (lf 8560027925209495666714) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 11544101029) (lf 1135001672419401772) (lf 11544101029) (lf 11544101029)) (node (lf 14228750536) (lf 7600842277067709333544) (lf 14228750536) (lf 14228750536)) (node (lf 14967038159) (lf 16778535034) (lf 14967038159) (lf 14967038159)) (node (lf 3383707) (lf 8560090982201348735014) (lf 3383707) (lf 3383707))) (node (node (lf 131404458745999) (lf 6715317483540607893520) (lf 131404458745999) (lf 131404458745999)) (node (lf 43435743043599) (lf 9372026949020989390894) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943819) (lf 9224470992137856385036) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 1071967769371443274) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p34634 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdbc1b281e0869b16f42dc8b4b076217343ab875d1842307460d84470eb2309430585470eb6308c3a6836b06ca307c01983e9109621343ba8779114a2364328834d0436087c38d8bbb171219d433c9112983f1d5c60e8c1b0b7a0dc41b780a3221629325a5c7570eba30843ac8c25183a306c30585ab06e20dbc1b5836506ba002c007839702ae42dc6828c1f169602e45514c1d86f61d5c3ae8c2122422e243ac8c250b720dc41b58c1d0c1a44745dd4c1d8eb21d5c612875b1846307433b912b1b61448689091251b620dec895c75b0eb2198434a51258eae1d6c6118759184a19dc1bd8c1ca1f31d643ab8c25060a152c3ae8c21089e08840b0875b18461d341b886c5117a22fc3ba87770f861e5c43c81210126168c074813900b243e45a551218eae1d746108759184a18345dd91250eb6308c3a685b90b660dc41b5836506f6307433b84cd0a8644a42e686c5117a1dd4431848901ce2a8c0539120a25316f42dc836f06d642f2893c0110389442e3ab875d18421d64612860b194600ec8858aeea24b1d5c3ad8c230b720dc41b5911b856e446a891c2ff0e354486577804d0259447e46b88d4a23b446452680152237039c55151198b7a0dc41b7804b0145444e8898c04a22f19942e551158c36081a889c17b04f11eee3be87baa2230bac126510f9192220a886c5b906e20dac073510b8b660dc41b2812ca21319c4171824ca20f0ddc01783c6a063199c818485d88de1da6002885d113e1da2840c2e302111e064648780831f1f9c0c747ef8fde42041c7510586de0d7400680070401440e12e8178a2031d5c2c285c0a1ff14fc2b190fa95b708ac0bd81bc95ab2b5417c82f515b52b5656a8303160143f61a986c3218e209a87dd0c50245434e2d5875721a543e61ae85ab02a943de33682a6a1eb059409450f38e9e14e436e90ed8b4643b439b50f18c3e43be2d1909321db237c43a50eba1821cea874c16506160cc41b950e780c2017c53c50e584460782871c4df092d2fa6229857921be2fa42e083cd09be0e1232fc75d08be197a870c75d0cbd437e2a6854f070943761e68430a1b729f402e8a9ca1b320941a950d58c9618a25f4c45321aa17025b0c47708f219bc2984b3f96c2018402f8b3e96c32d8402e8be8a18343041a950d78d6a1ac43358397097d43561d48430a1a710c421b85ff0c81434630185caa19f19b412550cd8cd21aba865c4c7218943263be8880a18f1ddc45f50c58b461f0c46b8876823b42bc08e50c383260802095c1650aba0134095487d91ae218a3bdc77b10fa168a427c3030ff3151c30881d507d21fe443f884ea183208c46fc8e111bd1eb646687aca17f3d842808f5aa17b071400883b08f7b22e43de50bb8e821ac285cc671049934c62f186d29a5f34bc6988372a16f059c84e85b906e542d609182610f8a203e460880ea16719a42e550b182f60c3c13840df82ce037a857c7c906a61dec41550ad8ab61caa855c16302ce29d2854cd4f1a960dca853cd351a720dca839d0730f5942962fa8e8ca147337c6718372a14319c42e5509f82ce139c072509d82ce03920a7c163066a053a84dc7e9213322e43c950978e7a1ada40cc8e1103142562fe85ca8e771d3c2b8873aa1271d3c39d50918ea2152c1a98123104a423e46b87c2a11b1d543278353115222ac41448cf9172233a845c3ab0735422633685ca90d32384434485191c2214244bc8c9112d421e3f3818a910b22142e347af913e1eba5f7c75d0eb21d5c634862118c52e7e3ac8b9f17dd42160f68cb4a0b719ac82d483990e620e23b9c7730fdd420e3f7839121031dcc41d507786f241da3c8c8cd0f2141c61ba83ff20e141fe1ba816d0eba1d6c2f285e7073a066c1c6818b20fb20e443987ec900f0e741c0476b900e1dac83dc769000941e63ae87570c7d41de1c8846f20eb20cc839c8cd10b141c62fa902a908722e4421475f8ebe0012833c5f10b8d1f8e3b987e2a073419c81c85cb0ce2353a837c3f1070911b61bc846ca06f001481b81788f3f23243cf40fd8052045407e506182da418242fc87310bd41b633d906a911322242e3506b8b8e11b4444c88920d3227c42e50678cd2419a3f3c5c70fce23344425067846e40e43ac875706ca0d7417286fca0cb0de4237823f20c7217c4398808a0c307b40c7505f8cde172a82ec19f031941162e39045047d416e3ad875706d60d7435786b109720a9a82cc3fd0c96314a82bc1150165415681288048ec708ec40287630fce0632829c8890b8d4146401904f91921f62826d049208a171a825c37702da1d9a824c2530479411e12a85c7047a41164449043913e201a3b2c8b90ec940c63ad875904d21a5a815d02b07952e7e3ae875920622e7a423c873108d1d9e1e488430ece41063b28004a05740ac421503fa05a210281ec75b0eae12d4357503b86ee171a818c75d0eb2183c3088bfc974340c43f34b9f9742182c5cf50398c02357481c8d168edf171c445876d8ede1db4002503980620ddc2f7816d0b8e222c3b7876d02da001281bc7d911921d7a81ac391206720cc818c7630ec31d84002502f910a40b64668832a0571d9c814c8870b8d409e357829f097d409646687e6a0470dd41bb8d8ea04305b469c501f9ad2067c693501d82da063a80dc16f047511a61bc8468a033112c10f85d30c9d) (ReplayFast.packedGroup 6 0x1f45bb85730eee0d1c10c8bdd15b6304433c80a50d8a2c6c45d81290efe03a458547778eae1d6c3ae8c7b221a2aa415b84d502be00cc3a687768ef31d5c3ad875d18f6443455482b709aa057c019874d04261dde04987970eee22fc36140818806002402c87f3225217343ab875d221a2aa452e81d10eb631ec15b84d502be00cc3ac8c7d0e9a01fc0408b7717fe0cac10987790126164422480d70282051c1bd87cd18d61dfc33b88bb0d891de63ab875b0eba31ec15b84d502be1d6463e874d06d61e5c3cc87770ef222fc41486c506a619e41818c1115b62f72201c7570eba44345548a5d0fe6308c2de836f06ba307c20190c321a5100e3f987570eba29743ad8c7b221a2aa426a815f00661d6463e874d18ca30b45ff864500c2084c6668cbb0126100c1fe8799197e1de41f8887b0282151c2d14c2d86de0d748614c238eba1d5c3ad85ab06e20dbc1b5835d001e002c0088157038a2ddc61185e518da0e5405c8c6500be32aa3f9c7570eba297488687f5155107463ab875d14ba1fcc0e847f5802a2e5a3f9c7570eba443455482190fe62f720e8c7570eba29743ad8c7b221a2aa43ac8c7d06de0dac00b8015189e2e5c89485cd18ae06f43f98bdd00a6074433b837b18d507463ac87570eba31f418181710eb631ec8868aa9056e1354019874d0d8a22f43ba87f503a11fce1b5836f0eae1d7400a8b9718ae06f40b88017189e44a42e6875b18f60adc26a875918fa1d346168adb182219e43f9826098af1d743ab85ab06e20d74004800d032632a40ab8bff00ba2dda616c7590eae1d7463e85b306e20dac1b2830505fe0be458d8c11188604a456d81010012064c5bb8ca900ba2ffa406c5bd0b720dbc1b581c507622032611c75d0eae16f41b8836f072e0284610cc4f002e297260fc7570eba16f41b78371014229742d58443089231940a083f10861205e463828b0efa205a408c8e1102130761b8836b0b72038a60dd0c50241306643f87b898170c140914bf18cf2448a3cecd8b1a8a0dac1ae8d0b054e1e725e8caa710e92e3e3db88c110f12d9e3bc879896171f340a24aa791c21f32063c0c721392a8e0b5816f1a5108ee0b7875b0eb21d5c33086af0d621a5c24c827b049e11ac831823a907b1d6c3ab883c91b31d6c3ab836b06ba0a9c330883d897a1aba3b1c16d0ec5097e3ae87590eae097c41e8c7c9153028c52e483d8c1e2f82412cc030c4631a212fc75d0eae097a406c75d0eae2aa45cb801b189d097e305861117b905060a087570eba31643ac8c5d04be183441e8bd08fe71b1440688d711791c4e15286b484bf1c4c006800904bd1c4e0a08d2d0eae0dbc1b587f284bf097c2e6875d0eae31642de836f06e2028452c82210e9a113c32888a90ef221ec41488a70eee22fc6648c870eb6316c3ac8c5d0b560dac1b2835d1a0a42dc0ab8aa716ce135415b813f027a1b142d1871306a51fce0de8d41033a2e3a3cec28306991e563be879c84bf050441e81410eae1d6c62d875918ba1d7462c836f06d62f443068da70ba2071c5c7421ba05e171a0a0c75b0eae316c3ae8c5902822e3c2e88d690eb61d742f3814187022eec3ab875b18b61d6462e875d18b216f42dc837106de0dac0a08679181605ec5e8860d01ce33bc55380d700a634140eac007014105065dd803302e21d6c3ab8c5b0eb231742dc837106d6097c52c8141161601542a5830502f6302c15981d5014a2a8a0eac15d216905062de836f06e2028402c8bbb006605c43ab875918ba1d7462c874d0b7216cc1b58365008e2f4410d860d0606321c0ea87f30fee1dfc3bc87cd11b2039c67781290e362a9c06b80e90b1a34140a0814916cd097e5dd808704be05ec029425f8eae16e41b8836b18162a8c3ad875718b60acc3ac8c5d05fe1d7462c822102c205c43a685b306e20d9426a8795014a2c2c0948c190eea203446a825f17e20d4c4138777117e20925f8c2370eae1d6462e874d17e22d9c0808103185a315c168853d0e2d2fc63ab836b06ba0cac1938bf1069a064c88282a698331d6c3ab8c5b05661d3445e88258d8a173489447958eb61d5c62d84d505661d6462e82ff0eba3164227822102c22eec01981710e9a16ac1b8835d04c220343ba87950f6a209404980dd06a6016405a813d02ae2d9a5ddc36f06ca07843ab875d18b2301452c875918ba16cc1b8836517a218346518039177530162de837106de028a5ddc12d16152e263ae875b0366179a441c8830b8d2d2e3bc88a89547039c5534a4d86d60d9433a8278907b0dbc1b281dc8bdb19b43584447907a2304453434d888e00cc3ab910d15460d3460c85bd06e20dbc00b80a31499111e3ab875d18420d3460c844b0eb6308c2e78759184a17b45dd860d0e9a086c32888a50eea1fd42238db10cf23014181836b06ca07540b882788bdb1d5c223875d18421d6c611834d1832173c3ac8c2506d60d945c48679180a2d2c60d860b1b4e09e43ae875b02f617b25c4c757088e1d746108759184a36c43058c1b16971d5c8868aa3069a306400b91191499111e3ae875b069a17942234aef82f60772223c7570eba30843ac8c250eb6308c1a68c190b9e369c3058c1b0c1a2eec33a84d10b720dc41b584470066012c0268a4d15de446c87c44478eae1d74610875b18460d3460c85cf0eb230946d3860d1776)) (q (ReplayFast.packedGroup 6 0x31fc2d5835d054e30943dc80bb18de416c25f47b989aa0adc0af874d01ba1ee443f88c50d8520963ae875b07561792406c66b20791fd61f8805081031d643ab87f518a20dc42de85b906de0dac0508a5f0102003c07280171555020603e87590eae1d6c63f87f518a2173c2de85ab010233146c9880d1b3a10c41ff8c6881031fd4040480d8eae1d642de836f06e2028452f807d0eb631fc3fa8c510b9e3314044838107e232823fac75d0b7a1fd41ca90d30eba1d6c2de85b906de0d741d890c30bcd1fd63ab87590806297c63487f5101a44143ac875718d21d74601864500c23332406c7590eae31a43fa840314be1d741b885b90b560dac1ae80e502ae2aac5bc805f199a00543228c2d17311e6e43f879a8feb1d643ab807d0eb616e42d5836f06ba186c3118c030412065c00690d68d3b1d643ab875b18fe01f43a6867503aa17348868aab056e135436288bf1182229c34e840314be0884227864f0c36005c00a8c51173220346348c2d0fe920362de85ab0ff30e5421b469d8d3a00cc3ac87570eb631fc33a910d15560adc0ea85cd0e9a135436288bf1182229c3cb815f00fa01643f98a5f00e601d46018c69042a1104311864e8fe7088422780928d3b1d643ab875b18fe19d48868aab056e07542e6874d09aa1b1445f88c10f2e057c03e83710b660dac1b2812d163a301452f8221089e1fcc02c8009012600e401d8017002a2f8462e8c5117322b6c1bd869c8fe701f43ab8759180a297c110874d0eb631fc33a910d15560adc0ea85cd09aa1b1445f88c1114e113c327861b0b7a16ac1b7835d0fe6003c0068437041220923fac62318051fce3f980891952035c65547f3991e035c64847d78eb61d5c35747cd8cc21aba3e4cd931a02126c6d241d58eae1d648868aab06e216f42dc836f03aa314489483b11732002c00a80a114bd07563ab8759221a2aac3ad8c7f00fa0dc42de836f0b9e33b400b80d714be075468047c38eba1d6c2de85ab08620e542f247b790fe1f223ccc6610b950d361a68b19160603e4565434d869a2d7c0768c3e8efb345c6c182d51a9d1dd63be87d6869b03cc0758b7484bf097c507803f147d097e01d803d15b901f63ae87570b660dc41b2807d04be04b458d425f80fa1d5c3ae85bd06e20dbc1b5836506ba097c05a80a3216e2974554834d028200ec06b8c8e869b16f403e834d0b660fda1a6c25f0f321d743ab834d01d21d6c63d836f06ba0d941b5825f016a42dc55482b709aa16f41b8807d014629743ac8c7d060a152c0ae874d01ae005408f8b970f861dd445e91290b9a1b0a3ccc7570eba0dbc1ae836506d602d485b8aa90b7a0dc403e80a318410d3612f80b500fa1d743ac87570b560dc41ae815316ee1e6463980ed0ad232543fa8aa9016e0d343db80a518221f3468e86010cd21bea3e6c7590eae1d7463e836506ba1b5436d8c4304820ba23dbc7570eb61d7463d84d50eb231f4182854b02ba01f43a685bd06e20dbc08f87c30eea21dc2d1808f11511e6612f80b50eae1d742dc837106d61f343f987570eba0d742d5825f016a0dc40a98b770eb216cc05c80b718da0d343cc87f918d611c429786010d561bf23ccc7990f6d1fe60538cd68feb097c05a8c1c8fe71d5c3ae835d0b56097c05a837102a62ddc0758c430f3216e41b587b70f9b038c55447b78eae1d741ae85ab04be02d41b8815316ee02e405b8c6d069a1aac2e5479986ca0d7430082ea84bf01f464d87990eae1d7403e836506de097c0f28bdd039e349a3ccc7570eba097c3cc877511aa1d6463e83050a961d6c63d874d17e21c6c5268c108f6b07840bf425f8eae1d743ac8c7d0f321dd43e6875b18f619e4608875d0eae1ed463585bd06de0dc403e80a314ba212c3ac8c7d0a9616e41b587b701ce2aa41bd81410076112412f83e88f9b1d743ab87990eea1ed463585bd06de0dc403e80a314ba23543e1875918fa0c142a5874d0b720dac38d87cd01ce2aa40528c110f6e0dec0a0825f84be05ec3fa47b78eae1d743db47cd8eae1d742de836f06e201f40518a5d0eb231f42a5815d181600ec5dd837b0f6f1edc62747b58eae1d74431875918fa152c3ad8c7b0cee1334244875d0eae16e41b8836b014e1ed23dbc7570eba16f41b7837100fa028c52e85b906d6005c3dac0e715511e663ac87570eba31f4182815d00fa1d6c63d85bd06e20dbc3da88bd0f3230448868aa909aa0adc06e80a7014631ac52e8015002e2e5c62787b702e205ec5ee803904320dec0a084490ff11ede3a6836f06d60d9413c81c70cea173436247998eae1d6c3ae8c7b0f6a1e648868aa88f330acc0ae84d5014a03723bfc75b0eae0a742f647798eb61d6424886650d291dde46087b68253209c1a9407d80fa100c0038cf90eae1d7403e910d1552100c0388b7700ea31942b9807317fe0cac0058009101a173400380590eb631ec15b84d502be00cc3ac8c7d0e9a16cc1b8836b06ca0d7405b834d0d860a9c45d88bd0efe1dd43e687c3028a03a40948b1b0a9603ac6058c43014a090460844038b7a0dc41b780a083a31d743ab85bd21a6191203ec7570eba29748868aa900fa005c62740818eba1d6c2f2407d8fe607443ab875d14ba1d6c63d910d15520adc26a815f0eb231f43a685b306e20dac1b291290b9a100c02c800901023194221877917fe) (ReplayFast.packedGroup 6 0x11740504c73917a447c38b4c7190f6200a637c3f5070931b619d815698d70ffc5ba4c6981ae02b2633c1a702e9319613d910898bb217c3f04c5ba0c6406a62cc1e70c92190a62bc08920821e3c0214c55a0a205e2629c5fd1181314618481e0989f1dec4744481984212042d14c0b86f200125f5c67105c6092a470c85f08d5235e1e388cd873a23261ef83809183198c2e548b987ca0f1a45ac50108dd22c61ff83909157057487d411d82ba047244fc15d21fd226619190f2912305bc82341d582be075211dc379047521fe0ae909090e7439c86d46efa0b62faa072c2c701c915060af86ee87d315041f448638ea2218a438c15d181520be3ad8d308d8b1d4c36246c38ea61b0a35fc7530d7d04860ae8120823f057408f412382ba048a39bc74f0e6d1ce63a787388e671d3c39947358e9e1cd2360c7530d811c563a8871482eb05ac0ba438b86ea0e2a1c7c375071d05de0b581768127058404946518eaa194206ec15f01b91c5e3a887168e371d4438d47198ea21c621e3c377078d0f261bb83c8878b0ddc1e243c386ee0f0a1e5c377079519363aa864c903f20bc40f4801905e20023e5c82f0f95208643f88708fab21fc3ea400590420012405c82110151ece41087b28f5320843d4478b90421e2a3d8c8730f611e9e43987a68f1321cc3c448539156214a426c8ab10991ff645587fc8fef22ac3fb486b918221aa432c8c110c921be46b886e9037235c40d486d91c221b2447c89f11691efe44f87be8f4b227c3d2488b917222623c7c8b90f1d220646688908f0723343c1487b919222c243cc8c9111d171e44585c68b4722042d1487790f6168a43ac8790b4520ae43b85a2905321d42d1435390560d4a3b8c82906a500163b88004972f1d442b386d70a7a2e5a235c37908d511be1bc846e8287056c0a1414582b60512626c16f209108f60b7823c831b05b40c6418982da06220c5c16d03150e461ba8390828f056c0a344338bee10ca10fc44b043d27762c189dc947f15e451f48d58eb22352526c7591499297e0b48a5e81c7059c0714c4b861243923f9c1610fe51ee629f87b8988705ac8814adb85822b6a61fc7592159309616090b097df18945f740a382d2028a04ec1690139026e0b4809a814305a4050409f82d2027a093c165024d055e0b1815682a7058c0a9465d8eba197232dc75d0cb519663ae86588caf1d7432b4c238eaa4062073c16701cd03860b380e08e571d6439546d38eb61b4a0a8c16302a105560b181548e971d5c3a547298eb21ca2393c7590e4d1c963ac87248e471d643914a5d82d22972095c315025520b61a985a3219220b2411c82306a530861a9882f1059307e0a48110983b05b482e44398bf617cc7da44338be23f4a105c4390b5210ca102c20506b2082a609c1ed080e1d92608c02f20e12fd61ba8bf4980b07c445187fb91c21fea601d02d0fb52ffe16a86e497eb05b43f74b8382de419210dc75b0eae16e42d58b82831f0dd40b685f70436063c1c8421b8bee0dd40b6821a831f18940c74bf18be617dc6d74beb8eb61d5c2dc85ab06d60d7415384bf0d690e36819838c97c31d6c3ab86b10d5e2e5613d849917292f6e0b58bda970719b481386b08ecb00b43b24b1b8eba2c6c5c185d50ba231225c1c75d0eb631842e98c4a96fb14941ee417982d605e2468c89f11a12dde3ad8b7696371d743ad8b1a96f32fac5f08d9696ef2ddc5bc8b830b9e2df25f6cd3903da35d25f5c401080e363a5f0c3ff1b4108fe0b7823e906723344198bdd86ea0e325edc1790fb3171c88787d897a31d743ac807d18e21b6461c4bbb8be2414a5ccc89d10692e5e283873710e221fc47448878bee1c2483386e3119e221a5cac3752106407244ec8b911392e4e0b7904496ef1d743ad8b76971f22e444e862a971b07c43ea887f0ffd2e066338bf50c42318258cc75d0eb61d6458c4b798ba2174c5f64b7797f62e042ea8bea96eb0dd481a4b5f911211ba58ec7e703192c6e5c88b930b9e2e3244dc8cd1135223644685c6963331e45ca85d518992c2e36e86db01012c0e5df86d917b51896312862300f92b76443903a9487290c529806514312b2e0b6908694932b2c50e806514912b2e02f806116812aae2e3902f071929460a0875d0eb2314c30f8bcf0c1a31523c9cb3f14a11d96098806f000a1d943c94aa98d12172a10fc755043e174c3284a5f845a027a52ec463046a0282526c3190e5128fe22890dc941f11642a785c08c9f1d5432749dd82ce032c0ab48d58d26155c393412d82ca04b245fc0d30586039a454c66d08f9218e1828718909716942d483f6904f13642bf84530b810fa622283e88faf168c5e881468f73057417b80f3023d1bbe26480b901b90dc61b185b506e21bbc394479d82c200ec2a481228d3b057418080390245075615b84d50b462e3c06e40e389ba038a040c0810d3a1d643ab83710b720dac1b28009000e039455581d504e61e743dc8c1304aa035c67d41d58eae1d641b8836b0102001c2dc80e5155600240ea882513ba277c3ae875b104e09ec33685e70bca1f5c0cd839d0932212c43187ef01ae33ca431c0d719f9212e66d8ce70fdf1fbc0c648278eae020400381d5104a1d6c35a875b0eae16e42d584bf0ce61ac23dcc7570eb20dc41b58081000e16e40728aab0012075441285cd0eb6))) (q (q (ReplayFast.packedGroup 6 0x29446ba41fd860617348118d5d1ade11a435d8d550e9a07f41ef86bc83fb17d40fe8cb50f9b0ffc83f910683fb1d5c3ae863f0bfa19140f385f50b9a07f4810836f06d60d941ae8d83214e1c248148acb1116066c80f90830c311d366aa8d5d1ade17d481183030b9a0fe435e83df2232000455546bd8b7a16e45fd46bb8b7a16ac21784691aba35bc81183030f9a35546ba83e307c217d43ae875b0eb21d341b783650c960ff403e89b918c2318c35e86bb0c2219e43888bd5181a40a444281dd02f622748168b9121aa34c4108832d0ada320c41647cd8eba1f346aa90591ae91f366aa875d0eb61d646ba864b07fa31846318c490cee0dec62f446988d235ea312c64b07fa3122234c7790437086c11d43038f9a0c0c215c5fd21650c0e215836f06ba0c0c2de85ab085e35d489a8624885711a42158d828bdb1d6c3ab85ec885721142fe9079085642543388d6f06de0dac1b2835d1aba42a465a83770bea05bc2e3802f1a5921166ba83030b7a16ac4ed8c74907b17345ec8b1a8607273c422830308d2360c275875b0eb21d5c1b5835d0dfe357440686690d6220f415382e3207234442808d3c93b7002c21a49cf80222112464cd6f1a4e073c64d48458746355241fc9b915b91f362348d82878722ec46f8736860735bc2e7839d0eba1d641e1830313ae275444188971192184a181c3c3073a232418143c38bea3572181c5cf073a35741bb883f111a414c44187a920d2225c30b83030786152c42243c39aba0ddc2e7807d09a20e743a6883f0ece223482985c700621ea48348847078615c43e68845870611fc2368d6308fe1de46bd8ce30cf202ca41fc36b06ca05bc00083c9070620fc422847f112e41a430b846d0392273c5518d8703061de413949cf8efe4082234c39d13b601f46b785f316321b5c38484688f9b05743b383c3005610fc60d446987062f7c6bd8d9b0eba273c829906908fe1de43e6849908d2358a3e6c75b0eae1f325efc6d50b6616ac29587791af52f661b7836b224d2c663ac875d13b635bc1ce8b1913aa275c2f988851106220444b86130c2a17341b7836b198a071a4edc9db1ade173c306870917be1b5c6bd86d50eb616cc2d5836f06ca0d7463b82e7206207746238bd898ef1b542d985ab18ee311e3bc852a97bf1b543ad87570b6616ac1b7836506ba2f7c0ee8d7b20621de4173852b188d31d6898862493b735742e786d5073a1d6c3ac85b30b560e0c4ed852b18ea13fc6b149db88fe1d643ad89db0bf60ddc3bc888310f619fc6bd4db19b6218628a1cb670fa545060cf818a9a9f09740bb423b8eb61d64330869508fe358c11d8d4ea0c7418c11e476786ee1d9a848c27b049e09226d1c19b2121366e1bc83771b361de46d14c778eb61d6463a86d91875311e3ad875718ee2c2c623513f97ba355289ec75d0eae0dbc1ae82030402109431f513b826201ba89cc75d0eae107431f513790722f7289ac20722670024101513186de0d740058011041144be0f6818aa25b00b43b64bf98eb22f443108bf917c544ae88f882aa25317946b44bf98c422fe25c0c16f0b8d1896312875d0eb61d5c5c0512589fe11ba891c61f17f92fe636c8bf8a2430a0c5c94c57804e315a842c36f06d60d941ae9085214d187630e85c6a0c7418c236511d8fb6446e812818c97db2e840c64b7996f22fb288cc3c720ff20cc4204bed97da41fa889cbdd1b531e2c41d4c019696239a5fdc3b107011896312875d0eb61d5c5fd861f1801350e5bb862516351c6e6d481a31a851946110844f060a152c0ae88db115a1c6438d864d0ca21af43988352a21f1534298510d862a0782885c2290cb544160088204a207137c26b839aa1ff0ea41c150fb8cde149c23d50f9873a17a2879c85f08dd34061fe83c699ff340467f8372a1cf137407350dd8e2e447c86c50db88fe435e275847aa1a709ec5c950c98a4e369a664c1c9199143161b0836704e5430e11581e0a1830c3c1118372a16f1c1437e8551208942d622d90e0992319c41338c90a163138c84e50ad845e196a848c24f030136860c6819b1b420602843c7110a7a20b2841c1c902fd41c68608738a0cf0b040e2506584d20922135c1bb04d6060282ec4eb08d941461ef8384a09312641c85047873a0e0a37dc7050df60c34395504586261caa46bc3ff11ae2f7281ec491070540ee0d1818ca06b12441c2502f89d612646d350278a22146c2e0501987560e026d8c897110536be24884789b4f19bc23e4da590720e426d0c24f20352b761e3884315b9367632585d89b2f042c0b281250b81364e241846a9b1f11fc2364701856e20b237fc7010b921bfa6a2c19d02e9350622883809a730ff41c84d3187fa0e2a696c3770ed934a63d680c49a3b1f541a94877a07e0f2a429c85310ed345e1ef8d0b88fe0e12682c3830702135c2aa85c099fb13ac2374cfb90364362679c253203533be1ce8ced88fe0e0a64ac38f073a32541c14ce7989e1ce266dc313187d335e1d1838e998b07246628cc9833605fa662c3df0c1e0e041ce85d891c323842e34cbf87fe0f1c81f839099770e041c2839d08fe32ae1c7907508d532a606b80c30f5e41ea651c76d1943202480d4c9588fe11aa648c2dd0495323e33185fd0e0a1c0c3a1871d06e5321e13581b1030131fe80d80a908d531f612a901a98f7) (ReplayFast.packedGroup 6 0x1f41b941d185da0d54177418f84ee0d7c13a41418c02428203ec1d100fa020630090b280fb07446c1818f0b9208ec89c907907f201f45858d550cd6358c83b818f0cd6358c2e481d1047644e46aa875d0eae190489e8499093607f467c407d86ca0d7403e82e70cda063a03ecd831ade020403e81d1031e17243ae823b20f21d641b7836518821b5c61c83cd185618445e0814103b902066b7808117aa090c0c785c903a208ec89c83751aa9090e6c185f30eba1d6c12185e5073a221481681d10476063c2e4907907f244e489f42438102074411d818f0b9241e41fc91391b0635bc2f98d691a4e35540b58375110a220c816904f17ba0e742e9838107e223240ba40819ade02040e481d1031e17243ae87570476190489e819302fd0206040818f0b9207443ac836f06ca0d74145814109d60f6c1f881e104862f0a145c0811b061b5c0a0c1d1031e17243ae87570476190489e8b89227216f42dc8bfb03a208ec0c785c920f2109489c8d830eb20dbc1b2835d147e0fc40f08243160502060e8818f0eae0dbc1b2835d0102050430683f103c22f14121c18304860b9a11dc18f0cc235ec6c1823b188e020211dcd6f031e19b41b588d906f2360c5f8888911b2063c33686611b0608ec2d587091b161b5c36c837917e21d6c3ab846f0932434c35a423b831e19b41b58d7511b20de46c186ab051608ec58586130c391aae0c78661107e360a1b5c36f06d60d941ae816f2151184e24c90f28b5716ac0e8818f1aea23641bc8d8317e217243ae875913aa40a4445889d0c2618a41ef83f907b116ae11d84990516360c5858d7511b20de45f8875d0eb218844ea8b5e8477063c336828b0cc235ec6c18b0b1aea23641bc8bf10eba1d6c3ac875706de0dac1b2835d0d6a09ec11d8d690c96275463c888d0b8e202c42f90a9203619ec236423b8eae1d6c35a818f0cda35d41ae875d0b7a16ac1b7836b0bca1aac10182a70476001c3fc46ab8eb61d742f387570d6a063c330866d051635ec6c18b0b1aea0d941ae82e711b20de45f881d10eb20dbc1b58b8903220774551827104762fe41e68b9f110e18848368c788517360c6ba87310e5e0d941ae818f0cda0b9c46c846503a21d743ad875906de3104310861f0c962f946188203040e061402c841f01062d7414586ab03220a9461b85e70f910a2e3ac875b188a1d5c2dc85ab0d6a305c25f82af016a0a2c0a387d5102923660c7866b1ac5221e3ae8759181e3022406cc6116e51dfe0768b008efb009c3b6418f831e35ba3bccbe517ce1b5c5f1421b8d0a11b442f88b6831f063c58485ca831f360c10d818f0e121b5c03e81410c961d743ad87591af635a434a837b0bc9063e6c1821b161607443ae875b0eb21d5c1b7836b06ca0d7404086af0d62126413d87790c422fbc62082e70efe429c842841f031e35523bcc61b0eba1d6c3ac836f06ba1de4101823b17fa0fe432591290eae1d6c357861b06de0dac1b2835d0406429c11d8be1072635523bccd8304362c2c2f9875d0eb61d643ab836506ba1ac43bf827b05ce2f9462089a30322192c2f38b931b1108ee5f78aaa8437086c6c185f30eb61d5c1b7836b06ca0d7435786b10efe126413d9021214e360c0c78d55101a2c646b1421b9b061d6c3ab836f06d60d941ae82e704361c2485486af0d6205bc11d877d0ef212640b78d830be6074444685c70ee620e442f888717a214942378d62910f09ec24c80810eba1d6c1b7836b06ca0d7432586210c3e35a42f385e503360e740c4838b214e35540c8839315551de60e8875906f227442928d6284771c243ac89a3110d086e3ad87570d5e35ec3ad87570d6208ec82d88d9043508ee3ad87570d620a943bc880d04751de62dc85ab0ef212fa584c1d10bfe35d2528c3f917b9185e2ec8cc90c2d20f60cd8180904b15d419790ec8fdf1be408447c3910a22046ce471b96122d940758c288e27149c08546ef955e2cec0798b348bdb11c429645b3824211a63f98b670f8d0506528814088070adc26a86c30c9e2d2c461439982da2c72181c1a3031507f63ad87570e2507466ae875d0eb60dbc1b5836506ba0c0c1cc81fd1aaa35bc8538d690012179c5c487c3080632d40c981dd07fe07442348d750b66014a1ccc30306de0dac1b2835d0022429a181c303104a1d743ad83030bca0e742f3819b030a05b46ae83771aaa0e6400386ef18c617b424c827b0fdd0e666aa875b0eba0c0c2f38185185a32d40e88b7886070c0c0fe8d68860706140078303072e318a181cd69030a003c631839906de002c3ae875706ba0c0c38d82010c891c6e41e836f06d6071400585ab06ba003c0ab913117b22ddc38d8ccd00ca2c9a63bc283203531d61ce8bdc98c71d6c3ab836b06ba1ad487b86ae98c330f40758b1698bf00b489d4c498f2201aa607cbb70c1e303a623c7091add306e87a8056981b413c0bb47d982d61f640bb4bf780620f2a5efd0c710e92f668988d4297ab05ac6934b91a0a62c6e821901a96330de45af4aab81021d743ac912317ed294603e860b0101273e325897a908b05b43f39060907f1c246bd474d8a4a0f6a35ecb55168e02ec53d46bb87e20f622d9c5bd07be17d42d584350eba00bc2d9864b107d16ce1ef85f50eba1d6c6b488250bca35541ce87cc88d316f42d9836f06ca07841fb8c9b07ca)) (q (ReplayFast.packedGroup 6 0x6bc0d98f990746243c4a68f950bfe0fc45f386ba929b093c0b785c507fe1f345ee83df1062015c1c2879f022611fc0598e82921f05bc52e80a108c211744d589a712e2183c7cd48fd82de38945fe8bd103ae23f44ac804b01423e642308457074626a41ff8f95120317fc1ec48fd97a2075c0ec816f17fa243c85481fb001a3b345bb8199033606cc7cc83a313721e044a6883111fa24041c7909f017623b24dcc16f17fa003476689b900452dde1508bfc929b1e243c08893106217645ee864907f225341a18644937305bc4dc492b893611aa487cbd103b22ff40b781b1190e06047418f9f049e30a416182c5001a3b3406b893112320064495847f0cee243c1c2492b82de3a0c49280010b8a24ac058837b09be1e843d18051205a210c2ac8bdd11ae125c87a83f91f2a14941eb404382de37645e88bfd182e38940448f9316ee010c0c08c29001a3b3484f89b911d930a65fe816f05863a0c47680d7181d010e0b78f931c4a37645e88bfd0c2e2c6460b8b77073a022400085c5033606bc0d881b300423e643c287890f02210c44988310bb22f7446b864907f23e542ff864303f6010a60bc09b035e2416116817e8c2f05bc7128f931f3a101c4828617182e027423084571351305e5fe8bd102de0e741d18f99036629742f4461797fa2f440b789591f320e8c5e88bfd12b205bc7128f9d080e2f744188879112e185a4acc1b302fe29740eb85e90cb31184050461782de3e6c5e88f9d0b8a3e643258d9d0c2e066c1ef817f03ae011c32c89ab08c20daa482cbd1120a05bc7128f931f3a101c5fe800112b2079c60b8bdd106220d400681930f3e4264766806f026204bc784817f0302075c1278207066604240898c691d05305e5fe8bd102de0e741d18f99036617a41c0845b22152566482816f1f26305c7cc83a302de38944ac8904935f115432b495982de3e4c7ce840717ba305c4188879135e05bc7cc8bd11f3a2ff47cd864b1b3a066c0c0817f03320ae40eb90a90cb20cec4ac4c1797a205bc5fe81b3030205fc4d981990572075c15090a8920b05bc7128f931f3a101c5fe80011bb22ddc1ce8bdd106220d43c090990112007c482806908a610dc2bf89070172303e0068ecc96ef2ff45e8816f011224041d18f9903662c743ac88f28087010c0fe498790221fc24b2c9650802101c7ed49659fc60ffc7ee49538aa21ca2484c90916ee259247cc3a301ae2492479c08911da240400d88f291e323e44a9894d11e123e64c388f900ca24124c3c05d129a261a604c1b3058a06025fec16f02da3daa5fdc4e509c20e0a5fcc6ff0e0a198c3954bf18c7e191c11490e097df15dc11d84d909ae0e0a5f4c2770afe0e0c26b823a97cf0e141ed838109be15e42a684530475263e2bb898e929b018402f894c97cb1c243424be1a2561c5a5ecc4ff08d92f562ae812c93ab1564096494783060b040bf490f987e24ca47bc8f7121e1834484404386c22f440b7816d1ed627547128f9b128e072418b81d91bb2026c044890f17aa26cc4808001033606cc021865f0c1624225eac16f17a205b47b580111f260e8c7cc81b31365251e0b78bd102da3dac4bc8f99128e0e8c4b9c0111f25251e0b78bd102da3dac4ea8f9b17aa0c4418989791f320d844a389b3033625cc043804e92e700843c488930bb219244b983f3014223dc306890e928f05bc7cd8e251bb2026c044894711ee2404306865f12112f560c18bd093ab05bc0b680091ed525f622f865c928f25f44a38039121d26f641888791b3926be0b7816d1ed62f4400680111d9a3e4c4d9819b03663e641d18bdd10621e044d749b981ae3a0a4d9c17f061e06024d7cb891d0525e60d9817e903b1fdc40e497792ee26e430689bc92e725e44d789730c1a26ca4bcc9790c1e182c4be497992f218444ea4bd182d605bc79e4bc58d621adc5e1c4db0da52e7e2c2874a9727115c0504b8981ae008a5c2c5e3038d2de62918da6931f1364145495992b2263c02e890896ef00544974b6587de0ea411d4b5f85762c9a067c33b019e2cd62c18156964f08ac18481fc963b06cc2f54b1982d2059458c8c9900a20db40b6835b06d20d8c85390a302d2058c0b28167001200340088cb119ee035c47689170262017c68a8927147e042a58cc36d02da0d6c1b48363214e428c0b48167001200346588cf701ae02244764b0b90c211aa584c49b20ed2c0e1738108959b19cc23c4aab9072224a2e1c5c50b861d82551c45f0cad1ece3d9883a9513135c507c57f0475274639e86ae91b31bd41264043808600843c1878c919319c41254889866a15f40838152910f17ec28283ca907f0ddc815482f8ce20922413c16d05062fb240ac31521e9167e30083da8b2f165c2ce859f0db20c8c86e47f989721f2633584788ebb0b2441740c981924272159c2b30cf21b023adc3170e511d6627482cb01cd1d5e274909c8e63172c397c6310cb51aae32d868b8e5217f4460872a8c2713a436945c195122e140538acc8b7b1a2c18985cb0bfa1ca22dcc3af0bd516ae29183da86e716c42d785a50012004425f866b06de0dac2a9855908f50dbe2a7855508f50dae02a8051045a028203ec07d21810d9603e8c8e86bb01f468242ef80fa365a176c07d204d0a2e03e8a0e84ef01f4413427580fa2fa2121c07d21d108ee03e85c083fb) (q (ReplayFast.packedGroup 6 0x1b54394816302ca0b3c1a386db81f203cc36d8ac8868f1b542d6835b0e9605a40b2880d068e1c2c38680ed1402113c2218afd0c662bd2385c34b09aa0adc2da83630daa1ca43bf875109fa13c40b4815902ca16fc1b68bdf0ef6173446290e10d821c2c41687bb01da28041108afc8f7705a40b18a1504422d621a3c5b506c61b54394877f069616b41ad874b0c361eec1a3480d82c605945ad80ed15fd1dfe0b181650efd1eee0b481650e1a03b41958a0115c2113c31a8afc8e1b05a40b18a15089e110c5ac863316a10d2e0b1816502ce29ac0768a7a868f0d1c1a2834b09fa13c40b1815902ca16fc1b684d517be1dec2e688c5115a438436087090c9a2d640768afc859f1b542d6835b028e1d2c30d85b506c61ca40b4816302b216fc1b681670e1a438446182cf16ae293c61e8aa5187630e43a88305056e1354110844f101a1e543dd8c21026e04cc169c7f3022a0372167c16902c6056416782d3215203ac5b88b73143a22bc5b748c382d205640b2816715f62c5c58a8a0b14e62c4c16782d3115f1d4415b84d50442113c610880d918e22bc36087090c991c3636a85ad06b6051c3a585b506c61ca40b181650b9a203416a82cf05a61c344618b1501d62dc2461d0a902d205640b28753056e135436188bb1186231c4088b4b184243a45ef90f301d615cc2b7813514162c345888289042618f43568adea1e7186c0b48163143a269c1098b6f0c6a2d02874c61b02d2058c87480eb143a269c2218b6f0c662da2874c61b02d2059450589a708862c4c3198b0c8e1b16d41b186d50e52058c0b290dd162e1c346b650dd81d6152c5b950a982c605940b38a7f01d629ca5efc753056e13545ef86c2901b186c0b4816302b205940b38b57149e30f457d8aa518761d442a582b709aa1b0c46188c51696269c61c8633185e15cc221877a828f16d41b186d50e5205a40b181650b7e0db40b3834d101a42a45278aa5028e4374110821d18722e2c87085e1002e309a86ec16515f616d41b186d50e5230f42a5830502c62d5c2ba832f0e9e056486e8c2111d6424a86ec16316ae15d41978167154a05a4527874f0b76056415a82ad056e0ac45c58c151876301c3bc8c39089e437481586a71866424c61a84c3189d43762e685e30c9e309c45684d30ef51de62df836d0bbe43820a3c5b506c61b54394816302ca0d3440690a915f630f41828b570aea0cbc0b48a4f0e9e16fc1b6861b0cb630e431082210ef2059c5528169149e058c5ab815906da0d6c101820700b2051c60a819121a700545c550c196ce1dc20a3c0b7055a34740a3480d82c6059436e86d9101942a60b181650dae1dfe3bf8b5ca1430d8c1b681dca13f19b484a50858cda0932841d01f10762f722a9c55321e941fe2a98814a0f31da4236506d85b6092a835c577097d416e16184e301cd416626686770d8140e6262856b0b4540c60268bd4a0570b1434886d2a04f08b40515023805a0012810c493092a08ea80fc16d0009365e2fc802f1b2d18260b58c4304ba171c30486849fc70f6c22883dc9fbb277426e80cb06ae42727edc54f07ed36c683d87a5208602cc6cdc0f30479365e1bb84012055362e42483ca9b13153c1c1845917dd361e5be85251b07172423e4d7b87e20f5a37dc6010df535d61e983cd17cd2d7e198818316be0602544c4510cde0dbc3378da7151211ea6b7c48b070535a62f888829ac712a423b4d5d8bfe0f726aac2e11a870a6c1264d3d8f4a1f7a696d0291a23227486a4cad86f241aa618c4eb0b6a16b46188465195a14b42958d1102ca058c8408d2c9a630eac2f44d2d9a9605940038cf702c604241668009001634d464d8d529a4f06cc2f44d11995a311a664c1cf02e932b666483cd1a0a32d40038cad19920fe461884eb20ee126c67b4d0582d205940284cad995a32d4680c00b1aa532b60b4816519920f340284c93995a009c0168c92995b322c0148cac99f31cf431f4ce384d20602664ccc902d205941e885ff199a014465a4ccd82d2058c1b6835b2266021265accb5193133262e58c310b6a16b423286690a5e19a43368cc582c605941b1835b160532d60138cb09937126c1418b82991f0e740cd85ea98f341f45ee4c31986231e46b04c8382d205940274c798a4a34540148c63993205a40b287f4988f35640178cb0986330c40b4816500a230da618cc31188b35640188d1498831b1c34b4c3f8cd6172a618cc31186f32640158d58986305940b1810902d2013c1b881c907be058c0b2836306da0d6c6b08d5903ba35b438985f505ce35fc61886731af21244134869a986300040018c2d8e1236c2615c11f02862a9c3e04c29860a1c5a60fc6c70bd51e5e8638796982f02dc67b4bfd8cce09225e8c31f06a51dae3b5823e96ef017464549b98ce20b7437e45ed8a9a15dc2f646878292307c08485530259078e2f382c50d0e19b413941df83be0d840f149ab86ce0d7c15c81e102f926a62fc8d00934f0884227864e92e30174195814692b30aec11281910389253615b86c0921f16240ab414f8ce62534126814f066a0554259890e929b19cc19d80cf02aa243e2be847c83b3075c0ec81fc80872ff4008804291ab0c4c46a48fd87262fa41c085550705010e5fe80090085185e2ff842507b1010e5e880430c2e05bc7128f9317fa2c6447e817f0306) (ReplayFast.packedGroup 6 0x18dc5f141358b7e0db432d8169149e058c5ab81590a8e18cc5f18c2f042615cc221882c826731cc362411b86c616d4345411982ce04a455281471876135415b821d02ca2bec0b48a4f02c62d5c0ac83630b6a0db40998c610e521cac08d811905fa0c046038bbf002a2bbc5c5411b82c62d5c0b2832f068e0d3208cc135089e088441683530232046c3cd8c190fe604c406e4135844204d2099c22109aa0adc1828133026b04ec09c813506a61e6c60c82d282670c142a5844f0442135415b882d0b4604dc09987950fe604540ea4147843a04a40b38aa502ca2bec0b48a4f02c62d5c04885bb02b20d8c2da8261028e0ad415682b11716305460387790d4a30e41a6844f0aea0bdc395875d18c2309c2a584d310490bde0b38aa502ca2bec0b18b5702b219d4348868f186631842a284cf17c10876094816316ae02440b283630b6a1d3c3a88c89069a1af463041478252059c5528169149e434c09482f704c2051c0b48a4f01221de410e844f18710bde0b18b5702ca0cbc193834d0d4a3052130c16502522bec0b18b5706c616d417e8305180e1c2c630421d82ce2a940b28afb02d2293c0b18b570b7605641a990d91832447c00b8c270eba08746198545099e029c416813501b9087633a868d18c2152c38b414782d2293c10e822117161de461c4129812205a40b1815902ca42a40a380eb05ee2874094858f0b3a133c26484d309aa2dac5b68b6316e20984351834d068a1c34610821d04422cac2788b6e8e1b16ec0b182b505622cac5a286910eb90d16475873684c3058c0b2831d06462d24352834c8253058c0a380eb02d228748548129002a2caa094c163028e03ac0b48a1d215202440ac816506c616d41308129068a0ab415b82b116922dc45a2877916de113c352834d0d4e2db42b6873711d21dec86e870b8d1e1caa094c14701d6058c048816502520c7c18e832316822d241a681910db61cf46bf46db86da0d6c10146bd868e1caa2a3c5bf06da18d432d4129828e03ac130816902c62874048815902ca0d8c2df85b506da04a4109822116822dbc397865b09e2186c31b863516c62da41a68bf9089a15c4394873921ba313a094c14701d609840b48163143a0bdc85480910b76056461088dd002e2d8c0948b450a8e2dc43ae86750d1e437438b8b728a8f051c075816302522d148548169143a056413082f7002e2d8c2788b6f1842219c46e83630b6a151c39586750d262dac2a2869d814e12222a3c14705ee03ac048816302ca0d8c1b690dd16e6218c38b86790c1a2d1457786ee89e316fc1b685e121c109860b187550ea62dbc3bc8b708253058c0a380eb06c616fc2da836d02521d543a88b6f0d562dca094c14702c603ac4ab8b19215205a450e80ef000a218400b8b63014a0bdc0ac8165184204a41a988670eee1edc06e879d0e3609841bd8b6a84c31e7458c85450d3a048c62b8ca700161214672849b08dd051e854836902d2058c0ac816506c616d41b68ac314160c840a38b170e5619d4278868f0d1a2ba458782f3056202a4640801515a21de458982210252203c130801702e22e1458244f18b6a0d8c0b28147162e1ca4395834709e1150e1c983b089e305941b685bf028e2c5c8548b15056e135427890e1162616d41b187290e56198c38285fd09fb35cc6b3864b1ad913c60b28b150ea616d41b187290e5619d40b18ac3064205a450581590b7e0db42e68c530d8a196c4638b130442308417a82f315b22ba457785e6868f1ba43cc414782c60594561832102d2282c85485bf0e0e0be40a38b15056e135427886ff068e173427e82190426088456c8ae5162618d485644fd89aa0adc3a8815921f90d1e15b84d50ea205940b48a0b02b216fc1b690e1162608846108353118e1e6c60c86c311ba05941b685bf21c22c4c04881630b9e2c141a387150e3219dc2a38b0f06f61c6a1a3c16506da16fc8708b130b9e2c1446e81691416113c26a82b70ea225140b18ac301222c640ac860b0c0a1c6c1a387170b4619dc33c8139026a22343f980dd0f52415a1a3c1650a860d1a278c75102ca05a4505809102c605642df84f10b9a1b0c45d88c711be308410c821304422b645728b13215a18d430d8735069913c60488db30ea205940b48a0b02c605642df836d21c236ac58982210b9e182c6108b050e36231c82c834786f62c3a167c66d049a1ab4454414785f21d44383816302ca2b0c1908169141642a404885bb06d205642df836d028e1bfc1a68db3059e43843698dab162619d432582210e6a238c475911f18421c5c158854315d21a4458742cf82ca05a45058017002a2c142f18ad0828f058c0b28ac32152059c35286a315da034c60b409182c605940b38147059e1a9435180d301220d1c85484f101d62c4457680bd19ed13c60b1816701a62d245b680bb19ed0d1e0b1816701a616d41b186d50e5205a40ac81650b7e0db45ab8a4f187a2bec5528c35182a1d442a58305017a13242b782ad064e340c3848d090d8e438461c8221089e20b2048c6d50b5a0d6c3a585b506c61ca40b1815902ce13c428184fd068e0d2c3bf8751012203b438686bd16aa132424fc87510d6127a048c75102c6059c069816902b2059455b8a0115d62be405b82ad064e132424f8d0310d21c3c411809110510d1e0b181650db50b3e0a385b506c6))))) (q (q (q (ReplayFast.packedGroup 6 0xd2c0b1812902d2285408d8017169a00542788b24823704641a58135101a13540ac816302ca04a455b853f0276046c1a685670ef622b447480f102d228544a8809116322d643b681e50266186c39941e58c3a269a099c16302d204a450a81190696059455b8135101a135409d853f02b2046c1a6856716b21dec078895101222c641b185b502661ca45fc85ef0edd04ce0b18165069a1dfc37f86510c9636d208dc119069604d440684d5056e04ec0b1816502522adc078853f12a2024458c815906c616fc2da836d03ca1dec46288db0236196c5ac86c10cea1cac3bf88630c0a1dba08dc13b02320d2c09a880d09aa058c0b28129156e14fc0ac81e50b461e543bd88c5056e05a450a85bf06da09845a8813321c2151c2e6811b167a1b143bf821300c219dc00b809316a608745a6413382c604a41308b510c3604ec08c834b026a203426a8165156e14fc0ac81e5105221443bd88ad01e205a450a8951163216ec2df8b590f7604cc3268017169a0ec41c384090bea1dba130c61b027604641a58135101a13540b1816502522adc29f815903ca1dec4568169142a16ec1b485bf06da04e45ac87bb0266193c00b85d1169a42f459241e58232058c094856309f613dc2b28b5516a2079431c86a90b9507962d6835b03131d2c35481890c02172a0c4c5ad0b7e10bc25a8d9882671734094816316b204641a58135101a135415b8165156e14fc0b48a150122186c08d89a70efe2294182911f0266218c33a86790c1a2d0c0c486ee827316fc1b686330cb504d609d8163025204640b281e5027204d42b1856716aa1a8c1a6413b82c604a4048816506c616d43a7875119120d3435e8b5c8273058c0948165156e04641a585bb06d2133c26484d316a62d545a686a3069a04ec3dd821d02721b4c81586a70d1a2d0c5a3877f05fe0294158832910fd04e60b18169142a178c09c421d82c605a450a8165156e00ec1bd8b4e827716fc1b6813a83cb058c0b48a150b7e0db4227844d16b22d3409dc5dd21c104d608c816302ca04a455b853f02d228541a581590b7e0db43bd882b11b6423c43e813516b243842ee8017169904d608c816302ca04a455b853f02d228541a5809106c616d409a86750e561dfc431860b0c1a2d3c377813b16a6005c1bd8b4c8313058c0b48a1506d20d8c00a827902f62c9209dc16302d228540b28ab706c60db4053867d10e22d0c01981e502f604e600a8b24826b058c0b28ab706c616d46148b5d0e561a3434e8b52825304641a5816902c605640b283630b6a03b42b48a01026a0d343a7813915fa113c09487290e562fe433a860102762034346868f15ee2b9c29c84cf015220ac674887d0a02121a09dc165023203b409c8afd0ad2058c09a834d0e9e16d41b181290e5619d41a582b709aa062409d84fc83131ae40b4816514022bf422781590b9a179436288c50ef614ec29c8af306f62bda094c13b02d2059408c80ed140204e457e844f0442058c09a834d0e9e04a42b4834b012205643bf86ff0a7a36cc6da864b1b56062440682b709aa20b43bd8711118a1b120c4c16902ca280400b801515e2178c567413b82d2059408c80ed140204e457e844f0442058c09a834d0e9e04a42b4834b012216ec1b4815906c616d430d873911ce23a45a5864f0b9a051c394877f0a7a1dec26a880d02761b4a0a3c3630b6a17f45fc413b8cea238c88f88e902b2059429e87170ef60bfc2678ae70d222bda09cc16302ca04d41a6874f025205a408c80ed140215a41a580910b7e0db432d90e10c36173408d87390efe1bfc47288e911d614f46d990c7027220343bc8015159d04e60b481651402056415b84d50d8a1dec388844318422bd4109863715c104d60b48165023203b4500809102c616fc1b6813515fa196c2a3863315c2021402e873d19a104d60948165023203b41a5809102c6059c09a813b0272203435286a315d6034c05b873d1a1904e630d816902ca03b45008ae100ba113c1108755127e03dc2b4834b1632056426a81390ef620a43ff88ad154e07cc32789710ba202dc5f6413982ca0d8c2da853d160204e4394413b823203b40b281290b5a0d6c09d41358252046407685ad02ca0d6c09a813b8e9604ec40681470a7a2c0409cc6e90271051e08c834b09aa0adc0b4816501da280422782210eaa04a42b4815906c616d41b68bdf105a1dec2e888c5159e1b0433a872b0efe2b5417f8aef15cd04ee1ad816902ca03b4500844f04421d542b4834b06d2058c0ac83630b6a0db40b386a50d462bac0698af9016e0ab468184c91a0e192c67f86c70e563424843877e826b05a40b280ed1402113c3aa85690696056430d863b0c7a2bd402f8139026a203435286a315d62be405b84c90fad04d626a8134827305941b185b50a7a14e45808af715521caa09ac16902ca280422782210eaa16ec0ac85bf0ef620a445688510c9e10342e685cf070e0ec4578412982d2059408c80ed140224fc07b834b01222c640b1832f06560c9c1a68ae115d600543b68acf0fda06440c486db0e7a351a08cc16302ca04a45ab8119187204d4197832b069a151c5f1413582ca04a457d816316ae16fc1b681191872196c08d8c61060a152c30d8167154a051c61d84d5056e08740b48a4f0122056409a834d0aea1ce447488eb0ef630842218213185e) (ReplayFast.packedGroup 6 0x13a40ac81500a525c62fc8e3092af0f747f18a0e929b0af484e48af915e382c1288e3e921f129c11d48e782ee1f7e58d87de91c30d043a548dd8aa21c8a46dc1090a61235e21885790afe22a2461c57f086d22be129825d1c0922960068e0c913331c43424887853a092243fc19d004521f62f885f71cbd21c63f0817690d31ae434148678a9a15541ed486390ba218445a485d80620012416c00f1c19209627583da87db10441f683d890431e04418838e901f0e44406c3f919fa0f723e1c5230b2e2a241ee47bba09e200c626479b90920f223cac25318ed1dfe12981768ef3187444643b98bf638d21dbc3b7077241e23aec75d0bf617cc728475d9ca617d472f475b89fe17ec65647578d721aca399c52f01211cc616a850320c51cbe71a85f31c5d1c9e27583df07b51c6e01788d68313057c0c4471982de2e4238bc5f11a591c561bc88e08237057c08d471182de2172387c02f18d51c360b5904c8e1708a4398470182b6209236dc5f10f851b062b388988d7b057c5ef46ab887e40e234ec16f20451a461d38b648d1f2f9c1ec468b82d62eea33ec16b0ed919460178cbe86cb02441b241d58ea60752326c451090d18de3328dae85ff085417f42f786120bda159c61b056518761ba901e8b870aec4d54373804e170a169c00d06e5070e26a82d28383070c1b381c08c2717f467c4605875e35ba2eec4d5129916f63358d5481930af406445ab84461cba2cec031110d165e30085aa8b2319a484b45758cd22742072c16701c90bf619b82fc862b0c54818455f89c240aa1a1c343121d151e272875c85970b2c309454385961d5a29ec55b0eb514d6339824c8a6719cc12545078abe293227ec4eb093211f227dc267048d13de18b85570e5113c612684d3860e09e2264c17704a60944705448788a60e02226c5350b4a14ca1a6c48319590d2e44e87e8868f19b414f8248868b13442e786c2865b1544393432984460802182c2150c9d0bfe311864e85fb1bd417cc57b0e950bde37c82e685e716ec1b485bf06da42f2169c2b70d850ace0c2816302ca0db41ad805903da082455842b18322080a156d0570f3e1d7a130c87b0d0908760b4816316d2296c02e8bf283cb19ac25a847c837f10946ae418989aa1c020a3c0b7185504ee00b8bbc826b1b1c2f241338d8e179a094c5f31859046e15b84d521f904661b4836304e502460b18165021a34542dd836902d2058c0ac816506c616d40b380910232046c07c80f314c227d40998ac50eaa088422781350252186c09d834d028e0c8c39487391592238c47388df0a7a0be488f8b4b10521c5c32784d50cea17343698ac6827704a430d813502ca046408d80f902d2058c07989f502662b14227875502b20d8c2da81e50276269c456877b0a7a14e45648abf0e521cac3748aa88277046408d80f901e60794094813502ca05a40b189f502662b1422782210eaa059c53080910b760da40ac83630b6a0db42e6873d0e5236cc564853d05f2183441588750ef61bbc88f90c70e2e19d43698ac7056e17441598353155a2acc18e817b184a2ad414e81be825304d40b28119023603e40b4816301e627d40998ac5089e1d540b38a6101220d8c2da813b0e562b2429e8129069a1bfc1918db30c162aec0c484cf09a62afc1bd8ab883130564876412982ca046408d80f902c603cc0c48ab30b6a0d8c3958ac905f214f409a816913ea04cc562844f0eaa059c530809102b20db40f2882b223e1c6430686ef03ba05ec09441898236058c08c80f901e605942da83630e562b2417c853d026a05a44fa8133158a113c110875502ce29840ac82b10312079443a882d218e0c741598ab50d4a2b1a0f2c16502c6059c53084c909aa2b043518ac68313046408d80f902c6059c0b280f314c20ac42da83630e562b2417c853d026a05a44fa8133158a113c1108755127203ec0488b1902b20d3437f83231b6636d46db8353105a1814305861f0cfa208426488e115ba141a09dc13502ca046408d80f902d2058c07989f502662b1422782210eaa059c530809102b219d409d8ac90a7a0be438b88db0ef6133c26484d5157e2b0456386910d462acc1a682b10b2d04ee33a813502ca046408d80f902d2058c07989f502662b14227875502ce29840ac813b0d1e1a4c5638abf056e135429c8875218e1b142e684fc827716d41b18729026a059408c811b01f205a40b180f313ea04cc56282210eaa059c530809102b216fc1b6835b15660bcc158813b069a2fe4191860106a630843cd88eb0e721884558820700b21fcc01983f703c22aec01e86ee827716d41b183470e5104e637485ca826b046408d80f902ca058c07985ad06b6158c2b384fb09ee1594560834d157a06240b28119023603cc07c816306c616d409a82f905e62b2455985bd0e5504d608d811901f203cc0b181650ace0d342b28abd0c7a2ac418f861b02ce29842b18ac10d462b1c15b816913ea04cc562844f044216ec0ac85bf211a17342e78543157104ce08c811b01f203cc0b1816502d227d40b38a610266005c55c413382c605940b489f502ce29842788129802a2ab208dc119012205a40b1815902ca0d8c2df85b506da0d2c0948ab7142a04ec09a880d056e046c2c8844f08862d645a8865b027218dc355861b069a2cf43bf832d04260c14838411b8232)) (q (ReplayFast.packedGroup 6 0x42a61f88380a12f140c5f64ba182da009c5d0508783da3e72838d0711b81420e03f8110a0f3009c6e74be182d62f82619c377186521de0178876982f0ddc60b4b2582da2c9283bc3750ed921761bb885c8e230de4388507586ea420a385c45f0e151c063a787008f8718043e14d899b120e12605c16d181532063008c80984b17d46124ab38cd6221a220c02f15650bfe22082fe87db17fc1f64609916e1822839c0271c65239e141819d20c6239a838c0271c05418e1288e848ec7060c3b1817ea0bf002c7114af7805a388a07dc7e51d0903de0058e3481eb117c85640c589360a0c06280f501f603dc57b40c58506126c0b7907b0e2203143b54e0b8c022302635c16f18d531062758d5c973317bc2e546498cc231021dfc649077d2c2686a8b9917b90f0606a80d2877f40b48128bdd1c16062a1ddc49b07760efc1e08b08877705bc5ba83bb0e2130563008c14962f180458b40c58f5e03e406240f5893603d4237505990320b6282ac6b90bd536861418da0a09b08e411f483d82ba413211cc24f047220f2826c15f015d412626b86b2a07306040c181b103b140ce0158ddaa027116c80950318e9e1d44370502b8bd6404e119865aa00300c428087109fff17fc3cc47dd8cc21b1c34a46e38be61f7234dd04311a208f434d86e29fdf17cc7d44f879f5e17ec7d14f699f5e17dc7d54f63893613fc1fe90769ec31fb48974bf78a022fda7a7c0291bc13cde0158dcc9dcf08c40504e5fa0e611aa729c16d1d9539462fc8ed89c2717ec76e4e0b833643e23b1c24f03361d8a6dbc5f91f811926324862897432e848304db5804e37226d9c0d7018536c642f91249b5f14b40484dab83362e226c5cfc50bee3f026b7cf570bf63d826aac031005a39326a3cfb10bf63f1207fc13101fd34f67dd85f71f6d34b621c8fd29a5334a42fd85f9202534a680085f71ffd1dae0b7876a8e670b547e942e986b616d41b182e90e6534462fb8edc9a1b34342fd85f71dcd343677485f91de134262c0874a9a0f17f482f47df8fbe2c525f6c02d02622fb483d4be397c61aba681c55906d533fe30083dc99fb00bc71146998cc21a6267cc5f31fad1a663638698824b04941b54cd18d8e1aba34bc6c7030613de34c84f70d2d32fe0c089b304e5322612a8be4907b20f40c647e782de1f9c6444ca3805e38aa644c2830e32368c0c64b0582da2c12640c5fd1f6d31ee2fa8fba8d371c1c34d4c7785aa3d32639c60120bd1a6e127869a98e3067c58a4c6b8506328a630c1ed00dd30f618382729877214c0f685f11a221fa23b5c2830ed530e6139817c986b095438c434b8be20d2a568c0d715a130ce2fc888c985f035c0584c2d80623e52614c0311f71309e6128fb496e717d45b94b718bea2dc2214c4b50b21105e2148417047530962fc8fce9833044c0594c178bf2171a60ac52907b5304e3f6818c980f0c5c37e4bf98bea3a1a5f9c16b1cf12fb63df80fe90a70a0c830440990a610225f3c2d51f5d2f8e359833d173d2f860e78c5697bf0e8c06b81a300452efe241846c977b00c41ff8af51b152e4615f86d297170cd40a9487787fe21dc4584b8582d60ef21a5c64b06950ef624d83750b8e20e442f8ab908de0ef43b74ad982de2b625c1c7550ea6175a57bcaf7047d22d624d88b496e717c47db4b718be23e1a5b7c7510ea61a023b2c37507fe1d925b6c15d02be02b25b5d0c703852da61ba9033156d2d961ba869d07fe21248834b63909226a25aecabf034e1e0c3ed8b1490ff035c43f4b5b90722ada5acc2511d0d2d5e1fc90488fcb2bc40cf87e5209e2c525aac73d0e092d4e1f786fa96a3009c7094b4f84ba3fba57ccaf90d6d0ab6014816b04ba0ab23b4c16f06ea1da25a6cab720ea24aa401c79f100521a643d886895b300b456c4b49890624aa5a3c25304a23a425a2c17916873dd40e78dd696831e5482a8af080d31e440344b3d901208f2595d11d16292c961ba8c12963717c43b74b178a520f7258ac25102ed2c4e1288b1185062c3e0ce8b0da23a05da582c02d0edd2c0678c85f31e252bfe35c85da95cb20e45724afb86ea44b2572c47f15c92bc60cf8af095f31cb43154af79a52201257ac37520452bce275906280d7021c0354af185060632577c24f02ed203e41d8861101d2b8624d8ae1156d2bb67cd85f11f392bae7a781a31e6d2ba657485f10bee3d92574cf630be63da2573c19f1a9d26f64de8bdc95cb31d41bf40f590b22e0c3d680f501892b8683a846e95bf09742418ad095bb09540584ad9800a36c4430846c90e319f44384ad598ba353a568c0b11a7a353a431c49b06ea218a567c4dd01c12b261d19113157d2b1e0d38a15957e28546a74ac58be23efa1a5c62906964502561c5f11f552b0614e86b2957f0e8c0d38b889573126c1c84643a1c2190a078c0f101651da63b4892a956f126c1c74ab58b4a16bc25f455d809e014c2ae90f4956700c470a4ab1a09e06740bb4aa5831a006c0614235845e08d40294a89809e31ec02a4a7b861e0772535c2c50da5296e16180e2943b0c1c29a49ab86220c3c4d58a1c949f0a340cc4a4d911e1a1250ec36106220c3c050804e942b1e243f04a0f836e0662505c29d0331222e71485f51c5d1f7638486e28c3305e430c888b0fb9280619c853482e705cc34049d190760e3a4d5c05508ba) (ReplayFast.packedGroup 6 0x24ca0b7c1b502da05bc72980071c46452c14684b71eda12cc2548499008619cc58c85c5217a123411d83ad07020f7c1f586511edd0a3e021914b0ce62c6423f90bc851b06d40b78e5302da05ac79a804322962c6414781f58086452c339847911522c6412081f50afa041c19a913e83eb22fc27180d282df05b40b581b51e6a010c8a58673163205bc24c912303ea0a3435941f58086452c0b6816b036a3cd4891867302de126423c88a9016a2c64366829722161adc13390b1066e0bf489490a703ea195489542978086452c0b6816b036a3cd48918b19051b0a6c1208287a29206020d6c2bb030105be0b6816b036a3cd48a58043224605bc13d829b048206b425a86a71eda0a341c788370f5e0a1c061428d82da05ac79a8b19073a45242f541ad836a05b40b58f350086452c3399123016a06b435786cd213a24b4143c0d71cf906b605a8043229622a44448955036a05b433985cb0df23dec275816f04f60b342e680010b8a1cb435282fd0dca27242ff86391196234c7ba8f6f136e1eb442383c907c215cc06183e30d7905be0b6816b036a3cd48a580430ce6172c885826904ce3de40b788a90df20cb47bd89cb0e123dd20b7c04302da05ac0da8f352296442c13386730b96448c05a85cd01c612c40fa828d214e05bc35885e70de619543a5416f836a05b4021914b02d63cd4891910b0b9a02d407181f5051a39f41348f79049e1ae4351816f1112255c23f8683116e1e9c617416f836a05b4021914b02d63cd4891910b04ce429c1068e7d0b9a05bc06b8919126e245c49082ab035a0cbc143428d82da06d40218e7d06360b7c19a83331e0e0a3409880d7122d0a1e4c38286851b05b40da8e7d01ae05ac0b68919123a248410882ab035a07bc3fd87f083eb05b40da804302d63cd48a5910b1cfa099c89185cd0ce62c640dc817b03fa0c6c19b82df066a0ccc06b86b11e0e246c48e8937122e178c2ef820f0262249449781ef089618843fd88a30c9d06d6021914b163205ac161828d05a607d40d981b5001a3b0433c81fd052e14d416f833500123bd470d8131122e035c5f94679844e010a154c679126107d60218b1912a60a340fa81fd044f0a7450e8ab283eb2f0c161816b06c2457411181f703ea08a4113910521d23d2c3e1816b1e9a3d1c154870912d223da3e1c16b1c363d2479f840700862c643e18f4722a2082c4bb515d9416010a5e1c04312a60a3458c817f030201f45054953852e254c29a42d3a2960b4c0218bc3035e45741118a0aa2bb2f0c0d7817e92d324cc00a8968a2a31c9439585110aae255a5e1c28d0086123c14680430ce62c6414e8ab30d6214d4133833703f9123e559855f04d22f0c56642d3a2960a340218b1905a60a74559848f0a6a0c1c0fe81c712a70ccc0cc448f86c20d64021816b0b8a0a7455985350abe00240088957159a386c79f84eb093221dc7a080810a4a0baa169c16b1e8a452c14680430ce62c642e2829d15661ac435985350e5a126425c84a7096a0c1c19b8f3f03fa002470d834307460e3c41888350f022274169819903ce07dc7a484070c550b4e0b580091c362c640cd8225045608c401088f10112373c169805308a24402193c0111e7d0aa63928953091e1ca2146c2c3008619cc146910b05520034021826317e605ac16082c51d820c9c0b58f4500223cfc06b83a31262246449285d10762117c497432782d6010c1318ec11e8a2fcc16082c5051a035c49889190baa249426c86b28553010c146910b04c62fcc16082c505520d7c1b38357058619cc0b5816d0b9a003476080d70012248448c81dd1236085c0d687f110221acc0b7816d09620a1c0ab8327122d0b0e0219151051a0b0c885515b89ba138c23c5151801a037a8a5c04302d63d0c8a8826704d2098c0b68f711632452c0d781b303fa0a5c3369159a2aa455e19b824ca2ab19b4358911d09b629aa8a5c04302da3dc414e804302d63d0c8a882632296037c133816d1ee22c640cc866d049a0ccc03e81fd12f208a411381f71f7a24247e091538c963efa8a8c16d1ee2453e021914d8cda221a8a5c16d001a3dc28a4cb270305451e0218b1916bd451611880a2980b188c17f82151809450626b8557047544fe0a9800702a944f616e88c890ab0ed429d882b10de1432400c80110a910361c4840c9803187c3278c010e71433e86782a6a2770ed4286446788ce142a52fc04714bd304e3be8c12a21b08ac88651398ab2125a89ac311025944ce18889d4891f123c876513186560512896c3790ed90a3e88585330302060c1478299164d44ae1d685e8a25315342bd823aa17f07dc0da819881ff00b407f4d9b9b3611b277dd0bf1e0a3bf427f8efaa17f42fc28285031ead255e339847a90cf219c4ab51278a9e0f34298512384c60a44885511f853e1ada4c5c7f909720a7c1a3905b01a5241e4aa898b00ba241a88ec66d053a1ada226c5331192113288cc10922270cec126510b8ce6092287ec5890e9543e62ac90f4a1ef0d8487a4b5f8cce09a41248b5f049543ce33290bd08f143b6332847aa1d31b1c3308009032e064c35881330c6a0d041148206a1bb06cc0c045ab836625e42d58198a1b3014422b807506d5255e26b8956871b0e8c1c650d58a9a135c2bb823aa17b42f41c14c5b84f6316a869c2511cf942f61c2898f08f5))) (q (q (ReplayFast.packedGroup 6 0x45f642a9834e068c68f428f8002315a143c001212d05b60b4816302d906b6084852e83530d8c1b681e082df00043b6416d967e05b45208065142d05b60b481630f2502c605885ad02c605941b185b506b605ac0b6866f05ce236a0b6c5ad02c605942da852d0a561bdc084416b8b7616b40b183630b7e0d6c04882ef05c902c62dd85ad02c60d8c2df85b506b619c4339852b01220bbc1754043902e1b0a000c16d02d6010c0d48f350162000413181ac800300040d4804301620a7c14d816d02d63cd458c8287219d00060d4804301620a7c729827b02da05ac79a816f0002093c13482411ef2120c06f8c2f01ae1e843cf89230f5a215c05f846d025e13ac07c81111e0d07d65a4832d10ad02c60b681a902de000402185c503ea1ae43528f6d07c63de4241828f049e0aa445988b70cda40b43d3884710be02c42358b4901aa126472980d3049a001c19a8e230e363dbc2e581410bfe43f435b46e584560712352c16d02d606a479a804316322d7c0fa816d02d606a479a800108ca2fec32f867987060b0c1c0465f97f6151c1d58a6b03010aa60b6816b03523cd4021824f04d21a0c7bc41f5808619b432f81f50d661ac425e84ab0cf20b34000816f035205b47bc8483093211ac42b879f10b6233c729872d0b8a172c37980e11ef6035c61782a90dc119e6842804283eb06a40b68f6d000205bc0d4816d0cbe3de424180430cda1acc24c846b10b240b41c7839d03e9197e021866d02da05ac0d490651e69174635886f30a870cdc17544a98cce41921f1c16d02d606a48a38f3485a70eac0e241f5800211941c182d3070106a60218b1903522d7c00881f486370b1c07141f587c602d418d80430352199c0fa84a90b021ac432f85430ba1197e18d81a90086199c0fa84a90b021ac436385a70b520ec22e8c16b07c60c6c0d480430cce07d425485810d621b1c7a28f3f11f205ba254c3e3016a0c6c0008465097e16dc26c831b16320d721f1c16b07c30034760431b808606a433381f502de00040b5800d002209247608f3f04ca035c24d80df125906a60b7800102d606a47a58483001a3b0418d801101ae3cfc24d89c3125a0cbe27180e0863712640b581a9001a3b04000816f1e96120c23581f510ae1e7c617824f051d0b4e26b82c38aaa125a0d4c04304b606a48a7428f80860a363368248835307d40218b1904ce06a40d981af22aa07f433691568353010c0fa8b190cda282c12683330351096e0d88263030107d614e8042836b21643d68db283571ec46d9416f808605b473e829d035605b473e80430cda2fcc0b7826922b206cc0cc8333049906ae5f9816d1cfa2c64021816f04ce098c0fe81af033206a603e817e82df05b48a78e7c80e70e8c2ed8aab071d0006021914b02da05ac0da8f35224600040d5914b00860a7c25c81f50a6900060398043229619cc0d482c302da06d4021816b1e6a452c8858e7d04ce093c29a8e530ce600042e2816f115211e4275888921be11fc245825b051a0e041ef83eb1ede30bc1e488430f450a360b683a71eda0a3406b8921017a245a12dcb1904760bb428e82ea82df05b40da8e7d049e0a3c0b7839d093205b40da914b185e1e84816838f04b505be0b681b502de3dcc8a580d7124a0e8c12dc4b51ed906a60da8e5302da05bc7b98043229606a473e825b1152255c24c84b508fe3db40d5824f11f20a361ce838f065a20c212dd14b1632096c2388d8884b705b40da81a91cfa394c0b78043229619cc23c863709161b4c0d5824104b60e741278043229619cc23c847f02da06d40b78f7301ae30bc49889230f420a343c1845f17121744497425ba296010c3398479091605b40da816f1ee60e0406b8931124a248c2e7828d08b624ba0d5c16d02d606d479a80732296010c58c82870a6506a6021914b0ce60b0a039d14b008619cc039915b01cd01ce021914b022e06d4039898b1ca501ce0b681b500e639f208bc673066a444a039c35906aa05b40da816f1ee605ac79a8043229619cc06b81c5123201cc4768019124a338c7ba91510cbe3de449989090e12192c7bd8f7705c21d0c46485fd216d021e16f911880e705b40da816f1ee606a40d5835906360b4c02c808702da06d40b78f731a6605ac79a8d3700862c645af8f7900e2002c0398075122e3db448e89270ae60e8c0f7801f0ffe1fec3c387d510461e94898811704b602b2169ca5d014224bc23085d3124905be0b6816b036a3cd4021914b0ce605bc125824d04c6099c73e832f1eda003c0058e530586388c06b82d306b20ce419d891d122e019402e8927172623b2169c16d02d63cd458c90a703720b4c0bf88ed03b202246eb432f836a05b4021816b1e6a452c0b78e7d0ce6092c1338263049e09342e68b19065e429c0dc82d302fe076403e822f1bae0f8424c88a908f211fc82d890907c6001c0668e2311e209d447943e3870e394c00980d7185e0164491891d11da24643d0831f180a006441943e1836a05b4021816b1e6a452c339816f0496098c13390a7037205fc1178b1900fa0b4c73e824d07c60b0c1f043e382da001c06680d1120e388a1f0ce5301ae24b435385e6865f010c8a5867302de350a196c79f185d0b4e0dc89048587456c84e42978f660e3a146c1b50086452c3398b1902da22a423c912905da24dc7bd88d50db2) (ReplayFast.packedGroup 6 0x23040b48363124e02c42ae49278b7e16d4490c3f70701236e08c84b90cd611f4335838107a2172a11fc921203608fc16680910a46236c1288cf105aa334a46dc36906c60db41ad8d2f05aa343a460c119046e1fba08cc1191ac10bde0ce8870823324c4460892f06ea08dc0b1816506b624dc084810b059a30c408c892712a633640c182f72166236a4a9c9211899249e12a8926823308dc08c4937846e0ba2498cd79118323040b181650cc20424085893112671be42e54931846e236a47cd11b0ec1230611b88c085d30ba404088f8856734ec6ca85ad02d205942df836d06b632e421b820903da0acc4fd805f15c524be0078d5291832304174492d87560e0a493c16302ca120c084810b059a2bca492c00510c124860b7880891b7331417448c19182180447c42e98b5a0ba2312c00513a105b6058817f02da10ac0b185ad0b6a0594179810b0a5604242df80b102d2013c7ed816b030609a4120862508e20e123cdc0050f35221e358862d0bc918963598547070116ae0b4816300ca0224521406582d2058c2d58625110e00fc5098065144d221e0b4816302ca27ec03289f48c4b058c0b2803d00be00ec55745ab85ce00ec49042e782d20594519803f140d05ae33682e6816302c4004816b016242841b485ab0856236c492866d053a123c84488870d6205ec31d8a0a8b5718948508c4702d6249c058816902c605941b185bf06da065c21582f311b6042c84484eb0bde16ac31d81e11a4e4474028839d09320f7c6ac8cb1079221046a9902d07fe0e2a312d0a1016206cc0b58a0b02db10ac46d416b816242840b4816506c616fc1b6835b125a081c0b681b31232282c17388db02d6078432d80510bce349c353837b08f105b60b68927125a18920b6c36d06b6249c496820702da354a312c5bf06da19742dd83b10b5a10bc65e8cc31996331c65c83a30c4924b600480b0924f004405842e78cd619a417349258b5a058c0b285b505e614ac085432986520f2a48ec0d719d124660d9819882db359c2dd85ad0b7e0e1c1d18431076205b248bc9191b1a245c6ca491987fe101c6cf421d81721bda0d4c9191ae502c60d480071a6a02c46a980b11ab2249447b816302ca0d8c1b6892709d608740848cf7123a1c4c6bf85fb203e21241e483df1a0a078210ec927043a16b42da82f31a0e14b2493c21d02c605941b1835b0122042c172909f05e5247616684eb123a358464d8d4a924b058c0b28c3102163112491c01b0032279a490c16302ca2b8c02e8abc8ca32f742f1c00510750ca642187fe835302c42d685bf08620d6c194836902d2058c0b2836306da059c6ac90a71aa632c41ff85e3143627ac0d480511ada0f7c2fa87cd0ca2441c24c80b9108233dc81280d304f6006c0c6487387020e7483a45e382c60d8c1b6816710e607840b4816500a235b41ef85f5002e1f3210ec5ad0b7e02c42178ccd06da05a40b2836303c201441ef836d06b6080c2d685bf085e0da40b4836302ce35646b990a71aa632c42fc891703da1f3454e8017148902c62f180b105e6087484f8d728bc702c417988f90cde425410e8d7285e716b41b185b506b6178a058c2f31a6a02c402c8c470b7616b40b4816302ca0d8c2df836d0cda078402882ef0b960f7c27585ef20963562058c21d1ae61fbc17385fd0b9602c40d442e78b5a0d8c2da835b05ce14ac04848f98b5a0d8c2da835b11f11fbe0b1816506c60d6c3898b028bc70bac2988090843b0874179c00b196108761b6835b0c36080c2d685bf00b210d43f785e305e6248c048821d05c62482169c36906da0b4c671865e924716b40b181650b6a2474084852c85e719b485084b5073622a41d585cb05e61bc4671865f0d5d178e3f7866d0b5a16fc30d8059086a42840b181650b6a0d6c3a58923096a0e6c35b86af115214c408482410302178c179492386b616b430d85bf00b210d41b682030b6a14ac10e8d591ac213fc6bf47ef91b616b42df861b00b210d4334800f06d20d6c1538923096a05ae2e585ad02c605941b185b506da07840b587ef0a59248e33485bb06d20e6c35b86b307561b4c46086f30de2024246dc5ad02c605941b185b506b60b9c46d8090924335646b085011a2924762d685b50a5a0b8c295491b86d20d8c1b6835b123524662d685bf0c36016421a836d06b6080c1b483631ab2429c20081ed1231246e0f690a6923305a40b38a9d148a00545bf421d82d2058c524821c922f0ff42008cb892130ffc5ee490788e20242482c37906ee366247cc2e51b5d23de1ba83771b1900060008c128efb00043be48f3800244b21c6c00107191de600087788eb700043ad48f1800230ca476c0011635234e0008c16919700045de43bd80020ef2464c001204522fe00090368ecb00043b248b380022bea451c00115e922360008b689113000483b485d80022172431c00110c50d36000834c8253000409443b780020eda3b7c0010edd1c3e000870e910b00046cb4883800232b242dc0011ad11c5e0008716907f000441f483380022eea36dc0010db51c5600087148ecf00043b34817800232a23b0c0010ec11d7e000875e8fff000482047f1800241ea3e1c00111191e8e00090528f270004441476d800240a22e3c0010b8d1d0e0008884800b000400246f780022dd2352c00118211716203839087c7)) (q (ReplayFast.packedGroup 6 0x78432d83cb06522a0453b8a791506178e01c862119490f2e2df836d0cb605a40b389ef13ca27cc4f389f10c4218346d6432986c605940b487f506da07841ad820702ce318c01c8a9100bb017465842e982ca05a43fa816306c60db40b389ed14fe29cc54f81e100ba0ba454c42ef87560e6c1e68380848300e464c40659aa601940b281690fea002c65a87bd14860242032c0650122058c0b282ef048230dc8408713001636443888d8485df01941778329188e1ef467543298122432425a8ce485df02c4032809106520ddc482852705dd0ca603283291aa6311c04883cb196e1c44660842f896a43221e5cd59110a10ac6b942ef92ee2474177432992ee311c0328091221209ec40b40659a02354c0328d5885df02442dd85ad02d2058c0b285bf02ce0bbc53989ed153200e464f4065988e0ddc002884901620db41ad8cb11afe17ec1e583c907f2286c03242e98072322a169c5e301210ab61ca8380848302c464141ad96e6309a048c36906c60ab433681ad05d2024425a88a90c6e090413c89330a65090625a842b115223640a0866d0b5a16fc84486f10d5e0b4c4ed839a81230ab40d682e902820da41b188f706523114058824107c609e4048817f0df2066c29a827b053a23e452943e38cda18dc248847b0df21bb452a8534848316b415681ad05d205042df83290bfa10bc62288f702d2058c1b6835b22162acc13d820314a605bc04287ed1962246c80e409185d20ab44ab8491065206b404886f3028202c4336818302fe090435885470702320c5224329a1120ab2174cd151ac20ab40d68141035a16b42da852d188a10ac6ac83790a020ba41fc8d730bf20ca2174cccd06f225dc04882cd0a020f8c65841ad86c60d6c17481ac85e71fbc55c42e986c60d6c4e582ad0cda0d8c1ad82e9053a4442174c35b0b5a0ab42da853114921d2c0b281690fea19b41b182eb0a6a09ec69a82f30bda24dc17485cb07a633322f6c5330cda422425a83d3159a1abc1cd83ab0abd0bce4bb816302ca059c1798375122a24e405c8943096a035c67242f3855a0d6c1b182eb0a66093c61887f10f4a337c634897685d30dd44fd42e58bfe172a156c2e90cd6172c0b4816506c60db41ad82e501220ab43fa83d10bfe0f4c0f08ccd11810ab60588c8305d20d8c1ad82e5012219ac2e582f30b7e3f6c37880b10b760da41c08385206a11fc2f68273219a060c36983ab11ee34541b4836306da0d6c64c8d231af20ab48514a558d4e1a52529c36906c60db41ad90a682db172c2ff816c949317fc8444a458b7e16d404083f6948726dc6b04a3381ae1fc43d280ac944f17c42e34a258be6171a510c9e9143a00ec50fc03f13c928760b4816502ce27a4532803d13c12366334911d053a236250cc49b0ded284e50c8a1293d305940b389e914dd286e008820093d305a40b38a95007227a250cc16902c6059450d8abb0072286250dc16902c6059401f803d13e91e6e27f879a835b0bac0d64a1382d2058c0b28b37155e00ec5094a1782d205945298bcf00722c1a504c16502ce299401d8a9493f732646588ba11ae506b604885ad02c605942da81ac93a3126c3de48c1840e23024e5c2eb012127263f187c2938701043c787fe936f14942f149878162013a4bbc0d119ed25a633486b292ab17c458448b9805617d445c49318bea34a2483d04f1a9d2106014816e856700b430e41eb86ea24bc0c541198802036e2fc8bf681a3034448380b119063262068c0071962046448380b101a202d41b4816902c605640b2836306da0d6c0b3800d040206f464290a71a4606740448a2513ee278c5088a21143e14fc18080ed0ad2083c0f58c2b0286036c68e4119920e02c4068816302ca05fc42081b30232003c003810b19060bcc84f8931056624de68c8ce5022a3272498c0071962241c058816302ce060c06880910232090406984990e1e3562420c907016205fc1b4836d001a0712154c841055234fa483c11901a202441ad836302c60594085814105d521060ce81a31a550346420811906c60d6c4838673001e149429182eb049a354c068852506b60d8c29182eb0a662b3423f824f186205a40b283751a2a1fd464c8cdf20ae1e7c3af492f82de1fb2483c16702c604644838499053e034a48dc91b1ae5241e6b08c3111b713ac3dec3790f79235e5048a35007e2952460ccb10b563262420c1190b5a058c0b285b5108214b4840852a9083356400780b10232003461884eb06d205a40b183630b7e0db41ad81671aa6429c00388d7040232c41ff8065078a236c4208499205a40940698bdd04f6063400c801b13d501960b4816507be019402b8c988fdf40b43a141198232352a3dec92508dd03f607e87bd0ffd046600781191aa51f7e0b78ca08bc7058c0b2810a87170dd41ff823f8bc60e2a0d4c2510fbd046608c88c102c6059c0038907125e24c423880d304f6003423985cb06f605a40b2805108e230c411b836306d2124413983750b5a0db43f781a9221e07840c1823e8353148c21586f1219a151c0d44931823208dc1b1835b01221fbc172462586ea1892483c11911820dd40b4816302ca329c497849106f6333c483880902de30c4028810b1925241e12a811902c6059c63e823d04f60b3448380d2925f1fe408c492789321c3a46dc3ff116240fc1e248c191b6) (q (ReplayFast.packedGroup 6 0x12861b08313062e0c64569830d174a03ac19087d50fa221ac2638545175a02f427184df15262e9c05c8389094102f618b831306322b4c29f8bb10a6e02f40b147d5828a016402f80a11451029e0ae88e311d2423c3ea877b02420514221803300b2029a05ec317061a0c4c5d2832106322b4c07585770af62ebc5dc891b0e7623a43ea8143016a02f405c8ba3129a2a4a48dc31706260d8448bc61b0c3e196c5d9490f82862a9c3a9815d121e20a426a891581ce2a4a487c43f087a2e9c1bd8ba8920b02d418b830d06262e9419081430f9e423c3ba8aa70b6e10ec2d8831915a605741788549024200ec514846308c2115c5d98ba717561d543558829175e13445da868d0972125a0aac0eb01e62ccc5d8857d02a923f617887cf211e04840198317062611fc052835f06c2039c2db80a291f32e9419080eb06be050c05a80de81571114415908f024200cc01d80a7813e28a2052c0a51526029c5d640a58156029454b47d782b6110c02f85730fad0cd619a815691ef155446dc45902c5012e22e804a816f236c05b8a8d017a2a2a05bc0b701722e1a46dcb2914ea02ec591440d8ad6103246cc15f09aa1dea46bcf3f1f52073c6ed48c19f4e3ea43258faa913f19ac258847c90cf07b471a4855860e0ccc0ac484589fe1d9a40bc48b02c51ef622983b08f6b0f640b383da8e2717fc388c3f103f90b9e24882e68df300a45a846f388a6058a377cf91034e3cea353caeb033a069c7bf4415882a058a348c3770edd07ae0ce81ea8d1f14541ed465d9cee094479246439d5609447f246138c2609445a746139d32094c75945eda15e04822f1c61b0e7116fe6e681cf1e2516ee2b2843d10a916d605085b500f201ec59845b5967201dc5ce444f842a2f4209dc4c10b4e16dc0af8499027602940538bb1174a2eb45d9856301e613843aa85a30f960484019844e827713042db813b17ae16ec3aa80a1014600cc455856f0ad62cec03c8bd2827713042db815f0ac616d444f85a300661f2c05187b9027628b22dac755178203cc0878cd4889f057c05185b5089e16ec29f85630b7e1d4c415908f0bc602945d380171451178e0ea80b50172047c07481530ddd16fe5e68017147516ee5e48017146d113e2dd8bcb089e28ba2ddc017089628e22dacbc7002e28d2154c5790a9a122c154816302ce3502083c98b0972024408388a88b5b15f42c188a88b5717dc4224439900a216463f44178cd217f45aa43f788a20f2e1d6838086e315fc1c0845103b50db61c083f303b50da627f883e86c710e463d8d2c85df0bbc23c435d8b6e16a40058007097d0d6e83e83908653114c22f8612807f00fc5af42ef807e42f2176c03f22810ba601f886685cf00fc87942d3807e44a215ec03f21a90ad601f9038855300fc20b428b807e40820ecc03f03b109de01f8d7484eb00fc4c7425f807e3622120c03f11f908ee01f8b26843b00fc5f74209807e2fa2100c03f0d2107f601f868e80fb00fc03e41db807e0d720b6c03f05d905ae01f828a82d300fc13b4167807e09d20b2c03f2201058e01f823a82b300fc0fe413f805e001209ec03f0cd60f747f1847d0842243a084c03f01a20f641ee837b21aa0e6a058c03f01a202c484540d187d60f62058d0d507b9024614f90848097012c81340658a021d9a02ec2bd01cd013e2fc883e807f05940b4805d0b6a00fc2df83f7012226dc6b0816712ee126c03288db05a500fe0848cb119320824084809101a216ec2d6836306da00fc4db82d3097e13ac0f0804f00ca25dc50982a900be0874120403f92ee16b40b4815902ca16fc1b6835b016210c450981db0b5604fc09e891700be080430d8163016e0aa40b5816d007e28c44fc8a2b087a152435386ad1476097c3a984d5189e1cea01fc2a9142625dc0b180b702d205640b2803f140a292c18081910d4e1ab45118a5714b20ad410b875321d500fe1b4816902b205941b1803f13fe064435386ad053a27dc506825f04de0ad410b87530e7627f447582fb18410aa64bb8a1302c602e40b4816511ad08261c38167809e13ac169416382d2059c4f48a1f14390426048816302ca042c08484eb02d2058c10483f9010a079c64c80b102d2059c5098a2112ee013c1ba806502de1fb400480b7203a34d2104c0b102d2059c64c8a1304122882120c9e9007a2822104c04f12ee019410e41db82ca285c173803d00762b5a084c97701220b4c275804f0c2e33341fc89b70212126c6b04109809e1bdc032cc3105a501763fa8986809f01946a9897700ba02e40088109002205a41b4816302ca0db40588371038a05fc02782a914222ab41208b1e8213126400582e9001605944bb80b9093202440b1836d06b6082408482ef021504261b68369038a05940b487f50122058c1b1810b02120bf43da85bf06da19741b481c502d2058c0b283630552076c5088b21165e2ab459685e3163d0176005805d01620dc400880b106da0d6c100832886e305a40b285bf0b6a0eac02789208653059c0b4836902ca0db40e2804f02fe0aa453189e3150a2a1c855803916ed017600584990122058c0b282e900ba0422174c5bf06da0d6c20e85ff073600441d582010c8501760b281690016059c0b1836d06b6081c174832914c2278402e8a6686530bf41b6835b040e05940b487f502c60d8c2df816706e2) (ReplayFast.packedGroup 6 0x2eac0718bb1014e155c176816302472ebc271813b1525038e2a881630aa202f431f85fd0bca1b4439140bd8aa21bac09a8722814f2eb4265844b02ba03cc2b2877b0b4622b43e58c23134e04845bd8a2900664512051c09f021a0c5c1898071174e0c64569815d061a2e941af80a3176a13440538bb9028e186c31686350c662e6c5d5843f0272048c5d781551762159405e85a316661f2c3dc80a50197032c07141558aa21bac3cc8722824710fc2b5882910a2103402c8061024504e618b8313014e2ee40a385570c5a2aa439186e70b95048e52e8a28815711140ae80f30dba16ec2b380ab1756168c02c87cb0eea05140908b33007601e451440a7862e0c4c0388ba701462ed4268809f06322b4c0ae830d174a029c0b1855b0aae154409140a78e5a028c04f8313014e051c09c86990cc20bb4357414786c2196a09cc5cd0b5e0c5c1868313174a0c8c3968bb50c361c8c36a90cd0e6a13744728b6b1525028e1b090e106c2027c18b831301462ee409c85cb0cb6186c31785fd175615c418b830d06262e94191809f06322b4c36686c70e76058c46e88e30ab62ec44378ba901e61b7489d4139862e0c4c04f80a3177201c45d3831915a605741868ba50d9a1a840b18baf0ab6155c2a884c502472ea45d68bb1088a1b02051c6cd0145043618983170eaa1d3c3a98bb317722ed405186cd014d03763738138814f0d8487040a386aa058c38f874b0c5a1a7c2e5409f86260c5c1868ba506322b4c0a385a70ac216940388ba702ba0bc41b080a7145203745998321013e23ac051810d0b4610fc2258bab176605942bc8bb91762196c36e85e2821b0c4c18b830d174a0c6456981470b4e16945d3874f177205942bd8581175604345d783890736346a051c561062e0c341898ba5098a2ebc2bb85810145027e17883610f961dd409081450066016404f40dd828e057406e40a786260c5c0388ba706be029a06ec57d0b12161c2c18bb117722eac5d786dd0e9e0c8c355881f05b1029e2d3808d802e2452038c319062e0c4c569830d174a0d7c17884f500e228a40468163028e029c08f812100762ea4073837b0149029e5d28ad302c6051c2b087c111be21b405380dd16660c8402f8bab02ca15e4051cbb901462ec206ec5610afa16242c38bb117722eac19184a0814f1f0455388df174a2b4c0a38561028a2ccc2be858917622ee419180a38dba1cda046c313062e01c4514831915a60c345d282f106aa169c26084e509b2139c0538bb5175e2a4c15b808d011e047c3e2877701ba150405a81571665023e0748154811b0c4c18b84e7152613945da82b70ea613645d7831915a6029c26085a702ba0c345d2835f05e20d841aa8059014600ec046808f1752048c08f87b901d203ac5d88b3302a602d40ea856b0ada2eac5dc86eb224d048e3e287b7211e1ddc1a9882b0a820c7c2b5808396662e6c0418baa8147139c549801516f613945da82b709b22ebc05384c102461f043e287c70ff61ddc5b380dd0fe602ec5d98ba30bc225640e2897d1736061430d831f042607ca038c319062e0c4c569815d061a2e94178836109f22a4c03884c109ca13640538bb5175e1d4c15b80a3014200cc09187c50f6e1f2c3bb8541166601dc03c8b9b17560c7c227856b06a62ecc2d18211087a2dec5d485e12169051e07580f3166615f45d8407186c2028c27a81630ac20c4c18b84f915260c64569830d174a0d7c178836106aa0284003800900e201548678b3306f62e8c0758321014a051a0a2c321028913e61af84e701cd13d618c831706262b4c1868ba506be0bc41b083550b4a16bc2ad871f0aae15445d880f30286423c27a8055014513d65698ba901b22e945d880f3175a057402b8a29007611240738a931b7e371c64684cf0dba20ac5dc84f509f21d2c6e28dc30bfe1d320a1c11f01b3039c05240a789be139c0524075862e0c4c04580a717560c6456983610a6e151429f8bad176215e40b184e309be2a4c5d38017145201d4050408b862e0c341898ba506420c6456980eb06aa16a42db808b0a9214fc5d48bb102d6117422d8451174e28a45d98bab0b9e017c0a287d31696269c30d861f17721bac3a5408b88760c5c1868313174a0c6456980eb0ea605741af8707017a022c553882909a2131c26a8ba7175e2a4c22c80e3120a2ea2045c43b0b622e9419080eb0ea605740a2808b211e20ac26884c7174e2ebc0b484611756017c514408b974a0c840758145028610ec05e847f0ea625b41788121023e009c47c816f152622dc0c484d501b2236404588c51452118c2308bb3174e173c34286c4817b2e94075875302ba0bc45d684cd1056168c8478775023e23e405240a7862e0c341898ba506420c6456980eb06c202f405387c1154e1f52250c6dd0e72100428640bd86260c5c2508baf06322b4c2a280bd09ae2eb2053c313062e12845d7830d174a0c8418c8ad301d61d4c1af82f1023e029c5d680a5099a038c47c80b511fa1f5c51440a786260c5c2508baf061a2e94190831915a603ac3a9835f057a135c1768bb10b022ee405384d51526038c05a890e814f0c5c1868313174a1b74190831915a603ac1788361014e245c39c44a1862e0c341898ba506420c6456980eb0ea605741788361098e1f543e78aa7211e128409088290066110c3e8c0a31451)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4848658bae80f70d541898317061a2e9418c8ad300e210ec2d485b70eaa01d45d8807b177203cc29f85b102ba118422b8ba7175613442e783b50ef620a42dd88ad10da1b5417f85090e962e6c232863b1552125a04fc75502ba00ec09085b3211e01644158fdd09aa2a4a041c317062601ec5dc807500e21a34351869f0b6e16c423e849680f70c5c1868313174a0c645698075176203cc29f80710b6e16c419186dd0ace01ec5da868d0e6e238c437850b08ca125a03dc567062e0c341898ba50dba0c8c18c8ad30a7e1d54038843b02ba0d7c0458b330e6e23a43bd88d9098e2a4c0658bae80eb01c42db85b106320c5c1898ad3061a2e9403a8bb500f61b5438e86eb17720c8c04f8ba90a92020c5d78471092d027e21d845d08b211445148ba7175608842e78571180101ee03885b10e4601c42d485b100f61244295407b80f60f44554407b862e0c4c03a8bb500e216dc2d485b106322b4c1af83551752152403d8689013e11c429580a3177202942c784d501162a4c0638b32814b0c5c1868313174a0c8c18c8ad3175215243aa80710876057455483d3175615c487840a39ffe1d2a04fc31706262ed43aa80710b6e16a421d830d174a0bc41aa8baf01062ee43a586b30f3218e431d8bab173615ac18f82150116062459980c91525020e263875500e210ec2d88319062e0c4c569815d061a2e94191856d03e643bc2e7861f174e114c5d5407b80e216c4391407580e216c4346807b0e4501c6189831706322b4c03885450a7e2eb45d88075176a1a3446e807b8dda42ca03ac317061a0c4c5d2807b17720c8c18c8ad300e214fc5d88545175a15245d4859b0b1a14dc178836106aa01d4599857d02c6137c2718a93013e2ecc85a80830b9a1b541e181c2813f0adc5d38ba50646173c1a2811b1176088410a88df14522e6c84980772229020e14588dc80f70c5c189831915a601c429f8bb10a8a2eb41aa857b05a61bac26f84e109c61d2c5d38bb5152601ec5d9862d02a901ee1aa831706260c64569853f176215ec375874b0c3615145d685990b9e100c10a8b9b0c762aa446e407186320c5c1898ad3061a2e941af82f106aa01c45d3809f021a028c5d9808300f62ee405281630e3e155c39085510e961b4c5d8861b176a173c0ea80a71755029618b831300f62ee40388ba701462ecc225831915a60c34178836106aa16bc05284db09d22ebc549813b0dd61b2439140a5862e0c4c0558bad098201ec5dc808300e22e9c0518bb30896027c086831915a605741aa8bb50b9e02f43bd85a31052231445687cb10da02945d780e30e96186c327834f0d85038e18c831706262b4c1868ba50daa1bac5d880f308cd029618c831706262b4c1868ba505e2137454980a50f72038c3758bb0817b0c5c189807b1772027c18c830d06aa02f430d874b0dd62ec42b18569175e2ccc256810f02a502f618b831300e22e9c0518bb3176a173c055807b1772020c04f810d06322b4c1868ba505e20d8405e8baf09ba2a4c05280e30dd62ec42b2813881c71ab475886a90386091c45e8e97211e0b5408f40bd862e0c4c5d38bb50b9e13042d7844b06aa158c2b58bb117561bac3a5863d17360c1445390c7028e1afa055c317062601ec5dc8071174e028c5d9844b013e0d5417684e10246138c5d78bb50dd62a4c2e7874b0c36100c35e82150ad62e6c31e8baa80f70c5c18980a31766027c0388ba70156058c03d84e1176a173c071407b813e02ac0b18317062601c45d380a31766112c086831915a60bc41b080bd176a173c03d40bd8982136c2748baf152602942b688ab0066005c3e84083817a0c5c1898071174e028c5d9844b013e043418c8ad302ba0c345d282f106aa0c845da835317720c8c055816309821b4426d84e909c21c8c5d780a50daa15b43bd85a311d21f2c39c811f0c3e18840758083011d02ae04f810d062e0c4c0388ba706322b4c1868ba505e20d842ad85570aa22ea45d68bb1099602aa1a9c3550e961c7c3668162864302f42e683170626027c1aa807b1772084606e874a80f70c5c1898071174e134404f810d06322b4c1868ba505e20d8403d81630ab615445d480ab176101ee18b831301c60c345d2832300e22e9c26880a31766112c04f810d06322b4c0ae82f106c20d542d781f3175e137454980a5042215c45d5811b0386088410a88bd14522e6c847807b011e047a108c1891156088401987d083e715b43bd88e9118a1cdc35f86d5028f19d439140e3862e0c4c0388ba701462ecc225809f0aae0bb40b18baf09c615b435e8a92817b0c4c18b8071013e043405180e30aa2058c260861b174e2ecc225831915a605741868ba5017a2ee419185e50da2136c3918baf0daa15b467340e381c6173418b83131762051c0eac61b062e0c4c0388ba701462ecc225809f021a0c64569830d174a0d7c178836102c6156c2ab8ba9175a132c0558bb90c7a2e6c18288ad0f6e03643dc4147862e0c34189831901c60fe430d85cd00e2028c04f810d06c2048c09c84e90bc904e62608ba515a62ec45d38bb30896057405287b90f8e423c5a5882b134e0c142b485b51451048e18b831300e22e9c0518bb30896027c18c8ad3061a0bc41b0835505da048a071c61b0b9a0c5c1898071174e028c5d9844b013e043418c8ad3061a2e94178836106aa) (ReplayFast.packedGroup 6 0xe8c1c48d65140e0fdc2c384e302c501160e483df009a01120b5c06d1aa2126c67a837904f60a7c15182951a921d8c0e481d9008b325c14783508083093c12883471a9100961ce815f02c200943c2801e804b1e3c1ce806d1aa234cc0af8161076a00940b58781075e137c4188d6517ba0d4c6ab806d1aa2057c0b080250f0220c45ee83f90f121fb40c5889302ba0e1483783df192e35ac0208d9d00c601146b843b5833606746908181049e33741b7c15f02c22db400f87830f410d4e0368d51093633d41ff8351800e32ba0b5c06d1aa20e740af8161004a1e044188bdd07f21e243f6818b03ce126c67a8007195e0ffc8978d571ae235742ff86470e8a05ac3da406d82be056c0078cf500da0e741d58d6506821e1c3c487af1126030405f849904f6004469981a305063524336834995fe1aca036c0111a660e0c0078cf508fe0d2424c839b00160fe4657806d19b90d3e213841480db057c0ae816102b602bc3d087830f221eb400e806d030e02fa1a4c47f02be056c72f80c0868b33b441e434182be05841ce83ab004a35940d180111a650c8e2fd83ff06d10c86410801e863f093c5fe43198f021eaa022ccaf0c360ecc2d08351069216540af8161008a35940d183a3003a1e243c087ed1062062c5ee81f11002102a022c5ff0d76185c1ef815f02c201143c68783003a007c0cd819d073a34842f4817f0caa26cc0f040458d76325c6b5815f02ba058402280410392073c0148d211a2605fc5be80070336357c67a801d09361e2c40743058e8e0a845e241f783620a4c0cc4193880e25520c8c191063e0d0412d81f702b20c2442a819302f906460c883410cda096c182874b1a12169c14e8ac112f212a4369430583220d0418f831906090c7e1a0825b0cda0644125826702b20c66112817e862f3b4c3b28fb0861717bc2e341918682096c111815903b2312c03e866d048e06444d9430585ba056412d820285ff098c03e42f1805e2222034c027011201a43b041458bee171a049c09322860512176c57908a2058a15bcf0b07463c42154c3790ec109c61d584b50cd60e6c49682a908f908ee198818303020aec11d423f89c2412210ac50108da00c41bc892484271804145837b0a3e0f6a0f9d01b100630ba0eac48308da215c42f904f0c11070e2f987a311a21b8a0c4c18302fe093c0cd8c2f19de2e220aac66b08f611e428784a702c5051e29283f107d60fbc24581630286160c2c38d8682870444085830b17a904f614982a103b104ee118809a827321ac47241239b52008a090c10b066a043a08fc5fb1fb104761b0836704e1046e1fe913711a504362948c150e7a2d4a079c09700a1039e341887b0f25038e25a84b91dc10366290814b0215033e291847a819735ec1f883f9100e2f72064ca3f0709031e45482e912ad02f62ff83db0cd60dbc09e40ab820e053c4c540a78e7a17f432040a58c021a3a051c4d907261ef204fc5790869023e12a823d100602b2046c48d0709022e1ba823e810700c40148ddc80f713640b14077846617844be4075875e0e0a038c31706260c641af8ad300e216dc03a80d9062e0c4c038807b145201d45d6845d08c62ecc3aa845705e20d7c1868ba506322b4c04185450b5210ec2d8815d00ee168c43a87cb10ca047c3dc848501d22ec4232852d0a5e1bb41ec4077862e0c4c038807b1452115c5d58461174e118c5d9831915a601d45d685450b5210ec0ae830d174a0bc41aa85710ad615942b98bb9175e2ec459986eb0d461ab43a58bb51746186c15785cf063a0d1484688bd042a423c5cd811f00ee023a03dc07500e20c4c18b831915a60c345d2835f05e20d54045807b0b2602345d3845908a6117c5d48bab176600ec3ce85710ad608843e38bb9175e2d9c35187f30d5a2ed402c8ba3055e023c18e811c811b0d54178835f06320c4c18b830d174a01c403a808b00f62b4c0418bad0a8a10ec04f808f023e1f143e390c710ca21340518bb3014a2eac228808d175200ec1f4848507ce181c279802f107d029618983170ae215ac2b98bb9175e2ccc35180cf176a2e8c157834481470bc418c831706262b4c03a8bad0a8a0c34038808b06aa2e9404f808f023e1f14432835f00f6020c22a8bab0ae215945dc8bb109121bac33a88dc813f0d54178835f06320c4c18b830d174a01c403a808b00f6164c2d4843b0b622b4c0ae8059011a2eac2b8856b0aca2ee45d78bb10dd61a8c356874b176a2e8c30d82af063a027c5d9845b0c6a2ea430b8b9b007614c410980e90239027e11085cf21190236228845517522ecc01d84690f3901ee5698083175a15142db80e7152601ec3aa8bb3002e117c5d3407b8b6e10ec455803b1752116403d408b86be2b4c2db80d881072eb42a285b70b1e132c26684cf09862e9c5da8a93175e114c22f86a317562ecc5dc83230c3e020c0a180eb01962cca041c7c111be424a03ac317062601c403a8bb308c628a422f8ba70b6e0d7c046407580e216dc18b831306be01d422e8459145201ee0468ba680eb0c5c1868313174a0c645698075176203cc29f807105e20d545d4807b0ac615942b48baf17562ccc22b845314522e9c01d85b300b2277400b8a9280f70c5c1898ba9061a2e9418c8ad300ea2ec4079853f0eaa01c421d815d05e2020c5da808b166601ec514803b013e)) (q (ReplayFast.packedGroup 6 0x6bc0d882b50e1709b40ac47078bde1abc43487928ddf0fcc02946ed956e33bc49545698ad234f2375c02d07ed1b9e84881768a1f1464287881715991b8e2cd8c0319ad01ce0d380728dbb1b3c13c46d1858a09e22e9c3770ba51b2601783ff0b311ab6338824d0d5a1bfa362d151062644f2360c9570a6644cc08742af83da214c84d8c5e80870abc02146bf87e60dfa35ec1cf1bc91aae15d82c1221506de2e4800d036e1b3c35985410bd612fe26c84be83ef06dc36785e70b9207dc3858b1c8d530fe462041018f7616d2028c085000e2e2c08080508d3f387c3258dd3013a022448588ec8d27108c0b144398872030a347c4830d1b0de456c468980e21c9233ec3f10c2d19466a78c5d1b2504fe09f88f08bc300a42f0464f86f23e92320c3f1182918ce0cf8633162918fe4e48b148c7b2b545df463589061c52319c67d0fc118b601886908c530ddc0b788d28c1309ec57c460786ee17d43e145e39b3602ca2f0c1cf117d175e3f887a5185d174e017816e8b9b17ac80985e48b7740ac2f245b99246290400a8a9a867b143c0b142f98d8e15b4359833d05f116d6129859a8b6719542f345a389be0b4a2d0c24b04760a322cdc1a702ed0436334810c8b330dd432843d382e20f4a267c375099d01b61ba806c8b2b19ac35941d586f207522c9c5fb1089163e14e9154850f0de414340c586ea03122c6c377200115e61ba87a28ae719b488f457186ea289a247c25b091d15b63308cd0819f19bc0674569876624c2176c54f05d9159e26f88f6808301046a843b786ee0eda2b2c3750ef1155e36386610d2a0c4c34c4549a1d206622a0c6b30b021ac229fc4611dcd14de0ac81d9037205fa09ac3a30346048c66b4079870201e409a86c70b5240aa296c36f0579111e8168447071d136e35b86b1156a0dbc2c184db02c5112e230809c888f40943d68aa487cb073c6a243a586f217cc1f2802b0f35087e22585d3043e111c1d2452b839e38ba22ac4550c8d1456151836e8a130954284450d839e3f3a285c4ab02c514261288f66884b109458b420386c2080a27ccdf30112391a27ac8790bad13ce82c882289d300bc7ca44e786f223cc5c044dd82da369a03ec33300f90fa61f48e7889ab00a46e444d18af214542078162899f101c2fb87ef0721133625a839a8997226411e44c784a6073c260cc55189912b628e816289530a7c04884b905fa128633986b689131cf42a144858a022212236c2a105260562234c52721f62fac1718693059e1bfa233c6010a460f52231c41b081e058c270815488b7116c856444f8cd611f2032c03100c910f61d19137051d10d62dc841589c201d21f3c5a90bfe0f9a206c18d02ee102e13d831e8563089419c82b081bf0b1c06f440382b208bc09942fb8a4235ea142c3ab0bca1384496427f880e44bc0f687e9113a18a210cc1a30746126c55b8bf510620a1413f8781209e21e40108c6702ee176410c87f305f643021c6c37507190fde1ba876e867f0cfc59a43e9833a069c73f43e788422fc21e9c19d0ddd0f0e129879310f61a021dac55b0e510dbe2d485b7097d0d4e0b4838086a300ac348434587d6058a109c6010d7642a4837845304250d060cf8b0c84671b1c09a85eb037b08cc0de432186f21e4a179c1ed0e2d0a5e1bc82f2852b1244876428f86ea171a068c40f01a108fe127910a82d71acc35883371a11057e257815b891a058a07ec02901f90306028907f00a5023e14e910880f30e0c09a845b051501b651384071b49012e0208d510096003c67a404b809601046a880251abe057c0ad806d0f5602fc13d80791a660a0c6a4866b04e22b3412486b3047e18dc5354079808200446a8406d99ba01046a887810f3e0d041a2404b82be0584025806d0f561e0400e406d808235440128d5f096e33d424c815f02b60302025c19b008235440128d5f095e004469981a31aca0eac698838108b6076a020c375004a357c0af815d02c2010423f8cdd015e1e843d287a70f061fc400f839d0096325c0138029005632bc6898d570a4a06fc6b888331ad5012e1ba90a91ad6355c2fa85c68093147444f4041804a357c0208cf50096126423c866f1afa012464b906f07060e146ab839d07be17ec3e68350809300946af804b093211e43378d7d0c6e35dc5668d4908ee0dd40af816100920e7400f8789144a35aa024c0251abe057c0ae837d07be3374024808f1aae0b542928d128097411c0af8161064101260ae81610056270a020c15f02b60e0c1ce8041052e0302020c0251abe12643e4402582be010467a802502b601b46a880c10f5e20dc55b839d0f5a2164676892a8083001c657804908fe0104013802f192e41bc6ab4049804a32bc024802f004e00b46ab8c971a260fc46b58c151afa17cc38a404980da35440068d33004a187458540458bf60da2020c37902be05843b08783208e007a012c06d1aa2126c67a800d19ba057c0368d511a660094690819d02c200743c387a5093633d40208b6c804b00941c183810aaa0f7c0368d511a66126c67a849902be05840b5804502fe060c127905b01a6012c1888cdd226a43d41b790a907e601240a58389000e10c44f5404b82be05740b089e114da11741188389014201e4538404587060e042aa806d1aa2126c67a837902be05740b0815b009601144f089f51406) (ReplayFast.packedGroup 6 0x45c0a94003802e03b409c800306f60e6a095c48b0679000e09c801701da1c84001851908ed000e076801707e204e4390800b2116042400883eb0006158432b83791f7a0274102816106360c4c2be858902550c6e1bc8e2a86270de48a9830f9376256c02f890a82c30de47e0412b93a6271c4e689c113b2244c29c84c308861d5407181610811000e076801702721c84095857d07ba0fac09c80ed002e0e6c1f883790212422c32b80110256002c7de80030e5a172400786b70d5e0cec2e182a7007e197a095c139001603b400b81390e421cb42c5851f07a20fac084908b0cae0fc404e812a84eb14f43948313030504ae39683790f323efc46e871706f204ac488845d1bf505767508ea50e123a8a09cc0ed002e193c6c383ef07e2049c5bc837906ea04e4454831b08ee0744391848b06f60d142b0825f1336267449f89a3132e05743a8854b098a10fc43a886b0939097e2528f92826f431409b41398c9e0fac19e848b0a32055209bc30f03c1005e1f882750846161c2c285610b4a005c1e680ed06f20dd40a18127083e37b47218e9d1e4e045449c894b128604c409b825f0daa0de41ba813884bf045449c894501f224fc12f8414883f03b41e6844e8273128c09c8736882b04541bb83791272252c4a28949026e2e5a1cbc3751c9639146de8e171c920454384894886371244332847484eb005c1bc837501da0f341a282751f49005e1e680ed0836005c13a8344858f19ac2318be28403155423b401788360d142d783970daa107c20d8379021211441f88201079e26bc04e838317f6138c24987230636105400b8e5b058e395a00bc3790112005c6fc87091bf9105648589030b9e243218dc3791caa40146fb831b200d0f3e20a8784872f106c10083970705000e0e0809d09b20de404e81c10006395c7c583cf1bf113661bc8f8d1bf639641e7c089034623d2001c00306f21a7c32581a712cd0e5e07683cd08360d1413a8011083e0de408483cf08a20fe42708785001e0204776900b201a39747c79009187642247f4430d8306251c61e4275891611da095c61f13ad03b6051837507e20fac1868397075603b40e4817f11ad03b61f5830d04ea13641a285830c9a1e1c1bd8957072e0eac3bd81d106ea3c2c7c98be712de267c4a8812b01da24fa3c3c3f1028519361f5830d072e0eac32744a597ce3c2a1cbc30d09b20ec41cb830d8706155428583830aaa135c0b1837906ea12c47d2425f861a1ca2120c5c908f5028e051825f0afe129412083ef02d2076a120c24104be15fc252815b06fe02340b4415b89ae056a252c64d04bf090405184a509ae097c23d85c907b9187e4ef861f137d1b5e1ba8faa894b028c12084a509620d1227cc6d71f5d129605184a507ad00e61ba803909f237c43258dee81c7187c07144a58f0e09021c9c60b12f5057e3d584af094a0d14207839302be0dfa3d5c4af094a0d1433b84af094a0d1419e83d687ab034419e83d48eeb0e5c85442418146193c3ba840f04811e8603b83808eeb028c327879d0eea0f5c1f7850a8f3b0e9c1f583808eeb15dc12f84d7057a0d1433bc3a7070112f61158c50896f05a4854445d81123962071c6231329028e22e80a3091a038a163c709002d028e1bb84b706ea1174051800b1dc20b1c3bd82e706ee0dd47fa84bd1ff112de22e837706ea12dc7d142c7858e439a204c37706ea102225dd04f1991005e00b893486371c2418d4017802e26b218dc089122104ee0e7825d0c31038e33582ee81470ddc1ba80a308ba12d46f58e4101c612e409d808906363a6a051c45d0ef60ddc1ba84b5096212e425380e31ff23fd472087751fee1c2425d833f0b621c8c051433f8956058a051c9c50d7e0eb4051853f0a8e26fc488867700c20cfc4c944bb86ea0ddc7fa8ff91fee1c24246832f0e4612ec74d4775892240d425588db07051d4e1f9838086c30d841158c1a897b1c8c7fb8e9b0e1212ee06b89348957123463743199b660c645c4445d86ee0dd41bc8ff3097a12ec255845c86370c6c3ba445d86ee0de477283751fe60e5c00580e503b60e0422e83f30ea63a9a3cdc5b10b6e125c3c6477b86f20ddc052877b1f6119de3cd805f121a19dc488479b92ba19dc4af477b896a1dea3c7c3430dfd1e361d383828f0f11c412f40a58ef6029430080d10a1712ec2854785875616ea052c3ef01491bce1ba8fa288cf0d1424684670de60e023bdc77906f20dd46398fa480e301c4395477986ea0ddc7d1434587de0d123a9c7530ee91dde1bb83791f611dd606b88ee80731dd401c803b12e91dd64a0803d12751d4e1bb83791bea0224726464f86ea193a3a7c99911fe00ec49f473b811a058a39cc66f02c605b4259847c8d2317d434847358ae2101c89b44db8686136a392c24d060e092238fc1cf1bbd1c5e7e287091f85159e7df852f8be63f1220ec0111ee10f9e1818c590e3d0cf628c833c8213042420e85ff07b2107425a839b08b2357428c856702a9042620e8d5d0e4a10742ff854f02121484068820102c612ac1cd41098e4a153c084852f0af61c5c1f34725883a24020dac1b508dd042620e8cff0a3e17fc1ec81090e4308041cd410982120e5c1c1471f83461762295cdbb0a56386a084c41d0bfe042238ecf9906063daa38bc3ab070617fc20e80b0835f06bc0d88158856b))) (q (q (ReplayFast.packedGroup 6 0x166c127828c826b126c09a423384a62c42108c6610d8e1e6411985eb06ae0aec16085410d62221c108864886b7172c2e886c70db90d4e00189c907c906f62f581bd0bc90cf600187990bde1f9a197c2b110b10c4e0018398861f000c0ce87430f264094827840c861719ac2e581b303ee06044d982e704e50c0e2bd86f1221d0bfe001819d0c7d0bf64548acd0a6a12842bd82fd0e7a443a174c7990de215b201ec8a9159a12a414f898b0b2200f2169c25d15a10afe0018718857b155c137869880fb246403e8978826b035c09a42b1a05a40941c78c8f0319039e00180e6855b000c497906084ef1bc4357423b80060c2a11ad10b047614ca0c9c1ed032508b61fc83e68457000c2fa87a2844342243788038843f126431b420d8346126425c84b51d6a3be414183a317e9080e39e857509c200e20e2c57b0d6d01ee2bb807a832f3fbc7d7416580062b2a0aec28302ab0d6c0c6415184a239b2072c66b08f60ba422740e3874631e418140bb9f361ccc78940b9805e0e2a052c0030edd028e767800b1c1901de8ad80e0807b16b488740158e4623742468956800700541bb80030de500e63578b910d6d000e03b8039096a09c4001838507020afc01e409394020bfa03bc0030ced018628e811080bb003c070403d8cd61abc2d1844e807300543bb4019892641ba00ac03906ea0de47d2800b000619dc00a80a10462004405c4015802a000c33b810900c2006401e8011040a26041c08385075201841bc810900ee2644051898d131200e4001800f01ca0f5c48f85a30176038c775403d821201840088155040a23ec4b1803d000619dc08480392032195c0ef80a4807b0184084820520de003c19780928033000c156401580220424102815100c223ec01e8963003200544c1891f075201720aac10900c2000c1c28181040a416c4b188fb0127005448f403d81260424030800305620aec4c288fb089240640e281c1041a08ac0b88385030625ac46a803d109e264a0a8c003017214fc1c040b98212000c10280b908960e0205cc77514ba000c80c8379021200e40308963132202e44c483d720de0e6c26f83a70cb20b4c11680e302fe0f4c7af40b994ba01844c88775131a024c0018375081e0e5486c898314be141c2628235043d02960bf80a48127000c30083d90126000c1ca837e814b077c1bc8fc11f7e3d0c7de871f139d024e0848011040a180400183db07b213442718061123e02944c6841b182a00e41bc800f02a2253c05c8ed2807300e400180d0807300e41f5403b8cd6055428c847a8073059413b81650256149400180390076017e04b80c08077000c0b2812b0072185c23884730a4a14641ea848d09221c8c09383cd08be118415e8461002e23841d68009007614cc2af86ae80770ccc10182ea8073059429283d5091a1244391812b00060e0422f84610182049c15e814f075a10ec238848b00c20cf401c82cd0a6a05744c2898d127a26444c4894f11f6017c2b580eb044200ec049415d832e081201cc061000605744d1899313ae00e4488415d86ea05741cb88c1061d00e66258038857b000c1ba825f03a226644d1874f1342182c6f8416580060f5c15e8313091a122c00183d509221c8c1ba83530702114c0b2839303a2268c4cf84f913490e4e6c1874c86a7123400183528627123400183d506ea0af412f874d0b920d4c23e42bd891a000c1a988a8846b000c11a82bd0c1a18444d842bd800626d430789d684030b5411e4161891a08040b0812b018211841c04161891a0582100c52502c322a41a98d7a80c305841bb837500c23e8a0a9c4130d2501861008003206a0e14246816107aa1c8c1c084df00c2054c30d83751f5a3ea47d7870913ae188c31088c1137e277c1d68164846b000c4bf839312e9080632781618022054c005837702c238a40f68f6e82c3002c0a9800306f20584068c31301a1018600181530c361e84001838102a6186c03083ab154505867b881ed1c5501861bb83751f46000c0a9861b070a117c030816101ea196c0bf8235040204ac23e85c907b508061bc83751f023fec6f68f55039e06744b04161857a0f5c2bf843702b6001c25f406182a6186c001816100220f3422f8385057a002403088c307ad0586001816107020e1422f801100121ed42e482010c9d05860018385002201861bb83751d36054c30d8009001a39041058a5d1dc20cbc06b892900c223ba0a9c00302a605842048411070910562d285a7092d10461bc83751f4a000c245833c8813054c36b43d58006165a19ec5ff07b20f6c208833c82c31de40a9c161079a0e9c001831302a60f5415f8385089e0b4c23986ae857f18dc1d383130da619ac15f83850d6e0b4c22743eb80060e121eac003095e056c1c243cd80060e02189c48b07520dfa068c31301a20f5420d873a8627057c2e4847907020e9c100c12b08f905863bb837902123f020a9d01900070c4c0a98003079a05841008451099905860b0845906f60ea42568476879b12d40a9420182a6000c1008049063508060b084770a3a1e3487f8162813f3064087400380061de425a820100060f3422881e5013e1144213831b02c22d821e6c39b06f61f2218dc555102d0c4e00187768403002c0a941618a9e08020a9c37700061bca09cc66b08f503b64548acd0a3a205a00bc085000e) (ReplayFast.packedGroup 6 0x6a612e84f880073c1c0d480031e1a080c19782b71dea0e5c194819f08c6413c78485ab0efe39da194cf2f1e6217ec27f834d1ce50ade1018f0d056e0d2477a819f0652107c2fa8f291e42062c3ed8b151ce9107e0cf845903163c6c2d58e7083174094816873d0bfa06340c5827b03ce16445ab86468653171c194434980063c4215bc20300063c347888ef5001e0e3c15b432f8406000c7888ef50cc2172c2f78329833e3c242d58e6c856f11648128f0915e23ada106c6610b96433439f86e905161a52101c2031de9008e22c845d014a1e0c44085d30056008c01085d90bb617743cb87f284073c341c7860a83533c3c0d482b700060b9c1018f0d072e08341a4841f1e1a19ac1cb83290ff212e4246848b08fa0cbc298441f88c6413c21143d9846616d21a4cf1f05fe39ca106c66b1dfe3bdc77c81a3041a0e8c22c8313110209ec1a44329833e107a101c2e703520adc00181c1040508ce3f18474840719ac78683d9087e08cc0cf844d065211ec10185c7084e107e2318313209e0a0c20f447b9e1a1264215857a8653067c335847908f61264253851102da15ec19486bf031e2b3c09385c11cea17d428d45c18b82097432e457b8b8e146e22c902d19ad113678d8f2b16823ae221fc66b0ff212e4245847d00721bc42e544279e460b0479043d98cd63bfc77b8ef9041a046c23c82031e010ae6816845883530adc78682b903523c741ec8f2d04a60bdc017800b1c3106a600181a907c70b9c25a866b03ca11e4245832f221d06a615b82b9001e3c341f185f503510f8e33584b51e1a079423c84eb0a361444245816300160e9c26683f9088220fa15ccefd1dee19ac00782e71d6a3c0c2e582830bde146473542b79dea0ae415b43bf83da05921bcc27b06250cbe2bd8038856f3c3433682b7084d0b061d1832e856f000c15b83791e1a3c442fa82c086f310ac79942b79e1a3c4c788819f1e160adc197437784f60de2197c3fd13790ae60018ef507b23c3c33684b503ca0bf4566827b091600e42bd910f0dea0de4226411b8746046a001cef500060ae47868377065e0e5c784843f1e2d0e660b78b3c86ef10ac1c78ef506ee0e647858e6d08e6410c231904f08b23c5c7848f151a9e0efc6794399871e0e6405243779dea0cbe06e8e6d071e11cc8218f0b06ee09ec3068f088573000c78683e305720cbc1f5d0890bde182a197c4651df63c0c84485ef07d50ae6786800307c6422436380dd05720cbc84485ef1e162e1475b43e787fa0a5a197c66d08ca3c347828efb1df23ad4570861109360e74443912504f60cba1f1d0890bde10ac1f3861f05720f8a30fc46508270eac3cd85bb0d9a19e21f3cef50856037415c8eb71cda3c2c78a83fd157220c43c08079073a21fa1f1ceb7077a3c2a001c3e300063c3a06ec3ab0421000e77a80dd08263c3433583970b963c5c1f38e6d0ff212e412e8002882719ac248903d0fba0eb431b847b0aa201ea1f1cef501ba19b42138f0c86b736a45c443078cda05ac12642b98cda0d1c048829f060e0d6a06ecf0d0cd20e3c77a8f0f01ba0ae41f183e788e63adc8218f170f2a3c221f1c669071e42cc3fc84b908fe122c6d384dd0de20eb435b827b08c639b4827887b0826094415f42b987ce3c32137d10b0a6a1c941ad40dda16619a4363849107c6155c3ee869904de037415c86b08c2f00bc19146118cda3c1478085e11ec63ad2307d0691b1e1a6a306c2512035182e33683d28bcb18745b141a99e423af4141819d035239d22f0c091053e05aa181c16f0fd9000e23f847d0606000a1dfc3fd030e0efa2ebc1cf09f1173e1df84588b8f17e478a400380061c1a2e1c0030c6516be001887085e7000c17945ab800618fa2d3c0030bc1168e00185d6827f000c09f43c380060f0a07ec00301f9164e0018a32828b000c0a2458b8006289a0e1c003038501a600180688b13000c2d5458380061f7a2bec003144915de00189528aeb000c4204001800600022b5c0030ef90eee00183ba8ac3000c6354555800644822a7c0030ed5152e00187e68a7b000c582453980062f8228fc00311d914660018c348a0f000c46444f9800622fa271c0030d391386001885a89b3000c41344d180061a2a261c003106512b600186da894b000c80f44a380061d8224ec0030ebd125e00187fe8927000c3f8447580061f0a239c0030f45118e001879288bf000c3b6445d8006171a22cc0030e85001600180048897000c5ed44498006224201ec4b9007908ce78f8f2f04663aea1dfc89b077d110e23f892c887f094c001819d0fb110ee2c98d170eb5109e1cb83d288473c7c7928ae71cdd107e75d8ebf15ce398a209cf251cde09746a7868303364152208c47f05dd103e33983d2881b19cc1eac3d50b9510260d1831287d70d3473543e7871e0f4a1ecc2e71e1d0bde00182f687ab17bc1e9c0030f861f8c0ce86e706f90f366d8828e876b00ac444416f800605ba1d4c0030e190e660058440872f17ec78c438f8bea3c4a1c5c19f06250df60ce831286f3093c58743778006171c41c86c70cc21ac435984990e2a0e3c23f839d0fba155c1be80dd07690dbe3638661053a0034560854106de12fc44385ba83b71acc2a0800d06de12fc0ed437596b615c2094c00302521c241ef8d0b0d090b06001819d0f860c4c3f1827b0577)) (q (ReplayFast.packedGroup 6 0x20413880031f4600c468386291f55036e05987a508e503160408003018a3ec40188612818b020400180c500621ba430e88490c0e036c36e46e9804600c4002800b0dad0d6e82883c8818b0204001802306b61ba406286f1800e3b42260c25309811ba6040861100450d6e040800300460d6c374885d109242cc00585fd1f26036c7ce46e981020464001435b899202047438f950102008c768909f0c22126c1ad8fb9090606b438a435b830a0674108839d06b62ada308c00b1f45173e00580228993001c011423b9f663a1c3f28ed083d700bc7d8405d804e3772011c05d010207ac11d84c91c52222c0118e2c899308ec0f5805d010238a434f818508ea11743f18839085638c41fe8bdd073a067410884c8847708ec0f5805d010238b40cf888b0b56380a11dc05d03d6389c040882d0506061406e888b089a38ca0f5c5cf04760174374802f085607ac0f686111f911ba6040823b0b9e10ac1c3820b030a3ecc7db8205033e07b420381c116fd173e11d85cf005e187430381eb03da1b762158fce8b9f42cc2f78c8103da101c2e74653892243ea11dc6530ba608ec85946db800a1b5e3038fa88ca701740408fa301022d6432946ad9d1210bc742469d85ea074c40e82d88ca7003c5888ed08c4717d46f145738bfa19a439e8c07076d017602e8e2500ba15cc01786911f350176040805d0c3f0ddc00145d990f6118a234d0c90a4e11a417186c50d5915ce040805d000615961bb8f948a231404018804f87fa013a22ac42b1f81036e1fe80da887f10042fc910688530e741084119806203ae0ce816f0a210176040811900ba03ac714803107d30f346838e3081d7017408c80811c4e06741f4800f01d610a4018816f0fc21fb421f8b1502de1f840ce8d4f1c7e12d431b443f9c0238145788e088853381c7078e4f0fca38da075c0eb1c510fa61388e2685ef00c42ee40eb80621774716405d8aca115401681190cde0014251883b00ba0bdc1ff88b112120d2424c85f908f211fc07583a307d10bde01684a3204a067417b8af10b8602942fa8ea1001e399a17bc16f0fc219bc84a8b150c3d017601684a3204a159422a811900ba0ffc1a485f5033a0e3417b818d049e09ec4178fea80bb00b42519025030a11540e08119033a017484f843f207609ec2148f92887f05bc3f08e971a9e0b9c7f6405d805a10fc7ce802d087e067433780e9029e17747fe861f001e3bbc09880d714ea456c02e442388463e5222ac455023215941ff802d0cde2e641a44565823219bc84a802d010210fc7db4455823209c408c8d07005a10fc7d540a78bfa1cf422a80a6855f100415740eb805a05bc3f084a30f22124c82187a504a22c540598583047a03ac0c3806e8aa3111405244ef8bea3e6a222c5f51dad05b60b6889e884717747d944178d8e15b45ca86b0876f1cf433485fd082e1bf42a8872a82330edc7158445023202041db8fb11aaa13bc25186d51f2e3ef42ec842289df3ec46aa870f0932124c82186d51f2e108c39e85910ada09ec6798fc288471b2438784c509461e4430e88a107fe36dc7e088cb16ca07b42114445823202041db8fb11aaa17747de870f0932355425190250c3a22841c384450bfa1cf42c8856d04f60a4414d901d03ce029c32386530caa10c40ac85a5227a41144dc44458e1e12641ff8db70c463f0476981ed0c561cb42b9442380de18ac22284ef0e010f160cf87e10fda108a1dbc11901021a74714869f006215921bfc6c90a021a6c1ce83c507be0edc23f837e8d3b020408c869d0d361a7e2f790b28d3b22cc7da85710dad1a6e28088ca8bbb05bc2ee4119810204646aa80811f62184e3488fbe8bbb1fb42ee4119810204643098e288d33222c05246138102222c31641198d3200b4002884901021a7408c869b0d2200b47e38fcf033e16bc62986128d3700b447987ed0ce2177434d8fc68d3b00b47da8fb30d3a3e5405285c317f11a66040869f0d3200b421f86d7990242ca35fc00f1da11a7e016800510923e8c08c842b1f5517760cf85dc8d3b00b42988fb28d3717d41e94699888608521dfc5f9077d1a4e2fa8fbe8bc709442f1468b875e42a233bc3a3034612b232fc0071d6d16162948b1705c6420a1bbcbeb06ee4422066c529162e1804066867105c619742c287048cbb44241718c6d02210336294910905c60334088465780163cfa327cf3f02123d22326c029005a36e2324cf3f0c7f003c7604633800e3b02311ce2b164a3f02050c36b21ee0282310c0071d99034e09780d287d306141f4818b1d5d187e21f8eae8c23170c747460d880e0bca2c0c5810df517760c6827b105e093c17b45d9833e062a2e3c60102cd1706014802d1b7516d62f884748af7413c270416787e21aec1ed8167070114c60cf88f30a2316bc3f6824f031a09ec41743038606063221fc19d060644ba011c463209e067c1d185b500450f9e2fc83e68847307413d8aef105d08ce1198d4e879b17e41e64341849e09ec1a043cd87fa0d22178c2f10b15076e33086c703b50e3e24d83cc80073c340018423071e0292137c29d0cda09bc21f447b834e16aa226c253057d10fe14e82270a6a109e175835706b20ccc0e38a0a88470024220441f893213ac22743978d8e09e21a4c6f7205e20fa197c2b91a710ca62fa82b7805e0292101c2f1051d) (q (ReplayFast.packedGroup 6 0xb9c7c28f8916e20f622b4c0b70ad1031e29280c68ad300447b7455b83da17dc0b24533816e3d0220dc41b0241144e128820089b3126423b44b584a200b416a8398895f02dc35f447185061622207c5f707c7141c23a43a7805a38a21a7c3a70ea508ee39586fe83cb09c41f184b505ce09c4335800f03ca11e4289851d091608ec01c83a7099a0d3c3a58be306ae1b4a1dcc3131b460afa1cdc4091e8902de26c882d09b202d41dc80b7073600c470a8527219212bc32e439b8766136434c40b7876602dc1dc839b07720ecc20743b989b238941dc84d912e202dc2a584708773341c26c83b909b202dc238854b1c49088625a866f11522b3401f82710916088226cc4d9184a0ada284c1810dca060a26ccd070a650e6e01f82710735103e138840e885f3b5c2d18e8c880313640cd8181049e1582157c181221a060a05bc471016e008c70d82af016e11c4011863e855f11c41d980b7055e11a40018131005e125c84c855b0a12008c7a442af805e11c428480b7004619bc1d984b5085e003c00182af1d863b1c27185f9080207b415688a10c110abe1d9842f000600bc0118131092e42642ad82af1ea1156e017840118c10abe1d9842f0006008c1578f488a9b394405245099a0e02da1cdc4b507c62b34339839b09162f8c01c86d306ae2e7a207c3e3096a153205bc5331c3611c429980b707661d7420744f586c602921a1c3b306c502de17380b6859717ec7a640b7816e003c7068e13056d02de23883b3096a19ac13880b70ad20b2c1a1827b0d661ae415b8e391c7a38ec70e8463033e192c27a434388e20adc71c838b1c390b2e1d980b70ad209c42388283059611c423a83130ee6067481d8e2085970a0c01785d3055a1fb42c1850920763aba05bc2710cd612d405a8471030a172c2ad827b05061acc35b82cb068618e426685470d4e02da2adc27108e2156c1d983631f320c4c0cf8f3c8ab70ecc13884710b421d742ad45a1805e02942e985f50bf61fb42d08af1202116863488f648b0b00ac0178dba8a67174c299454d91522b341cd854d09160d3a1cdc8a9159a0e6c2a6851d22060e9c0b1455b857e38cc1298e1a8a670ecc1b1845c8a6317ec7d0452d8bb21a02264c6731ed511c6008846799fa1a447ba44458b92174221cc48b08cd0b1e08482c68847198434b42158b4a08521e7c66d0bc10d861188360878b16dc1e741b7852606da1c9c66d0b410dde2e4888681bb004406e40158d8a0052049c0930a6509d62ad8274868314943c3430580623cda01ec10700790bde2928392811b0fbc04642f388e214b2066c5850199008e0b8802285530d5c18242158a2608544ab423b82c6144c23b82158ab204820a2c16f028903ee20082f2818b02047a04025906e40b43d784388047009407d80c500463a2c0ce8b2b000e0a0c76a418b893209ec5fa40258046001c012818b1cc900960118025000e03ec06280810475009601280fb04a2062c01180810b8600c400190c90932001c21786e31d9d009601180250d0e062e07d80c5010202d411d80fb15e21fb441c819f09b21f9401280810062000c74490c90932335c356414981ae007207dc2150292062c07d82a9033e0b9c7cf8a151d050aa60a486dc842b08540a4c0fb0102062c0a483c506821e2455f8e868293052401280c501023ec41a08fbc8317173c0c58f92842b00947cb418b8102008c37983410c2103ee36b80fb02920204234802300060bdc3784149810211a400180c51f6600c43488fc681f700942648ed281d7220c68b8766804b009407d80eb02920eec011819f000e399408d8b151db2062c3ed414981d603ec01280c500460eec37440fb829200940118059000e002c07d80a2829300940628023000e002c7718b131d3d03ae01280c5010214c405a823a804b11140628023010203ac02c80251a9a3e647ca819f00163e4c0a4802b0431052624d82a90dee0ff40a4406580ca345c10a40eb81020ddc07580310c3d0dde0128445018a008c02c80811f66356c2118377000600a410c8610868302042ee803106811bce062802300163e9a222c531088a1b5a374c0071da91b760628f98888b1b74040844506811b7606284c91da90d060018beb0682442236bc621004519460038ece8c2731940014531804602043784445806214c2169c1ad014905762808031107d048e5a382be81eb307c07a8132818b031409190c9093211a4293802301020b4c14a8d070c2619440ce8007088a0a0c0ae8b2b07fa3a3a222ce65088a0bfa197c5f9065d19467418f9f1f3a06746a78c031a71184e3288f9485a703140918469010209c47c982d31f450eee1dd83bc8247184c09180231d12067459582830d0f001c76946138246008c04086130ca2001c34f82ff077a3992328ce870d3e0bfa309c12300460204308800b05a515960158dc885a73a14128819d02ee1f8c36b4123818a0b4c01180070c2603142b28185033a0ddc7418ecd0936035c32890b31f3e17f41088f9d073a048c69c4613818a008c00583771f251596040856485a70ddc7cb414983163e7208cc2e317d605243438311210103160408003018a184c08c808100460b4c0188d07079a18743038fce85a73e547438251161e0a0c37841198102000c0628023023219bc743819d01d61bc417382ef185211fc1694613818a) (ReplayFast.packedGroup 6 0xbcc17c44d3893611cc14b90691019127e67c8fce890b3a340e78dc0889f344422e44478b6e0ebe36683af0b75090e08882430215107e87c8956822b045401d861b084d04567a1861b089e107c223849f022a3cd470d8f41005e121430982ac883f186c20f449f8c36020408a44478c36111a08acf43083e04542238f351e9a3d0420f8e1b040a109c24f863f1e89127e3ce8e1b03da0eac3c290a90eb2373c04e856b0b723d82227c41f089e04fc70d444f818a113a238c03b1e7d119663787dd0aae1ca208acf4d09fe0452227c41f088e3cf40598f4d1e6a386c2388648888f02cc193442781663cfa20fc0b30cad105e3848a8e8583068c16043e780620f321e5c66b05de122c070844f0a3a0cfc1b6c3f30795038625880e106d90f86017870f09fa20fa072c52501c909be447826e87bb009c27343cf8c9a1be46e543a19eb63d9445c8dd4873f22242be42bd804e0af21cdc027111103fe16a80fe869317341eb42f1880e1bda0dec4991955050e60a8529028503861d6815a81673d240598f410bf20ff40de8f4301c2000c018883f069214147a640e1816606f47a180e11e7a11a433990d085db12e422741d19566089c14e82e70da20c1a070c0b303a20bc47608f410bf20ff41738f4b073e00bc70d80091e6a0a0c1cd86051cf20a0c11b825501ae31f40c780e103e62014550847f088e0e1417684d8873f17e41fe883f083e1bda178cf41016a003479a82f1005e001c70d42f18bf20ff469283870082119441f85990dee17942b1839f074214ec24f42bd8112312425141d19e8606f60598f4107ce3b047a380b31e82001c1788e1a824f0d446e74115910a386a059c0b31e9103f65288d7a81673d1c1e780fd1cf202cc1f881151e9640d4854906f1e860e7423f8b4d07c104561f885f104aa130c44781151e86165c7a687090d0a11fc8374115869a0b6c275859f1e9902ce73c8f470be20f3c0598f4b022a049c07e81bd070e07443cc81b7057909062038027143107467a180fd1cf211fc0068ec1125621643d68f43070e035c24d80c304f6076a093cdcf08d6109a08ac3cf1e8e39e40598f4b1e8a192c08a8f431e8a3d1c07e83a306ea0f8208acdcf1cf206f4235808d1dea049c08a81d118e63d320e8c6d505aa074457e8aa3207902ce6e785f10892095426182cd08ba1e94447883901663d0c6398f4d18ee1c2477a86850a4a11fc12086988167120c1a680b320ae13ac089810f1de904e623f852502710f3e0de8f3c84230a940ed40fd837a3cf479a8f4901022ba41e78e791e9a3d1c1ee8f4b01fa3d0c108839d082e386c319802585062adc24d8024882f198420381ed17ba105c41a872d171d03f604084910cca41bc6e7846b1dea31dc86b80fc88d7149414a43dd8e12095426182bf111e0a0c34282db1d8211fc3fc8f42879f187c7a242db89063222137c28d0d020c1a0dec1bd05b60e1c13783478cda0a748a69089036e076c27841bd85b60ecc0a081bc84930e7485441bd870e1894048866d15d239e47a18ec1093618d47a586c704920c1c0de827b073a36cc3d98ab681230f3c1a380910d9e1b1c26942db87ba0b6a213c50f1de90f763398b9885b70b6c0b086391de90cd67a68ef50aea15f216dc1610a4a135c4ab88a90d8212340a382db025a0f5c085857f08d60cd2137c26f053a19b4213828d049a00243008e0b0b1e1bd439f83dd1fc610da213c29d0cda1c94213824c84df09bc066866d001a0a748a68009060e136c392855f058a09e43cc838520de0f440a1426f8d4e09bc0a08f4c84df1b5413746a78a4a135c0b0800d12ae22a43608215028e0b6c09683d70afe0482312c6251e81137624584dc8c4b1a9c31246a98052124a353c0810d2f3d342f98f468c4b189434b86a71ea51a0612786b90d011a9e30d864e8d2f189434b8f40845b0e8c116446f88ba217c24d82970d5211ba124c29104911a662928b7d0e9a0fe40a384d907211a5e7a28f350bfe0e8c22e846308ea20e443c8773045b08b45ee4687880e0a5a32ec407005a1662308ce79026a18ca26bc52512ae22a426b848d028e1842312c6251e7d05861f8816120dd18963128f348c7f068c2ad46399b9e15d414740e3880e07b407146259e8a3d2430fc1a3074612b47a3461182a60f5a254c3a30c4911ae33984b9095211f21fac3a30e6904961fa8124878f00144308849203224b41ef847f078d0d6e5ec84ff08fe0d6a1e3c46b078e12641fc908a8c1300ac6e045e1806223ca2eecd47014900060008da30b0513967a380231fa512be744803b801600ea163c4e5095e151c16344af807212bc36945d182de1f8463345cf8056375a132c3050149092613282488b87044c05645a5839e3cd22d0c02b0d2116261658f40823f047c7dc45698c3617e469e4533894a11d2287c029014902de2f9854a807700ec05b414582123e840a28f9c895f0d5c3a54221804e37320f2c433014903460138dd680ef19cc03b40b7895e02dc068822103c902de0f280b71f2a03443378b990a9615a2266ce8704aa3ee2163c18113661b3c1394271804e02920afcbf91d51034601d85330076034401181e481a303442b4879d02be143c45440d181a200ec05b80111e710346138803b82be03445bc83ef0f3a0b1c266837b007509c60f280b704e200447be8f831a0e))))) (q (q (q (ReplayFast.packedGroup 6 0x174c2b8842b1fa900de037803718e612dc0c781df008622bc2958689176e38cc038ce2f0e1238d2021c06f006e09f402182530a4a12dc0388de31d1a009c2bb800d059a3b5c08781130b2501c612984b718e602f46f485f30e120f646f080711bca17fc07240718c361cd41e1839d0d7217341c04043896e2d1c6f380bd1fa100de0218e2f00de01c40218e3304a61cbc71a83d90e1238b42fc81df1b7614ac27c86890c322edc01b811d013628f2021c0431f7e01bc03880431f86094c297871707b23ef42fc81df1bbe1c7c0448689147a2edc08e809a808709f4037807101f2094c0218fd302ce378c2fc8fc71d1a069c08083d90dbe18f20b3c0270b0616bc13d819b033200340f38ed7057a09044e883f918823f3a021c0f904fa01bc038818502ce17e41f8804303aa17cc1ec821b1d1507567eb8e930bfe20940ea404384a6132c0218fcc82cf094c05e80711bd2086c6e040438e1217cc12984070e6a01b4265829707520afc1e184c505a2010a07cc06f1fa201c407c8de70bf23f647e58e910be611ea07cc027039e2d1c27c40718c0214a460a83ef07e203e47198e2f1b7614ac12984c700e20b34334870281f330541f883df162e0fe407c825302ce378c01382bd0b0616bc0f3827b033606620b3cc1507be0fc430086d50a72151207ccde70a723f4205ec0270bad01be0378f0900de3894037827d017a03e47ca81671146087c4248f9d064e314c7d041679f2e1a6c28883170a6103e603780bd04fa059c7cb8f95114603e44248f9d064e341c7d041679f2a13bc34d40f984fa22cc3f0802d070e186c203865d04160e340c780f90c520e747f08e9504ba353c0cd801b0bd61d6455040f9914621240168fe5064e0f347f840bd80de02f47cb802d04fa22cc07c8f9d1a0e3e842be8f9a81f331cc26b80a4817b09f401688f3017a3e742158fa10a06274460740bd8ae23e6a050c0a1102a0daa037c06f1c2a01bc13e80bd1c521104249904320d2234407c8e3302ce38ac1528e030a2638d2152cc53079a38c20b3ce290b1a22d42808511093238347188661054a164435b8e350eba1cb45ff40f98926410c12982011c6a0034706886307d238aa05ec06f017a03e40b38e350e5e11d440585131c05059e291829481f302f40378e2b01f238d4717850305aa17cc7ff86611c62183c26840f998a6084c7188e2f0b82147a05ec06f01f238cc12980bd1c6a0b542bb84c10b8207241f88053215212ac23080a081f338ac719825301f238d416a87310aee11fc83785c081f3094c05ec6011c5e169c0b38dba80df01bc173806f04fa02f407c800286ff003476840f989c6212401680f9090a0c9c1bf44859f7612d4743431798a63f0434d80ff8bde1e6207ccc5301fd01be13e80bd00060c5c2718849090a01bc01682530b5e066c459880919e609ec1008fbb033200340f387651db901be01682530b5e066c459880919e609ec62684a30f22136c1ff8199001a079c3b2806f1dae03e4352450d801a3b6226dc66f0b963ed42b88c80890b00b47dc83271fb211563379095079a3f5218bc27d017a000c4598809005a115418b8e9104a608047dd837f86fe3f1222ac42b01fd0c5e01684930f4a22cc40487e109c621841288b150b06066c13d800d0332079c18b85e309060dfc7dc40ff805a0b4a05ec0bd08aa09f407f81e58bfe30fa07fcf151e26136c39a80a5073a42a411040bd88aa09f42868c73001a00b424987bf116620240f280bd04a615dc10084f9017612140e785ff02ce37a205ecc731db63f647ea80bd01fd079601681e48a1b19940168605043e0b947478de504a2143427c421f805a087c17845598e4e274222ac27d08aa3c3c0068f131d6e126c0368f150bfe05440b382210b7e13e222ac45504f915168598de8890b3f3c7eb85c70d79115622a8597005a1674203838d0a891156459848510122d1c7df82010ae211547e24485805a2d1c27c81c9090a0fc402a906f215215648714485968e121434684831fa2073c6f3459d8b3a09447ff8e8e8b3b22cc40482011c163ffc7eb45979d1212d47058fc48a8b101c4598809005a0e1c50c8e0b0a8a094474582111cc915162c1820104f6076c7e644ad8746069c256437f87fe228c424837e864f0ffc2ce4301880e0af205ec4eb017909f6193801104fa3e4a140c5ff02cd09f600885971c4d0696128858309f216bc2d18593050209f418081a50a8a17b229fc53f00a5165e2cb80110bee3e1c2bdc2b71f45132e2bd859a8437094424182db0e1222dc265821b0f4e027e16684eb013d1816248906e8bef17dc0088e8507e20e1423f90a904a200343da85ff1d9e3ea47d58c2f0f4e162a25bc3f10a4a0bdc25584b71af517e6345867920de0eb409290e28bef165c0088faf1fde09c46ed45d1804e073c2e845b9886602922cbc59712e504fe09f8faa8b2f165c193459f822a193a2cbc59f0022389c7428fa3005e094400680051d9e21242d1847f070a10ac1ef85968b3f004474282511c4e18040b38ddb11ae009c27c4599804e377a194cfa906523e8a2cbc43f1f55158e7ca846b1e11155e46886e0893f181419f44338866127a29dc0950ab914762548fc88a1f1824743450587fa22e2278cac51f81136e2f88f1281d713fc07544d98a623e5226bc5f71f4106d624d81b485e7) (ReplayFast.packedGroup 6 0x3eda05cc0b90022389a05cc0111f4a004409680b9006e19b414e81050b9642fc52481b7051a1c94126824f02b2215416f8a0b0006066c01685ae820b00dc336829d001a0a34126824f1f5e0b347d38ecf1f52166c14385d10fc23c2c6ed85d31f4617fc1f883ed07b604141b5415783d61772096c03700220d1c00880b9006e3e947b48321209e3e9c14e82ba817302e40088328817300dc3389095017200dc066801107c63c2a05cc0b900223ea205cc011158500de05c80371e7902e601b80b91c3503267a0802f1e823d341918f42817302e4108803704fa16241018f40817302e413e803701660e1c2ff812d07e20fb435d83db02560322096c27d006e02cc2ff80b9025a084c2928b7d0e9a3f8c210814707de358c0b1412d817209f401b80b3042617fc2928b7d0e9a10841a083ef0242055c1aa812c8427084413e8037079e222434b828e842302e413e80371a0e02ca0eacf41028604362fa8f468173043410880b903aa09f401b8f571ade080a05cc211021a09f401b81d5001a3d0401783ff008a3b24017849b017233bc3b441d584fa00dc14080b2821b00dc08682110426374c13e802f006e125c42181d4842709f41ff802f006e125c42183b307420b2c1b441d583aa3d72108c27d006e07be21580b2821b00dc0868f41006e41e401b8f4304fa222445b827d006e02cc2ff8e791e9a1e647a582db1e8d043613e80370166314c0868f571ba2009c24990691cf63d645a4800d1d89043601b8f4304fa00dc73c80b318a607bc059810d1de907be7a582550d1d077e0168f0883ab0ffc45c41cd8d263ec20e5c02d1e1d069e246852316f2160421c413b84063e5208fc0a5004e3762074c4ef1f2901ce3488fe680df10ac0b340418b82385201bc0371c4a09f40748041006e01bc039863709220a5424c90fb09d614c443b407384fa03a401b80731f2d03a6020803700de03a42b18041006e09f409d811f1ffe3e520b3cfa10be63e6a08fc7990bde069c3cc85ef070e04040138dd902ce047a0d3c3871fbe259414b800d1dbd04ee02080371c163e52020c041027600dc13e85310405010609d804100de09f449390c8827700dc037804104fa069c0e58fa11f3e3e547cd87090a4a12dc2ff85f307b63a0c6ec83df0275072e0e580271f2a12dc6ec41cb95da0fda0d3cc731f29010601b8f97008200dc13e807387fe00bc50c8c0e808300dc7cd80371f2e010401b8f95006e01bc13e85ff00e6303a0d2c0bd014901ce03981a51f3217e46ec41a5804e156429c407389360e8c3718073169a19ec7cf418f88da283c0ac4041806e3e5c020827d006e3e847ce84cf0936303a020c03701023e5201bc03705ce09f4020818f1c560eec452418f8082380c01b80410cc206940c782e51c51063e718825110fa11ec2d582bf031e38b20d2c0370082382c714414387fe0f8208ec32f09fa013a020c03705ce00dc020802f0201010613e8037008204747d88143014a009c05e8ddd1f6611940d2800d1d0e11fc42b8ed104a20cb20d2c465001a11fc4958ed0831f09ec0cd8548828701041b1811d806e09f47ff811c817b117441c87890179047607f8101004e050c7e08ddf080e117441c811c8287009c07f8143023d059e363866108ca42a40c7849502d22f8a0a1c38708ba20e40a1816707f2063e330821108ca0bcc6bd41678d8e19841c88bdd09320e7417c8be30691050e1c38de5080e0a5c1088dc8823f009c22e88390f1202f47e48de11f8e092439a411d98ea42a2080c0ff014903e60068ed2808737a42f98de2808309f401b806f0082010c7d880f918a63eda07cc407052e0dfa05ec1a70746016e010805b17b9010e70580368083010462981ac80832c5c2f785291fc6198c1c382e5086e084c2c38142806f010c01b806f04fa38cc714825301d20e1c445846307520afc3cf904f063a09ec0bc81770392085c17a82ab017a01041ec80a51c6238b42c290bf001a380c5448e0d01ae170a020c253057e118c827817705560ea40bc82f5042e0c7422c902d08be22741c3818507fa01046598e3518421dc41ec88c70ffa0cbc5ee81ef098a18ac36186d9078502f636a82d9008232cc67d409b8dc638b2021c27d013601bc02180bd04a600bc07483870406174c27c85af0b0617ec4048041042e0aac3878c4d09320bd418e90c9020102f613e809b008600dc01784550ba6047c147409b80de010c01b827d013602f40138ddd00de09f40068e871da22d741e58fb2817b094c07483870082356c0068ed11f6a02f40d28e86813700dc7dc4043808638ac02188a5008609f401b83bb1c51010e04d80330086094c03780e901f200bc2e984f90b5e160c15b8809042e17ec2fa8c4d063a1a7207cc06f001a010c01b827d1f623b4424d8fb500da3edc2158fbb04363a1a04dc04304fa00dc037809b04a603a41c380f9005e174c27c85af0b06202410b82ab189a0c7417a8041056e17ec080cd8109e503e61298387008237747d88d5b1f76009c27c85af0b0615dc0e581cd03360aac13d82d1033200340f38ed1057a27443b4840507f613b4240409b8daa094c0748387013600bc2e984f90b5e160c40488b7042e0aac62682f5063a010416c881916de208a04dc2531bba02f47da404384fa00dc0218fb9005e0ffc7e18fd9023e0da2021cfb91fa2)) (q (ReplayFast.packedGroup 6 0x1e9482b42cb800e399215dc525037d08e601583b50ac208e42a742b980ba0292155cfc70be63f32152cfd90be63f4214ac0071c6508e63f68238850f3e542a58ed0823b00c408e428195da0424074427d9c1a00b475b426f80160172124cdb51c1909160ec817e84830e7439a42298e7a19a42fe90b70ae6060a113c6231bb908862a58650843f3ea42fa8fa281f73ea47d58e2701f63e9a10bc6010e2103ce1f980f282373b6408d8ed4842b38b408d8e30841706947cb41fb9c523ed439a8fb6839307247d841ef8a963b3a0f3c0311e8104ee09d8e2483b71a8435185cb0c8a180a0eacecd1ec63e720e8c2031c69072e30b8e2c839337741ee8e28838f3ea47e98fbf1f6a185c71741b781060c14786405d8b0a017471441a59d9a08447c9418f8306061e0c082af097a043a0b5c27b0263068c1d18cd7045a04c42ed415f86f209120adc54b1c1900062f9816700023eba0abc185210e1c720a7cfb31f4618347db413f88b22204812902d1f663e8c0d184090746335c11685db04f604c624c85c90ead04be3f688091b4104a60f68300824b130c2ad888f033606040bf824f0243072409440d58a963b4a000c43306c6159c3898de9004e0dcc000902d09261004834815d003a3252069c03b0f35026e33082f88083026c02040c9a14a057a062c5b10249026e0168220811f00c41d3401b82e2006a034c009006d019e241875a8043386c00fc01f018a043415b401f803e162401080a4808b0fc41c0906f072a11fc82e8d7a803f167c0f7808f1e86007c0224021805e3d0200fc01f016617fc1f886bb07b61a5c1fc84eb08ba2b94441401f813641e434b84e6803b126413d849d0f02125c84c8089003a0e24010801f030e03540698066803b09ec013849d0f02022415e8069030e04bc1e0801c818f20e442f86ec813702cc04d80450bfe422479e40459e820ffc01780451e99026e7a1808f88e202cc0f2866b03a901ae2ff80c6806f006c70d801b0022109c01b806b0022003400d909f0d2e3d0c79f8ec108de0322035c01b0076109c00d803700d619cc01d846905ca1a5c79f8f4107fe0a7429a82df024210f47a2406b853a2acc113806a811713fc1a6401b806e023c14e853502620b7c0458ab3049e006c01d812102b6126404d8e26826300dc045909f011e04fc14e85351566093c113867300760bf42a182eb000612c4358835706b207ec505819b038e177c0ee86450862114422b8053010616ba045c08f006e19cc14e808b08d22acc113853502ae05aa045c037053a023c3398535026205ac0458ab28263023c00d8c73000600ec7188e2707ce38a2096c03b1c4d01ae29a86730912055c358401b806e023c14e853502620b7c166801b027e427c559812d05ce0d8c090858f0e5a053c035849902b72b342af8594829f0d8c7dd8fb51f721c242ab857882430b9c14e8227156619cc2e590bf04f2063c35586cf0c62179a035c3ff005e00dc1738ab3044e00344588877106a13ac84c88a912ae227c090815b04f244cc1b381a503ba079c03586ee826304c4096814f00060d8c375414f803600dc09f808e826300dc047801b009f19cc84a401b801a006c76c801b025a023c01b813108d2053c68681b7093222a42758ed1005e013a0a7c5251152003476c84990b8a20e42274131811e04b400d81310006053c0068d0d0dd506de15c85c4829f1434016800d079a3b42098c01b001a3b6400d8037001a050475b840f1db9006e00d8037011e2acc14e8469060e022e162822705ce09e200dc08f007606dc10580371566093c14e80b5025a053c00182fd005a04c424c8a5b05e23edc1ff8a7d0116006c2d741b7806e023c05a81b71566149410a889f0242058489a41b795660a746398307058a14d411382eb06b20ccc5058397038d04fe33982e4825b04fc0478037076604b401d8f8700760ecc2bd41a58d56293a09fc037011e04fc339803b05ca3e8a096c46918e6000c016812d00761b6a09fc1a5011e00ec09f40ab807602ac76741a5811e04b401b81d1011d055e17386d0825b00ec07ccc731f4502f6651816e8173080c7d8408f817a02e401b808f213e38ac1c381b70ace06947de408f817a02e407c808f02ae38aa047ce2b006e023c001850710923f047d8865d119a10fa07cc0bd1c5602e405e812d006e03e414e914d060e093c35c8fc1080e0a746c583871f7e072c0ed8e8915923ef20e5cfc30e2e14b2096ce2b09e200dc06681cb014902f605c8387006e04b410b800d213e06dc05e8e291c1a38d471683a309fe2b820dbc66d053a172c0db90bf06de0a34126872510aa05645058337223a1ac42a385df06e2191205ec037213e0d8c00682b71da23ecc24d80bd0951086e7098ed0842f292401b42139d1a17cc74941eb801a057676e85f31dad04b605c812d035a07ac01b800d1c6238a470683fd02ba3d8c001808f1c6904b60f5812c8423126c22e8715107211fc8238ab6825b00dc14e866d070e38c409685cb01020dbc7178e3309a201c4137412d801a383424d812d0a3638b20f5c037025a0a74336838703d6172c0db828d049a093c006847508ba1f8c41c81770336282c42a82290bd20e7455b8bdd080e3b620f5c037025a00340f58ed71daa0fd476c41eb893607ac34380bd1f9107ae178851c825b19b45cc410585e2) (q (ReplayFast.packedGroup 6 0x118a02bc2d10d5101360038040808f061402b823504c6099c33982ef091612ac023804d02b207640bf82310111011e234823504c6099c25b80470a6e0db4030849e80af08d4133809504c619cc177848b02c212ac03780b5000e023c063873902b207641f9809900ad023e33980ab06c6023c70a81431e1901be08b818500dd045e11a826304ce19cc177848b095616f40ac81d902fe0d841f9816d063501be01d8013046a098c13381610ce60bbc023806f0125023e04780a4818f19cc14c82e1049902c63398035853600d204ac553083d024e0ec853b02b1022601d86ef00260cfc25980ec809b00ec16f80890025011e11a826304ce19cc177848b0956011c0ac81d9012a05fc2ae86ef044a0cfc07685ad0afe0212023c23504ce19cc177848b06b2419c0bf804721f203cc19f90e121a207fc21687490c89011e08b867305de122c04382df00c2011c0268093067e121c0424061822e0b7c030409d85361d1c5e2406fa11201bc301409b8e1229341154089853214d2037c0e105361d1c250403585be0932012c2cb1c050006000806f021200d401d8025030a3a0c6ec8f9f1f2e1e74241800b1c4a081404e80270ad6022484382bd148e05143f683f90c0202c40ab406f841600d603780010016026c020800f04920a0c01a8763162e305429483150835026e04081090b7101be000800b00ba026c005805d0802017410d80a48003009400080c702ba033c6ec8f9700de009c0148e251e1210940038aed0349057606380011f2a37647c9802b023e04e62158f9c819f19bc0d380ce818f000404080c6820b057402c8007039219dc76a40df9f5a3f447ea86771f95031e063805d000210040b787ed1012037c826858281bf017406f8fa31bba3b44714842b003a041206fc42b0c52037a08fc3fd052a179206fced91c623eac06f8de4818f00940008139036e143c063800721f608e408f82d282bb001c76c41398802001c768842b0a99047e12a828308fe07ca06fc01d0e1d020e0468525031e04dc89a830d021d000601280011f423a0c6ec827502ce3e6c2be811f0f121e9c2ba8e251e12001c76681a503123e5c09b8525030d00060128001010600d409c8249016e052406f9070829337a40138e3481bf010406f80271bc6049405f8de503ca166206fce2f017e38ac29282ec816f41cc6f34035804a061405a82830ec604dc0c082af0336037c861818d06aa0d7c3f687eb054e1e24821803518fa3a4c05b8e8c806b3a446f380d7029200d4534413985b20b2c12a800709aa3adc0ae8edd1dae118c38480bf10f63b4c09c8684817f17cc2ec82da81070004012805d01060164003823905a60a0c2878c7d017e202c2b48474817f0a0c63e80d7100a1eb48128db3017e40740c6856f065606845c6913085a7159476842399db63eb46f382391f710006012800502de20ec404800108020ca47ec8faf1dba3a4c6f48fd718fa001c1698e34865310040b7800510760d242be832906b637047428e651d1e0d1c701435b82de202463e800510763f3c7178de31f520b4c76b4349800a20ec76d8fd51f5a379c16c8e33068f0ab4169c01d0b890a561ef887280030014430802509ea17fc14a8fd91d263f4c61f8fc5014a2efc00084eb037e38d214ac16f080220240028861052a15f46f18e8d1f523b5c63e8c3f1f7e364c003801d1c5d0a5676d8de7054a30fc7e183dd052909be27f8bbe81b309541cc4025804a03641698e0b04dd0b4e7058c5305a5036601280d91bb205140138341801638920a2c03b1f2e00144308849028a056e7d084d906b63e5206cc0d902120404219815b0212002c00782490506102418b8de082b7036408481010866009c005800f02b50c5e1d5807881b309bc0804025804a0364705820a80df02940378aec841737647cd85a11f29036601281671bb20c5c06c802700523894784846b000e082a18bcdd904eb059c1a88f9481b3059c0524025804a382c06c41c99f7e3a347e38e2f026a0ca206cc2e70136031e02e8317000e18240158ddb1bbe06ac6e4409b88560b4a012c2e7039204041a080251bb6377c3308fff1bca19dc6f086c700f209d465d8499013500961a08025018e3ffc2194025805201047858f0f1cda3ffc78a86771e2201e41ce80250cbd031e01383410692061406c828308121d8c1a380c7025d0d1e1a38fa681b3009c1b38369049219847ff8e310cee38b421186c700f20eb413a8385051644cc06c4369800e19847ff8ed90cee3b543638079088e0eb413a8385092a0a2c0a9852107ad09d613a837b0d290d9e3288e268693061471580071da60a0c20487631f7a0d1e3cc84230bfe2b6c07a43419f7e3ea474681ab1bc63efc76b8fff0866001c1ee8e2e83930b9c0e4805d062e001c304802b1bd2376c6ef8dc909fe0cce14181b483930d8c200800510762184424832d039237a46ef835b1bb907261b183330682001c0e4871b1c560e9471a43419dba3b441d28ed286673ebc7d283a51f450cb60e38329800e3b5a193c5ff222d026e04d8be307ad0c8e09a8dc8863b1b1c85d43179f6201747d18e87000e3b440d5c283093606ac09743058a460bb2175c4b905d5086e007821a86033a140848e8e85fb002c70142f9801638aa17ace930bf63a1a179c1b701490bae332809b08f90b660038eda85a3) (ReplayFast.packedGroup 6 0x152c76d8edd1dae0954030866b082101d60238363003a3e7c7cd8f931f4208ac23a90690f1609bc7cb80071d9a015e5ef885d1f320f2c784404f86c610ac0d6404d83461874251830310762254812816a808f007400040359bb600a4785401d806a050400e4035807e01fc00e8057213e06b40238447006a19e41ce83ab009a3a1c7dc8fa30c6a126c37881fa809b022c84f81ad009e01d464885370099013e045909f088e06b4027826480ff011c00e8057213e3f047d88447006a19e478783ab0062047c7d2404f809e0a6c29b81d904ce060a027c671009e0b7427d404f8ce214dc17087410d6e2ad4835823a806b4424148807f0ce2023c0ac81b902fe0764171804f012a043c28b8035075e058a03fc2e1053642e202bc03f00ae00745f58671030a14240c0835f05220b2412384450b9501d617082992171015e03a8e8700ea0324043805708ba17847364075803a01fc02b8087049e01d47868475014a1ea4614834d090603c203ac057010e01d41318267003a0294220803101263c5c14d87410c6a02f424c86b4810f0074884827b010e03240444087803a01fc03a805704c60074884827b062611740cd81a310be05fc7e58bbf03ae0764275833b048501d603a801d00fe0bca03ac01d221209ec03a8fb303460c4c03fd09f035901d600e807f003a442413d805700ea06b4043808988123a2a043c0a500ba00ac08c8ddb0646378203ac01d05c6099c1db4057808e3ec402b8047039a18b4787405780ea011c0e680890016003c7d88047003a093c3388ca300ae021c0898e890b263b4a02bc01d221209ec171826304ce011c0ec815902fe066c118818d00a61fb41ef8cdb108e015c275878f0221022600e807fa1120b8c133867101a602f4027810f0a2e087413b4075808e3ec400e804708563efc7de8fa505823f0202bcca3079100d62db83ad0cf1007601f8047003a00d41f881fd018e35ec83790a909be44e486c401d803a00d402b8e911d260c047428e8d024a0bf202bc01d015601fc02b80751f5e3f5c00581490a3d01fe00e80ab1f5a3f447ea800b016e147a02bc0ed003a02ac219848300ae01d62198de31f52002c1388e2e80af0184127807e803b0074055843301da3a447498e8d1d1e049405c401d81da02ac01a839300ae11fc24183831fb2379c7ea839d003a19742818e3315c20b6202bc03501da0e4c12780ab0112015c00e80f71fa63f5c0588edd0a3e001c0a4401d870e011c0c28f1701be3f5403a8013016e38cc156801d05e103de04480611f9e02c476b8007025238ba076c03501da011c0558fc11f8a3efc0238fc30afa1e24744906f2152049423f839d1c560184003824f1da636ac0c040ed808e3efc02380ed1f4a02ac7e08fc31f8a049417c40ed808e02ac7e28035008e377c7448fc11f863efc2be85751e1e1e241c38185024a38ac0038ed317be3ef403a8392809b013405240ab949200d203fc181033602ac0af407584ce013c03a807f03fa0b0c1bd8bfb0b9901fe13182670b92031c043810b02b201fc0dc83d7086a0b0a063c3d121be0e048718384817b2fec53540b58caa06e40f1409ba0de1e741f890a921c6002c681407581360e1403a83450a42042c0a6814b0025022e13181bb0301019e4408130806b00fc01a80471f723a1c7d88483018e026201ac03500ce011c1b1808b075624b433c9103050a0f1431790888117022c7488e931d163a3427f8409038609ec16690848117022c052802f01ed022e00584ff087600bc05a403580ce00d47c38e851f5e022c7d64067808e00d47d28fc51f7e011c2be800b017900d601f803500ce3eec7438fb91f6a120c063806080cf00d41b18067040602e6108802480cf00d41b18067000e074427f8617016b0d347194067806a0d8c1de8edb00ce3b7201ac0b5008e3efc7d88fc506c602e42be8e2b0f1211d40038ed3008e3a245ef885d1f7a3c3c3368393011e098c01a8536816b00fc05a8fb91f7603b40b7857d1f6903b674380471f6201740038ed10162031e1278392816b02d40638e9305ea0e3c16586171c05031e05a836306a2379c0458de8816b011c6ef8fc500560e7c7df40b1890607d2055c183097a060204dc2af0622013a04ac41510960e12027c9d517aa0e12023c047009e025417185270d810256027867305de123404a8525028e22a41c0816907ad0256339809521a102667dc8fbb00c23ed2044c0891bcd02561b18235049e19cc177847f007e013c023803b020e025409f80991bce3a4476d802b0b450266044802b0132026c21740999d26168c76e40958ce6023c11a826301620564177848d037219540bf85b322564394076820903b5023e133906c811337a40308de2809f013c01d8f0b009e08d4127867305de11fc023803b1bb6015c742406f9f5e01847d4404f809e011c0448c73036e01bc78683cd1e29013e027808980de08d4127867305de11fc01f8f171e320184789406f808e01bc63981b7011219cc84a8e87023e3a3a044c67305de11fc11a824f00ae011c6398227014901be037803f1d2201bc33982ef007e08d4127847f008e0222037c06f0ce60bbc23f8235049e0184746867305de11fc11a824f00c2011c02b8de280c31c242f980608113015c6f3406f846a093c33982ef08fe01bc0238de880df015c749406184c2)))) (q (q (ReplayFast.packedGroup 6 0x66127806480030004012804700ea000401280470032019c7ff879900e61804211817b00a9006603780190002009403386611ffe1e6436380730c02108c0bd876304f6150403c86b2803301bc0008025008e00747c9806700fe0d547ff807300f6108c0bd801880f3001c1ae84bf0b7501561f8853f215100661f8906f00320db424a805502a60a2c17d90f880e31c4c219406780ce002c000802500e2011a033c0671d16000401280671ffe3a3474786771d09019e0128001008e019c03ac00b00e30fc483790a90f3a12541ca828b05f60282033c025008e085c0128001008e061403a824f1ffe10cc83790a9003211fc1d884610fea044c06d402580e23a1c0388e8d008e0004033834f004a24b403f8495011d009603385f500f201c4000808718a63a2c74781a3077e152c0124087895e17d4749854b01d60b2c0434067808e01e4038806700de3a14000807f1d120224629807b800201ec0cd80728113000404c8e9280cf01e40388e8500e217d42a58e8b0596019a03cc071003a3a0a038c071003a01e400087990bde0222047c661062e1b1c3a3850b0d5d02260078286810f00bc4164079810e00bc03c8071001e0e1c051833d0001021e03c8071001e023a03cc071003a01e4017834080f30404000407180e201e47d1407b80021b1c330874101120254358839d0a2a16ea03cc001008e01ec0438073033601fc33085cb00f20e7430180958d8e19843a0808903161ac2043c0711f4601ec0388fb31f6e19dc7da407b80e23e8c00080470cc2021c135807f0d8e0d643a386b10d5e09ec19882a30672126415880950bfa341c1b280a70c8e2ad403d83f9183e066c0aa409586c6116203ac661030601d42844087800201c46298363027d01ce07a817e80e300040238073010e01c403f836d06b2196c33186c700f208343a08133073a1264358819b04f60a8c5fa83191d9d02263a0856c80ff09ac0ec8245030606e4385407180fe01c410f8087044203ea043c07318a6000203fc07100e601bc027842b00fe3f247de81ab023e04140178e2c80ff10ac03f80671c5e038c7e7407f800e01fa038c071008e01cc04380010cc6425400e826b1f3a0ff408f8c2d005e3c2471280071d9a194c7cb849b157220c441b87810f3e1ebc0c48db303b209ec18e4087803a3e4c039801d1f363e6433b813880e701cc0438f8708ba174c713407380e6021c7c38220810f01cc023806f012a021c1b181d10002026465180a4810f01bc03980871f8a06ac0444087808e01cc03780950002021c04cc36d0cc21b1c2118465049e11fc1458bd918b61502043c00104d6001c7698283025e1d8c3d881d91b661e6424c80870c0502560378095009e071c0338fcd03963ef2033c3a30cee1024364847508b238c413d8066812b01bc0038073012a3ef40d58ed4812b013c2a58105081209ec23a845900cf1dcc8168066811f10042a840878e8e15b2039c07100e601bc00e80871f42389430b8f96810f01bc000801d1f423e5c00381d509fe3b3457081b5073a09ec33085cb0d8e0dda039c06f003a01cc0178f991c4a3e5c09a862080e700144248861003a056c00e807280eb1b2c27b4071803a3e4a037c2e70001016e1d188390f12016a032c47f00c1015e292814708ed00060328057003a000401d809a80cb015c00e80651d0a0004746808f1d1e15c441c807500ca015c0378c731d2501be032801d1d22015c000808f1d1e3a3402f81251c05019602b801d0002085c0328057003a0254000808f08660fc483790a903fa11fc20a839d0b92031c6bd806f1f863eb40de808680df41bc23f825500de117441c807480cb023c00e8057012a000404684b700be0fc483790a900ca11fc1ce80711fa23eb47ea8e3303263f2a038c43308c621ec23a880b04aa01bc11e8685017601c438487351fad025600e8f93011e3e74023801d00ae3e6c2b888390cee3e6403a808d096e017c1b683f10141023e02b801d0e260002043c2c717c501d61f890a903fa0e7406380fc80bf017c837406586da028202fc48b096e02341f881531af6017c0954057803a015c7ca84cd1d0e01947d8804f1f72120c04c85190c6a039c13d808e80cb01941b18d070359019602384ab0076007402b8f951f723a1c26680651c523ed42248287059a1fe423f848b01321ce4114836d029d019600e8007050d015e027806500ae152c23a800f00ea383401784a480eb002c02b4065803a015c140845d0ba60d0202bc057010e013c0328fa51c4e11d40178c0a80cb015c03a8095010e013c23982030f4a38ac7198065069a120c12a8449013e385204ac0c91d0a080c701408780ae021c10f8e27005e14ca043c0950cde021c84a81ac812b0d8c043c057008e021c23a84a507961102043c05700ea11d422e846304060ee43b9883910f208540b58e2c80eb00747c980e90275015e00e8057214a3a0c2a582ca80af015c043804f00ea001c06a854b077211cc76d827b111e095424186350d06023e24c86b912d1021e02b8075000e021c10f81ee810f19bc84a81ad0a963b64052832f006212648648eb680ff152c215811a80af00747c980571f2e03a400381a480af00740038ecd003a011c07484750f16015a03ac07506c601fc2a5832d05b2021c05f8089800e3b72043c363000e035203fc00706c6) (ReplayFast.packedGroup 6 0x1a476583b30312061a0c5c03b1d9d04de683813680ef38a403b8e2e831304c4732418780763cd400e8f3e830b094c5f2404381d21f8c021417b873a050c5ee416d913e12c40e2416b817a310a0a3c1b1028d02761ab809c82d301c4433416780023dba061c13b1edd02a605480c282a300840df842682170544085411b85aa046a0b2c9070171058e60680b8803b00047a0801d1e79057e0008f6c82bb3d3c0b7415b8002008c059415984a2042a07ec2d501f9055e124806480533c1c0148dd682ab0344032415380023cf20a7c0090302081c1ab8272829b40cc032414b800209e2082c49b0209052609d8e22826f0b9c4bc81b3030226cc09b90c504e60db432d81479812179a0a2c03b1f2500b60168064828740b405f414180c23de204ec66d013901d673e8f770b6a1f8c128817900ea2d0a08fcb43017a434c0bc411385ce3de2073c03b1eda001c1738f791c460c140738f7b1ed6047c074880b01323c1c25b80d11111039e003806f00763db408f88390226039c783411380763db402b806b093217147bb40e780763db40748007114601ba057c00b01cd015e02b82f680ab044c18a8d0b015d010e0218054807b010c01e413f80860d4209dc043040504e602184d2826b010c1e3413380860e2a098c04305fd04be021837c825b010c187412b80860d4a094c0430b55049e0218320824b010c14b4123808609fa090c0430879047e021828e8237010c2aa4119808640c208bc0430a7904460218518821f010c1de410d80860d32085c043057d041e02183a8820b010c38a4101808611ca07fc04308bd03f6021844881f7010c30a40f78086189a07ac04308ea1f8c5a2825d1cf903c661780ef8f4e0222076c4830f4a2b72075c043089903a6021847481cf388c013c02700c90066339823500320bba071c3170825037e021812281bb010c18940db8086059206ac4e91c49034e02182b6802b010c00a40b584ce09a433680c50b1e02d412640c980860842063c0430571031612d829d0cda0a3403e824c817f010c22c40258906009205ed04f0173010c23140898086117203bc06f1c4a01dc01086070fc600dc711806f033a05dc17388ae80ef022403b8e350086118c43d879f0f020004711800d1c1a380c12a8121031102261738e3280df010c03780890172388a044c0370366022205cc67300020f4c010406f808602e4711800100420b9c7168e0300de38ca05cc077006e123c173823504ce02242c7829d060e1d1c0d740b78366022418540b583220cdc0d78a0a8163010c225408385ce12dc04140a580860fda051c04315ee029203bc0770259023e021862c80ef341c718807700860ff422e832f1072211c24c8bdd21920e741c083df088226a2044c25b053a2acc505803f0a6a064403e858e80ef31cc71440718002008c010406580860292027c00900b9013603b8f6c80870134038804f0d3e023c00087130d2e010c0ce80a30112009c03240a3809e01c40f28071009e06fc275804d0d3e023c0008697033a084c2b3863d01fe0a92044c04f01021cba026c04d009e01c40048089006d01c6027808108650136026869f009e10cc0848196809b1a7c155804f086601c40478213009a028c58080010d2e068c2f780e50f32159c152863d1a9e13ac3f081bf00b61cba026c071011e0134219407180e2159c02781e5086501c61d1804f001201c4021872f004e22340f540ad801a3dca020c009008102ae0b88068814f321c15a8244814700b4014872f0cfa010a032c56b0fc2000434b8cc90b5e3a3412e82511fa201940b3409f8cde137423c409b84ba3a0204cc20104aa39f204acc731ef5023e7bd85f31ee902261728713036625e40c089b3016a078203dc0691e69007600e807b000200847a6847320d202247a19125093618ca044c00100f6008473c82e71e9614641418632803b02241c3801c8113000401180210daa002c03b407b80020d0c011810c80f3000406e8e93001e0eac0438079202a02241f28dff00f642a48014089a02a1f84827816f0112138480b408980160424730802f200501e6043819d0112353c56f87db01ae002c8128e1100f244bc77481091de1022601d80871d5a403c776825d033a353c3f087a7088630ba03cce691c2201e47794087800201fe005802080f700047a6802300163a4c7ec8e3500f3067412e802f0b5d01de0008f3f00463eba03ac07500763dd47bb81711cfa09442658f7307560374223867880eb3db403a8f771eea17c425684d11ee615c40529043088e0db441c80771e0e001c0628cfd02c63dbc29080ca80ef00c47b780811cfa144c7bd40759eda3ddc7658f751cfa12b42f885710b6a094406b80a51ee620e43d3885f101602b4376823d1ee203bc1e58f0680e700bc7b7406f833e08ca01ec321209e015200ac60b0cda000401e801500de000479f866d212a00047a684ff000200840c28e79000e0d347608f4b08522b82037c01500023d1479f80010c22008200ac015000219b401ec2e51e810056000806f002a3d0c1d980010796000c0f380a4802b00047a18001076600f40c281c11e8a068c0008ec1003a0b9c03b8e791e8e3d347a5801501ae105a037c001024d019e1f8901880cb0c0c20585ae80ab067c373838a808f077453d83090495009612e8060803b008c000842b084d)) (q (ReplayFast.packedGroup 6 0x20201bc01700023d1c00b80031bc60b9c7e8819d01e100c615d8018802f000c01a80171e6a2d0c173802b80ae3de200bc041006a005c11a8f6a802f00646838035002e1324177401785ce00d423f8f75006a3dec1278140800700640f280350032000c000800705ce00ac7b580432246005c19f809706da1bbc04e81d8802f00d40018007005600047b5839304ce448c335804902da0a6c0494003803219ac01a82e7000e00dc7b78f790072005c2d4804909621d140018acd013e1abc018847f1ef61ae479a803502de22dc33f86830e12026a00bc043002e0cfa021c4a709162b3200bc66b0032106404b80f307e6014c02381f9045e021400b80510c8a040c167403780560b9c01b808102a500e601580351ed500de0608018806b002401c8195006a0b9c01b8039027a028402189ab02f900e600c803505ce0284335803700720aa402681b1035e07640c189ab0069013601a801905ce19ac0508199009a26ac13982c50d6218ec61f404d830200da021c293027a30e201cc1b30b9607dc65f4035801200640f280c68053077c7124019806a00a402685352216010c0268673005200e402780192212056c7b7805f023a3c1a02fc0390032056c7bb401985ce00a4026910b0ce600e400c826301660f547bd8f7900be3dd200cc04d005219cc392910b016209e47bd8f7900323dd2027c039009e0004059840d0099017e014804d2216093c29a82cd0ce6018486d81c2809f01340b08f7518e63dec01c804d1bae0b9c7bc80190b4a39f40b580b2809b013401c804f00ee054a014c039009e00a4059806d00be01de173808080bf01b4026c039009a017a036c039005202cc206804d006a01b47bd8c731ede00a4234800305ce3de4339807706da0bbc070809e80ef00c401c8029016601345a181a9009a39f2036c039005202cc173804d1ef21b5461f860302c203d202bc0bd188639f2014c04d00da015c00082e71ef23dd400c8f7b08d200a4032406d806a015c11a826701160a6c29b405f809e3daa02bc04d0072013c03b404d806a02dc034404380d2098c03e4039807200d4021804d007631cc7d18469011e3c2a026c13700d1010e01d8039011a00ec7d78fa9008600fc00c8fac808701a401cc039028a19ac01d8f6d00020f5479f403980763db40008f3f009a3eac7d4802b0ff200e4268847f1f5a223c0c2403985da12e401a82e905d500d601c803b006a0b9c7d48fab1f4e3eb40508f6d0002138479f8e85209e2b9a01cc03b006a3e4c7d3802b0172413c01c800d1ed900e601d80011e7e31c47424035808602cc000805700723dd4050803480af3ddc067800d00563e7201cc66b05de122c17380ff113a015c325805f080e01b407b84990e5a00e202fc04301660224423800100be044c71180411ed6006411a826304ce3dec04a84690b7a14140498dd680bf0284006802b00123892021c0570156017c089819f05ce3f547e8864b024638cc0208f9f0ce6010a02fc0f901d6017c7118f750c96036407e8f7b0e1202e439a889710f617540b980fa81fb31cc7b78073079903660b28e7c80bf067c02f80711c6a05a406c84070695017e2ad805e81f33ddc0cf81651d1d03c60b280b909763a32075c007005602e433a904f01d612b47ba40eb833e04cc0bb827b047e020202bc05701d602cc0208f990ce600241ea8f7281d700040048f7280af3f247168fc701121cd4036813b073a12647d9805721520574788401b8036388a01ac0351f35037e00e8f6e81b3000427240cf81423dda060c03b002902c6173814a814b3eb40b28e8481430a7455980b500d102668318162811b00d47c940819d063e7c0ce816480ef00047b5407580563daa02fc1651c05013e02780b300be0b9c5a38ab10171017e02780b3006a01d2027c001006a08dc1738f790082119c0b380cf01063dec73e80fd1e0d0106003802a806b0034015c05f001200ac03b802b00ca19ac0c4802f05ce0bbc26680f11d0d00ae02f823700d20234015805f0082013c11b805f010601a2015c0a5007600ac6ed8237006a020402f808d8012020c1f8808d070202842308453018235ea040c05f00ca00ec7d18009005e389a01ac08108e100ae01a8065007600ac07c4035806a00cc01d814d1f4500d601d80811e7e00cc11b82e701063eb401a825f01b23a12040c0ab00bf062402f82830102026401d815881330004238408180be04440c4828300020b9c040852501be042a040c2e701020a0c00080991fb203ac7a6409981020a0c0588098821700840df80b28133000404c8f4c8163046c08540998002046c77a405f80be02640588f3480eb01d47ba40b1968602c41298112813302647bb81e502210266088823705ce3de463980831eea130c7bd8f072086026202fc1110076017c0094111822200ec7b6803b00023cfc473818882b30564742411185ce0624088818700023de473e82550cd60bbc078c47f01e1061e11b818703163de403285cf00623c1c73e8ac707963dca0c5c283031504460c481671ede0a0c173818d1eb2044473d418d846e03ac3218b0e831708dc097801c8313062c768818d046e31cc76e81891d9601a4041827d1d6e0b541738edb01b239920c4c001031200820c6c0091d9600040c48ec0812b02547b7418b831a062c0008ecb02760024706418d846e) (q (ReplayFast.packedGroup 6 0x3efc003802702763ec48548713073a1cd47e040078006001400b8f4300021072002c00b001e009c00380010022001471180c3001e009c00380050002388c0aa800121521c4c0158f74800b004c0078027019203a4002800d1c1a3b4409084070e263b62002c005001a0922009c00f004e003409d80c91c1900460038001001e009c0048022800f003c00b807b084e0054003400f802e01fc00780110002417a007c011000200a40848f751eee162c42f804502a9002e00b800b1e8a00047b9801b001e032476a400f802e3d1400080ac80170064005800f0026001c71180070046009a003c027002e00040a9801d004239e40a884eb000e0ccc7604013802e021c82f400f8016005c02c801f0002009401380af001e375c0098f6f00e604d2012c017003e00047ba8025002e00b409d80de805b005c00f80010e2642a4015c2411eed009600b801f00020552005c00b002e007c0008025005301cc0324025801600a401280268053005c00f8001007e3de40168f07019a3dec7ba857d107239f4086806509d6032c068400b801600a400b81148017005c014807b00423d24005801480530004711800b004e0004011c00701923b2a00cc0190022009c004800d00463b64706842b1dba185c768871302ad008e00880c9004d006e0088026803300440068009004e006c011849b003238940a185c4804701a40628ecc8037004401380090c3608dc00d88a5080e00a4011817b0701008e03481b302fe26cc0c0845b028e09ca00dc23700d206cc0c0824f0022009c0bf849b1976116c693839d156e20dc821901b04f624640148030802f00f4011817100d2006c00b819d025200aa011c035002f000c0b880690036008c00b819d025e04c40b2816304f63e5c18f8fc28027019c009402382e201a400d819d02e201a400d802f004e012c01180db006604ec02181ed1d0e1c4c7474033805e009c064803d0066380c0948e24806705c4034801b000e0104732402382e201a400d802f004e00cc0118e9302523e8400a80c9006d00ce0b880690036008c025802f004e00e4019803b00863f34044805b00c9010e094817100d2006c07f80db01ba01940b18117119e0c940f4806304b2095c09282891026204440d882305ae046201dc17100d2067400d403382e201a400d819d007204a40b880690036049c0b28163209e21e412c825702ea00cc7e5812d1f3100ce0b88069003600bc01380db041e0374192803300962e0c3b887f70ffa074c33b81f0807300bc013817100d2006c019802300963a4c6708e8b033e00e470180070432399201cc0bf205a03a43b9812710f2185c2ad8e871d1e17fc116402f82e201a400d8023070e002c01d802f1d263a2c701819f0112156c18085d31d0d00be005817100d2006c0178101033a41a40948065008a0352017c03b001605c4034801b005e38b40cf81651c66199c01c402f80ca05c4034801b005e06740b880690036059408080dd02c641a413d824f008a2ff47dc403b801605c4034801b004601e4033892d001e11fc032875b1d0e3b44714803b07d613a2020c1311d9900f6336817100d20f5400d403b82e201a4589801a807305c4034801b007a38b201bc17100d2006c01180911db900d60b88069003637040958e8c805705c4034801b1bb204ac7cd401b80363dd2012c0030212038a00dc0031ee200d401380251eee00ac7b783fd00360494765401b80563dbc01a80270276006a015c003005600947bb8035004e3dc4854839d06ea1cd401b401b800e006a015c003006a009c7b88b43023e3dac0158e7d017a02240bc87b1049e2ff413d829f1d96041424d80a880572d0c0154025800600d40138f71007617fc01281391d95009601a8027007203a47bc800700823c1c07a8003007600e47bc8f710c8239f40128f7a8083228c711403b80723dbc01d842b1ef500ee0018f710112217c7bc826f1cf900e601c8fff1edd00e60018f71006a009c09d810f006f006c0038eca806b00d40578dd6806b000c0058e231ee2022442f80450ba63dba013c02700d200d47b64027804e00047b68fa30012034c7134027806e376c0008f6d0012009c7134037806e00047b68009014e003474283591d9e035c1f890a90cb21fd402980ef00a900de0018fa502be003401b8fad1d9e3a1406b80ed020100de7c9801902bd00d60008f3f033a00d404c8f92806b000479f819d025a0292018c069036625e44d98223029d00a603481b30a920a4c15090dd04da100c4bc401980d20a7405a914c802f3a24001c031002e000c07487e31a89000e01c80350032000c0148064806b19cc01883d5002d006601a8017039e019401c8031002e00642068037096e13a200cc039000600646ec806b00b900e601b8031002e00640ce8065005e04c40b18e87064e2d1a01bc0170062000c0378e250262380a01ac03b1f52000c717803505ce3f4201ac0310032034c7da80e9006a3e6c03582b31e2500d600c85ff000600c40388017046e041c07280ba806300d400c803b1eda00c47b782e501ce19cc03a4031806a000c0a440178006008401a80030002388c01d8f6d018600640008035002e3c1c0358082802f000400180350145000e0018017000200dc01c8dcf008231cc01883348083005c00080030072373c09f8f408073005c1738041081a) (ReplayFast.packedGroup 1 0x600140058ddf0112001c0138003000a005c7a180011ee20e6c0048e2a8017000c00280171e8600047b880091c56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34634 : (runProg 6 (evenMask 217) (s34634,get4 s34634 0) p34634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h21 h50 h51 h57 h67 h74 h85 h98 h114 h115 h118 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s34634 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3543,(R Z7811 u118 118),(R u1 Z13 1)⟩,⟨(R Z1195 u85 85),Z4757,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1993,Z5585,Z1993,Z1993⟩,⟨(R u113 Z2724 113),(R Z7037 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u67 Z345 67),Z3764,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1372,Z4933,Z1372,Z1372⟩,⟨Z2139,(R Z5887 u74 74),Z2139,Z2139⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7222 u74 74) u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z647,Z4009,Z647,Z647⟩,⟨(R u32 Z1533 32),Z5146,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2313,Z6272,Z2313,Z2313⟩,⟨Z3155,Z7407,Z3155,Z3155⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4375,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5336,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2433 112),(R (R Z6491 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3351,Z7598,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),Z3613,(R u4 (R (R Z164 u2 2) u3 3) 4),(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,⟨(R u32 Z1221 32),Z4785,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2017,Z5704,Z2017,Z2017⟩,⟨Z2796,Z7089,Z2796,Z2796⟩⟩,⟨⟨(R Z404 u68 68),Z3825,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u123 Z1404 123),Z4983,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R Z2214 u59 59),Z6080,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u123 Z3028 123),(R (R Z7260 u74 74) u118 118),(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨Z695,Z4073,Z695,Z695⟩,⟨(R u32 Z1575 32),Z5194,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2336,(R (R Z6353 u21 21) u85 85),Z2336,Z2336⟩,⟨Z3203,(R Z7439 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u4 Z995 4),Z4539,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R u4 Z1827 4),Z5429,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u48 Z2469 48),Z6616,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3413,(R (R Z7642 u21 21) u85 85),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3663,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1281,Z4816,Z1281,Z1281⟩,⟨(R u48 Z2038 48),Z5748,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2835 u115 115),Z7137,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3861,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5067,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2242,Z6142,Z2242,Z2242⟩,⟨(R Z3075 u59 59),(R (R Z7308 u21 21) u85 85),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z746,Z4155,Z746,Z746⟩,⟨(R u96 Z1607 96),Z5230,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2359 48),(R Z6432 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u123 Z3250 123),(R (R Z7504 u21 21) u85 85),(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩,⟨⟨(R Z1038 u68 68),Z4647,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1891,Z5460,Z1891,Z1891⟩,⟨(R u112 Z2487 112),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3451,(R (R Z7669 u21 21) u85 85),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z310,Z3706,Z310,Z310⟩,⟨Z1333,Z4904,Z1333,Z1333⟩,⟨(R u112 Z2074 112),Z5832,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u123 (R u113 Z2921 113) 123),Z7171,(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z3881,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨Z1505,Z5104,Z1505,Z1505⟩,⟨(R u112 Z2280 112),(R (R (R Z6187 u21 21) u74 74) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3127 u57 57),Z7362,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4255,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1649 96),Z5269,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2401,(R (R Z6466 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3319,Z7551,Z3319,Z3319⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4733,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1927,Z5508,Z1927,Z1927⟩,⟨Z2673,(R (R Z6976 u21 21) u85 85),Z2673,Z2673⟩,⟨Z3495,Z7706,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3560,Z7822,(R u67 (R u65 Z126 65) 67)⟩,⟨Z1199,Z4762,Z1199,Z1199⟩,⟨Z1998,Z5623,Z1998,Z1998⟩,⟨Z2743,(R Z7047 u74 74),Z2743,Z2743⟩⟩,⟨⟨(R u4 Z354 4),Z3771,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R Z1383 u59 59),Z4939,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R Z2162 u34 34),Z5951,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2978,(R (R (R Z7231 u21 21) u74 74) u85 85),Z2978,Z2978⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4033,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),Z5160,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2317,Z6282,Z2317,Z2317⟩,⟨Z3163,(R (R Z7423 u21 21) u85 85),Z3163,Z3163⟩⟩,⟨⟨(R Z958 u51 51),Z4391,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1770,Z5362,Z1770,Z1770⟩,⟨(R u112 Z2437 112),Z6512,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3357,Z7609,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3617,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1236 96),Z4800,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2021,Z5720,Z2021,Z2021⟩,⟨(R Z2810 u51 51),(R (R Z7110 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z475,Z3829,Z475,Z475⟩,⟨Z1413,Z5053,Z1413,Z1413⟩,⟨Z2219,(R Z6104 u74 74),Z2219,Z2219⟩,⟨(R u123 Z3037 123),(R (R Z7267 u74 74) u118 118),(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨(R Z720 u74 74),Z4091,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1579 32),Z5202,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2341,Z6360,Z2341,Z2341⟩,⟨(R Z3208 u118 118),(R Z7456 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u4 Z1008 4),Z4557,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u98 Z1846 98),Z5434,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2474 112),Z6660,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3420,(R (R (R Z7655 u21 21) u85 85) u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z288,Z3670,Z288,Z288⟩,⟨(R (R Z1304 u73 73) u81 81),Z4821,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2045 48),Z5764,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2840,Z7142,Z2840,Z2840⟩⟩,⟨⟨Z544,Z3866,Z544,Z544⟩,⟨(R u96 Z1457 96),Z5071,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),(R Z6152 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u123 Z3081 123),Z7319,(R u123 Z3081 123),(R u123 Z3081 123)⟩⟩,⟨⟨Z761,Z4183,Z761,Z761⟩,⟨(R u32 Z1630 32),Z5253,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2363 48),(R (R Z6449 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3257,(R (R Z7508 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨Z1095,Z4681,Z1095,Z1095⟩,⟨Z1896,Z5468,Z1896,Z1896⟩,⟨(R u113 Z2515 113),(R (R Z6920 u21 21) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3456,(R (R Z7674 u21 21) u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3716,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1342,Z4909,Z1342,Z1342⟩,⟨(R Z2105 u9 9),Z5837,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u123 (R u113 Z2930 113) 123),(R Z7187 u74 74),(R u123 (R u113 Z2930 113) 123),(R u123 (R u113 Z2930 113) 123)⟩⟩,⟨⟨Z618,Z3885,Z618,Z618⟩,⟨Z1515,Z5122,Z1515,Z1515⟩,⟨(R u112 Z2287 112),(R Z6202 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3133,Z7376,Z3133,Z3133⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4305,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1653 96),Z5287,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2405 48),(R (R Z6472 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3323,Z7563,Z3323,Z3323⟩⟩,⟨⟨Z1154,Z4742,Z1154,Z1154⟩,⟨(R Z1950 u34 34),Z5543,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z6981 u21 21) u85 85),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3501,Z7717,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3572,(R Z7836 u118 118),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u32 Z1206 32),Z4768,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2006,Z5649,Z2006,Z2006⟩,⟨Z2754,Z7067,Z2754,Z2754⟩⟩,⟨⟨(R u4 Z372 4),Z3794,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R u123 Z1390 123),Z4952,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R u98 Z2170 98),Z6040,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2988,(R (R (R Z7235 u21 21) u74 74) u85 85),Z2988,Z2988⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4043,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1557 96),Z5178,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2327,Z6300,Z2327,Z2327⟩,⟨Z3176,(R (R Z7428 u21 21) u85 85),Z3176,Z3176⟩⟩,⟨⟨Z967,Z4407,Z967,Z967⟩,⟨(R (R Z1791 u3 3) u51 51),Z5393,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2458 48),Z6574,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3384,Z7619,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3642,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1244 96),Z4804,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2025,Z5730,Z2025,Z2025⟩,⟨Z2817,(R (R Z7114 u21 21) u85 85),Z2817,Z2817⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3842,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1425 32),Z5059,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u123 Z2227 123),(R (R Z6122 u21 21) u85 85),(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R u123 (R Z3047 u115 115) 123),(R Z7282 u74 74),(R u123 (R Z3047 u115 115) 123),(R u123 (R Z3047 u115 115) 123)⟩⟩,⟨⟨Z735,Z4109,Z735,Z735⟩,⟨(R u96 Z1599 96),Z5208,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2345,Z6400,Z2345,Z2345⟩,⟨Z3226,Z7478,Z3226,Z3226⟩⟩,⟨⟨Z1017,Z4607,Z1017,Z1017⟩,⟨(R Z1869 u68 68),Z5438,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2478 112),(R Z6680 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3428,(R (R Z7660 u21 21) u85 85),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3680,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1315,Z4860,Z1315,Z1315⟩,⟨(R u112 Z2058 112),Z5788,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2866,(R Z7147 u118 118),Z2866,Z2866⟩⟩,⟨⟨(R u67 Z558 67),Z3870,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1479,Z5083,Z1479,Z1479⟩,⟨(R u48 Z2259 48),Z6166,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3092,(R (R Z7335 u21 21) u85 85),Z3092,Z3092⟩⟩,⟨⟨Z772,Z4211,Z772,Z772⟩,⟨(R u32 Z1639 32),Z5260,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2377 112),(R (R Z6457 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7518,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z1116 u21 21),Z4703,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1905,Z5480,Z1905,Z1905⟩,⟨Z2646,Z6951,Z2646,Z2646⟩,⟨Z3463,(R (R (R Z7679 u21 21) u85 85) u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3739,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1355,Z4913,Z1355,Z1355⟩,⟨Z2110,Z5864,Z2110,Z2110⟩,⟨(R u113 Z2937 113),(R Z7193 u74 74),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z627,Z3981,Z627,Z627⟩,⟨Z1519,Z5138,Z1519,Z1519⟩,⟨Z2305,(R Z6230 u74 74),Z2305,Z2305⟩,⟨Z3145,Z7394,Z3145,Z3145⟩⟩,⟨⟨Z883,Z4329,Z883,Z883⟩,⟨(R u96 Z1657 96),Z5304,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2409 48),(R (R Z6477 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3327,(R (R Z7571 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨(R Z1172 u21 21),Z4749,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u98 Z1957 98),Z5558,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u49 Z2682 49),(R Z7004 u118 118),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3508,Z7731,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),Z3589,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u32 Z1215 32),Z4775,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2013,Z5671,Z2013,Z2013⟩,⟨(R Z2759 u50 50),Z7075,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z395,Z3813,Z395,Z395⟩,⟨Z1398,Z4961,Z1398,Z1398⟩,⟨Z2189,(R (R Z6054 u21 21) u85 85),Z2189,Z2189⟩,⟨(R Z2996 u114 114),(R (R Z7243 u74 74) u118 118),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z678,Z4057,Z678,Z678⟩,⟨(R u96 Z1561 96),Z5186,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2332,Z6314,Z2332,Z2332⟩,⟨Z3182,(R (R Z7433 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4519,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u67 Z1809 67),Z5417,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u48 Z2462 48),Z6602,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3395,(R (R Z7637 u21 21) u85 85),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z261,Z3649,Z261,Z261⟩,⟨Z1255,Z4809,Z1255,Z1255⟩,⟨Z2029,Z5743,Z2029,Z2029⟩,⟨Z2827,Z7122,Z2827,Z2827⟩⟩,⟨⟨Z519,Z3854,Z519,Z519⟩,⟨(R u96 Z1440 96),Z5063,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u123 Z2231 123),Z6134,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z3052,Z7298,Z3052,Z3052⟩⟩,⟨⟨Z739,Z4123,Z739,Z739⟩,⟨(R u96 Z1603 96),Z5214,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),(R (R Z6404 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3235,Z7493,Z3235,Z3235⟩⟩,⟨⟨Z1028,Z4633,Z1028,Z1028⟩,⟨Z1881,Z5442,Z1881,Z1881⟩,⟨(R u112 Z2482 112),Z6887,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3437,(R (R Z7664 u21 21) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z300,Z3699,Z300,Z300⟩,⟨Z1324,Z4875,Z1324,Z1324⟩,⟨(R u112 Z2067 112),Z5813,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2888 u118 118),Z7154,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z568,Z3877,Z568,Z568⟩,⟨(R Z1490 u21 21),Z5097,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2273 112),(R Z6178 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3109,(R (R Z7339 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z777,Z4237,Z777,Z777⟩,⟨(R u96 Z1645 96),Z5264,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2387 112),(R (R Z6462 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7543,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1138,Z4719,Z1138,Z1138⟩,⟨(R (R Z1920 u69 69) u97 97),Z5500,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6971 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3488,(R (R Z7686 u21 21) u85 85),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z335,Z3760,Z335,Z335⟩,⟨(R Z1359 u74 74),Z4923,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5869,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2959,(R (R (R Z7203 u21 21) u74 74) u85 85),Z2959,Z2959⟩⟩,⟨⟨Z634,Z3993,Z634,Z634⟩,⟨(R u32 Z1523 32),Z5142,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2309,(R (R Z6248 u21 21) u85 85),Z2309,Z2309⟩,⟨Z3151,Z7402,Z3151,Z3151⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4353,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5312,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2429 112),(R (R Z6482 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3335,(R (R Z7575 u21 21) u85 85),Z3335,Z3335⟩⟩,⟨⟨Z1184,Z4753,Z1184,Z1184⟩,⟨Z1977,Z5579,Z1977,Z1977⟩,⟨(R u49 Z2693 49),(R Z7017 u118 118),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3533,Z7775,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3553,Z7816,(R u1 Z14 1)⟩,⟨(R Z1196 u85 85),Z4758,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1994,Z5586,Z1994,Z1994⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R (R Z7041 u21 21) u74 74) u85 85),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z346,Z3765,Z346,Z346⟩,⟨Z1374,Z4936,Z1374,Z1374⟩,⟨Z2146,(R (R Z5906 u21 21) u85 85),Z2146,Z2146⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7227 u21 21) u74 74) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z648,Z4011,Z648,Z648⟩,⟨(R u32 Z1534 32),Z5147,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2314,(R Z6274 u118 118),Z2314,Z2314⟩,⟨Z3156,Z7408,Z3156,Z3156⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4383,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5337,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2434 112),(R (R Z6492 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3352,Z7606,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z3614,(R u4 (R (R Z165 u2 2) u3 3) 4),(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨(R u96 Z1229 96),Z4790,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2018,Z5706,Z2018,Z2018⟩,⟨Z2797,(R (R Z7095 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R Z405 u68 68),Z3826,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u123 Z1405 123),Z5001,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R Z2215 u59 59),(R Z6084 u118 118),(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R u123 Z3031 123),(R Z7262 u74 74),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z697,Z4077,Z697,Z697⟩,⟨(R u32 Z1576 32),Z5196,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2338,(R (R Z6354 u21 21) u85 85),Z2338,Z2338⟩,⟨(R Z3205 u118 118),Z7440,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u4 Z999 4),Z4547,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R u4 Z1828 4),Z5431,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u48 Z2471 48),Z6620,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3415,(R (R Z7652 u21 21) u85 85),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3665,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1287,Z4817,Z1287,Z1287⟩,⟨(R u48 Z2039 48),Z5749,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2836 u115 115),Z7138,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3862,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z5068,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2243 48),Z6146,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3077 u59 59),Z7309,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z747,Z4167,Z747,Z747⟩,⟨(R u96 Z1608 96),Z5236,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2360 48),Z6436,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3252,(R (R Z7505 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨(R Z1039 u68 68),Z4649,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1892,Z5462,Z1892,Z1892⟩,⟨(R u49 Z2500 49),(R Z6909 u74 74),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3452,(R (R Z7670 u21 21) u85 85),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z316,Z3708,Z316,Z316⟩,⟨Z1335,Z4905,Z1335,Z1335⟩,⟨(R u112 Z2076 112),Z5833,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2924 113),(R Z7173 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z614 u74 74),Z3882,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1511,Z5107,Z1511,Z1511⟩,⟨(R u112 Z2281 112),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3130 u57 57),Z7364,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4259,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1650 96),Z5272,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2402 48),(R (R Z6468 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3320,(R Z7557 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z4735,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1932,Z5537,Z1932,Z1932⟩,⟨Z2674,(R (R (R Z6977 u21 21) u85 85) u118 118),Z2674,Z2674⟩,⟨Z3496,Z7708,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3561,(R Z7826 u118 118),(R u67 (R u65 Z127 65) 67)⟩,⟨(R Z1200 u85 85),Z4763,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2001,Z5624,Z2001,Z2001⟩,⟨Z2748,(R Z7050 u74 74),Z2748,Z2748⟩⟩,⟨⟨Z356,Z3773,Z356,Z356⟩,⟨(R Z1385 u59 59),Z4940,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u98 Z2164 98),Z6030,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2979,(R (R (R Z7232 u21 21) u74 74) u85 85),Z2979,Z2979⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4035,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1548 96),Z5164,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2318,Z6284,Z2318,Z2318⟩,⟨Z3165,(R (R Z7425 u21 21) u85 85),Z3165,Z3165⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4397,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1787 u3 3),Z5368,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2453,Z6524,Z2453,Z2453⟩,⟨Z3359,(R Z7613 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3618,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1238 96),Z4801,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2022,Z5721,Z2022,Z2022⟩,⟨(R Z2813 u51 51),(R (R Z7111 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z478,Z3830,Z478,Z478⟩,⟨(R u32 Z1418 32),Z5056,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u123 Z2223 123),Z6108,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u123 Z3041 123),(R Z7269 u74 74),(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨Z721,Z4093,Z721,Z721⟩,⟨(R u32 Z1580 32),Z5203,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2342,Z6378,Z2342,Z2342⟩,⟨(R Z3210 u118 118),Z7458,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u4 Z1009 4),Z4573,(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨(R u98 Z1847 98),Z5435,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u112 Z2475 112),Z6670,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3422,(R (R Z7656 u21 21) u85 85),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z289,Z3672,Z289,Z289⟩,⟨(R (R Z1305 u73 73) u81 81),Z4840,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2047 48),Z5765,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2841,Z7144,Z2841,Z2841⟩⟩,⟨⟨Z545,Z3867,Z545,Z545⟩,⟨(R u96 Z1458 96),Z5072,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2253 48),Z6154,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u123 Z3082 123),(R (R Z7320 u21 21) u85 85),(R u123 Z3082 123),(R u123 Z3082 123)⟩⟩,⟨⟨Z763,Z4187,Z763,Z763⟩,⟨(R u32 Z1631 32),Z5257,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2364 48),(R (R Z6450 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3261,(R (R Z7509 u21 21) u85 85),Z3261,Z3261⟩⟩,⟨⟨Z1107,Z4685,Z1107,Z1107⟩,⟨Z1897,Z5469,Z1897,Z1897⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z6932,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,⟨Z3458,(R (R Z7675 u21 21) u85 85),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3719,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1348,Z4910,Z1348,Z1348⟩,⟨(R (R Z2107 u9 9) u57 57),Z5849,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u123 (R u113 Z2933 113) 123),(R Z7188 u74 74),(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨Z621,Z3886,Z621,Z621⟩,⟨(R Z1516 u85 85),Z5127,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2295,(R Z6206 u74 74),Z2295,Z2295⟩,⟨Z3134,Z7379,Z3134,Z3134⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4315,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1654 96),Z5293,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z6473 u21 21) u85 85) u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3324,(R (R Z7567 u21 21) u85 85),Z3324,Z3324⟩⟩,⟨⟨Z1165,Z4743,Z1165,Z1165⟩,⟨(R u98 Z1951 98),Z5547,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7001,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3503,(R Z7718 u118 118),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z3574,(R Z7845 u118 118),(R (R u67 Z139 67) u68 68)⟩,⟨(R u32 Z1209 32),Z4769,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2007,Z5652,Z2007,Z2007⟩,⟨(R Z2755 u50 50),Z7068,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z377,Z3799,Z377,Z377⟩,⟨(R u123 Z1395 123),Z4953,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u98 Z2176 98),Z6042,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2991,(R (R (R Z7237 u21 21) u74 74) u85 85),Z2991,Z2991⟩⟩,⟨⟨Z671,Z4047,Z671,Z671⟩,⟨(R u96 Z1558 96),Z5183,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2328,(R (R Z6301 u21 21) u85 85),Z2328,Z2328⟩,⟨Z3177,(R (R (R Z7429 u21 21) u85 85) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u67 Z968 67),Z4415,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1796,Z5394,Z1796,Z1796⟩,⟨(R u48 Z2459 48),Z6580,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3385,(R (R Z7634 u21 21) u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z247,Z3644,Z247,Z247⟩,⟨(R u96 Z1245 96),Z4805,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2026,Z5733,Z2026,Z2026⟩,⟨Z2821,(R (R Z7115 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3843,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1426 32),Z5060,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2228,(R (R Z6123 u21 21) u85 85),Z2228,Z2228⟩,⟨(R u123 (R Z3049 u115 115) 123),(R (R Z7284 u74 74) u118 118),(R u123 (R Z3049 u115 115) 123),(R u123 (R Z3049 u115 115) 123)⟩⟩,⟨⟨Z736,Z4113,Z736,Z736⟩,⟨(R u96 Z1600 96),Z5209,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2346,(R (R Z6401 u21 21) u85 85),Z2346,Z2346⟩,⟨(R Z3232 u59 59),(R Z7479 u118 118),(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩,⟨⟨Z1019,Z4613,Z1019,Z1019⟩,⟨Z1871,Z5439,Z1871,Z1871⟩,⟨(R u112 Z2479 112),(R Z6686 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3430,(R (R Z7661 u21 21) u85 85),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3684,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1316,Z4868,Z1316,Z1316⟩,⟨(R u112 Z2061 112),Z5792,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2872,Z7151,Z2872,Z2872⟩⟩,⟨⟨(R Z561 u73 73),Z3871,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1482,Z5089,Z1482,Z1482⟩,⟨(R u48 Z2260 48),(R Z6174 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3104,(R (R Z7336 u21 21) u85 85),Z3104,Z3104⟩⟩,⟨⟨Z773,Z4221,Z773,Z773⟩,⟨(R u32 Z1642 32),Z5261,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2378 112),(R (R Z6458 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7531,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z1119 u21 21),Z4707,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1911,Z5483,Z1911,Z1911⟩,⟨Z2647,Z6952,Z2647,Z2647⟩,⟨Z3464,(R (R (R Z7681 u21 21) u85 85) u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3756,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R Z1356 u74 74),Z4916,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2115,Z5865,Z2115,Z2115⟩,⟨(R u113 Z2939 113),(R Z7196 u74 74),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z628,Z3985,Z628,Z628⟩,⟨(R u32 Z1520 32),Z5139,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2306,Z6244,Z2306,Z2306⟩,⟨Z3146,Z7396,Z3146,Z3146⟩⟩,⟨⟨Z894,Z4333,Z894,Z894⟩,⟨(R u96 Z1658 96),Z5305,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2410 48),(R (R Z6478 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3328,(R (R Z7572 u21 21) u85 85),Z3328,Z3328⟩⟩,⟨⟨Z1173,Z4750,Z1173,Z1173⟩,⟨(R u98 Z1963 98),Z5561,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u49 Z2686 49),Z7005,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3527,Z7769,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),Z3591,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u32 Z1216 32),Z4776,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2014,Z5679,Z2014,Z2014⟩,⟨Z2787,(R (R Z7083 u21 21) u85 85),Z2787,Z2787⟩⟩,⟨⟨(R Z400 u68 68),Z3820,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u123 Z1399 123),Z4969,(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨Z2204,(R (R Z6056 u21 21) u85 85),Z2204,Z2204⟩,⟨(R Z2997 u114 114),(R Z7257 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z680,Z4061,Z680,Z680⟩,⟨Z1572,Z5189,Z1572,Z1572⟩,⟨Z2333,Z6315,Z2333,Z2333⟩,⟨Z3184,Z7435,Z3184,Z3184⟩⟩,⟨⟨Z989,Z4523,Z989,Z989⟩,⟨(R (R Z1812 u97 97) u115 115),Z5418,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2463 48),Z6604,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3397,(R (R (R Z7638 u21 21) u85 85) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z262,Z3651,Z262,Z262⟩,⟨(R (R Z1278 u9 9) u57 57),Z4810,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2030,Z5744,Z2030,Z2030⟩,⟨Z2828,(R Z7123 u118 118),Z2828,Z2828⟩⟩,⟨⟨Z522,Z3858,Z522,Z522⟩,⟨(R u96 Z1444 96),Z5064,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u123 Z2232 123),Z6136,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3066,Z7301,Z3066,Z3066⟩⟩,⟨⟨Z740,Z4131,Z740,Z740⟩,⟨(R u96 Z1604 96),Z5217,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),Z6414,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3236 u59 59),Z7497,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z1030,Z4635,Z1030,Z1030⟩,⟨Z1885,Z5453,Z1885,Z1885⟩,⟨(R u112 Z2483 112),(R (R Z6889 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3439,(R (R Z7666 u21 21) u85 85),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z304,Z3701,Z304,Z304⟩,⟨Z1326,Z4878,Z1326,Z1326⟩,⟨(R u112 Z2070 112),Z5815,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2890 u118 118),Z7155,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u4 Z579 4),Z3878,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1498,Z5100,Z1498,Z1498⟩,⟨(R u112 Z2274 112),(R Z6184 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3115,(R (R Z7340 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4239,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1646 96),Z5265,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2388 112),(R (R Z6463 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7545,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z1142 u85 85),Z4721,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5501,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6973 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3489,Z7697,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z336,Z3761,Z336,Z336⟩,⟨Z1360,Z4926,Z1360,Z1360⟩,⟨(R (R Z2134 u73 73) u97 97),Z5870,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2962,(R Z7207 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z638,Z3995,Z638,Z638⟩,⟨(R u32 Z1530 32),Z5143,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2310,Z6252,Z2310,Z2310⟩,⟨Z3152,Z7403,Z3152,Z3152⟩⟩,⟨⟨Z920,Z4355,Z920,Z920⟩,⟨(R u98 Z1749 98),Z5314,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2430 112),(R (R Z6484 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3337,(R (R Z7577 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨Z1192,Z4754,Z1192,Z1192⟩,⟨Z1984,Z5581,Z1984,Z1984⟩,⟨(R u49 Z2698 49),Z7018,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3536,(R Z7777 u118 118),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3555,(R Z7818 u118 118),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R Z1197 u85 85),Z4759,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1995,Z5597,Z1995,Z1995⟩,⟨Z2736,(R Z7042 u74 74),Z2736,Z2736⟩⟩,⟨⟨(R Z350 u69 69),Z3767,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1377,Z4937,Z1377,Z1377⟩,⟨(R Z2158 u34 34),(R (R Z5907 u21 21) u85 85),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7229 u21 21) u74 74) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z654,Z4017,Z654,Z654⟩,⟨(R u32 Z1535 32),Z5152,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2315,(R Z6276 u118 118),Z2315,Z2315⟩,⟨Z3157,Z7410,Z3157,Z3157⟩⟩,⟨⟨Z936,Z4387,Z936,Z936⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5345,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2435 112),Z6498,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3353,(R Z7607 u118 118),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3615,(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u96 Z1232 96),Z4794,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2019,Z5707,Z2019,Z2019⟩,⟨Z2807,(R (R Z7107 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨Z471,Z3827,Z471,Z471⟩,⟨(R u123 Z1406 123),Z5007,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2217,Z6086,Z2217,Z2217⟩,⟨(R u123 Z3032 123),(R Z7264 u74 74),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z706,Z4081,Z706,Z706⟩,⟨(R u32 Z1577 32),Z5197,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2339,(R (R Z6355 u21 21) u85 85),Z2339,Z2339⟩,⟨(R Z3206 u118 118),Z7441,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u4 Z1001 4),Z4551,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R Z1839 u34 34),Z5432,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u112 Z2472 112),Z6632,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3417,(R (R Z7653 u21 21) u85 85),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z273 u2 2),Z3666,(R Z273 u2 2),(R Z273 u2 2)⟩,⟨(R (R Z1301 u73 73) u81 81),Z4818,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2041 48),Z5750,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2838 u115 115),(R Z7140 u118 118),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3863,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z5069,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2247 48),Z6148,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3078,Z7312,Z3078,Z3078⟩⟩,⟨⟨Z748,Z4171,Z748,Z748⟩,⟨(R u32 Z1628 32),Z5242,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2361 48),Z6440,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u123 Z3254 123),(R (R Z7506 u21 21) u85 85),(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩,⟨⟨(R Z1040 u68 68),Z4667,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1893,Z5463,Z1893,Z1893⟩,⟨(R u49 Z2501 49),(R Z6910 u74 74),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3454,(R (R Z7672 u21 21) u85 85),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z320,Z3710,Z320,Z320⟩,⟨Z1337,Z4906,Z1337,Z1337⟩,⟨Z2083,Z5834,Z2083,Z2083⟩,⟨(R u113 Z2927 113),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z616 u68 68),Z3883,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R Z1513 u85 85),Z5110,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2285 112),(R Z6198 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3131 u57 57),Z7370,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4297,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1651 96),Z5280,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2403 48),(R (R Z6469 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3321,(R Z7560 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R Z1147 u118 118),Z4736,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1934,Z5540,Z1934,Z1934⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z6978 u21 21) u85 85),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3498,Z7709,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3564,Z7829,(R u67 (R u65 Z128 65) 67)⟩,⟨Z1201,Z4765,Z1201,Z1201⟩,⟨Z2002,Z5628,Z2002,Z2002⟩,⟨Z2749,(R (R Z7056 u21 21) u85 85),Z2749,Z2749⟩⟩,⟨⟨(R u4 Z365 4),Z3774,(R u4 Z365 4),(R u4 Z365 4)⟩,⟨Z1388,Z4946,Z1388,Z1388⟩,⟨(R u98 Z2167 98),(R Z6035 u74 74),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z2984,(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),Z2984,Z2984⟩⟩,⟨⟨(R Z668 u69 69),Z4039,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1549 96),Z5167,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2319,Z6290,Z2319,Z2319⟩,⟨Z3166,(R (R Z7426 u21 21) u85 85),Z3166,Z3166⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4399,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5374,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2456 48),Z6570,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3373,Z7614,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3619,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1241 96),Z4802,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2023,Z5724,Z2023,Z2023⟩,⟨Z2815,(R (R Z7112 u21 21) u85 85),Z2815,Z2815⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3831,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1419 32),Z5057,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u123 Z2225 123),Z6110,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u123 Z3044 123),(R Z7277 u74 74),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R Z723 u74 74),Z4097,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1581 32),Z5204,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2343,(R Z6384 u118 118),Z2343,Z2343⟩,⟨Z3211,Z7471,Z3211,Z3211⟩⟩,⟨⟨Z1011,Z4583,Z1011,Z1011⟩,⟨(R u98 Z1856 98),Z5436,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u112 Z2476 112),(R Z6674 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3424,(R (R Z7657 u21 21) u85 85),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z293,Z3675,Z293,Z293⟩,⟨(R (R Z1306 u73 73) u81 81),Z4848,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2048 48),Z5784,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2864,Z7145,Z2864,Z2864⟩⟩,⟨⟨(R u67 Z555 67),Z3868,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨Z1466,Z5075,Z1466,Z1466⟩,⟨(R u48 Z2254 48),Z6156,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u123 Z3086 123),(R (R Z7332 u21 21) u85 85),(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨Z765,Z4197,Z765,Z765⟩,⟨(R u32 Z1633 32),Z5258,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2375 112),(R (R Z6451 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3264,(R (R Z7511 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z1112,Z4691,Z1112,Z1112⟩,⟨Z1899,Z5470,Z1899,Z1899⟩,⟨Z2628,(R (R Z6934 u21 21) u85 85),Z2628,Z2628⟩,⟨Z3460,(R (R Z7677 u21 21) u85 85),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z325 u3 3),Z3733,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨Z1351,Z4911,Z1351,Z1351⟩,⟨(R (R Z2108 u9 9) u57 57),Z5859,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u123 (R u113 Z2934 113) 123),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨Z622,Z3973,Z622,Z622⟩,⟨(R Z1517 u85 85),Z5133,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2301,(R Z6212 u74 74),Z2301,Z2301⟩,⟨Z3139,Z7382,Z3139,Z3139⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4319,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1655 96),Z5298,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z6474 u21 21) u85 85) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3325,(R (R Z7569 u21 21) u85 85),Z3325,Z3325⟩⟩,⟨⟨Z1167,Z4746,Z1167,Z1167⟩,⟨Z1954,Z5548,Z1954,Z1954⟩,⟨(R Z2680 u114 114),Z7002,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3505,Z7720,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z3578,(R Z7847 u118 118),(R u4 Z158 4)⟩,⟨(R u32 Z1210 32),Z4773,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2009,Z5658,Z2009,Z2009⟩,⟨(R Z2756 u50 50),(R (R Z7070 u21 21) u85 85),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z382,Z3800,Z382,Z382⟩,⟨(R u123 Z1396 123),Z4957,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u98 Z2179 98),Z6044,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z2993 u114 114),(R Z7240 u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z676,Z4051,Z676,Z676⟩,⟨(R u96 Z1559 96),Z5184,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2329,(R (R Z6302 u21 21) u85 85),Z2329,Z2329⟩,⟨Z3180,(R (R Z7430 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u67 Z970 67),Z4419,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u67 Z1798 67),Z5413,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u48 Z2460 48),Z6586,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3393,(R (R Z7635 u21 21) u85 85),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z249,Z3645,Z249,Z249⟩,⟨(R u96 Z1247 96),Z4807,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2027,Z5738,Z2027,Z2027⟩,⟨Z2822,(R (R Z7117 u21 21) u85 85),Z2822,Z2822⟩⟩,⟨⟨Z512,Z3847,Z512,Z512⟩,⟨(R u32 Z1430 32),Z5061,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u123 Z2229 123),(R (R Z6124 u21 21) u85 85),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u123 (R Z3050 u115 115) 123),Z7293,(R u123 (R Z3050 u115 115) 123),(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨Z737,Z4115,Z737,Z737⟩,⟨(R u96 Z1601 96),Z5211,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2347,(R (R Z6402 u21 21) u85 85),Z2347,Z2347⟩,⟨(R Z3233 u59 59),(R (R Z7489 u21 21) u85 85),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z1022,Z4615,Z1022,Z1022⟩,⟨Z1873,Z5440,Z1873,Z1873⟩,⟨(R u112 Z2480 112),Z6698,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3433,(R (R (R Z7662 u21 21) u85 85) u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3688,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1317,Z4870,Z1317,Z1317⟩,⟨(R u112 Z2064 112),Z5794,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2873,Z7152,Z2873,Z2873⟩⟩,⟨⟨Z565,Z3874,Z565,Z565⟩,⟨Z1485,Z5091,Z1485,Z1485⟩,⟨(R u48 Z2261 48),(R Z6175 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3105,(R (R Z7337 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z774,Z4229,Z774,Z774⟩,⟨(R u96 Z1643 96),Z5262,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2385 112),(R (R Z6460 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7532,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1121,Z4713,Z1121,Z1121⟩,⟨(R Z1918 u97 97),Z5484,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2648,Z6958,Z2648,Z2648⟩,⟨Z3465,(R (R Z7682 u21 21) u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3758,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R Z1357 u74 74),Z4921,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2130 u97 97),Z5866,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2946,(R (R Z7197 u74 74) u118 118),Z2946,Z2946⟩⟩,⟨⟨Z632,Z3987,Z632,Z632⟩,⟨(R u32 Z1521 32),Z5140,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2307,(R (R Z6245 u21 21) u85 85),Z2307,Z2307⟩,⟨Z3147,(R (R Z7399 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4335,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5306,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2411 48),(R (R Z6480 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3331,(R (R (R Z7573 u21 21) u85 85) u118 118),Z3331,Z3331⟩⟩,⟨⟨Z1180,Z4751,Z1180,Z1180⟩,⟨(R u98 Z1968 98),Z5563,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u49 Z2687 49),Z7009,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3528,(R Z7771 u118 118),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),Z3594,(R u4 (R (R Z162 u2 2) u3 3) 4),(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,⟨(R u32 Z1218 32),Z4779,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2015,Z5692,Z2015,Z2015⟩,⟨Z2789,Z7084,Z2789,Z2789⟩⟩,⟨⟨(R Z401 u68 68),Z3821,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u123 Z1401 123),Z4971,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R Z2210 u59 59),Z6066,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R Z2998 u114 114),(R Z7258 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z692,Z4065,Z692,Z692⟩,⟨(R u32 Z1573 32),Z5192,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2334,Z6348,Z2334,Z2334⟩,⟨Z3191,Z7437,Z3191,Z3191⟩⟩,⟨⟨(R u4 Z992 4),Z4531,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1818,Z5423,Z1818,Z1818⟩,⟨(R u48 Z2466 48),Z6608,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3399,(R (R Z7639 u21 21) u85 85),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z263,Z3654,Z263,Z263⟩,⟨(R (R Z1279 u9 9) u57 57),Z4811,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2032 48),Z5745,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2833,Z7124,Z2833,Z2833⟩⟩,⟨⟨Z531,Z3859,Z531,Z531⟩,⟨(R u96 Z1445 96),Z5065,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u123 Z2235 123),Z6138,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3067,(R Z7302 u118 118),Z3067,Z3067⟩⟩,⟨⟨Z741,Z4135,Z741,Z741⟩,⟨(R u96 Z1605 96),Z5224,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2351 48),Z6424,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u123 Z3248 123),(R (R Z7501 u21 21) u85 85),(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩,⟨⟨(R Z1036 u68 68),Z4641,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1886,Z5454,Z1886,Z1886⟩,⟨(R u112 Z2484 112),Z6892,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3445,(R (R Z7667 u21 21) u85 85),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z308,Z3703,Z308,Z308⟩,⟨Z1327,Z4900,Z1327,Z1327⟩,⟨(R u112 Z2071 112),Z5816,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2891,Z7157,Z2891,Z2891⟩⟩,⟨⟨Z588,Z3879,Z588,Z588⟩,⟨Z1499,Z5101,Z1499,Z1499⟩,⟨(R u112 Z2275 112),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3121,(R (R Z7342 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4243,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1647 96),Z5266,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2389 112),(R (R Z6464 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7547 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z4729,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5505,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2671,(R (R Z6974 u21 21) u85 85),Z2671,Z2671⟩,⟨Z3491,Z7701,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z3762,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1363,Z4929,Z1363,Z1363⟩,⟨(R (R Z2135 u73 73) u97 97),Z5871,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2965,(R (R (R Z7215 u21 21) u74 74) u85 85),Z2965,Z2965⟩⟩,⟨⟨(R Z643 u9 9),Z4001,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1531 32),Z5144,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2311,Z6260,Z2311,Z2311⟩,⟨Z3153,Z7404,Z3153,Z3153⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4361,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5330,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2431 112),(R (R Z6489 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3339,Z7580,Z3339,Z3339⟩⟩,⟨⟨Z1193,Z4755,Z1193,Z1193⟩,⟨Z1989,Z5582,Z1989,Z1989⟩,⟨(R u113 Z2718 113),Z7019,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3540,Z7783,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3559,Z7820,(R u67 (R u65 Z125 65) 67)⟩,⟨(R Z1198 u85 85),Z4760,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1996,Z5603,Z1996,Z1996⟩,⟨Z2737,(R Z7045 u74 74),Z2737,Z2737⟩⟩,⟨⟨Z353,Z3769,Z353,Z353⟩,⟨(R Z1382 u59 59),Z4938,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨Z2159,(R Z5934 u118 118),Z2159,Z2159⟩,⟨Z2976,(R (R (R Z7230 u21 21) u74 74) u85 85),Z2976,Z2976⟩⟩,⟨⟨Z660,Z4025,Z660,Z660⟩,⟨(R u96 Z1546 96),Z5157,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2316,Z6278,Z2316,Z2316⟩,⟨Z3158,(R (R Z7411 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z941,Z4389,Z941,Z941⟩,⟨Z1765,Z5357,Z1765,Z1765⟩,⟨(R u112 Z2436 112),Z6508,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3355,Z7608,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3616,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1235 96),Z4799,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2020,Z5712,Z2020,Z2020⟩,⟨(R Z2808 u51 51),(R (R Z7109 u21 21) u85 85),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z472,Z3828,Z472,Z472⟩,⟨Z1407,Z5028,Z1407,Z1407⟩,⟨(R u123 Z2218 123),(R Z6102 u74 74),(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u123 Z3035 123),(R Z7265 u74 74),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R Z719 u74 74),Z4089,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1578 32),Z5198,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2340,(R (R Z6356 u21 21) u85 85),Z2340,Z2340⟩,⟨Z3207,Z7454,Z3207,Z3207⟩⟩,⟨⟨(R u4 Z1005 4),Z4553,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u98 Z1845 98),Z5433,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2473 112),(R Z6656 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3418,(R (R Z7654 u21 21) u85 85),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z287,Z3668,Z287,Z287⟩,⟨(R Z1302 u81 81),Z4819,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2044 48),Z5751,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2839 u115 115),Z7141,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R u67 Z543 67),Z3864,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u96 Z1456 96),Z5070,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2248 48),(R Z6150 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u123 Z3080 123),Z7316,(R u123 Z3080 123),(R u123 Z3080 123)⟩⟩,⟨⟨Z749,Z4181,Z749,Z749⟩,⟨(R u32 Z1629 32),Z5247,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2362 48),Z6446,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u123 Z3255 123),(R (R (R Z7507 u21 21) u85 85) u118 118),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨(R Z1041 u68 68),Z4671,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1894,Z5467,Z1894,Z1894⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6916 u74 74),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3455,(R (R (R Z7673 u21 21) u85 85) u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3715,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1338,Z4907,Z1338,Z1338⟩,⟨Z2084,Z5836,Z2084,Z2084⟩,⟨(R u113 Z2928 113),(R (R Z7183 u74 74) u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z3884,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R Z1514 u85 85),Z5116,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2286 112),(R Z6200 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3132,Z7373,Z3132,Z3132⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4299,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1652 96),Z5284,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2404 48),(R (R Z6470 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3322,Z7561,Z3322,Z3322⟩⟩,⟨⟨Z1148,Z4737,Z1148,Z1148⟩,⟨(R Z1946 u34 34),Z5541,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6979 u21 21) u85 85),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3500,(R Z7713 u118 118),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3566,Z7831,(R u67 (R u65 Z129 65) 67)⟩,⟨(R u32 Z1203 32),Z4767,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2004,Z5648,Z2004,Z2004⟩,⟨Z2750,Z7060,Z2750,Z2750⟩⟩,⟨⟨(R u4 Z366 4),Z3793,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨Z1389,Z4950,Z1389,Z1389⟩,⟨Z2168,(R Z6036 u74 74),Z2168,Z2168⟩,⟨Z2985,(R (R (R Z7234 u21 21) u74 74) u85 85),Z2985,Z2985⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4041,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),Z5173,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2326,Z6294,Z2326,Z2326⟩,⟨Z3167,(R (R Z7427 u21 21) u85 85),Z3167,Z3167⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4405,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5389,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2457 48),Z6572,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3375,Z7617,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3620,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1242 96),Z4803,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2024,Z5727,Z2024,Z2024⟩,⟨Z2816,(R (R (R Z7113 u21 21) u85 85) u118 118),Z2816,Z2816⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3832,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1420 32),Z5058,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2226,(R (R Z6121 u21 21) u85 85),Z2226,Z2226⟩,⟨(R u123 (R Z3046 u115 115) 123),(R Z7279 u74 74),(R u123 (R Z3046 u115 115) 123),(R u123 (R Z3046 u115 115) 123)⟩⟩,⟨⟨Z724,Z4105,Z724,Z724⟩,⟨(R u32 Z1582 32),Z5207,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2344,Z6398,Z2344,Z2344⟩,⟨Z3225,Z7476,Z3225,Z3225⟩⟩,⟨⟨Z1016,Z4605,Z1016,Z1016⟩,⟨(R u98 Z1858 98),Z5437,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u112 Z2477 112),(R Z6676 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3427,(R (R Z7659 u21 21) u85 85),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3677,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1307,Z4854,Z1307,Z1307⟩,⟨(R u48 Z2050 48),Z5785,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2865,Z7146,Z2865,Z2865⟩⟩,⟨⟨Z557,Z3869,Z557,Z557⟩,⟨Z1476,Z5077,Z1476,Z1476⟩,⟨(R u48 Z2255 48),Z6158,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u123 Z3087 123),(R (R Z7334 u21 21) u85 85),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨Z771,Z4199,Z771,Z771⟩,⟨(R u32 Z1636 32),Z5259,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2376 112),(R (R Z6452 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7516,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1114,Z4693,Z1114,Z1114⟩,⟨Z1900,Z5473,Z1900,Z1900⟩,⟨Z2645,(R (R Z6947 u21 21) u85 85),Z2645,Z2645⟩,⟨Z3462,(R (R (R Z7678 u21 21) u85 85) u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3735,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1354 u74 74),Z4912,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5862,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u113 Z2936 113),(R Z7191 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z626,Z3975,Z626,Z626⟩,⟨(R Z1518 u85 85),Z5137,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2304,(R (R Z6216 u74 74) u118 118),Z2304,Z2304⟩,⟨Z3141,Z7384,Z3141,Z3141⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4327,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1656 96),Z5303,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z6476 u21 21) u85 85) u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3326,(R (R Z7570 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨(R Z1169 u21 21),Z4747,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u98 Z1955 98),Z5557,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2681,Z7003,Z2681,Z2681⟩,⟨Z3506,(R Z7724 u118 118),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z3579,Z7850,(R u4 Z159 4)⟩,⟨(R u32 Z1212 32),Z4774,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2010,Z5661,Z2010,Z2010⟩,⟨(R Z2757 u50 50),Z7073,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z383,Z3810,Z383,Z383⟩,⟨Z1397,Z4959,Z1397,Z1397⟩,⟨(R Z2185 u74 74),(R (R Z6053 u21 21) u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z2994 u114 114),(R Z7242 u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z677,Z4053,Z677,Z677⟩,⟨(R u96 Z1560 96),Z5185,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2331,(R (R Z6304 u21 21) u85 85),Z2331,Z2331⟩,⟨Z3181,(R (R Z7431 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R u67 Z979 67),Z4515,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u67 Z1800 67),Z5414,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u48 Z2461 48),Z6588,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3394,(R (R Z7636 u21 21) u85 85),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z251,Z3647,Z251,Z251⟩,⟨Z1254,Z4808,Z1254,Z1254⟩,⟨Z2028,Z5741,Z2028,Z2028⟩,⟨Z2823,Z7120,Z2823,Z2823⟩⟩,⟨⟨Z518,Z3848,Z518,Z518⟩,⟨(R u32 Z1432 32),Z5062,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2230,Z6126,Z2230,Z2230⟩,⟨(R u123 (R Z3051 u115 115) 123),(R (R Z7295 u21 21) u85 85),(R u123 (R Z3051 u115 115) 123),(R u123 (R Z3051 u115 115) 123)⟩⟩,⟨⟨Z738,Z4117,Z738,Z738⟩,⟨(R u96 Z1602 96),Z5213,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2348,(R (R Z6403 u21 21) u85 85),Z2348,Z2348⟩,⟨(R Z3234 u59 59),Z7490,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z1024,Z4625,Z1024,Z1024⟩,⟨Z1879,Z5441,Z1879,Z1879⟩,⟨(R u112 Z2481 112),Z6706,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3434,(R (R Z7663 u21 21) u85 85),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3697,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1321,Z4873,Z1321,Z1321⟩,⟨(R u112 Z2065 112),Z5810,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2887 u118 118),(R Z7153 u118 118),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R u4 Z567 4),Z3875,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R Z1487 u21 21),Z5094,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2269 112),(R Z6176 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3108,(R (R (R Z7338 u21 21) u85 85) u118 118),Z3108,Z3108⟩⟩,⟨⟨Z775,Z4235,Z775,Z775⟩,⟨(R u96 Z1644 96),Z5263,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2386 112),(R (R Z6461 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7539,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1133,Z4715,Z1133,Z1133⟩,⟨(R (R Z1919 u69 69) u97 97),Z5499,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6959 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3467,(R (R Z7684 u21 21) u85 85),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z334,Z3759,Z334,Z334⟩,⟨(R Z1358 u74 74),Z4922,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5867,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2958,(R Z7199 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z633,Z3989,Z633,Z633⟩,⟨(R u32 Z1522 32),Z5141,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2308,(R (R Z6246 u21 21) u85 85),Z2308,Z2308⟩,⟨Z3150,Z7400,Z3150,Z3150⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4337,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5309,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2428 112),(R (R Z6481 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3333,(R (R Z7574 u21 21) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z1181,Z4752,Z1181,Z1181⟩,⟨(R Z1974 u118 118),Z5564,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u49 Z2692 49),Z7016,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3531,Z7773,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z163 u2 2) u3 3) 4),Z3596,(R u4 (R (R Z163 u2 2) u3 3) 4),(R u4 (R (R Z163 u2 2) u3 3) 4)⟩,⟨(R u32 Z1219 32),Z4784,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2016,Z5697,Z2016,Z2016⟩,⟨Z2795,Z7088,Z2795,Z2795⟩⟩,⟨⟨Z403,Z3823,Z403,Z403⟩,⟨(R u123 Z1402 123),Z4974,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨(R Z2212 u59 59),Z6070,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u123 Z3026 123),(R Z7259 u74 74),(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨Z694,Z4067,Z694,Z694⟩,⟨(R u32 Z1574 32),Z5193,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2335,Z6350,Z2335,Z2335⟩,⟨Z3194,Z7438,Z3194,Z3194⟩⟩,⟨⟨Z993,Z4535,Z993,Z993⟩,⟨(R u4 Z1825 4),Z5427,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u48 Z2467 48),Z6614,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3412,(R (R Z7640 u21 21) u85 85),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z267,Z3661,Z267,Z267⟩,⟨(R (R Z1280 u9 9) u57 57),Z4812,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2035 48),Z5746,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2834 u115 115),Z7125,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3860,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z5066,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2237,Z6140,Z2237,Z2237⟩,⟨(R Z3073 u59 59),Z7304,(R Z3073 u59 59),(R Z3073 u59 59)⟩⟩,⟨⟨Z742,Z4147,Z742,Z742⟩,⟨(R u96 Z1606 96),Z5225,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2352 48),Z6426,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u123 Z3249 123),(R (R Z7503 u21 21) u85 85),(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩,⟨⟨Z1037,Z4643,Z1037,Z1037⟩,⟨Z1887,Z5459,Z1887,Z1887⟩,⟨(R u112 Z2485 112),(R Z6902 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3446,(R (R (R Z7668 u21 21) u85 85) u118 118),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z309,Z3704,Z309,Z309⟩,⟨Z1329,Z4903,Z1329,Z1329⟩,⟨(R u112 Z2073 112),Z5819,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2892 u118 118),(R Z7166 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z3880,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨Z1504,Z5103,Z1504,Z1504⟩,⟨(R u112 Z2279 112),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3125,Z7345,Z3125,Z3125⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4247,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1648 96),Z5267,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2390 112),(R (R Z6465 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3317,Z7548,Z3317,Z3317⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z4731,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1924,Z5507,Z1924,Z1924⟩,⟨Z2672,(R (R Z6975 u21 21) u85 85),Z2672,Z2672⟩,⟨Z3493,Z7705,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3763,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1368,Z4932,Z1368,Z1368⟩,⟨Z2136,Z5872,Z2136,Z2136⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7221 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z644 u9 9),Z4007,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1532 32),Z5145,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2312,Z6270,Z2312,Z2312⟩,⟨Z3154,Z7405,Z3154,Z3154⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4363,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5332,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2432 112),(R (R Z6490 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3341,Z7582,Z3341,Z3341⟩⟩,⟨⟨Z1194,Z4756,Z1194,Z1194⟩,⟨Z1990,Z5583,Z1990,Z1990⟩,⟨(R u113 Z2719 113),Z7035,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3542,(R Z7808 u118 118),Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34634 ok34634)
