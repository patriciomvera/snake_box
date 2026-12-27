import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s25230 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 918841537910636588) (lf 1204359) (lf 1204359)) (node (lf 64324987412501) (lf 9371846805035894243374) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 9224317870850037137422) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211535) (lf 111058056986660) (lf 3211535) (lf 3211535))) (node (node (lf 7600842263877932630150) (lf 1135009371618508858) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 137451705696443) (lf 1098956382188716040) (lf 137451705696443) (lf 137451705696443)) (node (lf 1925315) (lf 7382384660) (lf 1925315) (lf 1925315)) (node (lf 3227975) (lf 107759522054186) (lf 3227975) (lf 3227975))) (node (node (lf 8043618171440365453450) (lf 7822320286348798918672) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 112163609419970) (lf 7382319112) (lf 112163609419970) (lf 112163609419970)) (node (lf 62129856946281) (lf 945838390623223830) (lf 62129856946281) (lf 62129856946281)) (node (lf 3187075) (lf 9224317901636362715206) (lf 3187075) (lf 3187075))) (node (node (lf 59926672416811) (lf 6863008534118911098904) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028197556239) (lf 945833992576466958) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905775456441) (lf 1098962979258777626) (lf 136905775456441) (lf 136905775456441)) (lf 1144003925751349272))) (node (node (node (lf 303125) (lf 954858789453594670) (lf 303125) (lf 303125)) (node (lf 34638307680295) (lf 78073982926862) (lf 34638307680295) (lf 34638307680295)) (node (lf 67626072694859) (lf 84664811470868) (lf 67626072694859) (lf 67626072694859)) (node (lf 3375389) (lf 3355787302) (lf 3375389) (lf 3375389))) (node (node (lf 29139004497941) (lf 963882481382768716) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107357) (lf 137447140917256) (lf 12685107357) (lf 12685107357)) (node (lf 1621361843598065704) (lf 1108019656671526932) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3227987) (lf 1126027458379579434) (lf 3227987) (lf 3227987))) (node (node (lf 86440483642843358226989070) (lf 6862900447727854010392) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1646665) (lf 107759522054152) (lf 1646665) (lf 1646665)) (node (lf 2007157) (lf 9224281846451064619030) (lf 2007157) (lf 2007157)) (lf 3506559)) (node (node (lf 26941189349391) (lf 7600959361861928157208) (lf 26941189349391) (lf 26941189349391)) (node (lf 7583965257) (lf 7453178238191565750286) (lf 7583965257) (lf 7583965257)) (node (lf 139105067032763) (lf 1044919783328120858) (lf 139105067032763) (lf 139105067032763)) (lf 1134996726765027356))) (node (node (node (lf 13624254603) (lf 954870335466537012) (lf 13624254603) (lf 13624254603)) (node (lf 3825655849) (lf 107756703219745) (lf 3825655849) (lf 3825655849)) (node (lf 138003407790235) (lf 129749620129812) (lf 138003407790235) (lf 138003407790235)) (node (lf 3162411) (lf 107759522054182) (lf 3162411) (lf 3162411))) (node (node (lf 118208171548823) (lf 1117010366271782998) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243487) (lf 84665214124040) (lf 4228243487) (lf 4228243487)) (node (lf 8255266891) (lf 891795194289356822) (lf 8255266891) (lf 8255266891)) (node (lf 3440993) (lf 1062958370958917682) (lf 3440993) (lf 3440993))) (node (node (lf 3020234789) (lf 7379454317788934766616) (lf 3020234789) (lf 3020234789)) (node (lf 1486246156383649867) (lf 76968230027276) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 2023543) (lf 882790193923653658) (lf 2023543) (lf 2023543)) (lf 927831143100301328)) (node (node (lf 3288719401) (lf 7895981175048344272936) (lf 3288719401) (lf 3288719401)) (node (lf 48933972369477) (lf 882783596853903374) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664527037) (lf 135247849373732) (lf 139104664527037) (lf 139104664527037)) (lf 1134996726899245086))) (node (node (node (lf 918828891648401546) (lf 981884785264377910) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416524441) (lf 76968229961736) (lf 12416524441) (lf 12416524441)) (node (lf 1761487) (lf 3355787284) (lf 1761487) (lf 1761487)) (node (lf 3391797) (lf 1126029657402867750) (lf 3391797) (lf 3391797))) (node (node (lf 50029859676187) (lf 7379382255796850196496) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564857) (lf 7382269960) (lf 1564857) (lf 1564857)) (node (lf 139104396091597) (lf 1098960780235423766) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211631) (lf 134148204118066) (lf 3211631) (lf 3211631))) (node (node (lf 57727112241161) (lf 7379481339386699038744) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625469003) (lf 1107962482066243596) (lf 59929625469003) (lf 59929625469003)) (node (lf 9372063017957968363734) (lf 84665751126042) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 878300893584719896)) (node (node (lf 16174686377) (lf 9371900844932887904296) (lf 16174686377) (lf 16174686377)) (node (lf 16376307922) (lf 1125977980355821582) (lf 16376307922) (lf 16376307922)) (node (lf 140204511772862) (lf 129749620244516) (lf 140204511772862) (lf 140204511772862)) (lf 927833893154439208)))) (node (node (node (node (lf 1335435) (lf 981879287706239020) (lf 1335435) (lf 1335435)) (node (lf 93091568025198314593337364) (lf 7896026217641687826484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108003719927611542) (lf 1107963581578461198) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3440913) (lf 1126015363751493668) (lf 3440913) (lf 3440913))) (node (node (lf 44531361898505) (lf 954873083104755784) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094124085) (lf 2416082952) (lf 4094124085) (lf 4094124085)) (node (lf 1089999768120737954) (lf 1044942872669356052) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3457353) (lf 1062958370958917674) (lf 3457353) (lf 3457353))) (node (node (lf 85837127537679366701088780) (lf 6198808653873847435288) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 47834058006599) (lf 108856349179912) (lf 47834058006599) (lf 47834058006599)) (node (lf 111225898279994892218925104) (lf 1098960780235522070) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3342715) (lf 9076743951245441122378) (lf 3342715) (lf 3342715))) (node (node (lf 59927477723179) (lf 7896026202248525037592) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893198023) (lf 675618011847245838) (lf 13893198023) (lf 13893198023)) (node (lf 136905708339384) (lf 7748515301152875118618) (lf 136905708339384) (lf 136905708339384)) (lf 774708756574732316))) (node (node (node (lf 13355835527) (lf 1116988376039227438) (lf 13355835527) (lf 13355835527)) (node (lf 34638307581975) (lf 78073983516686) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388745191374922) (lf 909811792090447892) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3522845) (lf 115454224187430) (lf 3522845) (lf 3522845))) (node (node (lf 46732801155093) (lf 963883580894396494) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091061) (lf 82466190835720) (lf 16980091061) (lf 16980091061)) (node (lf 136904835670185) (lf 693636808805924886) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375445) (lf 1126035154961088554) (lf 3375445) (lf 3375445))) (node (node (lf 10551816850933027094542) (lf 7822131139562495524888) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 44535120453641) (lf 1126008766681628680) (lf 44535120453641) (lf 44535120453641)) (node (lf 68727329169461) (lf 9076743922658138800150) (lf 68727329169461) (lf 68727329169461)) (lf 734172510832263184)) (node (node (lf 61026049810471) (lf 9150512885654113337368) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033618231379) (lf 9224065669270903930894) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372081034555501002938) (lf 1125984577426145306) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 783715955963707422))) (node (node (node (lf 1155085) (lf 981891933230809140) (lf 1155085) (lf 1155085)) (node (lf 3825639449) (lf 127550328438817) (lf 3825639449) (lf 3825639449)) (node (lf 8389369947) (lf 137447141048340) (lf 8389369947) (lf 8389369947)) (node (lf 3309867) (lf 108859033698342) (lf 3309867) (lf 3309867))) (node (node (lf 7896026205551422750854) (lf 1144034163059310682) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819325103) (lf 1044919782924828680) (lf 12819325103) (lf 12819325103)) (node (lf 15906726091) (lf 82470754353174) (lf 15906726091) (lf 15906726091)) (node (lf 3539297) (lf 1126008766681628722) (lf 3539297) (lf 3539297))) (node (node (lf 30239724216359) (lf 7895963151853741735960) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813212455051) (lf 693631311247785996) (lf 113813212455051) (lf 113813212455051)) (node (lf 69826975031351) (lf 1044919782924910618) (lf 69826975031351) (lf 69826975031351)) (lf 1080953530431176720)) (node (node (lf 7583703085) (lf 7527082322370501181480) (lf 7583703085) (lf 7583703085)) (node (lf 64327135158341) (lf 1044913185855160334) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104597409980) (lf 111055640805412) (lf 139104597409980) (lf 139104597409980)) (lf 783718705078321192))) (node (node (node (lf 25840603766799) (lf 1135007172595253302) (lf 25840603766799) (lf 25840603766799)) (node (lf 1531963) (lf 78066667864072) (lf 1531963) (lf 1531963)) (node (lf 1695903) (lf 127550328487956) (lf 1695903) (lf 1695903)) (node (lf 3359035) (lf 1108019656671526950) (lf 3359035) (lf 3359035))) (node (node (lf 1270064576834289691) (lf 6641584550441164013584) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1515697) (lf 3355754504) (lf 1515697) (lf 1515697)) (node (lf 1135039063399416012) (lf 882787994900447254) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3375473) (lf 7453376426261984362564) (lf 3375473) (lf 3375473))) (node (node (lf 127555698294953) (lf 7895990173451506008088) (lf 127555698294953) (lf 127555698294953)) (node (lf 130305886871749) (lf 1107962482066276364) (lf 130305886871749) (lf 130305886871749)) (node (lf 9372063017957162926262) (lf 945840589646413850) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 878304192119652376)) (node (node (lf 168228903354419) (lf 7527055302971760164908) (lf 168228903354419) (lf 168228903354419)) (node (lf 65426915254355) (lf 1107963581577969678) (lf 65426915254355) (lf 65426915254355)) (node (lf 1056881) (lf 891820483057057828) (lf 1056881) (lf 1056881)) (lf 981877088682983464)))) (node (node (node (node (lf 873787397950750854) (lf 1144008874291871788) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 16376070325) (lf 8855355991966666555450) (lf 16376070325) (lf 16376070325)) (node (lf 5973385289) (lf 82466190835732) (lf 5973385289) (lf 5973385289)) (node (lf 3277079) (lf 1126027458379579428) (lf 3277079) (lf 3277079))) (node (node (lf 96766755192972) (lf 981894680869027912) (lf 96766755192972) (lf 96766755192972)) (node (lf 4094074925) (lf 107756703088648) (lf 4094074925) (lf 4094074925)) (node (lf 1908841) (lf 1098987168514752532) (lf 1908841) (lf 1908841)) (node (lf 3293515) (lf 1062960569982205994) (lf 3293515) (lf 3293515))) (node (node (lf 103914386186381) (lf 6862891440528599253016) (lf 103914386186381) (lf 103914386186381)) (node (lf 179226167328839) (lf 7382384648) (lf 179226167328839) (lf 179226167328839)) (node (lf 16175136944) (lf 9002893895968383074326) (lf 16175136944) (lf 16175136944)) (node (lf 3473789) (lf 9224480033421971603530) (lf 3473789) (lf 3473789))) (node (node (lf 130304007577741) (lf 9371765728147973521432) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813011087502) (lf 7231799294908138962958) (lf 113813011087502) (lf 113813011087502)) (node (lf 69827377979451) (lf 7748524308352129875994) (lf 69827377979451) (lf 69827377979451)) (lf 837759151358033948))) (node (node (node (lf 2751602697) (lf 878301994975412276) (lf 2751602697) (lf 2751602697)) (node (lf 93696104730989123407757334) (lf 8657453076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16846119123) (lf 2550431764) (lf 16846119123) (lf 16846119123)) (node (lf 3473695) (lf 115454224252966) (lf 3473695) (lf 3473695))) (node (node (lf 1237015) (lf 1135020366734786638) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 909809593067159560) (lf 1564735) (lf 1564735)) (node (lf 1117020816129196200) (lf 7748326147769501958166) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3424599) (lf 1044942872669356082) (lf 3424599) (lf 3424599))) (node (node (lf 12819095707) (lf 9150296712871999160344) (lf 12819095707) (lf 12819095707)) (node (lf 128106595147973) (lf 639588114242846732) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104933028021) (lf 1098960780236013590) (lf 139104933028021) (lf 139104933028021)) (lf 774708755769425936)) (node (node (lf 91277957943850287122169870) (lf 7822320292945868685340) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 185823505596499) (lf 882783596853886990) (lf 185823505596499) (lf 185823505596499)) (node (lf 2072701) (lf 107756703236132) (lf 2072701) (lf 2072701)) (lf 878304192522305566))) (node (node (node (lf 42334217707533) (lf 1144013272338382900) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639513) (lf 7382286369) (lf 8120639513) (lf 8120639513)) (node (lf 6241820701) (lf 108856349081620) (lf 6241820701) (lf 6241820701)) (node (lf 3457327) (lf 1126010965704917030) (lf 3457327) (lf 3457327))) (node (node (lf 84628054252200188107210760) (lf 1144050655733727352) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292319) (lf 2818867208) (lf 12819292319) (lf 12819292319)) (node (lf 68727060930605) (lf 82466727837718) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260771) (lf 1107996566926999602) (lf 3260771) (lf 3260771))) (node (node (lf 161631833538599) (lf 9297915701458217795608) (lf 161631833538599) (lf 161631833538599)) (node (lf 8634004080183119200394) (lf 76969169682444) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1684415537855774774) (lf 882790193923670042) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 734173610880778264)) (node (node (lf 11879702701) (lf 7527091329569755938856) (lf 11879702701) (lf 11879702701)) (node (lf 64327672045589) (lf 78068681359374) (lf 64327672045589) (lf 64327672045589)) (node (lf 115457138711704186634747966) (lf 134148203560996) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 819747502097350696))) (node (node (node (lf 1216014783430656015) (lf 918836589504331834) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 67623924949035) (lf 78068144259080) (lf 67623924949035) (lf 67623924949035)) (node (lf 761889) (lf 135247849406484) (lf 761889) (lf 761889)) (node (lf 3375425) (lf 108856349179946) (lf 3375425) (lf 3375425))) (node (node (lf 102814874558603) (lf 9371702673355143708688) (lf 102814874558603) (lf 102814874558603)) (node (lf 1663171) (lf 127550328455176) (lf 1663171) (lf 1663171)) (node (lf 69826572574799) (lf 1044917583901704214) (lf 69826572574799) (lf 69826572574799)) (node (lf 3178869) (lf 9224281871739832057924) (lf 3178869) (lf 3178869))) (node (node (lf 32438747504683) (lf 9297942723055982067736) (lf 32438747504683) (lf 32438747504683)) (node (lf 129756131049668) (lf 1125976880844259340) (lf 129756131049668) (lf 129756131049668)) (node (lf 66528440295513) (lf 1107970178647670810) (lf 66528440295513) (lf 66528440295513)) (lf 927831143637172248)) (node (node (lf 31339638579237) (lf 7527091331768779194412) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003799) (lf 891790798927478798) (lf 65426781003799) (lf 65426781003799)) (node (lf 3285391) (lf 1098986069003108388) (lf 3285391) (lf 3285391)) (lf 1144006675268616232)))) (node (node (node (node (lf 565257) (lf 900815593925050414) (lf 565257) (lf 565257)) (node (lf 31339772796951) (lf 2550407176) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901657) (lf 945838390622994452) (lf 8120901657) (lf 8120901657)) (node (lf 3473689) (lf 135247849963556) (lf 3473689) (lf 3473689))) (node (node (lf 11812348044) (lf 1144024267454660680) (lf 11812348044) (lf 11812348044)) (node (lf 8389107757) (lf 127550328307720) (lf 8389107757) (lf 8389107757)) (node (lf 66527500509225) (lf 1126015363751493652) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490125) (lf 115456103563306) (lf 3490125) (lf 3490125))) (node (node (lf 12617752716) (lf 6346391613663047041048) (lf 12617752716) (lf 12617752716)) (node (lf 8486466157489772093634) (lf 891820483057057800) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16443662547) (lf 7748542320551616135190) (lf 16443662547) (lf 16443662547)) (node (lf 3383707) (lf 1126035154961088622) (lf 3383707) (lf 3383707))) (node (node (lf 129754184654988) (lf 9150422813661565763608) (lf 129754184654988) (lf 129754184654988)) (node (lf 5436465169) (lf 9076473702282449567758) (lf 5436465169) (lf 5436465169)) (node (lf 13946297033705294348346) (lf 9224281848650087874586) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 954852741669879836))) (node (node (node (lf 40134926016521) (lf 918833290969448500) (lf 40134926016521) (lf 40134926016521)) (node (lf 135252279746710) (lf 2550431777) (lf 135252279746710) (lf 135252279746710)) (node (lf 16846119067) (lf 108856349065236) (lf 16846119067) (lf 16846119067)) (node (lf 3211559) (lf 134148203626534) (lf 3211559) (lf 3211559))) (node (node (lf 47832447049751) (lf 1135023665269669972) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341883) (lf 1107967979624251400) (lf 8523341883) (lf 8523341883)) (node (lf 7315742763) (lf 82465922514966) (lf 7315742763) (lf 7315742763)) (node (lf 3490139) (lf 1126007667169984562) (lf 3490139) (lf 3490139))) (node (node (lf 270365) (lf 6420223625954293252120) (lf 270365) (lf 270365)) (node (lf 15570903238) (lf 639588116256112652) (lf 15570903238) (lf 15570903238)) (node (lf 1135043461982863540) (lf 9224480004834669281302) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 837759150552727568)) (node (node (lf 104465417232526) (lf 7896107270340352737310) (lf 104465417232526) (lf 104465417232526)) (node (lf 8929188018558074372242) (lf 1062927584633061390) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 114852675792889672658288700) (lf 127550328455204) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 963859941058854942))) (node (node (node (lf 112711552868493) (lf 918834390481076278) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622839) (lf 107759522054177) (lf 16711622839) (lf 16711622839)) (node (lf 1794263) (lf 7382286356) (lf 1794263) (lf 1794263)) (node (lf 3277107) (lf 1108000964973576230) (lf 3277107) (lf 3277107))) (node (node (lf 12349284502) (lf 6346364587667236257808) (lf 12349284502) (lf 12349284502)) (node (lf 9371806279240076607646) (lf 111055640756232) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 13429788193594314407980) (lf 945838390623125526) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3211625) (lf 1126015363751493682) (lf 3211625) (lf 3211625))) (node (node (lf 57727112241189) (lf 7379472332187444281368) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921925) (lf 1125976880844144652) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905775440087) (lf 84669777625114) (lf 136905775440087) (lf 136905775440087)) (lf 878296495538143256)) (node (node (lf 11879686313) (lf 9371846801737359360040) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400518164) (lf 1044913185855193102) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114816759) (lf 108856349179940) (lf 17114816759) (lf 17114816759)) (lf 900812295390167080))) (node (node (node (lf 113811198713999) (lf 981886984287633466) (lf 113811198713999) (lf 113811198713999)) (node (lf 94905178124558541550600218) (lf 909805195020582920) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 111055640870932) (lf 1990887) (lf 1990887)) (node (lf 3506497) (lf 7382384682) (lf 3506497) (lf 3506497))) (node (node (lf 6862900449933387776138) (lf 7527055287578597376016) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5167980613) (lf 137447141064712) (lf 5167980613) (lf 5167980613)) (node (lf 13503584177088541573166) (lf 1125982378402332694) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3408249) (lf 1107993268392411204) (lf 3408249) (lf 3408249))) (node (node (lf 1342130966965354539) (lf 7600869289869380583448) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1695823) (lf 1062926485256241164) (lf 1695823) (lf 1695823)) (node (lf 113643749955258445145505848) (lf 909811792090644506) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 981874339165716504)) (node (node (lf 33538661834773) (lf 7527082325669036064814) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430134471) (lf 9076707889463073259534) (lf 14430134471) (lf 14430134471)) (node (lf 3482023) (lf 108859033698340) (lf 3482023) (lf 3482023)) (lf 837764099630121004))))) (node (node (node (node (node (lf 1335431) (lf 927836092177694764) (lf 1335431) (lf 1335431)) (node (lf 64324987297813) (lf 7379517383576880857140) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577650887) (lf 1044913186258354190) (lf 16577650887) (lf 16577650887)) (node (lf 3244303) (lf 1126010965704917028) (lf 3244303) (lf 3244303))) (node (node (lf 7600842271574514024582) (lf 1144016570873266234) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 137451571470490) (lf 1125977980355592200) (lf 137451571470490) (lf 137451571470490)) (node (lf 1925283) (lf 134148203626516) (lf 1925283) (lf 1925283)) (node (lf 3293511) (lf 1098986069003108394) (lf 3293511) (lf 3293511))) (node (node (lf 8043618172539877081226) (lf 7896107262643771342864) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 116561655931074) (lf 135247849406472) (lf 116561655931074) (lf 116561655931074)) (node (lf 62129856946257) (lf 1044917583901769750) (lf 62129856946257) (lf 62129856946257)) (node (lf 3219847) (lf 1044943972583931974) (lf 3219847) (lf 3219847))) (node (node (lf 33538124898341) (lf 7379517368183718068248) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028197523471) (lf 78072707710990) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905641238713) (lf 1107970178647736346) (lf 136905641238713) (lf 136905641238713)) (lf 734173611149213724))) (node (node (node (lf 565269) (lf 963865988708352046) (lf 565269) (lf 565269)) (node (lf 30239992635415) (lf 78073982959630) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033349713947) (lf 84664945688596) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391773) (lf 107756703268902) (lf 3391773) (lf 3391773))) (node (node (lf 46731190542357) (lf 1080976071694614604) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091067) (lf 693636807732150280) (lf 16980091067) (lf 16980091067)) (node (lf 136905372803273) (lf 1126034055449444372) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277139) (lf 129749754937386) (lf 3277139) (lf 3277139))) (node (node (lf 10551681742394114621454) (lf 7379409281792660979736) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 48933166964805) (lf 1126007667169984520) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727597867093) (lf 8707809041183276679190) (lf 68727597867093) (lf 68727597867093)) (lf 3539327)) (node (node (lf 61026184060971) (lf 7822320290746845429784) (lf 61026184060971) (lf 61026184060971)) (node (lf 5436416017) (lf 7748326143371455447054) (lf 5436416017) (lf 5436416017)) (node (lf 140204578660539) (lf 9224434971037418749978) (lf 140204578660539) (lf 140204578660539)) (lf 1144003926019784732))) (node (node (node (lf 10403045515) (lf 963869287243235380) (lf 10403045515) (lf 10403045515)) (node (lf 3825655833) (lf 107760797122596) (lf 3825655833) (lf 3825655833)) (node (lf 1126020317460381850) (lf 7382269972) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195179) (lf 1098986069003108390) (lf 3195179) (lf 3195179))) (node (node (lf 6715326495144419672198) (lf 1135024764781297750) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8523341871) (lf 84665750994952) (lf 8523341871) (lf 8523341871)) (node (lf 8255266859) (lf 945838390623109142) (lf 8255266859) (lf 8255266859)) (node (lf 3473761) (lf 108859033698354) (lf 3473761) (lf 3473761))) (node (node (lf 3557105701) (lf 7527028270378879615000) (lf 3557105701) (lf 3557105701)) (node (lf 1486246157188956235) (lf 76968364245004) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 69827109511255) (lf 891797393312612378) (lf 69827109511255) (lf 69827109511255)) (lf 954852740864573456)) (node (node (lf 7583703087) (lf 9371720700947792756776) (lf 7583703087) (lf 7583703087)) (node (lf 48933972369429) (lf 891790796242862094) (lf 48933972369429) (lf 48933972369429)) (node (lf 139105000128748) (lf 137447141064740) (lf 139105000128748) (lf 139105000128748)) (lf 1144003926154002462))) (node (node (node (lf 918828892453707914) (lf 981891933365026870) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16711622825) (lf 76968364179464) (lf 16711622825) (lf 16711622825)) (node (lf 2089175) (lf 107756703268884) (lf 2089175) (lf 2089175)) (node (lf 3424565) (lf 134148204118054) (lf 3424565) (lf 3424565))) (node (node (lf 50031738724379) (lf 7526956208386795044880) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564849) (lf 134148203511816) (lf 1564849) (lf 1564849)) (node (lf 139104396091565) (lf 1107967979624382486) (lf 139104396091565) (lf 139104396091565)) (node (lf 3244399) (lf 135247849963570) (lf 3244399) (lf 3244399))) (node (node (lf 57727112224777) (lf 7527055291976643887128) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710733) (lf 76969169731596) (lf 59928551710733) (lf 59928551710733)) (node (lf 9372063017957968363702) (lf 882790193923702810) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 819744752580083736)) (node (node (lf 16174686353) (lf 9371909852132142661672) (lf 16174686353) (lf 16174686353)) (node (lf 134154714497220) (lf 891790796242960398) (lf 134154714497220) (lf 134154714497220)) (node (lf 1056895) (lf 7382384676) (lf 1056895) (lf 1056895)) (lf 954855490918711336)))) (node (node (node (node (lf 1597579) (lf 1080958479508570156) (lf 1597579) (lf 1597579)) (node (lf 93091568025198314593222676) (lf 7822320307239519846454) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401685) (lf 1125977980356378638) (lf 5973401685) (lf 5973401685)) (node (lf 3457297) (lf 1062977062656868388) (lf 3457297) (lf 3457297))) (node (node (lf 82209907429036952849072140) (lf 954873085252239432) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124077) (lf 2550300680) (lf 4094124077) (lf 4094124077)) (node (lf 16577798375) (lf 107759522054164) (lf 16577798375) (lf 16577798375)) (node (lf 3195211) (lf 1126008766681628714) (lf 3195211) (lf 3195211))) (node (node (lf 85837127663781805736280084) (lf 6420169582758764707864) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1468220762757857351) (lf 111055640870920) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 132507057856689) (lf 1107967979624480790) (lf 132507057856689) (lf 132507057856689)) (node (lf 3375485) (lf 1062960570116702282) (lf 3375485) (lf 3375485))) (node (node (lf 59926403964941) (lf 8043600154838469885976) (lf 59926403964941) (lf 59926403964941)) (node (lf 113813078204559) (lf 675618011981463566) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905574121656) (lf 9076680874462378754074) (lf 136905574121656) (lf 136905574121656)) (lf 783715955829489692))) (node (node (node (lf 13355901063) (lf 1135002774548742190) (lf 13355901063) (lf 13355901063)) (node (lf 65425170161703) (lf 1098956383061966862) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765696388745191374874) (lf 1098962979258581012) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3359007) (lf 7382319142) (lf 3359007) (lf 3359007))) (node (node (lf 5704491029) (lf 981897979403911246) (lf 5704491029) (lf 5704491029)) (node (lf 12684992669) (lf 82466727706632) (lf 12684992669) (lf 12684992669)) (node (lf 1117024664621465800) (lf 693636809342795798) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3391829) (lf 891820483057057842) (lf 3391829) (lf 3391829))) (node (node (lf 87421577519247) (lf 7895918115857467949080) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729259986953) (lf 127550731649032) (lf 57729259986953) (lf 57729259986953)) (node (lf 1675405039931916340) (lf 9224317875248083648534) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 734173610343907344)) (node (node (lf 61027123585067) (lf 9371873814539030609944) (lf 61027123585067) (lf 61027123585067)) (node (lf 1522266157846528083) (lf 78067876003854) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9372081034554964132026) (lf 9224480007033692536858) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 810737553727979550))) (node (node (node (lf 3020038157) (lf 1080962877555081268) (lf 3020038157) (lf 3020038157)) (node (lf 8120639541) (lf 7382269985) (lf 8120639541) (lf 8120639541)) (node (lf 6241869853) (lf 2818883604) (lf 6241869853) (lf 6241869853)) (node (lf 3326251) (lf 1107994367903711270) (lf 3326251) (lf 3326251))) (node (node (lf 1253401) (lf 1117024659922944112) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 84669777526792) (lf 12819325087) (lf 12819325087)) (node (lf 16846250187) (lf 1107967979624366102) (lf 16846250187) (lf 16846250187)) (node (lf 3162467) (lf 945866977925742642) (lf 3162467) (lf 3162467))) (node (node (lf 1324087980348211239) (lf 8043537104443686584344) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 129207314800843) (lf 693631311784656908) (lf 129207314800843) (lf 129207314800843)) (node (lf 1684415537923154006) (lf 84669777608730) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 1134996725959720976)) (node (node (lf 3288670225) (lf 7822230227550390878248) (lf 3288670225) (lf 3288670225)) (node (lf 46734814781461) (lf 78072707858446) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089087) (lf 115454224187428) (lf 2089087) (lf 2089087)) (lf 878297596123529256))) (node (node (node (lf 43432789811215) (lf 1144014371850010678) (lf 43432789811215) (lf 43432789811215)) (node (lf 33539064422427) (lf 675618010907656200) (lf 33539064422427) (lf 33539064422427)) (node (lf 2089119) (lf 129749620178964) (lf 2089119) (lf 2089119)) (node (lf 3506491) (lf 1126034055449444390) (lf 3506491) (lf 3506491))) (node (node (lf 102815008792731) (lf 7379454313390888255504) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466222612656) (lf 107756703236104) (lf 104466222612656) (lf 104466222612656)) (node (lf 1135039063399415980) (lf 891795194289405974) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3457393) (lf 891820485741428804) (lf 3457393) (lf 3457393))) (node (node (lf 15570698409) (lf 8043564126041450856472) (lf 15570698409) (lf 15570698409)) (node (lf 112713566560397) (lf 1125976880844193804) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372058511608756486326) (lf 1044919782924959770) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 900809545872900120)) (node (node (lf 168229171789875) (lf 7822203208151649861676) (lf 168229171789875) (lf 168229171789875)) (node (lf 48934106587159) (lf 7305793436785970806798) (lf 48934106587159) (lf 48934106587159)) (node (lf 3187075) (lf 945863679390810148) (lf 3187075) (lf 3187075)) (lf 1080956280485314600)))) (node (node (node (node (lf 106505) (lf 810743601377476654) (lf 106505) (lf 106505)) (node (lf 16376103093) (lf 9298077849736501100602) (lf 16376103093) (lf 16376103093)) (node (lf 8120901717) (lf 82466727706644) (lf 8120901717) (lf 8120901717)) (node (lf 3375385) (lf 129749754937380) (lf 3375385) (lf 3375385))) (node (node (lf 9731948684) (lf 1080973872671359048) (lf 9731948684) (lf 9731948684)) (node (lf 4094074909) (lf 108856348934152) (lf 4094074909) (lf 4094074909)) (node (lf 66528037642313) (lf 111058056986644) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342667) (lf 111058056986666) (lf 3342667) (lf 3342667))) (node (node (lf 10537353356) (lf 7379400274593406222360) (lf 10537353356) (lf 10537353356)) (node (lf 113812943986823) (lf 134148203626504) (lf 113812943986823) (lf 113812943986823)) (node (lf 132506990739632) (lf 9076680872263355498518) (lf 132506990739632) (lf 132506990739632)) (node (lf 3506557) (lf 1108000964973805650) (lf 3506557) (lf 3506557))) (node (node (lf 130304812884109) (lf 7379535382582227583000) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465229) (lf 7305586271203111387150) (lf 5436465229) (lf 5436465229)) (node (lf 68727731871803) (lf 9076689881661633511450) (lf 68727731871803) (lf 68727731871803)) (lf 900809546141335580))) (node (node (node (lf 4899086345) (lf 837768497676632116) (lf 4899086345) (lf 4899086345)) (node (lf 135802505322647) (lf 1107967979624341526) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698569883) (lf 2818867220) (lf 14698569883) (lf 14698569883)) (node (lf 3490079) (lf 127550328553510) (lf 3490079) (lf 3490079))) (node (node (lf 30238650343447) (lf 1144027565989544014) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341815) (lf 1044917583901540360) (lf 4228341815) (lf 4228341815)) (node (lf 7449976939) (lf 693636813369327638) (lf 7449976939) (lf 7449976939)) (node (lf 3359067) (lf 1062957271447273522) (lf 3359067) (lf 3359067))) (node (node (lf 10671546511) (lf 9297870665461944008728) (lf 10671546511) (lf 10671546511)) (node (lf 127556839325892) (lf 639588115316588556) (lf 127556839325892) (lf 127556839325892)) (node (lf 136905641074869) (lf 1107967979624972310) (lf 136905641074869) (lf 136905641074869)) (lf 783715955024183312)) (node (node (lf 104465417232526) (lf 6715425577628246376478) (lf 104465417232526) (lf 104465417232526)) (node (lf 120410953392339) (lf 891790796242845710) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727732084845) (lf 108856349081636) (lf 68727732084845) (lf 68727732084845)) (lf 900809546275553310))) (node (node (node (lf 42334217805837) (lf 837769597188259894) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639157) (lf 135247849472033) (lf 12416639157) (lf 12416639157)) (node (lf 8389369933) (lf 111055640772628) (lf 8389369933) (lf 8389369933)) (node (lf 3162419) (lf 1062964968028782630) (lf 3162419) (lf 3162419))) (node (node (lf 84628054252200188107194376) (lf 1144052854756982908) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325175) (lf 3355738120) (lf 17114325175) (lf 17114325175)) (node (lf 62129722466349) (lf 882787994900414486) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309923) (lf 1126010965704917042) (lf 3309923) (lf 3309923))) (node (node (lf 1384489) (lf 9371702677753190219800) (lf 1384489) (lf 1384489)) (node (lf 8634058123378647646346) (lf 891789696731217932) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140204444672231) (lf 891797393312628762) (lf 140204444672231) (lf 140204444672231)) (lf 756694357796782104)) (node (node (lf 11879702697) (lf 7822239234749645635624) (lf 11879702697) (lf 11879702697)) (node (lf 64327135043605) (lf 882783596853936142) (lf 64327135043605) (lf 64327135043605)) (node (lf 14093889002893577470014) (lf 135247849406500) (lf 14093889002893577470014) (lf 14093889002893577470014)) (lf 878301994170105896))) (node (node (node (lf 1216014783430770703) (lf 927843788759089210) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 67623924949019) (lf 78068681129992) (lf 67623924949019) (lf 67623924949019)) (node (lf 12987084339227268874272) (lf 137447141097492) (lf 12987084339227268874272) (lf 12987084339227268874272)) (node (lf 3408193) (lf 111055640870954) (lf 3408193) (lf 3408193))) (node (node (lf 120409073885339) (lf 6715389541134645952528) (lf 120409073885339) (lf 120409073885339)) (node (lf 1728707) (lf 7382286344) (lf 1728707) (lf 1728707)) (node (lf 69826572574767) (lf 82470754402326) (lf 69826572574767) (lf 69826572574767)) (node (lf 3211639) (lf 9224317900536851087428) (lf 3211639) (lf 3211639))) (node (node (lf 58827026571307) (lf 9371729699350954491928) (lf 58827026571307) (lf 58827026571307)) (node (lf 112713499443340) (lf 8707754992490189996044) (lf 112713499443340) (lf 112713499443340)) (node (lf 66528440295481) (lf 1125984577425588250) (lf 66528440295481) (lf 66528440295481)) (lf 954852741401444376)) (node (node (lf 31339638579221) (lf 7822239236948668891180) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426780905495) (lf 9076689875064563744782) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 945864778902454308) (lf 3350935) (lf 3350935)) (lf 783720904101576748)))) (node (node (node (node (lf 172045) (lf 900827139535339566) (lf 172045) (lf 172045)) (node (lf 31339772698647) (lf 2818842632) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 82470754238484) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 137447141654564) (lf 3522841) (lf 3522841))) (node (node (lf 10403111059) (lf 1144024269602144328) (lf 10403111059) (lf 10403111059)) (node (lf 8389107741) (lf 7382138888) (lf 8389107741) (lf 8389107741)) (node (lf 1621361844068098120) (lf 1099005860212703252) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3359055) (lf 1098993765584617514) (lf 3359055) (lf 3359055))) (node (node (lf 1302559) (lf 6420178589958019465240) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 909834881834975240) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846348531) (lf 8707773012386257649686) (lf 16846348531) (lf 16846348531)) (lf 3408255)) (node (node (lf 129754989961356) (lf 9297996766251510611992) (lf 129754989961356) (lf 129754989961356)) (node (lf 5436448841) (lf 693632410490978318) (lf 5436448841) (lf 5436448841)) (node (lf 13946306040904549089338) (lf 945840591525789722) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 954870333855924252))) (node (node (node (lf 40134926082057) (lf 918841538447507508) (lf 40134926082057) (lf 40134926082057)) (node (lf 135252682399894) (lf 8657354788) (lf 135252682399894) (lf 135252682399894)) (node (lf 138003407855819) (lf 111055640756244) (lf 138003407855819) (lf 138003407855819)) (node (lf 3227943) (lf 135247849472038) (lf 3227943) (lf 3227943))) (node (node (lf 1252030385236410391) (lf 1144030864524427348) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228309039) (lf 1125982378402168840) (lf 4228309039) (lf 4228309039)) (node (lf 8255299691) (lf 82466190950422) (lf 8255299691) (lf 8255299691)) (node (lf 3318163) (lf 909835981346619442) (lf 3318163) (lf 3318163))) (node (node (lf 270361) (lf 6641584554839210524696) (lf 270361) (lf 270361)) (node (lf 15570903236) (lf 8707502790911056789516) (lf 15570903236) (lf 15570903236)) (node (lf 1117027414004367540) (lf 84664945770522) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 900809545336029200)) (node (node (lf 12752117902) (lf 6715389554328785485864) (lf 12752117902) (lf 12752117902)) (node (lf 8929206032956583854226) (lf 78072707842062) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 114852675792889672121417788) (lf 129749620146212) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 981874339568369694))) (node (node (node (lf 112711552966797) (lf 927841589735833654) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622761) (lf 639588113840177160) (lf 12416622761) (lf 12416622761)) (node (lf 1794255) (lf 134148203528212) (lf 1794255) (lf 1794255)) (node (lf 3309875) (lf 1126015363751493670) (lf 3309875) (lf 3309875))) (node (node (lf 1507481) (lf 6420151563962208682000) (lf 1507481) (lf 1507481)) (node (lf 499769) (lf 115454224138248) (lf 499769) (lf 499769)) (node (lf 13429734148749316948012) (lf 1044917583901671446) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3309929) (lf 1099005860212703282) (lf 3309929) (lf 3309929))) (node (node (lf 26940786663433) (lf 6641611576436974796824) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162635) (lf 76969169698828) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905775440055) (lf 1098962979258679322) (lf 136905775440055) (lf 136905775440055)) (lf 783715955561054232)) (node (node (lf 11879686289) (lf 7896125290236420390952) (lf 11879686289) (lf 11879686289)) (node (lf 134704470319301) (lf 1062927584633110542) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204578889919) (lf 111055640870948) (lf 140204578889919) (lf 140204578889919)) (lf 900827139132686376))) (node (node (node (lf 113811198828687) (lf 981891933633462330) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001394393243) (lf 945833992576417800) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892547) (lf 115454224252948) (lf 1892547) (lf 1892547)) (node (lf 3522881) (lf 134148203626538) (lf 3522881) (lf 3522881))) (node (node (lf 8043492070650799079562) (lf 6715425569931664982032) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5704851525) (lf 3355787272) (lf 5704851525) (lf 5704851525)) (node (lf 13503521126143666798638) (lf 882787994900512790) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3424633) (lf 7748542346939895201862) (lf 3424633) (lf 3424633))) (node (node (lf 1342130966965370923) (lf 7896017195049270280216) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 61028331806795) (lf 9076861010750892507148) (lf 61028331806795) (lf 61028331806795)) (node (lf 113643749955257345633878072) (lf 945840589646479386) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1080953530968047640)) (node (node (lf 64325524299827) (lf 7822230230848925761582) (lf 64325524299827) (lf 64325524299827)) (node (lf 16577650899) (lf 9224281842053018107918) (lf 16577650899) (lf 16577650899)) (node (lf 3514795) (lf 1098987168514752548) (lf 3514795) (lf 3514795)) (lf 900814494413422636))))) (node (node (node (node (node (lf 1597575) (lf 954870334929666092) (lf 1597575) (lf 1597575)) (node (lf 93089501971846011145191444) (lf 7527091336166825705524) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430036119) (lf 1062927584767868942) (lf 14430036119) (lf 14430036119)) (node (lf 3293455) (lf 115456103563300) (lf 3293455) (lf 3293455))) (node (node (lf 1187857) (lf 918844286085726280) (lf 1187857) (lf 1187857)) (node (lf 137451705688218) (lf 82464848642056) (lf 137451705688218) (lf 137451705688218)) (node (lf 1990851) (lf 137447141163028) (lf 1990851) (lf 1990851)) (node (lf 3342663) (lf 1107993268392067114) (lf 3342663) (lf 3342663))) (node (node (lf 1286173) (lf 9371846788543219826704) (lf 1286173) (lf 1286173)) (node (lf 116561924366530) (lf 137447141097480) (lf 116561924366530) (lf 116561924366530)) (node (lf 111225898279995991998988336) (lf 1062931982679687190) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3244411) (lf 1107994367904038982) (lf 3244411) (lf 3244411))) (node (node (lf 24741897609229) (lf 7527091320773662916632) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322785372643846045710) (lf 1098956382188765198) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 136905708437736) (lf 7305793443383040573466) (lf 136905708437736) (lf 136905708437736)) (lf 756694358065217564))) (node (node (node (lf 565285) (lf 981880387217866798) (lf 565285) (lf 565285)) (node (lf 65424633258023) (lf 78073983025166) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626072694811) (lf 84665214124052) (lf 67626072694811) (lf 67626072694811)) (node (lf 3440925) (lf 108856349114406) (lf 3440925) (lf 3440925))) (node (node (lf 3556974613) (lf 1135019267223158860) (lf 3556974613) (lf 3556974613)) (node (lf 12685058221) (lf 82465788182536) (lf 12685058221) (lf 12685058221)) (node (lf 136905372803241) (lf 693636808403271702) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293523) (lf 1126029657402867754) (lf 3293523) (lf 3293523))) (node (node (lf 10551816850933027127318) (lf 7526983234382605828120) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 57729259987013) (lf 909835981346619400) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727597867061) (lf 945838392502534166) (lf 68727597867061) (lf 68727597867061)) (lf 734170311808974864)) (node (node (lf 34637770743847) (lf 7896107267041817853976) (lf 34637770743847) (lf 34637770743847)) (node (lf 7583965201) (lf 693632415322816526) (lf 7583965201) (lf 7583965201)) (node (lf 9372081034555501134042) (lf 1098962979259269146) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 756694358199435294))) (node (node (node (lf 13624270987) (lf 963877534721294388) (lf 13624270987) (lf 13624270987)) (node (lf 8120639543) (lf 108856349065249) (lf 8120639543) (lf 8120639543)) (node (lf 6241869909) (lf 134148203511828) (lf 6241869909) (lf 6241869909)) (node (lf 3244331) (lf 1107993268392067110) (lf 3244331) (lf 3244331))) (node (node (lf 7895918115861830975622) (lf 1144031964036055126) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341855) (lf 882790193923571720) (lf 8523341855) (lf 8523341855)) (node (lf 7181262891) (lf 1044917583901655062) (lf 7181262891) (lf 7181262891)) (node (lf 3490145) (lf 1098987168514752562) (lf 3490145) (lf 3490145))) (node (node (lf 3557138469) (lf 7600815246673852039192) (lf 3557138469) (lf 3557138469)) (node (lf 1486246157188972619) (lf 76969169551372) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 69827109511223) (lf 909811792090529818) (lf 69827109511223) (lf 69827109511223)) (lf 954870333050617872)) (node (node (lf 3288703017) (lf 6715425583125804515368) (lf 3288703017) (lf 3288703017)) (node (lf 51132995625029) (lf 909805195020779534) (lf 51132995625029) (lf 51132995625029)) (node (lf 139105000128700) (lf 3355787300) (lf 139105000128700) (lf 139105000128700)) (lf 774711505823563816))) (node (node (node (lf 918828892453732493) (lf 1080963977066709046) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622809) (lf 882782497342062600) (lf 16711622809) (lf 16711622809)) (node (lf 1761439) (lf 111055640805396) (lf 1761439) (lf 1761439)) (node (lf 3359031) (lf 135247849963558) (lf 3359031) (lf 3359031))) (node (node (lf 50031738740763) (lf 7600743184681767469072) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548473) (lf 135247849357320) (lf 1548473) (lf 1548473)) (node (lf 132507057627309) (lf 1125982378402299926) (lf 132507057627309) (lf 132507057627309)) (node (lf 3260783) (lf 1108019656671526962) (lf 3260783) (lf 3260783))) (node (node (lf 57728185999369) (lf 7600842268271616311320) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114947140) (lf 891789696731267084) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9372063017957968232630) (lf 891797393312661530) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 878301993096364056)) (node (node (lf 8855234388183685070992) (lf 9372062974519473537064) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16376307908) (lf 909805195020877838) (lf 16376307908) (lf 16376307908)) (node (lf 1056893) (lf 135247849472036) (lf 1056893) (lf 1056893)) (lf 954870334661230632)))) (node (node (node (node (lf 1335443) (lf 1116987276527599660) (lf 1335443) (lf 1335443)) (node (lf 12617973941) (lf 7896107283534492270646) (lf 12617973941) (lf 12617973941)) (node (lf 8120901719) (lf 82465788182548) (lf 8120901719) (lf 8120901719)) (node (lf 3490065) (lf 127550731649060) (lf 3490065) (lf 3490065))) (node (node (lf 82209907429036952849072136) (lf 963880282359513160) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124061) (lf 2818736136) (lf 4094124061) (lf 4094124061)) (node (lf 15638257863) (lf 1107993268392067092) (lf 15638257863) (lf 15638257863)) (node (lf 3244363) (lf 945866977925742634) (lf 3244363) (lf 3244363))) (node (node (lf 85837127663781805736280076) (lf 6641530511643681980440) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 179225630408775) (lf 115454224252936) (lf 179225630408775) (lf 179225630408775)) (node (lf 16175169768) (lf 7305793441184017317910) (lf 16175169768) (lf 16175169768)) (node (lf 3391869) (lf 1107996566927294538) (lf 3391869) (lf 3391869))) (node (node (lf 59926403915789) (lf 9150404799263056248856) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893197967) (lf 675618012249899022) (lf 13893197967) (lf 13893197967)) (node (lf 2056315) (lf 9224254827052323602458) (lf 2056315) (lf 2056315)) (lf 810737553593761820))) (node (node (node (lf 108861718642823) (lf 1144009973803499566) (lf 108861718642823) (lf 108861718642823)) (node (lf 65424633159703) (lf 2416189460) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696388745191309338) (lf 1107970178647539732) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3408159) (lf 107756703334438) (lf 3408159) (lf 3408159))) (node (node (lf 46732801187861) (lf 1080977171206242382) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091053) (lf 882787994900283400) (lf 16980091053) (lf 16980091053)) (node (lf 1117024664621465768) (lf 7305604289999667413014) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3539285) (lf 909834881834975282) (lf 3539285) (lf 3539285))) (node (node (lf 10671579287) (lf 8043492068447412797464) (lf 10671579287) (lf 10671579287)) (node (lf 57729259970569) (lf 1099005860212703240) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104933028083) (lf 1062931982814380054) (lf 139104933028083) (lf 139104933028083)) (lf 756694357259911184)) (node (node (lf 61026049810447) (lf 9150548914451132366872) (lf 61026049810447) (lf 61026049810447)) (node (lf 185823237144659) (lf 78068144439310) (lf 185823237144659) (lf 185823237144659)) (node (lf 9298289549712696230074) (lf 2818883620) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 819744752982736926))) (node (node (node (lf 24740957921293) (lf 1116991674574110772) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825541145) (lf 135247849357345) (lf 3825541145) (lf 3825541145)) (node (lf 6241820749) (lf 3355754516) (lf 6241820749) (lf 6241820749)) (node (lf 3391789) (lf 945866977925742630) (lf 3391789) (lf 3391789))) (node (node (lf 13745439023113) (lf 1135039058432458864) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325179) (lf 1125984577425457160) (lf 17114325179) (lf 17114325179)) (node (lf 1941613) (lf 1125982378402283542) (lf 1941613) (lf 1941613)) (node (lf 3195235) (lf 111058056986674) (lf 3195235) (lf 3195235))) (node (node (lf 161631296618535) (lf 8855193843688383250456) (lf 161631296618535) (lf 161631296618535)) (node (lf 8634058124478226456770) (lf 9224065668171392303116) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1684415537923153974) (lf 1125984577425539098) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 1144003925214478352)) (node (node (lf 7583703081) (lf 7896017203845363302440) (lf 7583703081) (lf 7583703081)) (node (lf 64327135158293) (lf 1098956382188912654) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827243729007) (lf 127550328487972) (lf 69827243729007) (lf 69827243729007)) (lf 810740302842593320))) (node (node (node (lf 43433863553039) (lf 900822190994817082) (lf 43433863553039) (lf 43433863553039)) (node (lf 34638576115755) (lf 78067741605896) (lf 34638576115755) (lf 34638576115755)) (node (lf 1144034166482518174) (lf 7382319124) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3522875) (lf 1126035154961088550) (lf 3522875) (lf 3522875))) (node (node (lf 120407194837147) (lf 7527028265980833103888) (lf 120407194837147) (lf 120407194837147)) (node (lf 1614019) (lf 108856349081608) (lf 1614019) (lf 1614019)) (node (lf 1080994218401956012) (lf 909809593067323414) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3482023) (lf 7748542345840383574084) (lf 3482023) (lf 3482023))) (node (node (lf 15570763945) (lf 8855220865286147522584) (lf 15570763945) (lf 15570763945)) (node (lf 130305886871693) (lf 1062926485121548300) (lf 130305886871693) (lf 130305886871693)) (node (lf 2039929) (lf 1062934181702877210) (lf 2039929) (lf 2039929)) (lf 900827138058944536)) (node (node (lf 168229171806259) (lf 6862999537914772619308) (lf 168229171806259) (lf 168229171806259)) (node (lf 65426781003847) (lf 882783599672721422) (lf 65426781003847) (lf 65426781003847)) (node (lf 3219847) (lf 1044942872669356068) (lf 3219847) (lf 3219847)) (lf 1116985077504344104)))) (node (node (node (node (lf 172041) (lf 819750800632234030) (lf 172041) (lf 172041)) (node (lf 1499191) (lf 7896161336625625464904) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 882787994900283412) (lf 5973385241) (lf 5973385241)) (node (lf 3408153) (lf 1126029657402867748) (lf 3408153) (lf 3408153))) (node (node (lf 96766755192972) (lf 1117002669690388552) (lf 96766755192972) (lf 96766755192972)) (node (lf 8389107765) (lf 111055640625160) (lf 8389107765) (lf 8389107765)) (node (lf 66528037642281) (lf 1062964968028782612) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391821) (lf 1107996566926999594) (lf 3391821) (lf 3391821))) (node (node (lf 12617752730) (lf 7600761203478323494936) (lf 12617752730) (lf 12617752730)) (node (lf 127008023060679) (lf 135247849472008) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577896691) (lf 8560181045397803286550) (lf 16577896691) (lf 16577896691)) (node (lf 3539325) (lf 9224480037820018114642) (lf 3539325) (lf 3539325))) (node (node (lf 103365905588364) (lf 7600896311467144855576) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465225) (lf 7453160223793056235534) (lf 5436465225) (lf 5436465225)) (node (lf 69827243630651) (lf 9224263834251578359834) (lf 69827243630651) (lf 69827243630651)) (lf 918823944650850332))) (node (node (node (lf 22541666230281) (lf 900818892459933748) (lf 22541666230281) (lf 22541666230281)) (node (lf 104465954168982) (lf 1107967980363235350) (lf 104465954168982) (lf 104465954168982)) (node (lf 16846119115) (lf 3355738132) (lf 16846119115) (lf 16846119115)) (node (lf 3522847) (lf 129749620244518) (lf 3522847) (lf 3522847))) (node (node (lf 47830836387863) (lf 963886879429279828) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341807) (lf 82470754238472) (lf 4228341807) (lf 4228341807)) (node (lf 8255283307) (lf 9076491721079005593622) (lf 8255283307) (lf 8255283307)) (node (lf 3391835) (lf 107759522054194) (lf 3391835) (lf 3391835))) (node (node (lf 855771350710796430) (lf 9371657641756916432920) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13490503876) (lf 639588115450806284) (lf 13490503876) (lf 13490503876)) (node (lf 139104664330421) (lf 1125982378402889750) (lf 139104664330421) (lf 139104664330421)) (lf 810737552788455440)) (node (node (lf 12752126127) (lf 7896017198347805163550) (lf 12752126127) (lf 12752126127)) (node (lf 8929206034056162730178) (lf 945833992576598030) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727732084797) (lf 111055640772644) (lf 68727732084797) (lf 68727732084797)) (lf 927831144039825438))) (node (node (node (lf 95118293082253) (lf 900819991971561526) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639145) (lf 891820483057057825) (lf 12416639145) (lf 12416639145)) (node (lf 6241755165) (lf 115454224154644) (lf 6241755165) (lf 6241755165)) (node (lf 3195187) (lf 115456103563302) (lf 3195187) (lf 3195187))) (node (node (lf 12349284502) (lf 5829855753602429288464) (lf 12349284502) (lf 12349284502)) (node (lf 12819226783) (lf 107756703219720) (lf 12819226783) (lf 12819226783)) (node (lf 68726792233005) (lf 891795194289373206) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342691) (lf 115456103563314) (lf 3342691) (lf 3342691))) (node (node (lf 26940786663461) (lf 6420241640352802766872) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478159274122) (lf 1062926485121433612) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140204444672215) (lf 909811792090546202) (lf 140204444672215) (lf 140204444672215)) (lf 878294296514854936)) (node (node (lf 11879702673) (lf 7527172394363048755240) (lf 11879702673) (lf 11879702673)) (node (lf 102762089264516544363790356) (lf 909805195020812302) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 14093889002893577404478) (lf 137447141097508) (lf 14093889002893577404478) (lf 14093889002893577404478)) (lf 837761900606865448))) (node (node (node (lf 96217938927759) (lf 954865386523361338) (lf 96217938927759) (lf 96217938927759)) (node (lf 67623924883483) (lf 882783596853706760) (lf 67623924883483) (lf 67623924883483)) (node (lf 2900074) (lf 107756703334420) (lf 2900074) (lf 2900074)) (node (lf 3440961) (lf 115454224252970) (lf 3440961) (lf 3440961))) (node (node (lf 102815008776331) (lf 7379472327789397770256) (lf 102815008776331) (lf 102815008776331)) (node (lf 1613893) (lf 134148203528200) (lf 1613893) (lf 1613893)) (node (lf 62129856700463) (lf 1098960780235456534) (lf 62129856700463) (lf 62129856700463)) (node (lf 3252619) (lf 1044942873072304196) (lf 3252619) (lf 3252619))) (node (node (lf 1342104577880981547) (lf 6715425574329711493144) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 129756131049612) (lf 9076689873965052117004) (lf 129756131049612) (lf 129756131049612)) (node (lf 113643749955258445950943288) (lf 882790193923768346) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 954870333587488792)) (node (node (lf 64325255864371) (lf 7527109346167288709164) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104419557713788950) (lf 7748542316153569624078) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3416479) (lf 1044943972181000228) (lf 3416479) (lf 3416479)) (lf 810742501865848876)))) (node (node (node (node (lf 303117) (lf 918829992434565166) (lf 303117) (lf 303117)) (node (lf 65424767508519) (lf 76974471151628) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398278219) (lf 1098960780235292692) (lf 51133398278219) (lf 51133398278219)) (node (lf 3244315) (lf 1126034055449444388) (lf 3244315) (lf 3244315))) (node (node (lf 14161207443) (lf 927853684363739212) (lf 14161207443) (lf 14161207443)) (node (lf 12685107381) (lf 134148203380744) (lf 12685107381) (lf 12685107381)) (node (lf 1621361844068098088) (lf 134148204118036) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3457359) (lf 1108000964973576234) (lf 3457359) (lf 3457359))) (node (node (lf 17044242358287) (lf 6641539518842936737816) (lf 17044242358287) (lf 17044242358287)) (node (lf 8486466154191170060422) (lf 945863679390810120) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577880275) (lf 909809595483504662) (lf 16577880275) (lf 16577880275)) (lf 3441023)) (node (node (lf 1433647) (lf 9371783742546483036184) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 693632410759413774) (lf 7583965261) (lf 7583965261)) (node (lf 140204713140443) (lf 9076743924857162055706) (lf 140204713140443) (lf 140204713140443)) (lf 963859940924637212))) (node (node (node (lf 9597722763) (lf 927840490224205876) (lf 9597722763) (lf 9597722763)) (node (lf 1515577) (lf 3355738145) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 115454224138260) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260711) (lf 945863679390810150) (lf 3260711) (lf 3260711))) (node (node (lf 1252047979033067543) (lf 981902377450422358) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228309023) (lf 84664811470856) (lf 4228309023) (lf 4228309023)) (node (lf 7449960523) (lf 82466727821334) (lf 7449960523) (lf 7449960523)) (node (lf 3375457) (lf 945864778902454322) (lf 3375457) (lf 3375457))) (node (node (lf 270353) (lf 6715371531134182948888) (lf 270353) (lf 270353)) (node (lf 1663051) (lf 639588120282644492) (lf 1663051) (lf 1663051)) (node (lf 1135041812513849524) (lf 84665214205978) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 900827137522073616)) (node (node (lf 1450033) (lf 7379472340983537303592) (lf 1450033) (lf 1450033)) (node (lf 8929206034056095482002) (lf 1125977980355772430) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852675792886373586534460) (lf 7382286372) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1080953531370700830))) (node (node (node (lf 774704907479523466) (lf 954863187500105782) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416622745) (lf 76967156219912) (lf 12416622745) (lf 12416622745)) (node (lf 2089179) (lf 135247849373716) (lf 2089179) (lf 2089179)) (node (lf 3326259) (lf 127550731649062) (lf 3326259) (lf 3326259))) (node (node (lf 1269787) (lf 6641512492847125954576) (lf 1269787) (lf 1269787)) (node (lf 96718788214909369626001440) (lf 127550328438792) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 13429788191944845393964) (lf 1062931982679588886) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3178861) (lf 1108015258624950322) (lf 3178861) (lf 3178861))) (node (node (lf 57727649128487) (lf 6715398552731947221016) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132458688581) (lf 1062926485121449996) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905775308983) (lf 1107970178647638042) (lf 136905775308983) (lf 136905775308983)) (lf 878297595049787416)) (node (node (lf 16174686381) (lf 9371864816135868874792) (lf 16174686381) (lf 16174686381)) (node (lf 134154714497220) (lf 78072707891214) (lf 134154714497220) (lf 134154714497220)) (node (lf 17114816703) (lf 115454224252964) (lf 17114816703) (lf 17114816703)) (lf 918826693899681832))) (node (node (node (lf 6420178585566483398790) (lf 1080966176089964602) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 138001528610971) (lf 1044913185854963720) (lf 138001528610971) (lf 138001528610971)) (node (lf 1892515) (lf 127550328553492) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 135247849472042) (lf 3547567) (lf 3547567))) (node (node (lf 8043618172539944263826) (lf 7379508356586416799760) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 117111747322053) (lf 107756703268872) (lf 117111747322053) (lf 117111747322053)) (node (lf 13503584176538449985582) (lf 891795194289471510) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3449251) (lf 9224281872839343685702) (lf 3449251) (lf 3449251))) (node (node (lf 1417261) (lf 8043591147639215128600) (lf 1417261) (lf 1417261)) (node (lf 61028197556295) (lf 78067741655054) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905775554793) (lf 1062934181702942746) (lf 136905775554793) (lf 136905775554793)) (lf 1116982327987077144)) (node (node (lf 29140480991253) (lf 7379517380278345973806) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134423) (lf 945833994456023054) (lf 14430134423) (lf 14430134423)) (node (lf 3547567) (lf 1107994367903711268) (lf 3547567) (lf 3547567)) (lf 900827139401121836))))) (node (node (node (node (node (lf 1204363) (lf 963864889196724268) (lf 1204363) (lf 1204363)) (node (lf 93091568025198314593337380) (lf 7822239241346715402292) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16577650839) (lf 1098956382189502478) (lf 16577650839) (lf 16577650839)) (node (lf 3375377) (lf 1098993765584617508) (lf 3375377) (lf 3375377))) (node (node (lf 26939175854089) (lf 918844288233209928) (lf 26939175854089) (lf 26939175854089)) (node (lf 1548349) (lf 84664140333064) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 891820483057057812) (lf 1990819) (lf 1990819)) (node (lf 3375433) (lf 1126007667169984554) (lf 3375433) (lf 3375433))) (node (node (lf 85835946946058649289785356) (lf 5829873772398985314328) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 107756703334408) (lf 1630279) (lf 1630279)) (node (lf 111225898279995991730552880) (lf 82470754467862) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3277179) (lf 945866979804856394) (lf 3277179) (lf 3277179))) (node (node (lf 59926403964965) (lf 7600878297068635340824) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322920481182758518798) (lf 5682272792713718054926) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 136905708437688) (lf 7453367395972985421850) (lf 136905708437688) (lf 136905708437688)) (lf 878294296783290396))) (node (node (node (lf 10134610055) (lf 1080959579020197934) (lf 10134610055) (lf 10134610055)) (node (lf 65424633258007) (lf 78072707817486) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626072629275) (lf 84665750994964) (lf 67626072629275) (lf 67626072629275)) (node (lf 3490077) (lf 111055640805414) (lf 3490077) (lf 3490077))) (node (node (lf 5704458261) (lf 954876381639639118) (lf 5704458261) (lf 5704458261)) (node (lf 12685058205) (lf 82465922400264) (lf 12685058205) (lf 12685058205)) (node (lf 132506789159081) (lf 693636808537489430) (lf 132506789159081) (lf 132506789159081)) (node (lf 3342675) (lf 137447141654570) (lf 3342675) (lf 3342675))) (node (node (lf 10551816850933027127310) (lf 7600770210677578252312) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 40136939708425) (lf 108859033698312) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528305913909) (lf 9002956946363166375958) (lf 66528305913909) (lf 66528305913909)) (lf 878285499884830736)) (node (node (lf 25841409253391) (lf 9371846792941266337816) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 9076491716680959082510) (lf 1728595) (lf 1728595)) (node (lf 9372081034555501134010) (lf 1107970178648227866) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 774708756708950046))) (node (node (node (lf 13624369291) (lf 981883685752750132) (lf 13624369291) (lf 13624369291)) (node (lf 3825639465) (lf 108860308766756) (lf 3825639465) (lf 3825639465)) (node (lf 6241869901) (lf 135247849357332) (lf 6241869901) (lf 6241869901)) (node (lf 3260715) (lf 945864778902454310) (lf 3260715) (lf 3260715))) (node (node (lf 7896026202252887867526) (lf 1135026963804553306) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819325111) (lf 909811792090447880) (lf 12819325111) (lf 12819325111)) (node (lf 16846266603) (lf 1062931982679572502) (lf 16846266603) (lf 16846266603)) (node (lf 3514795) (lf 1107994367903711282) (lf 3514795) (lf 3514795))) (node (node (lf 1315079681447624741) (lf 7822176175558769311768) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 120410416455883) (lf 882782497342128140) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528440148023) (lf 945840589646364698) (lf 66528440148023) (lf 66528440148023)) (lf 963859940119330832)) (node (node (lf 3288702993) (lf 7379508369780556333096) (lf 3288702993) (lf 3288702993)) (node (lf 51132995624981) (lf 945833992576614414) (lf 51132995624981) (lf 51132995624981)) (node (lf 139105000063164) (lf 108856349114404) (lf 139105000063164) (lf 139105000063164)) (lf 878296496611885096))) (node (node (node (lf 1171471) (lf 1116992774085738550) (lf 1171471) (lf 1171471)) (node (lf 9150418326558640242840) (lf 1062926485121237000) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 2089167) (lf 115454224187412) (lf 2089167) (lf 2089167)) (node (lf 3424567) (lf 137447141654566) (lf 3424567) (lf 3424567))) (node (node (lf 1270064576834273307) (lf 7822104113566684741648) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1548465) (lf 137447141048328) (lf 1548465) (lf 1548465)) (node (lf 139104127393965) (lf 82466727870486) (lf 139104127393965) (lf 139104127393965)) (node (lf 3285391) (lf 1126035154961088562) (lf 3285391) (lf 3285391))) (node (node (lf 12349472937) (lf 7822203197156533583896) (lf 12349472937) (lf 12349472937)) (node (lf 100344827939109294114897932) (lf 76973196263436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150697582724241866934) (lf 909811792090578970) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 837759151089598488)) (node (node (lf 32439284441139) (lf 7379481350381815316524) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 78072707956750) (lf 1761367) (lf 1761367)) (node (lf 1056889) (lf 137447141163044) (lf 1056889) (lf 1056889)) (lf 963862690173468712)))) (node (node (node (node (lf 1597587) (lf 1135001675037114412) (lf 1597587) (lf 1597587)) (node (lf 134153036562613) (lf 9371846809433940754486) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973401625) (lf 82465922400276) (lf 5973401625) (lf 5973401625)) (node (lf 3211543) (lf 1108013059601661988) (lf 3211543) (lf 3211543))) (node (node (lf 82209907429036952849055752) (lf 963880284506996808) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107771) (lf 3355607048) (lf 8389107771) (lf 8389107771)) (node (lf 16577781959) (lf 1126007667169984532) (lf 16577781959) (lf 16577781959)) (node (lf 3260747) (lf 1044946171204288554) (lf 3260747) (lf 3260747))) (node (node (lf 85837127663781805736230924) (lf 6715317487938654404632) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 179226167279687) (lf 127550328553480) (lf 179226167279687) (lf 179226167279687)) (node (lf 16175169712) (lf 7748515298953851863062) (lf 16175169712) (lf 16175169712)) (node (lf 3416479) (lf 1126010965705211978) (lf 3416479) (lf 3416479))) (node (node (lf 90673421238059478307602444) (lf 9297978751853001097240) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893165199) (lf 675618012786769934) (lf 13893165199) (lf 13893165199)) (node (lf 69827377979483) (lf 7453376403172240179226) (lf 69827377979483) (lf 69827377979483)) (lf 819744752848519196))) (node (node (node (lf 1677860873) (lf 819754099167117364) (lf 1677860873) (lf 1677860873)) (node (lf 93696104730989123407855638) (lf 2818842644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698569931) (lf 1125984577425457172) (lf 14698569931) (lf 14698569931)) (node (lf 3440927) (lf 108856349179942) (lf 3440927) (lf 3440927))) (node (node (lf 5704687637) (lf 1117005968225271886) (lf 5704687637) (lf 5704687637)) (node (lf 16980091037) (lf 891795194289242120) (lf 16980091037) (lf 16980091037)) (node (lf 1080992019110232232) (lf 7453178242589612261398) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3359063) (lf 945863679390810162) (lf 3359063) (lf 3359063))) (node (node (lf 10671579279) (lf 8855148807692109463576) (lf 10671579279) (lf 10671579279)) (node (lf 99135164195684672269221896) (lf 1108013059601661960) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 139104933028053) (lf 9224434968838395494422) (lf 139104933028053) (lf 139104933028053)) (lf 878294295977984016)) (node (node (lf 61026049777679) (lf 9372062965723380514840) (lf 61026049777679) (lf 61026049777679)) (node (lf 185823505580115) (lf 78068681310222) (lf 185823505580115) (lf 185823505580115)) (node (lf 9372076526007534436538) (lf 3355754532) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 837759151492251678))) (node (node (node (lf 42333143965709) (lf 1135006073083625524) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639529) (lf 108860308766758) (lf 8120639529) (lf 8120639529)) (node (lf 8389369941) (lf 107756703236116) (lf 8389369941) (lf 8389369941)) (node (lf 3506477) (lf 111058056986662) (lf 3506477) (lf 3506477))) (node (node (lf 84628054252200188107210772) (lf 1144046257687216240) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819292335) (lf 2550431752) (lf 12819292335) (lf 12819292335)) (node (lf 68727060930637) (lf 82466190966806) (lf 68727060930637) (lf 68727060930637)) (node (lf 3228003) (lf 1098989367538040882) (lf 3228003) (lf 3228003))) (node (node (lf 161631833489447) (lf 9150341748868272947224) (lf 161631833489447) (lf 161631833489447)) (node (lf 8043708269824413548682) (lf 76968364376076) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1684412239320891446) (lf 84665751093274) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 734172511369134104)) (node (node (lf 7583703057) (lf 7379517376979811090472) (lf 7583703057) (lf 7583703057)) (node (lf 64327403610133) (lf 1125977980355788814) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826975227967) (lf 7382319140) (lf 69826975227967) (lf 69826975227967)) (lf 878300894658461736))) (node (node (node (lf 43433863667727) (lf 900827140340645946) (lf 43433863667727) (lf 43433863667727)) (node (lf 32439015923739) (lf 78067875823624) (lf 32439015923739) (lf 32439015923739)) (node (lf 1056861) (lf 134148203560980) (lf 1056861) (lf 1056861)) (node (lf 3350935) (lf 107756703334442) (lf 3350935) (lf 3350935))) (node (node (lf 102814874558611) (lf 7822176171160722800656) (lf 102814874558611) (lf 102814874558611)) (node (lf 1630403) (lf 115454224154632) (lf 1630403) (lf 1630403)) (node (lf 1135037413930401964) (lf 945838390623158294) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3506545) (lf 909834884250943556) (lf 3506545) (lf 3506545))) (node (node (lf 127555698294953) (lf 9150368770466037219352) (lf 127555698294953) (lf 127555698294953)) (node (lf 130305886822541) (lf 1107962482066341900) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528440393833) (lf 84669777657882) (lf 66528440393833) (lf 66528440393833)) (lf 918823944382414872)) (node (node (lf 1482805) (lf 7379517379178834346028) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 7748524301755060109326) (lf 47834326425623) (lf 47834326425623)) (node (lf 3252619) (lf 107759522054180) (lf 3252619) (lf 3252619)) (lf 1134999476013858856)))) (node (node (node (node (lf 303113) (lf 837765199141748782) (lf 303113) (lf 303113)) (node (lf 31339772796967) (lf 9371900862525073948744) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973286937) (lf 891795194289242132) (lf 5973286937) (lf 5973286937)) (node (lf 3424537) (lf 134148204118052) (lf 3424537) (lf 3424537))) (node (node (lf 11812348046) (lf 1135017068199903304) (lf 11812348046) (lf 11812348046)) (node (lf 4094009373) (lf 115454224007176) (lf 4094009373) (lf 4094009373)) (node (lf 62129453998121) (lf 1098993765584617492) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457357) (lf 1126010965704917034) (lf 3457357) (lf 3457357))) (node (node (lf 103364630364300) (lf 6198817661073102192664) (lf 103364630364300) (lf 103364630364300)) (node (lf 118210990497927) (lf 137447141163016) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846332147) (lf 9076689879462610255894) (lf 16846332147) (lf 16846332147)) (node (lf 3359103) (lf 1108013059601711208) (lf 3359103) (lf 3359103))) (node (node (lf 129754989985965) (lf 7896044216647034552344) (lf 129754989985965) (lf 129754989985965)) (node (lf 7583965263) (lf 675618016813301774) (lf 7583965263) (lf 7583965263)) (node (lf 69827243499579) (lf 9076707896060143026202) (lf 69827243499579) (lf 69827243499579)) (lf 927831143905607708))) (node (node (node (lf 40133852274697) (lf 900827139937992756) (lf 40133852274697) (lf 40133852274697)) (node (lf 135252682408119) (lf 84669777584154) (lf 135252682408119) (lf 135252682408119)) (node (lf 14698504347) (lf 107756703219732) (lf 14698504347) (lf 14698504347)) (node (lf 3178789) (lf 7382384678) (lf 3178789) (lf 3178789))) (node (node (lf 47832447000599) (lf 981901277938794580) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341791) (lf 1098960780235292680) (lf 4228341791) (lf 4228341791)) (node (lf 7315742795) (lf 9224065673668950442006) (lf 7315742795) (lf 7315742795)) (node (lf 3440987) (lf 1107993268392067122) (lf 3440987) (lf 3440987))) (node (node (lf 270367) (lf 6346436649659320827928) (lf 270367) (lf 270367)) (node (lf 127556839325892) (lf 639588115719241740) (lf 127556839325892) (lf 127556839325892)) (node (lf 1135043461982863572) (lf 9076897045045469675542) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 819744752043212816)) (node (node (lf 11812593806) (lf 7379517371482252951582) (lf 11812593806) (lf 11812593806)) (node (lf 8043744303020015894674) (lf 1044913185855143950) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 114852675792889672658419804) (lf 115454224154660) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 954852741804097566))) (node (node (node (lf 112710479126669) (lf 900827140072210486) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639129) (lf 891820487016497220) (lf 12416639129) (lf 12416639129)) (node (lf 8389369885) (lf 127550328455188) (lf 8389369885) (lf 8389369885)) (node (lf 3227955) (lf 1098993765584617510) (lf 3227955) (lf 3227955))) (node (node (lf 1253526) (lf 6198790635077291409424) (lf 1253526) (lf 1253526)) (node (lf 17114325167) (lf 108856349065224) (lf 17114325167) (lf 17114325167)) (node (lf 13429788193594314408012) (lf 909809593067290646) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3178857) (lf 1108000964973576242) (lf 3178857) (lf 3178857))) (node (node (lf 22542605918217) (lf 6715389545532692463640) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 76973196214284) (lf 1679437) (lf 1679437)) (node (lf 140204444672183) (lf 945840589646381082) (lf 140204444672183) (lf 140204444672183)) (lf 774708756306296856)) (node (node (lf 16174686383) (lf 7822320299542938452008) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400632852) (lf 945833992576647182) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14093889002893308969022) (lf 107756703334436) (lf 14093889002893308969022) (lf 14093889002893308969022)) (lf 878304193193394216))) (node (node (node (lf 113810124972175) (lf 963872585778118714) (lf 113810124972175) (lf 113810124972175)) (node (lf 94905178124558541550665754) (lf 891790796242665480) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 108856349179924) (lf 1925351) (lf 1925351)) (node (lf 3473729) (lf 129749620244522) (lf 3473729) (lf 3473729))) (node (node (lf 120409073901723) (lf 7379481334988652527632) (lf 120409073901723) (lf 120409073901723)) (node (lf 46734412161093) (lf 135247849373704) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438094895) (lf 1107967979624415254) (lf 69826438094895) (lf 69826438094895)) (node (lf 3277175) (lf 1098986069003452484) (lf 3277175) (lf 3277175))) (node (node (lf 1342130966160048171) (lf 7379508360984463310872) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 129756131000460) (lf 9076707888363561631756) (lf 129756131000460) (lf 129756131000460)) (node (lf 113643749955258445950812216) (lf 891797393312727066) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 963859940656201752)) (node (node (lf 33538661834789) (lf 7379508373079091216430) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104419557713690646) (lf 909805197436993550) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3449251) (lf 1062958370958917668) (lf 3449251) (lf 3449251)) (lf 819749701120606252)))) (node (node (node (node (lf 565261) (lf 927837191689322542) (lf 565261) (lf 565261)) (node (lf 65424767508503) (lf 78073982910478) (lf 65424767508503) (lf 65424767508503)) (node (lf 67626206978131) (lf 1107967979624251412) (lf 67626206978131) (lf 67626206978131)) (node (lf 3293467) (lf 1126035154961088548) (lf 3293467) (lf 3293467))) (node (node (lf 14161240211) (lf 954875284275494988) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 135247849226248) (lf 12685107373) (lf 12685107373)) (node (lf 1621357445551554600) (lf 135247849963540) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3195219) (lf 1126015363751493674) (lf 3195219) (lf 3195219))) (node (node (lf 34636696838159) (lf 6715326495137909162008) (lf 34636696838159) (lf 34636696838159)) (node (lf 8486466157489704943750) (lf 1044942872669356040) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846315731) (lf 9076707893861119770646) (lf 16846315731) (lf 16846315731)) (lf 3473791)) (node (node (lf 26941189349415) (lf 7527172385566955733016) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436448785) (lf 7305604285601620901902) (lf 5436448785) (lf 5436448785)) (node (lf 140204713140411) (lf 9224317877447106904090) (lf 140204713140411) (lf 140204713140411)) (lf 981874339434151964))) (node (node (node (lf 10403029131) (lf 954862087988478004) (lf 10403029131) (lf 10403029131)) (node (lf 3825655861) (lf 8657453092) (lf 3825655861) (lf 3825655861)) (node (lf 138003407855771) (lf 127550328438804) (lf 138003407855771) (lf 138003407855771)) (node (lf 3309863) (lf 1044942872669356070) (lf 3309863) (lf 3309863))) (node (node (lf 100615985504407) (lf 1080981569252753494) (lf 100615985504407) (lf 100615985504407)) (node (lf 8523341879) (lf 84664945688584) (lf 8523341879) (lf 8523341879)) (node (lf 7449960491) (lf 882787994900398102) (lf 7449960491) (lf 7449960491)) (node (lf 3408225) (lf 1044943972181000242) (lf 3408225) (lf 3408225))) (node (node (lf 29140078370853) (lf 6862945483724127797272) (lf 29140078370853) (lf 29140078370853)) (node (lf 50033081294923) (lf 9076437672385918910476) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135043461982617780) (lf 84665751076890) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 918823943845543952)) (node (node (lf 3288719405) (lf 7822194198753371848744) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 78068681326606) (lf 1744981) (lf 1744981)) (node (lf 139105067245805) (lf 134148203528228) (lf 139105067245805) (lf 139105067245805)) (lf 1116982328389730334))) (node (node (node (lf 918820095555379338) (lf 963870386754863158) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16711622837) (lf 675616911396012040) (lf 16711622837) (lf 16711622837)) (node (lf 1794207) (lf 137447141064724) (lf 1794207) (lf 1794207)) (node (lf 3375413) (lf 129749754937382) (lf 3375413) (lf 3375413))) (node (node (lf 32437673631771) (lf 6715299469142098378768) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564861) (lf 129749620129800) (lf 1564861) (lf 1564861)) (node (lf 139104396091627) (lf 82470754369558) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244397) (lf 1126029657402867762) (lf 3244397) (lf 3244397))) (node (node (lf 31338833174537) (lf 6862972505321892069400) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551710789) (lf 76973196230668) (lf 59928551710789) (lf 59928551710789)) (node (lf 140204310192311) (lf 1125984577425555482) (lf 140204310192311) (lf 140204310192311)) (lf 810737553325326360)) (node (node (lf 11879653521) (lf 7896161319033439420456) (lf 11879653521) (lf 11879653521)) (node (lf 14295908548) (lf 1098956382188945422) (lf 14295908548) (lf 14295908548)) (node (lf 17114783935) (lf 127550328553508) (lf 17114783935) (lf 17114783935)) (lf 918841537642201128))) (node (node (node (lf 7600770206283894702214) (lf 1116994973108994106) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 104466222637210) (lf 78072707661832) (lf 104466222637210) (lf 104466222637210)) (node (lf 1990891) (lf 129749620244500) (lf 1990891) (lf 1990891)) (node (lf 3211591) (lf 945863679390810154) (lf 3211591) (lf 3211591))) (node (node (lf 8043618172539944263818) (lf 7379517363785671557136) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 954875284611965122) (lf 127550328487944) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1974385) (lf 909809593067388950) (lf 1974385) (lf 1974385)) (node (lf 3539321) (lf 9076743949046417866822) (lf 3539321) (lf 3539321))) (node (node (lf 26941055131685) (lf 9150395792063801491480) (lf 26941055131685) (lf 26941055131685)) (node (lf 43435743043599) (lf 78067875872782) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905775554745) (lf 84669777723418) (lf 136905775554745) (lf 136905775554745)) (lf 1134996726496591896)) (node (node (lf 64324987412517) (lf 7822320302841473335342) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 9002956941965119864846) (lf 135804116164807) (lf 135804116164807)) (node (lf 3383707) (lf 945866977925742628) (lf 3383707) (lf 3383707)) (lf 918828892922937388))))))
set_option maxRecDepth 524288 in
private def p25230 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11ac07a80eb022215a6153820c8acb159423c85688433088c62e4111827a044449d8953127e178c10282351279044608885e3121e08644d34111827a04440e98fad1f22081411a8fae82230bac0888b40843312a47d083390b1214542f540f588d6119422f8fa5020a00bc0188089027a005400c801301ea08644848953129625242f1844b0a7e04244a386210c4617fc2fa86b30d7e11cc1f5840d0856253c2c685970b1e14cc49f8951053a171210cc0170026005405880f500ce04d47cc8085121a2d02083c13d1f62242c7d78107057e08647c3490d807e01722f8c51b0ac117ae24782350ad503d6235846508be3e940828033005e00c40438089027a005400c8013002e17c448780f5127624244a7894b12920a4c7ea40f5805e3e94058806708d6005c0098019002a02240438031006604142f8890f08ca117c09a813d010a03d47e7890d0bd5243e2f185e7135d243605882348bd725f47cb8287121a0ab42f5820513222634487898f05723ea22f5c911133226044ce899b04960afc2f5497d800e3f12486c97d121a25ec4bf8fd58896041c2068fbe9fa717f43644fcf802e004c00a808500ce02c409a80f508be3f3a2f8c0b108d6119422f813d0be224ec48489531296252414981070bc6112c31086230a7e17fc2fa89470d661afc1f5842b0b1a165c2c7893f12a20a8c7e8c52f0b8917c6033846b08d2119422f8135027a021407a8fcf0002003c2f889a7046a264e2f189928be312a419c85f10b11264e4c18977040a264a7e7c1011f9b00fc5a040f581ea3f2e7e28fc983b23f1e14f82ea9f8b01745a049e58bc6179c4f24f6d9eda183a7e1c5f70df53efe23986230e1e1afa29fc4451f7d0416058802f00ce037408e81050a7e0b8417281351f4a04544834205856608127e0c05b022d3efe20583a908e60f54362c6bf0d571c3c35545fb8bf61b142394fbd8592248415882cf05ae247c49a8fab8bc6081229fc11d005e037408280d51f56241c29f8925854e0452016c313005914fe00b8013003200540448087006200bc01980dd023a041406a8fab1246245c483891d022a0a1c17382ab055e2464499864f124a1a64494852902de14fc622469985fa30da29fc4a90a7d193e22984d5031e0d9c32786c70d313eee11f85491f730b742eb8fb78ce23ed638c87169f671c0c3074fab805e037408280d50162019c09a82d505be11a408a890a9c0738242118e02840b0a2411f81e705ba3eac1024fb192e601b44d54faf92ba01b44c34fad92b601b44bc490b921601b448a4fab8cc21c3c339461d8dea18727d4c24b0bd53e9e1398e6e9f4b02c406b4fa3898e13ba7d0c4a90b15035605880d49f370a4c7cd4f9f85c60b7c7cec19706de30da312c10f04161894331c6fd0cc53e6e0f382b31f173e2c1024105820a005400b8c309f330a947cbc1d905d53e5617e833a9f27131c2444f91932a01b44af4f878c4e0b742fd86789e9f03644a84f4981b2246a759cf870c1d191e373864694633d3c0bc46dd897205e2357c68d0d4119de14d85ea8c0701cc31d86f50c050fae1f584728c231c6433445f1891e0c7a2f7c6030bde18ec0a6431985de0c622ebc5e30bad17ae2f2845705ba043c339870f0c4511562f4850704d70b7437586ed0ced0416082811d005e00c422a822304d511be2f285e909b1115600a8c6084d702ec30885f10c7a053a0bac6f50e09041601881a708de0414135817484531c64357421b8e321a6a0a5c7010db90416018802f023a069c0a58223002a004c5a28f4901c611bc018802f023a069c0a582290436088c0438015002604f4082810f0c4617d43398a3105b9041608280850032005c22a84570bd63acc6ed84c502ee3d3c1a14eb38082017c1b5836d1d653d262378031034e05d67a481748bd712e40bb86410bd61b7426e446f806200bc08e81a7029608a410d8223010e04f400a8013052e11bc08786230bea19cc16e8015146111be08e802f0062069c0a5821b04520a5c00b8013027a021c23782dd0ce617d4326818f09723e3e7ba814c9f1b1b3423a4f8b8cc2198c2fa85f70ce6189416e846f021d052e0a580bb0c7a1b9c30846838d761a0a342c1a702f5192e342817b0be717cc3254f89898a0d147a7817a8c031c0c30045ed8bda054233fc67f1f0f1c0c34f468d8dea1a327c2c2f106d60c127c1c22507da3dca7c0c1eb1ee20eba7bfc6bb0d493df62948f7b88ea0ebc36886a38dce1a8a7bcc33109553dde1378f549eeb11d431c87030d993dce1d881ed1ee31a9435d865a9edf06bc0a84f6d8e0619527b5c159029d3da61128f5588ea3d540f645ed8c7217b432a81ec9ecf08940f64f658da211d27b1c7010c6d3d867ae8f5f9eaa11d27aec1ff03d53d6e794868c9eb308047abc47503d63d563688f538dce19627a3c3571e9500f601e8f469e8b3d141a24f5188ea0df43698f4d06893d3e3248f4d8d761a427a5cf4506853d2632185ed0c7205327a3c02900213c9e0d48f271e3d3c6e25f8f1a9e8b3cc43464f4386223d0679b868a9e7f09bc0f64f3d804e004279dc03d00213ce63668f378e0619fa79ac4751e5605ea799c6f50c893cc62f78f2f8d9e11d278dcf1b1e5b11d4795c6451e531bd43674f2782a23c963218f238e0618e2790c37d06213c7e0d48f1d897e05ea78dc1a902f5) (q (ReplayFast.packedGroup 6 0x39415b85fd0b7519d617b839b06cd19ce09b839300de182e239860b0251199620780b5019d19860ff820318ed18d6020834e807f027c01f462381461144311460d8dde1b1c3064627839e0e94045410f88ae043c2de87130d8e189a2fec715024e14262fe863484d709ac28446238276188a327c09b007f00fc00846178dfa185a326c67505b900ce01982dc8c1304ec069808f0c2e1bf4304462b8e321992087c29b021d182e31286bc8bf317e430546258e3218aa311c0d307ca043a2ffc7030de517de1398f548beb0eb47b881e88bd73ce423a45798272189229fc6cb08e90fae23a8f5b06810f96311870f0c290c7e2fc86ea84171bb4344420585fa0f920c7c0470021047e0e783a50a110426387870c820b17f430d40ff8086040a07ecf7502a103d611185ec81e3100401840ef805600c206ac09f00860042044c4a50b15021e0ec8166810b0b742bc80339f8619d2018c2ef063d00be7df810e805b00cc0178031010e04f40338015002e03d407e80851f4a022448b8941023e01ac4a287550ea602c422d846708c2252c4a98949017224f412c8253129e24ec2a18909127e00b407780d48113019c488808881df03c4077801081ab0b9408a408984aa3e940888109124e022403480b908c225a2044cfa50222249c12a810904c61184233892b126a15244b2408581fa03d40828033005e00c40438089027a021400a80190026005c07f80d5122e01a40358939128a2504102818f128e116c230894b0a7e2522102c5e7129e17a44a681d71229063e4a080b108c2252405c893d059e063c17581d118421a6408c803f00c1063e4a0828705560abc49b8f4f0c9e1a644a140ff81fa03d4019802f010e04f40338015002e035407f892300d201ac4b089a1031e0a9c0e982eb059e260c05c84611349063e2f583ea81ff03f42b480fe82df11cc36283d881ff005c0098019002a0224043802f01ea03f406a813d00ce246408f806b01fe074c2ff816f031e11842fb820b131226b42f38205132e0a8416482ea841702e44c6820b05d60b5c16489911302150c484845b1315082e12585e7050e0abc16e898f0ce614942fa8661041505be0e985f7130e19340b789a90bce08144ca82a105d5193616b82c913563eac4ca45ff92f211844bd80b912ea17de16783ea831f074c0b740ff80d202c407f895b00d2047c09e891f12de11844b480b90212103412585e708b6119c4b589730a8624244af892f03b207844aa896d05220b7433886730cea17fc2fa85f70e2e193437d85d7031e14042bc49098496179c484491f80d2047c09e84a91f4211842c4852112d2150405c845b021225ac2ab89730bc614fc4b3852f124225c248cc017003200540448087005e03d407e80d5027a019c48e89191f7a0faa48cc0b1027a03fc7a4891d08c224ac48f8929123224c2494c4a91f42162429085410aae116c49a892d0bc60b0c29f89290a5e24cc490c2950892163c2e985b90e2e1c64385491f88c224ac48f89211262151c4b2c46712fd2486254816c9233092c2f3845b08ce24b449a854305862464497892112130a242cb8908925f0a8448dc2c705d52466161824b0bce07640f08919125e0a442798fb8922b128c28840fd81fa041400a80190026005c6108b41010a00fc486805f05d20b947ce411180da01ac48d40fd822203d408280b1005e00c40428067002a004c00b80d9122e01a403589391682005c00a80b101b2251461089150592116c07e4915921a06e60e881b88223044448a890785be083207fc993124d03f607f800701f90c0e17e837282230c0c06a80f5005e021c09e80150026005c4b280071332245416482cf01fe241c035845b022124564cc801700260054042896512fa019c4cd4111922a25e44ca8111130d241e483891f1242044448e499b83b206e24ccc0170026005404280d5060625944be800701ea02c40178993124e26744d78999133526be0428965000e017c05880f50606035400b8013003200544be802f1326249c7cf899d83b23f1c4cdc45b01fd264e036806b1e9125964c9896493330b1c5a2810904462d0a4b2c30301ea005400980171f9a02147e580f88bd70b5c16482cf0bd5249e493806912c9254623a8f2b02ed243e28084fa87d7074c0dc4303820a005400b8c208213247c034895c820f0bb418140f5820a02c4019802f0062021c044813d00ce005400c8013002e3e9407a823d05c204d422f846508d211ac08380eb021225044a9894b129224fc2f182b90b2e0fac12c8253129e24ec2a182891213174c2b2cfb705b90fae4a985e3129214fc4a38597057224f42a482050ba624ec38b825f0bfe253c2b28c8d0d7a103417e8473088e250a084c2e905c2019c12d825504c6243c0d9813d1f5a3ebc1028f90820f11ac232845f05ca04f4083890912a6252c4a485e3089614fc08489470c42188c2ff85f50d661afc23983eb081a10ac4a7858d0b1e3f444a8410780ce0b84235846905d208f412d825504c6243c0d9810692230ba4485c2e10365041e09e8fb112163eb47d78293057e041c7c540f59f4a00bc01880f505aa244407a899385c6059a4bfc565188d244649c806d08d225120b7c4a902dd17ae4c989a686270bbc1898010822308fc7cd40f59f4a02c4019802f0062021c03380150026005c09a846508d2) (ReplayFast.packedGroup 6 0x61c7978f3302ee19ec23a8f4d0d8619cc377c34109ea136a339c4751efe2462250c18705da0fb41f483f1132611e423e84751e5e187c7a68f330cf605dc25086ef1c9233540dd8bc30d7a19cc71746ef830e3cbc79981790cf63e3433c86ef0d8512860c384a08ddf12340c383e90b1a0d5c1b0835b002e11bc5788a190a02197c37784d902120c8414785b90ade126a4c9c3ed0d6a263e1f883e7030e00c4361837908ea3cbc7a68f33068a05e40bb841b084609a40d6898f132604ac00b8aa69327005c55f498f802e29ba4c6c02900562e221c3c41d070e0542379c02b0de5086e1f683e907e2086c014802b1721262e0d38987845a05424c0c3ed07e236cc0158cb892ff089432c497d9486290449c497388ea3d341a2842312e525e631982dc92e73e343008f2300e6054415e8225045a09dc09289718c6619aa322c1a702a1057e1b0835b070e05440a781a502be0e821c3c22b043a0e8210dcbeb14aa3434322821b070e0d1420d8423025636124b7c01714e925b6198831c92d70efc3604969867e0ec21f5c35f07d51c36134812a85ff3d347bf834106ae1c3417f496792ce2b3c00c8db092cf00944b2c01715d5257e0ff81e892b708dc12b80c492ab0c841df8106929f153c24c814e8943128420d83429297069c0bb492f864a0c3a250c17909ba09a4250492786ae0efc182491986ae1c34182452b8ade14aa360c6c108e91c661bf8f4306811c3e33f83ac8e1b0efc1d6427d84f609f2381c1e901520eb2380c20103d109f613e82ea8dfb0abc08c46f98df204242dc46f59886005457046f3954a006465f46f19bae008c61a46ed87920f3461b46df9be20f2c62246d99bd2008c61c46d787ce1b4e1bc80308d9f108c18d831d06f20f9c1a286af0d651b3621186b30d5e18da365c2ad0b911b261e682010be9186e30d80d28ce7354c527842304de0d0c1a280e902f60d8416086728d8f1c34095819d04d205ea361c6a51b791b067bf83ac8d7f3d041a046bd8086246235dc34106421ae61ab8300815f02bc05381e91eda02f2327c2ef0c9d1a4e211826f068a07b432e86928d6b008462846b388460ec2327c02b0c9d1ac61bf83108d4b008462c4139857e3eea017c139005d043e09c810e8af30a4c2bc4623882a188a088c111124d19de09c86768cfb011c49746658276199233ac44d0ce915ee2f3857a8aeb179c2ba410d82720432085c1390215174e2f185d28bab178c2ea45d18bc617422bbc5e70aed023e09e808e811704f404540d38276034a067c13b019d034609d80d08b7317942dc45bd8bca16f22dbc5e50b6d14162f485048c5319f4314466f8d8e1ae2319c6c70c651976337865c8c3f1aec30f469d8dda1a7234bc6ed0d2d194637686508d371bf435846678dfa199a34ac70f0d691a4638786948d0f1c64359467b8dea1b7a33cc7030db119c638086f08cdb1c0436b44758da611d2239c6c308e519a636084728cbf1afc23946458d7a11ca16ec67905b918e61768f3a824704dc0914125826e0492093c137024d048609b8120811b04f40464129826e04a231ac2f10c69189e09e8626823f17a408f40f1805603c2180c2ed06010d461788350860b0bb418243b985e60ee21dbc2f3076d0ed617983b48c6f13141a142ff85da0bfa18ec2ef06390c6e177831a87770bcc1dd43bd85e60ef21a6c2f106990d561788354869f0bc41a7435385e20d4a307c2ab1f8112862d885ac87430b742398fd30cf5082610483a11bb6008463c43a1926a3802104c60f041237840108c7e841308246ee802118f5082610483a1030e25421d0ca3d147e11d436986cf0d761bd434886a50c8a05dc0bd8181031203f4115821d05ba19c433d87190cfa19a4364827708460ec41d7834307d211341ad8472841306940d38de3030e11d436686d30d9e1b2c38186bb0dea1c0431c86d90de61a4435286450c6e05e44a5821d0292051c0128021002e31f414483a10762108c13b866d0cd219f438c87230cbe08242b7849d0a9617a42ea43a187da0fa42a384a1093a0e8419786870e321a6c334838704ee2536211834492973dac0a78157161d24fe190830c927319c416e4935844a050a499c2dd0cfa19ea32cc1ed02f6191e32386588c1f08940a1860f1c091b9e01480308c1f11d436687030c7208947b4860f02e20542307cf6904de09a411284750d9e1bd432286d30d761a9434886cd0e06183c0a18177033a069c5dd8d4b0dce106c0958cc907e202f41d680a718851b9e1d8834507e20de43868cc88da333046a1812b813604ac07f414388ea1b3436887030dce18e432c814f028607a2386c0430e191b8e23a8f290dc506ee0d781ad1c4906de0db82e303751c5e25d871692633d041a246058d761812497c43d06a91bde37386f68e0f1b9c383492d9e5a1a12495c18702f124a625e8f50924712cc7b24921862213ec340891f8dea1b8a382c59b1e621c1227ec4bb0b9a1bd437184fc9233026c79e49179eea053a48ac47d002124261118f548e2f173427e470d804e04ac04146e18e061b8236ac6d508e91bee13a8f348ddf11ec180461b8bc6184c30d87190cfa1c5c35986c90baa10b41bd84728dd7076c04a46c583c6025a34cc2af0b8d141e2f485068d1314d42e2447188e202d433281250bfb189430945bb8892179409b828f0b26))) (q (ReplayFast.packedGroup 6 0x1a0c797868d0a9e186c2fd835f0b520d146f4449f8682134c27d446f849e3d947a98f8d1e463cbc48f868d1e66153c30d85fb08de05dc0bd818b04d219ec1a0863706fa0e0420d8bb316a636cc302809f013a16ac24f46058c72120c302467b89a613ec1be8db302a208946ec446f849e11d43418f2f0d1a153c30d85fb035236cc23783448b53027c04e85a88ce7089465e454f8cf63e34791861b0bf619cc2a7809f013a261c24f454f8a9e186a339c61b0bf619ca33dc24f0c3617ec0d4867388de153a26bcf2f08ea1a3426b461b8bf6029c6db85fb014e093c0d48f8d1e4618460a882251bb9181628f821b0c03118c2d7434586fa0d1420d821b07ce3c822fdc24f1e5e061c799817703520cba2e7cf2f0d1a0df423a84d78d06135a2d5cd431bb2089c79f45a99a8232fc1f58dd68ae710c410d45718ae2006400a8c368ae32b540118a888a9f10c41fc821a8a9716b422e85a68a0716bc2d282a30b9113e612c858689b30dfc26b423b90be08e611d82e10471135e35d830c894309bc7b3449f994a32f41128f7688df027c04e846f1a7511ce1138f5488df32e46d783eb844e3dda127c24f0de90fa61ed8106870f2b8c00a8c4486c32b3c00a8c3086b70894555432f802e0084545424f802e093a17fc2630b0d093e0108a9a84570084534414b829614fa10fc3db0609086e28f83bc84170064536420983162d420ddcc39002a2b5a0c4c3450d5e0eba0c0c501093d0596357834482b71814324414f844e257a053c15b014e053c0b2858d041206a41ad81bb0d9a3e3423a8f2f0dc217fc7a68f330cf60d0c1a0817702f6106c0c0818904d20cbc2f484f10aa20894115821d04ee18444be8939004628b20ddc3f107ce06a423a8f2f070e3d3479986f306860d040bd841b08460de41c0826900621234105415b829e029c0b2820903760d7c5208a4303520fa40ad8ad4841337bc0118c4282cb053c053858d030e3e3423a8f2f0bfe3d34799867b02ee05e423781a9034a067c13481650686137420d84230b620a3c12785cb04121544112821d04ee18440128a59127108260a784751e9a05941a08f2f0cf6061c26d8397068610741bc8f3302f209a40bb81a9034e11bc05383a707ce0fb4012821b1dd60824246803082cb061c0a78f2f1e6605dc0d48017014e0d7c590414f814e16340a78dbd147228ec6d8835f07d63e3423a8f2f06f617fc7a68f7f1e6619ec1b08343197210741f883ad07820f2433485fb1f861c4c0b2850109e215442a5821f0af5059626d84d7031216e20a7c0a7030e053c23a8f2f1e9a3ccc33d81770dde0d7c4b2415f85120e820a7c0251c81029e0b282ff014e053c0af81bb070f06a47c684751e463d341a0837d130e0e1a0afc14f03520fb41f8815f070f11d47978f4d1e660d041a1817b0702106c21182690da22eca1adc5011f1a11d479786e11e9a3ccc33d84f9068605ec26b85cb083609a42d8824e82bf0fb45238a4507d206a456b815b9f1a3cbc7c78f231e66056c0bb818902bd053e0a781a91f1a11d479786e10bfe3d347bf8f330cf61acc0bd826903760d041a183790702106c197850109e21544116898d04161234198831a865f135c27c85b10b96093e2d5847f0b51082e6a48cc502562eda0ddc1a91e5e3ccc0bb84751efe3e3437084d312d213ea0a7c58d07e20f9c0d48f8d08ea3cbc79186e11e9a3ccc0bb817b030206240a7848d066211cc18c898d06f225ca0a7c3e9029e17a4280850309a629241c38342829f13e42a48150814f0bfc2c681bb1bf20fb423a8f7f07620fb47c68f3706220dfc5dd84751efe1acc6a58379061e3cbc79985ff1e463ecc525841b083a1b1c664822d017a05442a8854f029e0eb420a80a700760694127861a83770bfc1d38f8d1e4606ec014802b1776262c66441bb88ea3d3410581ba85ff0e9c2c681871f1a11d47978f370bfe3dfc799867b02ee05e40d481a5033e0bfc00b832f04121acc2488b27061e0c4419083950d72136c26e8507051e1ba47da86110baa09dc1128550865f061c00b82ff1e5e3ccc0bb81a907da2c9a17fc1871e5e3ccc0bb81a9034e0bfc014801714fd0bfe23a8f4d074e0824105c48d06620c6c1bc86b9068108260c38f2f1e6605dc0d481bb899a0cf42c6820882cb05940dd8dbd1302082c6d985eb1e41082e014802b175632e45678381035a3e34300802d00e106ee0c3820b1f1a3cbc79b8f3302ee06ec35a86c283770fb41f88e49037633540138bc2841700a43528f2f002e3ccc53781ad02ed05962508dbd02ca36cc1f6837d1f1a11d479b8f4d0d760c2a0b2c4a11b7a136418382f508ea05946dc848d05fd05966de84751e9a3dfc797867b1e663e343708679147628e4280835b0ae20cbc105818103120d041a1837b083a05922b8c571093610441d644d9860e28ec51c82f507ce0fa41f88cb908e636e47c684751e5e19e43708f4d1e6619ec105836088e712344b6420b8a020cbc1ad81810312082a1b0c34106860de41c0841b08462eac3638d3a84170d84105435b8356173c27c432f8a0205e40bb84d909b60ad40d18453051e082e1ad8165874211cc2b9820b093612740b2832e894312847c68f370d8619cc35acf210d6919ce1f686b48943128423b898f0ce50c2e1be830a8943128433942ff86620c6c1bc82fe8ce7) (q (ReplayFast.packedGroup 6 0x2d02389c3cb1ec519be3378712820b041438a4c6f83fe07f46374f63879231ba0a3cf63028d3eb6074861f0cb52e7e1008b9e81eb069c07a4fab88820d527d4c25304193e860128fa09f4b07f46354fa1804231d2490c1ad070624827bec41b1ef93a1e7438d8d04de3ae27cfcf7107613e76606809b18413e6e1928adc9a97332404d8d4a9f33377c0b08dae896b12d425984bb1c2912d670984b51c353e5e13984b51ec11c2632e8708952b008400b8a949f2300546064f8b80422a5a7c3c01515b53dce00b80251ee53dde0ea82ea9ee700845484bb187de0c424b7c01715091b061e686c0861f0fbc187420b841625bc5d84f6d822a01727b5c40106393d7e0ee81e300c13d267a48bfb09862f527adc09700b93d5e14e820e8cf304dc33c4f51854204527a7c26f1ec128265048bf7097e2f525cfc26f03d5282625e84c517b926d62308354936728244d980b512e925ee5d08ba506fa2e7a48ec91d136a02cc4bd4b8f971e2e341378b86923b02e405b891c9d6712cc23a419383aa025a0c8c19303220baa5ffc42304de3e025ebc423068502f675980bc970b06a45eb4b8197022e145ff4b8187922e027a5c33f1ef53d2626084c517c13d0e21084c11ef53d0613884c31ec13cfe10a856a9e7b11641aa4b8187a62e02105c02504153cbe0eb81b2970b0f241e58b848cf3178c33c46ed82761bb2185c4bd06151b8e25986e28273178c09c40d3882a034a135c13d04d5021609d8084976704f45d9418189660602349c4c50d25185612086148d7f010435f435d827a0d7224fc4b7093d043e14d810e8a0b073c2824f2d83863cb2646c3691919290e1248a429d7f14c4797419b89163afa0b6c457033505ae0b682e902d52d1620c8b44933702744cd4cc580823312520c2571481291e2658a46868313141a0408984c602226f8c2ab1be13cee132858a9e73099406c470f86be0fb43874f3185c60ba411a4505874a022c30685049e5f0aa42e24f2d89ea141a355c2e905ce083230ac2c3081e02dc2a4814907b30344118862b0c25034e05180d307b21aac30a426b839e0e941354951897e2542795c51d07fe0ef2282c1cf0a093ca62e6855086db1324020836d06a53c8634386209dd711242c9842c976709345d94ebf8afa12b275dc4211e950216128841901091be637c857a976700d40e58bb301a5265e024808e8cd319a44bcc69b07e91bb6059824312f204a2363c1a90d8d1afe1b58c77132d0c2e1be8107060a0c841ab86bf06151b7e37686de9d6306b425f84fa9c4b00740128366949b294c0ff8a4c9be3016c08c4db383b60262495c4b912550a96152820c9b0b146c26385ae9aa7131c28b85bf0b5935460cc87fe9a9312fc23a467d85e2027c33e843d08fe0ef2662c36b069d140e26585028a7f12cc29f4c8d92d231de22d835298a30adc13c8971024d2fae2468331095d24fe49f830089b712cc26d4be587e23dca364c3ef04461b22518c3ef04463dca31bc637098a28c25f1c10b024a18943104bb38c2e19325c8c2c5024d066e14d85b883330664173819a8da312f43684b7f839e0e942834b5180d20b04094435d873e1134334435986b20d743344b4584a215da5a1c425075d1a261548688964f0fbc1d64a7594ea2c9c1c083831d752c9e766837f1d852c862928d089623171c29e4a7597ce2f8c1be8be4831310840c44a69857e0e8252ccebf064e3ac2527c45b08c20ef210dc43b0435292e15080f30229292652485110722078c234807c9493075c28846db8d061b6a4bfc4c312fd291e21d835289f3157427c4a4584c63e82521c0a1081e033a520c0bf01b125a61b48968945b0ab427385c69433099406d43e587ca033a509c47d09590a161b78300850709c413a8c2684270a0c16f82848423084c1728210942309c47ab49af87160d524d6c3cd1ef526ae16285d48cf30b141d041819f1a19e40c049a99f6a1752053c4b7014d26564ca8a10934305840a6490f84ea05ea371c6e3121d26761388f34933710041de415b9eea3dba039c17b02b601ca4ccc0410021265e020836b06a1265626984d11425264e01b860889bb0fb4360414b829613724c7c68106192636387831093171fac3f884f30f91260641684f1104d047e08f860d0c4d25fe1388f548a9b153437b8f6492fb3d7c0f4497385ea00942b84951835225424b6c4c900820db41a846c3897e1b0a4b4c4c906a1259612c858892bf075c28744db8a02052c26d449f870206b424f49198a3e10fc04f83ba8de70c84257449f9e5e3ccc346891f093d1bbe16786e984ae08da36cc02318ed1b461be83408d9b008c60746c784de25fa361c1a91f1d127e24f81768d771ad475a46b9859609fa35ac02319011a966408015162119ee21f809f0435186e1168b8e8c23089c0f6403f85e600fa06ac2f301a9181657480191c5917ee11281e88b570f2462d45a983ba143a26ccf2f08ea1a3434184d88acb1bdc31e454f9aa2008c611446f9782008c5bf435f87da0c3a1a2c5650ba9093e53f80151705029e1af80010bf6093c0538f2f08ea3e34799868d123e1a0c791846f068a16a40bb849f0702153c5d980271b66261c660454f8a9e261c4c645a9835206b46d9854f80522eaa237cdb7035218421afc46f049e3cbc346854f0bf60d7c1a0837d0db10d7e127846f08ea) (ReplayFast.packedGroup 6 0x41160068003001204bc07d808301f210e4164904385460a02820c88309ee205a701c00d00121c1c5eb81009aa3380c6a846df8dbe37ac70383d3187935466f38fc51a9930be0108c2e86c713340c683631aa13e96213827510f13a0e73d820318c139fe7d28e768d5b1ab473f83cd18c51c4e3898e82985730ac0fe8d809db7192430f80e699370a7c0ca4c7d98fa07f41018eda98fb326c0ff8c7ca07f09840b3503d855a138c0ee8196994732140ff8ca297af00340048bd6a07707440da50399f6220927ffcfff1d3d35a66b384211ad140de0068009053a2f5a5b8d03516e209bc5a6503584ea09c45a546f982b21be24cac9951ad140ce3cc82f70f293fce6a280250e0d320e026804f0ffd1d761c9875c98b7307462d822319053dde55c801719953dae5788b2f044a2c3a046c1cf0119180e08e86029cb7031472d80c89e4b00ac7b54efd81f60a841404efb8976056a381c6550d3e1c0a779c2af02292c4e5898ad315c608045444b139de62c4c1018a8e9de707fc0fe8a9c965b2cb456e81ff161d3bc622d83bc9b3f0f6c80e49f585e6147c7c949959b3e09c46bd4887932a27d2442c885110e1222776c1dd0a213a462f182bf0c9936ce02c8db282ef247c7998383035a12fc758817709fe3fca72dc25701b5395e10888329ca3147c1da44b389663a42726c73702921cca721c1a70fe5283605089a29373178c1d0494d897a25320a5c1870295191632286848bdf0da418040718bde01c24dbc9b9141a02d44db49b9816e02cc4dc463786ae18da322cf250c89239e01d88e69c7b0c141994bc3978a2f2c1be8bc29c0709d46ffc2711a7d364617089069b1f097406c4d8d86020f7a6c4cd891b1e3bf477d4d899b123c042138d909b13108c2108d94831f0bc40c7475d867e111c32f869508591d666c3875900221d5c0b8875a8eb31d640b8875c9b0f1d9c3b480109aaf0b3c7bb4d5583b60652337c66f0b711ec63d787b100211bae02a86ea822f015c08b49b3827e1c1a4a7c2c1024d246e129891a8bff17fc7918f3707da08944a7835e8b371c5c2e6859a923b24744d94d4797462fd42138c009a8b35146a38423084a3bc26a3cef3084e3bb26a2cd8d1b1210846c347078e0e35346a384211a891c1e7018427084a37fa372ce671ab2109c72745a98b52396c6ab84271c9916a62d48425084235522d4ce511abd166e2cd87070dc9139627285a88b5716ac71e8e43079a313a2d5ce570b56315272bc3d30796395a818c289205f091c49c502d83c60252815c5190002407680e83b8a05314641dd5027859e075c17550258a320f6c1dc502388f211dc452c9b50779228e4528d5109a2228a810c4b1095607840b3501f88ce0d527d4c5390ace0a9c7d44bd784260a0416580fa8d670a7410646af8d661abc5eb501d88b20eea80dc45d0779406623e825b04be12c280bc835107a0c2442150159b5a0084625501381f2117c080501186d60c02711ce81035e388a72ac1a7035a3952356c3c90d593eee0d381af1cf12b361388acc8bfb17f409346ed857a1bb2069c45101a509ae2f4826a9d233eec748410f8bca043a7ddc4b71f753eb60148fac921f130c4874f2d872e3cb2646c4c919193eae0238faa9dbb011c76e46f385e200a402286f281fb06a425f80fca01f0974107500d886e0d5201ec2ef007924562df85a48de72454379500b88463c42592c01916493f36230856a8de701141c580291f991b9e1c586e689f713ec3794fa38b7e3e8a379cf371e460c34379814c9f7309bc78d4fab89963ee276ec4cb1f552dbe7688edd12da2dba6a1cd430136330205dc137027602ea804c4b1200f0784287500580463212801c02318c140060118c6c9e4f04cc03f45999ea61c1c0f58f270b312f961138be49fff108c74b4efd884a3bf27fec0251bb53fee0ef80969ff3008c6084ff7897e130c69a47098e12166a369c6d30e2d1bce0a986f29feb083412f85369fb312fc7ec44fb89fe13ea7f9c17d09d93c2e1378f0a9ee316fc29e46c7897e1b1a785c2251f5d3a467858e909ecf09cc5a18f711ecd398673084bb1cbd3fc674b84bb1d253a961398ea49fdf098406c4fed835a05ea7f4c2231fd13fae27b859a9fd309c47a74fe7884209c47c44fe583523e22728c4231ca134767f284c1097634727f2cd21097a34d27f1c4bf098a34726aec2271ab93f8611182271cb13f7e13986109f9b3f340184fdd88ce15827edc537055208327eccf8d1e4606a44c34fd784e22b9a7eac4cb06a93f4e666809b1a993f4625485889f9f175c09485098a121c8a7e6c38b1e793f2e2be85608687109c1a14fc784e2357a6aeccb504463572793c5b11e4d3f1613782731ba93c9e0f7853c8ce309bc1118f268ca708046fd452b8ca619c42954f0b897e3c2a7e0c11d04de06b425f80729f7f08044be46ad87a6319a259c4b7096518a631486ac9f5b100c1c7803083db3eb40f64fbd85c6065a7ddc4bd098a3a8a7dcc44106a535267bf8d489e3f09bc78f44b3897212ca7dbc38906a93ec616781b29eeb3dd47b7c2231edd3ebe0d385ec9ec709cc7454f4f835217b26a0c2590b1524c61bf89310d6132966a0809f013a32926a0cd470136330a65fccbf01363502593c4c51e9d12ce2598e92861f1a0c187401f804a007a33fc30f0cfe2c9a00fc01f0046)))) (q (q (ReplayFast.packedGroup 6 0xa5c68680a10c46208c40f8819104a0c246c4462393da188c54b81491bfa41846094dfd8446089460f4a978fa200ec42a4623950e188c5478a9f152e3d9c5504d0d905e1f3441a881300763bfa660c00305c20ba404b800920a515e622b80a112de15e25d8c003001241524dbc487001a0024241875f0ea61d5c09f889d08ca118c22c835501f61de413f85af1c0522763b88763001a000c23e8031018e1ddc19c876b061237f466082271bb10a362bf85830a42121c006800308fa098c12f825904ca08f417282e120b60c0418d8d8d0a7a0a3423280c7113a1d8c3af876b0ede1dcc3bb877105ee0c245d88d0d04463aaa44ec47d00060c6c180800d018e227468a89b71069345668a906100762a4c0108ad6913b11f4001831b0602405c4db889d164a046402a8c87150a417c830c7d1016e1f9a82fc03b027e411c0118ad4950b200c1848806936f21543ec888d111202dc6c980a9150a411a146c47d00060c6c180800d01861024146811900aa20e45f189b7202e321c3ec888920671fec054813f208d321e81983090fc2321c40150338fce201c643c03b027e2a924dbc40917c634544db4be3a0be217c05987b89073003400180c308fa0c6c18087630ed61dbc3b987770ee21d4417b830901723432146c47d00060c6c00680c3081220e45f1828d0b420a025f1c47d00060c6c00680c308120c0464389b71a2a247482f903317c5417e05a80b70f5934566868d15065a2aba4dbc409136e1f644468d931982055c5574c8788fa000c18d84090602405c5928799113a411c4db87d9111a364c542c157150920e600680030186002407d827f051a20e480b8799164a227442a886d136e229e0f38c12913b40cc18487e1113a321c45350338fce22d44508c8780760bdc0694b258f261e7418487968f3302a40508798907311f4001831b0602120c0048351190e40cc41e8b25107140ce0508be2990f25cc6434be386021e4c81987992096321a146c00d000600243b1875f0ede1dcc3bb87511b0e1d3c226904b057a02e414680df17c5416e2c18003001211f417482e1012e0ce4018905588ca414e0da8082a0a3211c3d585bb1065112e434884f0efe231c3e088810f42112c15e80b3051a037c0508be29e2701240ca81190eae014c3a74f0580f224424f6d0150b5220240b8887893671f444f689b310c13bfe0a485a911921de430a88bc9dc70ba46cec2e10369364e66a8ce307da3362627c3331a260f7a5f4c75302921d6a5d8cdb1189e07f471649ed8fee01543c749db8f121e343c2879f027e380a14bc28d052e0a4c4f646e993be11344ed426d84da09bc1388509824a14242e946938bd2073449c40e98a4e092c2bb4073801a000c074846908c201cc34980c91eed1a4e074845b08ce11a423080730dd2121c00683bd06f231c40018009042a08e45d880c50352095c78982370d260b1c0818da69763121c00680030012120c11c80c50dde095c11b82c7102e040c2d7826f04e236aa374c00d0006414c68580c90cb30314325c2c70dd101ce074846108d2119c22d837918e2414405882390c96415482d8be920a609a40db8073104602e440a464b890e0034074846108b60ef4234846706f231c482886591b26414c76b8ee304d22ec40d4864a9b27196407480b10472121c006846108b60ef4234846718e2088c82d885f03520fbc789465981d20e3c234846708b631c47638f050352416a074c487001a000c23e8bf31b3a00c482e865908be04cc09783bd047203a4111885f10b6218482f8d9308463bfa82fc3ef06fa3c4a074cbf30cb204cc6ce80e88cb3000c6ce8bf30012020c3778f771b3a000c0048bf301061bbc11c819d00fe075482e806718e2414411187ad0cb20adc1378271024e18cc39085d310d60b5c0da505d9bca005c58a505783523b8a0a6c14d02ae2c526cecbf30006002422c846508c601fc04181d5033a367482d905720a7121c0068009090616bc0819052a0b702c411c8c7120a2121c00680090906088c43087ad10d61964134859701ca16bc0818daa9b3b000c0048bf308ca020c03f81d508c6116424384831b3a16bc82bc2c903693676232845918e200340048efd020636748298d391b560ff41378f15084621e277ec00d0012084c1648efc9b3b119422c8c71001a00240818fa520a632d413883fd10f210846ce4bf3836e2fca829cc711dce3e946c14bf3a0ae414c638905d17e62fa460484050352416a82ed05720a631c40d3881f07023c14771840520b73ddc11c90598446205282bd05318e2000c23e803117e6069c0db881f07023c12829c1b720a5187e30f8ccaa0a731c48299055834e06a46045053903e0dfc1be8c089b2314242eb46ab8d5636440da4e8590be0c2442a4b039d0a00645815051898a31c66e9802118e11bbe0068003018a1bbc064504f890e003480e4d13890e0034001847d07f23bc4018461f804a344a074c11b19ee13146858487001a117c09783bd196a34a4211826f01d2187c23a504d806e00d441a87cd1dd312a40b544a7894e05aa592c847067e2c94774504b815a02a43a74fdb890e084412e8fdaa0930034001800910f203843d85047986230dc5448c3f065a05843ec4337866e124c8248ad515ae0c948235049892605846d8832d208f225424a889289271fac3f684930fb1) (q (ReplayFast.packedGroup 6 0x65c81e84cd0b7e1dec1408d8703ce0acc144866f04d6058c7cc43a78e4a072c09e823d05ca0ba43bf85e5052a114c1b38757032e065426680490b7a1c4438a85f91266022c15d806712221d6a1b3c3570012120c0be813f00a2135403084ef16a9057e146857f0b061484131825f04b208f417282e9074e0fa43e887cd0fc21cb41cc815f032a1f1414881c709ba1f7402885ff0a5e1fbc1b384d516ba2db41128b7a8bff1f343f18119082a02a42268785143a00ba26ec00308fa0cec19c82fd00621f8c22c846508c610543f487a50fe2111433c415f84c60fa43f0828d0e5a0e6412f87cd04b21f441d38583000611f417282e905c2057c3ee833b06720dbc0188513032e2ec423287eb0f8a24443d285e903920a442ff87c882bf0124131872d04be1f3412c87d10276160c2908009047a0b9417482e106ae01840cb83670a5e16fc81e87e305021fac20a844d0faa17a40e7815e86cf13341b387ee87d30fa41d3828d0b061484004825f04b208f417282e905c200d439b87350e82137402488910e7e01841c98197099a1d0c297874b06cf0a5422985bd06761c4417a869706cd1d0e39a813b090e14f43a185bf207a105422682810e921ce42f481cd02bf0acc0af48918e821cdc001847d05ca0ba4170833b06720dbc0188513032e2ec423287490e62244439585e9039a0a4439985ff80de1bb226ec735090e0654398813f1f32079c39c827f05023b7426e873f06063dc41ba44dd8e620d5c7d185130e92134c70581611b750fa61d3828d07d1112e430884703ce21e21f4c57f0b06098c12f8259047a0b9417083e90a5e112c3e887cd0fc6115c0548a8e889719bc26e8457089621740548a9902b22a2226ec66f105e1cd441e8891107e0e640e58af71516105411380a301a21e3430c81190bf2265a1f4c4870a7a0fa41ed8c4e87d30efc004848307be0bf41a883e90fa21f343f087dd08ae2bec5868b0b098a3d2a22bc44b044a2464572444b959e07f454543e9890600241ef82fd06a20ce43378487001a000c004848308fa00c422c846508c610142d282810206115c14b885301661eba1d3c28d0afe160c001847d04c6097c12c831b074e041c1f483bf0a5e137442a87d90b76112c7b585ff0e07056456944dd89ba00ec01b872c89bb11f4001831b090e120c22585ff1bbe2bec58a8b09161a26dc1f684dd0fce130c23184590b4a2c5a2ffc8910bfe24640fe87d102b22a622ffca8915ae2b9456e8adb044a0fb42ff8702912320bc3e68f6b044a0564572444b88fa000c18d8487090640545748af715da2b3c5458aef03fa137480b84c308c611642d28af8874f11f4001831b051a15fc2c1826304be09641d3844b11221f4439680370f263dac55181fd12322a2a551cb07064a2c2248cc1fd044a2a7a225c82f0f9a16ec2258793114e2cbc57848a782b22bac1928aec912316ec225879303fa2a643cfc15915151e4e56b8f9b15a90e9e2c1826304be096442a87d9106a16ec1d3886d03ce19be4db8ad2874f097c41a82630fb2160c17282e905c209fc14083a70a5e16fc444819720650e9e2c680dd106a1484243853d112e0f7c14a83a7087e2244224866f0855115e77f878308ae0564564478384e609bc58245bb806a00ec39d429795762ac45548fa515450a362c18487001a000c004848308fa098c12f825904ca0b94170828d19820c6c1f482970ed61d8c3af8753209e14bc22581e71b0e09fc140867b08663d9a225cddf14b226da14bc583051a098c12f825904ca08f417282e905c20a5c0cb819500aa012402c89190502112c297904e8af3105420b88888897133466083e908fa000c18d8521001a120c27486c500ce112c22c845f018e2f8c2dd8579106a405c68a45798af2028443488a7110116ee23e800306361e4c5928d148897121c00683bd08ca112c82885bb0142043a2ddc7910f3e16ec3c14919890616fc28884e8852f0a342c18cc107d211f4001831b0afe121c241826304be096417282e11a1a0a5c13f867b087e24642978f6788c6169214bc2e105ca096412f82630b0615fc1468cc108fa000c18d83e91a1a121c2418297087e246429785ac9a1b0a04686882f0f9a20cc41a803b08ae26dc77f8159165f08945974effa02a09c457c4d0d9a1a1f443ec87d503ce2c3e52c8b0716120c945874a5994b20cac1968eaa9bbf2b4c6ec832b1bbd343668687f910a621b409f803b15a636ce5728225159d34366868a970076079c3fd813f1f31343622b813f0fee079c4dbcae902b22c3a22bcad11fae2b4a14bc583051a3304131825f04b20b9408a82970f261e343c2878f0f221e2401d81e7027e2b4a14bc13b0b060a34660826304be0964132823d052e26dc05080a3105e1f3441e8833106a1fd441f81c50566105c1ca852f109e179422b83a09983344c19c49b787d2411c4db87cd106620d401d8a87151a09bc54749b7801a000c4db8623122201d40618d0d027e1f443ea8cc10f4934363fb87f90f4e33060f380b313db037c65549b7936e04fc3fb87f90ff605240f3803b15d126de3e887c50faa079c0b88c608c471f2409f87f2851b15fc2c18487001a000c004848308fa098c12f825904ca08f417282e905c20a346d98099012e012402b89b7176200c406383391982117c2358075025e0d5413f85af13b6) (ReplayFast.packedGroup 6 0x33221e1c15f04b201d4233848708fa11842b58265122211a412f83c306b61dbc48e8aa687871d8c4178be30cf10e9e2dd83a70e490866113821880eb01d42c085bd0cde1d3c0af800308fa097c12c8265122219dc1e1831b04461dbc576875f202e02cc23287aa8f67398c0ff8e368e9f096412f882f00ea1d3a2c0c07502be097c12c82650b0224443d9835b162620ba1adc99706b62ae2448c1cd038a202a3d9c07502be097c12c87b30ede20ba3d9c7b30b0201d412c826505d22242456c81f115a13cc459444b890600241aa88ab089629d23acc00d000600243ac4911801a000c0618465018d22460068003012e2ba422b8aa70266030a3d9c58100ea16f40af80030012097c12c87b315d21dbc417889108ae24447938aa68f6724643d9499788ae08b458a47b38b7a09644888e4d04b216f448887b300ea057c12f8997105e20540368a8114da07fc5394997962622423d9c85b0292207a3a4cbe90ec501d62de815f000611f4131825904ca01d43a487630ee21c9401c876b0cee128c3bd891912222fa43d949198006002417482e1036a02023d9c9110fde13d40368bca8e9301d44cb85bd02be0034001847d04b2099401a85bb0e6e1d0433b858109461d243d9846308ca24643a680c30e56244427880b30fde052466f47b3806a1cdc243800d0006002423e8031018e1d1c05b82b30a921d3422e846b077a01fc6c9891102921fba33bc585067219ce201803080eb0ba404b80030012098c12c826505ca0b8403a876320a611ac3d9407585d2025c33989190b7a073404c899702be121c00680090906098c12c823d05ca0b8409d89b708d604bc22f807504fe0d541de85af0b8a227433b89b3115622f441288c909ea04e24d9c5a902ae1c1a33bc04910d6205443489b30586028433b49b78006002417482e120a522761448295110119ce17480970b7a057c23e82650ce622744db803b0a22224a4dbc2e90a221dea339c2e9012e000c004826304b2099417282e10ce61d8c4db90530f67121c006800909061194097845f00ea09fc1aa83bd0ef22fa42d785a88ce716041748097132e16f40af826304b2099401d867309462a5c50e80b70166223423287b2943b11f4001831b090e00340048ee301062064232813308be052444683bd1b2526de001800905d20b8423590528ce7121c006800308fa219448c8031018e22fc05b82b30a92233c22e83bd1b26055c33949978b7a057c23e825f04b20994174875f209a00ec39a8835012e22744cb84a31095265e41e875f105e003400182e905c224640638843016e06d4409814909ea337a48cc00300120ba41709054913b16147d6833891231cd441e80030012204c040814900da29ba3f7c75b006a1cca3e2ce5d02c636f23b7cae915ea07fc56745bd84c616f412f87cd0e9f057c58946978e5a000c3f087530fa2003400480c30f4a01fc059806b14d519e65528aab03fe2ada2dec25f04c61f34132875304b21f440af8487001a000c23e85bd0cf21a5c01880c70fce418415985490fe211741de8d930e9708943a1ccfd07da340234bc15f0cf21614131826504b2097c3e685bd0fc21d4c3e8800d00060ba4170846508c6030c3d287f101661a5c3ec84a30fd613c46998d070e23089466f46978006002423e8321006e12bc39690530d8919e6132825904c6057c12f87cd0b7a1d4c001800905ca0ba417085810bfe100c23283390fb200dc3969053012d17fe3f08487001a000c004848308fa00c42b587e70672176422e846b0fb20a041aa87e9077a0c240818d888b7b121c23e84671f9a1d4c3e8800d0006119c23484610fe2030c5f187e708a71524159cd0b199607fc69b415f890e0034001848304c6096413282e505c215fc0af82b30b96114c3e8875308b611a423087e9077a030c3d28be30fce152467b8d0b1a5209b41d487d50fc60a0429785a48b071cb426ec0370fb1114e0af857f0b06098c12c826505d2114a22bc22704462bda229c00d000611a423080c308a61d8c3a8877701720a32229c46108d22f8c14683c3006a2a5c39b8339071e025a1e1c3c315650a361468f6b07872a940ac8aa6851b072c1468cb902c6336a146c15705190ace0af857f0b06098c12c82650566121c006800308ce116c23484610f0221ac06183bd17c623141e183391b26226401d866f044a2ae21e1c4690f860ba4170838f036a025c416874d029201a401a8a6e8567119c3f8428d82c2089470741cb9f32055c0b18e3282bf15fc2c1826304be096413282e505d20a340af87630ebe1d4c392877107320acc3b781cb0eae065c0ca836f06760f0c1d3c0390ed5072e132815f051a1dc4392839905661dbc131875304be1d7c12c87630afe160c243800308fa04fc0e5853d1f2a0c6c3b580391b66377a0e5c26304ca057c3a9825f0ebe04fc0be828d0e4a09643b1857f0b06002411e82e505d20b842978773074e01747b6845303960f0e22b866e83971dcc148813f03961dc41cc8763001a000c0048f9903ce361c44e828101e6167c075904f17621de43c08751088a19e403583c31769114e54483e99862058461f43a782321d3c825804d16810ace132872504c61d4c12f875f04b21d8c2c18521001208f417282e905c20d5c1d3852f0ee63c4c159875700c204fc08c904b16810ace00680030012))) (q (q (ReplayFast.packedGroup 6 0x184c0f181d70b0a1cd4421883f10a21d7c409840b14820b0c3d58b5115b618bc41e869b08b60fd41d488468b0b184c0eb81e103c606f4058903d000600242c288110fe220b43a68781052204fc123813d148201f43e182c116a201a43128a1f127116162c280db0eb5161606d85848c27144c2e082ea8b0b003424383b90006002424180c508d204b422f85110a1a1dc47798355122a1de417381e109ee380c37287130ea5156e79885108ab301d42c445539bfa304a244c2391132222441a88550ed6223405480b70a92307a047c08f0911137e26f8793065a0c9c6fa44df95aa37b40b08db0815b04fc54480ad136202a448940ad815a2832226ca990f3e2a221cdc39b089a2a8a24dc49b07b301441ec449b889a0e6c4e189370bc602a455143d9889a0e6c2c2867512a61a442f1865e868b178c1a243a1827625144a3894312920bdc1848a54873f0784288408f811e05be0b7851086bb09942c4426384c605a20b7c2e90b11023e2b684ff0a82154c2ac848f0ab6144428681bd05d207740eb81e303c213844808ebf09be14842978e3d060a036c047816f11ce0e841ae839f13450e864f98a0b140e04fc3c9439f86ba285c50a861513fd0d763c988a715e205244f5813f13f505be0b7835d073e00d41d08793114e2bc458f814905ee27a409f89f8874300d420a83a113ee279c50080a90522178c15f8bb28743093415d814907b22bac5788aed016e126c36d892e873f093409d839f11ea23dc47e890512060a4415d80b71d22199c577439f80761e4c4538af1163e052417b88f886bb0d7447988fb11fe04fc01d879286bb105401a835d140627bc4fe8a0f01520a4416185e317650d763c988a7163e0bdc502813f13e105be0b7895d12ea261446f89571312260c4c882c3048e11341cd813d0522102c4dc416f82de236446e88db11c2238c09f814905ee36c20b7c241027a05bc4bb8961134a269c4ac899f0576102c2f18291089a0e7c1d0416f80721e4c4538af1163e052417b8962811f23bc047893712a624f449d89491286250446b82910bc60afc11f840b089a0e6c09e83a0811f10540b7808f137627444e289cf00a216120b7c415027623a447688f111d602a4226839b05ee178c0b7408f8486105409d835d0746023c05b89e313821ba44e685e3057e0a441d0435d8486105409d89bd138e27544ec8291089a0e7c2f18a68811f0e8c01b8ac90f26184c30c86170c5617e4047835d138601444ee435d8486105409d85e3057e3a441ae822f03ee2722477c9bf13be274c4f0894713ae23bc4e580b70276090c56482910c2e3a42480c50d0a220ba42df858a91cf325c4738900992f00e401a89a298fb06a40d78b8c8f8b1c4c3e28af28e27055c0ac8b2a8d5b1ab43898e9a8913144417484890b151b7e36f8c7d02c62c4a627cc3d192e07fc63d452d827e1b7a26fc2e70b891226296848909be14324d4c5e3057226a4818453184be14c4107493f858a174a368c37d0d063d343688357127d19f6808867d1f09303e19287d897d3145c7b84bc788b6117c04146e3835e1b8a48ac517098e24525dac3db20512ec61fc83bc862f027c18b8faa96ff11e429d4673891e19ca5bdc5150afa101c2b34a8d80422a32517c31d08c20c6a31cc43307f5009e01386389437286c00a8a2e968f130c5084a65898a3d5200fc01f14ca2a440098b4694cb006c00a8a6496e710942138e8c87870f0c0184b6583a2065c4b68194935f01144d74b4d88b600c22d5c5ab02ae1b7a16ec1c505220b725a4c243016e033a597c2c91f91246e14e891a962f0cc424683ff0a3a0c7418c80011de117ee2458fca8a57080429585fa8cfb132c17e843506a50ede16f82e703650c5e21e836b008e0c5c23284690cf90c5e08180fb054204620c7c047087a408c689818f162e0bf418b83b6962f0fe41c48318962b0db422d896c9217074c4858166961b094c11b82df041d2c2617382e9041d2c1e2338030960b05c46e64af98c4a049257ac1e104aa0baa1f2c0a308a20f940854aef848205241184adb80de13dc7e74ad7857a04a2564c0370486105c06842199bfa08646074ab7969240d45a64ab185460baa306cd4d1bfe34f2304c3a3082e00dc12480a10c11013e02780a114b902365bf860d01191ac679b86b09547104417b816e9517128c2c44a738a5e162a50ec2b7024d26de270850e932f150c2e944138a5e161a074c41301d1264e1d48668923b036c12b84610191246613285868e9f15242e946798aaa161a33bc5e9057213c42c88344811b0e9404645eb8cee17ac744818d16c919de6fb8b530316371a2f5c187030a2dca2c2c0a90b0916f605a80d08b0b0e8c124899287f714741fd83bc8b032f1c72a8e2888a706bc0d48be087871164662435f86fa3f920c4c5eb06bd05d61ed902a82bf1084262827103120ebc3508f3302ea3fac0bd407584c6097c12c826508fa0034243815f0b7a01d422d846908ce118448883bd0ad616141e184530ec62a5c251858088a7121c23e856b08a62f8c3a880b90eed114e33b8679006a1d7c3c084530eed19e63a6874708a61cd233bc2e91e0a025c1c7867702ae0524665882d0a92208a33bcd9319723344670866f83fe210a2c0c48708fa15ac174876310d6217c4328be3006a1cdc7828097102a0e3c2798d9302ae) (ReplayFast.packedGroup 6 0x714413903d0fe5126e03784f7143a2f741378be6890b21cc41e87e1103e07048184481902e40c43e4441188fa121c208856a88f70b14284444d89a61354466436786ce207221ec8ad0873260427b84f5119d0d9e3e488130fe61ccc1b3882a882317c403a8235000600341ec43e988fa17c4001800d090e15ac03a84830b4e0b1c11a83d9943203121e9c7f11176204429688508797412407180df0f750e7e26f839f02c6055c71f439f873e2c7a1e0c009090631dc1c843a185ae0b242d3439f914e1e4a1cdc14909ea2f2a1aec2c7046d0d3e5c7834e809f113402783e88657046c1f38be301721d8a152c5bf0a2e14dc5f4825f054a0caa1acc3f1045a217a088c11111ca235403788da869f2e545cb8b8b17260d7c5c6432b86562fa42df84c70a2e169c14e8ff4865716fc28b853717d2117426385bf09d6097c6a9829d059a0bac28583c0864b39645f98f0885e7345c68f837f1731099628882e304fd08ce24783ff0631081e384861083172ccc0c58bb8839712ec2cd4181864206020bbc51d077905be3668cd2808f10f40238389069d034e2df8374815b0cc4517408f870613242f78369064205dc4c740898b7e3e8c77684e8809f055c0b18c568073381c1008ddc801f305c0078c1e806b00d460e8d110796349a01ac03518320f4c6874035879a0f2460a400f87da3062005c37f1fcd001600782a3011e0bc4176849b0a62138c17982ef00160ccc1cf855b1202171429085ff00c2022450c86fd009e00d401c800512c900e601c87cf0e5e1f4c3aa8787047e00dc0694005801e0a8c48085c50afe023c29882ed05e6156c2ff82ef0666002c00284e30b8e0e7c50c82f10936018437e804f006a104404484cd0aae15741638613037a292401c87cf0fbe1f1c1d083d90e5d00e617682ef09be00e44538b1e807300e401d872681130a8c2e282ed05e6156c056857f01b6002c03082ed05de0222056c00b00c20bb4179855b05de0d74044c6fd064a00d641b87fd0fb61cf405680350ed9003e0b785890af2148404782f105da126c179855b08f60e7c044853105de072c00782150aae081c13282330f250996176848509020bc41958b1b15fa13147aa897f04de2c8c1328ac486570bb4177816306561f943e787df14aa295c0fe839a84cb10e42d7400f811e0bc4176849b05e6156c23d800f040f2c7c00b8dec82df15e404782f105da126c179855b08f60e7c044853104ca09642bf816f06b2081c00785bb03fa32222bcc08f05e20bb424d82f30ab611ec1cf82ef066614c479d858b04b215e400788410f9e16ac58f455b8a5e0f7223dc39f0112023c17782ed0a62138c192c32508f6137a0b7c26504b205ba271c1dd09c6144a23dc32508f604fc42082f7107511ee40282f710010c963f282f70fbd08ce17682ef06560cb46f4416f85da0bbc26f855b0f9d003e10380890a62023c0078485001611ec30a8233064a040c235846502dd0c96047848508f611742e0423385e60bc4192844304651856242848108f60f042d785c188b205be2b5816e878317640b7432585e60bb417782f106490d661798005001e0bbc204846501850c966a283251b1108ce424887b03ce218a103c08f0112072e17682ef161d022604782ef05da0ccc298886f106e08cc42b81e7040e02243ed81cb165a1c0c3b74207811e0bbc17683330a6220dc437823310ae079c144852f11160e7c29082ef05da0ccc41b8857047e0bcc242848105e211ec3ed81cb0b82144c27084e3110a1ff409f8dd7147a081c6ee8ddb147e0f0433183588b831f6c0eb881b02922ba2119c08f05de0bb41998531106e21bc144825912ca162c53985570aba222c44d888f0572102c2e087db0c2a08cc0ee81d70ffa206c09f8171160a36b430cc16115a108ce12c861304663ce230ac2ef05da0ccc3ed889b0bc61db40548bb30e7a17fe0f185108b830784131455b85da0bbc26f87930ab61d522ddc7610f9e00ec4228005001e0bb417780c7106202dc4538ab28af30bb41778b130af229642ad876503ce1da22bcc2f305da222c36f87da8ab70bb41778a5900761f5c0f387d2809f1e6c4458775113e21043f287450076013a2aac1fd04063422047c08f0a630aa4298449b89c20dc2225c0cb10250a5e311813f0f4e204440180cb85822b6a047c08f0936032c03a800d000611f42c48a7308ce15542ab846b0062143406484e11e7238f441c40cb80ea1614243800d00060024241847d0196162453984670aaa155c1dc85d908ba11ac2ef89110062144480f8be305ce075c14080830206112c2ff89b3052d126e047855b08fa121c2ac85c10ad604ec06580750b0a40f400680030012120c2c58a730a420ee428881bd05ce078c79880c508d204b422f850d00623bcc1aa8915099a138419c89db0af2028c2dd87cd0fc61cb43ee849b0fb116ee2dd844c8b83156403a8009090615742c58a7308c2100c2328459209e14344da89150b82185428840a38142028c41f45838196160c34b461589c20c14006800300120b8c0eb82810106112c0818ff28ab7023c2ac86151e763ce4203855a8c2b023c2ac80750b0a40f43af87570ea604fc28881d703c618542ae855b0b1518563a9848708fa15ac3a48acf074e100c19c458583c205a22adc47d090e15642b5854100ea14bc2ad80b10466)) (q (ReplayFast.packedGroup 6 0x6a44d587210c6604a4058822d04750166067804b10460c1c03783911151012e0fb88c5019e016c243800d00060024241805911520c4422d86810d0616942d783bd117a1a34151804b00fa208c14b82c3117e143c81e85bf100e05cc16e8daf0352371216ec1450282210c3f3825b1ead05ce73c817308e90b0e2c684f31bc639e47668ed513560d04053841d0e360e743488e24852f0ba40ed81e303be0d7440388bf0fce217c2798141029236f2025c06700f20b243a3827f207606d406e880703ae2e4402588bf0c6217e4313405980b607dc46280cf000600241bc808300fe11b437781d5086208e442f8545118201d42c382c300b203645458777117e02cc2788d0680b301d442f888d052e0dc41ba810700b214cc06c816710861ddc0598c868587121c24185bf074206d214bc88d0602228417c8cfb1c5a0d64757425180e6347a125c0b9044621dc137901483ef016c09181f1988e00545724123802e008454f40e99b8207f462e40d183e207dc1a240cf80b616343dc87c301d208e43d682bf0a921d3c38e8617019e048c125875117c6103c1218b4901a2338c665815703fa1e943d5825b0d65092e02d87c301d2033c09187b90b1a08e43d682bf0e9e1c8c2a485e31b1e1eac12582390f5a08fc5198ce3199607dc4998cf7033e05fc0aa87a90f4e1e941308b2e84971ee411c87ad0a92088c6e0817783fa0862091c7b904721eb42a4800d1a1605dc76383ef0ae6048a0bbce3b000611f4018807307123b42067c7b90b1a1f0c02d80e904721eb415f874f0e46152406787b70bc6121c00680030012120c2d387b102ee2f8c3a88d8f0f560a2411f81e714a638ec6f28933037a055481f87a483d3000c23e8b4c82ef003400480030f6208e43d68d0b03ce1eac29a821081d3033c3db87c30bc61ee402d8487001a000c00484830b1a02c437780c9018a1ea410a825705860d742d385af0f62104c20d87bf0a8610344cb871d0e463f0c34d83f501d238ec82b8e7c81d30ebc353865d03d2092c1448577149a07fc4998dc1033e374a067c7c30f72016c243800d0006120c1df83b901d2033c2d787bb0752048c32c823882471ee4006800301921eb42a48ed71cb2088c69440e98f861ee402d8487001a000c24185a70f8203a403a835d01921eb42a481230a4214a47ab87aa82470efc24381230d6614f2074c7c1077e1ee4243800d000614dc3df85230a8603a4091864b0191048e7728e69047234dc11187ac81d3003400180c50ea208e45f18d36819f003424383bf07721ee420587c300b6000c004858d0b421ec415c81230f7e150c4cb871d1f86185c07487ab02ee03143a8823917c62d141288d29079a033a0bbc3bf1fb5048e3e1800d00061ee402d81230a921eb41ec8238824714c43d5800d0012000c2d087b100b6048c06487ad03ce342c5f18f390ea1048e2c687c3001a002400185a10f620ae42e9871f063e14c43d5807500b608e411b80b10dde031416f82e30f5224642df845b032e1ed43d3848509ee05c43d282971b9d016e243847d0a8215ac2f8807507d2104402d87b902461edc22d840b090e120c2c685af0f760a8c163827f088a0ea411a80dd085602c44bc86b6824710441f4847d0be20034297845b02ee0f8202dc41108b6150423e84870ad617c403a83e90822016c00682cf046a0b7409180b1090616342d78177054609fc06e847b068d0b7616782350162121c241858d08b616bc151827f1aae409c06e847b119e0e943a6412388fa121c2b585f100ea016c1678235016204dc1f485410906163409185af054609fc81380dd08f6231446488cf081611142f489928247116c208405b88220fa4243848300b60a8c1fb405b87d211f42f88075090e15ac2a0800d0012163402d81230b420b1c13f823505d6037407d80b1037a11ec41687f105822bd40ef8125119e1d343188069074a17e404580490df9048e208848709060fda02dc41108fa17c403a84870ad6120c02d80b1046a0b1c1fb405b88fa17c41f484110a6201d4243856b0a82000c00484830b1a0f0402d806700fa0b742fd800502460fde22d85ae85bb10440018009078211f42f883e900b601f4033853100ea121c2b585410b1a172424d83f7024704dc163827f05d603740ed847b0246214441688cf102218cc12382c10bd20b7224dc1e305d60b1c1fbc45b1b090f0620883e908fa17c4243856b0a82120c2c683071a26116c2d782c704fe037423d88c5105a0b04092862f0d360fdc2058347917614bc1f0405b88fa17c41f4841109360e441e08137082211f42f883e90a62121c2b58541001a0024241858d068e16bc163827f01ba03ec23d8851105a233c12382c10bd2049431982dd1022139c02d81988937000c23e80050afa128c2e4831d09c20f02208c41108d912060ab8bca882311f400185f107d214c4243856b0a820034004858d0b42104415882e3059e020c24087b10f861ed43d587a90ba613dc38f831f090a1e940e089a91436289c0d38a50890b01d40b48491094a3cb43de448180ea059c09b85310902220c45988510fe220b40e0806f090a40c43128a1d01ba037c77987a2890b287c5118a21145204fc4a84481826e178c49f87211f6a18cc24281cd00de13dc24d8bbb17962f9c41987d503ee05540f88938839b204c3e48481039a) (ReplayFast.packedGroup 6 0x3424383bd04d200242c6804b19de339c65d8ca901f6016c29080ce80b7230c243847d19ea016c42f82390aae3ea202dccf51976339c80a848708fa085415e8225024a33dc679862d0ace15f4084856d19e216dc0ac85010a7e19b424e404b8f72003c16685a3117a03842cf88c300b6073442f8521009607da070c0dd01c209fc150879c83ef0af4224858d024a18b431781090d2a199c2dc85b7085a0b6c053822e839b003c3dc805b10be012c0bb8211108505de65e85551825016e2d188bd0b3e230c22482cd026e121c2c682391e6208d42ab891b036a08f446088430a72208c292829505820734670404b857a08542d188bd0b3e230c224800d090e0ef416681370b1a016c025821702ee08444218295039a07fc2948cc3199235241d641cd8bca16e46988715035224cc41181bd036905de461844904d214840bb8843053a09fc06e812503d618b432b81091e6616e42db82990db905de29088c30bca04dc24381ef052a14e42dc80750e161c543128933025206f40cf806702db0bac1db88228097003424385a3077a167c134847d19c632e466c856700ea337c25f816d009607bc4b5853c82db32e46708f570cdd016e15e800d090e168c1de859f118609a41128cb919b2016c67080cf83fe3d74421865b1eae3dfc03a83ad0a46230202dc00d090e168c1de8cd9197222f42cf88c3089209a40018009090611f42c68521009607bc14a853d0b720efc38583ad160e407c312869f19aa335c3588128809707ac32d86571efe3ccc1d6892b077e0a9466e400f890e0034241805b03ee012c00788c5019e08e442f8225044e1514460807502da210c29885a70b4a09a47ab841b0a660ee466c8f9f03d505b611c885f044e039e1128176819f039c067800f118a0b14025805b090e003400184830b1a02c437780c9018a208c12b835d0b4e21dc1378171024a201c319903d0e4222fc27985d481cf033c00788c5058a07dc025805b001a000c2c69015044a217c11c80b1018a095c1ae823710ee0b7c0b688430512039c06e80df022a1e720b6c257120e08da082c82d0a8620a2073c12512e209e2050c8830a8621fa007c05b001e0b7411c400f809607dc0079015044a033c02d8487001a000c24180c90476051403a81050b0e104c29985a70b4a20bc0f4816d01ce19ec06c8f5106561d8c3c780a1182105b61f683f119d50416243800d0772217407383ed07e20ea467581e910c1039e6778f390655003e02581f7019e016c243800d01ce08e411d8145001e091c16285490586073429081050b4216fc29783bd10c2217420583a9088a05b435483d701523ce43b1416d8b1a3ed434385d5085210ac36380a71ca5041611c823b028a091c2a482c3039a148403a8487090616342d2886901b2292c19587630f1e05b40828a428587152411d814500ea1acc4174247847208ec0a28075090e0034241886b044a089c0bb88511eae14c429985a5077207a46c9417782ee32e2007c1f700b6039c11c823b028a012c24384830b4e14c4007886b1106079c428400f83ee016c07382390476051424184870b5e07a42d38531019e00342a481cd0a5e0ee479c823910ba20bc19587630152003a0e6c0750b0d039e02581f7019e016c243800d0006120c2c680b10dde0324062825706ba08dc2d382b105be0b8c07385bf032e0b0c18082470a6207344194247860204dc0f781cd102e1fe40df8291060e0d1412381670fa90c1e40b84f30a1e21f20e6c5e3026e09bc09286250c661c842ea830702ce0732183c17109e6143c4054301910620b40b8881085870b0c1808543110605c4416430190fe05c441440e780b6003400180c9018a095c11b82e305620d7437780b1009607dc067813712322c340738167060e178c2a1887f10521fb41378300860f04dc441882d11a21fc413785e70603070457c9030852f0a5c0fe81ff19210a5e3298c3881cf21442a1884c809707dc02580e705ba0a5a17ccdc50042318216ec003001a396a161c8110a86203214bc3f3021f32f40108c1281cf012c0fb80cf00b6121c001848308fa043c11c80e7006208ec0a2807503d2161c79c85a50b7e0e241958d0519fe029c673423b8a86151c435414591a2152443340e7847233f4073832b10d6150c79c8866821f012c0fb805b090e003400184830dde0324062825706ba08dc2d385af05be0b8c0f48e711bb205144168543105224642df8ec1032e061c3f9404b83ee033c02d8487001a000c241804b021e1bbc06480c51046095c1ae85af03d205167388e2f03523b0a087c8c5090e000c241847d0472217c2a280e711820c7401881e900ea2a2c2d28413071e22fc29888b5036e036442188230eee13cc05980a91835039e67e822d1c5d012e06781f700b6121c00680030906012c07380c9018a095c1ae84350b5d039e462823910be151446080750b0e05cc29088c50a8a2304006821b058a178c2438483016632f46738d0104760efc29785330b4e1694461884304d2106c22083ab19561a8430e8f33003a00840a280e70dba043a11dccd1001a086c6808ce7197a04dc45a82a5082a34140c384b9100e3e3436a818903323cdc2f9832120220c444a58cfb072a0f1430540598c362efa025c04b036e01620b9c0d90eed016602588c503ee033c02d858d104601641628bd1177e))))) (q (q (q (ReplayFast.packedGroup 6 0xc462b08238860f01d417282e905c2003c243848308fa159c234845f08d616bc0a2827f025e06cc287843d1c32008464f4301908620bc16ec03302110b6e21a835485870b9417084870906169c2d280f704fd087610e8770851b1f141468dbd02c2383211dc2df1f79014e5ab8b67030e2de2028c05100a61ffa076c487090603b407585ae828b08ec0a288c0858307f480b42b78f8a0cdc706423b847623142a2885e852b0a54465849711290a5624a849911250a36570871315e508763bb876b043a1d5a143c7ed0e5a1d4c3ee87e908320a1a13cca850ff5014e02880530f110146028804d04f1014639480510f290a1e09e875c84f3014c39f4245889a091213bcb5d16aa055c533426b867e2022029cc8300a61cc212ec731006e1d5a123c789164a17aa122c80b099e203a117c7470e621d0439d821d861217aa046c157011907de5c68b8b03522e5a0f7c1ef0f5201b439541ef80de01ac39941d599be33240ab8ab4839b160c3a941b980ea12942c241738fa202e43d24165864e1f62084cd930212392c1f78e5882130fc41f98e46806708941168742801f00340018109019200cc0078009090611f40b28b0708ce176422e85dd203e05b404181b90f5a216c40a806f178605cc0e2835907e62fba0e2c07317f106e60dc80b90f6a29d411182271fc20fbc72541b99b261d2c7bb417388ce05ca0bfcd29044a34020b9c85b0f5a000c00485dd02da2054041806f18fa2e5a0b6c003001206d40db81d500fd0596006857282c70cac5f187508213003c00680030212095c06285d9047105563d480b50eb5042600782d3021100ce007800d000600cc06480c505a6095c084c5d9046d0386070816102c62eaa070cbb702ae2f2202dc0e100b62efa070c1a7035a38da042c1092029012e03381ad036e208a019c7b9001e121c23e80850096176c11a885f0ace038401941099f762f4202dc1a917cd00ce042800f0096176c11a885f0f7200cc43b82b700b6339c65e8cd11a0e06a441181b52076074c0ea81d7100e1f9c3a388bf030e060c120815904d5016e0258085001e176c11a885f006621dc3dc81e71086016c06f85690f39016e0258085001e176c11a803310ee217c0f38843001a002402d81551951016e019887708fa121c0258085001e176c11a856710be079c4218531090616b40f4800d0012016c2b480f9196606a4355882280b7106c6538cd519be19ec22084bf19b2335c1d8837d02c9012e042803310ee0034004823910be016c46081090096079c421812104de033c0aac56901f1048680a822519ed012e019805b1182003c025859d021221dc461828f0bca07a411c885f010a1ee415b81370906342c6738cbd19a233f410e812101ba037c3ce817302da189449c81bd02fe055440387e70c1e0aac0cb8169094a13a20b9c067034e208c16b846703660754454806b0e8d05b611c885f15ae1ee2090c41b056e16346558277088219ac67f8633098a24c40904109847207da070c0b30399012e11c885f10ee1ee40068009117a040c025816d0211016e11c885f006621dc3dc800f001a0024070805b0b3a22f4081804b02db03946ae405b8ada08e442f8877090e230c0b688430a72079c292805a82db1ee411c885f0166363c3bb40e1810a00cc43b87b9001e003400481090b3a05b4070856901f227b43ce40e1918615b424380e1108505b611c885f10ee1ee4006800903ce210c2b480f90f3a037c06741098472217c43b87b9001a002445e810300960394067cca7044a32d2042c7b9006621dc15b8137090e11f417082e9047a01d446080cf0eee0214421825304b6217c5f185670fce05b4084828b051e201c461903d095a0a320b6c1c1036a208a084c4190bce24cc37f828d09220844290857a810b033c3bb80751182179c17482e10f7200cc43b82b70512042411c82550a821f9c0da88230382021424884950a2222fa084c1ef019e1ddc03a88c1006621dc007848708fa217c5f1856703ce012c2ce88c301c314e459040cf80ea23040198877001e121c23e825704ba217c2b3884303ce012c2ce88c30a721494684805b9c7208b4772404b90ee1ee40068009117a040c0728d83195608b46a74033801e167c461804b0066033c5f1877701c201d412e805a81c3012c007859f118600cc0678be302e500ce08487b9001e0b342d188bd01c2167c46184490b1a00cc4608075046a217c15e86b310860a5411f816c834303ec13f40338212012c3dc800f059a168c45e80e10b3e230c224858d0066217c5f182bd048a1ddc0dc816d050e0a54106884282db179409b85b90e161c543128933024e06f403381a102d906e62f2813704ba098442187e7052a16e438587150c4a24cc09381c1038a019c41181b9100d00ce2cf88c30bca0b3409b82391e6208d412a8541123606d411e82570fce210c4118777052a0b040e0803316890426025800f059a168c45e859f11861124243858d202a042411788c1048e217c798823504aa246c11e82570fce210c29c8777052a374420c86f8848f4054243847d042a088c11685671cf908be03a823503ef2f8c0e6cf390eed042680a804b001e167c461848708fa033c42f8be3044608b43bb8e7d1e72159a067c2391e62155c48d805b91821494421404b8f72003c16685a3117a03842cf88c30892) (q (ReplayFast.packedGroup 6 0x76c0e781e70121073e19281db03de0024001808300d2073c3d48817057a099414b8241040a08f411f8f5707550a5e03487f303921b144134265902e077419281ef0012000c041859f0d8a10f2120c7f305220242102c3250f5204dc007858d068a118c41641cf864a076c0298069001e163406382bb040a09943d381bf039e1e940a48241202a29446de8183068a0a5a0e7c069064a1e9c0f7800f0b1a077c13e823d00ea098412d87bf0ea20eac2f3813b052224e47da81cf052f118c3e14265864a076c0f780090006020c034806f1006025c06381ef03be2c243f083ab029204fc6de42058f5e01bc439405380a60192048c211075501960078487090611643004053840a014c048832500d2003c1f3846303ba10f409e82a309fe09fc13282e105c60a5c25185870372101c79c80090006020c23e831b03b20b6c04b8223022a0194028839d14bd0a5e21e813d090e11f42b18f51052d0b6e80a84bf05b6031c49087a90eb602cc66a42db8012000c0418bc30012000c041881f0f6a1dc405981f6852f0024001808300c640b40f78051052d0816029800f08c6077421e82a309c21722048c00909060b6a029c00909060b6c0298357040a0c9400783e703ba0024001808308fa0c6c0ec809103de0e9c15185c904fe0b841718f5707560f041428094874f373c6fc83a71c010f060ff80251ded0eae409883d00de1eaa048c3c11749014e0018009064a020c034848300a607742e484ed1ea2018c81683aa80a701a4004848305ce0a8c15084ef00c6014c0488050840b081415181dc840b003c192806904fe0b8c004800301060f9c241811507b20d5c22c8205136a413c1f4809703dd0fa65d28a0917ee1abc5fe43d98012000c0418063012a0eae0f7805116790e960418096855b08941138cde83b71eb442d806f1029076653a805b103d01a6034800f090e120c81d82c905ae11642d7406980d2076c0ec8096852b031c146823b8fc201bc3d241d9864a003c0cdc00300121184041419783522f4a0caca71035229ba08fc295092502365d681a9175501a6007846100d102165ef81a91799016e02d808480d301a424881dd055a40f41928003001201fc0db81ef074a10f45dd8bcb17ce047c11d81970d960ba40ec819b046e3024112873710ca02343e8411f864a0024001807f036e07bc0ee903d074a10f45f38bbb00d212440ca8049099a16fc60381ff0422047a1d2c463001d01a60b58069064a03840e8c461001d073e4d585d10f7e15143d6406983ba0ab481e819500921cb403481d10756065a034c7eb074a073c19287a50b1a1f24034808b0c0e3ed431283d90b3e16743ea87e901ca253a1ecc98b13561fc21ebcbc9180606a45ec43ab83ba40f419287a5032a01240078003001213341d587c9036e118403f43ab8fd61cb4034850509ea11843f040e18012000c03f81b7051a0f5c07083ab14da056453741958332065427381dd801e121c24184591ecd06560ca903d03ba326c24184870a9506560cc8325001e121c0068009090613a4156819505c6116423185af04fe1bf407d41ef83de1ed43a08069103d0446001800d0186002403e81d502220ec45dd411183de04443da80b310b50f5e0f783c5818e207a1e0cc0717ee2f745938bba8763120453f43ab81c229f21d3c4c50e310d061118035107e079c43a432b8e920caa19bcc330d5a31bc41f42b7890e11f42b18003063612ac21e816b056e1f443f684930fe2151478b432b8eb2405208fc735023e212a192c465001d0b0e23e901920410a5e59a8b39044a2cfa143c009207a13840304267a02a2b3c0c28a6280a7066459e8b6700a6390c5af40a38656028c3c642478fc22794143422f852e3b143308dd883c311f40b3816b03c212aa10ec973191506ce6f280251d6d04f642d881509ee21aa076c13d02761c92063c1af035a4052051c32b01461d7a025c53b018d003e025800f090e00340018009090611f4234845f08d60cdc0188355077a169413482cb054609fc07582eb025e04b40de82350ad603b40a285870a6214bc2df83011e720cac0d98a8b03c640f4083848900ba0dc4123822f043a014430441b3836e12cc21e8c5918da2e0c64082250c8903b607681b7087a0e82076c00903c640f402e80ed00a213841ba40ed96c22fcc5bb404b801e121c001800908fa0b84174807504ce095c2b383410cf611a4235812f025a00c476e82c301da05140d98f77064a0e8421e850f207a13847ad809700a22dd459f8b6907de012a1d0ce6517e63c321a0c2e50682003a133c2e5001e099c1a0439d874e1cb426e8752860f327477082b383fa385a133c267025a003a133c00f08d601d4159847d060e003c24382c30ac216fc11c821104cd0ace33d830700ea003c12a825b073a0b0c07681450b7e0f84063c00d0006031c23e84870ace0e84159877d0ebe1dcc3b185270656316a159c2b310ce20bc42e852701523282159c0b719c6154c15980a30f190e860068003018e230442f88b51086149c8258c5a858311f40018031021200cc05b8d171996342c1608552873b11ac00743478ef61d5c268877e860f0b94007830706831ae419bc4870906117c23585ae8657412c3cc877284ef002402e87f50f1a1f34425884f0e6a01342688276860f0c1c03a800f090e11f42358327825a) (ReplayFast.packedGroup 6 0x20a19bc2f1133105f602e805f02fa18da195c381035a3e22192c56f0a990c7e235845d02050b6e1b582db071218d216dc0010d7e11dc1a583c2857b00545304291852230e215dcc310567006c5a742a7800219ca14cc01515a50a5e00a8ad88523006c5a9428f802a2b9a145c015157909fe0108a8e84fb0084642427b8042314a135c46508d200c2132c2651db2109c76542658846109476942618c063dba12dcf1f0c8e2e7a129c22301f9091e80484aa832f091c0cb8bc0848f388c0d381ad1c81090622e8152847f2dc455b8b6304e62daa11ec4a300090766147867683630f8c0d8418f87220762067c18f019d08ee2458b7a8083010433e41dd882a0f920e8c3cd0a55073e2608eba831f02c46ae418b813e063a0bdc40f0b7905e6162812882a714542fd414b897e3fb2056c48f1f5902462b384630ac5022e04d80c4810b0004035c48d015901a6232856a80cb07f45dd406184de3b6c0bd404d8f4e200c0358730801f003c0e8804d00ce0c9403286c5023e07ba007c1d1009a019c030808500d20c94007858d08c606dc3e487a9103e209c21e882d11220e5c4d5871f063e141c248828c809b003c2308061009a01a4192800f00060024045845908c6019448a80910106034e164816c812306dc3f9843d177630140c38bdc811701840268069064a003c00180090906116423181dd00ca02444da891512be143c3f987a90106207c41682e3037a078c162827f0e6603741cc81270c6217e4045804901a603440a9411f85923cba068c18b030a061c59d406180120c940ce800303a2020c0688085009a01a40078483011a116423181dd012226d448a811f00c210f45fb8c0517ba061c401826b0ffd01860078463009a116448a80910012143c1718f5f0232018208fc5b1009a24540048325033a000c041848706ae0dc408f82fd029610f4287850d05d2128c106853a829712cc0468c0502962f7208fc47d020e14bc258850d023e0f5a0a9cbad17aa2f6c1b18b3681a3031c033804d00d2003c004848301a2069c230845908c626d448a8e4f028e397c20180a707410346042901500a6031c192800f08c208ec0ab8b00810b01340348325001e000c00484830b1a054c042819d08c211642318065010626d448a8269200e10f40688ffb03dd051e02981a71cbe393c724818706fe200a068c4b300b602346028bdd1796289c0c381a5033e05e4408864101a2051a029c0c700a507260c2818d17b5021619280850f5201a43f9804d001e1634230845908c6207c48a882d058a401c413843d03920e5c2ea871f063e141c248816a837f04dc09d87508363084419b8c6080c30c94007800d00121164030409183ba0a8c032404d83ba06fc17482e1036a003c19280030012024402641a1907a13dc409409188c20e92030c1a100c901360df82e50b920ba417081b5009a09540078463036213e4034832500c2138450984610006002403e81ef087a03840e78bbb180e07fc3e64061864a000c0df82e905c206d4004807d009a095412b82e5001e118c27c80690b1a018423081ef08b2019413f80dd048e071c3f7808d0762007404841c794da296c53f8a7114de06144a841bf801e01340e382e3037e3cc20e3c1c7009a0bac1638064840b080415941c7809a003c16f8235037f101c11b41b1801e121c2418b0904a62c3448d820f0abe0aa42d3404d801e118402641838006003406187ab105e20fc3af80b3006902460638b3503522cda042c1d31b3a059a029cdcf034e36f2026c325009a05b41648064809b01a419280030012020c02980dd0122060c04287f30f52207c40a8733026e0af41cc81c7024e18c431285f9011601343c581b1047a204c148823f127228ac51281ff143d06c640a87a9001a000c061875b04c202cc0c28b8c810b02440298edd064a01a42c6808504d20024001808304fa0232042c0090006020c04681bf010a016c06e800d01f208140d882a7041e096c11e832b018607dc1328223016640540b887a6836320cc3d581b10fe908f6153900e8307060c0324197832e2fb2102c7ad0fee214c0d8c28b02e231420c1c009064a000c04180531dba024406e800d04d209ec102823d00ea09040d8900f018609840c1827d810a099600480030106016c5048f6083070024192800301060034061826100d21fcc3d48815052e20a43ad85e701661bb40c18b8c84c32eac5d7808d20b22e22120c26900120c94001808300a63b740488a0904822eb40468f348483081403a809100120c94001808300d206fc3f987a9102a0a5c41486230522179c13086ed0eb506fe02d81ff010906c600483250006020c0348813107a1eac41787f5109a023409b82bd037e179c4a786310c4a194449c82990306213c0d8859f09ee2142102c09100a6037400483250006020c0348f5704fa077c0f181cf040a021404681ff109620f4417839b0f9902360468bba810b021460342058fe61ea440a88130f92209c09b82bd047e0a443498625024d073e5d7805b0c46204a048c0531dba00241928003010601a400781ef03b6024402d81d90f52207c15e846303ba019433982a30b920a5c12084cd039e3d5c13e83ab03c608fc21c8204839f002419280030106016c00781ef08c620b43d482bd103e0ba411e8075012a08144148049070215145b74091864a))) (q (q (ReplayFast.packedGroup 6 0x32344b981d6830f0e740048187191a0e9a0ebc0a1001e0f0c58c8aeb155a28c458e4187890600241aa845f08ba14340db843d03de29fa0c2c483001210bc1aa4177809e2a645498c0f15210536742885a8143028402d80a1033a080c082c00300122f1a054c875015220ca050c20308b2080c22d800f0426041417b8883040602840f481770012120c1a88873029a061419984a310fa13c435d418586d60da40cc87f9030a37141048de0830b061473b818d16c506160c3818516d90536082800f042621cc0bb8877040607a413e886d061235dc738890f0c923dfc0a6810710ea0bec755414d877e2d0c2178ebc8143080c22e800f0426041443b827d090e11f42b080a11b0639f448786431e4638ec0a68de4820b080c13e848708fa0bdc1b6842d08be04140eb85610dde08e40a2842a83af00240bb848306a2000c23e803104fa003c20e81d7088210a400284e10b861a642be82828853000c23e8031001e084c21483c08883128c19983690a2510a600782a90872164421488c2887323141848898883b080c004817709060d4422f842f000611f4018827d001e121c0db816d00fe0b7c167811716ca15ac14184eb083a10e42c888cf09a2204221cc00d0006032446188690f421f04084803301be360a141c07504fa14c42098a1901460a0c6304105801e0db4001847d085a00c4154800902ee120c1a882f708ea09f440f882d04b204142ca8591105628b411e85310fe610e4409813f1f1e38da216c45b040504161b6882305ee09f4243847d0ac20414215cd8304ea39f2123c47d09561384123436d88b2080a17bc45d0405099640e882105ee206212cc81f10460c2440c420382ee09f400782130012120c1a9820304ca10ac12c836d10f222f423a842d04ea39d471083ed1cfa1104007848708fa23242b0856b0b2a164410a88c7145a14c44048847027e245a220c1770906002480f442d801e084c1b6887908ea05dc241800906a609f46b0823f101228b44638591203e23221b6c00f042609f40bb8203090600241a98355085a0db4220819d08ce220c2c78881145a1fe42228d3f030a061c0128b4b1afa0dbc6ba444589861bea220c36d02ee080c216827d001e084c40b8441084a38c40d48ed488830db40078213102e05dc101842d1a9e06a46bf436d82ee080c216848300120d4c13e84750b2e164c11f901f001e234c5168810847f003c0c28187047e0db420e442d84fa35842128e748857120c0048fb684cb120c00489b502ed09660bb820304fa003c1098d7705523af421288788407121c0068009090622920dac82d104a165c40b417782ee121c0068a4f04fa0964224817706f206d47a24177801e080c0bb8443085509660078443042635e412c826510f105de0bb820308570094215425984fa35e413a8e72836b130c2608e7282ef080c22e845f08b2344c8278ffd0406003c1098177085a21da0bbc27d040605dc0078213090e11f412c856100ea06d45398333078210b443683090db110a600782131102225c18482a8836b054c0da800f042609f421483c0885b009423a43c190e622cc2c888b0836b003c00180090b8a0b7c17381b50106063a12cc27d001e084c1e0842910e622cc2c885490a8622c442d88af04b2104a214c2030db20df435a43c180e638ea101c17704fa003c10983c11aea3ab473788731f4a110c6898eab06fa3ad20bbc00f001a080c6ed842d0886116481281768407113400782030886005c215420384fa121c006901d07b608440bb842b077a10a41018445108e165c231885082ef084413e800f04260034001845f08b2396c06b817708821eac421875f016a32ac13a8ce6888311d413e8e8304ea11041414475801e35446e2417784220034001800910661ec443b8d87016a05da226c27d001e084c0068ac315f62c2c7d28275088611648128b131cad112621084271af5080e214827d001e084c1018e7b1f4a30aa222c27d001e084c43c8833084e11061018d80885b09f40078213001a35e4739827510f209945da8c7904223b3c1018832885709f400782131a7e37147d28dda885309f40078213184e3e94630427d801e09f46f3441d883a10a47528d6c885309c41378da2883b39dc76f82751af9106663380211b95104638b86d71e5110362b08d410ad503be22f80ee8817147421783ba880f101c0d781ad1c4d101e5e281a917a90fde2c081af17090d3672a8bfc86330fe47788318866f0d341c48336869b0fe423b847f085e0ef41c4800100610a6e2188e5084bf11e414d858905ca097c588429b88f22dfc14d8536840f173410342a9855239c47b18d6485530aa41a682751d910aa66bb82711b290a6e15485c6821b0f6c28c83b481c70a6c22480e31dd63c84086434d84e609bc7454337885e0d3216dc2db066d0fa62468331048d0f9675c85cd1d690f8e007848d13e90f66314810a854b0f6c15240ef9336100423c80ee80d311ac03443d792e62ab400a8c148027006c00e801315110cee22c833b06310f0e74383c1878209d41388d7487833e9c6b143b184e203d21d3c96d003d0e6e116839b130d0e9654f8017188d0e6e2b28550839330b40118d8a8073080c01c40d181a22cdc0e48bac8733109c382439789723e321c8c4c3125909860d7826086e30b2455843638f961f24008434b8086) (ReplayFast.packedGroup 6 0x32341e183df1fb614dc1e98b8109ee2082060c0090666323428640bf887213dc12c408d8142003c1098487001a000c23e856b01920824046885f019e092c3dc408d8142003c1f783f3132a09bc74e406f801e084c439808d0012120c1aa81b7102e116443b800308fa00c420d80a1001a10bc22e845f110641043d8806f17e203445fe80b107da032a046c1b70182003c22e8459088600340048213000602fc3d888730142205c820806f011a3d247b08025180e40945f640c18182118c0078213001a002400180bf0f6206dc0c34115801e084c43c80a1090e00342ea85d70b1e15041128545110216a443f8413077503060db800f0426003424383bd10f2075c08b88170352099a05fc00f042621cc0508487000611f40cc8117017e09ac232813510ee0b444298069044600cc17940bf801e084c22f8879009a06640eb846b110621cc243800308fa030405f803110ee15ac4298d890a92046c08a900b1e29046e5d3837f1b2d04567d284251e1101360078213001a000c004804d022a046c12381b7043a21cc3d888172082117c43c86e504ce3a9c74984271add099e0078213034e2e945fb8fa518150876026821d0325091e006800308d6118c062421d8142003c123901504ce09cc74b8be108a6087208dc115009a028400680030236031422c8463036e061c0c9824704aa09cc133cd67173a031c10e4255a02a003c6b9845301ca2092123c0a1001e09bc1388d991abe2ea40d4821d8702207a0c9c0a1001e087413782711b51061e007821310e6205c820806f174a2fdc6058fa517b90456026800f042600340018009032606640c38d8710e61ec408a887908b2344c43b80b5036e205c037834e84072e34675837f19d904560068009001e084c0cc80030f6221cc08a881700de080c5f08b9d084e2f52101c00f042621cc00680090332000c3d88115102e01bc20d820304aa214c05982471f4a2e5212ac00f042621cc00680090332000c3d8881700de121c1de823908c63cac820897b1f4a2fda101c873102e01bc0078bcf0352302a08ac41b001a002400782130332000c3d883b70406214c0598115048f02840068caf019e2e1c1bf8f2b195904561e581150f21061e0c98199009a028400781870412091c1018267202a088c42d87ad01ca359c12a8b9c84cf0284007826f04e236645d48d5f0446216c12ac37f1a260aa2123c20908360664050800f001a095413782711b322ea46af8223034e076c40f824704710956006848708360ef4050825504e6165c5ce8463105a031c6b742558412028480a822308360664007800d1d2e2f846b981db01ca08e43da82479e560dfc15442098142003c104826f04e633e2104c0a1001e32a41388cb6830f064c0cc8187171e082422c88ab0f7606dc037882484132e3c050800f000611f401882a9036e07a41c183c483d3003c69a827119e5061e0c981990142003c0f48d1308b20aa41049015030e3cc47d88155043a114c0d7824184e62e7210ec0a1001e35bc1398ea682ab055441142098326066402680a1001e09bc1388d991752357c0d3837f030e207c101cf311f6107a60c98199009a0284243800d077a22ac3bc87bb0166218411c8f3108c63cac7d888c9104a01bc27b897b04de2f720ccc487001a117c23283bc83270134007800308fa110c08b80f504d6119409a82d105aa064c0c281d70ef2218445e80b70331064e08b800f0886084c0068003001221e46c3887710a6205c0eb80b7034e07da07ac117001e110c0508213001a000c004819310f21ec40eb80f503c2109c2128d1907622fd20f0c1e10846300408e8d2a83c32fec08e8d2081eb003c109844310f2075c08b80a103c232dc07a8ba883c307845d183b1196107862108caf01ea2e820ebc00f03ae35a46b941d796e6003c7ff4193801e110c0508185032609cc74b8e9f19f22f84211811d0f75064e0c28117001e110c05089951ae632a46b38b9d0842088c45587bb10c201bc7989038830b0284007826f04e230bc6a84117801e110c05082130b52405443c826f1f8d0136050800f0426121c00680030012120c23e8355030a3cf422e845f00620314026856b022e4054084887710be09bc0674117809a002424181851e7a0034001835508be0314050818703ad013602680090906061479e800d00060d5422f80c508fa00c422e841b06a2028424382391e6215847d88075088208d421e82df01a207bc08b809506d60ccc120819283af000c23e800909063cf40188355083606dc0ccc00f0426066463e881f102e0aa41c18b8e83330284007821301a234d46798271034e205a0c9c3dd041e028c10e418797c6088c0b18988809b013400780090906061479e800d00060d5422f80c508fa00c422e841b06a20284109848702d6242c7fd81ef01a210f42529007058607841238c8d04aa14e4237813d07be0d02068c00f17e2302c5fe8b9717ba2f2c1388a30809b00242418f3d001a000c1aa845f018a11741a8848708fa013404986c50326025c1b584af05d23cc42b58589056d013600180090906061479e800d06aa117c062847d0062117420d839d030e12c4257807503d225cc0eb901103320134068827914ed01360cc800308fa00c424381ef009a0edc81385eb04ce15ac1ad814c83d3000c23e800909063cf401883550836)) (q (ReplayFast.packedGroup 6 0x1f43a44153890e11f408d407d954e2aa402680dd01fe1f4440a885f0f5a09340d285fd02f501ee09a800308c20de40078487001211f41ce815300fa03040ce846700f62aac5548abb0ad6106c55a827103962ae20a9c12f009904d609a839d08c2003c09b846901822aac5548abb154e29ac1388390826f02840944135801e025c099c2e305ce0a04094c04d001a002422d84690205048624184ed048a228a08bc8190eb600dc3994115952e1d8a07fc35b15d20d6c22b8aa6819b03fc80a800f1dfe09c467280cd18bd03fe6688ae9019a3132050c0cf058e08d203dc07b009a003405080fe819f003c17082e505010286007807b1df901360678017009a028400781139f8a1832067c04d0142003c3c18acd1581032e3f587f109e21f82062c1a110a102fe48e80c4817304dc094862f0c4a185c49c81f90cc9013608b80bf0172003c109811310ee01340508487001a0454429813511061524065845f02660ef443c80cf1a72109469440cb801e084c0898877017e0454429804d022e04d44418549000621cc05c80a1001a002406487b10242032c7fb8f34826b003c001800908d6178416b8082822f02fc089804d090e000c004847d022a15ac23585df02da020a08ac04d020a04cc08a40bf8226121c23e80bf022e046e233856a822f003c10980bf10a602e40898877009a00340018467110615241c6846900de045c0648250817f11a410a80b9001e084c089804d00ce0284243800d000600243d880bf08ce220c16281790c661c8407a85410bae0e3422d8ef1022e21e47a781d681eb0034001895b047102fe0078213022621dc006800900061ec405c804d00ce121c15882df05c20b8c16982cf0252220c40b86250c661c8405f845b077a21e4026800f071a0e3c08b81d71b1203d40d483ed0baa366c2138f06817f220c2f18137001e121c23e85411fba175c279887d0a2206e40a987d5041e17140e08833113a40ba05cc00f0426044c02680a1090e11f405880b90446214c11c8115017e041479c8fdc822b08e4243847d08d60b442b0807504690416001800901060b3c0b640b98162003c109811310ee013405c800d09061bcc243800908fa0e341aa842f08be1174082810902da0b3c2b540b9801e084c0898877009a121c00680030012045c77883bd08be04143d8816d01720b3c4294113801e084c00680030012044c40b846108ca1ec40b682e1059e214c08a80b1016603643b34115801e084c22c8879090600244da8115022e0ff46538ce5084e335a08ac00f0426118c441804d00ce0034004800308ca1ec40bc86330e4218c434e862f1f8618b434884610226205c0b682e310e60454278887d0a1e13342888491059e214c2f182df058a04dc22c88790142089410b85d30b1e22042e289b70a4221c42ba8393067e111c43f838506ca182c251832310d9045600782130226205c230846502da0b3c42982e108c6220c006800900061ec4162845910f2120c4da804d00ce028408a86e50e42088c3198178822706740268465033503d600780e518e206a478c84271b4d039674a81a91e19038e72280251b81037e243800d1b3d02fe0068003001202fc6c340c197c6058c3bb40bf90ee02d43d8408d9b0e21b401b8738809b023402680df036e02fc5ce800f1ae6405410980090906116c80f8d6f035e06d205fc0df011a0134050800f01ca03d405f80c1001e354419e80090906116c1a9823f104a1fcc516860f10561e2c00e80e281eb003c1098817034e031c6ac40e5811a0284007821317522e6c1388113102d037e046800f042606dc06f881701ca03d45cd811383522e9207ac0e5036e003c10980df102e01340d3806f022d03960078213009a116c06f887900de075a06fc1b7011a02fc026845b00de064c0c28b9d03ae06bc41240c184e2069c5d440bf8142003c7e39014811b0284046826f009a003c10980090906118422d846900de21dc43c83cb0f2202fc1a981b7102e03041d4887507be0dac08940c187ee0d3205fc00f04260284137804d08b621e4037846708c2121c23e8117017e3e942128bf51e163ebc79f8f08817f01340378117001a00240078213014209bc00184690f62116c43c846103c2032410a8faf17f6108c6a3408d8142013422d808d04e6003c5f0804d08d206dc0c980c704aa1ea2046c04d011a116c80a800f042621e40db8817017e10942298ea6817f0fdc74c408d809a01be243800d149d0136050800f00de03940268fc504de09cc05f845f0f6a037c3cb8925107a07f4639404d81ca0234026800f018203d422181d7115503d60078d731a7a02841098487001a413c07a883d0d12363c1e083fd203503d60fe8c24818301bc00780c105520234050827117523664262800f1aa2009426c83c281cb01bc00780c10552023405080e501ea09c45d4837f1b3103d65ce837f1acd0396007826f04e63a5c1bf8be081830234001847d1a2600c4232840501e902fe455808d00de028413780e503ae06643da408d811a120c004835500de0284007800308fa10bc22e845f08b222cc3da803111520aa40db881f03260fdc06383ef07da09b41208be0811b120c004835506a201bc026800f090e000c23e8459006210bc22e845f0552023412b81b7032610f41c184e5017e030425384a30ac208dc171850f136e) (ReplayFast.packedGroup 6 0xc004847d00a203ec0818efd019e0a840418569050214e416682c70ac6030c032806700060024041807d00b6023402c82250756014c06387b280a31164028405f81521d9a028c45d00bd012611c800d009a0024081848300ce0d54232814500e601da002c049000a11ac22e80508133009470c4093825a0132002c099009a04b40648005013211940a2847d090e158c7bb80c9000a0264232814508fa121c2b18049012601ce026800f090e0034017845f025e0ef406581c500e63b4474a83b11e21032e033800308fa00c40079015021238ec736827110ed032604c8005009a121c23e8465064d0266006804900a20014243800308fa11642b0805f01ea032406b4093801e410a028c04d001e003400480fb02060abc1404049800a012402880990125016603e8059044e07da02fc04d090e000c23e808b0ac208e402f4099809a0034004845d059a040a049c2e305c20b7c0268487001a000c004847d01260b1c081845901160c42049c067009a121c0068003001211f4488809100be11640818371041a020c032807d00b6023410c8225044e32e466f81fd0189023600180670012020c417813d03b600da03ec82d1052151440a4065805e019c1d08077018a02340748e3a80bf11f42438091122200bc060814500ed0146098804c80930b8406d4005800a003c08d85c7024a14bc033804d001a000c004847d0092117c232813100620a0419a8101060a0dbc08c4049824a14bc08d800f0b8e0014032823d00ea019c026800d0012014414082eb01f204640b6819100920792028c005047a019c171805100fa017c0db81ef087a093a03ec005047a003c08d85c700ce013404b809900924112032c07500ce0134007800d0006002407684a902d219cc19982e31c7a0dbc14081192025002e03383ab001607f43118c6d034e3162005c00f1c02014c6fc8e1b1c0a002c6e74051809a003400482cd063d00de0328b82805f019c026800909064032002ca1908fa000c033831b001e046c2e381250a5e14c403a804d001a00bc08c800500a2413c01b8057009206e40f182eb012e04c408280c30812030441c807900760b0408a407988fa000c033831b01fe05345574037892211f400180670636003c2e3828700be12bc4858167010e0b8c0de8281046e1784488840900f200da028c559000b0494297811b005e0464083847d0006019c18d800f0b8e01d4026857d02d60014024805f036e0144516819101b204c42ef829501c2032c03e405f80ce01340018009025e01fa028c06702d611f4001831b009a06dc0f282eb0262177c07081ef019601f43e440498906015c02a84ec805f14c4092852f020e11f400180670636013405180510afa05ac002804f208a05dc3f087530f0a1f8c3e687d90fd60e741ca841708a20a4c2f48093009200ba028c04d00ce14c4092852f0146411403a8589001a041c007811b0b8e0024241805102ce077c0dc808705c62434276828106e610dc0804051801211f425786c5207a138402f8051022d046e026800d0012046a092c04d001e003400485c502370abc1519012822f0e7452e40f7825a022a033c461025203dc1508067009a0034004812d08b603ea07bc067009a003c0068003025a04a406480e5858e0a0203ec197051a01f453f832d0fb10366083800d0006002440c836304ca0e7a05cd01517b606bc751407d851a2cac77a81651e0501ee17182e7050101be007829d0501019e09b8461090e11f408d807d01721184233814508d201d403380d902c5019e033846708c201f40a28075151604a4234800f08b63bf403d80b900de2194435881509e60752037c12908d2003c22d8efd00de152441688c9029204246728cd919be0e241c78421080d01f603e80e480970134007848701ee03ac81b804a81cb118423480c11eed01ee033846101ca1f440768467028a3ddc234812900f60302072c4690172019c230804d001e0034004845b08ce04a407d82a105020b8c0728f77028a152407687f081cb030481f81728173118405c8467118902e6033846110be003c243847d0b9615ac22d80b90fce03940a28075151611a409488bf1dfa208c0a484f319be089c71b40e588c202e43f3845b090e11f42e5856b022e01f40724117917a0134007800d0012040481b8bd710860a7c1518807118604fc2c78e1e8173116c243806708c211f42e5856b017203b40a28fef01c903b603a8fd081cb22f4243847d0b9615ac42f800f01ca21dc2cb8ee71cda088c69c40e5890e11f42e5856b10be0afc02680dd001e03ac0608efd0f7233dc6718125104606a46c840b9809a003c006800902022f5c06782e702cd02360398ed101ca4162033c0d700cd01f6094807b819e036203bc25119c5019e03b8067001e04cc0b3407980060034004807901fe045c04680ff01da079c144807b04ba05c480a8e751cfa0d64673407b9132223444984f3027101e6076881510aa1d8c429886b0e6e21941d18249056a0a24279845480ef033c0944037905e20d43af8735006e03fa033c13708c204d403d8077018206fc03c8067000611f418e804d01ba003c0a9807d022a01bc01d81090e9205fc0198243081e28d468b8cf71a1634e4665822104e2055c3ec87c90f4a0ca40cf860b017211c420f83c71f0100ee3f387770076223203ec0c1154e)))) (q (q (ReplayFast.packedGroup 6 0x2408180cf01b500160248075001600140b3800f00f50016019847d00ce002c0248075000a0d742c48911095e00bc08f86c5073a03fc42d8737102a01b40ca8a7e805f002c0248075000a0d74488802f000600cc23e806706360134007812f06963bf422c8433018201e403b803b05ba0452002c00b006e012403a803900a200bc019800b04d200d4033804d001e0024002811f0d8a0e740f78a8114f22a0c5388a6d14de29ec2be842114fa071c0ac817d01e61fa2002c04900ea00e4028802f0066002c002800f090e0024241847d095e162c025828100de0b9c150829f0a7a025c02e84eb06ea3632025c0330016019c17182c7012e03840e64033801600d4024807500ce003c02b84a3006e00cc2be8039036e012c150828105c60b3404b843d03de301a025c04900ea002c7ab803500aa012c051403780ce0134001812f01a60d2a019c0590092002c03a835d12220cd42c380df0812015c251802f000a019c00784870012120c019828100de014c1db82a1053e14f402e84eb0606063c2f0827706ce048421e8037028e02e2019c00b00ce0b3416582c9087a00cc23640598092015c251800b00ce0134007800d0006002423e80310ce61014232845908c608e477e80fb087a020c150828105c6025c0f78111172e1e943e880b30ea5015e03a806700061624339833880a7003c2438009050201bc17382a1053e14f404a82fd00c500ce017818f1222019c026848708fa106c22c843301a215ac06081db0e220e82005c00d009a0024005810300ce012403a800300663ba40dc8167010e074c0ef8081025a11f4033848300120d54001831b031e00340268103001e121c798846b087a119401c83a1077a0ab4435886110a6217c0a680530b2e0fc47804033801a0134004800b0206120c0338355009201d4002800f000611f40968131025e11ac2328039046a00c40198a8b0d8a0e7407f886b10c2214c0a68597165100ce03381b7031e10f41d082ad10b61d8c434886b10a61f444328815027609340e181d88017117c00180090016012422c804d011601d411a80c1001a03e423e8005090e00bc22e84330ad6161c03b80330ad214f2029c06710b6205442987f702e2080a019c04d0006022c0248075046a121c23e856b00ce05b401880090106063c06085330602039c046400b809a000c02484590116002400680f900ce11f40188075000a121c24182df05c6002c03f834b00a60b3c16b856b018200bc219858700ee01641df85330602046402b84ef0a1e016c1a38245110e228442c80330199016e0078d2f198e39fc6968d1b1a0a057c6914059809201d40028487041a14f2005c45d00061164033847d006206dc17182df0012003402680f9006a012403a800500ce000c24182d900b207bc375809500ae08341a884ef0756063c287843d060e116404584330472002c2be826280b3013402c8437031d0166026843705b20b8c158841b009a0374007800d0006002402c8bdd1796302c5f882710f62220c09386330e42175c2a08f8304722ff404583b3209d01660338049000a003c21e81b90a22128c04b839d150629dc53c837d078100d60248521009600d201cc04d090e11f401c4051809a003431c4039825a04c411a8068806b00d42908049000a013406e800f209e084402c884f0ebe20fc20a844f00b6326462a8c6718f616cc2da8271192a20cc01c805f0f1a042c310822900ca0144121822303b9019603a84f901420d7442180b10a820fd202fc211009a003c07582a101ca060a01cc211109e20fc227804d01ba0bd401c83d507b21e3202dc52104220014427805b107e019c00483c900ca16cc02f8c7f18c231d44b484c3060a31e41ab8eba80bf14841088005109e413c02d883f079201942d980670012017c3568c6b060a25a41ab81cf18c90196108800f191e317c0838a450f9a055c550405f9e82016e0078c3318922d1c61a40598092413c03a8521006a0014033800f0006313c02c805b186630c46248c3504e2161c339802f045e30ec210835f1885016e290800f209e313c0ff8ca318c231d4261830506ae00bc75d8c7880b3148462782f5079206c445c8025001e31242618f7d001e3124033800909060d5445b8421187500d629080490422012c01a8773014a20fa01cc0750906041c1828df10b16128c275403580921484025904f000a084401a805107a20f341e780390092413c03a8587000a213c2f2875f0092121c23e891100b2116422e856a80b31504033883d00ea0134007800d00120164232867902061eac4288efd0166112a02cc067107a120c00483550a8204ec42180b70cd234641bd8d24806b1484024804d000613e407b803480a320bc434852910b9012e03a800d00960f841fd8586806b1484108804900ea019c0268487001a000c004847d09f2028411c82350062155c16f82d1059e03e408180830232012c02f83b900a2063c02d8f8502aa00d4410405180ce148410882010f56210c062875f016a07a2025c04d08660f82024c0510092012c11c848708fa1194235856080ab2a7400b8c448097024c028404980a20134096805108be0144025804d090e11f4098846b012201bc024404b80a20014243800d08fa14e4235846501220ef40a2804907c2012a029c2ab00aa3552028c00500ce01340078487001a) (q (ReplayFast.packedGroup 6 0xa4013805700ed018e3388fe91b550146031805080ef01dc071807d8ce2072203bcfd9097e0fac2a7406388ee000421789ae80a30004023c3f90dcd00ee6b88ea9044617da002c4c5000900c600e8ced19ce33dc67c82730b9a0e6200fc2270daa25f432e8c6f18661c046e8401d897a0012009c001007a007a002c0631fe212fc7874001815e0014000833706d601f2002c0af000a007400083370062011c03f836b06d212d40098ccb1c323dd46f2401380fe004c65e8ccd00ee3322009c07f096a08b40ad801280030004032801d809a001600280af003a0cdc1b582ba803b00140008db4800b02bc002803b066e0dac00e8047866e0e24153823305fa102a00ec01d16c100ee000827a800b02bc2a08093008e0fe419b835706d60da40028031012a00ec2a0809700a1025600e8b5e80a301447a980951c662d6c71a818d09b5025604a8ce5194e33747cb8ce080a3248c7308f6480630cdc1fc803108f210bc4cd4031805602740188f250692014204bc03707b6097a04ac541029e02946ad4005800a086a049c00115290246261899c810309d40a54077844a3bea031c4c31fe1017e1118efa807f25cc777402f81323be2005d0011d010006005802f015e0214031800108623caa017c02f004300845478017186900860108298805f002c04b802f007e008400a8aa4807f25bc606403380ee0202017c00b010e00fc024802f00660e9201fc51f013e10fc5d8402f810e01240178033804200545708091159d00be0178f0b012500be62c8c4b07023f02005c0330016082c019800b007e030c247851d005e0f5c01383b112cd009e4b98094801714741ff848f162e002c013800100bd02be7b98570806702bc0194095812a2bf2019c033010f021c1158a6c810f005c00a8b7c80fb01f404340a99ff233a2035cae9002a313202ecaf7002a317201dc06b02ea00ea01fc97300b900ce019810f007e02a4059cf91154902a619e8d1d004224d460f403f816a32e2019c03f016602a46f18de71bca0e040d78033130d02a605480b3816602dc05e8f751c3502f611183b1017a005456840bd9df6310a059c0bd016500fe01f8daf007e02a2061cfa10de100fe1b08967007e005c0108aa0807f008400e801714ba048c26082270186012401f81750ede25f2061c11d04e6109c0f640c184e23c6a05fc315053502be015809d080202fc23c80af077902fe015809d080203c423480be817b131425e84c11d4d02de25e84c11c3501765918015191d009e02e8026815f116c0778e5a814b39a47ef8e6a812b00546314063891e018a042c0850129028e2608342808f062c023403b891a00ec1f4850f05d2161a050c427040d01a6112897d1eaa0c9448b81fb03ea0ae40ae8344801b013403f800d1c0237240448ad880cb0a5c61d400d816e0134034897300ca30dc62184bd001a311c1128491009e245a006cc430922001c006804f03023102032c04d00ca15c204dc3810dc5019600a80b70142013403284230092026c0268ad115c2094c552406580ca02ba050c04d011b3e1c61e4069809a0304034808d18723e740518c42811b013406080b700d202844b9808d1bd2028c6f740a18142350c0368d4a8143108c03280a5017a02841be868b0d1e3cdc351830d12aa0eba05ec4910026384c0398e17040a0f345ff8dce815f0054248808115c22b7c25e8073135a2b8a052c491052237e46fb84bd00e626b46fd4069818225cc05b804d014a30e461b8c4307de01a2052c223009a02941f78df9009a03f46e340a5815e17d41d680a50179030605b804d187a37cc0118deb0182329470286d10c923c7c20c40c1809a30f40118deb1be602dc1118e050da218fc0a881a9083102e614c8c34816f013461a804d053102d6010896e80e7131c03940b38446050a03cc043002101360268017004201e454d401185de00a400840b1891a02c203cc0790d8502c619886ce8153005c13f40a3884624a2050c37d1299025e28f843113350256246851f06620c62049cc6d01230e041304065896e0192026c017151900d61c181af0099001e28d848f0069001628f843b0996001c5238355000a11841da408d92e632fa045ccc70ce2384a041c6c71995004e0098b5680ff020c26586bf00fe15c2044c1610d85021e599801b16f9020e03f808180260af45a0407f80ee132c35f8f7280fb00740108b3080f70e0c37140058a3e0da421d807b000e001203dc43b176a086c231850280f305044a84077802e008400e8a5c80eb132c21a89ae80e70dbc044406f87863da2036c37d097a135a034c37d131a0efc185406580ca3dea033c015184501961df8f470609017601b83ff0a3a01747954063806e0ffc28e805f8062119c206405d88ba103202dc02900d5009e1ff851d1e563bc419d40038006009a02cc00305b500f6001803c807f000c01f40578006035202ac0030d79014e001864e80a3000c189401180060042026c6e109f5012602480388097073c4938f428093005c0108a8680772fac17f8f7880730a2c610403787f2002a01ac00305da3e4a019c4fd0c7500be0158401169a266a007c30f1d650036247800108060c72005c175169a0432004cac7002a30a2002c51f06ee0dd41ed84cb203e140a001c009000a0134006800301ae04b472d4009800a1164232800d009a) (ReplayFast.packedGroup 5 0x30c46df8f5904e209bc6e183171a75009603f80c100163842011c28f1891007e046867f01650076046870f03e100661c18eb0802f3234022808f1779004e0098e1b097e3752009c4c30976373a005c08915cd0026568801518650016000808d002e3e2c000c00b0002001404e80088017001404e80128013000c0194005800202b400480050016007c0d94009800a0024005801f19f600645554009800a1a9401380010052002c246801d045a06a44c3863b0c7a247c37b8411003a009c0008029001612340028009003e40141f28eb91d6a06a44c3839b0c760f9c48f86d2803b002c00f80768013021406140058016008c002800919ee34cc0d4801d012234e200ec0850c3d00260028023001600040148009003a015c00f8063005d00760048085000200a40178057010a01f2004c01f16050016000802900ae009c011800b003a002400f8031004a00140898f68806300140374009804e008c005801d010a00c400486c7007d00c61f1804d0092029c04540278016009c00fc05b00010076000848d008d002e00586a50016007425f806b0352007c6818f8d1e462684555401f801600740358fd920b9007617c800b800200a402b802300a20074018800b000a007c6998f19044625fa00fc2ad012d002e0058023003a00c4026801f1c32014415680930b1a00dc0048a371b4201a46d24037809a163425086551f6602ec7008e1700d23832018cc6d002a2c0200ec023003a0134018401f87b6007c01b4031809219c4041401f817e041a00ec0510046007c00e803100ba00ea018c0311951017600e805d1d1e3a846b582730141017600e822508e6245c0ac8112803f008c005804d00ba374c0008075044a007c6768cf5097a025200fc04d000201d46e484bd003d01760008075054a12cc638804d00ba31a400a8afe80bb089430c891680470004014805700ba39947158d59055a09bc011800100ea2994727405d801601746538ccf19c609bc25f809919c214641ed805119ae019c67284270b32087c3478357014502661378f611971019e15280a719b9017680a805d097e0fac0338abe8017002c087800b0d76026403b800b1fb206ca04cc00b200639ba03bc60500170004014800b00ee33cc66f8d3300ae024e1128cb312fe09bc69a8f6901263f8a03bc0010052015c03b40959f7e304203bc00b00ee32d46718fb919ed01de0b7822501fa02a2005c077001501a62628068804725fc733400b800200a402b802f00a2002c15680230129025e4bf8f6904de36a2011c04d1bde00640118acb04de3da42628c92812b3564727826f14c9024e0008045071610ec7ea40778002))) (q (q (ReplayFast.packedGroup 4 0x2b7c04d8adc801719240308f7f01562d0a001c0af0dea000c005806d1b91002e007800a802730343388c30801f12fc2e7400b80ca000e0048017001636f46f1807f002601fc70d82711eca1b5448486a30be633243428bbb1886006c5ab836b1f0a000c10f83bf1a962d0c702400b8016003c6188b150565003e0058c31001636bc00b8009001e370c02082b2801f12fc138897f1eca3d4c0f581f903e612fc36a85f31b7628ec51c8f1d0356068c326866700362d3c1b59011043e0c846db8189001e08c2005c00b00fe008a005c009002e002c0108271035200cc1b590111f0a087c19083bf003e00742f682150475002e004807f0032384403f800a803302e40608008802f002400b80191bc5005e1b08009002e00840128b150065009603f84bf070e03046248e1504b608041cb897d0036088c1128b59199a3f4c70f8003091600d45de40178172002400b80199886081403f80131422386a00bc0b900322c5415d807f0352024400b4019804a12fc05c8027186236dc6df8dbb1b723d641cb86c1135a1404134826f0dc20fbc20d8d3b003232e40958baa804f009425f80b900fe009c0178c491c22382470a825b135a01ec3648f591a9a106c5de870d199900be017804f0d8500be13884bf1eb1009e0d480911c39009625f80b9004a) (ReplayFast.packedGroup 3 0x2c00c8acf00b62b74006801080330074005805b00f2005e00a8361001a30fa005c0030016000600081ba80170084005801900921c1c00f8fc500ca004e00d80088017023400f801d0032008c01c800b0006005461980130056005a005cad11512002c536401f815e00740028023003a007c0258064803f00a400180168017109425d8081035a002a00ec0030375006600180190042008c01981bb000a108402980b3001209c45f281f1015a006e19580868033000c03280190042021c011803306c206ec029805f0165006617880550042008c1b080b3002e3fa40148dc6802f02bc01980590375003e5678a6d15b2)) (q (ReplayFast.packedGroup 2 0x2b940e8803300e62b8a00ac033002a021c1b08053009e0e040d680b3005a01c200bc0090662005c536849f15be0a140194017866200cc00a8087050a127c6204011801601fc032400d8042002405784bf001a0074014800b00ea01240028065016209bc0088f1b159d00460198017007900360578043003a) (ReplayFast.packedGroup 1 0x832f06c1000602686f50006000401080af0022003400e800b0012005c0028007002a012413784230025001e002833d1512003c5678add000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25230 : (runProg 6 (evenMask 217) (s25230,get4 s25230 0) p25230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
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
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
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
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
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
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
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
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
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
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h68 h74 h82 h83 h85 h89 h111 h114 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u111 Z2472 111) 112)
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25230 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z4336,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1317,Z5550,Z1317,Z1317⟩,⟨Z2230,Z7157,Z2230,Z2230⟩,⟨Z3384,(R (R Z7542 u82 82) u119 119),Z3384,Z3384⟩⟩,⟨⟨Z349,Z4546,Z349,Z349⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6745 u68 68),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u113 Z2516 113),(R (R (R Z7244 u74 74) u89 89) u119 119),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3645,(R (R Z7648 u85 85) u119 119),Z3645,Z3645⟩⟩,⟨⟨Z669,Z4861,Z669,Z669⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R (R Z6825 u68 68) u85 85) u119 119),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z2841,(R Z7346 u89 89),Z2841,Z2841⟩,⟨Z3866,Z7781,Z3866,Z3866⟩⟩,⟨⟨Z1099,Z4991,Z1099,Z1099⟩,⟨Z1993,(R Z7046 u74 74),Z1993,Z1993⟩,⟨Z3087,(R Z7441 u89 89),Z3087,Z3087⟩,Z4118⟩⟩,⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4394,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1371,(R Z6119 u83 83),Z1371,Z1371⟩,⟨Z2312,(R (R Z7188 u74 74) u82 82),Z2312,Z2312⟩,⟨Z3451,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3451,Z3451⟩⟩,⟨⟨Z471,Z4598,Z471,Z471⟩,⟨(R u96 Z1548 96),(R (R Z6763 u68 68) u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7290 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3701,(R Z7677 u85 85),Z3701,Z3701⟩⟩,⟨⟨Z745,Z4926,Z745,Z745⟩,⟨Z1818,(R (R Z6844 u68 68) u119 119),Z1818,Z1818⟩,⟨Z2946,Z7376,Z2946,Z2946⟩,Z3885⟩,⟨⟨Z1151,Z5013,Z1151,Z1151⟩,⟨(R u48 Z2047 48),Z7074,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3141,(R Z7475 u119 119),Z3141,Z3141⟩,Z4182⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4444,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1418 32),(R Z6361 u82 82),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2341,(R (R Z7210 u74 74) u82 82),Z2341,Z2341⟩,⟨Z3517,(R (R Z7593 u83 83) u119 119),Z3517,Z3517⟩⟩,⟨⟨Z545,Z4682,Z545,Z545⟩,⟨(R u32 Z1580 32),(R (R Z6781 u68 68) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u49 Z2698 49),(R Z7311 u82 82),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3760,(R Z7700 u89 89),Z3760,Z3760⟩⟩,⟨⟨(R u2 Z895 2),Z4942,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6903 u74 74) u82 82),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2999,(R Z7401 u82 82),Z2999,Z2999⟩,Z4018⟩,⟨⟨(R u32 Z1206 32),Z5321,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2138,(R Z7097 u83 83),Z2138,Z2138⟩,⟨Z3202,(R (R Z7499 u82 82) u83 83),Z3202,Z3202⟩,Z4246⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4494,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1456 96),(R (R Z6717 u68 68) u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 (R u111 Z2432 111) 112),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3564,(R Z7626 u83 83),Z3564,Z3564⟩⟩,⟨⟨Z622,Z4741,Z622,Z622⟩,⟨(R u96 Z1644 96),(R (R (R Z6802 u68 68) u82 82) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2774,(R Z7329 u83 83),Z2774,Z2774⟩,⟨Z3820,(R (R Z7727 u89 89) u119 119),Z3820,Z3820⟩⟩,⟨⟨Z999,Z4969,Z999,Z999⟩,⟨Z1932,(R Z6969 u83 83),Z1932,Z1932⟩,⟨Z3046,(R (R Z7423 u85 85) u89 89),Z3046,Z3046⟩,Z4072⟩,⟨⟨(R u96 Z1245 96),Z5402,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R Z7117 u85 85),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨(R (R Z3259 u119 119) u128 128),(R (R Z7517 u82 82) u89 89),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4350,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1330,Z5592,Z1330,Z1330⟩,⟨(R Z2239 u108 108),(R Z7168 u119 119),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3394,(R Z7551 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z360,Z4562,Z360,Z360⟩,⟨(R u32 Z1520 32),(R (R (R Z6750 u68 68) u74 74) u82 82),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R u113 Z2521 113) u114 114),(R Z7251 u74 74),(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,⟨Z3656,(R Z7655 u85 85),Z3656,Z3656⟩⟩,⟨⟨Z693,Z4905,Z693,Z693⟩,⟨Z1770,(R (R Z6830 u68 68) u89 89),Z1770,Z1770⟩,⟨Z2866,(R Z7350 u89 89),Z2866,Z2866⟩,⟨Z3872,Z7801,Z3872,Z3872⟩⟩,⟨⟨Z1104,Z4996,Z1104,Z1104⟩,⟨(R u111 Z2014 111),(R Z7054 u82 82),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7446,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4410,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1377,(R Z6155 u119 119),Z1377,Z1377⟩,⟨(R Z2316 u47 47),(R Z7194 u74 74),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3458,(R (R Z7571 u83 83) u85 85),Z3458,Z3458⟩⟩,⟨⟨Z475,Z4626,Z475,Z475⟩,⟨(R u96 Z1558 96),(R (R Z6767 u68 68) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2674,(R Z7295 u85 85),Z2674,Z2674⟩,⟨Z3707,(R Z7687 u85 85),Z3707,Z3707⟩⟩,⟨⟨(R Z749 u47 47),Z4930,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1825,(R Z6855 u68 68),Z1825,Z1825⟩,⟨Z2965,Z7381,Z2965,Z2965⟩,Z3978⟩,⟨⟨Z1161,Z5033,Z1161,Z1161⟩,⟨Z2084,Z7081,Z2084,Z2084⟩,⟨Z3154,(R Z7485 u119 119),Z3154,Z3154⟩,Z4198⟩⟩,⟨⟨⟨Z247,Z4452,Z247,Z247⟩,⟨(R u32 Z1425 32),(R Z6377 u82 82),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2351 48),(R (R Z7214 u74 74) u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3524,(R (R Z7601 u83 83) u119 119),Z3524,Z3524⟩⟩,⟨⟨Z564,Z4706,Z564,Z564⟩,⟨(R u96 Z1600 96),(R Z6787 u68 68),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2713 113),(R (R Z7316 u82 82) u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3764,(R Z7704 u89 89),Z3764,Z3764⟩⟩,⟨⟨Z941,Z4946,Z941,Z941⟩,⟨Z1901,(R Z6934 u85 85),Z1901,Z1901⟩,⟨Z3018,(R Z7405 u82 82),Z3018,Z3018⟩,Z4034⟩,⟨⟨(R u32 Z1216 32),Z5343,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2144,(R Z7101 u83 83),Z2144,Z2144⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R Z7504 u82 82) u85 85),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩,Z4258⟩⟩,⟨⟨⟨Z308,Z4506,Z308,Z308⟩,⟨Z1466,(R (R Z6731 u68 68) u74 74),Z1466,Z1466⟩,⟨(R u112 (R u111 Z2436 111) 112),(R (R Z7232 u74 74) u85 85),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3589,(R Z7630 u83 83),Z3589,Z3589⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4786,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1652 96),(R (R (R Z6807 u68 68) u83 83) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2781 u114 114),(R Z7333 u85 85),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3826,Z7733,Z3826,Z3826⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4973,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1956,(R Z6980 u85 85),Z1956,Z1956⟩,⟨Z3050,(R Z7427 u85 85),Z3050,Z3050⟩,Z4080⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5422,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2192,(R Z7126 u89 89),Z2192,Z2192⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7522 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4366,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5721,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2253 48),(R (R Z7176 u74 74) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3427,(R Z7556 u82 82),Z3427,Z3427⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z4570,(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨(R u32 Z1530 32),(R (R Z6754 u68 68) u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2628,(R Z7262 u74 74),Z2628,Z2628⟩,⟨Z3668,(R Z7662 u85 85),Z3668,Z3668⟩⟩,⟨⟨Z705,Z4910,Z705,Z705⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z6835 u68 68) u89 89) u119 119),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R (R Z2891 u104 104) u119 119) u128 128),Z7359,(R (R (R Z2891 u104 104) u119 119) u128 128),(R (R (R Z2891 u104 104) u119 119) u128 128)⟩,⟨Z3877,Z7817,Z3877,Z3877⟩⟩,⟨⟨Z1137,Z5001,Z1137,Z1137⟩,⟨(R (R Z2026 u104 104) u119 119),Z7058,(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,⟨Z3109,Z7454,Z3109,Z3109⟩,Z4146⟩⟩,⟨⟨⟨(R u2 Z153 2),Z4424,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨Z1385,(R (R Z6191 u74 74) u89 89),Z1385,Z1385⟩,⟨(R u111 Z2333 111),(R (R (R Z7202 u74 74) u82 82) u83 83),(R u111 Z2333 111),(R u111 Z2333 111)⟩,⟨Z3464,(R (R Z7581 u83 83) u89 89),Z3464,Z3464⟩⟩,⟨⟨Z512,Z4642,Z512,Z512⟩,⟨Z1572,(R Z6771 u68 68),Z1572,Z1572⟩,⟨(R Z2678 u114 114),Z7300,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3719,(R Z7691 u89 89),Z3719,Z3719⟩⟩,⟨⟨(R u111 Z766 111),Z4934,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1847,(R Z6884 u74 74),Z1847,Z1847⟩,⟨Z2985,(R Z7392 u119 119),Z2985,Z2985⟩,Z3990⟩,⟨⟨Z1172,Z5150,Z1172,Z1172⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7085 u82 82),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3158,(R (R Z7491 u82 82) u83 83),Z3158,Z3158⟩,Z4212⟩⟩,⟨⟨⟨Z263,Z4466,Z263,Z263⟩,⟨(R u32 Z1432 32),(R (R Z6433 u83 83) u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2361 48),(R (R Z7218 u74 74) u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3540,(R Z7611 u83 83),Z3540,Z3540⟩⟩,⟨⟨Z590,Z4726,Z590,Z590⟩,⟨(R u96 Z1604 96),(R (R (R Z6794 u68 68) u82 82) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2749,(R (R Z7321 u83 83) u89 89),Z2749,Z2749⟩,⟨Z3771,(R Z7710 u89 89),Z3771,Z3771⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4950,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1920,(R (R Z6948 u82 82) u89 89),Z1920,Z1920⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7413 u83 83),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4054⟩,⟨⟨(R u96 Z1229 96),Z5354,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2155,(R (R Z7107 u85 85) u89 89),Z2155,Z2155⟩,⟨Z3233,(R (R Z7509 u82 82) u85 85),Z3233,Z3233⟩,Z4266⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4518,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1484,(R (R Z6736 u68 68) u85 85),Z1484,Z1484⟩,⟨(R u48 Z2464 48),(R (R Z7236 u74 74) u85 85),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3614,(R (R Z7634 u85 85) u89 89),Z3614,Z3614⟩⟩,⟨⟨Z652,Z4798,Z652,Z652⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6812 u68 68) u83 83),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2795,(R Z7337 u85 85),Z2795,Z2795⟩,⟨Z3842,Z7747,Z3842,Z3842⟩⟩,⟨⟨Z1044,Z4977,Z1044,Z1044⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6991 u89 89),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3060,(R Z7432 u85 85),Z3060,Z3060⟩,Z4090⟩,⟨⟨Z1309,Z5445,Z1309,Z1309⟩,⟨Z2205,(R Z7141 u119 119),Z2205,Z2205⟩,⟨Z3324,(R Z7528 u82 82),Z3324,Z3324⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4382,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1363,(R (R Z5977 u68 68) u83 83),Z1363,Z1363⟩,⟨(R u48 Z2261 48),(R Z7181 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3436,(R (R Z7562 u82 82) u119 119),Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u104 104),Z4586,(R (R (R Z405 u68 68) u80 80) u104 104),(R (R (R Z405 u68 68) u80 80) u104 104)⟩,⟨(R u32 Z1534 32),(R (R Z6758 u68 68) u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2648,(R Z7277 u74 74),Z2648,Z2648⟩,⟨Z3677,(R (R Z7669 u85 85) u119 119),Z3677,Z3677⟩⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z4922,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨Z1812,(R Z6839 u68 68),Z1812,Z1812⟩,⟨(R u113 Z2927 113),Z7370,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3881,(R Z7851 u119 119),Z3881,Z3881⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5009,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u48 Z2039 48),Z7066,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3130 u57 57),Z7467,(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4162⟩⟩,⟨⟨⟨Z160,Z4434,Z160,Z160⟩,⟨(R (R Z1410 u83 83) u89 89),(R (R Z6349 u82 82) u83 83),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u111 Z2337 111),(R (R Z7206 u74 74) u82 82),(R u111 Z2337 111),(R u111 Z2337 111)⟩,⟨Z3500,(R (R Z7585 u83 83) u89 89),Z3500,Z3500⟩⟩,⟨⟨Z531,Z4666,Z531,Z531⟩,⟨(R u32 Z1576 32),(R Z6777 u68 68),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u49 Z2688 49),(R (R Z7307 u82 82) u83 83),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3739,(R Z7696 u89 89),Z3739,Z3739⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4938,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z6890 u89 89),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R Z2994 u114 114),Z7397,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4006⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5271,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2133,(R Z7090 u82 82),Z2133,Z2133⟩,⟨Z3181,(R (R Z7495 u82 82) u83 83),Z3181,Z3181⟩,Z4230⟩⟩,⟨⟨⟨Z289,Z4478,Z289,Z289⟩,⟨(R u96 Z1446 96),(R Z6553 u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R (R (R Z7223 u74 74) u83 83) u119 119),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3559,(R Z7616 u83 83),Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4736,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1624,(R (R Z6798 u68 68) u82 82),Z1624,Z1624⟩,⟨(R Z2756 u50 50),(R Z7325 u83 83),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3794,(R Z7717 u89 89),Z3794,Z3794⟩⟩,⟨⟨Z993,Z4956,Z993,Z993⟩,⟨Z1925,(R Z6958 u82 82),Z1925,Z1925⟩,⟨Z3033,(R (R Z7419 u83 83) u119 119),Z3033,Z3033⟩,Z4064⟩,⟨⟨(R u96 Z1238 96),Z5381,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2162,(R Z7112 u85 85),Z2162,Z2162⟩,⟨(R u111 Z3249 111),(R (R Z7513 u82 82) u89 89),(R u111 Z3249 111),(R u111 Z3249 111)⟩,Z4274⟩⟩,⟨⟨⟨Z336,Z4534,Z336,Z336⟩,⟨Z1490,(R Z6740 u68 68),Z1490,Z1490⟩,⟨(R u113 Z2512 113),(R (R Z7240 u74 74) u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3618,(R (R (R Z7639 u85 85) u89 89) u119 119),Z3618,Z3618⟩⟩,⟨⟨Z665,Z4817,Z665,Z665⟩,⟨(R u2 Z1725 2),(R (R Z6817 u68 68) u83 83),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R Z2809 u51 51),(R Z7342 u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3859,(R Z7764 u119 119),Z3859,Z3859⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4983,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1977,(R Z7027 u119 119),Z1977,Z1977⟩,⟨Z3077,(R Z7436 u89 89),Z3077,Z3077⟩,Z4102⟩,⟨⟨Z1313,Z5512,Z1313,Z1313⟩,⟨(R u111 Z2226 111),Z7150,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3335,(R (R Z7535 u82 82) u119 119),Z3335,Z3335⟩,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4338,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1327,Z5588,Z1327,Z1327⟩,⟨(R u111 Z2232 111),(R Z7159 u119 119),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3385,(R Z7545 u82 82),Z3385,Z3385⟩⟩,⟨⟨Z352,Z4550,Z352,Z352⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6747 u68 68),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u113 Z2517 113),(R (R Z7245 u74 74) u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3649,(R Z7649 u85 85),Z3649,Z3649⟩⟩,⟨⟨Z670,Z4862,Z670,Z670⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z6827 u68 68) u85 85),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨Z2843,(R Z7347 u89 89),Z2843,Z2843⟩,⟨Z3868,(R Z7783 u119 119),Z3868,Z3868⟩⟩,⟨⟨Z1100,Z4992,Z1100,Z1100⟩,⟨Z1996,(R (R Z7049 u74 74) u119 119),Z1996,Z1996⟩,⟨Z3093,(R Z7442 u89 89),Z3093,Z3093⟩,Z4122⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4398,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1374,(R Z6123 u85 85),Z1374,Z1374⟩,⟨Z2313,(R (R Z7189 u74 74) u83 83),Z2313,Z2313⟩,⟨Z3452,(R (R Z7568 u83 83) u85 85),Z3452,Z3452⟩⟩,⟨⟨Z472,Z4606,Z472,Z472⟩,⟨(R u96 Z1549 96),(R Z6764 u68 68),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2671,(R Z7291 u74 74),Z2671,Z2671⟩,⟨Z3703,(R (R Z7678 u85 85) u119 119),Z3703,Z3703⟩⟩,⟨⟨(R Z746 u47 47),Z4927,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨Z1820,(R Z6847 u68 68),Z1820,Z1820⟩,⟨Z2958,Z7378,Z2958,Z2958⟩,Z3886⟩,⟨⟨Z1152,Z5014,Z1152,Z1152⟩,⟨(R u48 Z2048 48),Z7075,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3147,Z7482,Z3147,Z3147⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4446,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1419 32),(R Z6363 u82 82),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2346 u110 110),(R (R (R Z7211 u74 74) u82 82) u119 119),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3519,(R Z7594 u83 83),Z3519,Z3519⟩⟩,⟨⟨Z559,Z4686,Z559,Z559⟩,⟨(R u32 Z1581 32),(R (R Z6782 u68 68) u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u49 Z2699 49),(R Z7313 u82 82),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3761,(R (R Z7701 u89 89) u119 119),Z3761,Z3761⟩⟩,⟨⟨(R u2 Z897 2),Z4943,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6904 u74 74) u83 83),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z3005,(R Z7402 u82 82),Z3005,Z3005⟩,Z4022⟩,⟨⟨(R u32 Z1210 32),Z5326,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2140,(R Z7098 u83 83),Z2140,Z2140⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7500 u82 82) u83 83),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩,Z4250⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4496,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1457 96),(R (R Z6718 u68 68) u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R (R Z7228 u74 74) u85 85),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3566,(R (R Z7627 u83 83) u119 119),Z3566,Z3566⟩⟩,⟨⟨Z628,Z4742,Z628,Z628⟩,⟨(R u96 Z1645 96),(R (R Z6803 u68 68) u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2775,(R Z7330 u83 83),Z2775,Z2775⟩,⟨Z3821,(R (R Z7728 u89 89) u119 119),Z3821,Z3821⟩⟩,⟨⟨Z1005,Z4970,Z1005,Z1005⟩,⟨Z1934,(R (R Z6971 u85 85) u89 89),Z1934,Z1934⟩,⟨Z3047,(R Z7424 u85 85),Z3047,Z3047⟩,Z4074⟩,⟨⟨(R u96 Z1247 96),Z5407,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z7119 u89 89),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7518 u82 82) u89 89) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4354,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1333,Z5665,Z1333,Z1333⟩,⟨(R u48 Z2243 48),(R Z7169 u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3395,(R Z7552 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z377,Z4564,Z377,Z377⟩,⟨(R u32 Z1521 32),(R (R (R Z6751 u68 68) u74 74) u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2603 113),(R (R Z7253 u74 74) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3663,(R Z7659 u85 85),Z3663,Z3663⟩⟩,⟨⟨Z694,Z4907,Z694,Z694⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6831 u68 68) u89 89),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2879,(R Z7351 u89 89),Z2879,Z2879⟩,⟨Z3873,(R Z7808 u119 119),Z3873,Z3873⟩⟩,⟨⟨Z1105,Z4997,Z1105,Z1105⟩,⟨Z2016,(R Z7055 u83 83),Z2016,Z2016⟩,⟨(R (R Z3104 u108 108) u128 128),Z7451,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4414,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1378,Z6159,Z1378,Z1378⟩,⟨(R Z2318 u47 47),(R Z7199 u74 74),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3460,(R (R (R Z7574 u83 83) u85 85) u119 119),Z3460,Z3460⟩⟩,⟨⟨(R u2 Z477 2),Z4630,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u96 Z1559 96),(R (R Z6768 u68 68) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2675 u114 114),(R Z7296 u89 89),(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3708,(R Z7688 u89 89),Z3708,Z3708⟩⟩,⟨⟨Z761,Z4931,Z761,Z761⟩,⟨Z1828,(R (R Z6870 u68 68) u119 119),Z1828,Z1828⟩,⟨(R (R Z2970 u50 50) u57 57),Z7382,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3982⟩,⟨⟨Z1163,Z5035,Z1163,Z1163⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7082 u82 82) u83 83),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3155,Z7488,Z3155,Z3155⟩,Z4202⟩⟩,⟨⟨⟨(R u2 Z259 2),Z4454,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R u32 Z1426 32),(R (R Z6385 u82 82) u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2352 48),(R (R (R Z7215 u74 74) u83 83) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3525,(R Z7603 u83 83),Z3525,Z3525⟩⟩,⟨⟨Z565,Z4710,Z565,Z565⟩,⟨(R u96 Z1601 96),(R (R Z6789 u68 68) u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2724 113),(R Z7318 u82 82),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3765,(R Z7705 u89 89),Z3765,Z3765⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4947,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1911,(R Z6935 u89 89),Z1911,Z1911⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7407 u82 82) u119 119),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4042⟩,⟨⟨(R u32 Z1218 32),Z5345,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2145,(R (R Z7103 u83 83) u119 119),Z2145,Z2145⟩,⟨Z3211,(R (R Z7505 u82 82) u85 85),Z3211,Z3211⟩,Z4260⟩⟩,⟨⟨⟨Z309,Z4510,Z309,Z309⟩,⟨Z1474,(R Z6732 u68 68),Z1474,Z1474⟩,⟨(R u112 (R u111 Z2437 111) 112),(R (R Z7233 u74 74) u85 85),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3595,(R Z7631 u83 83),Z3595,Z3595⟩⟩,⟨⟨Z647,Z4789,Z647,Z647⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z6808 u68 68) u83 83),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z2782 u114 114),(R Z7334 u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3829,(R Z7737 u119 119),Z3829,Z3829⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),Z4974,(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,⟨Z1957,(R Z6981 u85 85),Z1957,Z1957⟩,⟨Z3051,(R Z7428 u85 85),Z3051,Z3051⟩,Z4082⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5424,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2193,Z7128,Z2193,Z2193⟩,⟨Z3318,(R Z7524 u82 82),Z3318,Z3318⟩,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4370,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5723,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2254 48),(R (R Z7177 u74 74) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3432,(R (R Z7557 u82 82) u119 119),Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),Z4574,(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨(R u32 Z1531 32),(R (R Z6755 u68 68) u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2645,(R (R Z7268 u74 74) u119 119),Z2645,Z2645⟩,⟨Z3670,(R (R Z7663 u85 85) u119 119),Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z4911,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨Z1798,(R (R Z6836 u68 68) u89 89),Z1798,Z1798⟩,⟨(R (R Z2892 u104 104) u128 128),Z7360,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩,⟨Z3878,(R Z7828 u119 119),Z3878,Z3878⟩⟩,⟨⟨Z1141,Z5002,Z1141,Z1141⟩,⟨(R u48 Z2032 48),Z7059,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3115,Z7459,Z3115,Z3115⟩,Z4150⟩⟩,⟨⟨⟨(R u2 Z154 2),Z4426,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨Z1405,Z6285,Z1405,Z1405⟩,⟨(R u111 Z2334 111),(R (R (R Z7203 u74 74) u82 82) u85 85),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3465,(R (R Z7582 u83 83) u89 89),Z3465,Z3465⟩⟩,⟨⟨Z518,Z4646,Z518,Z518⟩,⟨(R u32 Z1573 32),(R Z6773 u68 68),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u49 Z2682 49),(R Z7303 u119 119),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3733,(R Z7692 u89 89),Z3733,Z3733⟩⟩,⟨⟨(R u111 Z768 111),Z4935,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6887 u82 82),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2988,(R Z7393 u119 119),Z2988,Z2988⟩,Z3994⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5235,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2110,(R Z7086 u82 82),Z2110,Z2110⟩,⟨Z3163,(R (R Z7492 u82 82) u83 83),Z3163,Z3163⟩,Z4214⟩⟩,⟨⟨⟨Z267,Z4470,Z267,Z267⟩,⟨(R u96 Z1440 96),(R Z6525 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2362 48),(R (R Z7219 u74 74) u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3553,(R Z7613 u83 83),Z3553,Z3553⟩⟩,⟨⟨Z591,Z4730,Z591,Z591⟩,⟨(R u96 Z1605 96),(R (R (R Z6795 u68 68) u82 82) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2750,(R Z7322 u83 83),Z2750,Z2750⟩,⟨Z3773,(R Z7711 u89 89),Z3773,Z3773⟩⟩,⟨⟨Z989,Z4951,Z989,Z989⟩,⟨Z1922,(R Z6950 u82 82),Z1922,Z1922⟩,⟨Z3030,(R Z7414 u83 83),Z3030,Z3030⟩,Z4058⟩,⟨⟨(R u96 Z1232 96),Z5356,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2156,(R Z7108 u85 85),Z2156,Z2156⟩,⟨(R Z3234 u47 47),(R (R Z7510 u82 82) u85 85),(R Z3234 u47 47),(R Z3234 u47 47)⟩,Z4268⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4522,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1485,(R (R Z6737 u68 68) u89 89),Z1485,Z1485⟩,⟨(R u48 (R Z2471 u47 47) 48),(R (R Z7237 u74 74) u85 85),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,⟨Z3615,(R (R Z7635 u85 85) u89 89),Z3615,Z3615⟩⟩,⟨⟨Z654,Z4801,Z654,Z654⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6814 u68 68) u83 83) u119 119),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2796,(R (R Z7339 u85 85) u119 119),Z2796,Z2796⟩,⟨Z3852,Z7753,Z3852,Z3852⟩⟩,⟨⟨Z1046,Z4978,Z1046,Z1046⟩,⟨(R (R Z1972 u104 104) u110 110),Z7004,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3061,(R Z7433 u85 85),Z3061,Z3061⟩,Z4094⟩,⟨⟨Z1310,Z5447,Z1310,Z1310⟩,⟨Z2209,Z7143,Z2209,Z2209⟩,⟨Z3328,(R Z7532 u82 82),Z3328,Z3328⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4384,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1368,(R (R Z5981 u68 68) u85 85),Z1368,Z1368⟩,⟨Z2295,(R (R Z7184 u74 74) u119 119),Z2295,Z2295⟩,⟨Z3439,(R (R Z7563 u82 82) u119 119),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z443 65),Z4588,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1535 32),(R (R (R Z6760 u68 68) u74 74) u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7280 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3680,(R Z7670 u85 85),Z3680,Z3680⟩⟩,⟨⟨Z724,Z4923,Z724,Z724⟩,⟨Z1814,(R Z6840 u68 68),Z1814,Z1814⟩,⟨(R u113 Z2930 113),Z7372,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3882⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5010,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u48 Z2041 48),(R Z7069 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3131 u57 57),(R Z7470 u119 119),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4164⟩⟩,⟨⟨⟨Z161,Z4436,Z161,Z161⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z6351 u82 82) u83 83),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2338,(R (R Z7207 u74 74) u82 82),Z2338,Z2338⟩,⟨Z3501,(R (R Z7586 u83 83) u89 89),Z3501,Z3501⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4670,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),(R Z6778 u68 68),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u49 Z2692 49),(R (R Z7308 u82 82) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3756,(R Z7697 u89 89),Z3756,Z3756⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4939,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z6896,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨(R Z2996 u114 114),(R (R Z7398 u82 82) u83 83),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4010⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z5315,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z2134,(R (R Z7091 u82 82) u119 119),Z2134,Z2134⟩,⟨Z3182,(R (R Z7496 u82 82) u83 83),Z3182,Z3182⟩,Z4234⟩⟩,⟨⟨⟨Z293,Z4482,Z293,Z293⟩,⟨(R u96 Z1450 96),(R Z6713 u68 68),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R (R Z7224 u74 74) u83 83),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3560,(R Z7617 u83 83),Z3560,Z3560⟩⟩,⟨⟨(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108),Z4737,(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108),(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1632 32),(R (R Z6799 u68 68) u82 82),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2757 u50 50),(R Z7326 u83 83),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3799,(R Z7720 u89 89),Z3799,Z3799⟩⟩,⟨⟨Z995,Z4966,Z995,Z995⟩,⟨Z1927,(R (R Z6960 u83 83) u89 89),Z1927,Z1927⟩,⟨Z3034,(R Z7420 u83 83),Z3034,Z3034⟩,Z4066⟩,⟨⟨(R u96 Z1241 96),Z5384,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2170,(R Z7113 u85 85),Z2170,Z2170⟩,⟨Z3250,(R (R Z7514 u82 82) u89 89),Z3250,Z3250⟩,Z4276⟩⟩,⟨⟨⟨Z346,Z4536,Z346,Z346⟩,⟨Z1502,(R Z6741 u68 68),Z1502,Z1502⟩,⟨(R u113 Z2513 113),(R (R Z7241 u74 74) u89 89),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3619,(R (R Z7640 u85 85) u89 89),Z3619,Z3619⟩⟩,⟨⟨Z666,Z4826,Z666,Z666⟩,⟨(R u2 Z1727 2),(R (R (R Z6818 u68 68) u85 85) u89 89),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R Z2810 u51 51),(R Z7343 u89 89),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3860,Z7769,Z3860,Z3860⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4985,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1980,Z7029,Z1980,Z1980⟩,⟨Z3078,(R Z7437 u89 89),Z3078,Z3078⟩,Z4106⟩,⟨⟨Z1314,Z5514,Z1314,Z1314⟩,⟨(R u111 Z2227 111),Z7151,(R u111 Z2227 111),(R u111 Z2227 111)⟩,⟨Z3337,(R Z7536 u82 82),Z3337,Z3337⟩,Z4330⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4344,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1328,Z5589,Z1328,Z1328⟩,⟨(R u111 Z2233 111),(R Z7163 u119 119),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3388,(R (R Z7548 u82 82) u119 119),Z3388,Z3388⟩⟩,⟨⟨Z353,Z4554,Z353,Z353⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z6748 u68 68) u74 74),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u113 Z2518 113),(R (R Z7247 u74 74) u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3651,(R Z7650 u85 85),Z3651,Z3651⟩⟩,⟨⟨Z671,Z4867,Z671,Z671⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z6828 u68 68) u85 85),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2864,(R Z7348 u89 89),Z2864,Z2864⟩,⟨Z3869,(R Z7792 u119 119),Z3869,Z3869⟩⟩,⟨⟨Z1101,Z4993,Z1101,Z1101⟩,⟨(R Z1999 u47 47),(R Z7050 u74 74),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7444,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩,Z4126⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4402,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1375,(R Z6127 u89 89),Z1375,Z1375⟩,⟨Z2314,(R (R Z7190 u74 74) u85 85),Z2314,Z2314⟩,⟨Z3454,(R (R Z7569 u83 83) u85 85),Z3454,Z3454⟩⟩,⟨⟨(R u2 Z473 2),Z4614,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u96 Z1556 96),(R (R Z6765 u68 68) u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2672,(R Z7293 u82 82),Z2672,Z2672⟩,⟨Z3704,(R Z7681 u85 85),Z3704,Z3704⟩⟩,⟨⟨(R Z747 u47 47),Z4928,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1821,(R Z6848 u68 68),Z1821,Z1821⟩,⟨Z2959,(R Z7379 u119 119),Z2959,Z2959⟩,Z3974⟩,⟨⟨Z1159,Z5015,Z1159,Z1159⟩,⟨(R u48 Z2050 48),(R Z7078 u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3152,(R Z7483 u119 119),Z3152,Z3152⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4448,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1420 32),(R Z6365 u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2349 48),(R (R Z7212 u74 74) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3521,(R Z7595 u83 83),Z3521,Z3521⟩⟩,⟨⟨Z560,Z4690,Z560,Z560⟩,⟨(R u32 Z1582 32),(R Z6783 u68 68),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u49 Z2700 49),(R Z7314 u82 82),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3762,(R Z7702 u89 89),Z3762,Z3762⟩⟩,⟨⟨(R u2 Z900 2),Z4944,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6906 u74 74) u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z3006,(R Z7403 u82 82),Z3006,Z3006⟩,Z4024⟩,⟨⟨(R u32 Z1212 32),Z5340,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2141,(R Z7099 u83 83),Z2141,Z2141⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R (R Z7501 u82 82) u85 85) u89 89),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4254⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4498,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1458 96),(R Z6721 u68 68),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 (R u111 Z2434 111) 112),(R (R Z7230 u74 74) u85 85),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3572,(R (R Z7628 u83 83) u119 119),Z3572,Z3572⟩⟩,⟨⟨Z634,Z4743,Z634,Z634⟩,⟨(R u96 Z1648 96),(R (R Z6804 u68 68) u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2776,(R Z7331 u83 83),Z2776,Z2776⟩,⟨Z3822,(R Z7730 u89 89),Z3822,Z3822⟩⟩,⟨⟨Z1009,Z4971,Z1009,Z1009⟩,⟨Z1945,(R Z6973 u85 85),Z1945,Z1945⟩,⟨Z3048,(R Z7425 u85 85),Z3048,Z3048⟩,Z4076⟩,⟨⟨Z1250,Z5416,Z1250,Z1250⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R Z7120 u89 89),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7520 u82 82) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4358,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5666,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2248 48),(R (R Z7174 u74 74) u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3397,(R (R Z7553 u82 82) u119 119),Z3397,Z3397⟩⟩,⟨⟨Z378,Z4566,Z378,Z378⟩,⟨(R u32 Z1522 32),(R (R (R Z6752 u68 68) u74 74) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2604 113),(R Z7255 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3665,(R Z7660 u85 85),Z3665,Z3665⟩⟩,⟨⟨Z695,Z4908,Z695,Z695⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6832 u68 68) u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R (R Z2887 u104 104) u119 119) u128 128),Z7353,(R (R (R Z2887 u104 104) u119 119) u128 128),(R (R (R Z2887 u104 104) u119 119) u128 128)⟩,⟨Z3874,(R Z7813 u119 119),Z3874,Z3874⟩⟩,⟨⟨Z1114,Z4999,Z1114,Z1114⟩,⟨(R u111 Z2018 111),(R Z7056 u85 85),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z3105,Z7452,Z3105,Z3105⟩,Z4138⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4418,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1380,(R (R Z6177 u74 74) u82 82),Z1380,Z1380⟩,⟨(R Z2319 u47 47),(R Z7200 u74 74),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3462,(R (R Z7578 u83 83) u89 89),Z3462,Z3462⟩⟩,⟨⟨Z478,Z4634,Z478,Z478⟩,⟨(R u96 Z1560 96),(R Z6769 u68 68),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2676 u114 114),Z7298,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3715,(R Z7689 u89 89),Z3715,Z3715⟩⟩,⟨⟨(R u111 Z763 111),Z4932,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1834,(R Z6871 u68 68),Z1834,Z1834⟩,⟨Z2973,(R Z7388 u119 119),Z2973,Z2973⟩,Z3986⟩,⟨⟨Z1164,Z5044,Z1164,Z1164⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7083 u82 82) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3156,(R (R (R Z7489 u82 82) u83 83) u85 85),Z3156,Z3156⟩,Z4206⟩⟩,⟨⟨⟨Z261,Z4458,Z261,Z261⟩,⟨(R u32 Z1430 32),(R Z6393 u82 82),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2359 48),(R (R (R Z7216 u74 74) u83 83) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3528,(R Z7605 u83 83),Z3528,Z3528⟩⟩,⟨⟨Z567,Z4714,Z567,Z567⟩,⟨(R u96 Z1602 96),(R Z6792 u68 68),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2734,(R Z7319 u82 82),Z2734,Z2734⟩,⟨Z3767,(R (R Z7708 u89 89) u119 119),Z3767,Z3767⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4948,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1918,Z6945,Z1918,Z1918⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7410 u82 82),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4046⟩,⟨⟨(R u32 Z1219 32),Z5346,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2146,(R Z7104 u83 83),Z2146,Z2146⟩,⟨Z3222,(R (R Z7506 u82 82) u85 85),Z3222,Z3222⟩,Z4262⟩⟩,⟨⟨⟨Z310,Z4514,Z310,Z310⟩,⟨Z1477,(R (R Z6734 u68 68) u82 82),Z1477,Z1477⟩,⟨(R u111 Z2453 111),(R (R (R Z7234 u74 74) u85 85) u119 119),(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3596,(R Z7632 u83 83),Z3596,Z3596⟩⟩,⟨⟨Z648,Z4790,Z648,Z648⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6809 u68 68) u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2783 u114 114),(R Z7335 u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3830,Z7741,Z3830,Z3830⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),Z4975,(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,⟨Z1960,(R Z6987 u89 89),Z1960,Z1960⟩,⟨Z3052,(R Z7429 u85 85),Z3052,Z3052⟩,Z4084⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5432,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2203,(R Z7133 u119 119),Z2203,Z2203⟩,⟨Z3320,(R Z7525 u82 82),Z3320,Z3320⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4374,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1360,Z5768,Z1360,Z1360⟩,⟨(R u48 Z2255 48),(R Z7178 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3433,(R Z7560 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4578,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1532 32),(R (R Z6756 u68 68) u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2646,(R Z7273 u74 74),Z2646,Z2646⟩,⟨Z3672,(R Z7665 u85 85),Z3672,Z3672⟩⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z4913,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨Z1799,(R (R Z6837 u68 68) u89 89),Z1799,Z1799⟩,⟨(R u113 Z2921 113),Z7364,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3879,Z7832,Z3879,Z3879⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5004,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2035 48),Z7060,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3120,Z7460,Z3120,Z3120⟩,Z4154⟩⟩,⟨⟨⟨Z158,Z4430,Z158,Z158⟩,⟨(R (R Z1407 u83 83) u89 89),Z6287,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u111 Z2335 111),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u111 Z2335 111),(R u111 Z2335 111)⟩,⟨Z3467,(R (R Z7583 u83 83) u89 89),Z3467,Z3467⟩⟩,⟨⟨Z519,Z4650,Z519,Z519⟩,⟨(R u32 Z1574 32),(R (R Z6775 u68 68) u119 119),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u49 Z2686 49),Z7305,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3735,(R (R Z7693 u89 89) u119 119),Z3735,Z3735⟩⟩,⟨⟨(R Z771 u80 80),Z4936,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z6888 u83 83),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2991,(R Z7394 u119 119),Z2991,Z2991⟩,Z3998⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5241,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z2130,(R Z7088 u82 82),Z2130,Z2130⟩,⟨Z3165,(R (R Z7493 u82 82) u83 83),Z3165,Z3165⟩,Z4222⟩⟩,⟨⟨⟨Z287,Z4474,Z287,Z287⟩,⟨(R u96 Z1444 96),Z6533,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2363 48),(R (R Z7220 u74 74) u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3555,(R (R Z7614 u83 83) u119 119),Z3555,Z3555⟩⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),Z4734,(R (R (R Z612 u68 68) u74 74) u80 80),(R (R (R Z612 u68 68) u74 74) u80 80)⟩,⟨(R u96 Z1606 96),(R (R Z6796 u68 68) u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2754,(R Z7323 u83 83),Z2754,Z2754⟩,⟨Z3774,(R (R Z7714 u89 89) u119 119),Z3774,Z3774⟩⟩,⟨⟨Z990,Z4952,Z990,Z990⟩,⟨Z1923,(R Z6954 u82 82),Z1923,Z1923⟩,⟨Z3031,(R Z7415 u83 83),Z3031,Z3031⟩,Z4060⟩,⟨⟨(R u96 Z1235 96),Z5373,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2158,(R Z7110 u85 85),Z2158,Z2158⟩,⟨(R Z3235 u47 47),(R (R Z7511 u82 82) u85 85),(R Z3235 u47 47),(R Z3235 u47 47)⟩,Z4270⟩⟩,⟨⟨⟨Z334,Z4526,Z334,Z334⟩,⟨Z1486,(R Z6738 u68 68),Z1486,Z1486⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7238 u74 74) u89 89),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3616,(R (R Z7636 u85 85) u89 89),Z3616,Z3616⟩⟩,⟨⟨Z658,Z4803,Z658,Z658⟩,⟨Z1712,(R (R Z6815 u68 68) u83 83),Z1712,Z1712⟩,⟨Z2797,(R Z7340 u85 85),Z2797,Z2797⟩,⟨Z3854,(R Z7755 u119 119),Z3854,Z3854⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4979,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1974 u104 104) u110 110),Z7007,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3074,(R Z7434 u89 89),Z3074,Z3074⟩,Z4096⟩,⟨⟨Z1311,Z5455,Z1311,Z1311⟩,⟨(R Z2212 u47 47),Z7145,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3331,(R Z7533 u82 82),Z3331,Z3331⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4386,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1369,(R Z6035 u74 74),Z1369,Z1369⟩,⟨Z2300,(R Z7185 u74 74),Z2300,Z2300⟩,⟨Z3445,(R Z7565 u82 82),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z447 65),Z4590,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1546 96),(R (R Z6761 u68 68) u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7287 u74 74) u119 119),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3684,(R Z7671 u85 85),Z3684,Z3684⟩⟩,⟨⟨Z735,Z4924,Z735,Z735⟩,⟨Z1815,(R Z6841 u68 68),Z1815,Z1815⟩,⟨(R u113 Z2933 113),(R Z7373 u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3883⟩,⟨⟨Z1148,Z5011,Z1148,Z1148⟩,⟨(R u48 Z2044 48),(R Z7070 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3134,Z7472,Z3134,Z3134⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4438,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1413,(R (R Z6357 u82 82) u89 89),Z1413,Z1413⟩,⟨Z2339,(R (R Z7208 u74 74) u82 82),Z2339,Z2339⟩,⟨Z3503,(R Z7590 u83 83),Z3503,Z3503⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4674,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),(R (R Z6779 u68 68) u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u49 Z2693 49),(R (R Z7309 u82 82) u89 89),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3758,(R Z7698 u89 89),Z3758,Z3758⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4940,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1871,(R Z6897 u119 119),Z1871,Z1871⟩,⟨(R Z2997 u114 114),(R (R Z7399 u82 82) u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4012⟩,⟨⟨Z1201,Z5317,Z1201,Z1201⟩,⟨Z2135,(R Z7094 u82 82),Z2135,Z2135⟩,⟨Z3184,(R (R (R Z7497 u82 82) u83 83) u119 119),Z3184,Z3184⟩,Z4238⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4486,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1451 96),(R (R Z6714 u68 68) u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R (R Z7225 u74 74) u83 83),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨Z3561,(R (R Z7619 u83 83) u119 119),Z3561,Z3561⟩⟩,⟨⟨Z618,Z4738,Z618,Z618⟩,⟨(R u32 Z1642 32),(R (R Z6800 u68 68) u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2759 u50 50),(R Z7327 u83 83),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3810,(R Z7725 u89 89),Z3810,Z3810⟩⟩,⟨⟨Z996,Z4967,Z996,Z996⟩,⟨Z1929,(R Z6966 u83 83),Z1929,Z1929⟩,⟨Z3035,(R Z7421 u83 83),Z3035,Z3035⟩,Z4068⟩,⟨⟨(R u96 Z1242 96),Z5389,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z7114 u85 85) u119 119),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u111 Z3253 111),(R (R Z7515 u82 82) u89 89),(R u111 Z3253 111),(R u111 Z3253 111)⟩,Z4278⟩⟩,⟨⟨⟨Z347,Z4538,Z347,Z347⟩,⟨Z1508,(R Z6742 u68 68),Z1508,Z1508⟩,⟨(R u113 Z2514 113),(R (R Z7242 u74 74) u89 89),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3620,(R (R Z7641 u85 85) u89 89),Z3620,Z3620⟩⟩,⟨⟨Z667,Z4828,Z667,Z667⟩,⟨Z1749,(R (R Z6819 u68 68) u85 85),Z1749,Z1749⟩,⟨(R Z2813 u51 51),(R Z7344 u89 89),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3861,Z7775,Z3861,Z3861⟩⟩,⟨⟨Z1095,Z4986,Z1095,Z1095⟩,⟨Z1989,(R (R Z7039 u74 74) u82 82),Z1989,Z1989⟩,⟨Z3080,(R Z7439 u89 89),Z3080,Z3080⟩,Z4110⟩,⟨⟨Z1315,Z5522,Z1315,Z1315⟩,⟨(R u111 Z2228 111),(R Z7154 u119 119),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3339,(R Z7537 u82 82),Z3339,Z3339⟩,Z4332⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4346,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1329,Z5591,Z1329,Z1329⟩,⟨(R u111 Z2234 111),(R Z7167 u119 119),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3392,(R Z7549 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z359,Z4556,Z359,Z359⟩,⟨Z1519,(R (R Z6749 u68 68) u74 74),Z1519,Z1519⟩,⟨(R u113 Z2519 113),(R Z7248 u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3652,(R Z7651 u85 85),Z3652,Z3652⟩⟩,⟨⟨Z692,Z4904,Z692,Z692⟩,⟨Z1765,(R (R Z6829 u68 68) u89 89),Z1765,Z1765⟩,⟨Z2865,(R (R Z7349 u89 89) u119 119),Z2865,Z2865⟩,⟨Z3870,(R Z7799 u119 119),Z3870,Z3870⟩⟩,⟨⟨Z1102,Z4994,Z1102,Z1102⟩,⟨(R Z2002 u47 47),Z7053,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7445,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4128⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4406,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1376,(R Z6153 u119 119),Z1376,Z1376⟩,⟨Z2315,(R (R Z7191 u74 74) u89 89),Z2315,Z2315⟩,⟨Z3456,(R (R Z7570 u83 83) u85 85),Z3456,Z3456⟩⟩,⟨⟨(R u2 Z474 2),Z4622,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u96 Z1557 96),(R (R Z6766 u68 68) u83 83),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2673,(R Z7294 u83 83),Z2673,Z2673⟩,⟨Z3706,(R (R Z7684 u85 85) u119 119),Z3706,Z3706⟩⟩,⟨⟨(R Z748 u47 47),Z4929,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1822,(R (R Z6852 u68 68) u119 119),Z1822,Z1822⟩,⟨Z2962,Z7380,Z2962,Z2962⟩,Z3976⟩,⟨⟨Z1160,Z5020,Z1160,Z1160⟩,⟨Z2083,Z7080,Z2083,Z2083⟩,⟨Z3153,(R Z7484 u119 119),Z3153,Z3153⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4450,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1424 32),(R Z6367 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2350 48),(R (R Z7213 u74 74) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3522,(R Z7598 u83 83),Z3522,Z3522⟩⟩,⟨⟨Z562,Z4702,Z562,Z562⟩,⟨(R u96 Z1599 96),(R Z6785 u68 68),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2712 113),(R Z7315 u82 82),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3763,(R Z7703 u89 89),Z3763,Z3763⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4945,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1899,(R Z6907 u74 74),Z1899,Z1899⟩,⟨Z3009,(R Z7404 u82 82),Z3009,Z3009⟩,Z4026⟩,⟨⟨(R u32 Z1215 32),Z5342,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2143,(R Z7100 u83 83),Z2143,Z2143⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7503 u82 82) u85 85),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩,Z4256⟩⟩,⟨⟨⟨Z300,Z4502,Z300,Z300⟩,⟨Z1463,(R Z6726 u68 68),Z1463,Z1463⟩,⟨(R u112 (R u111 Z2435 111) 112),(R (R Z7231 u74 74) u85 85),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3575,(R (R Z7629 u83 83) u119 119),Z3575,Z3575⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4744,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1649 96),(R (R Z6805 u68 68) u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2780,(R (R Z7332 u85 85) u89 89),Z2780,Z2780⟩,⟨Z3823,(R Z7732 u89 89),Z3823,Z3823⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),Z4972,(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,⟨Z1950,(R (R Z6978 u85 85) u119 119),Z1950,Z1950⟩,⟨Z3049,(R Z7426 u85 85),Z3049,Z3049⟩,Z4078⟩,⟨⟨Z1255,Z5421,Z1255,Z1255⟩,⟨Z2189,(R (R Z7124 u89 89) u119 119),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7521 u82 82) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4362,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5671,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2249 48),(R (R Z7175 u74 74) u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3424,(R Z7555 u82 82),Z3424,Z3424⟩⟩,⟨⟨Z379,Z4568,Z379,Z379⟩,⟨(R u32 Z1523 32),(R (R (R Z6753 u68 68) u74 74) u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 Z2615 113),(R Z7256 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3666,(R Z7661 u85 85),Z3666,Z3666⟩⟩,⟨⟨Z697,Z4909,Z697,Z697⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6833 u68 68) u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R (R Z2890 u104 104) u119 119) u128 128),Z7355,(R (R (R Z2890 u104 104) u119 119) u128 128),(R (R (R Z2890 u104 104) u119 119) u128 128)⟩,⟨Z3875,(R Z7814 u119 119),Z3875,Z3875⟩⟩,⟨⟨Z1121,Z5000,Z1121,Z1121⟩,⟨(R u111 Z2021 111),(R Z7057 u89 89),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z3108,Z7453,Z3108,Z3108⟩,Z4142⟩⟩,⟨⟨⟨(R u2 Z152 2),Z4422,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z1383,(R (R Z6185 u74 74) u85 85),Z1383,Z1383⟩,⟨(R u111 Z2332 111),(R Z7201 u74 74),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3463,(R (R Z7579 u83 83) u89 89),Z3463,Z3463⟩⟩,⟨⟨(R u2 Z479 2),Z4638,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1561 96),(R Z6770 u68 68),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2677 u114 114),Z7299,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3716,(R Z7690 u89 89),Z3716,Z3716⟩⟩,⟨⟨(R u111 Z765 111),Z4933,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1840,(R Z6872 u68 68),Z1840,Z1840⟩,⟨Z2984,Z7391,Z2984,Z2984⟩,Z3988⟩,⟨⟨Z1167,Z5055,Z1167,Z1167⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7084 u82 82) u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3157,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3157,Z3157⟩,Z4210⟩⟩,⟨⟨⟨Z262,Z4462,Z262,Z262⟩,⟨(R u32 Z1431 32),(R Z6415 u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2360 48),(R (R Z7217 u74 74) u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3533,(R (R Z7608 u83 83) u119 119),Z3533,Z3533⟩⟩,⟨⟨Z588,Z4718,Z588,Z588⟩,⟨(R u96 Z1603 96),(R (R (R Z6793 u68 68) u82 82) u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2748,(R (R Z7320 u83 83) u85 85),Z2748,Z2748⟩,⟨Z3769,(R Z7709 u89 89),Z3769,Z3769⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4949,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1919,(R (R Z6946 u82 82) u83 83),Z1919,Z1919⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7412 u83 83) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4050⟩,⟨⟨(R u32 Z1221 32),Z5353,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2152,(R Z7106 u83 83),Z2152,Z2152⟩,⟨Z3229,(R (R (R Z7508 u82 82) u85 85) u119 119),Z3229,Z3229⟩,Z4264⟩⟩,⟨⟨⟨Z320,Z4516,Z320,Z320⟩,⟨Z1483,(R (R Z6735 u68 68) u83 83),Z1483,Z1483⟩,⟨(R u48 Z2463 48),(R (R Z7235 u74 74) u85 85),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3613,(R (R Z7633 u85 85) u89 89),Z3613,Z3613⟩⟩,⟨⟨Z650,Z4792,Z650,Z650⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6811 u68 68) u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2785 u114 114),(R Z7336 u85 85),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3831,(R Z7744 u119 119),Z3831,Z3831⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z4976,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨Z1969,(R Z6990 u89 89),Z1969,Z1969⟩,⟨Z3054,(R (R Z7430 u85 85) u119 119),Z3054,Z3054⟩,Z4086⟩,⟨⟨Z1307,Z5444,Z1307,Z1307⟩,⟨Z2204,Z7138,Z2204,Z2204⟩,⟨Z3322,(R (R Z7527 u82 82) u119 119),Z3322,Z3322⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4378,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1362,Z5773,Z1362,Z1362⟩,⟨(R u48 Z2260 48),(R Z7179 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3434,(R (R Z7561 u82 82) u119 119),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u104 104),Z4582,(R (R (R Z404 u68 68) u80 80) u104 104),(R (R (R Z404 u68 68) u80 80) u104 104)⟩,⟨(R u32 Z1533 32),(R (R Z6757 u68 68) u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2647,(R Z7275 u74 74),Z2647,Z2647⟩,⟨Z3675,(R Z7666 u85 85),Z3675,Z3675⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4921,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1800,(R (R Z6838 u68 68) u89 89),Z1800,Z1800⟩,⟨(R u113 Z2924 113),Z7368,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3880,(R Z7838 u119 119),Z3880,Z3880⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5006,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u48 Z2038 48),(R Z7064 u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3121,Z7466,Z3121,Z3121⟩,Z4158⟩⟩,⟨⟨⟨Z159,Z4432,Z159,Z159⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z6333 u119 119),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u111 Z2336 111),(R (R Z7205 u74 74) u82 82),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3488,(R (R (R Z7584 u83 83) u89 89) u119 119),Z3488,Z3488⟩⟩,⟨⟨Z522,Z4654,Z522,Z522⟩,⟨(R u32 Z1575 32),(R Z6776 u68 68),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u49 Z2687 49),Z7306,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3737,(R Z7695 u89 89),Z3737,Z3737⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4937,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z6889 u85 85),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R Z2993 u114 114),Z7395,(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4002⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5248,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z2131,(R Z7089 u82 82),Z2131,Z2131⟩,⟨Z3179,(R (R Z7494 u82 82) u83 83),Z3179,Z3179⟩,Z4226⟩⟩,⟨⟨⟨Z288,Z4476,Z288,Z288⟩,⟨(R u96 Z1445 96),Z6535,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2364 48),(R (R Z7221 u74 74) u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3557,(R Z7615 u83 83),Z3557,Z3557⟩⟩,⟨⟨(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108),Z4735,(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108),(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108)⟩,⟨(R u96 Z1607 96),(R (R Z6797 u68 68) u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2755 u50 50),(R Z7324 u83 83),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3793,(R Z7716 u89 89),Z3793,Z3793⟩⟩,⟨⟨Z992,Z4954,Z992,Z992⟩,⟨Z1924,(R (R Z6955 u82 82) u119 119),Z1924,Z1924⟩,⟨Z3032,(R Z7416 u83 83),Z3032,Z3032⟩,Z4062⟩,⟨⟨(R u96 Z1236 96),Z5375,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2159,(R Z7111 u85 85),Z2159,Z2159⟩,⟨(R Z3236 u47 47),(R (R Z7512 u82 82) u89 89),(R Z3236 u47 47),(R Z3236 u47 47)⟩,Z4272⟩⟩,⟨⟨⟨Z335,Z4530,Z335,Z335⟩,⟨Z1489,(R Z6739 u68 68),Z1489,Z1489⟩,⟨(R u113 Z2511 113),(R (R Z7239 u74 74) u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3617,(R (R Z7638 u85 85) u89 89),Z3617,Z3617⟩⟩,⟨⟨Z660,Z4816,Z660,Z660⟩,⟨Z1723,(R (R Z6816 u68 68) u83 83),Z1723,Z1723⟩,⟨Z2807,(R Z7341 u85 85),Z2807,Z2807⟩,⟨Z3855,(R Z7763 u119 119),Z3855,Z3855⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4981,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z1976 u104 104) u110 110),Z7014,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3075,(R Z7435 u89 89),Z3075,Z3075⟩,Z4098⟩,⟨⟨Z1312,Z5511,Z1312,Z1312⟩,⟨(R Z2214 u47 47),(R Z7148 u119 119),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3333,(R Z7534 u82 82),Z3333,Z3333⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4390,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1370,(R Z6115 u82 82),Z1370,Z1370⟩,⟨Z2301,(R Z7186 u74 74),Z2301,Z2301⟩,⟨Z3447,(R Z7566 u82 82),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z450 65),Z4596,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1547 96),(R (R Z6762 u68 68) u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7288 u74 74) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3699,(R Z7672 u85 85),Z3699,Z3699⟩⟩,⟨⟨Z741,Z4925,Z741,Z741⟩,⟨Z1817,(R Z6842 u68 68),Z1817,Z1817⟩,⟨(R u113 Z2936 113),Z7375,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3884⟩,⟨⟨Z1149,Z5012,Z1149,Z1149⟩,⟨(R u48 Z2045 48),Z7073,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3135,Z7473,Z3135,Z3135⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4442,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1414 32),(R (R Z6359 u82 82) u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2340,(R (R Z7209 u74 74) u82 82),Z2340,Z2340⟩,⟨Z3505,(R Z7591 u83 83),Z3505,Z3505⟩⟩,⟨⟨Z544,Z4678,Z544,Z544⟩,⟨(R u32 Z1579 32),(R (R Z6780 u68 68) u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u49 Z2694 49),(R Z7310 u82 82),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3759,(R Z7699 u89 89),Z3759,Z3759⟩⟩,⟨⟨Z894,Z4941,Z894,Z894⟩,⟨Z1873,Z6899,Z1873,Z1873⟩,⟨(R Z2998 u114 114),(R (R Z7400 u82 82) u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4014⟩,⟨⟨(R u32 Z1203 32),Z5320,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2136,(R (R Z7096 u83 83) u89 89),Z2136,Z2136⟩,⟨Z3189,(R (R Z7498 u82 82) u83 83),Z3189,Z3189⟩,Z4242⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4490,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1452 96),(R Z6715 u68 68),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 (R u111 Z2431 111) 112),(R (R Z7226 u74 74) u83 83),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨Z3563,(R (R Z7623 u83 83) u119 119),Z3563,Z3563⟩⟩,⟨⟨Z621,Z4739,Z621,Z621⟩,⟨(R u96 Z1643 96),(R (R Z6801 u68 68) u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2762,(R (R Z7328 u83 83) u119 119),Z2762,Z2762⟩,⟨Z3813,(R Z7726 u89 89),Z3813,Z3813⟩⟩,⟨⟨Z997,Z4968,Z997,Z997⟩,⟨Z1930,(R (R Z6967 u83 83) u119 119),Z1930,Z1930⟩,⟨Z3044,(R Z7422 u83 83),Z3044,Z3044⟩,Z4070⟩,⟨⟨(R u96 Z1244 96),Z5397,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2184 u74 74) u108 108) u110 110),(R Z7115 u85 85),(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z2184 u74 74) u108 108) u110 110)⟩,⟨(R u111 Z3256 111),(R (R Z7516 u82 82) u89 89),(R u111 Z3256 111),(R u111 Z3256 111)⟩,Z4280⟩⟩,⟨⟨⟨Z348,Z4542,Z348,Z348⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z6744 u68 68) u119 119),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u113 Z2515 113),(R (R Z7243 u74 74) u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3644,(R Z7645 u85 85),Z3644,Z3644⟩⟩,⟨⟨Z668,Z4839,Z668,Z668⟩,⟨(R Z1759 u114 114),(R (R Z6823 u68 68) u85 85),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2840,(R Z7345 u89 89),Z2840,Z2840⟩,⟨Z3864,Z7780,Z3864,Z3864⟩⟩,⟨⟨Z1096,Z4988,Z1096,Z1096⟩,⟨Z1990,(R (R Z7040 u74 74) u83 83),Z1990,Z1990⟩,⟨Z3082,(R (R Z7440 u89 89) u119 119),Z3082,Z3082⟩,Z4114⟩,⟨⟨Z1316,Z5544,Z1316,Z1316⟩,⟨Z2229,Z7155,Z2229,Z2229⟩,⟨Z3341,(R Z7539 u82 82),Z3341,Z3341⟩,Z4334⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25230 ok25230)
