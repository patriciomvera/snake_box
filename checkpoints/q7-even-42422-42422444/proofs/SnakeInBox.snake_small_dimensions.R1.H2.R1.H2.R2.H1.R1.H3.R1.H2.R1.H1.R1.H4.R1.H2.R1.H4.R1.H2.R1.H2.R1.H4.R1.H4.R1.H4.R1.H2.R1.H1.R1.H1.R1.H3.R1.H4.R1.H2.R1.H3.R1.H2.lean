import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s32098 : Store4 := (node (node (node (node (node (node (lf 319503) (lf 8043708244528061857822) (lf 319503) (lf 319503)) (node (lf 8120639541) (lf 91270269943828) (lf 8120639541) (lf 8120639541)) (node (lf 14564384921) (lf 747675606824828942) (lf 14564384921) (lf 14564384921)) (node (lf 8389615677) (lf 9076689888258703278118) (lf 8389615677) (lf 8389615677))) (node (node (lf 1302681) (lf 9371783754641110941742) (lf 1302681) (lf 1302681)) (node (lf 1564833) (lf 1157555957124677668) (lf 1564833) (lf 1564833)) (node (lf 761937) (lf 1098968476816801812) (lf 761937) (lf 761937)) (node (lf 3522871) (lf 1126007667170099268) (lf 3522871) (lf 3522871))) (node (node (lf 125906229469349) (lf 8043744288718243676218) (lf 125906229469349) (lf 125906229469349)) (node (lf 120410416455883) (lf 1126008769299300422) (lf 120410416455883) (lf 120410416455883)) (node (lf 7516815404) (lf 1044925280483049498) (lf 7516815404) (lf 7516815404)) (lf 9297969740255699828752)) (node (node (lf 11745419407) (lf 9298140915524447191126) (lf 11745419407) (lf 11745419407)) (node (lf 7583965201) (lf 747674507313201164) (lf 7583965201) (lf 7583965201)) (node (lf 9298262528114529304756) (lf 9002758795676143108132) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 7822257242551085383708))) (node (node (node (lf 24191134990349) (lf 7527109343968265453608) (lf 24191134990349) (lf 24191134990349)) (node (lf 11585104751533025091610) (lf 127552006717460) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626072694811) (lf 1098956382189010958) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578889967) (lf 9224480013630762303526) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1777817) (lf 7822320306140008218676) (lf 1777817) (lf 1777817)) (node (lf 5100863557) (lf 91270270304294) (lf 5100863557) (lf 5100863557)) (node (lf 1777825) (lf 5503336468) (lf 1777825) (lf 1777825)) (node (lf 3539279) (lf 1126008766681727046) (lf 3539279) (lf 3539279))) (node (node (lf 1384489) (lf 8855365006862502707272) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 141303619682386) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507191861423) (lf 108856349179930) (lf 132507191861423) (lf 132507191861423)) (lf 8855148807692109463576)) (node (node (lf 11879702673) (lf 9372081032898448162936) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 882782498282045452) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 9076680879959936892964) (lf 140204310192311) (lf 140204310192311)) (lf 8043744272225569259548))) (node (node (node (lf 5301739535) (lf 9298140890235679752232) (lf 5301739535) (lf 5301739535)) (node (lf 12685107357) (lf 17247387674) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 909805195557945358) (lf 8389369941) (lf 8389369941)) (node (lf 2105585) (lf 111056177938482) (lf 2105585) (lf 2105585))) (node (node (lf 103364831715468) (lf 9298276004821570879540) (lf 103364831715468) (lf 103364831715468)) (node (lf 47284235075655) (lf 141300800766002) (lf 47284235075655) (lf 47284235075655)) (node (lf 66528037642313) (lf 1044943972181000212) (lf 66528037642313) (lf 66528037642313)) (lf 3375481)) (node (node (lf 128105521160357) (lf 9298140910026889052236) (lf 128105521160357) (lf 128105521160357)) (node (lf 61029271330891) (lf 1126035157578367094) (lf 61029271330891) (lf 61029271330891)) (node (lf 1153054011731804368) (lf 909835981346619418) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 6862900449926877265948)) (node (node (lf 29140480991253) (lf 1157555955514064908) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206597) (lf 882783596853755918) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554793) (lf 1071946878650302500) (lf 136905775554793) (lf 136905775554793)) (lf 8043564129339985739806))) (node (node (node (lf 82209907429036952849072140) (lf 9371864818334892130348) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325111) (lf 137447141023770) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 108856348983316) (lf 8523604055) (lf 8523604055)) (node (lf 3375389) (lf 891820483862380612) (lf 3375389) (lf 3375389))) (node (node (lf 270367) (lf 9298140897932261146678) (lf 270367) (lf 270367)) (node (lf 13490512069) (lf 1157555959272161348) (lf 13490512069) (lf 13490512069)) (node (lf 1080992018976014504) (lf 1071984262045827092) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3441023)) (node (node (lf 11879686309) (lf 9298140911126400680014) (lf 11879686309) (lf 11879686309)) (node (lf 122609439662223) (lf 1044912086343385100) (lf 122609439662223) (lf 122609439662223)) (node (lf 65978550091828) (lf 137447141425178) (lf 65978550091828) (lf 65978550091828)) (lf 7822203199355556839452)) (node (node (lf 65424767508519) (lf 141296774299662) (lf 65424767508519) (lf 65424767508519)) (node (lf 14967038151) (lf 1044913185855062030) (lf 14967038151) (lf 14967038151)) (node (lf 68177976049722) (lf 1071947978161668134) (lf 68177976049722) (lf 68177976049722)) (lf 9297978755151535980574)))) (node (node (node (node (lf 13490135185) (lf 8043744273325080887326) (lf 13490135185) (lf 13490135185)) (node (lf 12416639157) (lf 107756703195156) (lf 12416639157) (lf 12416639157)) (node (lf 16711884953) (lf 747675608972312590) (lf 16711884953) (lf 16711884953)) (node (lf 139105067245757) (lf 8781559997477323096102) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429708441) (lf 9371864819434403758126) (lf 14429708441) (lf 14429708441)) (node (lf 1548449) (lf 1157562554194542628) (lf 1548449) (lf 1548449)) (node (lf 106390194915959185433296928) (lf 882796790993436692) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408193) (lf 9224416979728653418564) (lf 3408193) (lf 3408193))) (node (node (lf 125356406538405) (lf 9150566947541339553850) (lf 125356406538405) (lf 125356406538405)) (node (lf 128657491853515) (lf 1157552661139882058) (lf 128657491853515) (lf 128657491853515)) (node (lf 69826572574767) (lf 1125990074983677978) (lf 69826572574767) (lf 69826572574767)) (lf 8043699229632225706000)) (node (node (lf 16040452239) (lf 9372026971011221946454) (lf 16040452239) (lf 16040452239)) (node (lf 14027448465) (lf 747674509460684812) (lf 14027448465) (lf 14027448465)) (node (lf 69827109511223) (lf 891802890870865956) (lf 69827109511223) (lf 69827109511223)) (lf 9150422815860589019164))) (node (node (node (lf 95118293082253) (lf 7600959370658021179432) (lf 95118293082253) (lf 95118293082253)) (node (lf 137451705696443) (lf 134148203487252) (lf 137451705696443) (lf 137451705696443)) (node (lf 1126021967399051466) (lf 8560172033800502018062) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 9445881521099734106302) (lf 1044942872669356082) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 50031738724379) (lf 9150503893848021368884) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840344261) (lf 1157555957258895398) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 135247849472020) (lf 1925349) (lf 1925349)) (node (lf 3490135) (lf 9224444002425929318470) (lf 3490135) (lf 3490135))) (node (node (lf 10920940896786848227364) (lf 8855419050058031251528) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 121509793800333) (lf 1157559260223012968) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144046262788374734) (lf 130849266090010) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 9371765728147973521432)) (node (node (lf 16174686381) (lf 141300800765985) (lf 16174686381) (lf 16174686381)) (node (lf 64327672045651) (lf 8560181039900245147660) (lf 64327672045651) (lf 64327672045651)) (node (lf 1144050661371592886) (lf 8560181053094384680996) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9298140883638609985564))) (node (node (node (lf 5301854223) (lf 9372026945722454507560) (lf 5301854223) (lf 5301854223)) (node (lf 12684992669) (lf 111061479538714) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 1044913185855520782) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 1107996566926999602) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 7527109351664846848054) (lf 1302559) (lf 1302559)) (node (lf 14362935495) (lf 141303216980018) (lf 14362935495) (lf 14362935495)) (node (lf 65978214719560) (lf 1126008766681628692) (lf 65978214719560) (lf 65978214719560)) (lf 3473785)) (node (node (lf 15772016813) (lf 9372026965513663807564) (lf 15772016813) (lf 15772016813)) (node (lf 114912858300615) (lf 6124958620587021942796) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153054011328954544) (lf 1098987168514752538) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 7822131141761518780444)) (node (node (lf 64324987297813) (lf 1157562552583929868) (lf 64324987297813) (lf 64324987297813)) (node (lf 134154915848388) (lf 1044913185855012878) (lf 134154915848388) (lf 134154915848388)) (node (lf 136905641238713) (lf 8781695104366632828964) (lf 136905641238713) (lf 136905641238713)) (lf 6862999530218191224862))) (node (node (node (lf 14026940559) (lf 8855419034664868462636) (lf 14026940559) (lf 14026940559)) (node (lf 12819292335) (lf 1157516374705487908) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 130849265893396) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 9076689904751377694788) (lf 3359007) (lf 3359007))) (node (node (lf 1319071) (lf 9298276005921082507318) (lf 1319071) (lf 1319071)) (node (lf 128107132035269) (lf 1157560357318737988) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846282987) (lf 1099009158747635732) (lf 16846282987) (lf 16846282987)) (lf 5829873768000938803216)) (node (node (lf 12684992653) (lf 9298276019115222040654) (lf 12684992653) (lf 12684992653)) (node (lf 8781587041621250719886) (lf 747674506507796492) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 134706483601589) (lf 1126027458379579418) (lf 134706483601589) (lf 134706483601589)) (lf 7527082315773431414812)) (node (node (lf 65425170161703) (lf 1157559254183215118) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973401685) (lf 1125977980355690510) (lf 5973401685) (lf 5973401685)) (node (lf 140204578660539) (lf 7305793449980110340134) (lf 140204578660539) (lf 140204578660539)) (lf 7600896314765679738910)))) (node (node (node (node (lf 13423018128) (lf 9371927861033094037534) (lf 13423018128) (lf 13423018128)) (node (lf 16711622837) (lf 108862456250388) (lf 16711622837) (lf 16711622837)) (node (lf 67626206978075) (lf 9076545759876487626766) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243729007) (lf 1044926379995054118) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1761463) (lf 9150512897748741242926) (lf 1761463) (lf 1761463)) (node (lf 2105529) (lf 882796797234806822) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 1044926379994693652) (lf 2105567) (lf 2105567)) (node (lf 3522881) (lf 909835981883523142) (lf 3522881) (lf 3522881))) (node (node (lf 3691323431) (lf 9372026955618059157562) (lf 3691323431) (lf 3691323431)) (node (lf 5167996997) (lf 1157560357721391178) (lf 5167996997) (lf 5167996997)) (node (lf 69276749652014) (lf 909818389160312858) (lf 69276749652014) (lf 69276749652014)) (lf 9372026932528314974224)) (node (node (lf 3288719377) (lf 9298239996915272777818) (lf 3288719377) (lf 3288719377)) (node (lf 16174948553) (lf 9224119711366920847372) (lf 16174948553) (lf 16174948553)) (node (lf 69277286588470) (lf 1071946878650040356) (lf 69277286588470) (lf 69277286588470)) (lf 8043699236229295472668))) (node (node (node (lf 94568470151309) (lf 9298077839840896450600) (lf 94568470151309) (lf 94568470151309)) (node (lf 8389107771) (lf 135250735710228) (lf 8389107771) (lf 8389107771)) (node (lf 137453719216330) (lf 9224254820455253835790) (lf 137453719216330) (lf 137453719216330)) (node (lf 2105473) (lf 1126007667169984562) (lf 2105473) (lf 2105473))) (node (node (lf 49481915809819) (lf 8855392017465150701620) (lf 49481915809819) (lf 49481915809819)) (node (lf 125358017413317) (lf 1157560355305472038) (lf 125358017413317) (lf 125358017413317)) (node (lf 16443580645) (lf 107757643005972) (lf 16443580645) (lf 16443580645)) (node (lf 3473761) (lf 1126010965704982602) (lf 3473761) (lf 3473761))) (node (node (lf 128104447402149) (lf 9372081006510169096264) (lf 128104447402149) (lf 128104447402149)) (node (lf 990904631520952460) (lf 1099009161767583854) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1144045712696787118) (lf 891820483057057818) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 9150539907251877609496)) (node (node (lf 31889461510195) (lf 88520081489932) (lf 31889461510195) (lf 31889461510195)) (node (lf 48933972254741) (lf 9224263826554996965388) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528440393817) (lf 9224263839749136498724) (lf 66528440393817) (lf 66528440393817)) (lf 9372062967922403770396))) (node (node (node (lf 95668115996815) (lf 9150395803058917769260) (lf 95668115996815) (lf 95668115996815)) (node (lf 4228341807) (lf 127554154201114) (lf 4228341807) (lf 4228341807)) (node (lf 14832803997) (lf 1125977980356149262) (lf 14832803997) (lf 14832803997)) (node (lf 3490065) (lf 134148203888690) (lf 3490065) (lf 3490065))) (node (node (lf 10551960966121102983182) (lf 9371846809433940754486) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 57729796874309) (lf 891820489163980868) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899593) (lf 1098989367538040852) (lf 136904835899593) (lf 136904835899593)) (lf 3416479)) (node (node (lf 15704899756) (lf 8855392031758801862734) (lf 15704899756) (lf 15704899756)) (node (lf 114912858267791) (lf 7453124193896525578252) (lf 114912858267791) (lf 114912858267791)) (node (lf 137455464251635) (lf 1044946171204288538) (lf 137455464251635) (lf 137455464251635)) (lf 9150296715071022415900)) (node (node (lf 1098981675520925860) (lf 88520215904270) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 48934106587207) (lf 1125977980355641358) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854496202495295672) (lf 9076870031144286797860) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 8043591150937750011934))) (node (node (node (lf 29139004497941) (lf 9372026947921477763116) (lf 29139004497941) (lf 29139004497941)) (node (lf 516153) (lf 1157532867380150308) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 747687700647411732) (lf 14967070879) (lf 14967070879)) (node (lf 3457321) (lf 8781560013969997512772) (lf 3457321) (lf 3457321))) (node (node (lf 1351717) (lf 8043699252721969889338) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 141300532396102) (lf 15638012101) (lf 15638012101)) (node (lf 2056427) (lf 1126034055449444372) (lf 2056427) (lf 2056427)) (lf 6641539514444890226704)) (node (node (lf 11142112670088899641358) (lf 9298140914424935563348) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436465229) (lf 6125057699778824273932) (lf 5436465229) (lf 5436465229)) (node (lf 136905641074869) (lf 1126035154961088538) (lf 136905641074869) (lf 136905641074869)) (lf 9371756723147742019612)) (node (node (lf 135802102669479) (lf 1125988427059118094) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901717) (lf 7305649321597894688782) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034555501002938) (lf 8781532975879558823974) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 8855274911780210950174)))) (node (node (node (node (lf 1155085) (lf 9298275992726942973982) (lf 1155085) (lf 1155085)) (node (lf 67624059232283) (lf 10805198868) (lf 67624059232283) (lf 67624059232283)) (node (lf 52232909840411) (lf 909805195020877838) (lf 52232909840411) (lf 52232909840411)) (node (lf 115457138711704186634747966) (lf 9003056034351061729318) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10330573028833030774804) (lf 9372080992216517935150) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 9445588753034933305504) (lf 891803994342080550) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 1125991174495322132) (lf 2105565) (lf 2105565)) (node (lf 3457353) (lf 1044943972181098566) (lf 3457353) (lf 3457353))) (node (node (lf 100067236446375) (lf 8855355999663247949896) (lf 100067236446375) (lf 100067236446375)) (node (lf 5436448837) (lf 141302814277714) (lf 5436448837) (lf 5436448837)) (node (lf 132507192090831) (lf 1098969576328445978) (lf 132507192090831) (lf 132507192090831)) (lf 7822122132363240767512)) (node (node (lf 7583703081) (lf 9372081016405773746266) (lf 7583703081) (lf 7583703081)) (node (lf 49483795300435) (lf 1044912086343630860) (lf 49483795300435) (lf 49483795300435)) (node (lf 140204444672215) (lf 882795692421578788) (lf 140204444672215) (lf 140204444672215)) (lf 8043708243428550230044))) (node (node (node (lf 112161730035853) (lf 9150512894450206359592) (lf 112161730035853) (lf 112161730035853)) (node (lf 8389107757) (lf 91262015512602) (lf 8389107757) (lf 8389107757)) (node (lf 6241869901) (lf 8781541969884674048014) (lf 6241869901) (lf 6241869901)) (node (lf 1056881) (lf 1071965570347876402) (lf 1056881) (lf 1056881))) (node (node (lf 33537051025421) (lf 9298140896832749518900) (lf 33537051025421) (lf 33537051025421)) (node (lf 47834058006599) (lf 141300398063666) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547813) (lf 1107993268392067092) (lf 16443547813) (lf 16443547813)) (node (lf 3457393) (lf 1108013059601662034) (lf 3457393) (lf 3457393))) (node (node (lf 128105521160359) (lf 9371900864724097204300) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028331806795) (lf 1157562559160598638) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584210993) (lf 1071964470836232218) (lf 7584210993) (lf 7584210993)) (lf 6346391615862070296604)) (node (node (lf 1482805) (lf 882794047046451212) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 78067070566414) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950943288) (lf 9002920925262728740900) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 6862963501421172195358))) (node (node (node (lf 113261375897743) (lf 7527172396562072010796) (lf 113261375897743) (lf 113261375897743)) (node (lf 8523341879) (lf 134151224066074) (lf 8523341879) (lf 8523341879)) (node (lf 6376087631) (lf 90162369609748) (lf 6376087631) (lf 6376087631)) (node (lf 3424537) (lf 1099005860212703282) (lf 3424537) (lf 3424537))) (node (node (lf 12819095695) (lf 9371873831031705026614) (lf 12819095695) (lf 12819095695)) (node (lf 12101532535098593321028) (lf 141300398178372) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 132506789159081) (lf 130849266352148) (lf 132506789159081) (lf 132506789159081)) (lf 3539325)) (node (node (lf 3288702989) (lf 9298122896727891165262) (lf 3288702989) (lf 3288702989)) (node (lf 131406606491851) (lf 747674506507747340) (lf 131406606491851) (lf 131406606491851)) (node (lf 66528305913909) (lf 127550328815642) (lf 66528305913909) (lf 66528305913909)) (lf 8043537106642709839900)) (node (node (lf 1098981675520925860) (lf 1157532865903755278) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12618104422856315822150) (lf 882783596853805070) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 68727731871803) (lf 891803990382493734) (lf 68727731871803) (lf 68727731871803)) (lf 6863008537417445982238))) (node (node (node (lf 28589181566997) (lf 9150404811357684154414) (lf 28589181566997) (lf 28589181566997)) (node (lf 401441) (lf 1157536165915082788) (lf 401441) (lf 401441)) (node (lf 14966972575) (lf 909817289648668692) (lf 14966972575) (lf 14966972575)) (node (lf 3359023) (lf 1044942872669470788) (lf 3359023) (lf 3359023))) (node (node (lf 3489988645) (lf 8043708259921224646714) (lf 3489988645) (lf 3489988645)) (node (lf 49483258363979) (lf 1098987171535028294) (lf 49483258363979) (lf 49483258363979)) (node (lf 7583932461) (lf 882795691481792538) (lf 7583932461) (lf 7583932461)) (lf 9150296708473952649232)) (node (node (lf 11879702671) (lf 9298276022413756923988) (lf 11879702671) (lf 11879702671)) (node (lf 5436448841) (lf 738667310205927436) (lf 5436448841) (lf 5436448841)) (node (lf 9298276040563618513108) (lf 7453232293481722200100) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 9150404801462079504412)) (node (node (lf 3825655861) (lf 8657256468) (lf 3825655861) (lf 3825655861)) (node (lf 8120901657) (lf 8781388847497343172622) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 7453376409769309945894) (lf 2072701) (lf 2072701)) (lf 8043681222930297585694))))) (node (node (node (node (node (lf 581647) (lf 9150512888952648220702) (lf 581647) (lf 581647)) (node (lf 3825541145) (lf 141298384551956) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 7231871352502177021966) (lf 14564368585) (lf 14564368585)) (node (lf 8389566557) (lf 9224263840848648126502) (lf 8389566557) (lf 8389566557))) (node (node (lf 1499289) (lf 7600959373956556062766) (lf 1499289) (lf 1499289)) (node (lf 2105535) (lf 1098968479837356068) (lf 2105535) (lf 2105535)) (node (lf 729169) (lf 1107975676205760532) (lf 729169) (lf 729169)) (node (lf 3359035) (lf 8781695121958818873412) (lf 3359035) (lf 3359035))) (node (node (lf 125906229502117) (lf 9298122885732774887482) (lf 125906229502117) (lf 125906229502117)) (node (lf 129206509478091) (lf 1157562556476244038) (lf 129206509478091) (lf 129206509478091)) (node (lf 8322121772) (lf 1071946878649925658) (lf 8322121772) (lf 8322121772)) (lf 9371765723749927010320)) (node (node (lf 16040452263) (lf 9371927891819419615318) (lf 16040452263) (lf 16040452263)) (node (lf 14027448525) (lf 7231871351402665394188) (lf 14027448525) (lf 14027448525)) (node (lf 9298276040562678857908) (lf 9076545771971115532324) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 7896044218846057807900))) (node (node (node (lf 41783321034765) (lf 8043618178033072422952) (lf 41783321034765) (lf 41783321034765)) (node (lf 11585104750433446281242) (lf 141302814277652) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 67626072629275) (lf 7305793436785970806798) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578824383) (lf 891820483057057842) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 14564139161) (lf 9298059832039456702516) (lf 14564139161) (lf 14564139161)) (node (lf 5637734469) (lf 141298384912422) (lf 5637734469) (lf 5637734469)) (node (lf 2105553) (lf 127550328553492) (lf 2105553) (lf 2105553)) (node (lf 3391829) (lf 9003056051943247773766) (lf 3391829) (lf 3391829))) (node (node (lf 57727112241189) (lf 9150512912042392404040) (lf 57727112241189) (lf 57727112241189)) (node (lf 121509793849541) (lf 141303753916498) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203773485263) (lf 111055640870938) (lf 140203773485263) (lf 140203773485263)) (lf 9150296712871999160344)) (node (node (lf 16174686383) (lf 88520216551438) (lf 16174686383) (lf 16174686383)) (node (lf 48933972369477) (lf 8560172032700990390284) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144050661371822294) (lf 9224254832549881741348) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 9150548916650155622428))) (node (node (node (lf 25840603766799) (lf 9371927866530652176424) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058221) (lf 107762944606234) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 8560199055398266290190) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 1044946171204288562) (lf 3416479) (lf 3416479))) (node (node (lf 120958896832669) (lf 9372062981116543303732) (lf 120958896832669) (lf 120958896832669)) (node (lf 118211393167559) (lf 10805198898) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642281) (lf 1071965570347876372) (lf 66528037642281) (lf 66528037642281)) (lf 3408249)) (node (node (lf 15637749925) (lf 9371927886321861476428) (lf 15637749925) (lf 15637749925)) (node (lf 61028197556239) (lf 1157562559697469558) (lf 61028197556239) (lf 61028197556239)) (node (lf 1153054011731804336) (lf 108857154650138) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 7379409283991684235292)) (node (node (lf 64324987412517) (lf 1098966829160628236) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269854716100) (lf 891790796242714638) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905775554777) (lf 1098968476817178660) (lf 136905775554777) (lf 136905775554777)) (lf 8855220868584682405918))) (node (node (node (lf 10035389090458612408334) (lf 7896134299634698403884) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12819325103) (lf 137449758998554) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 111055640674324) (lf 6376054815) (lf 6376054815)) (node (lf 3391773) (lf 8560181070686570725444) (lf 3391773) (lf 3391773))) (node (node (lf 270365) (lf 9371927874227233570870) (lf 270365) (lf 270365)) (node (lf 128107668906183) (lf 1098986072023400516) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117020815994978472) (lf 1099005860212703252) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3473791)) (node (node (lf 11879686285) (lf 9371927887421373104206) (lf 11879686285) (lf 11879686285)) (node (lf 131405532684431) (lf 1071933684510261260) (lf 131405532684431) (lf 131405532684431)) (node (lf 68177573347380) (lf 1071984262045827098) (lf 68177573347380) (lf 68177573347380)) (lf 8043564128240474112028)) (node (node (lf 34638307680295) (lf 1157552657113350158) (lf 34638307680295) (lf 34638307680295)) (node (lf 16577650887) (lf 1071934784021938190) (lf 16577650887) (lf 16577650887)) (node (lf 69277487677498) (lf 1098969576328544294) (lf 69277487677498) (lf 69277487677498)) (lf 9371765731446508404766)))) (node (node (node (node (lf 13490266257) (lf 8855419026968287068190) (lf 13490266257) (lf 13490266257)) (node (lf 12416639145) (lf 107762944606228) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 8560036925811680657422) (lf 1794139) (lf 1794139)) (node (lf 1153060609606779068) (lf 9002920926362240368678) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14429905049) (lf 7896134300734210031662) (lf 14429905049) (lf 14429905049)) (node (lf 2105533) (lf 91270270042150) (lf 2105533) (lf 2105533)) (node (lf 1827037) (lf 891803990382395412) (lf 1827037) (lf 1827037)) (node (lf 3440961) (lf 9003083072441500418116) (lf 3440961) (lf 3440961))) (node (node (lf 125356406571173) (lf 9298140900131284402234) (lf 125356406571173) (lf 125356406571173)) (node (lf 128657491869899) (lf 1157555959674814538) (lf 128657491869899) (lf 128657491869899)) (node (lf 62129856700463) (lf 91262820859930) (lf 62129856700463) (lf 62129856700463)) (lf 9150503874056812068880)) (node (node (lf 105015105872015) (lf 9298276023513268551766) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 8560036924712169029644) (lf 14027432137) (lf 14027432137)) (node (lf 66528440148023) (lf 909817289648783396) (lf 66528440148023) (lf 66528440148023)) (lf 9297996768450533867548))) (node (node (node (lf 112710479126669) (lf 9371846801737359360040) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094124085) (lf 134151224066068) (lf 4094124085) (lf 4094124085)) (node (lf 122060556427466) (lf 8781532962685419290638) (lf 122060556427466) (lf 122060556427466)) (node (lf 9445881521099733975230) (lf 1071964470836232242) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 50031738740763) (lf 9371864822732938641460) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377215173) (lf 1098969579348983846) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 137447141163028) (lf 1990885) (lf 1990885)) (node (lf 3375457) (lf 1044946171204354122) (lf 3375457) (lf 3375457))) (node (node (lf 97318121824421) (lf 9298239987019668127816) (lf 97318121824421) (lf 97318121824421)) (node (lf 990906280989769924) (lf 1157560359734657128) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1144046262788374702) (lf 134148203626522) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 8043618169236979400728)) (node (node (lf 16174686377) (lf 141302814277665) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158341) (lf 8781541968785162420236) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050111280234678) (lf 8781541981979301953572) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 9371927859933582409756))) (node (node (node (lf 351306061715734543) (lf 9298275998224501112872) (lf 351306061715734543) (lf 351306061715734543)) (node (lf 16980091053) (lf 141300800765978) (lf 16980091053) (lf 16980091053)) (node (lf 16980353243) (lf 1071934784022396942) (lf 16980353243) (lf 16980353243)) (node (lf 3547567) (lf 1126010965704917042) (lf 3547567) (lf 3547567))) (node (node (lf 34636696870927) (lf 7822257256844736544822) (lf 34636696870927) (lf 34636696870927)) (node (lf 14362984647) (lf 141303619682354) (lf 14362984647) (lf 14362984647)) (node (lf 65978214719528) (lf 111056177938452) (lf 65978214719528) (lf 65978214719528)) (lf 3506553)) (node (node (lf 15772115117) (lf 9298276018015710412876) (lf 15772115117) (lf 15772115117)) (node (lf 131405666967755) (lf 639588116256112652) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577896691) (lf 1107994367903711258) (lf 16577896691) (lf 16577896691)) (lf 7895918118056491204636)) (node (node (lf 93091568025198314593222676) (lf 88520215658510) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134155184283844) (lf 1071934784021889038) (lf 134155184283844) (lf 134155184283844)) (node (lf 9445854497302812360920) (lf 9003056033251550101540) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 7527082316872943042590))) (node (node (node (lf 11879456909) (lf 9150566939844758159404) (lf 11879456909) (lf 11879456909)) (node (lf 17114325175) (lf 90170758414372) (lf 17114325175) (lf 17114325175)) (node (lf 14967070935) (lf 134148203429908) (lf 14967070935) (lf 14967070935)) (node (lf 3408159) (lf 9224263857341322543172) (lf 3408159) (lf 3408159))) (node (node (lf 1319069) (lf 9372062982216054931510) (lf 1319069) (lf 1319069)) (node (lf 14027399365) (lf 1157562556342026308) (lf 14027399365) (lf 14027399365)) (node (lf 16040943819) (lf 1108016358136594452) (lf 16040943819) (lf 16040943819)) (lf 6862891436130552741904)) (node (node (lf 846773498580074636) (lf 9372062995410194464846) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8781650092566125297806) (lf 882782497342177292) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104933028069) (lf 1126030756914511898) (lf 139104933028069) (lf 139104933028069)) (lf 7822230220953321111580)) (node (node (lf 11437512784544570728498) (lf 1107974028549603342) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 5973401673) (lf 6125057700878335901710) (lf 5973401673) (lf 5973401673)) (node (lf 138005018534075) (lf 7453367402570055188518) (lf 138005018534075) (lf 138005018534075)) (lf 7822257243650597011486)))) (node (node (node (node (lf 13423149200) (lf 9150666011339979096094) (lf 13423149200) (lf 13423149200)) (node (lf 16711622825) (lf 141300532297748) (lf 16711622825) (lf 16711622825)) (node (lf 52232909905995) (lf 9224119712466432475150) (lf 52232909905995) (lf 52232909905995)) (node (lf 69827243663455) (lf 1071947978161930278) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 14429905055) (lf 9371927869829187059758) (lf 14429905055) (lf 14429905055)) (node (lf 1450145) (lf 882796795087323174) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 1071947978161569812) (lf 1826977) (lf 1826977)) (node (lf 3547567) (lf 8560199086184591867974) (lf 3547567) (lf 3547567))) (node (node (lf 3691372583) (lf 9298276008120105762874) (lf 3691372583) (lf 3691372583)) (node (lf 42336231399437) (lf 1126010968322555978) (lf 42336231399437) (lf 42336231399437)) (node (lf 61580100878382) (lf 91264968343578) (lf 61580100878382) (lf 61580100878382)) (lf 9372080975723843518480)) (node (node (lf 3288703017) (lf 9372026973210245202010) (lf 3288703017) (lf 3288703017)) (node (lf 14027399313) (lf 882782497342373900) (lf 14027399313) (lf 14027399313)) (node (lf 65978684325942) (lf 1098968476816916516) (lf 65978684325942) (lf 65978684325942)) (lf 8855355975473992138780))) (node (node (node (lf 112160656195725) (lf 9371864816135868874792) (lf 112160656195725) (lf 112160656195725)) (node (lf 4094074909) (lf 141303753916436) (lf 4094074909) (lf 4094074909)) (node (lf 137453853434058) (lf 7453376396575170412558) (lf 137453853434058) (lf 137453853434058)) (node (lf 1056895) (lf 909835981346619442) (lf 1056895) (lf 1056895))) (node (node (lf 15944730714125) (lf 9150539922645040398388) (lf 15944730714125) (lf 15944730714125)) (node (lf 125358554284229) (lf 1125991177113255974) (lf 125358554284229) (lf 125358554284229)) (node (lf 15638241477) (lf 1044942872669356052) (lf 15638241477) (lf 15638241477)) (node (lf 3490145) (lf 9076843030437243453514) (lf 3490145) (lf 3490145))) (node (node (lf 11879653543) (lf 8855365009061525962828) (lf 11879653543) (lf 11879653543)) (node (lf 990906280989720716) (lf 1157559260625666158) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1974385) (lf 909834881834975258) (lf 1974385) (lf 1974385)) (lf 9372026936926361485336)) (node (node (lf 3624304691) (lf 141296639623180) (lf 3624304691) (lf 3624304691)) (node (lf 64327403610133) (lf 909804096046317580) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528440393785) (lf 909817290185850916) (lf 66528440393785) (lf 66528440393785)) (lf 9372080982320913285148))) (node (node (node (lf 113260302041231) (lf 9371765739143089799212) (lf 113260302041231) (lf 113260302041231)) (node (lf 4228341791) (lf 141302814277658) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 9003056021156922195982) (lf 16980353229) (lf 16980353229)) (node (lf 3522833) (lf 135247849734194) (lf 3522833) (lf 3522833))) (node (node (lf 10551960982613844549658) (lf 9371864823832450269238) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 57730333745221) (lf 1157533969039278148) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108474212521) (lf 1107996566926999572) (lf 128108474212521) (lf 128108474212521)) (lf 3441021)) (node (node (lf 15704998060) (lf 8043744299713359953998) (lf 15704998060) (lf 15704998060)) (node (lf 122609439695047) (lf 639588118403596300) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007157) (lf 1071967769371164698) (lf 2007157) (lf 2007157)) (lf 9297870667660967264284)) (node (node (lf 134153036562613) (lf 141296774037518) (lf 134153036562613) (lf 134153036562613)) (node (lf 65427317907539) (lf 738668406630465550) (lf 65427317907539) (lf 65427317907539)) (node (lf 2056315) (lf 9224443983734231646244) (lf 2056315) (lf 2056315)) (lf 8855247890182446678046))) (node (node (node (lf 46731190542357) (lf 9298276000423524368428) (lf 46731190542357) (lf 46731190542357)) (node (lf 516145) (lf 891802896977936420) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 90163309215764) (lf 14967038159) (lf 14967038159)) (node (lf 3506473) (lf 9002920942854914785348) (lf 3506473) (lf 3506473))) (node (node (lf 29140078370853) (lf 9150503897146556252218) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443769540) (lf 1044943976006484038) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925323) (lf 1126035154961088532) (lf 1925323) (lf 1925323)) (lf 6862900443329807499280)) (node (node (lf 11142328850567662002190) (lf 9150666041026793046100) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5436465225) (lf 7231862344203410636812) (lf 5436465225) (lf 5436465225)) (node (lf 139104664461525) (lf 747687701452734500) (lf 139104664461525) (lf 139104664461525)) (lf 6863008536317934354460)) (node (node (lf 135802505322663) (lf 1157562552718147598) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 7453223274187839537166) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034554964132026) (lf 9002893904764476096550) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 9150422816960100646942)))) (node (node (node (node (lf 24740957921293) (lf 9372080983420424912926) (lf 24740957921293) (lf 24740957921293)) (node (lf 67624193450035) (lf 17247649812) (lf 67624193450035) (lf 67624193450035)) (node (lf 67626341195803) (lf 78070828908558) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711704186634616894) (lf 9003083055948826001446) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1261056277933719577) (lf 7822239241346715402292) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1613893) (lf 1157533967026012198) (lf 1613893) (lf 1613893)) (node (lf 1810593) (lf 107756703334420) (lf 1810593) (lf 1810593)) (node (lf 3490121) (lf 1071965570347974726) (lf 3490121) (lf 3490121))) (node (node (lf 11678318759) (lf 9150503904843137646664) (lf 11678318759) (lf 11678318759)) (node (lf 6241755205) (lf 130852689133650) (lf 6241755205) (lf 6241755205)) (node (lf 132507192090799) (lf 1107976775717404698) (lf 132507192090799) (lf 132507192090799)) (lf 8043483061248158040088)) (node (node (lf 7583703057) (lf 9298276037806919712880) (lf 7583703057) (lf 7583703057)) (node (lf 5772050515) (lf 1071933684510507020) (lf 5772050515) (lf 5772050515)) (node (lf 140204444672183) (lf 8560172045895129923620) (lf 140204444672183) (lf 140204444672183)) (lf 8043735265026314502172))) (node (node (node (lf 1171471) (lf 8855392010868080934952) (lf 1171471) (lf 1171471)) (node (lf 8389107741) (lf 91270269943834) (lf 8389107741) (lf 8389107741)) (node (lf 8389369947) (lf 9002902898769591320590) (lf 8389369947) (lf 8389369947)) (node (lf 2105599) (lf 1098987168514752562) (lf 2105599) (lf 2105599))) (node (node (lf 85837127663781805736280084) (lf 9150666023434607001652) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5302198343) (lf 108862456250418) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 1126007667169984532) (lf 15369543845) (lf 15369543845)) (node (lf 3482023) (lf 1126030756914511954) (lf 3482023) (lf 3482023))) (node (node (lf 15637749927) (lf 9298122895628379537484) (lf 15637749927) (lf 15637749927)) (node (lf 52232104534087) (lf 1108019659557224564) (lf 52232104534087) (lf 52232104534087)) (node (lf 7584161873) (lf 1098986069003108378) (lf 7584161873) (lf 7584161873)) (lf 6420178592157042720796)) (node (node (lf 31339638579237) (lf 1157532865769537548) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 738668406630416398) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445950812216) (lf 9076707901557701165092) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 8043555122140730982430))) (node (node (node (lf 1187857) (lf 7600977387255553949740) (lf 1187857) (lf 1187857)) (node (lf 4228243487) (lf 141303619682330) (lf 4228243487) (lf 4228243487)) (node (lf 8523604059) (lf 91262015455252) (lf 8523604059) (lf 8523604059)) (node (lf 3473689) (lf 1108013059601662002) (lf 3473689) (lf 3473689))) (node (node (lf 122608365592719) (lf 9371900852629469298742) (lf 122608365592719) (lf 122608365592719)) (node (lf 114912455614661) (lf 1044942876494856260) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835670185) (lf 134148203888660) (lf 136904835670185) (lf 136904835670185)) (lf 3359103)) (node (node (lf 4094009381) (lf 9371909873022863589454) (lf 4094009381) (lf 4094009381)) (node (lf 122609439694991) (lf 76969169551372) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727329169461) (lf 130849266352154) (lf 68727329169461) (lf 68727329169461)) (lf 8043555121041219354652)) (node (node (lf 1499191) (lf 1157533965415399438) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 891790796242763790) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827243499579) (lf 909818389160411174) (lf 69827243499579) (lf 69827243499579)) (lf 8043600158137004769310))) (node (node (node (lf 46181367611413) (lf 9371765740242601426990) (lf 46181367611413) (lf 46181367611413)) (node (lf 96718788214909369626001440) (lf 90170758676516) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778329) (lf 90165456699412) (lf 778329) (lf 778329)) (node (lf 3391797) (lf 1071964470836346948) (lf 3391797) (lf 3391797))) (node (node (lf 3490021413) (lf 9298086856935755857978) (lf 3490021413) (lf 3490021413)) (node (lf 5235114059) (lf 1157559257941311558) (lf 5235114059) (lf 5235114059)) (node (lf 8389238829) (lf 891802890870751258) (lf 8389238829) (lf 8389238829)) (lf 9297870661063897497616)) (node (node (lf 16040468655) (lf 9372062998708729348180) (lf 16040468655) (lf 16040468655)) (node (lf 7583965261) (lf 8560027917512914272268) (lf 7583965261) (lf 7583965261)) (node (lf 9298276040563618513076) (lf 747687703600218148) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 9371765730346996776988)) (node (node (lf 3825655833) (lf 17247191060) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 9002749776382260445198) (lf 14564384981) (lf 14564384981)) (node (lf 8389615733) (lf 891803991187963942) (lf 8389615733) (lf 8389615733)) (lf 8043699237328807100446))))) (node (node (node (node (node (lf 581671) (lf 9298086841542593069086) (lf 581671) (lf 581671)) (node (lf 8120639529) (lf 10804936724) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 7305658328797149446158) (lf 16711885013) (lf 16711885013)) (node (lf 8389566525) (lf 909818389697478694) (lf 8389566525) (lf 8389566525))) (node (node (lf 1761433) (lf 8855355985369596788782) (lf 1761433) (lf 1761433)) (node (lf 1548473) (lf 1157559255659610148) (lf 1548473) (lf 1548473)) (node (lf 1056857) (lf 1125990074983677972) (lf 1056857) (lf 1056857)) (node (lf 3506491) (lf 9003056050843736145988) (lf 3506491) (lf 3506491))) (node (node (lf 98967590600869) (lf 9371909862027747311674) (lf 98967590600869) (lf 98967590600869)) (node (lf 119860593524939) (lf 111061479604298) (lf 119860593524939) (lf 119860593524939)) (node (lf 1957999) (lf 1098968476816801818) (lf 1957999) (lf 1957999)) (lf 7527109330774125920272)) (node (node (lf 12819226767) (lf 9150666042126304673878) (lf 12819226767) (lf 12819226767)) (node (lf 14027448521) (lf 7305658327697637818380) (lf 14027448521) (lf 14027448521)) (node (lf 2023543) (lf 9224119724561060380708) (lf 2023543) (lf 2023543)) (lf 8043618171436002656284))) (node (node (node (lf 41784394776589) (lf 9297996775047603634216) (lf 41784394776589) (lf 41784394776589)) (node (lf 16845873339) (lf 130852689133588) (lf 16845873339) (lf 16845873339)) (node (lf 138003542139083) (lf 7453367389375915655182) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204310388927) (lf 909834881834975282) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 32437673631771) (lf 7822338320538517733428) (lf 32437673631771) (lf 32437673631771)) (node (lf 5637767237) (lf 1044926383820439590) (lf 5637767237) (lf 5637767237)) (node (lf 1712289) (lf 130849266090004) (lf 1712289) (lf 1712289)) (node (lf 3424597) (lf 9224416980828165046342) (lf 3424597) (lf 3424597))) (node (node (lf 57727649128485) (lf 9371873840927309676616) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713566560397) (lf 141304022384722) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485231) (lf 5503336474) (lf 140203773485231) (lf 140203773485231)) (lf 9297870665461944008728)) (node (node (lf 11879686313) (lf 10805583892) (lf 11879686313) (lf 11879686313)) (node (lf 64327403610195) (lf 7453376395475658784780) (lf 64327403610195) (lf 64327403610195)) (node (lf 1144050661371822262) (lf 7453376408669798318116) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 8855419025868775440412))) (node (node (node (lf 43432789811215) (lf 9150666016837537234984) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685058205) (lf 108862456250394) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 9002920913168100835342) (lf 8389369885) (lf 8389369885)) (node (lf 3449251) (lf 1071967769371164722) (lf 3449251) (lf 3449251))) (node (node (lf 990895282853224588) (lf 9372080995515052818484) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 117661570236615) (lf 17247649842) (lf 117661570236615) (lf 117661570236615)) (node (lf 62129453998121) (lf 1098987168514752532) (lf 62129453998121) (lf 62129453998121)) (lf 3424633)) (node (node (lf 8560118009301034123428) (lf 9150666036628746534988) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 61028197523471) (lf 639588114242846732) (lf 61028197523471) (lf 61028197523471)) (node (lf 1153054011731607728) (lf 1044943972181000218) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 7526983236581629083676)) (node (node (lf 64324987412501) (lf 1157559254048997388) (lf 64324987412501) (lf 64324987412501)) (node (lf 120960776315076) (lf 909805195020632078) (lf 120960776315076) (lf 120960776315076)) (node (lf 136905775554745) (lf 1107975676206137380) (lf 136905775554745) (lf 136905775554745)) (lf 9150368773764572102686))) (node (node (node (lf 10035389090458612408332) (lf 8855392013067104190508) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12819325087) (lf 141304022384666) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 5503139860) (lf 8523604047) (lf 8523604047)) (node (lf 3473693) (lf 8781541999571487998020) (lf 3473693) (lf 3473693))) (node (node (lf 270361) (lf 9150666024534118629430) (lf 270361) (lf 270361)) (node (lf 14564270279) (lf 1157559257807093828) (lf 14564270279) (lf 14564270279)) (node (lf 1117024664621220008) (lf 1108013059601661972) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3506559)) (node (node (lf 12684992677) (lf 9150666037728258162766) (lf 12684992677) (lf 12684992677)) (node (lf 8781650092566125297862) (lf 1098955282677137420) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104664576213) (lf 1099005860212703258) (lf 139104664576213) (lf 139104664576213)) (lf 6715425576528734748700)) (node (node (lf 65425170161715) (lf 1157555955648282638) (lf 65425170161715) (lf 65425170161715)) (node (lf 1108007568621101254) (lf 1098956382188814350) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204713140467) (lf 1107976775717503014) (lf 140204713140467) (lf 140204713140467)) (lf 7379535385880762466334)))) (node (node (node (node (lf 13490266265) (lf 9150566932148176764958) (lf 13490266265) (lf 13490266265)) (node (lf 16711622839) (lf 107760797122580) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278219) (lf 8781397854696597929998) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609204125884) (lf 9076707902657212792870) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1499295) (lf 8043708253324154880046) (lf 1499295) (lf 1499295)) (node (lf 1515697) (lf 141298384650278) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 909818389160312852) (lf 1827033) (lf 1827033)) (node (lf 3473729) (lf 9224444001326417690692) (lf 3473729) (lf 3473729))) (node (node (lf 1368103) (lf 9371927876426256826426) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1098989370558283850) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 882796790993436698) (lf 69826438094895) (lf 69826438094895)) (lf 9298077826646756917264)) (node (node (lf 131403384938639) (lf 9372081014206750490710) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948557) (lf 8781397853597086302220) (lf 16174948557) (lf 16174948557)) (node (lf 69826975031351) (lf 90165456814116) (lf 69826975031351) (lf 69826975031351)) (lf 9371783744745506291740))) (node (node (node (lf 112711552868493) (lf 8855355982071061905448) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094124077) (lf 134149076582420) (lf 4094124077) (lf 4094124077)) (node (lf 137453853442267) (lf 9002893891570336563214) (lf 137453853442267) (lf 137453853442267)) (node (lf 9445881521099197104318) (lf 1098986069003108402) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 49480036745243) (lf 8855364995867386429492) (lf 49480036745243) (lf 49480036745243)) (node (lf 125908377247941) (lf 1157559255793827878) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 891820483057057812) (lf 1990891) (lf 1990891)) (node (lf 3408225) (lf 1071967769371230282) (lf 3408225) (lf 3408225))) (node (node (lf 101716168335525) (lf 9372026963314640552008) (lf 101716168335525) (lf 101716168335525)) (node (lf 936861435992506508) (lf 1126027460996972648) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1080995317913600174) (lf 135247849472026) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 9150503878454858579992)) (node (node (lf 16174686353) (lf 141303619682337) (lf 16174686353) (lf 16174686353)) (node (lf 46734814781461) (lf 9002902897670079692812) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 9002902910864219226148) (lf 2039929) (lf 2039929)) (lf 9372026939125384740892))) (node (node (node (lf 113811198713999) (lf 9372080988917983051816) (lf 113811198713999) (lf 113811198713999)) (node (lf 1564735) (lf 10805198874) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 1098956382189273102) (lf 14832853149) (lf 14832853149)) (node (lf 3440913) (lf 127550328815666) (lf 3440913) (lf 3440913))) (node (node (lf 52228882915343) (lf 8043618185729653817398) (lf 52228882915343) (lf 52228882915343)) (node (lf 1646665) (lf 141303753916466) (lf 1646665) (lf 1646665)) (node (lf 61579698176040) (lf 1044946171204288532) (lf 61579698176040) (lf 61579698176040)) (lf 3539321)) (node (node (lf 15772115119) (lf 9372062994310682837068) (lf 15772115119) (lf 15772115119)) (node (lf 114912858300559) (lf 7231763265011608305676) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846332147) (lf 1126008766681628698) (lf 16846332147) (lf 16846332147)) (lf 8043492070646436053020)) (node (node (lf 134702591025317) (lf 88520215707662) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854716100) (lf 1098956382188765198) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9445854497302812229816) (lf 9076843009546522525732) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 7600869293167915466782))) (node (node (node (lf 14026940557) (lf 9298140892434703007788) (lf 14026940557) (lf 14026940557)) (node (lf 12819226783) (lf 141298250432548) (lf 12819226783) (lf 12819226783)) (node (lf 14967070927) (lf 135247849275412) (lf 14967070927) (lf 14967070927)) (node (lf 3490079) (lf 909834882371895364) (lf 3490079) (lf 3490079))) (node (node (lf 1319065) (lf 9372080996614564446262) (lf 1319065) (lf 1319065)) (node (lf 128107668906181) (lf 1157536168196784198) (lf 128107668906181) (lf 128107668906181)) (node (lf 1958123) (lf 1126030756914511892) (lf 1958123) (lf 1958123)) (lf 7822122127965194256400)) (node (node (lf 1433647) (lf 9372081009808703979598) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125265038) (lf 891789696731136012) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028053) (lf 1108019656671526938) (lf 139104933028053) (lf 139104933028053)) (lf 8043591149838238384156)) (node (node (lf 11437512784544570728486) (lf 1157560353694859278) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 8120901719) (lf 738668407570071566) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034555501134042) (lf 882796791933206566) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 7896044219945569435678)))) (node (node (node (node (lf 13423149208) (lf 9298239963929923944478) (lf 13423149208) (lf 13423149208)) (node (lf 16711622809) (lf 111061479538708) (lf 16711622809) (lf 16711622809)) (node (lf 67626341195859) (lf 882783596854001678) (lf 67626341195859) (lf 67626341195859)) (node (lf 69826975227999) (lf 1098969576328806438) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 117659959279768) (lf 9372026949020989390894) (lf 117659959279768) (lf 117659959279768)) (node (lf 2105521) (lf 1157532867514368038) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 1098969576328445972) (lf 1810649) (lf 1810649)) (node (lf 3375433) (lf 9002920943954426413126) (lf 3375433) (lf 3375433))) (node (node (lf 29689901285415) (lf 9372062984415078187066) (lf 29689901285415) (lf 29689901285415)) (node (lf 6241755211) (lf 1157562556744679498) (lf 6241755211) (lf 6241755211)) (node (lf 69276682272814) (lf 1044926379994693658) (lf 69276682272814) (lf 69276682272814)) (lf 5829873772398985314328)) (node (node (lf 3288702993) (lf 9298276025712291807322) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 891789696731332620) (lf 16174948497) (lf 16174948497)) (node (lf 69277219209270) (lf 7305793448880598712356) (lf 69277219209270) (lf 69277219209270)) (lf 9298077833243826683932))) (node (node (node (lf 112161729937549) (lf 7896134297435675148328) (lf 112161729937549) (lf 112161729937549)) (node (lf 8389107765) (lf 137449758998548) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 891790797048430606) (lf 1810525) (lf 1810525)) (node (lf 1056893) (lf 108857154650162) (lf 1056893) (lf 1056893))) (node (node (lf 33537051025429) (lf 9298113875234985246772) (lf 33537051025429) (lf 33537051025429)) (node (lf 125358554316997) (lf 1157562554328760358) (lf 125358554316997) (lf 125358554316997)) (node (lf 15638241445) (lf 1071964470836232212) (lf 15638241445) (lf 15638241445)) (node (lf 3514795) (lf 1071984262045827154) (lf 3514795) (lf 3514795))) (node (node (lf 128104984289447) (lf 9298086866831360507980) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695823) (lf 1157560360137310318) (lf 1695823) (lf 1695823)) (node (lf 7584211049) (lf 107757643005978) (lf 7584211049) (lf 7584211049)) (lf 9372080980121890029592)) (node (node (lf 3892740147) (lf 88520081686540) (lf 3892740147) (lf 3892740147)) (node (lf 64327672045637) (lf 9224281840953506480140) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077785) (lf 8560199067492894195748) (lf 66528306077785) (lf 66528306077785)) (lf 6862945487022662680606))) (node (node (node (lf 113261375783055) (lf 7527109346167288709164) (lf 113261375783055) (lf 113261375783055)) (node (lf 8523341883) (lf 130852689133594) (lf 8523341883) (lf 8523341883)) (node (lf 14832738461) (lf 9003083042754686468110) (lf 14832738461) (lf 14832738461)) (node (lf 3375385) (lf 137447141425202) (lf 3375385) (lf 3375385))) (node (node (lf 86441664369572614550798350) (lf 7896134305132256542774) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 99135754527527676485877828) (lf 1157536168062566468) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803273) (lf 1126010965704917012) (lf 136905372803273) (lf 136905372803273)) (lf 3473789)) (node (node (lf 15704998062) (lf 8855401038958056620110) (lf 15704998062) (lf 15704998062)) (node (lf 131405532717255) (lf 8781289767206029213708) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867093) (lf 1098989367538040858) (lf 68727597867093) (lf 68727597867093)) (lf 9371657643955939688476)) (node (node (lf 134152768102564) (lf 882794047180668942) (lf 134152768102564) (lf 134152768102564)) (node (lf 65426781003847) (lf 747675606019424270) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979483) (lf 9224480012531250675748) (lf 69827377979483) (lf 69827377979483)) (lf 9150395795362336374814))) (node (node (node (lf 46732801155093) (lf 9372062976718496792620) (lf 46732801155093) (lf 46732801155093)) (node (lf 1056831) (lf 1157533966891794468) (lf 1056831) (lf 1056831)) (node (lf 17114587351) (lf 882795691481792532) (lf 17114587351) (lf 17114587351)) (node (lf 3522857) (lf 9076707919149887209540) (lf 3522857) (lf 3522857))) (node (node (lf 28590255439909) (lf 9298077849736501100602) (lf 28590255439909) (lf 28590255439909)) (node (lf 1663051) (lf 1157552660871446598) (lf 1663051) (lf 1663051)) (node (lf 8389533773) (lf 747687700647411738) (lf 8389533773) (lf 8389533773)) (lf 8043492064049366286352)) (node (node (lf 91277957943850287122137102) (lf 9298239993616737894484) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965263) (lf 7305649320498383061004) (lf 7583965263) (lf 7583965263)) (node (lf 139104664461493) (lf 7231871364596804927524) (lf 139104664461493) (lf 139104664461493)) (lf 8043600157037493141532)) (node (node (lf 16577388711) (lf 2214805524) (lf 16577388711) (lf 16577388711)) (node (lf 8120901705) (lf 738668409717555214) (lf 8120901705) (lf 8120901705)) (node (lf 9298289549712696230074) (lf 9076680881059448520742) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 9297996769550045495326)))) (node (node (node (node (lf 42333143965709) (lf 8855247895680004816936) (lf 42333143965709) (lf 42333143965709)) (node (lf 67624193450011) (lf 127550328414228) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626072694859) (lf 1044913185855258638) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711704186097745982) (lf 9076870032243798425638) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10330573028833030774804) (lf 9371765743541136310324) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 46734412161093) (lf 909818394999078950) (lf 46734412161093) (lf 46734412161093)) (node (lf 1777873) (lf 108856349179924) (lf 1777873) (lf 1777873)) (node (lf 3539273) (lf 1098987168514850886) (lf 3539273) (lf 3539273))) (node (node (lf 12215189671) (lf 9298077857433082495048) (lf 12215189671) (lf 12215189671)) (node (lf 5167947789) (lf 141303216980050) (lf 5167947789) (lf 5167947789)) (node (lf 140203907735759) (lf 1125991174495322138) (lf 140203907735759) (lf 140203907735759)) (lf 6862900447727854010392)) (node (node (lf 11879702701) (lf 9372063014101892137072) (lf 11879702701) (lf 11879702701)) (node (lf 6040485971) (lf 7305793435686459179020) (lf 6040485971) (lf 6040485971)) (node (lf 136905775308983) (lf 8781532974780047196196) (lf 136905775308983) (lf 136905775308983)) (lf 8855392004271011168284))) (node (node (node (lf 2080514063) (lf 9298113868637915480104) (lf 2080514063) (lf 2080514063)) (node (lf 12685107381) (lf 141298384551962) (lf 12685107381) (lf 12685107381)) (node (lf 6241869853) (lf 9076689875064563744782) (lf 6241869853) (lf 6241869853)) (node (lf 2105597) (lf 1107994367903711282) (lf 2105597) (lf 2105597))) (node (node (lf 85837127663781805736280076) (lf 9298239976024551850036) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5839069255) (lf 141300532297778) (lf 5839069255) (lf 5839069255)) (node (lf 1099005867796758692) (lf 909835981346619412) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3506545) (lf 1108019656671526994) (lf 3506545) (lf 3506545))) (node (node (lf 11879653541) (lf 8855419052257054507084) (lf 11879653541) (lf 11879653541)) (node (lf 61028197556295) (lf 1157560360539963508) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584161841) (lf 1107993268392067098) (lf 7584161841) (lf 7584161841)) (lf 6641539521041959993372)) (node (node (lf 64325255864371) (lf 1157536164304470028) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400518164) (lf 747675606019375118) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445145505848) (lf 9224281854147646013476) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 6641611579735509680158))) (node (node (node (lf 44531361898509) (lf 8043699245025388494892) (lf 44531361898509) (lf 44531361898509)) (node (lf 8523341871) (lf 135250735710234) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 3355656212) (lf 6376087583) (lf 6376087583)) (node (lf 3490073) (lf 1126030756914511922) (lf 3490073) (lf 3490073))) (node (node (lf 999903581619609742) (lf 8855401025763917086774) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 119310502125765) (lf 1157552660737228868) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117024664621449416) (lf 135247849734164) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3383707)) (node (node (lf 3020201997) (lf 8855419053356566134862) (lf 3020201997) (lf 3020201997)) (node (lf 131405532717199) (lf 891789696731086860) (lf 131405532717199) (lf 131405532717199)) (node (lf 68177774944340) (lf 134148203888666) (lf 68177774944340) (lf 68177774944340)) (lf 6715398554930970476572)) (node (node (lf 31339772796967) (lf 1157536164438687758) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384967) (lf 909805195020681230) (lf 14564384967) (lf 14564384967)) (node (lf 69277555056730) (lf 91264968441894) (lf 69277555056730) (lf 69277555056730)) (lf 8855256897381701435422))) (node (node (node (lf 46182978224149) (lf 8043618181331607306286) (lf 46182978224149) (lf 46182978224149)) (node (lf 1564861) (lf 141298250694692) (lf 1564861) (lf 1564861)) (node (lf 778321) (lf 1044925280483049492) (lf 778321) (lf 778321)) (node (lf 3506485) (lf 1098986069003223108) (lf 3506485) (lf 3506485))) (node (node (lf 99517413531813) (lf 9371873833230728282170) (lf 99517413531813) (lf 99517413531813)) (node (lf 6040420427) (lf 1107994370789785670) (lf 6040420427) (lf 6040420427)) (node (lf 8322416716) (lf 909817289648668698) (lf 8322416716) (lf 8322416716)) (lf 7527082309176361648144)) (node (node (lf 131403519221927) (lf 9372081013107238862932) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965257) (lf 8781388846397831544844) (lf 7583965257) (lf 7583965257)) (node (lf 9298276040563618382004) (lf 8560036937906308562980) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 7527109337371195686940)) (node (node (lf 8120639543) (lf 90170758299668) (lf 8120639543) (lf 8120639543)) (node (lf 14564384969) (lf 9076536752677232869390) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084797) (lf 8781541983078813581350) (lf 68727732084797) (lf 68727732084797)) (lf 8855355976573503766558))))) (node (node (node (node (node (lf 11342651537) (lf 8043735266125826129950) (lf 11342651537) (lf 11342651537)) (node (lf 8120639513) (lf 17247387668) (lf 8120639513) (lf 8120639513)) (node (lf 16711885001) (lf 7453232281387094294542) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658288700) (lf 8560199068592405823526) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282224793) (lf 9298077843139431333934) (lf 12282224793) (lf 12282224793)) (node (lf 1548465) (lf 1157560355171254308) (lf 1548465) (lf 1548465)) (node (lf 729121) (lf 91262820859924) (lf 729121) (lf 729121)) (node (lf 3375425) (lf 9076843027138708570180) (lf 3375425) (lf 3375425))) (node (node (lf 125355869667493) (lf 8855419042361449857082) (lf 125355869667493) (lf 125355869667493)) (node (lf 128656686547147) (lf 141300800831562) (lf 128656686547147) (lf 128656686547147)) (node (lf 69826572574799) (lf 1107975676205760538) (lf 69826572574799) (lf 69826572574799)) (lf 8043618164838932889616)) (node (node (lf 16040583343) (lf 9298239994716249522262) (lf 16040583343) (lf 16040583343)) (node (lf 16174948559) (lf 7453232280287582666764) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511255) (lf 882795691481907236) (lf 69827109511255) (lf 69827109511255)) (lf 8855274910680699322396))) (node (node (node (lf 41784394874893) (lf 9371783751342576058408) (lf 41784394874893) (lf 41784394874893)) (node (lf 16845889723) (lf 141303216979988) (lf 16845889723) (lf 16845889723)) (node (lf 138003676356811) (lf 882783597793673230) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881521099734106334) (lf 107757643006002) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 50029859676187) (lf 8855355988668131672116) (lf 50029859676187) (lf 50029859676187)) (node (lf 117111747322053) (lf 1157552658723962918) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445732885817342951584) (lf 134148203626516) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359063) (lf 9003083073541012045894) (lf 3359063) (lf 3359063))) (node (node (lf 10920940896786848227366) (lf 9298113886230101524552) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 121509793849485) (lf 1157555961688080488) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203773255855) (lf 127550328553498) (lf 140203773255855) (lf 140203773255855)) (lf 6715425574329711493144)) (node (node (lf 11879686289) (lf 10805583898) (lf 11879686289) (lf 11879686289)) (node (lf 51132995625029) (lf 891789697536802828) (lf 51132995625029) (lf 51132995625029)) (node (lf 1117028513516011702) (lf 891802891676336164) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 9150566931048665137180))) (node (node (node (lf 43433863553039) (lf 9298239969427482083368) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091061) (lf 141300532297754) (lf 16980091061) (lf 16980091061)) (node (lf 14832853205) (lf 9224281842053018107918) (lf 14832853205) (lf 14832853205)) (node (lf 3482023) (lf 1098989367538040882) (lf 3482023) (lf 3482023))) (node (node (lf 990895282853224588) (lf 7379535399074901999670) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 13826064583) (lf 141302814277682) (lf 13826064583) (lf 13826064583)) (node (lf 66527500509225) (lf 1107994367903711252) (lf 66527500509225) (lf 66527500509225)) (lf 3449251)) (node (node (lf 12550791341) (lf 9298239989218691383372) (lf 12550791341) (lf 12550791341)) (node (lf 100949364644900102929432590) (lf 639588114645499916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9445818464106941382832) (lf 1071965570347876378) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 7600770212876601507868)) (node (node (lf 64325524299797) (lf 1157560353560641548) (lf 64325524299797) (lf 64325524299797)) (node (lf 134155184308437) (lf 78070828662798) (lf 134155184308437) (lf 134155184308437)) (node (lf 136905775456473) (lf 1125990074984054820) (lf 136905775456473) (lf 136905775456473)) (lf 9297942726354516951070))) (node (node (node (lf 9731956877) (lf 8043744281021662281772) (lf 9731956877) (lf 9731956877)) (node (lf 17114325179) (lf 747687708901818404) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 127550328356884) (lf 6375989279) (lf 6375989279)) (node (lf 3490077) (lf 9002902928456405270596) (lf 3490077) (lf 3490077))) (node (node (lf 270353) (lf 9372026953419035902006) (lf 270353) (lf 270353)) (node (lf 15638012103) (lf 1107993271278157892) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052578913616040) (lf 1126027458379579412) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3539327)) (node (node (lf 11611185293) (lf 9298239990318203011150) (lf 11611185293) (lf 11611185293)) (node (lf 8191291231262545068174) (lf 1125976880844013580) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664576181) (lf 1108013059601661978) (lf 139104664576181) (lf 139104664576181)) (lf 6862999529118679597084)) (node (node (lf 65424633258023) (lf 1098966829294845966) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 1107963581577773070) (lf 1777753) (lf 1777753)) (node (lf 140204713140459) (lf 1125991174495420454) (lf 140204713140459) (lf 140204713140459)) (lf 7527109338470707314718)))) (node (node (node (node (lf 11275534480) (lf 9298140884738121613342) (lf 11275534480) (lf 11275534480)) (node (lf 12416622761) (lf 141300398063636) (lf 12416622761) (lf 12416622761)) (node (lf 67626206978123) (lf 9002758783581515202574) (lf 67626206978123) (lf 67626206978123)) (node (lf 2089087) (lf 9224281855247157641254) (lf 2089087) (lf 2089087))) (node (node (lf 1761439) (lf 8855364992568851546158) (lf 1761439) (lf 1761439)) (node (lf 1515681) (lf 882796790993436705) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 91264968343572) (lf 1827025) (lf 1827025)) (node (lf 3506497) (lf 9224480030123436720196) (lf 3506497) (lf 3506497))) (node (node (lf 30239724216359) (lf 9298239979323086733370) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436448843) (lf 1157559258209747018) (lf 5436448843) (lf 5436448843)) (node (lf 69276749652046) (lf 891803990382395418) (lf 69276749652046) (lf 69276749652046)) (lf 9371864802941729341456)) (node (node (lf 8781505959783715618958) (lf 9150666044325327929434) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432081) (lf 9002758782482003574796) (lf 14027432081) (lf 14027432081)) (node (lf 69277286588502) (lf 1044925280483164196) (lf 69277286588502) (lf 69277286588502)) (lf 8043681221830785957916))) (node (node (node (lf 112711552966797) (lf 9150503887250951602216) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094124061) (lf 141303619682324) (lf 4094124061) (lf 4094124061)) (node (lf 1126021967399051466) (lf 9076680867865308987406) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 9445881518900173848766) (lf 1107993268392067122) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 49481915793435) (lf 9298086853637220974644) (lf 49481915793435) (lf 49481915793435)) (node (lf 116561924391109) (lf 1107976778603741222) (lf 116561924391109) (lf 116561924391109)) (node (lf 16242262244) (lf 909834881834975252) (lf 16242262244) (lf 16242262244)) (node (lf 3440993) (lf 1098989367538106442) (lf 3440993) (lf 3440993))) (node (node (lf 11342766245) (lf 9298276015816687157320) (lf 11342766245) (lf 11342766245)) (node (lf 990906280989769868) (lf 1157562558757945448) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1144046262788145326) (lf 137447141163034) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 9371864807339775852568)) (node (node (lf 32439284441139) (lf 137449759055994) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158293) (lf 9076689873965052117004) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393833) (lf 9076689887159191650340) (lf 66528440393833) (lf 66528440393833)) (lf 9298275991627431346204))) (node (node (node (lf 113811198828687) (lf 7822230229749414133804) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228341815) (lf 17247649818) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 1107963581578231822) (lf 14832804045) (lf 14832804045)) (node (lf 3457297) (lf 130849266352178) (lf 3457297) (lf 3457297))) (node (node (lf 52231030431771) (lf 9297996782744185028662) (lf 52231030431771) (lf 52231030431771)) (node (lf 57729259987013) (lf 141304022384690) (lf 57729259987013) (lf 57729259987013)) (node (lf 65977744687144) (lf 1071967769371164692) (lf 65977744687144) (lf 65977744687144)) (lf 3391869)) (node (node (lf 12483674284) (lf 9372081008709192351820) (lf 12483674284) (lf 12483674284)) (node (lf 131405666967751) (lf 7305550241306580729868) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846348531) (lf 111056177938458) (lf 16846348531) (lf 16846348531)) (lf 8855148809891132719132)) (node (node (lf 103366442524836) (lf 1157516373229092878) (lf 103366442524836) (lf 103366442524836)) (node (lf 1761367) (lf 1107963581577723918) (lf 1761367) (lf 1761367)) (node (lf 9445854497302006923448) (lf 9003083054849314373668) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 7822230222052832739358))) (node (node (node (lf 7674638256168252850316) (lf 9150666019036560490540) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325167) (lf 882795697723179044) (lf 17114325167) (lf 17114325167)) (node (lf 17114587355) (lf 137447140966420) (lf 17114587355) (lf 17114587355)) (node (lf 3424553) (lf 8560199085085080240196) (lf 3424553) (lf 3424553))) (node (node (lf 1319057) (lf 8043681238323460374586) (lf 1319057) (lf 1319057)) (node (lf 14564270277) (lf 108862456348742) (lf 14564270277) (lf 14564270277)) (node (lf 16846250187) (lf 1108019656671526932) (lf 16846250187) (lf 16846250187)) (lf 8043483056850111528976)) (node (node (lf 61026049777679) (lf 9150566961834990714964) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092016033906830) (lf 909804095509053452) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028021) (lf 1126034055449444378) (lf 139104933028021) (lf 139104933028021)) (lf 8855247889082935050268)) (node (node (lf 12416639143) (lf 1125977980355747854) (lf 12416639143) (lf 12416639143)) (node (lf 5973401625) (lf 7231862345302922264590) (lf 5973401625) (lf 5973401625)) (node (lf 9372081034555501134010) (lf 8560172046994641551398) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 8043618172535514284062)))) (node (node (node (node (lf 109962438312080) (lf 9372026940224896368670) (lf 109962438312080) (lf 109962438312080)) (node (lf 1531963) (lf 141300800765972) (lf 1531963) (lf 1531963)) (node (lf 52232909905947) (lf 891790796242960398) (lf 52232909905947) (lf 52232909905947)) (node (lf 69826975227967) (lf 1125991174495682598) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1253401) (lf 9298276001523035996206) (lf 1253401) (lf 1253401)) (node (lf 2105505) (lf 891803990382395425) (lf 2105505) (lf 2105505)) (node (lf 1810641) (lf 1107976775717404692) (lf 1810641) (lf 1810641)) (node (lf 3424585) (lf 9224281872839343685702) (lf 3424585) (lf 3424585))) (node (node (lf 100617059377319) (lf 9372080998813587701818) (lf 100617059377319) (lf 100617059377319)) (node (lf 5167996941) (lf 127554154201170) (lf 5167996941) (lf 5167996941)) (node (lf 140203907735787) (lf 1071947978161569818) (lf 140203907735787) (lf 140203907735787)) (lf 6862891440528599253016)) (node (node (lf 3288670225) (lf 9372063002007264231514) (lf 3288670225) (lf 3288670225)) (node (lf 50033618231379) (lf 76971317280780) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775538391) (lf 7453367401470543560740) (lf 136905775538391) (lf 136905775538391)) (lf 9371864809538799108124))) (node (node (node (lf 918828892453732493) (lf 8855364989270316662824) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094009373) (lf 90170758299674) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 8560181040999756775438) (lf 6241869909) (lf 6241869909)) (node (lf 1056889) (lf 1044943972181000242) (lf 1056889) (lf 1056889))) (node (node (lf 51129237069845) (lf 9150566944242804670516) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630279) (lf 107762944606258) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1098986069003108372) (lf 16443547845) (lf 16443547845)) (node (lf 3539297) (lf 1099005860212703314) (lf 3539297) (lf 3539297))) (node (node (lf 12416524455) (lf 8855392030659290234956) (lf 12416524455) (lf 12416524455)) (node (lf 44535523139655) (lf 1126030759531855982) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211025) (lf 1044942872669356058) (lf 7584211025) (lf 7584211025)) (lf 6198817663272125448220)) (node (node (lf 3892756531) (lf 141296639819788) (lf 3892756531) (lf 3892756531)) (node (lf 51132995510293) (lf 9003056020057410568204) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445950943320) (lf 8781559996377811468324) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 8043537107742221467678))) (node (node (node (lf 927837191354318991) (lf 8043618180232095678508) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4228309023) (lf 141303216979994) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 9224470993237368012814) (lf 6376087639) (lf 6376087639)) (node (lf 3408153) (lf 1071984262045827122) (lf 3408153) (lf 3408153))) (node (node (lf 10551960982613844549646) (lf 9150512902146787754038) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12101532535098593321030) (lf 107762944720964) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 136905372803241) (lf 127550328815636) (lf 136905372803241) (lf 136905372803241)) (lf 3506557)) (node (node (lf 1417261) (lf 9150548944137946316878) (lf 1417261) (lf 1417261)) (node (lf 113813078204559) (lf 738667307118788620) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867061) (lf 1107996566926999578) (lf 68727597867061) (lf 68727597867061)) (lf 7822176177757792567324)) (node (node (lf 134153036538020) (lf 882783600947789838) (lf 134153036538020) (lf 134153036538020)) (node (lf 65427317907527) (lf 78068681228302) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827377979451) (lf 882796790993535014) (lf 69827377979451) (lf 69827377979451)) (lf 9297969747952281223198))) (node (node (node (lf 46732801187861) (lf 9372080991117006307372) (lf 46732801187861) (lf 46732801187861)) (node (lf 466993) (lf 909817295487451172) (lf 466993) (lf 466993)) (node (lf 17114587343) (lf 891802890870751252) (lf 17114587343) (lf 17114587343)) (node (lf 3457325) (lf 9224281871739832057924) (lf 3457325) (lf 3457325))) (node (node (lf 2953117733) (lf 9371864826031473524794) (lf 2953117733) (lf 2953117733)) (node (lf 50033081294923) (lf 1157555959406379078) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389533741) (lf 90163309215770) (lf 8389533741) (lf 8389533741)) (lf 8855148803294062952464)) (node (node (lf 11879702695) (lf 9372026969911710318676) (lf 11879702695) (lf 11879702695)) (node (lf 5436465169) (lf 7453223273088327909388) (lf 5436465169) (lf 5436465169)) (node (lf 139104664330421) (lf 7305658340891777351716) (lf 139104664330421) (lf 139104664330421)) (lf 8855256896282189807644)) (node (node (lf 1107989974287311014) (lf 10804740116) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973286937) (lf 8560027918612425900046) (lf 5973286937) (lf 5973286937)) (node (lf 9372076526007534436538) (lf 9224254833649393369126) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 9371783745845017919518)))) (node (node (node (node (lf 42334217707533) (lf 9371765736944066543656) (lf 42334217707533) (lf 42334217707533)) (node (lf 67623924949019) (lf 127554154201108) (lf 67623924949019) (lf 67623924949019)) (node (lf 50033349713947) (lf 1071934784022134798) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138711701987074490430) (lf 9224443984833743274022) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1515673) (lf 8043618184630142189620) (lf 1515673) (lf 1515673)) (node (lf 46184589230149) (lf 1157536166049300518) (lf 46184589230149) (lf 46184589230149)) (node (lf 2105561) (lf 111055640870932) (lf 2105561) (lf 2105561)) (node (lf 3457359) (lf 1107994367903809606) (lf 3457359) (lf 3457359))) (node (node (lf 12215238823) (lf 9371864833728054919240) (lf 12215238823) (lf 12215238823)) (node (lf 114912724082885) (lf 134151224066130) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735727) (lf 107756703334426) (lf 140203907735727) (lf 140203907735727)) (lf 8043492068447412797464)) (node (node (lf 11879702697) (lf 9372081028500401651824) (lf 11879702697) (lf 11879702697)) (node (lf 6040502355) (lf 7453367388276404027404) (lf 6040502355) (lf 6040502355)) (node (lf 140204310421719) (lf 9002893903664964468772) (lf 140204310421719) (lf 140204310421719)) (lf 9150539909450900865052))) (node (node (node (lf 3154255887) (lf 8855419032465845207080) (lf 3154255887) (lf 3154255887)) (node (lf 12685107373) (lf 10804936730) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 9224263827654508593166) (lf 6241820749) (lf 6241820749)) (node (lf 2105593) (lf 1126008766681628722) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736230924) (lf 9372026952319524274228) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5839118407) (lf 111061479538738) (lf 5839118407) (lf 5839118407)) (node (lf 1908841) (lf 108857154650132) (lf 1908841) (lf 1908841)) (lf 3539313)) (node (node (lf 12416524453) (lf 9150566957436944203852) (lf 12416524453) (lf 12416524453)) (node (lf 43435743043599) (lf 1157562559563251828) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225898279995991730552880) (lf 1126007667169984538) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 6715326497336932417564)) (node (node (lf 33538661834789) (lf 1157552656979132428) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704738771141) (lf 78068681179150) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955257345633878072) (lf 1044925280483426340) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 6862972508620426952734))) (node (node (node (lf 10035389081661512728588) (lf 9150503889449974857772) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8523341855) (lf 141303753916442) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 107756703137812) (lf 6376054863) (lf 6376054863)) (node (lf 3522841) (lf 7453376426261984362564) (lf 3522841) (lf 3522841))) (node (node (lf 1318945) (lf 9150566945342316298294) (lf 1318945) (lf 1318945)) (node (lf 128106595147973) (lf 1071964474259128388) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621449384) (lf 137447141425172) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3408255)) (node (node (lf 11068316686594672459788) (lf 9150566958536455831630) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 131406606491847) (lf 76971317035020) (lf 131406606491847) (lf 131406606491847)) (node (lf 68177774944308) (lf 135247849734170) (lf 68177774944308) (lf 68177774944308)) (lf 6862972507520915324956)) (node (node (lf 65424767508531) (lf 88520216166414) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804653068487) (lf 78070828711950) (lf 135804653068487) (lf 135804653068487)) (node (lf 69277555056698) (lf 1044926379994791974) (lf 69277555056698) (lf 69277555056698)) (lf 9150404802561591132190))) (node (node (node (lf 46182978256917) (lf 9297996778346138517550) (lf 46182978256917) (lf 46182978256917)) (node (lf 1564849) (lf 1157552658589745188) (lf 1564849) (lf 1564849)) (node (lf 761945) (lf 1071946878649925652) (lf 761945) (lf 761945)) (node (lf 3359031) (lf 1107993268392181828) (lf 3359031) (lf 3359031))) (node (node (lf 125905692598437) (lf 8043735281518988918842) (lf 125905692598437) (lf 125905692598437)) (node (lf 6040436811) (lf 1157560357452955718) (lf 6040436811) (lf 6040436811)) (node (lf 8322416684) (lf 90165456699418) (lf 8322416684) (lf 8322416684)) (lf 7822230214356251344912)) (node (node (lf 12819226791) (lf 8855419057754612645974) (lf 12819226791) (lf 12819226791)) (node (lf 5436416017) (lf 9002749775282748817420) (lf 5436416017) (lf 5436416017)) (node (lf 9150688575524852891828) (lf 8781397866791225835556) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 7600896313666168111132)) (node (node (lf 3825639449) (lf 141298250317844) (lf 3825639449) (lf 3825639449)) (node (lf 16711885015) (lf 9224110705267177717774) (lf 16711885015) (lf 16711885015)) (node (lf 8389615709) (lf 9002902911963730853926) (lf 8389615709) (lf 8389615709)) (lf 9298077834343338311710))))))
set_option maxRecDepth 524288 in
private def p32098 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x234c31d864111ce18f427a88ec8e5318ec32088e70c7e23ac7ba84c3103e002c381800d0e523df47bd84a309323e0419982a705523e0c7af885300363d843bd4f5f8c761904473863f11d6130c40f863d052a0a2c0b58f5f01fa160a7c1c63d0c7623b431f88eb11b6155432088e7052a0a2c4e284f70b06214c07e816a9f0318ec32088e7070218fc47583f901ca00647bfc0651ef31934322865901353dd624f84991efe3dd47bc83c49eff18ec31f8f7d11d53dd631d863f11d6236c1f8863d11da155431885bf0d92191c33886c50c8a193432088e709ea234c27b88530946126414a828b1ef63dd4199816b05520bc40788b290252160c07e881e9eeb0064016870301ce3dd27bec205040e207c00687289ef706640cd881f00161c0a7bcc63b0c82239c31e88ed054e13d44694f7783363dd61c080649ee7108c5834f7181ca02727b7c6d10d9d3db61dd86b30d8503d607a8a7e8da71b1c3694f5f8c7a18ec476863f11d6236c2aa8f5e9ed7192c32f4f69805e3d827b3cb09165e18ec24c849108522c6420e88e29ecb198c321865701393d8e1508ae49ec3126414b828b018d3d7e4e2863b09320a5c1458f5f018e1dea7afca5b016628ba7aec28b05061de4114493f8c8218fc49f84f5131d3d6e0e480fa9eb30a0c24880dc9e63122479883bc9eaf18cc21b85db1ea712247a9861a9eab122430f8f538db61aaa7a8c2451e9f03ac0614f4b81d611347a54f4d8a9a12ba7a5c46d094d3cf61c2846d1e8e3cf4253830108060ad22a4c641072215224dcc9b913760a627a4c6410a913d1e223844905693d164ff89fd05313d0e276852a9e831a2413d4f3f8a6a144a79ec3851e7a129a797cf2f04f53cf616e83669e77153c2d14f398c961ada79bc6450d893cd624486630da21ab2799c0eb08aa00bc0624f318d5a1ace36886a28c93192435984889e5f1a1c36dc6dd0db53cb6180842a9e57371c20f8dbc9e531b4433d4f2794e229bc14c4f2589660aca791c4db0ba13c8615383c29e3f153c2574f1d89e212ba78dc0fd0486074278cc4bb06553c5e27684ae9e2b13cc1854f138c4216aa341c6dd0d05187e319861e9e2318d4222827b017e1a24787c6d10cc53c3631c853f04f61ae435d868c9e17059c0184895897212ba353c6dd0d4d2226320863d0c76226444a84f5111120762518297052a00b403740c9866a0bfa058c0c901611de63bc84e90c8218fc31e863b103a153c2f6852b0b46102c1e78189073e00044f0481d8ef213a4320863b103a14a2784c33f05fd207640e877909d2190431e863b1e1217cc10b852b03123b8400089ec9e131de4782835d06aa3b8a783c54d0af13c1624c849108553bde27488df8c8218ec294481d8ef213a4320863b0a56062400089d28ef318f431d84f1103a17cc2f6854d0a9e1de446f8acb159a2b1455c83ab073a0e6c43c83cf07aa0c2455e830d053e28ce16682c891bf085c46f8ee114653bc60b3810a91bf2cf40f3887a8ef3085c3bc8ac51dc22c8a3bcc2171de21de446f8acb03ce2cf246fc8df03ce28ce76e8a3291cb3b7c54348df8c7e18ec56688df10f20e7c2c5858d132d237e185833511be16341ea8515157a05bc1ab89d291bf0e6c46cc3af140d1de610b8ef10506043414881f70fbe1de41cd887b075e06dc503487b836e2b2a43ccac1083e29023efc1b715991de61458217021a126414b887b06120c2c19280c50fbe1de40db8a408fbf18fc31d88df0b0e238a3bcc6410c7e0a54141839711b2161c47287790a12029c43c87df009e063a46cc63b093e12641e388da90f7190431e863b1e0a3bdc2c388e711b223b4285887b028e13dc4294f05879e128c24888e906c93bc65648ee1166923a617082c8903b102c474881d1e0a12ac5628ef1096212e45638a6d024618fc31e80f9073a06e41d0857c9e0b2074474840b09e212bc2a68ef1958a2b2c7808ab8903b13c424c8491085620744748ac50816043414a8283095e153c2f58acd02aa063c1cf83cf07aa3bc455e481d91d22b14205810d0c8218f414a8291051612ec25b84b3028a2b2453681d115962b1c29a8123103a3bb44234f03864a0ad2780c3ab07393bfe05980ae9dfb0f3c1cf4efb87aa0e7a77cc55703693bb62ad839c91d31264248842b09e23bb42a6854f0bd623a45908ef9000a2bc277ccb1d021a0a0c14a8ef906ae063c0aa4ef99646079c0868283052207dc1638ef70b5e0b9c58c4ef78c8218fc31d88eb11ca141c46b4ef585be1372474c499092210ac20588e9167a0434141829502aa063c1cf83cf07aa2bec778c357059523a6778810d05060a440fb840b11d13bce1d582a491d318fc31e81b311d20e72778c40b03ce2cf41ce8eef875e28ca776c40b09e218fc31e863b0bde085c25781b703b6079c2d28b230c7e18f40da839d03720e842be8b3d1dbe0eac54384bb15d13bae0e1812301f13ba60028aec91d315642ad88e89dcf0c5c17e4ee5816601fa771c001000a276a770c1e7036d3b7e0e181b49dbb07140da4edb861a0bf276cc58b12d53b5e53c812316113b5618882fc9da7048408a4ed182ba0c5c767c0b3004d3b3652b8b0b083e2c72765c9630a122572764c4f909f62642763c6410c76060c2954ec5867a0bfa761c37d0332131429f4ec1852a0a4408b81449d7f128c24f82c305e5) (ReplayFast.packedGroup 6 0x190407187290c7e26742518297052a02643998f9708f60fb44c480890116205c07a825701ae00ec03787110c76190431f899d1f2e0fd449683ed1312195c04c873304021a2431e899f0476038c31880890116205c07a825704f6065c00688489f33001c004882a81a31ab4335863d0c7619044cf844501c61ca431f899d0c62128c14b82950b1603d4043881708c61224068803b00ba01bc3884f658c7618fc3208f6513393e5e31d863f0c822674100863d133e155c31886c30b76195c04c87331ecb021404189890b1603d204cc20101c60fe403880988e5318f431d8641133e18fc4ce80190c961ccc07283f9040e1ca445f8f851ec93e56072844500e202fa338c6bb0ce11ca6394829105163e440e784b91f27059c0834f5f81ca3d7a7c8c2910516074a394c72905220a2c09781ce8cb31b1c32c4f658f5a11140388f65017d264e345827a8e53190431d863f133a1ca440b808d011e03d44c485a90b16297c5588acd0ef23d745a18911843e2442394c63b0c82192c399863f133a081c1fc80e50e52190c32b809a8e5318f431d8641133e0a2c24c829701861eb411d84450c961ccc394855301ca006431884910cc61b3c05e8607014e174c21689929f1f1c3c0a447298c7a18ec320899f0c7e267424f8499052e0a4414581d3078e030c45f89770e52155c5174f8d85220a2c0e84f8b896613727a1c6410c763d0a7c4c3630a5d3e1e072809d00ca1a0632c86c70c99192e320863b0c7a267c31f899d0c6202047c280850106205c3d6898901ea16a41f6858b03fa095c52f8acd014a3be448885bb1eba1b340f6864b0d0119fe36e867e9f0b126414b828b01853cd679a80bc9f07128c24c8663017e00641994f818d963dee35a865c9ef3190431d818d0a553dd60fa85a4817f08ec05f4943840216fa415c6410c7620ac26089429057190431d882b12593d9e36986aa8c8f191c32746d38dba19a2352c6d30d493d7e04e86d1017d3ca610f81b69d8f18fc31d83e30b45253614a828b129300cc0b54797857a0a8a387c6410c7a18ec3878797133d250e2638848927312e408448ab95d20c44588482b898620aa3cbc4f910ed1c3e320863b09ea13ec43841498e1e22ac258814905160a440e7889d0f2d247e1458283022e23de114815491d707d42d448ab8c7e18ec4a6863d129e0524148828b03a222ac2ab88d1950a2b2c0e08a2e913b0bc415848618c8218fc09d84de9067052431d863d129e19044a48295051605ac430472f8c96194a387c63f0c76253432089490e1e20cc2618ac7029229fc148828b1446073c397470f91a218ec31f894d0c822524387891f09822b1c0a482910516073c0a488d10c7e18ec4a6864112921c3c48f84c114fe22ac0e08a228e5f0704455470f85160a540a4816b0c76006431f894d0c822524005800d0e1e1cbc073819b070201941fc82071ef1052631d863d129e19044a4886102ce05223cbc63f0c7a127c24c83c50af90526078863f0c76253431e894f0c82252424c82970516052426084c3123e20cc005870f113a039c46880fd115608d406387970402003439783f900e202740e58f290cad234e2768ec691a318ec32089490c7a21844a7489d8c7618fc4a686411292052426188330c7a253c2ab88ab01fa218627b886091131b242df4853896a190431f813109bd15ee0f380f4829318fc0a484b50c82050c26f41498c7e18ec4a6863d129e19044a484f710c2052425c81031652155c45541498c7618f44a7863f129a052459485570bf61554597857b0a9e2c645638b2b0366162c1cd457b89e218f431d85ef042e06d456341498c7618f44a7863f158e0524429857b0af206e41d08b190c7a18ec0da839d042e17642f78b2e90a718ec31e863f09320a5c1458853115615f444480c714460424158879700e20034397488987420a9456e4853963218ec51185691ebe24e41d68adc829318ec32089490c7a253c27b8861029213b42798889164e2c2428582fa8da3198c3688656903f191c35c47e391ee17644a1477b8c8218fc26f800d09b91dc6320863f16522a140a184e48d3316fc16c86c90b071aec34c457d8b0612ac2be472980ea01cc3b844e78c8218fc08180fd09cd1c0e325867481eb03d43f18645893e12641e340f58c8218fc3948f750aa618ec32088e70c7e23ac39488d109820fd431e88ed0946126427b84f510a6234c7b38333003200b401787030ef619141028201103e227407e80f49ecf18ec32088e70c7a23b431f88eb0e52234426084f511a613dc429855307ea0a4414584b71f020064192802d005e3d9c381877b0a9a19142bd82051ef6207a7c0c63b0c82239c31f88eb0e5223442608a2309320a5c14589bf018e1dec46dc0b314a51f8e31d864111ce18fc475872911a2130431e88ed11b615543f18f7d85663c9425b8b288fc718ec46d8499094618ec31e88ed0c82239c39488d109ea234c19980190c7e23ac2608291051613dc429802d005e1c0c3bd87e3040a080440f889d1ef703f40e74f75896213727afc4b70569191631e863b11da08ec222864111ce0e040cd80e70c7e23ac31882970c891f8e31e863b11da08ec222864111ce0e040cd80e70c7e23ac31882970aaa0fc4322c5bf0d861b1432186450cc6193435780bd00c21224066803b1eb21f8a394c63b0e52)) (q (ReplayFast.packedGroup 6 0x1a7416c829b0c62197435a86cb0b7e021c24f8499076a1b161e6897c8d330db40c7863d0c7625b404488990a1618f431d896d0c822264297804713c91a5635e86698d6a19422dbc19b07020182043c087097e21242a9863d0c7618fc4d086410c620a5c24c828b0b6e1a6406387b30ef61cd410383f90b7e1b14363864d0d2a038c044863d0c760a541458713001e066c1c081430cd11dee04388490ef51a6604388490c7a18ec34c877b0e691a6600c8087097e154c31e863b0c7e2684044863101ca081c1fc85bf0d8a1b1c32686991eee1c4a34cc63f010e16dc42486410d2b002c26f408b8c7e022a334c065003605ac43b45b98c7618f439a8297093e126414580c30f6601cc1e2897c8b6f18fc04388490117190426e40878516126414b80c3010e18ec31e87b301c618fc4d080890946127c045820707f216dc26084c312622134179800b018a1c4c00c819b07023dfa2dbc63d0c7618fc4d0808b07f2081c46d87b281a70c74199894e8117021c31e863b0c7e2684044873501a6003442684c30115034e31d863d010e18fc4d0808912621304045c63d0c76127c24c83c5102e25f2043c63b0c7a1ecc07185530c7e26840448631053616e4498837d09820fd45118b190d320b64138827703fa081410386950d361a5c476884d0e6a1b7435a86c7000e19a4365864d0e26022c04385b700ca263440d80b307a6034a2dcc63b0c7a1ecc31e863b0c7e26842dc88bf840a081c426800d0e6916e617085530c7a18ec31f89a1011218c42dc873507f22444261884d00161c4c0cd8381122a16ec48b894f054e25f40398a1b117e284a48bc0e3003a3dfa48ac0890702066c31e863b0c7e26841fc80e30d8a1b2c36386b50c9a1974032809d003a01cc4a782a712f9244631e863b0c7e26842dc873507f2236e07185530c6216fc36586b50cba026a2dcc2e101c621242a9863d0c7618fc4d080890c6200240068713109a066c1c084c316322bd445f8b2b0b72152c36285790d8e0a9c326894f003a019245fc63d0c76127c248858507aa0f944c6469986fa13041fa869890e318f431d808909f2253a424c4b9096e20ce31e863f093e1264148828b078a073c2be481794462b741d68b188f5b152c3d5c4b1095d1e36044863d0c7613dc00d87b28ccf1ad433347558a9612ba335c2e1002903161458283018a08a4062854d0eaa15343358f8e8eab128c24c832f066613cc367c4b7095d19ae3d6814b095d031624c828b052e031431e863b0e661ca433584ad02aa205c33d8a650d9e1ecc3d585d90f1919ee33d87ab0f1a02ac3aa4817852e3d64027808f05951b3e39987290cd612b440b815502a6022431d84a309320a5c14a828b05060cbc0b58f150d9e0d547ac818f10a620ac33dc67b0fee029c486482b94ae14d4529481789320a2c14b80c5011218f431d8149061220ac27a881701a120ae044863d0c7613d43d9466b8932128c33584f3065e18fc31e84a90af2127c1e2882785c20ac240bc9990152245a3d6c295051612e40b547338c7a18ec2a684f10bdd1ca624c8491085919ae33581528e2326fc52980b3144519ae44a866a8d9f18fc31e84a309320d5c182830b095212b416385790d870a9c19946a385c2004a344c0890c7e18ec48a84c3104d19ee05480a5102119ae14a828b02d5198e5538b2b03ce2b1a325c2e10565190e170801081130a2c3948499052e18ec3208089018e1eb2068ca4b062e26ca044c66b0c7a18ec320899f0112190c33180d105220a2c3258733039e3e5445f466b8c761904394828b052a03440b588710932128c33d832f052e006c0ae871100de13cc0a8815303023d7453440d181a2022432186a30c7a18ec320899f088a1ca431f899d0946126433d833305360a9c4bb855507e219ac1de467b8c76190431e899f0c7e267433d8557117e154c7c8467b8112190c33d81490d9e198c31e863b0c82267c11d84450c62126424886070ba61b0c18b8689142e13cc387c42d06111b0e2e9863d0c7619044cf823b088a038c394828b050602f41148911136d1a2631d864102920e8439484a3052e0a54059801d062e1c440378a4b09e60c1c184833506ba102c287839d163919ee0a4863d0c7619044cf863f133a25dc2aa83f10cf61a8c331844501c602fc18e83bc8cf7190431d866b80e619aa32bc3111371139e25d82b281a318ec32080d10cae139c45f80710cd7192c39946578e52190431d863f133a20ac27288db137d139e04486430d9e18f431d8641133e08ec22287290c62128c24c828b050603f47c885530c0e174c3878833065e13cc114815281a318ec320863d133e0224321863f133a08ec33d80f101a222fc32b84e701fa20ac51146578c7a18ec320899f0112190c22280e30e52128c24c870f10663e0c19784bb020e04bc50184f31eba054a068c5570402072a044c63b0c82038c31f899d0cae0224399809987f2081c04d40898d861ca431d863f0c822674318808513120fb404487111f32001c004884909ca08144df8a230b7a02cc06840898c7618fc320899d010a2624044820501322122044c63b0c82022445f808513121b0c148863b0c7e19044ce83ed0c620a2c7b281d30aa616ea04cc63b0c7e19044ce83ed0d5a18f44cf844501c618c4006892d06fe12242318081102d022633586570c76) (ReplayFast.packedGroup 6 0x1304441484d92b614244aa466385220a0c0fb866301e921264c085d713051ece2c685e28f1b266c42384c712551dee31e80f5119a175446747718bb6176400347358e26258c2eb89608e2718f431d88f911fa175447d46c58c7a052447a85d511e11ae60028ab48d3b001458140d185ea0344211865c8d373ba454f4699859e0a8233ac3171381197e42b85d710d9197618b89c88a1b143428580888ca7295c2118b388ca3000454f464f808a011c3e046458112142c44945b988460bf22b2c941127a13dc42e453f8a0e216c27b8934813b038c03982030139120e2b28573095d0f5e0d3806e876b0e2c22484a686f718e429f4375872601ba11bc63d042215bc2e640d389662272045c4891ece035a043c0e3045e02a405d40078c7a18ec14b84990516001c06187b2800f001c043863d0c76127c24c829105160f344be808b00ee0dd2045c0870c7a18ec31f89a105220a2c51780d312fa15641ba4007800e0bc400384b30115001e003803b010e18f431d863f13420224148828b01a625f41f882370982130c498884d001600341da87130e6a039c1c08063040e193c35d865b013a01d41bac1d3118908de31d863d01a625f431f89a1010e2ca42ac8f911189034e0438644813306040aa40298c8218fc16f8f8a800f001c06982e701a6026400380870c7a18ec31f89a10112127c24c82910516076411b88c509862134170800d00520f3439a807512f9034e04c863d0c7618fc4d08089126213040698237810e2ca453f863d0c760a44145869881a7022431e863b12620df431f89a107ea001c15b84c105ae1a6c35a86cb0132021c320863105220a2c26e84b303b20f5c4a188c4818f0814094409981e2001c043863d0c7618fc4d08089093e126404c8713018e24c4260877101a60f1c27340c7810e18f431d863f1342022417082e70016034c42684c31651026600380870c7a18ec31f89a101120a5c24f84990516026406387b3046e0b8417383cd01a625f45948a2f138a01dc261801b118a213407e8876846f18f431d828b09320a5c04c80c70f66022402d863f134224c400984c102861c4204cc0890702066c0738007056e18f431d863f1342006403286530d261a7404c893109820fd416b4099800e021c31e863b0c7e2684044849f09320b8417383cd12fa02640698b290986213400685b881a718f431d8087093e12641e6897d01320ebc3bd8ad8813328bc50783ab1435007e1928032800f18f431d863f1342022400384c1098624c442683b5001a002c39a871301ca081c1fc83811efe18ec31e80890c7e268400384c11262130c426800b0e26003439a84a3093e12fc179829709320a2c00c801f0132031c3d9801b00e221dc07e88c48133006431e863b0c7e26840438f610f661e3400e8877129e03f415388c512fa1564517401f8032022431d863d0c7e268400384c11262130c426800d0e6a007c014c0870c7a18ec148828b145e07644ff88c50386281a00fc0870c7a18ec14b849905220a2c06381d90f6601c446240078c7a18ec31f89a1000e22fc00383b501320bc41ba863b0c7a00a438980e7046e1ad4328806300ca034c35f86930cea1ae435d86c90c7e2684318801f109a00340a1873507f20f5c2df40d38032022431e863b0c62128c24c853f1092034c569401f803218f431d84a309320a54145812901e20ccc0b5894f003e21da11bc63b0c7a00a4389800701320bc41ba83b50c7e268404486310ce61af429f85050cbe043409d884d040a049a014c00701320bc41da80870c7a18ec31f89a1052e128c14a806f0016002400c884d0e6a081407283f9046e120c4be887110ee00a43d9807306f60274119865d118a1ad47c6867301e204a2241c0870903127c24c83cc846f18f431d863f13420fe400c8087093e1264016802b10ee1ecc11b86c506f701cc2218f5e86eb021c31e863b0c7e268404482970946127c24c8295090612041c0837b0e26253c037800b001200b40158019109a1cd443b87b3040a08dc7af80730d89026600383b5011218f431d8631052e128c24f8491052a278c1798af51092026429f838106ea0dec389896d129e01bc19283668133001c0438b29076a18f431d863f13420a4414586b90d7e1aec349867501321cd4006884d040a04a40788699944607640e488c48133196c4d5863d0c7618fc04c89a0876b022431e863b0332066c426800b0e25001e043863d0c7618fc4d080890c6224c41be83f5076a1cd434c8b2913c62bd4511877b05b21a6c35a86bd109214fc761819b109a001c38948498c7a18ec25184910a0a0d141b6896c8ef7021c31e863b093e126414d83b90d891a6631d863d076a1cd431f89a112620fd4044837d010e190431882910516139409d8143000e076438988c50336080432f85050a7e137435c84b30d760f5c444465f8946124414a82830d310ed631e863b0c7e268449883f501120df4320863101ca081c04d865d0cbe1ad434986cb0d3a16fc16c829b076a13940a183d7810e18f431d863f1342127c24c8291051607641e688c50ab225f21dac63d0c7618fc4d08631040e24c41fa80e50136197435a86cb0b7a02241be865f0d261a7416b86b7076a12243bd83d71036023c4c6477b93c6033452943b5811218f431d893106fa18fc4d083f501ca081c04d865f0d26))) (q (q (ReplayFast.packedGroup 6 0x12445768429120610744b1402d805a1a7431f863d0c76030c278854f0bda16942d1840b079e07d41cf8aa2818700b431f863b0e6a12b427985a503ea030a39ac02d0e6a1f7c4148835079e07d408f88930922128c41b836d109a0c2c2058003073e2782431c00313a521360b6883710ce3cfa41ac7df005a18fc31d88ea905320dc39a89808fbf1cd434e89888e6b00b414b8735005a1a7448b47a38c7e18ec2d281db13151cd601680c3052f07d448640c3906e1a741458283155226fc55a402d8186224c41b886309e600b4185840b0186260414b8663868a278477d89ec852f20dc431802d01861cd433187a31302124424f83e5136613cc183830b052e128c24f829501ea20a417988d7064a12bc03785eb0106003c08b81548f4720d459c40c3805a2454331402d8922218c279883709460db43318181121a05540ed8217109a218c279849f09220f94251883706da198c42d818102aa1e8c2f583090a9a24340ed821702a224443ef83d503b60234028802d01851e8e41b886309e61244251836d0cc624340c08151023612bc07f829505160234028806702d5030e0db828b052e1264061863f1596290450389b70b5e02cc3d1485b830225fc0aa4663893e12441f2869d106e0a441418aa9154e2ac40fb892910ee198a41ac9f3068a20d2426c1b7158d20a607a86410c7e20a44928117109a216c2c3888891fb000c4f94863906e1a744e788fd13fe219c4318b231622297c4aac41f05fd218e39a84a3106e12441b2869d139e23f44ff8867106a18ec278863d093210ac2f98217093e0f9407a81db10c60f54488c1b71589218e426814710c520d624f849107ca190431f8b43165e244407a8957109a25542618117106927fe251883709220d9448a48fd906e3b3447e49cf894620dc2488365093e0a441418aa915622a7c19e81f707ca03d24b5c5ed1107102c17f40f581ea18fc31d8882924b18fc31d808912d61304492499f8c2214d404449158302243404680589127000c4f1486792060cf44ee47358ba620dc251849f093212441f28867139e13cc1b28429133e245439a8535029a02243088892939f219c2e988370946126424889cf13fe292c0aa818114d30db452bc42d0615292e2e9897e93ff1a7455886110cc5273e43385d305160a0c4dfc2290e6926ce00189ec933f174c145828304522122433c5d30d3a20dc554886712fe05540c08981800627924bfc28b050608a2482c41d073d219e24c84910ba613cc214849f07ca20dc320863d163a24145858849083a052c4bf898109ee219a486c181023d1a764cf869d095618fc31d8005121a16942d181db079e2af4578898b836e1dc41cf490d906e174c4c6469d9316243427989b3095e153c34e49b39316243427984af0a9620dc0028af515f626cc183830d12b217ec27e49b3906e2bdc19a8f5d02aa05b44ac8512921b24344cfc0050ef22c0a486c98b0c7e18ec0028af115da107448684ad133b3bf42d1490d800a2bb4578841d15ea20dc24c84910ba610a4486895911b924360028aed13162bc420e821711aa1d5457d4735893212442e98429094620dc1b28713067a2b0424c84910ba610a431d88ed1496237410f850712191c4e38987710e6926662fd8b288e6b18f431d87348cc7022429a8662931b2bdc57f8af51606256430880889317043441b8779000a15ea4c4c003139d26162ad898a930718fc31d897d8b4a02442d149778c7e18f424c84910ef23d74216800516062af45238afb15e225b610f842112123be4485495b88160e7a48bca8d154628f4553863f0c7a128c24f849909220a2c1418229156a10b410f842106122374484890b09823be44778aad05e6235c153854b0af120de469863b0c8213b42958189106e000448b48d78946127c15482f281eb18fc31d88d71db203d246bc5870b1a235a4acc53515ed248e2d78592924317ec2ae48298c8220a449184c709862482491c6410c7e2594262892292a7128c24c894382ce0cca498c2971eb124b6042801090ef14d443b48839106256a482c905166920a6320863f105124465818911168524a64948ab090c7190431e895512b213dc431491595ea2cac1ea8b18920724544818af692532a6c1ea8aa2922f000c54d491586860d14576491187aa2c92467c491094600ec1b68b3915ee2c2c482833f119d241657b83d51639240e19f8b0a91fb2cd457b8efb163923ee0e080fa91db23b47b98a4e91db108420e8a4a908718fc31d8089132e130c42148e189321244217477b8ef61dc431e80f50ef6175c47048dd8c8218f404489910bae241a46dc6410c7a02242ea896691ab17ec2f048cf8c7a18ec4ac895b0baa254a424c63d0c7621243b889050baa240a462c6110842178a449c6410c762cd45888b23067a107444948bf8c22178a33ac4f50291194e24c8491085e190431e8b0b0ca619d42b2489d859a0484272489988460bfa449cecb1119212631e863b10922402448c217036d223e210839e907f190431f8929131e131c41f488b8baa0e7a2bdc283052207dc57b8b0315fe2a6c2bd8abc911314244b2484d8c8218ec426888a910723542c4895690ef190431f89850b1223723c6c6410c7e18f43c6457b8c2215ea41cc1db036d20de77189ce905320dc41c84c1105121c6308851490b7190431f8891111e) (ReplayFast.packedGroup 6 0x50449cc1cd12713e6e1d08f9988160e727cbc3b910c13e4625a814305ce13827c7c39b1f170b341e782c89f070c3415a4f7f85f613e4289434f869e3b0a7bbc20d0b993dd641382e1061a25b27b9c0051b4d3d9e0018bea924b0c444924f6580e23dc27afc0051cc13d7625b82b0924b29a419a89249eb313a47714f57827207bc08e4f51867a0bea79cc38d0a893cce1c385449e4706e42be4f1b831a1ae2788c4e90d9d3bce29a84cc82fb05f409ac13502353b8e2a687aa9db30bc47924ecb87420e72761c2db058d17ce16f82c68be317cc25685f096070c340694aff867a0b0257dc2fb0a16140257bc2e7058d2bd6336827a95a719b434241e980022fc20f0c1e903c21a1a55ec2e705911a7e34f86ae95370b7c1644a75861a0e8415a4a6986220bea52fc3ff0b99292e25984ae948f183c2f74a41879e23a2509c40b05f927fe444861c93db0b8416349e58242041a4edcd4900062f924e9c1db024204724e7c5af0ac126fe097811c936f0c4477949b3825e041a4c6c3111317107c17e46238a9a13a42fb85f50c46182414c412d839a04b449c4989838a06ca4c0c4bb021504ae095811a92fb04bc0824977825e046a4b1c38712c525b642d82c692c706ac7a4496186220eb4152495f824203da4acc6bb10c70bfc1e7886292af107c06482c69253063408d4925858e245e16682a0922b092c3064911838206ca481c3af073523f616688eb866a0b1a46dc3ad0735235e0e181b2919f04840b6811a8d9f1534367489389d220da446c3ab0735222632486e491070b3416348778bf214cc27e486789760ad2431c3350595218618882a490b70cd417d484d8ab606d241bc54d11291ece18b82fa8d8f0c4415046bb883e0e7a35bc2551ead1ad60718f10813b0fcc04e40bf81c602fa358c63f1e4516fe31b85be8b7b18dc2de40bd81c602f205dc0e30175186e319861a8c3b18cc30e46198c66186202fc0e700bd16ee31b85ba80cb039c032406181ce018204dc0e50135181e31a86068d531ad4354466d8d6a19b234fc6bb0d3d19de35d86768d2f1b1c34b44898d6e1222357c6b109111ab635784888d571ab4244468f8d56122213dc68f04f51a36346827a81ab038406a406381ce018a06bc0e101ad0f5e07783d686eb03bc1ba45b781ce16da043c43d010d1cd61078f1a80df03bc03740c181d603022a3c6410a8d151632085448a8719042a145418c821502306c63d0c19174631f85d08c5f18ec31745cf8c7e173a2e6c63f0b99172e31f85ca81bb03a406e462d8c7618b2315c63b0c5518a631d86288c4f18ec313460b8c7a182a36ec44d1ea11a761248f328d270b34264468b824e09ec345866f8d8e19ba348c5f90be91a1e13d84891e721a4233cc68704f5198e13d86930d211916033803486df0d8c1654369836e1ecc1cf414d86de123c1b440f58dba19e2061c611162900b6061802d0a9e260a016c0c309e200b441b863d0c76128c248814d01ea2bc455e869d10b60db4185840b148e0e7442682170c8a17ba07ac0c309e220dc25184910d3a1cd442d836d0616102c33180c310b600b40a680f503b6218c44884f10c8218fc31e863b0bde0554255811709bd03d642d8491094620dc1b6849f07ca03d242dc02d0e260532424c32502d51cd6016814d106e2604389c1810d7304ec08d469d89221264215869c81eb03d44d9469d829a030c278802d0c7a18ec2f68645895621820a6c0c3029a1de454d414d829a030c016877912522a8c4ad84f10c8218fc31e863b0bda3c54255833509ba15ee16682c0829b00144e740c3805a20dc320863d09461244148828b0d3a2bdc581857b157a19144298a750d72030c1b684f30f5a2bec0e881c30bf6001c45e8507115d030e34e86b913b62bc42bd8abd160620dc57b802d0c8218fc31e84a3093212441b28aed0852107448180c30e2625744af8961042e142477c888d15f605343d646b98c8a0a5c2bd46458d3a15ec54d864509e600b43d689768c8b1a745818af1106e128c24c849106ca2bb4214841d160620dc57b8a9b157a3d7438988dd148e141c10f85e28af720dc2518499092215ec32284f310b629a2322c57b0d3a2c0c41b8af715fe1844578863b09461264248836515da10a4061841d13b6258c0c086448af71a7441b857a8d3b1ae431f84ad0c7625f435c802d0952218434e46b98e6a1ae4016882983ea20d235cc6b90e6a00b43d6863f0c7a1264248828b050610b4114800515462a34556896d14791cd641b84a30932124439a836d14ae23f441b882910ce1264248842909460db4145828304521c4a41ac13b023920a624c84910852127c1f28b35119e279239ac85b0d3b1ae4141849f09220f9424c828b085a08a44248005125100b60168af5106e1904251849909221cd41b689db0d3a13c42798b0312b210a448188db12b91a7634e802d153618fc31d8829106a153c7ba4835905200b439a89db0922128c41b836d15e22af424f8aff07ca20d4185840b148e0e7442682170e662bec1d78a12909b06d40578077142520d631e863b15da240c07a81db036e085c44185f2905300b439a89db0922128c41b836d15e212645818a5715da240c3efc41d05fd1cd634e802d153620dc486873509e207d44c647358d3a00b454d890d03b62af4448809881872c0c578863b0932)) (q (ReplayFast.packedGroup 6 0xe842be49538112001c29a8998927f3f2c5958503096217ec59e46938c7618f425584a90d2617b418489a1097624fc4a98a711685268634984a9005a18ec31e84ab0bda2a2476389a094e318ec31e84ab09521a4c2f6863f0b4a076c0a98217139306dc56749a18d2612a4184830d1e2a0cd431d863d095617b459289a102ae05740a889c902da0c9479f8aeb165e0a9425883ab167d26867e58b2f096612c457589a1167d24fe59286410c7e127c24c84bb097212d457583c3167e2cbc1d585350b5e25ca349c983081612ac254863d0c761264248842d0bde1de410b802d0d262bb42598a71127e2b12538c4b5096606dc0ed8f07073e0e741e78a711ffe047426982c894e33b7c1d58a709e0f2c8476f8a7c95db2bb40db81b503b63c1c5918aa316322c8408e853502423f1a783c6410c7e18f41cf839d1e0e14d4044858d167a3bb42ac899a9e0f2ca45958eed0b1a001a576cacd158a2b1c565839f0a6a16bc1e78a3309911a4e2588aed159a2b14563839f0a6a0f3c04482c90b0e1a4a576c63f0c7a06dc0da81db037215f41d0839d16462a8c58c811d0a6a04847e4808895730b34558c2a115d5260e255898293d317543fb49bb864a0c1a4cbc00f09a600424c7c6050d0d25b6320863d123213dc48e48df87aa0e6a0a5c02d021f0b340a588df021e0b34469890e927f2b2c7c58ab8921f1de451e8aa312ae2a7a475c16d1f6121d6251849105920b1c1e7836b124621ae0ed890c821f21ac08782cd058e0cd45348f7515c121ae0878399059a23ac320863f0a6a12642488f3f099605b4090811b0ef210ac51e8aa3083e263a087c399059a2c2c29a88eb05920f3c78e854f16223cfc265859302da0484087811b153d0e6643a839908161304044886b029600b416688df962a0b1c19a82fb10f70c34413877090d718f431d8f1d0be215342a7821710d61de45584875805a0b341638873023e0244164487389461244469818106d521ae2d7858910f5163e097801487330b341cc830d0562052c2c78771962a0c44575458f8ee20c4478e854d0a9e163c57247719e3a15342a78b0f0b1f16bc455439985fa0b3425184990732400c195439982962c5416684bf05622bb456a82c9079e2c1c31f863d07323fb41d08f07161d052e2c7814b011217542e9849909220a2c141842f045223722c7c14b082b190431e84990ba6124421488ed13210df64c88771121d052e1be82cd0982105429a84f70bf613d4016814b0b1e2cd4163833505f217547db82c88f6325b4016458f89da216c46f414b8ba61264248842902963d0c27688d3031212bc2a587b0829718fc31d8b33163a152c20e84af10d6265c0a58ffa8ad318442c7441586fa13042e982cd097e18fc31e84a30932124414a8291109610540ab853509f2252c19582b3074210a44ca841d163a157459084ed11a612bc0a2856902151ec6556800113d1105625f85350a060c341888317056218f431f887315c226ec14a829102ce401a1bec4c1098a18fc31e84a309320df456a832b082a252c27c831d10e626f407b816714f110562e984f502921754470893e86fb26a4260837d0ba60b3431f863b0c62128c24c8491201213dc2ff860109ea401443a814905660cbc58384290742006401789970f62108420a80bd07363c3c1f586aaa01314d458584c10ba60b3425f863f0c7a1264248884b085226543b882b1061a140c0ab9009021606e40da8ac0a0130a54148900791a60512802c5d520072c1c76582b29fd73fac1645001952a1de45754fff955a1de459f484b859a18fc31e878d098a13044254ffd839203e27f0cf5b14453f7e1658067011e014a507c0f714f1244e7f08ae51fbe2b641d78a0e90870dac163484187560a8a412cab5000227ca344c8250d121dc442148258c8218fc31e88410ee21754487891309862092420c63d11ba3fec26188410bae208a7fdc63f0c7a26542eb890893c30d7400189e09ff3055c07d4ff78b5e163a4bdc0070ab625ea0d8c2a5075629f40d88ac4934318fc31e863b054a03ec1d585590ab63f544d04ff58c8218ec1aa85289fe70b347ed4ff18242295e0ab80f6938f12642488a569383270430889c69fdf0484091811b15453fb61d583989f170eac1518f8b07313fae04280149fd33dbc3554665903e19927f3c3a105453f9618683a110cd06c60e181b09fc72c641d58b289fc33f7c59083ad145d3f7e1d583b914353f761f182ca9fb70f8c1644fd980160b1a7ebc2e709b93f56591861116493f4e5978611165516a61f185a88127024c02b4aed96122bb41678ad49fa3048c090811b15513e160338f8500651cce5948733165d3f3e293862e84ef039c35786ad0c8e196403182771ee13f360d1854484db09b406e4fcb8a6a14024ecc9d513b2129a7e4c58909953f1e2d784ca9f8b181c7b78f409f2312d40a182e71f22041c16381a91e653f0e054802693cb055c4f24fc1800a388a7dfc3b905493ef6121819d05313eee0028e9c9f73001474c4fb7879e163a527ca4f149a0a627dac5af099d3ece0a184b5020d3ec60f381149f5f079c0d9455f8b5e157a7d6c38d1e913eae24d84a501d603bc19580329f530c5c1888b929f4f0eac64a4fa5800a3a6a7d1c1a90a893e8619f82fa9f3f0e1c1634f9d8262046a797cf2f0c39256620f89588283) (ReplayFast.packedGroup 6 0xa54148828b050620b444282c7059a19d43d182a11e4d1e8e2518499093e124409182a113b2060454a467585422b722afc02d0c8218fc18dc2e709c90c6679b86ac824b131419a802d090206c4320863d135229e42af80070a0e119442382c7059a0b8456a812505ce2c22092c6410c7a128c0d884990656251c18c831b0c7e266c10284bf024a12f47f385530c7a18fc320899b000e18c44ba857d07e206e432484890d9616ec30b80fb02b6198a2afc335005a27b426281b109461264195855f0cd7141c33a455f8362120453c8ad50c8218fc2af85a5961e12f427282cd054213ec07d855b0545157e0d88ad50946126419583350c8218fc2588b090abe13ec263c82d128a131c150455f83622b542408a79005a18fc31e80fb037215f41d08883054512060d884b5097212ec26285a5161214d424083c3961e2b54320863d093e126458383c3075625d2240c1b109762b5425184991e3212e458784b5161214d42af831d137a190431f84fb0f4606c425c8b0f097619042ab8555090222c408188648abf190431f855f128a20b42aa84c7053d169625181b109323c6425a84b909761314320863d0cd62ca456e831102921ca45958611165e20f42d28946907b18ec31e84ab095217b4205850705f11ca6255863b0c7e168c1e784bb096a2b7425c8b191fc60e6a335c4b9097606c4320863f0c7a126424885350cd60c44572882f133616bc455872915b22bac214841d132120be148829505060c4425d828b062e26e425c8ae50362190431f84fb0bf61dc439488ab0b5e1e8e0b3886e8e5318ec31e84a9095617b4205863f0b460f3c1cf8ad88cd714d404484a30362126478c84b5097212ec25586410c7e18ec318855f128a20b410284c7123216944d6866b126e0fc42208729167a16ec2d186cb1d7e24cc23283390c911ca610286110c2e3f2c11c81931f8919ae57283a1053d169624f84990786190431f89450aaa24da2afc6410c7e18f44a388310986252a262c7290cd62c9c25584a90c8218fc31e863b098a12ec25b8a81166616bc2d2855f09f617ec27a8b3910de132c2f781471fa1157e262866b164e12ec54084b71666157c0e48a268b4b19ac59384c5096e2ccc2d7863f0c7a169415487a3167217ec425892e8f4706c458584ab095218f431d8a130bd916963358b27098a12dc59985af09762a0425584a90c8218fc31e863b129620bc4a285fb0b4a3f42262c66b164e06c458586410c7e18f4251849915c20cac18887a309722ccc2d7894b105e251427b84c510be0a7c081855b11511e8e0d88b0b15c20c442518499065619ac59386410c7e18f454084bd10c20a841d0884b0afa06e407d80f909ee131c4a246c792da2162335c4b315c2190431f84e5059a06c43638b0a8b4b13dc59c885f028e17ba0d8c4a9005a3fd40d88aa90b4a190431f866b096612c42728ae116660b34420466b805a2aa43d182e10cd6021416447a3836212a40168ff5164e20f45408aa90b4a29f459c87a302ae18fc31e84bd01ee03ec7e881b9028e15f47cd8688907b2aa4254802d1fea06c453e8b390b4a127c24c84bb097212d41e1883c955312a40168ff503621e8c07f8ff1150129f6254802d1fea1e8c0d884ab0c7a18ec2f78779042e051c5548ac91072047a41ec6410c7e18f45708b33164e0eac2fd897512f2130c41e49e182ae140a3d1c4a90f463fd401647a38f4612a445dc97f02a51e8e0d887a315c212a42d284ab0c7a18ec2f6840b144e21461d6839c8f4706c4320863f0c7a0a4414584bb096e2a0459987a3159207440e188c1117613dc42847a3836212dc59984b3164e16bc394c98316691a4e26280f68b4b12a40d88b1d1fea2bc431d864113c214a20d8c4a90d261ca40ab87a3036217ec27d89a1164212dc53e8ad883631e8c39481570d26174c25584a90c7e18ec0038fd50b4a076c5678b2115d214d427c8b19096612d456c8153042e06c2574c6930e52055c2548ae8959f18fc31d84ab0d26174c3d180071faa16942d1872902ae12a42a984b7096212e44d0853509fa0c340a883071d823afc3c647a38e52055c34984a90f4614d45678ae989fa0c340a98309042e102c2f04acf8d261e8c29a80890c221ca40ab84a90bf613ec4a98b3d096e2ba453ec02d054205441668a7182da0b1c4cec3351e7d254e29a80890baa256a3d1c6930e5212ac31f863b0f4612c44a984f70bf6022430885d5133a2cf24a9c693000e184424c87a30962127c25983c30e52190431e8983167a2ba41d5897509f20a9244ec16d02a11e8e3948693113a001c3088b2b095618ec31f85a3079e1e8c563489d895618fc31d84f7011218442ea899d16551ca6349889d1332254c349889d011214d400385fb134212ac31d863f0e52168c1e784b309622b9446d8a2e93432c642588b20913b1a4c44e84a913422c6429a850109fe0c342fd8b21097229f418383350a2603dc0b68fee93431a4c44e85d30952126424884b1164217ec281830d0e1d2276394889d0d26256c2ea850292b712ac31d863f13392276255863b0c7e1ca42d183cf09520c344ad83088e531a4c254889d061a0c242e987289333022427a8006913b190431f893f0c22001c2fd8953096612c425a8ae5150a03dc44e82a092a7022429a863f0c7a254c25b84b915ba29fc07d82a50372)))) (q (q (q (ReplayFast.packedGroup 6 0x6c447041018c7a05244a085d70d89034616b80d10201056e320863d0ac9034631d84a90c82001c294833501a20bfa092c29505220a2c14183170cad040631d84a90c82001c42d8528800f0b5c092831b000e056c00580ff006a06c43298101098e26f2080c1b105ae049418d800702b603fc26984bb001600d43298499092210bc08084b9098a0fd431e8b2915ba294c2fd8311084625021fac64107ea2b9452d85350622108c49e43f587ea14d4188840e87eb05241fa8480898b2cfc32e84c5165d0b5e0d884ab095218f431d8499092210ac2f6415b82b612ac254863d0c760a2c14181530abe17b4114415b800e0494005831b09320a2c7a7894c824b001c09081b102b604940ab80ff141d049600381b10946126414a829105ae0cac78c84b3024a051216bc1b102b62c2c003812105ae26f42638a790a1b057407b44c7836212ec25c84b502022b545878b09063a131629a848085af00b40d884a309220b1c322836a82b70b5c25a84b3000e0484254829505220a2c141802d058e0cd40ad815102da13142638f271efe03da263c3110f6113162598a6915c1056e25181b109220b5c25a802d058e0dac164828b052a056c0b543f58a0e0bea16bc007052a0a4416b84b9028a128c0d88499096e0cac09281b1094612441fa884300590fd614582951f0a05aa16bc0070362128c24c82d709763c6408083f5164e2ca456e83110292120439487a287eb001c16b8101094606c424c8f1901fe12ec1fa84c515c20c4424084c709821b1a263c63f0c7a252c27b885e898b0fd400382d70202128c0d884991e3212ec320863f0c7a127c29a8481105e22f44cd8559079a25d2240c6410c7e18f44a389450aae229a207c6410c7a0a54148828b05062bac4dc85fb062e251a1fac4a30362126416b8f190976190431e8b3315ca14d41888089128e00b4163882d066a20ea16bc007052a0a440a2828b005a04940b581b10946124416382c905ab0dac0adc067125904960d884a9005a0b1c43981508187107c1ce40078362190431f84c509020b5429a800709f2030c2728a7f16120c4409240c385aa001c27c84c50a6a00b424080c306220b9c53f812595ba12dc7f08b2881870b5400384f9098a14d424081b114f22c242588b0f1eb6285a003c4c505aa14d40d886410c7e001c58484b309ca245c56a4007898a030c00382d50a1214d429c8125005a12040d884ab0c7e18f431d86310946124416b831b126a221c418894b06d60b0c02782050b4624ec3ff858707da1184070825f150e16f436086cd0db6198c30d815b127d0c6e0d884a309320aa419542d78186001c26282d50a1204940d8863f0c7a128c24882d712d2225c1b5804d00250b5e320863f09ca030c26282d50a6a12040d8863d0946126416b891d06560ab425b8f7d124e3e342ac88a285af131416a85351356030c0038537024a00b415b863107ea0b5c2c1883d165e0be4309840f0d5d0b560618125005a0adc24081b10956190431f863d0c76128c24c899b12ce211c10284c70b0a168c16184e512561e341fa8b090b7a1b242c182d5128e0cac25b831a85ab0de418882d4898f128c0d8863d0c82030c09289670c7e266c003802d0902131424c84c7096e12c41958947115618442c38771130e19d475f83110f1a2b72263c6410c7a0c6c4a384c70c7a18fc320899b000e06c425e88ab09ca161c1618986898f0b842598007095612a431e863b0f1a3f4c2af85ec863706c4320863d0946126419582a9055a12cc3c6850d12e9030e01684810c8218fc33580c3063612f2061c0c3094606c424c866b0656131425884c70a6a13d40a485a50f4720f47e945a5898a131c29a84b109ea128c0d884990cd60cac0a48553095612a431f863d0c76168c78283cf134217b44458b2e898f131c06181250f45131e04484b10186128c0d884990cd60cac092802d098a190431f85a51fa6131c0d886110baa22ac17c45a5811212c425181b109320cac32084910852169456e8b2f0622175449e45a5893206c42488429095618ec31f85a30112128c19586410b4a1754263caeb0ee2131a2d2c6410b4a2572061c1b1098a030c4258b07162a17ec58784b112a62c222d2c2c3107d030e26281b1162216942588b090a6a02240618675896213140d88b09024a3cfc0b6811b0ef22a7a2d2c1b1090229e43358ad50c8218fc2d2466b805a12040d886410c7e12cc25b866b0cea2c2458785fb162a212c58885af108a3b5c1708875153d212e31d863d095212ac2f6840b036218fc2d183cf073e2c1a33ac66b011212dc09284c50cea20b441dc7a3167d20b630885d5167a256c5904675898a120409284b3096e19ac33a85fb0f462a2479f816d0c8218fc24f849902362ad409188450aaa0f1c41d47a38c7618f425584a912d519d60d8864105220a2c53f8b290bf62cbc56381d10ef2070c55388ad10e6046a335c4b7096604940d884c5095612a431e863b0a6a13d45848b290bf62cbc2f6840b05f10496092833513da00b22afc1b11e09143631e863f0c82266c59485591f1a22f2092c4c50362190431e84a309320cac09281490a1a141c4a3412589461264262812506860cd4016849f09220a54148828b05060c4418b89d91fbe26e2286c4c5094606c424c832b0cd612042af81250686143419a802d0c82) (ReplayFast.packedGroup 6 0x2c18482910aa2060401682d50192190414a828b02a620747b4842902d6031442985d70baa2704483878510561c440598535144d10a6005801f02ce20ca148c4810a9610a406485fb0016001c24f849905220a2c0e983c70a7e2a14468855f061a161c78189c502ba03ea2c3cae512260a922afc499090212b400584910e1d14fe01682d51666001c2af810a885312042a584a3085214fa2afc1670abe2714186831d10ce2b922afc00710a6042c59481571f9514fe56580c90c7a1264248828b050608a452d842d0842087c485437d8c8218f41be44298902152c251802d05aa190431e849f09320a4414581d3078e10a45648a070a7e0ebc0e4897514da14d44298ac68853127c24c83c7005a0b5431e855f0852289a2afc02d000e0a54148828b050614fc0e281c31e8a04bc084453f893e12641e386410c7a22d445e8913075e14d40148a2289470604498802d0902128c2a58b21019217ec562800b090212b431e849909220a54148828b050608a4527842d02a6087c18488d50fea1a74263c0a70f15128e59182d5163a032400386410c7e267c30889991632137401482cd05422b62240c00b000e0e6627984ae863721fc44085d510f90b5600584eb1fe9056e26689e50a01052619280d2824b0d5c18540c9821e2cbc016800b09e60324186830706ae27cc19a8ff516723cfc0b6816f02aa2ad410b811f03b62722087c31b0059032601680070c8218fc0648b2f09ba00a455c40c9801613cc0168ff516722c947e5815702a205b479f833506160226165840b1df9002e04480c90016043c1868a6513162c92087c02d00160324087800710f5043e00580c9021e049416a8ab0821f002c08782d50192002c55c41258016032400386410c7e0b341cc84dd165d01de0338030801701dc7b084a309320cbc0168089000e18f431d849f09220a44145842b0ef23c742f8854d042e0f1c0e982b5024a05240ad82c900161204546400b8946124446988730abe046c1b5808d00160142240c63f155a280c2c381c51151056e01680910586157c4874149800e00b478e854d05220a2c0e9863d0c761264248842b0be21de406482cb1dee0f3c048808f0292051c08f8aa31406236c80041498932124421581490c7a056c766853f098e120203bc02d0112001c31e863b09321244145807708561de47a78f1d0be2153410b8593058e0b2c04885a90b0e047c08e8147001600c22c9c5930b53281c5628acb10f216961d7839c8b271264248842b0112161c41c855e8b0f127c24c83c70c7a2a8c5568a3d1406107c1d78ef912e101de03b80071e3a153431e863b093e12642488291051610ac7a783c703a617c410b85870b26286c5628edd1641164e148828b03a6022431f841f10f227ec52d83af038a22ca2c3c63f12de1e9c45b855b0b0d01de04480070c7e18f424f849909220a441458f1d0a9a10ac7a783c703a626543d78979118201dc4fd841f14351626234825f1ea5043e064802d000e190431f84dd1236043c597458780ee28ba240c48114b5160e1e789028acb153c78e455f90e6047a267c7910ff6029447844c78c8218f429f87fd014e1e4a262c7390f7602a43dc442f838622e2214c1c5075e22d220ac0670021103e29a8b1c87eb133c4e98592878710740a5431b800e190431f8fd6829326640a4415b8c8218f40ad885d10da13d4434415b82ae190431e8ec902b5032631f8641000e032426e82e700590b5e0e28a268193032458c8089083a2c640168089000e052c1ce830d07420ad440b40c985ae03220a5c14b05f1032647680c9011200b4003831b073a0e841cf83cf05960cd417c830d06220ad4570431b8c8218ec2768529066a0bfc04440c98112190431d80c916390b5e47684990ba61244214853512fe2372064c4ed019214a216ac02d000e209a0d8c2ff02970cd4068cefd0595022601680070946126424880d101122b54170882705920b1c16a832e811306c453c80d116160224584800702960a84779831d02420b5a0d8c0891612001c0a5863f0c7a06c4587831b05420a8c27d83a11e4603ea18dc1b1161e03445858089161214d4003814b054618f431f8007074215e42a68415162906c614d80d1161602245848535000e052c2a982a3099215541e1408980522b54044885314f2001c320863f09ba0b3426f81210c7a03dc07c82a1054606e427c84fb074215f44cd8559161d034646980898d360344044816d000e190431f81b109ba0b1c584833506c63cfc58541b183622c2c166869b153e001c17082e715aa2c241508ef3063a048476b82d79f2626f20d8c0d10312022654f8ee9000e190431f8fd701a22a7c16b8b0b1612022458881b11d8e076c2568ac11122055216bc6410c763e22044c535011218443bc8b14836318fc31d85a88203242c05287a881a319444ee40078362034425486410c76001c294810113ba0d8c7bc869a8203001c0d880d111a61942068c0d10952190431d80070a56062446982d71049034606884a90ba604040b388ba8203174c1fa831b12fe103c00388d303620a44141898303ee1dec4768101115626642c48ffa881f174c4bf800711a60a5414884b3028a12a4320863b0a5606242078aa70002278a207c5d307ea1a2218dc00711a60a5414884a30362126419584b3028a0c6c7f5802c87eb)) (q (ReplayFast.packedGroup 6 0x23e4252890b092624641b681810bf62aac0028af881af07ec57a80d692330a4c1408357031e17ec07480ed1676244e1f181f5012914fe07480eb0bb6175c29f490f81d203ac2ea84c7898e1fd247bc0ef01d60a24149894891db292418b89b091cb0c944dd8309108a075415848e187aa240a46ec84b018923660ce816a91a70b2c468c3cf0735230e4618c81075a367a461c3ab075e31d2460c181023522f63158f590c5d22ee1f5845f091122e62798306916f08442b885d0916b0efc1e080c4916713b40c4815491570b241c282ca9153090c0e748a786120e0c18548a3830a05e404448978382222e07d81b502ae085c0a9488785ba0aca442c4eb06150356129822115a60352441c2df09661382440c16d10e121fe10b81b490f7060c296487981de03b40084875875628aa439c0ef01d2014a437c0ef01d20d5c029486d838206d2434c5fb0a05219e7b886591325219611d860690bf12c42e084e2809b0e24026420f841e082408e4393801e00541c983d690bb066c1c0837a8d03081c1fc809b0d02018a42dc04304b6035a42cc2070b75214e210839c9097100c1fd82c8908f122c24b836a908b0d5c18345498a923e7c7a4484389d60d741834541870e150241fc109136604741348209000d20f625d81089077059c0a9458f801e0dd42c7483390660d0c1a28e329067391419f8e389063112c305482f92fa08244df482d82a605540b2816102fe0222387c1670e1d20ae25a85648e1f05440a9828b0e1d01360d0804d00dd209615c839e903b13cc133c26f04ce055240bc407080a139a3ffc4f304d209840aa47fd84de19723ddc5f10bee15343064711897613cc363810b020e054c11e871088ef11dc135862a8f6313cc3d7c7af060d14a6294853103463d223d7c4bb10ce0c24158840308da111c1c280c48f4713cc3c6c3071e2a1dee16382cb07fb11ac1fe470f82ce3e4c358870f02151de62fd85628ee33fa43034733883a0e72387c23d0e1d1ca627681508e2313cc2c3815104c61c3e0cf80888d8f04fc08346c5827e0422358c1671f26083c085469d825e19d234dc18d023d1a2622780c48ceb041c121810886630e0c1b5432d8662125c196466d82ca3c2c122810a8cd711dc316465d88ee3f3a32bc2cf0545194e0c084ed0b5316a404c465182aa08fc0a8464182ee06ac08d463f89da14c21fec3fd03ad18f61a182fe8c7708940a9463186460b74062462389e617ae0aa85a982360544130820b0acd164e0aa856702a116360c181548b0f13cc0a94567834a08fc044455f87720a8a2a3c2c30b45146e07780ed025e003a269c0ef01d2129e0c0805089470e1c29081a30a8d127e0c1811e89330e442a0449188e60312243c6210b451206295853112c6046a23ac0670c8a00cc1248f4e885316747bb440f88fe121424385d704aa3f121e9c2130d61080610085570b750ed623a826b0b4218aa0d3c4f302aa054411f81a702d5092e125860a8753134c257437d8a36151216bcf490a8a0b5630582c189d20a66771860c80bb19b4324805d01a90a5620485d08523159c12384af09d2182a145c15104c6054a003c0071f790a0e003862283af001c1da41d5800e3cf2087c0071e95031600384a68113001c14c402d83ae0a140ea402981421052005c3d50581001e00386410c7e00b400580291fae2c62014c02d018a1de40058aa305aa2c740038f1d0a9a2c842a78b23081e16bc7e384c902420b34538811a801703140038f1d0a9a153c0148b3d1dde001c00580c51e3a00a42a784ef005a0b5459a810f165614d42a68b3d159a18f431d839b073a0f3c20582c90be20c241668217061a056c4724029818a001c0058f1d0a9a00b416a84ef0ba6190431f808916663ffc01485eb02a605540ab816d05061ccc26f8853024203dc5424283818a002c2778fcb061a26741834029818a001c0058f1d0a9a00b416a8b3309de3c541848335061a00a459481bd9f96055c0a880d182da3cfa014c0c5000e3c742a6802d0c8218fc26e8029059a3d8a044c02d0112001c320863f01a23f5c56340d1805a022446c80c505aa2b240038f1d0a9a190431f849f093214d42d783c712e5022601682d505160ebc51380d1042e0a2c1d483a50c7a031431d85f1081600b416a800b09de05540b68153000e3c7431f863109220a54141839f01120f3c1e980dd031e0b2c1488335045606f477685590a26145440c85370a7209540708686852303142a6863f0c7606cc0ed858d0b16047439a88c2851718f4062863b01a2085c7cc85f081a30314003800b1e3a153424f849901a217ac78a83c7051618fc31d81b70b1a162c4bd81b48517127c24c80c5000e3c742a683c7005a0a2c161839b0566244a068c0d1036a00b416a82d681a318f4062863b0be2102c01680d10c7a031431d85f10816002c277815502da0cd40db85150b1a0e7a145c63f0c7a06d41cd855913090326205833506150226016800b06ae022478a40c5801600b424084ad018a0d5c4e340c5818a00b416a8481095a0a541458283031e23da062c481095a031408f891f02350316145828304521264248842d09460a442408551001612b40a980c5030224c401682d5019218f414a828b06120df440e8f69085205ac429882b084214fe080880e818b1264248842d05160a0c1148481095a) (ReplayFast.packedGroup 6 0x17f43b145ff81d603bc37780e90e9a033403145fd851e0a4c08b85b7906e051226dc0eb02ea1ea424d8289099f182c306854d03d5106e24d82890c1618342a6819503d713c42fb419589260a042f387ad117905d607480eb0e9a094c07786ef063212942fc823103d61e9c10383f9083617c426784bf02ea06540c8819b0eb61d8c3d2851f1f4505d62fc85f107f2081c31a80eb01de1bbc074874d0926037c14086630cf21b3435086bf01ea16f42c2862f0a0a17fc78687a50a3a147c3cc876308ce01141a3800502e9133e2fc820707f2106c2f8863501d603bc377849301be129414982811e921e940cd83810cc609ec36686691ef6133c2de8f0d0b0a141431744cf8bf217c40758293094a3d243d284c10f1e1b6436680ef0dde0e041fc82070c6a03a43a6805f01be13d426784db0c0e12242aa8557019a16dc7728f7089b70fe4250849301d6129424d82810c06110442c879b0b0a0a9c317832b05e60d54442441b8c6a03ac07786ef01d21d3402f849301be12941498281083618ac33d846909b612fc7a487a5033614d479744db81d203ac3a684690c6a03bc37780df09b61e940cd83810cc61a1c36686030b7d136e07480eb0e9a11a431a80ef0dde037c25282930a8a141430e86e10dca1b9c79b86630b7e064430187630c9214841bb8798883718d407580ef0dde017c07480df094a161420d84bf0b7a1b0436686db0cc606540c8819b0eb61d8c3d28fa30a3e141430c867a8837161402f863501d603bc37780df094a0a4c7a48b2d0f4a066c26184f70cc61d643ad86cd0b7608042a987350ed907ae11886350bf203a4075874d04a603bc377831900be128414780df094a0a4c0f585f10cf610447a485cf0ba22cb43d285850aa614d40cd86190dbe1b9c7b786630c0e07fc220876d0ae21e6a208c0ef01da21e413ac4db001d07b628484d5002d07ae2fc84a109260a3c14081eb0c5e18ac2e684e90a9a17d20f5c0e901da07b202fc49301d20a0407685d300be18ac0f581ed8b36166404a41eb80be126c14485d30c1603a407581eb03da02ac05485d90ea507b62e98493050218ac2c2862d01de03ac29f81ed082209d405386eb07020ddc3c3851d0efd104610c83f9040e126c14485d30c16131c31a841b082203bc06f80eb094a0a4c13b8649097e1b2c7a485bb0bfa1a1c23180a70dd6066c3c3446381de03a4379819b0fe107b624d82890ba6182c263821909260a04316862b0b0a118c0f6453f81d203ac3f980a70f11131e07480eb098d118e07780eb04ea029c12d86eb0ebe0e0428f878684eb03bc07486f307020ddc3f8851d0fd1086607480eb01da1c5c053871c83db09c413a841b0822037c1fc86490d9607b20f5c5d309260a0402f862b0b0a126c144860b01de03a406f84a5052603b40f58f490cbe08643f7870712161cac48489070c6a08ec10383f90336118c3978f6b0cc6032c10ec5b701663dc210cc0ef01d2037c10c821d06320294406880f0dea14fc405465f81de037c07580ed0f0a1ea43d386ef0e361e9410c821d0a7f18d410383f90336198c231c6cd03db17ec2dd41eb8ba6124c140805f0c561614316849b0512182c07480eb097e07b410f8219043a14fc0f587a7014a20320f5c3190b0a03bc06f80eb0c6e081c1fc85bd0d821b24366867f103e198c32f82770d1a029423384630dde1e643d081eb0322149c2d0875c8d1b141407780e90dea21740c8880b0a3e1f0232fc50501de03a42ff80a50dea21741bb880b0a3a20022ffc50501de03ac377885d06ee1e9428e87988a7f126c14485d30c1603a407584d70bfe1ea226bc0a5088a203a18cc0e901d603b438f80a50e3509de31b820707f20c642de41ed8a0a03bc07480df01d603b43f7870712161e1439589090c6a111410383f90b7a1b24365881f10ba241c28e88f908ce0ddc324405f89360a242e9860b01de03a406f80eb094a0a4c076867b0c6614fc48787ef0e0e242c3c2872b08d211140f6861f032a066c0cb81910cbe241c411831b1f463d2426b84d90a42242447788f907f20dfc02286af04ee191c059805e8c3f03ac3c2849b0512174c305890b088a08ec07487ef08d2097c076872b01de1c1c31980df094a0a4c34686630dce1b3430f85851202241c7a484bf1232242426a88ef06fe0fdc343491989360a242e9860b121603b439583f90bf616fa480c0df0cc61afc076872b01de1c1c250828f0702217434384bf07f2173c484468d81d21fbc234825f01da1cac07787070c66128414780df040607ec10381ff10462334484889f0a12241c1c0868d0b9e22dc2c2859d11fe187c48083e911111a3625f84db06f623bc35e83f70c911426252829309ae3d220f6c49b0512174c30580e901d619ec29f890f0f0a242c22287ef08d2097c076872b01de1c1c319849301be129414985050a8a241c28483810a0e0c6c47c81ed06ca0dac01d808b07de0fdc48082c311dd1a2e03186470d1907b624d82890ba6182c29f890f094a0a4c2828545120e141c07787070336184407487ef01d61e14485823b04be03b4395863301be0a0448c891b031e04343458823022e23340fd86790cfe07b2345c19b040614d4345491b89e6141425282930a8a241c43781810a6a246c0028aa50f5a2aba48dcaf30f5a2bf248cc49b0512174c305853f121e))) (q (q (ReplayFast.packedGroup 6 0x2e429f40cd81de03ac05386eb0ebe0e0431c845d0432037c1fc80cd0d1e1b4c42d40cd81d60a2424d843b0f16035c305408b816a0274053849301d60a04045862f0c5a16142a780cd0a7e033c21d878b01af179c06540cf813a08641fc820701de03ac05386eb070218e422e80df0512126c32486cb0b76154c306851e819b03a407680b98b3608dc04a408b81de03ac05386eb070218e422e821901be1494293877f008a032c05c853f046e1e0c1f7808a81730fe405c40cb81d60a2424d843b086e1e2c3c084830c1902e607780eb0dd60e040cd863901be12243978062816b03bc075809d014e1bac10c80e904e6097c065825b04ae19ec3af877308ca166c3c3853f07021a0204ec0e901d6035c3f780b5120e027412f825b0cf6119443e409d81d6035c3c280e90fde129414980b5120e15147a480b7020208ec222850501da1cac04e890907f2081c0b980ef0e0e017c06f80b90cf611a430e86e50dce19243318377032223e4290887c81731294149854501de1c1c07487ef01be119428e887d11f2064423383770d0d02de144849b05a902d607680d70e56027448483f9040e05cc075878501de1c1c07487ef01be066c1c080cd016e02d405c8f86819b03b439580ef0e0e03a43f780cb0d0102de066838103361a1c13d80b71ef63dc2066c19b019e033413d86691ef6087204ec17301ae03b439580eb0f0a03bc38380e90fde017c250828f01be0a2424d8233013a080c0fd81ff1046233444f85090b36241c33d838108d205d430685cd07a604042c288ef088a0fdc2c4417581da1cac075878501d21fbc06f85530ae215bc47f810108860fcc3b8417381ae03a43f7805f01d60a24252849b052618e43198635135e241c33d81010bce0a647a4409d81ae0df4119817301da1cac075878501de1c1c07487ef00be128414780df0512126c149827b1e82264c3348f7b04e23dbc33788ef0632208c04e88ff02ea18342e88101097e1354094890701e20e0427b806510ae00640b5431981ae0df4119817300be0c621bec0e90fde03ac12f82570cf6166c466423381d6035c3c280e90fde0a2424d82330476227c2db8100863303b439580eb0f0a03bc38380e90fde128406f827b1e823dec7b7827111de0f4c0ba88ff07e6197a138cf7b0cd20fdc2ff41758aa615b408084450c0d05ce0778707032e066c4118509120d035e02f80ef01d2037c075831901ae029411786f502e611ec242847f07e60fbc1fb83f9100e20243fc880d02ea08dc33d827106fa198c0cb819b0f6e1864405437d894203a410181ff0f6e1f442b883d284e3128414780e90dce1b6430d85850b9a154c2b6865c846f1284249828f050216642e788bd0b9905d607480eb049e09543ed859b0cf505ce07480d7014a03bc37a822f0632017c14780df01d60a240ba87b7032e080c11b867b04e2202c31c838102e6093c3ed859b101a130c1be8f8700ca01c432687d11e6e19bc2df80c70aa6076607881d886fb080c0cb80e901d60a241498019003602cc2628f7102d6196c0788671018d05ce101819704f605cc33484da84e303bc07486f501be129414985450a3a119440080570f820ddc327825113461a2a11bc319040603bc07480a50dea065c11780df094a0a4c319825502e6198c13d80b30dce19a4032847d0702187440585050a8905d607480d7014a03bc37a831900be037c0758289093605d41be827103f6081c0ff87db101a1f44284880b0702166c33d82370b0a167440484610c361b9432484d70b6f15bc306423781d203ac052859b0cf603bc37a8381045e128414780df046e173c7bb84d7101e17c425f85531682181c36a86d7103e192430a885c8b371284249828f0502166c2e788bd1eed0df606b80a501d2017c075837d04a2093c12a87c10fb619ec08b8465101616dc407867f0a4e1a34350c28f050207da346c62109ea3c5417e8b128cff124c140867e8b6f045c147828909360a4c305860d0bce06542db467f8c5e18b42bbc54f0a3f13c42fa4465894a0a4c28f854486fb035c052817501de03a437a805f01be03ac14484a509360a4c2bb819103361f04405837d0a8a186428285210a3e1fe4400867b0f760dfc232860b0c3a135c444457781ae02940ba80ef01d21bd4117831900be128406f8663132609ec36c86590cd217fc3fc867f0fa215dc40683d30aa615bc26b865d8c0e203a2bbc0d7014a03a433f87d1063203bc37a80df02ea08bc4c9865904f619a42ff87f90c32202c33186d90512126c32e860d0aee197c403467f81be035c0528175045e264c32c8f650631197e0398f708cbb035c11780a500be03a407584d7101e181c2ab84f70aa61f4439a84c48c33129414984d91e9117fe1bf85fd9ee2136e059806482eb03a431c86371016142440640d7863203bc07480df01d60a2424d874d0dde094c0ba87a90c1a035c2b7856d0eda1e6c11581ff00ea0fcc4d281730eb214243d2819b10cd05ce0cb886681af126c14480eb02ea1ea4305860d0a9a03a43a682530632129414987a708363d243d284db0bce035c115876d0aea12ba06bc0eb01de1bbc1c0819b07f2081c31b855301d21d3424980df0502198c33c827b0d9a03d433485bf10b2130c2c287590c5e17fc06b8043008a1d8c32e879881af141407480eb0e9a037c06b81730eea) (ReplayFast.packedGroup 6 0x3bc37480170e9e0e040cd86390926037c25282810c5e18b405f854f0bea1abc277864709ea1d14065832e817f03ac07480ed0e2a0fbc1fc874b046e1d4205cc08b01d6027403080ab01de03a405486e9002e1d3c1c0819b0c7203b438a805f01be154c05c8753087608c430386d70c920fcc1f783f90e921d2c3a88571046e1cf433d81ff081d02e6144849b0c16153405c85751e3902e624d82890c16022c075809d00c202ac07480a9002e1d3c05a80eb01d21cf424d82890c16153407786e9070203b438a849301be0a0431785e70b0a12bc241856b0e921d4421b807504ee14d4512408b813a018405580eb01d202a4076871509260a2424d828108ae116c20c84170e9619ec045862f0c5a16842cf8b050e7e13bc25785f50c1a15cc2ba87490e7a01d40d78a04811703ac04e8061015202ac07482890936022c118822b0ea61cf430680a78aea0a42045c061013a02ac05480e901d6116c33d84590e8e149c39d82510a0a03b438a84570e9608dc3a8820701de1ba400b874f0702066c02f80df1e1a13043a182c302520ed4580811f000a2aca00bc09d00c202a405580e901d612941498545002e116c22c867b0a3a1d1a00bc09d00c202ac05480a7011603a407584a5052615147a480b70ea608c421d8635097e03bc076805f01be192435686d70ce61a5c30380b90e860b6414d80bf0ea2142400b40bf8aa603a407584a1093615541e687488173154c07480eb094a0a4c2a28f49016e1d4c25f80ef0dd20a3c14480b90c321d4439b8557032e031c0ec873c814f03a407680eb0e2a0fdc1fc874301721d42045c06101d2027405580a901d6129414985451e9202dc3a982310c6a141407786e901da1c5402f80df08fa0ddc1bf87470e8602fc29080b90cf61cec3a882550322081c7974061813a017c07780e901be03ac14484a509360a4c10c808b0e821bcc07e80a70a7e081c030847d07020ddc3f887e90a8a02fc29082d70a0a19ec3df84c704ba064411d8f2e80c3027410c80a70a7e0fe410380fd01d203ac0458741087a03bc379805f01be129414980610cf6116c32484890dca033c2a285050c3a09cc0ba40cf813a0864053853f07f2037c07480eb01161d0421e80fd00c219ec22d821c80c3027410c80a70a7e0fe410380fd01d203ac0458741087a03bc37980df094a0a4c080848900c215140f6406181fa027410c80a70a7e0fe407480eb01161d0421e80df020212247b5872f0c921b2c10380ef0de6129414982030fd208cc7a48465097e02dc3df85bf098e064402385550bfe01843f580cf0fc908ce074808b01fa027410c80a70a7e0fe40758741087a037c080821d8912081c07781ed0de5080e07e809d0432029c29f83f901d203ac0458741087a037c0808489040e03bc37980bf03db118c0bacf6b0e5e17f2080c09d014e14fc07480eb01161d0421e821908ae106420b84590fda1fa4080852302e7149c0aa41298c42128424983e482030fe407480eb0e82124c144849b050218bc31685850b3e2c1427785f5095e18342ba85530ae61f2442c87eb00e23db206bc7ad0c1a17d205fc4a5052614742a240a781fa03a4045809d01d602fc06b80a708ae116c3f682370cf503f6074808b00be03ac14484a509360a4c31c86330c6a26bc3f8867b0fea3d240ca860c81af03a404580eb0e82027410c84a1051e0fcc1f783f70fd61fb43f282370cf602e423180cf01ae173c2e888b70b3a15b43e487d9098e08d403881ff04b21ad206bc0ef01da09d2067c0e901de1bcc0758741094a126c00c801d0d861f9a05cc4a5052602e205fc0e901de1bcc252829307020dfc3f887e5017313547a440a7813a03a4075808b0e8210f407786f30432037c25282930c921aac24486d70ce63c3c3978f6b014e1fc47a4850909aa1ed43f28197040617fa053c09d01d203ac0458741087a03bc379821900be12841478289094a126c299819b014e154c30685d1098e12fc27a84f70fce131405c87eb017e1f240ff8f950bfe006436187e4817f03a407786f3017e032e00c8064817f0a24252849b052605ac19984b501fa0a9c27040b981d203ac3a08289052601cc2ad80bf0f9200640b580f101fa1ed41018128814f03a407587410512126c43287f50c1a15b42b787eb0f9207fc32f408b8116126c14484cf014d02d627887ba814f032c07780eb013a029c37580b90f0e0e040cd80e9011619ec31980b508ba086402f80df098e17c421d8b370a6a2cb4208853f040e0fe434386490c0a1b2c2df40cb81de03ac04e80a70dd602e43c38381033603a4045867b0c6602d422e821900be128414780df0512126c282861d0dc61b9440f837b097e033430584c7087619241fc853f01961742066c289093613a43dd40cb8aa61b7c7b786e501be03ac21d86070c9208d41f987670ae21e0205cc0e901d6022c33d8633016a03bc04e80a708ba086402f84a5052603b42a28f490a0a12fc05b861d098e1b8437286e708763cdc05c81ed0a7d02e607780eb0dd6037c10383f90b7e192430283770cc61dfc0c885210ebd022e05a80ef01d6027405386eb08ba017c250828f01d2037c252829301161e1c2a28f4908ca147428b80b70ebe1dfc02b80cb098e0644021837713e218d43108f5913d617344f3853f0b6216cc4c7408b813a03a4076808b019a)) (q (ReplayFast.packedGroup 6 0xa243068a550a6a06545284061802e01d402b801f0116179c030815702a5022e07780eb061a23b4038c0371e1623da030c01f00bf17e4281401f80ae01d42498281013a018400f822f00ae183c03a804701d2005c4d384a1051e037c07685050c4213a452e85f5095615342e68a5900be29442d7853d0a762034391843d0b223fdc12781fb08ae0fbc343405f94b208bc29980ef01d203b425f84df09ba022c02f880d0e461f5437c843d00e2217433280ba811728fc14782890372074409880879f5e28ea02fc0ef01d203b402f880f0df61c943eb885d00e21af4333808680bf1284074849b09ea155c2aa87cb1e421f3a00fc05700ea011c29980e9002e1284147808b0c4213a452e801f0fea17d427b84ab0a9a1ee42e68a590fe6155c2d7805f0f91007e0538075011613a402b862101d203bc379804700c2005c250828f0512126c30680b714a2173c3f984c10fca007c4d8801d01521f9a00fc4a101de03ac252801f06160d5417940a9894a126c00c86cf0665029e03a808b01d2005c144849b1492029c30680b501521f9a05ac4e906221b3c52140a989d2129424d86cf0655029e00b80e9149201d404584e900ae188402380ef0de60e0403087ef087a03b438e89a709420a3c06f8289094a126c14982810fea17d411d84f50a9a1f9c52785cd065e104c3f9801907f23cd2045c05700ea011c00b849305022954317853514a213c42a782890936035a02bc05700eb005c07484930502298c04580750c5a029c2ec85d71021029e4f487ee80eb03a400b8a63011617ec52c804709ea124c252849b050201d405487ef0fce1efc2ea80a70fed02a624980e9094a126c14085d90bae1fec3e08811014f18ac29285270a9612bc25b8f15065501d6074801714c6022c077816d015217642eb86f5102201d40538800815305b4074801714c6022c07787ef0de6175403a87f70fd2029e2918154811703a400b8a6309360a24305804700c2269c40787f5087a176c117881b0116029c10d8a3e814f03a407786fb0336037c13d8667017a006c00e8502811703b4074872503f6081c3f0859b103101d60b680ef01d20cd403a4047802e03a40778289094a126c14980470c16298c0458545014e203c3fa86fb0bb6206c232851d016a01d43e340a785261294074849b0512011c305801714c6022c7a4854509260a042fd8a5901521fbc2ea80a70fed02a624980e9050217642eb8811014f18ac28b87ac81171fc440585d91029011e02b804700c2005c0748289093603b404580a9016a1c8440a80a70c1902d607484a505263d2428e80b7100902a6274862101d2128414782890bf217d42a685cd14b202a428e88030aae074c3e6408b80ae011c00b808a815717e428f408b94aa183c28740578512126c05a404780c2005c144849b011602d419a80ef01d2129414980ab0a8a3d242328057139a02e437d80470f8d02e6144849b058102ae19a80ef01d21bdc05587c300eb015c03a40ab89360a2407488150c1a03b4390860f02da144452a80a7814e1f4c03889f681170cd400b8493050217e42f8808b14aa18bc2a785f509de29241a188731399022e2fc85f1066a005c07484a1051e03bc31084e914ba17d42a68a3f0b9a022c4e6805708ca063451d86a103ce1f72045c01714b20a3c0748289011602a423287c50aae074c3de40a9851e03a414488130aae074c3e9408b851e03bc0748289008e1be42ab81d30de1019633086830441018600b80e901d603bc25282930e821d3437480610e9e15147a480b70ea6176453185f108ca1474045406181d203ac3a68741002e124c140806100ca1d4c2ec8a630be202762bb862e80cb005c0308a550a6a106c528406181d603a400b806100ca1d4a045c73b00ae1d1c03ac0471399019624d82890c1613a430680eb01d203b438a80a709061cf43a4807513ed018629980e901d61d343a0801709420a3c2fc85d909ee298c39c85f10c4213a42fa8a5d095615342e68a590ea2155c2d7873d00bf294439a84de802f128414780ef01d2037c0758289093603b402f809d00c202ac05487150dd2005c3a7863903360e0404580b90a0a019433d80cd04aa182c30e87530dbe1b8c36d843b04623dbc40f868f0c0e0dec1fc8553097e17443a840658172141404580eb013a018405580ef01d202a437480170e9e0e0431c80df0512126c05f806510ba1af4324843b086e1d4c3a4860b0c1a179c2414065813a018405580a9017e02e404580eb01de03a437480170e9e0e0431c805f09420a3c06f8289093612fc03285850c42182c3a9843b046213dc35586ad098a3dbc79b86070aa617443a884c304021cdc39a873c80cb12fc05f80eb01de03a43748381033618e4076871509420a3c2e78751040e13043a180eb01de03a437480ed0e2a037c252849b0136196c32c86470d5a019421c843700321d1436187488173022c075809d00c202ac07780e901521ba400b874f0702066c31c80ed0e2a017c250828f0512129424d80b90c1a1d4c21d8231018e19ec2f88255166e13d428385350e8a1d1c59680cb07e60fbc1fb83f90e921d2c3a18751054e1734268859706560c0c25740cb81d203b407587150942037c34786870db607ec103861b0e7e1d442c28f76818f03ac04e8061015603a4054849b051218343a9843b0116) (q (ReplayFast.packedGroup 6 0x119e2268308806300c401a84551e9d104657b813b0236047405f841088cb09440628349060d0cae1c1832a88c70c2c183846b089210b222ec35304a1116e173801488b303ac0778030888f083c0444443883e1aec15f82fe87ef085c22180fa8487090c11e8586826b0fdc0bf81348887055c2c342e385c62faa16bc2bb05ad10f67fc8038871f054c1c78439065600e21c7c153087200e41c78030864312a420781830406047c0aa826101110946190825088630984218443b85ca0b2221cc2411e9d10de1888f5088670c2c45384908863098c08f442988520222217c6210bd910a60f8841b826e047220ccbdd17c60cf45ed4417867a2262208c2c30822105a1e9c3d3179a07046104417858613941c385210a8904d605b808902ee04d2208c1a309c9103e0c1865087ef12a405c81510236047c09c87ff0acd0fd60e1825e87e70e7460c841f17ad0f4e0e181c9177d0f360e180b487970e6c1e4c3cf1579086e10d839c816b02d407c437d82ae085c2c3437b957a0b9c57b813b0692046c08e8fcd017e139218dc13b00290c660c1805e860712a410e85a485770aec1188c4c85c700145f842d785ae0b8c4308c4510c2097c0e18c1885c72fd45f9839d083e2f4a16bc2d7046a31345e382db8392097a16cc2e307ba0b2216bc23517e90b56223844f06110b0618882f885770eac1dc8bc68533070c7d7429586960c84183429182ae227213ac8d104e90a0e3bd830a84ef0cd47ee427594660a8a139c3cb092a0f22138c1c301f1097e152856309f603ea12ec41d06220be441282a084b7107476a425986aa2bda12bc56104a70f3c0ed85ad0b4d02de0b480b684a30c9c062424f885a005a125c21f036908de1aa878c846b12a411542339f320c2a118c3ab075a2f32115c39d043b0a9410dc40b04330c34184420382c605ec0a84201889624520ffc3550f4507ee097858e83db059c4be41d988b61ada0e8c3731175065e16d8630832317ac08f4175802e0a0a04ec383013905ce2748f1e825705fc08d41298c46047a080c177025501761fc805c81fb13b443d40df8ca61a6a06bc54f1e2503562a78486819f060c31f40cd89e60c22065c40707a5031e10a8294817f0ffc21440bb88a6092a05cc4f302a902de278863a8153001400184bb096e12cc5fb8beb17f62eec5f681c5015202d609080b5023902a6001800517d60714054811f016b076c0d940a9800600145f5816d0152060c5fc40a99de60aec79f409d892e12741c282b1055e12dc1e3408b8866122c218405f83ea047a02ec2070b79011e2d783f4808b0bcc008403786ba221200fc6110b29005e022805d01d6005c023808b01de0a2424d8157006e26c402f801b0f221df400f85d30bb2182c3ca405f802e0174077804701161c14384801f01de0a2424d85d30bb2182c386401f81d6005c02e80ef02ae00dc4d8815d146e007c144849b0169011600f8017008e022c0228a6300be147a022c017008a28dc04e805d003e011c04584930512126c14085d30c1602dc054862d09da02e2054c0a91282176c4a740b9802e011c0458045146e140c00f80170bf6225452c40b78ba6124c14088f510aa208405480ff1e2e18b205aca6309e2147c41b860c813b0484038c0ef01da003a022c01f002e011c04582890936011400b801f00e2147c531805d008e022c04e850301531f8c2ea85d711e1027600b80470116007c03885010a66147c24982810c5a027431540a78962170426e409d81ee048403a8a51024628ec043c183023501d625885c109bd01c600b80470116017a030c4f10d9d017624d8047094a03ac19780ef0062055c00b8f0b146e28fc07d81c113ed01163068a590a3e018200fc0eb002e011c0458a49051e03bc14484a509360a4c140801f0a9e152c3058a6314b228fc52785fb083a25041978f0b146e0744217401f80ea12b40758017008e2924045801f09420a3c14484a50936297404e85d30f7615342f28a590b9a28fc038832f010e01740228941087a1e5202eca590c060172043c45d05f901c607780eb1e1628dc0aa81c30306021a02eca590c0a03bc07580a700ba01c44d840a7851e03bc144870b0aae074c37e405d80ba23cc01e80d480bb28fc52c89a701be16c402e8ee10b1a28ea02ec25300b9011652c808b134e03bc06f80eb094a126c02289b1065e23d43ca894b0e1a094c11785b100bb01743428220808b28fc52c828f01de03ac1448f0b146e07440aa88b30386149c4e688af008a1c0204ec493050218ac00b8a6309360a243058a5d008e29241478293149e28fc20e809d00ea12b400b80470116029c2eb89e102a5029e282801701de1c1c770861f147606440c1831a813b005c51f8a5d00ea12b4147828102aa060c51d81f703ce238a03ac4ad002e011c524808b09260a3c144849b05260a0404e862f0f7601d204ec293051e0a24140854f00eb298c5278057883a0bf2023c0170512126c78a84f302aa161c19a830902da055c186804700ae183452c8075013a153c030409d802e2954249828909360a0452e862f10e21eec5314075802e17d4030c86914c5015e52a84f302aa05b419a8057095e12c479f8a5080af15342a58a6310e22972023c4f302aa3c5400b8355030629140028a3a803f005c023807500ae007c2f38061013a05cc78a409d8936) (ReplayFast.packedGroup 6 0x14941d781c51dca34342628bd888cf000c233453d805614f40028b82855314fc00282430aee00b42b6856b055216222c6ccf5098a2f4a2c4c0030add15de25b856b800615aa2b9cc71098a2eea2b5cd75098a2fba154c3af038a0aa229fc53f055a14fc2b584b90ae615d618e82a48907000c2414573875a0eac671456f97f613146c0456b848614fc156856a8adb31c42628003177515ae001800517ee13146be453f848614fc167802b0ad612e42488b568ad7090c29f82cf005615ac15141a983523d222b5c3ad07562d9229fc02b0a7e2edc1d5830316c113462688dca8aaf060c2aac15101fe046a29fc4b909622dea29ec4c500062d32156c31d0d31090e12184b1055914ce1d78ee48487090c25b82ad8a3a14ca154c4a9073a0e6c2058309055a0aa415e88a08a67000c0028487192a13145e64517800a120a24bc3ab0cad090e00280030056090c28e84670d32125c2628509863a2d6224bc31d1689090e241821d0485120e64884c51791119e5e084c51911090e24b8c28834b102c156830880ef060c2078151023606940b5402b805612dc25d84b300060adc2418466805714240b384a9064e20ec21c8f0b02a201dc015828b00ce07b678581a102ce063c0f6882f0486074a284c02b0a2d01de01585330a1212a40b38151031220ec10b807700062f1c76e8c1a8a6701dc0028b1f0642385212fc3b904bd149e1dc82da89af00146bf402b80ee00ac26284d7000a37b227dc1c101f1135e25c82b7005600ec23384d7061a1a6226bc4b100ee00ac26280051c2100ae25c82b700550116258832101da03bc2508044852b001464840c98bea169c747407789520a540b3815102da12ec25c84b500ee135c27d8c9b1c5638b47148f3f0192169227dc4d7052a059c254883b064e10e401c830d02a205b410b84bb097212d403b84fb1dba000c0028525985a13146f944fb895232cc65b8cb50a6a3cfc27e8335036a0c2c2058eec89af12a414a816702a2116425d807706420624226c003000a300a193c3270612113401c4295856e135c14a44db842e0e2620586910ac50a5626d800300ee0adc1c484c50529136e03b82b709b6000c1c484c509f5136e26d851d8952225a24bcadb092e37ba28bc2b700061012284c003056e0e2427b82b709520e24233835d03120c9c185850780b211c421644fb800a375a27bc4a909bf0d744598189061617a42984295800a35d2101c4a9052a0d7410144db856e135c03b84db00ee282c15b84970057000c01544db800a322226bc3250006119a190c3210306047c105811a89a312ec7424489820a32dc2598ce2820b12c425b8cb280ef087425484d1060e0c341858003091212e425a84d704660b3c25c8bcd09b633a47798fcb0242055c08286dd00ed136e25c8005192a04bc49444d78466338a268c003091213441678841066a12e45e6835d19d23cfc779816d0242046c26ac005192913460018489097212d42548ce3143e2f241d5835b073a102c184830d04a20a7c166802889130adc001848883e307c408f44cf812e016c00844c589a6125e2548495830216a448643f587560fd2244c46707120c34254806709120c2c439805308e2094448b802889130c34150835b059a21e4014825084670eac1194487838601b223ac1231ff9119e1c484a908e90e260158c350056101425b8c23043a2f0a1c2c91700210bce24382a0843b12a4087c3ad043a2142035c1f5023900ae202802b00d612dc6138405005601ac186869909623122036c4a9111501ae18684b7095201b403584b10d32119c152406d896e12c41c2406b982a00d644b8bc0805f2f040e08bd9049630c2015c02b17ea12a41838309005e0e24036849500d600d2036c10f0072055c01acc1b11f62f1a015c4a9080a12dc2588385006a1254050802b182a2f0447d806b82ae00e421c8152805712542548307061211b4017838906da01ac0ab8039005602dc216406b81ee048400a82cd05460eb45e48123010e2ef201ac405096212dc2548309060e00bc035806c805f00d40198249005d01ae07684a9060e0c242368405096212ac1c4806b021e0db4062803905aa112c042809f010622a42be85cf0b5618940b4808880db0e14036810f05e600e47f88014870b2eec5f78bf7075a195a036c06d070a004223fc21f06d110f60e2807c880b12a4244840518762f0c16b8c23064a11fc61a4405892e12a45fa83d3099e26ec192830908da02741b684c5189a12a44dd809d09663124192830908da10f416a83c7080a10b41fd80d5139e313a267c497098f0b5c61344c1843e3b7a24bc4a90912125c1e982d70982131c5e044c189120b5c24b83d309521304263c9bb064a0274184840b073a13161d0843d855e0bbc087843c898312241e984a9182a30b44ea8bd908fe092c2418c31000a300c09acf5702691226254806708ea120c4cb80ed01020284029835b04a111d60338309091211d224bc2d701522fba248c3ad0545121618684848657019c028818909220cac23a44918916125c1b241bd895206f2244c44d0065121e3498500840712c4254818904063d242964485859a0aba241c325097911fe1d78f99061111f61d583ad198911ee1d68233895208ca235c40b0b4911a616780f70d3213e42664467875a2f22017cf4f005e119a015cf4f0056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x119c252804515f10c0e254830b06120cd418681bc816312a4058426b8b4e09ac335429586021dea141c3db0591094e01584a91982287c11b8ce081630b5446e4081908a0d5c141402b810200ac25d8252805702c4040802b1b1633dc6398d8d083e16946c984b712c2361a0d6c543093206b40d5801281630a5418184b3096e02040158337077a110c18184b70056020426d8e47075e000c05883f289b70c0c25b802b010212cc19b83bd0886327a1dec0811a5631747fe81230006155a19bce431a4e396420f85a519450c0e04082538056094c7128d1f0886389a14ac0810b31094e129831101020a544c58598852b02042c64253810200ac0018c19010200ac058c005098a376a040c081052a02c42d88253097631ec254802b1b663b7410b815502da12cc6df8303077a3702181c8b30b7d094e04080b10605053611381548163053414a84a904a612ec25b8337083e136c2d282ff1e120cd419e8c7f01622eea26dc29509520bfc7848335067a2fec6e780b1831202c219bc4bb052a0cdc62c85a509b610746844337896e12ec6824253829a110c14a80810956317c19b83af038a169426d88e1073615840d9841d04a63a3a19bccf9097234ea0a6c295010200ac0a684b50966365a0a6c02b052a0cdc25d84b718f236e40e2802d029a17aa26dc1c5075e135625584a90b4a136c76e414d805636d453b82b7098a0c845f98db70906053426a43378056020414a8d97195e12e41398e73075e0cdc0158e6f056e14f426284831ce205346128535068a25421e8c5d703650ef619e8f3e866f00146f54295890e1474040802b0b3a145c25b8cd118d6107c17f82fd073a0cdc19d83150d760f441de86b30529145e040859d005632bc62f841f05fe0bf41ce833706760c5435d83d1077a1acc5068a090d5502c60aa8059042e02c226ac535068a22b2241c6410a850c861908466882b36cc25c8eae85af334425c8c7880f3038c072807880bb01747c0809a84830eac06140818102000c12082d7096a0014188869912c2165a16bc2410102000c4b080050a3a1642120c0810622000c12084b50d32145a14aca2d14521aaa120c0810482000c002857307ea14fa120c3110d32090414a84b109a9090608684c50b12120c2588003179902062af824100560b5c1dc81c501023b940018b51098a00145c340818abe0b5c04084a9065720ec10b8edc8103157c2a98241053600ac2548081065a0b5c0e2802d0182097c5bb831d01661da216bc5e5098a00ac2f440818abe154c2dd85e50772000c16b802b05460a6c15b82cd00ce1054040832b00a5097e0e2825e8bd700146bc45e5805617922ddc553098a000c16b455f8abe12e401585bb000a382a2ddc4b90b7517a60018bc48b7700ac26280031889157e01585bb097e157c258851d19a1175e4e984fa8b7716ec2eb802b0bcf14746d945d78056332a2ddc5bb075a195c015851d0abd16ee2dd802b0bae31e22f2c0051919175e015800308d22f1409184c5191916ee0158ccc848309042dd83110bae3e5c25a869918cd175e12084b900062f9426280051a3116ee25a84b9005635546a884971a9d166e43f883a8abf36e42588db48493319c2588c6a848300ac1248241000600142af858986221a622afcbdd098a3442124c02b0aa6000c00282d7098a344443083ab1a2509060158249000600142c48961048109266aa84b11aa102a625c84b719f100ae0548599015200ac12484bb0607000c002859a8493092405480030b7500ae18180a900560b3c00280030abe14fa2c8cd7b098a2fd2015c591060602a401584b5063a3efc66b402b85360c0c2a98249015200ac2548cff018231ec139802d01660ee40e2876a8b7f000c5fa43038152001400183030152092400184b90b772fd426285b7800a35ea2d8c5b11b8612ec73e45b1897212dc6cc45a98b52370c25a8eb68b5312e42588dbe8b4333fc25c8d5c8b3f39442588e4c8b3b32c425b8cda849302a41248599800600146ee84c51835092624385910152166412480b30006001418184b702ba009c18e859b9bda131461345998152000c002853e849302a400180050491165e62484c51c21164601580a900062d4c26280051711163e2c78e7d09663ada2c7c4b1096e39e22c4cd59096235722b5ccdb0962335a29fcbc7098a323a181cc4d098a3852124cbdf098a344a120cbb9098a316a054c2490606090425d80a9000a13146b94249848209242c44303848214fc01582410492162425b83030ad607241d78ee50482163600180050aad15ae00180050ad516260018005182a13146eb457798b212ec62f456f9a0a12ec69d456d9c5212ec6c742db875a0eac65342498482092425a84b10a7e000c00283ad0ad60b6c6b984c517d915ae61084c51bc50926120853f075a195c12445579a1613145eb4249800600141248c1c8a7f000c0028bbf098a321a181c003000a2e042628b4a855305747ad4249898a377a121cb5908ce2d8a120c303055212c412184b3096a230c139802b0952000c0608005096212d401685730ade16340e280b30ed5030606082410492054a181c2a90962090c25984b5118600ac5b98b7f06062d5a041c083023914f625485568a4b108410f88d486eb003c1ba801488cf12a403b42a98a7e0aa425d853d000a12ec25c84670006) (ReplayFast.packedGroup 6 0x32940008415190d06f604b81bd0491081e7ee8321009e017a0f6c3e306dd06f624881bd01e2025c14d81ed0b3e39342a983b903923b945cb83db0002193426341ed812e2b0c25481ed04361e320f6c097052906f604b820718ba025c1038ca118e612e465384b50952328c50282410852327c01d823703da1e8c65281bd16b509262488d24840f124404b8d8d040e092414ac9251c81092604b860d183600046ee863f04370cd456184a90c1a0d5460d8e4f1e7e05b40b781911bb9081e6c684b51c99025e10380970436316414a848704910a56103809704be0a6c10d84bf097a081c04b8c5913ee3194254838f0c05086e04b820718ca12e463583ab04362184631425f924a318a103c51d040d094e18680cc840f1244103422f89560f8c2d34207812e33fc2d08097096a35640e283b91dba01fc03e82d3054a15842b1822f088a081c18e809b0da202f2121c12309f507ee254859a812f249404b41ef83de106a07ec5e700bd025e16181fb0c1a025c254829b01fa090c12984b9096a16440f68ce3075615d45b042538536094c2a98233090e12f41aa837b18e1094e14d832b04be1874190825309620c9a129c4a9143e2874510825319ca1e8c0c8833502da08d403683a7074606fc0dd85150a26185430b85370a721a1a12fcc9509623242121c29b0ad6335c6478553096a0c9a07ec2c303f6183404b84a9053612fc07e8553097a16440f6825f09520a6c2c88c8f19b22d7c31f81bd863a06f207ec2c303f6025c254829b0a2e03f425c859119d23254515841481fb12fc2548295048603f450082368487324c2548a2503221e8c63f829b097e12f42088243076233ac2ab847f88fe33b22abc4a90606013421d447f884211fa208c31d02ba0bca14ac29b097e12f430684a9071e2eec2088294871f09d425485f500da0c340dc838f060d145e25f82c303f6025c64785170a7a03f228bcc8f19b2286420ac4a90a2d0e3e19a855e864307d41f184151fb50b0e161832103f6183404b848700020b5c25a8bc8864307ec04b82c306410cae63e84b119010c8630680010bd10b0e0fd860d012e0b0c19084b904ea000411843218c1a12a419082370002272a190c29b097e12f430682d70246000422e8bca85af00045dd42c3812e000430d41fb812e332c0fd80f105ae097e1d5827483f7025c665829b18f2121c66884b103f633346468321199e155c29a82750bea0e8414e806d099206e423341fb999612c466681230aae333c0008bc501ff0d8c0c4836f011e016204bc38f01fe0b0c1dc81c51dca097c1958101095218342a9829b0b2207b41dc81c500fa025c0fd41ed82ce20ec0f68150865712a4248832b1711097e1dc81c51dca154c254829b097a097c16c832714ce2dc412583031b090b0e07f838f058603c42f284910b51179625c84a905361644318828b0c7e05b419a8f3f166204bc08e81db03de17940db463189223852161c491071e03fc28e8630809b0b0c04283dd00220c0c02643b182fe1e8c1a48353095607d41f183b10c5a16aa31dcaa1046e384a318c4a90c6216a453d87a3046e064419a80d11b81187630684a901d21e8c0c8835304d9179e0fa83e31fb60d4c1368415823a003404a40ff871e12a420a83b9038a3b942f38989036a076c10b8153107603fc08e8b86882b179c0788414871f12a431d838f0c1a18741dc81c51dca0004248832b16a5187631d84b90002124430e438f8c7603c4254829b082a0ee40e28ee5000212445d98c4102ce1914033838f08aa3c2a20ac491082918ee00085e7043a147431d464d80ce2af404289968bcf12442f3464780022f4a320c23d03a515560b78f3e864f063425e428b895215520f6c28b064e10e40f6463f8952146c3c6463b9b6618345fa46319af612e470a462383920ee4772461f863a2eca28fc8fd1de510a65df860d193d0f6e0c68ddc837b0cd40de436181661e4a022c02b19160114661435186c20d4406243b182ee12ac21483db044a182406284250a3d0b4e16983b105450f460e083d08c3b3abc3068c4c8c37332c3068bc68c330c4c152435f87be0d7c165442982fe10a2306c4a901010a7e1e7840b05920c24166830d053d180e11b8c68843727dc25a8c67095208dc3d18c69066a086a2ffc5f9148d17f61a1851289970c345a5815d0a011196033803288bb132c11a430388ba109c2128464852b27f42548f3f066a0a54181441193fa05b40b7819118e106362088abc81270dbc1b1818d0d3624a47ec80928beb3f2c2ab80f300d917b666284b1198117ae17389568bd32f342588bc888bb0c2c22e830887b70f6c21d45e5842e20b22ebc4a90437086c0de45bb937e25f42cec1db037206ca040c86f0101166628d82368b2f0d5c43787a28b230d5411b83070936129407580ef1e160cca248c3ad1f1e124210cc4c5053600ac2548337008a36ac10c839d0816229a2abcef309963e3a233c0f30aad0c861908fab08cd16360908ef2852b0a54183436d8f46136c094421989520cd41b681bd08da08622b9c30d1f95132e1d085351de6132c07c829d0b5a06e429f84fc8abf0e8429a84a91e7e06f40b6829d02a213240ab85578b5a13fc29fc5f90af9145e3d1819109b70cd406840fd86420d54149854901f90fce18e83bd82ba3f2a19bcda9096236b2022c02b0642)) (q (ReplayFast.packedGroup 6 0x5440ab81670a123f2a0adc535058e0b2c16683cf02b60c141cf411b82360f6c013804d0236105420d896118b5106e013804d0236263420ac3db008a32341d68d111bb615d45c38a9d0e1e059c124810b0372092a202ca150462333a1edc045033b146c0ce43c389d23d3212ccd830a963602118c18309da0642026c027009a08c412c43b799d60ec651881fe860b102c1868304872b00045dc4231808a0e64248859709e601141ca831d00020a945df8231046a152c5e743958002272c3878b44871f13bc78f4259809a009c12c849118c60c441c783c318dd0e3e43083ab060631aa1b1c00117b909660268027131a0114248825904f2327c66a8ccf0842087c7708cd3073a0eac668829f8a963c5a13ccc9f19aa1084429821f049614941d088bf0bc206e46688cd30bf2152c2c042598922011464f84f10aca08d4669420f8a32148c2a580a70b82151a0e5cf1d1c950136026811b03f2072c62c41f985ea083a0e5c04d18e6009c08d82b7048232142108525043e214c1258f29111e0da42f185e1074607e4309860103960f64354867c8483011427784af0a9a32041d5839b053e0e72103c4630595046e0268027023631e2098c5c10b45046e188814b083e316204bc4f102a901362488027809a009c04b80450236335c6478a1906dd046e0138c7a81230b9c09d811b09c2004c1ca8fcc809b01340138c7b1942043413c404d86c2009e04b8045009a081c12c802704820edc1ed835502620b2c048811c804f011404b8207004e35641d88cfe84b33ad46e08b1b06de384a103c04d012e081c12083b704b23e42103c04d012e009c6ad8d5900020d8c5ef4027809a249475680271c8101362028207012e013428280451f220e3a026cdbf14f635ec07e8dc509e61e8c094833502da21c46e3804d15791016103810d080a141404b8f910002165c62444058b2e057a103c097040e10142828f90880b249475543db8c7613ac70943b79d6a2c5c0ff43b1949a0dbc689438f962e0674708426989e23b8a0cec69d12ee04bc4d9811d02120674134844686c70d8c57b437b800230721b7cf9d026220fa1b6c1c50ef10c0e2788836841f27f463c81ff18fd025e04b8303041e32841b08279808a323c27983990b2e09e21b0c92519950cae276870e8607025c63d42bb88a60cca120ca7b03fe370204bc303012e33fc107c045025e0424083811d02360904107826905750c0e181832b0a0a07fc275863b10de00044ef432b8606025c67f8d1306560cde0008bde865701141ab82c7059a0a84151830d07420ee44228305095a13bc6ad8d5d0a6a3bcc26481210b5a19d44188578864f1c3c0b384588607025c16142bb9586001a103c9251b6503f610380fc812f025c15d850503fe13ac4378a7b13be1664000863a8577025c15d830306432b0c1b68e4e8607025c15d82d285e713bc18142d38b2e3774168c00118350aee15d8097008a0b44097824081fb03f47ee42d19b8229ec1b642bb812e011427983990b2e057c13c8e131542302438787a317120cd418e80b3004600fc79f4279808a000411a89df189e1c3c2a58b53057615d20afcd7b00022fd204bc295012e009c0af426d8642017c1038fdd08f209b211cc091093d009e02289251b662c14276870f01fe2ecc620831d0166009c00081570b7638120afc9251d59025e29a82d3012e0c447cb88611f960a8427e8a6905fa0edc168863504720d0421186070daa1b5c33b864901ce038c13c802302bd025e29a8505097e01146d9809709e23ac412581b90216055c0b3861f1f95025e58280450536025c3878bb3065a030418e8360858724946a7424989e2383a120c1090b3a047210dc5f9043508d677081e7042e06cc0aa81b902da3b4c084423390d63ca210dc1b90b01068e10f88be826b02cc3bb40978a8605840d18150808b00ac04b8135197e12a41208cbd008a17b4101c3ab0455011614d8233097e12f42a9802b026a025c1208cbd0436141402280011786080c1ae8189034e015210dc235053608cc25f84bd005604d404b8241197a31dc65f8c9d1986117403681b901e6157c1798335043508d60158135012e090465e8235197d090609a802b012e32fc4c68c60846700ac09a8097197e318425c8cc5048232f425a8cc108fa08cc19a85d7198614f41ae8c8b043b00045e1421b861a22e209ac02b012e04d46a1821d03f725846a041e980022f6a09ac02b026a025c71a83ad131a08d471941bd8002305a09ac1e90a3a00ac04b821b038a09241d68ee5026a12d40fd8ba8826b09241d6802b012e086c0e2824b1dca06f45398da916ea36c409a83ad038a00ac04b8ee516ea154c6bb80010809086e19b84b9096a3a8a0dec02b012e06f425c84b504363e5c7514237838a36b20f4c2370a3a00ac04b84bf053609241d6847b066a175c0f484bd058607141258ee503f62ec45d584f70a7a2d3c0008b848587025c0158ea70a7a0d746ff8219800230ea0f4c0970056154c25c82191b5635dc1ae81e8849300ac04b8da709723a741dc81c51dca07ec5d342378a3a00ac04b81bd0972086c7cb89611d39086e25c809700563a4474a83ad038a3b940fd8ba4837b369c4b08da4812f025c0de8c5d012e06f4650821b194612c465382db048208d464f421b812e06f465084a9140a26342148c9f046e) (ReplayFast.packedGroup 6 0x31a4002840f18b5007e44581b90eaa31b41ea801f0c2215a41cd81af0bbe16b41d0853e88f3138c202c1ab0a890f6e013805b18c10da663582658386222a10dc50b0999016e1b484050436016c25684f304ca131c1e8844307b636f2132c21b131a335202dc21b0886000c2678181013211e432881510452099427b81570256014402d8021025e02cc64244cf988e043c5e844c784360114279896103950da6267821b008a131c6c28ab319320eb42ba898d17220da470744f7808a13dc0878dbd16261c3c5da44f7990a28d43878b66899f101410d84cf000a379a267c4050436131c64c81c10886081c70744c7800a101610d8027008a10146d88b0119920eb42ba898d17620da474b44058436009c71f8cc9075a07041ce8207080911f627587548437086c23e8421008a21441ce888f05b60f5465484430eaa13cc64f436989e61c3a10dc44706d2131c23e804504350da622384211e02131c267847c8437108410f8369073a06dc1d0821b0006076c2a5890d179d133e10f81b70006076c4868bcc898f133c263821f0842111c0228369097e325a267c00508f9131e23e84211e0210840028851192912fe2a584bd88ba0e7223fc54b0b8215e223ec447004e11fc2078c9d0842009c022821f19163b84663829f08fa0e72207c4ed081d11fe2238027193a009c2238421008a087c66184151e020e746638cc5074211ee2a5821a88bb0e8410dc1b504361782207c49f081e060c22e815488f302640c0865102a208a40ab895f025511761308228888f0eb44294445843e3bfa21dc4cf00f510a6247842c88371e5c1cd44058842107c74b43f7867a25521dbc4211d2d0ec61ea888e874700045f643958a9a3c721b0c3dd08750c861ab830b08162142182cabd0286021422d42d38386081a161cc59033a316a14ac6a707b10a460e084fb022206ca13cc1c1049509d620e8863120909ae6318c6b049f107478040fd8502126c1448229049d024620f8e0e809b0714125404b852203da013c0270096024402682d28123012c07e8027008a013419080911c99012e492802700961244720425f94ae053a129c3ad02970e7412982a4804f012c01381c1040e009c02581c102960134125888b09e224947584241838213b4445414b809a34940dd82410b2e01340a54241804e0f4402542398382081e1fb81b483f3230409084fa83770134161414b866e344a026c4910097012c650804d131a052c0258c87193e00042cb8bbe8297012c650804b009a263464f8045029612bc07e8ca5037632a411582db0a9a081c655835308420ec43088627117e126c07580e9042e10b433d41bb8096263464f8045095e152c16d822a8297013402584f307460a52073c98d193d013662e804b809624946658597009a323c0008bc6809b012c01389251996011402684af01ce161407e8c6519b202d40e1814b0ba6087c30883b1117e0a0414480eb01d2102c31482290cf5052e66f854d19b503f61aa82390595039e07e8cdc809b012c2798360809707e40a58027008a263402581e707ea3ca402684af04d6106c2a6820706ae00045e8404d89e609e2025c1f9131a052c013804504be0fd420a8241095e09ac11582750a9a081c51a833506ae32640138415016a04a40df81bb02da144c28a86390a6e14e430a8617009a0384073804b13dd09d601383f5192a011401381f9131a097c0a583f5082a0904257826b0a0a28ac3c68129066a05b479f809119c509ae668854d19a909062798275074212b401383f503f226340228cd1191a02d427881b90b02090466a425f83f226340a5804504be12bc18283950a9a0edc674826b19250ede0ff835510ea234a1cac20706aa11fa182c4051919097e27684f3199d07e60fc892518c6165c1ca41f983f2316c1358c6a83f301140fc84af0a9a07e40a58585004e316c4928c6304be31a411580b5037e06ec18289f707631e340c883a7866a2202182c58504be31a451a878d03220cd40b685150a2618cc30a86170a6e14e4530804c84bf07fc1aa8281092618ac06741f9808a12b41cc825e829707e40a58305131a0e9c669859700022f3a1d3c305131a07e40a58cd3192e07e40a5804507620edc51887a303220cd40b68f3f01223392182c1f918da052e0138045095e152c0a5898d060a0fd420d8cd0860b052c02284af0a9e009c18281c304d6092c64c43058296263402284af0a960c14668414b808a12bc2a5854f004e0e9c0a583f51aaa106e2cb80011799052e013814b07ea33c21d3c045095e152c2a783a70296106c1018045095e0c162a58304883732341358d54874f33c41358d1c860b03f464a41f9895a01141cc8305074e07e466943a7895a011478e8cf309e6355c0a5c41d02950c1618283a383f212b4022839904f312b41d18f1d04f10e8e2768cce860b0c1425680450732318a182c3111fe60a82135c3cd004d0906210821f0bf217820fcc41f02970c440a5415b84d6168a08dca9d0e1e2e1a026c3a707461a1a013c0270922009c08d804d02b607e4022839918e60c146418241190a105621081a2860b01142b2854b190a32042108f0082b7009c248815a84a7102c129415b98b201360138491004e046c026830509e60a6c2c88f9107b6056c648430589e60a6c2c883db1925056e279804507b6056c19a8f3f02da))) (q (q (ReplayFast.packedGroup 6 0xac2b280fc803b00ac2b240178086006c15b84a1092603a424d80ed07ca007404a81db00560f1c0398335014a007c00b8b3b15c60f542bd82b2802f126c25083c7092606dc4c482171416005c79682b4814b03bc07484a7014901ce00d80e901de014c052801b01fa010c0a384ef0616102c039414780360adc07680e90942124c1f280950936076c2158891002d029600189de80e70e7c1ce83d516760ebc5184043808603f2038c147002d010e00d802b072900762508493051e03a414080ed07ca07dc04a401b89420a3c24d82930a1e006c00f80fd014a00742858fdb07c6018416683c500e204840218adb028a3bcc4498ade808708242e081951e750076287801b003a007c2738043051e03f42a684a109360f145738a911f5e06e42bf82690b9d010e147828103ee1284144849b096e12e41e28ae714162a440e7804303ce01ca273c0fd00c2282c27384b907a229ba273c39501f90296287801f00360074568404394160704537401d80c203f200dc50f0036284407780ed003e190c505401b85120a3c0e9849b09420f1c28784930086291452c81c5075e006c51b82d3085621fc00b401b81de1bfc075876b094a126c0768f0b1362006c00e884f114a190c4a140438a1e03bc07580a5038207145418af9008602cc78589c2808707140e08a83093612841e380ef01d203ac149828109ce1bb43a485170816107c586886f1e2a279c1aa80430ec2146c0c7451781d603a43a480ef0dda124c24d879b085621bc01e89e689cf126c25083c7075a2b8c17084e6814b0a2414781d3093612841e380ef01da02941d683af15c6190c57c40a581d203ac3b587cf014a06d2287caef0a1e009c56b450f81da03bc32140fd892603f2039c0eb01da226c39380730ec9142e07480ed122514260028aba806703bc075803289ef0a241498848870b0c341c244d380062aea151c54f05450e1607780ed0709039e25a80e6899f184428744c7889e0f1a24ac4b309c510e6228843889030f147ae83c6876f11fc6a083b71d2111fe1a38ea10846350a1a3c41f083a353218dc2b9068d049e09387030d99068603783d70342053a056c41f015909160d08150827b058409e8106830f091418d417b830e05ea216c42d085f10bc20f84211ced10be74084231cd910b669f8d35083a34ca207c4071a1233fc20e8cfc880f3cac21184211b6502460488e171a26108c70240918122108420e8d108123024468e43db870e14847e6436989e60542045c36901150e461c88ded1be60ebc644439187223e9c647439187720eb470a436f9e8e10b21b4c42d089222e218dc4511e9d0b6e20385ca858715342c08579080e08442e7420d81aa05cc06b820d09661742151c4e9085d0a7620e85dc846b0acc15883fb0d1108ae19282b0815302a42b74209896211fa0bdc17b011106ae0d585488407134c24a41f1876a12020e5c3131761016e0c084d303e2016a0c5c2e709c504e61c88fa2825b12d41b7410f89de3b8a084c4f10271039e0a1810880b723040c0812d0b25007e0e580e7021e062c02d801f008a318c63683d511be06bc1d58c69078631aa0e5c0e700b6043c0c583ad12c2072a0fdc3d5035d072e46f8d56835f0cf41cd8aff053a0bea087c02701ce31840fd805b804e039c0878d2118ba0eb400f84ef00b6237c6964083863604ec041414b87aa236a087c01f09de043c0738045035e052c16141af803e13bc07380450296316c1e684af0a9a31aa0a5c0e7004e04ae0028c6081cf052c095801f004e011407383ad131a38cc2e988df1c92153c0e540e781ce052e0958045003e052c1ca82da81cf04ac073412f800a35ca095c045035e067409781af02560eb400f85d3040615d44c68209000a0922104c045000a046a101c12f035e04ac1d6801f004e01142ba898d174a07ce2788326835f07cc09583ad11be07cc104801f09e204ac1d6804504063c7c1518003059e06ba101c2090406007c27880451e3e360a104c01f09e2225c0954203800a07ce4c6812f003e13c40958027112e3692097c01f09e2043c095c01f09e2080c097812b131a007c02288df075607ca06fc4d301bd07ce1ca8cd0825f011400f812b131a3c7c669412b803e01141ca8203045600141ea81f3046a22340228c9500062f340c0812f025604641048108846b2234640422b803e011411583ab046907ce00f8045072a080c00281f3003e32540018bcd04d7134c0c080991182054411381370acd04e62698181013223040a882270272159a11ac3951e3e33ba101c01f09e2009c101898d1979080e0228027003e08ac1d58395198907ce00f84ef04c904ae34e851b025e26cc0b0812a835f37343898bfc8317007c022856480b7011478f401f80b6007c63780271a9a0eb43cb805b003e236c637401f835e016c00f84f304b6348a00fc05b035e007c1d6818b0e66348a03dc0e300f506be0d7801f01cb0eb420d407b81ca01ea0d7c1af00b6009c279825b1a8106be0c581af003e0eb402d804504b633f4524870f0aea2dba0d7c897003d062e087801e825b07cc0c5811e82030e34202401f80b6007c279825b18c5007e02d8045035e007c62c826b18da080c11a8c5b0a3604bc34e8101025a04ae095808884d701143aa820380b631ac101826a835f016c62e401f87b6016c0228369003e) (ReplayFast.packedGroup 6 0x1260228d1f009201140158e2303aa25547124049808a01241d78c9a8093154c0228521182a00ac71182cb051603c40828273005a072404780490f9d0a2e0228d870516347a230c39b079e0b2416582cd066a118477945218a9201140158e230c1a389402289591a3d0a2e0228e27096a0114078856d0056388c1458dd712b238940ea81ff066a38ac79f860d02de3052145c0450056388c14589591c490a2e25a80f103aa07fc19a852102da0a2a2a4c0451c4d151e01589591c45151620f85a4891308c469c43a9892a12c425a8105008a0ea40ed84891b3e26246c34489892a12c4082804509120f447164489808a00ac2448e230a8712c40c64489820a112e0e4806c875312ac2548495023a0ea42258121096204140228ffd0a3a38b2225c495096212d4022802b1b2a366416488c311a10416022802b195a041465c8543008a317c0228cb1008a00ac6568959195e18342a34105808a32c42a28045020a32240f3844b092a122425a88d718e9112e2a28045020a32240f3802b195a12a40db8217000205545e0816d0c1a3ec4657812312b215da082c04518be0114658802b195a12a407e816d02fe05dc2a48cb50b0a256465781d5066a1ff443885131976041411281ef0111041625584a902a617dc2f7844b122a14d40824549808a00ac656823101fe32242a3c001178115160228c9a8a8709b464442658962011401584a904ca399a29fcbef0c1a365a24ac0450056398c24a8e83046203fc6f78001185112560228d37008a150c10b84a902a632cc28285451c5214fc73c802b1cc630a42a3815502da15246cd8167092a14cc5d14549808a12a465988971c51151e19a8343025239ba2a2c0450056398c3068e6f008a34dc022802b1cc6256473c4543808a32cc71481b50a7f07140e08e850972366a290c0450a423cfc7154521808a15b226ece271dba32c20eac1d5058d125625c84b51d0a3cfc74541d589520b2c18581d5060d11e66578e73038212e46cb410189c6040426e428d88f21372142c28d050a05ac114815285430c4443082a107420b34290440582de17f21d5c097016e075a130c8e905c2027413042678aa60eaa105c16504cd04c62a58130832f082c0cb42a3925a0b22053c2b10546029c2e0848f080a125229ec2311bd514de0c480588a4713cc4dd445f800a33121b9c1c506e50eae1d583af0772389a1f5c005198501760f3805c86e707046e742b988be0ae211bc2370382070c6624237846e31da15cc3eb05720dcc14ac2950d1d11b60028d30888300146a143bb88820eea212c46d084a0d240624521841221dc05343fb87f60b221c6c38d1f45146e18b8fca89fb14d427e450b891e13ac2854519859e3bca28bcdc3038a363206ec0dd012914463538654886310c4044450f8c663d52285c3590a510eae6508ca70756326a284c31f018913a61a48ec288c3233c79f42a38566029c1c6828081c717e4274854f0c420a8c2f7840b042e21341ce40e1882611841cf40ad81c6038405644f7864a0c22273c3111f41134e3368030898701140f944a786863cfa1ddc6070d4a0eea133c16104ce02220cfc19f051a09fc27881ce87f711cc11a42e989662af476c882715ee0fec227847305d20312252c4bb033912861928826893713bc367409d813a3b0a249c3e106a60b1222cc1c51f5d020e178808288670c7415043c59b4e070c74e41f1830607c424f431b89de0f120cdc3730635049e2618127033508a6114826302a109be137862a842712cc77a88830426297c54d426187c208d20cbc261032d018e42e869500c508fe11f842b844e0222204c2ed1e490ff6316847d0c550e2e1c580c4842b102410a85cc8637117c18d40638702018a11ec23d04c602221f2c32501dd0366143827d02a6053c276818e809f036402781550ca208a21ebc00118790f1e0008c14878b1094184438598d60704695438399a20704723436586ca07040e48e5886cb338c0e18ca28337081426185bc80c7066c0314351805612ba09bc5350a2104ce099813701110ba61c182e905610cfe277808082f70cfc3ef4017802e05ea11ac01704690cae00b8432825b005c0964231802e08c2179c01706550a4e00b878c851f005c1a840b1802e02c2144c01705e5094600b825083ff005c0ff4281802e22d2122c01711c9075e00b88a283ab005c1fe41cf802e164a0cbc0170acd065600b87108323005c3d84147802e065a094c0170f45045e00b812881fb005c0c840ef802e1eba003c017000d03b600b81d681d7005c0ea40c5802e0312044c017011101be03783d7048903a625b875480e7107c773407181661dba01ec1830e5100ce2a785a68037055c7674017802e006c0398ab6803700f4279803302a2005c250849301de03a407686431576003c07e80051516007408b801a8067005c07780ed006629ac28d8a8b00e62adc3218508806700f400b8289052603c4038803302d501ce00b801f158501c61c284f7156d00f600b803d13a2134c00b8ac301de03b400f8643156d00f600b803d136a124c07780e90936014422c842b00e100f600b8abf092603bc07480eb093603b45028a3f158610ac059841f003e1bbc3a68ab7007a27443218072814b0d0c4aa4073892603bc07484a510e601440c4836480870eb42ba401b87ca025200bc0170036)) (q (ReplayFast.packedGroup 6 0x12dc695820101ba048c038822f9ffa317206ec0dd00e2342c100811d01ba01c402484b7095237846f189590a6a376c0ea83350a2605b40a881571eb6321a100c0dd00e201242598ddf0402183402484b300e20dea100c11d00e2012425981ed9a4e2564721411f85ba0a0a08ec071009212cc726811d01ba01c46ee81230a1a2e5c02482e100ce0a8a08ec0711836037403880011bb9040e0818e5508463902081c41f0842392a06ec049013a1314055c04905c223a416384730156040a063c1b303b602c608f811d02da048428f8f3e811f12ac1f1835f045e07b42d580c70c4a0372038c071011e3bac0388201009212cc254826719ae0d5416d82e1058e0cd42398955199a13a405882af07ba0c8c180832a86ab0124259802b1981099e024826706aa23a402484b304ce0d541f18eb903ce24421aac049096600ac74c4267811e240c1e78201011e0124259802b095216942a282a908160b6c74984f7175108060478049096600ac6a28c671ab207ae5208902811f023c02484b7096612a444b8ce2811f01c409181eb09f6023a0f5c2670402012409182e103d5080602484b700563a720f5c049096e0b241e78fdb1d7a079c27d8049096e12ac2548ee10b2a085c10f860f02a633c40f582010bdd0cc619a855484cf048c13342db91d20122133c267009212dc01584fb11d23312133c049096e00ac13381e71e5213ec6788cc5013a0f841ee80c5036625641c183230635099e02484b70056099c145c4fb1989099e02484b707c613ec6774105895612a41c4839c80e30414038416f87ba0312081c04905c223a40818473066102ae02482e111d202ac08141058462012425b84b3097600ac1e880b5038608dc1b28ce9098a0f4c08284a901fa05b402484b71e7e33a2082c049096e0cd41a181d519a1040e02484a9055e0b1c425848105aa211a06bc4990a820b1a055c3dd06460312047c049096e31aa038c51d00e201240158c8b03fe323417088e9058e0f3c19a82fb061a0abc1d0839b191d01c602484b70a3a32542598c910056322c2548c931dbe085c17082c7066a3cfc0b6815480db0f8c474404980e202ac0008049008a34340228049005637a40368df103fe37ac4ac808e8193160c06b408f809201c4055804502dd0126024828b04ce01b40228489020a023c16d806d008a12ac2548897020603244c442db821a0d544ac82da84cf099c086806d008a0a2c0ea82db0462256469c42db80da011429e8e70851701b4022802b04623992133c06d008a023e1188e7a80db01140478e27011e01c4055804500da05be0008dec80db12a40b78071015601141d480fd02da01b479f83350686099c05a81d508f1099e0b7806d00e202ac022833506860754145416f811e099a036c0710156011401582db00da00046f4406d85b6023c03880ab008a01b40b78dec80db0f2c036808f008a366425a8f3f09290f2e04780710156011419a834303aa39b216dc04500da023c6cc84b5092a14d42548071015600ac730844b0aa614144ce82c703aa3f7424c8e6d1cfe0b6c1a185af12c901b60478045196207240368e26811f12a41e583a9090e023c22a80710156011419a834303aa34ca047c3cb011e0ea2145c5471b2d023e14583cb08aa011408289590946023c6cb44a38796115425481d5066a121e79f844b82da03f21e5c049020a0114254844b079637cc25c88971ae9112e4c48045095612a4064c1db075e07142d2839b08160f3c0da85630ac2085c2fc85d90b5a162c06443cb80e200040554071898a01c2132c3af08c1040e6ce84b91d1501c608180451bda040c0228d0d02060114038802b12b237a2081c1030a920414132824304ca040c0388045005612a473085b11b3203fc73d84dd042e20ec0a98ba102ae146a132c103008a125425a8d990206011471380450206163c2258cb08207040c1e584870092099424a44878206048c24343cb80e2256408183cb020a011409184fb1a3d121e08284fb0a410f2e24a8487094604141d783ca8947125425880451a75121e4ac80708207040c0228d1f19f212e424380451a7604140e2845913120ebc2b08d3d03b616b41174487808a00ac698410380e20114015841f12b2365425c8e670b4a0412038c071090d023e25c8461075e39ca038c10508aa18340228d330a7e39c401d84a90a3a023c25c84b51ce612540e28535098a37ac4c481b503ce085c73a883b02aa054c7ee8b9f0182128c08180708a8f12e4739453f81fe1152243c04508aa18347124455808a00ac1458d95009200ac0228e61008a00ac69881050972399c1d784b91cce07142548edd042e3b9441d8b9c8517012428e810484cf01140158e60815701141458c25009201140158c2304ce2fbc25c8c2d0956309c5ec8105009a07141d785a51dba30c42b1840b042e02aa145c02b008a308c5ec8959184d099e024826707a20412133c0450c1a300c0248267024613ec0824267808a125425884871859023e022853e8093011471380451a3e01140248e2d096212542908c150056388c04781d5066a07fc71580011bae034408b408f808a151c7124049808a00ac711826707360f3c45582c905ca0a2c08281c90aa603c4016826704e6011468f80490056388c25485a510a6102c20f8e311c4a0a241a983091726031405984550ed5) (ReplayFast.packedGroup 6 0x184016836702460f24138822e879309841d443b586560f2417483b487930cac1c1838b05d20f2476c83a107ba0a6469088e118b90f7646f8d48879312cc1ca438b85d211021c1cd0706c634141ee8cf686e70ba4022432b80d60cac1c18cf91a1a0e2c1e483731a6d0f2669f8d3d07920ffc698440385920f3c48243c9879224121c1c01f07050ffe1ea890487fb0f3c49143df800a35321eec45918b10f2e2c48d0e876b00146a543a9800a35221c5cd350707344c0dd844086570cac1c18d4b000a346a1c1c32b0706343400f8d1287070e0c00f846c871300144db8d48870711b41c1804506c6350c6ac8d5d02460b3c7da4383808a09a4198cd2505323572195c32b06620e0c00f8d0c870706ec1bdcd3719f20dce0918d1f09f6317a1b3cd2705323592198c32b19fe344c1988d5d06c700b41ca43319a4a070c07c81231ab10cae035826906520cac69e89b71ad90cae0358269124a34ec67c8d0d0532347a194c1bb1a6901ae194806b094a0cc2035cd2319fa0ca41b1806b02420caa1b1cd4f1aae0d8c6aa83671a82238463143679aae0d8c6aa83671aa20cc41b981db1482248a1b9c3290162127c6a9436399fa0ca41b18d4118c6000c5ee81f91a450d9e198808306510d8e198835f896e098211ac2e104690ca61948d11066200140368d4086ab00540508168846b0b2404e83df04690d3e16f8fda86530cc419484bb1a22355c69180051a82192c413844f05c2318c22c8d55077e0d3c1e782c5051e0d8a1a7c331065212ec6a78d11000a3504325834b87420e6a194cd111a4633f41948d5102460caa194cd1106620ba419443319a66007c6a7432f87fe0a32195c4fb18c50ca60028d40842b0854271430189720c9a0fac1f5057b240c62c41f585ea31642d2840f057a07d2175c3d5124507d62a9849719f2000c0028bd319ea13140fa8d0302e624a468381211f6907d619e8aff1ea2002c1e7830d1a0e0ac403581f5019600ca16ec34314d10996177826485770c2445382ba85b706a4295416f88e605bc1b342d5883a108c69242cb800a3482155c42d04c20eda025c4ef00950a8e143818e823b0d2c08e4049869a0122141c02d0561091e45c80eb019902ee05d860b048e260213fc535189109be40e83fc84cf26043638640839f073c0a8865104fe05aa034c2eb00d20042132c2eb0189095e01682b2846f0c8c284420d917210940664201908a112409241ab89b206aa0f6c46f0a150756294826f0c5614b413f8fac834b0b1c16583e1071505e66f68001184d05a615984c705610556247848b065e182c21384ef0bed047e421803706ba1124283400782f20614003823d02a504160028bac81b300040028b4e81af0ed423b82ca819318d431b855c818f05a406c40ab89e60296291834d0095023e01684a080e310ec011404b805a3c0c11589bb05aa100c024c35b018901160028cfa805b012425d84b30096023c06480a5013a00b40558db4805b01c40228049096612dc02580a509a212ec6c781c51b7e0ebc016808f1a02032406b898b12ae158c27a82ab11610296064804b009212ec0528cf71b1a0414063811e820b023c025804909763642063c0c903aa0cd4306804b009212ec0528d8d00e212dc6c981ed17d9029602480c900e2012c25b84bb0952031c0828dc30a2e02940d98d7b1dba079c10b8dc502aa136c7ee4105811e012c02484bb1b8102ae30680aa818f032404780710096012425b84bb0952031c1b981c51a0a25646dc860d03aa2fec19a8f3f0aaa05b407e8d80818f01c4025804909760414064808f0096012425b84bb1b9e34144ac80c71b72360430681d506622fea082c1b5042e0ebc4e781a50ac604142fd8dd4819301c40258049096e12ec0158cfb1b5a369c6c48525075e08dc26a8db0811f00ac04780490976012c6d38cfb00e212dc6d68d89009a36c406482311aed032622c8989019236ba047c1ff0096012425d808f19ee363408fc9591b15023e038804b009212dc25d8231023e023c6828cff19ea0ebc22c87331312341c0648d08811f080411880710096012425b84b30976370c6bd898903b6079c0478dc48403256408fc23103fe01c40258049096e12ec67e8db91af236cc29284591b7a36ec08f83e3041901c60258049097600ac63d8c5918ee01c463f81ff12b231e2038c0490976012c63d8c73096e32040158c7718b212cc63e807112b231c463c860d03aa0cd42aa8bba83db09942aa8d72834b12ac0e283af1312095c48140c983b60322052c1c5018d01c602480c70a6a11842ac855b0742132424284fc8097012c038802b014a327208ec359018902960258071009212dc25984bb005612a408e81ed040207240168e35075e11d46ec8231098a120c71c8c170a6a02942d288b1034a38ca100c04b00e2012425b802b1c7507b60258071009212cc0158e36823b00ac038804b1a4103760008bd68097037402581ff00e2012425981ed1c990376024804b03fe0d3c07f823100e212a406e811d02460b8447483e107ba0214062801100de0ca4157845114ae00e208ec049096e37746ed8d0b0a8a378a06ecca118ba256464f404b84020374091811d1ffa099c10080dd0246147c025426780e23292025c4a900963cfa08ec049096e01c413380dd023a0004610860d12b2391a133c0710092)))) (q (q (q (ReplayFast.packedGroup 6 0x3b8c1688001189a0a64627417b89de05ec74c8123005a12bc2a68e35078a03e20bdc33f0002312460d8175824613ec5e3416f800230e20adc001186d03860c48728816b0e8419540a982ae15ca036c3ad0c31002e166800a808f0d9c68e4045808a01b418c804500da0a5c05a815b008e01ac05483d102de2ee205ac15b00da011c022806b081e33ec14b8f0917a502a66948bd71a5e0b5431e406d81c2011c036804500d6056c05480b504620f440b7817517b5056e04e806c816b037c05a80a907a2056a0bacbe917c60d9c5ef416f800631820adcc6518de0e0c63040e1808e0114035817d01c234bc6968d211a4e056c06f8d2907160cf426740a99a1233ec67f80a906ce037c68140e182fa011c036804500d602d46978bd703560b5431e8d28816b131413040a99a1233ec5e9817b19fd011e1988047035e01b402280a909e21b3c10181f4815313c43678d211a5a34ac69280a91a4e0bac0ed8003121a2f5a054c10902b5011e022826d008d02760168260808f011403684f10d9e06bc10181b1037601ac0f581750ba60f4417088e9058e0f3c04e80b5015231b44fc89f5066a05bc1cd80471fee076c0f280b105f610d41d2837901c227fa0f5c3cd1ab906ee03684f10d9e349469581eb18b906c61098a9b0be60e1c239823106d506be2788045035e016c5e9826d000633ea0d7c06d008a341c0be8d01035e33ec27886cf1a0a33fc17581db000624345e941af89e21b3c67f8d0511d20f3c15e418b874212dc23d417d808a020c03640b5870a02d20bacd2706ca02d2054cc6d18ce248c635406d808a02a40ba806d02fa34fc1368d3100d60c641b38d3882fb01b40ba804509e2016c5ec826d036101b60ba80a9008a05f418c829700d6097c036417d815201ac0be81bb041105f60ba804500d609b4278805b17b60c6416e8d4682eb02a4127825502ea34f41ea817d085a0e7a0bec0450152093c12a817509e2000c1018bd882eb01ac022817502fa35c4035841d05fe0afc482417d87aa0ffc0d780031ad6037c5f44175808a01ac0ba85890316359a0bac3d503f6000c46f888d073e0e84205817d02ea2f8406f8d6282eb09740848be302ea2f920bec2cf0d320bdc00541758a9a12c40be80b5037215fc2c085c90c1210c40ba425f867a06bc20d839705fd09765eb8f1b1a51095612780a9008a01ac683825507fe342212ac4f1000609ac5e9424f815206ec00f8d3084130d1c76a41bb8152011403581bb041209d469f420989e204ec69b848904062f641a1848683e30d0c3ef418d917e085c12f413b82761ae40c682e715ee12c41ed84e0815301140548d35105235640f88d43059e000c5ef80df118216346ad41f1815209b402240a980d602a41da8d34835707c42768087093e060c16481ab01ae14aa0f8c4ed03e107d61e689da8363000c698415b80062f5a054c04500d602a41948d5f1a6a350c6b083111f422f7c06f815a83170c443898fa117cd056e09d86b9118205b420c887117c504c609d818a8153011403583291a6a350c18881091f422f7a036c00317c5011603580a9008a0e2468e815b00da04c40d88d191a2a347420e8a390b0a17ec0fa8d0f06ce235402b87df06e20c5419d829d04aa143c2da83a50ab907d61048d1c836312dc1af8d0f06ce0a7c68b41318262347468c841d0b4a316a098c1311a39056e035804502b634341e589251a19056e022806b071202a40368d0d02b6343c12e8d1c82b7347468a815b049e3462036cd13008b0d541a7806b008a0e2403681b103ea06c409182cb04e20ea20d8cd651ad210742d28c66808b0d541a781b1015201ac25b83c900c20a7c1ef804502460ff4091837287fb34bc694841d1de60e7416683a105650f7e6a28d6906ce358a1e4c35f03610e2e29a8d2886f70a042bc41f599f607d468242af87360bec18683a1055d0d56220806d836201b4054434f86aa06c4054806b06f60f241a783de86f712cc2b24355871606c2150c121041f0bc41aa41b183620dec00f82a083630e2415080a900d606c4216820f1a76169462f420f826234fa0adc5c10a96083c0ad420984ee1f7a098c733120a0e841e78209026217e4307829c841f152c3d5820f1fb9056e7ee83e302b50a8669a806b05420ed66ac8589124a350a150c06b015233fc1508d5d0a4e31921c4c0a9066300b42b241b1815206c403581bb05420e22117c5ad0ab906c669a8027088102a603580a91a2608bc68e80911a3606c41ff8d0e86573b6c15a422f8152346c689832b00c234641178d0f11c2316a117c0a90656344c0308d1903d6316a054c32b045e02a46838d2d0662359c09184fb18d90cc66b8833100d50d2e7658ed880bb0fe402e43318792357a054c22f065601ac05483310696112421d83fd0769100e1668402889301ac1e4843b9a5e0a646b7434b80d60d2c1af83df0876001407c8d21038231821a5c2e9079235341ea834b1db110ee09183ff1a890ff6170840287bb015c53a873287931ccc1d08ed887070d9c634433181520e0c19843b5876a079c1b9812318ce26246b243b59a4e34ac23a8c5c87070cac25b800504c2350a1b9c00509f63182054c32b05360dcc6808cf703ce001467d826111d20ff40544367867a1f7a117c32b07060ed41178d67024601846b68ffd18d908be1da83830656) (ReplayFast.packedGroup 6 0x90c66540ad813a009c05689591c4d03fe1f185aa815b256405680ff124a02b40bc83051cf239ec29a81ad005a32c40fe832d17420c5c17e80b3085e1e4c27880c082f305e410a8925041a10bc13b82fe842b05e44928ded1cfe08340f38f291d0105e64928214815b256405640f98a6a1012056c92502f22564056830512ee24940b68e79184e129c0c18e7a815b009c056895902f102b610d842f12b2309c1368e8101f239ec17f83350159086e4ac89251c4e083410acd9907a232c2106cded00623662102c897191107f60b3806709a507ee29a88e6829314d409b85ff09fd04e609c81c1029104c62a1813083d713cc1b4858704c60a8c11441e983d221c479f8e8683d33cfc7444175822e0e9c0944163800235d20a4c1c51b0104e663881c31929049e01681f281f3108c31e40d78976099a067c205024d02ee12382b0805300a467f40b788a602ea018c0f1006101760fe805c815b127c06b80ce80d317142bf4031815a00c403481390522335a056c069015a048c018833119ba3b8410b88eb012d02b61218031800a01a40568e3502922e5c05b80670062058c07c8027013e190c71341499a4a00b400c814904c2389a0a4c395029101a60028011008a05d42788897015a04e4034817503d2048c00f802d03f6083413081ea841b32b407f8cb483f7107c00f802d010a0bfc19a839f079e32b419882c519720b3410d8fb083d307a400f80c5196505d60088045015a04e4034841f03f6048c00f802d010a0bf464d830d01ee055c322817483f7349c20f801f1c5207260168084818b00b405ac41f010b02d41ce4069827202b400881c9000a021409184fb0246007c65e827119a232bc016864b05c20efc1e08068810b33340e083311f5e3aca034c28f058a02141f080690189072600280111c66007c04e8e24828b0d041f482948273001409c814503920ba465f81c105d200b42788f1f1f5e3a7a0e4c139028a0a446588027197d04e6002813900220724106804483d700b42788f1f198e330c0f38891116507260a28139002201140e481e989e2225a0e4c01f0bd632b20a2c145000a072471382e91c6907260138e34828b04e4002801f028a34841748d1e828b107c0e484f1003e388c0a28c9a82730044134813903d607a417480051d2107a60f481eb805a13c478f802d03d60ba40028e95054209c20f5c01f1ce609c409081eb000a397a0f5c02d08b60b9c10a413982720ba400880051c6504e6008813903d300140f48e6c8273007c712407590be04e403a41759da22e4a0a4ce51172e188c65040a789620bc405341459dc6107c2d281451c5903e605b842b075502b60088045000a00440f581fb000208ac0568175189102b6016822b003e08bc09180ad01f20f0c0a440f989f62f2a056c41f131613ec1ce82ff061a0dc421f83a1068202b435d80f9056a0fa40e189d71e6108be61b8261185108ae60d802d003e305c1308c14843332f411a8cae83f707ec0008c43024613ec5e241fb800230620f5c005002207ac00081fb04320ba42f58c26843330d4611820d883e0d2a0fdc01f0002009c61a41eb83d2000461282e9186507a600f80271d21053600b814d0111072676d80d281ab08bc06a414585be255a009c1c90a650046009801109de00045fa80811ee503ae0028e348027004c00880eb09de020422040eb8026004419b404b81d608aa008c005002100a600f8cf8802300a4008804b067e33ea025c0110c8e00a6002801100520cfc6908c6109de225a014c005002200a402581e90002028c16c8bb904862f8206ec02d07f5012e00880dc805300a400884ef0002225c5dc40298022007c68f4011805200440a28071093a012a014c005002600440a280710052068600f8d94828b00140d0801300220cfc0a2802d18ee0e3c6d78459093636b20d0c011002613bc0408d9518ee0eb42ba8b7481db0b940764011800a05140f58013002200040478bf0814706bc0514011802604340008bf105d20b8427484931fb62ff477082170342004411b828283d7007c009800117dd06f65f881ff17f106c65ba81ff16f905ee1868ece828b00140a28013067e36220a2c0130745028e11b820c80e313bc03883070616109c128407186b60124128831a8027001427780710102004c038828903fe05ec016808f003e028c0008c290246305427d8bc081470b9424e832f1579004e03884ef010201c40d7817b003e004c106830d046e00045a6815d1d9e2f02009c071021a13bc24e82e500de06c4008c0110026028c0cf814483630b9455e8401002105261e980f880530b94014407182f601c40de8149003e02ac731812303610526016807109de0e540f581491dd62ea40fd8e36837b00b41c78395037905267518e3b02460a2a038c17b00e20cc40a4420989de137a0dec219037a235c0f383d680e30cc42778ee302f6007c12780710411093e711807181a60c3403842099cd20a6473341fb8a1a225c0918cc083d72e540f58e3680e307ec0dd82f11db20e8410480b300e10826663815d1dc23f0c1ce41fb972a32740fac15d1d9d07ae091850c8377225c5ae41b1803e02ac71184fb195905260a4801f1c4639a40f381b3038232b20d7c3530357109c78a417d800230d20bdc4ef02f63b8c016838f02fa3a7474f82991c6905f619f84ef071e)) (q (ReplayFast.packedGroup 6 0x36540fc8cac8213037c00f8009021204c40fc8cb48263105c022410981be002400f810383f232ba06ec08d01be013c00f80dd00890236027802d011a040c71983dd1c7d040e098808d0206013c02281f9043e037c14b8108820707e4664408d809e04bc04681030266072414b83b11c9104ce06f8e5d07ee392a046c12f011a10840e4812f011a04c4027827901be333c20a829719a50236027812f0262023420f80df03f23b14676408d811a3352098c0df012904be02780448233020c71b410998c2331c4628cc28203393c20b8e4081bb39ac73b83f71d19034673b80b11c6103360048da6817f38c41b38e248143060408b80ac813323040908181013207e465f8cdf082e332a04cce551ca6040c0c640958012008a046c1f91c95022e1d08f831d9d008e0118daa80df2e6c71584111cad017e7268e27055a2e5a02dc49d0b8e0bb414640418a0a008a014c25b17dd008e0148023015a0044020805b004e35d202dc05b004e366202dc0ad09de0a4c19a811702da014c02d84911e7e31f202dc4ef05260cd408b816d00a63cfc6cd405382622af408780bf1069010604e80238012008c0d08da6804700240118da5005a369c05a8cfa8047002463b8029002235dc0418da9005a022c5f880bb061a0c947e58b7502ae33ec1b480b302da008c0208f3e8053016c056808d0052025402f818f03d601bc0af80530132111c0b14099888e2fba02fc08d012a016c0568117025205b419a834900e2017c13681751b89017e4388099088e017a04cc26d1b41025602d80ad02520d2403880271b4500a6014805a811b016c04680ac80df02b427984e9011e0a1446c806f039e1a8a046c4f305260d24038802719f101c617080dc80bf09b4641405b801231dc6c48db11b4e33ec210805b00e22fc4210805f0c7a369202fc04d1b5a12dc210821f01760c9402f405b98ee369c67d842100b601c64288d9480b731dc6d3804d1b5a108425b805b1b4e108410f8c770156017e77f8b7480b702146d2405385ae31c2014c5970159003e77e82c4801300a426b802900b6374400484f100a500260148dc1001e36dc6e9825b0011016e01484d700b600a40078db70012000c5fc810904b9016e0148dc1001e36dc1ff8dd280a7016c11740298012007c12a800f801213cc007801f005a0e3c6e3829b005231ec3aa8d8d0a2e092a007c01f0b7e007c6c68dc5001e371c14d8029043e3b840278d7a801f007c2df801f002235ec279800e80a30cf4160404f89e6080a004c04f001237046ce8d03005a02d46db4009809e08bc02784f30012016c26b4009809e36746e080050012022c6bf404f80a2361c6c6804f1b160cf44aa8cf6809f0404055804f0022022c6b9404f809e04ba028c05300a2365c19e8d9912aa00a2028c05f1b4600446ba84f100062fbc007c09900a20894113807100ce04cc050800e80bf366467c802d0842149410f8d9f117e12fc6d0405380a6017c0468db30b6e0cf4278802d05f6000c186831717ea0ad45bc809908721192046c05f008a110c278802d18f23c7c0168dbb07aa240c10c405f80be097c67f405f811a017c0168407012a149406680851b71033610f84be812b00b40428dbc811b00b468483dd19f9017e022840f039236ec0d18dbc80a700b4029838f00a60234279800304a203a4414805f04c603445fb408d80a613cc02d85b700a613cc02d8585005a00146c28cf5043e149421088531b02096422e40558baa12f2029c05300aa022c2df805300aa00b404580bb061a020c001802d17fa2fdc1ea84fd1776237c2fc890307422fec1618256811702ac0284055802235ec6c183d506c636044818c7080a313cc0c08369034e1944028816b033e023408c405380a616fc055804f0b6d014e004800317fa08d45ff400989e600b4004834d06b60dbc066823706a2154414082ef04ad002627980ab009e0a1478a84630116102c238805900a606140fb809500123b2c12b404f89e606040d38051009e0152131c335068a22e478a8bff17f60c342058262831f13cc13e8287031e1942131c8d506fa21a2130c4b70a96170c1bd425f9b8e105c6d9425d8b12372212ac4371b6509460028f66849f0efc1e08281035701240d54247843e108477f410180062fb2069c3af06d9029e25982f101a6029c08085c702d108d61d88bd2845f000c5fc422b8b5e0ebc490421b89e2080a058c2f5016102b604e821b003e08540568d1e833b00b40ce421b842a02b469240ff875e03fa10cc3951b710856056806b016302740138215015a08640228d3504362dac0588d3f04530c5c02b40b1805a0e542b28d3d03ce02c204bc1d7012d086e69b8d35024e059c0168d3f020e0bcc0908d3908063bca10ac925042908661828044842b08540568d0c842b00b4056819d008908360ae88fa81ff07144e740b19a76262462f40ad813a02b40588e25003e0832058c027016200b405682150aca39dc10f842f056e08640268e730a9603fa10ac0ad016200b410a8e731cea079c1ca8f291ced085605680b11cea079c4c48cae8163009c01680ad1bd6085405880ad079a39ca058cdeb056e0e541558e77043e086c14f8e71027639bc41c80b0843739dc6f58e75117e08c473842159bd606746cb40ff9dc239d40db85e303b6183c07f420d813a02b40138e6c82f3) (ReplayFast.packedGroup 6 0x104c17d81e7022218dc1f68079087a0a5415c805d0a761332031c1c5062e262476e82fb03ce000408980790132085c7738c351d3e22cc0538d431d363a647728339026e0ecc0ec4025800a003425d8025016a0192012c099174d0036002807f000202f41d78733097604342d28903062e02d4206841305f601ec064800d0196038c03e81b9038e260441e815702420094280838100c62bec29c81e1022901f62c280c900f612ec2b0856300fa16cc2c58605013619547bd86591ed61a0c35681d104460ddc012815702b2035c363827b049a07dc46488cb054e231a071c317139e06e44c0883d02ae048428d80251f6a066c1bf869e8197038c19c8294801b12ec1f383ed07de05a42b081b9107a00340658731098e1cb2071c0ad01c638fa05ec0991c6901fe0028099172901961d78733038a16944c48edd081a078c03f85630476019405e4181895a12ac193417d9c4e38b40be8c1480b7016c16f816882ff2d6c5cb8961172505f6235812482ef001465e41759d4221a474e416b800a08720b1c0051991057e1d6873303960a920a8c005195905360028cbe82771de45d84133819e04ba076c4930501003e2778357024a2114205842701da003a097c2b505660bbc11b4129884212f203ac14300ea3eca08ccd4b02e6351a036c001014a04040368bc2822f3ccc79c88b8821f00145ca4109815a3a52080c001015a30ca079c0ad1cbd017e02f8e34812f08fc04b40e39c7205cc71e40df815a38ca06ac98b1fca030a067c48d035502e627783e4802f005c29840a5800a05f2049c4f3002e0b6c1b44007800e0542043cfcb18a9020e0028ea080ef12ec0a1820e80e30d6400b852e80df0664067404f891a0982025c0a5009501060098d7a804703c40114013809e004a014c06f17ea004c03782e3002601bc5f58029002202b2014c01304a201bc0208bff037a2fcc014806f17e20d7c009825100de2ffc02081bd17e62eec5fd83af0e6501be0018013000201046bf808d1aed014e1cd80e3079e035201ec4f1029900d62758885060e07b418f81d48027004c01182310011008e011803d01a208c401a802300a6007c5ef8c5104f22f1a029c0350046004c029801f188210dc6254053806a008c00984ef0ba6007c62582d3189a043c624827f059e195c28c888b099206fc0e080f307e20eec27f4035802600f40118c15184e2f642218c2509e600d201ec03d0046306c011803d002608c45eb8083183a307c2218535183213cc015804b099602ea01ec013007a008c029823118960cf417a8045113231442788897178d014e009803d05ea110c022403d804600f40808108807b08c4011803d16a2057407d81c1178900f60098083005602ec186803d17c22d1c1de8be2807b00ac05d830d007a2d540fa8bca807b00ac05d830d010608e45e483bd1689008e00180138026008c009803d015a07fc047802701b900f60098041015a06c40ff80df012604a41a4807100860372009c06f00ee32740298e35182e38fc0098e33046207c471c40139c6a38fc6908421007a004c5ca403d9c6a040400f8e22802700f471c80131c7621447118083096e38dc05d815d0ae501de037807707a22f0a03bc06f07a232fc118806f00ee0f4465e808700de07c4661408780a601bc1e88cc880ef01dc03781010472040a01ec183007a127c043819701710406279804a80ef01dc037808302020f4465f410189e6007c44b8cac81fb39ac00f8ea080ef01dc0378ba700ee01bc1068cbe80ef01bc07e8117020213ac03b4117803e2e72080c101003e398a080c10109e6225c1f98cac8203007c73240fd846201bc07e84f3112e330a07ec0fd09e606ea07ec4f3005a02ec186810080df04ec07e8119015a07fc0378e4f02ea09b4729406f83fe01bc047801f025d01be09981ff022e04a40b6833500de2e6479f8b9a80df0a6c0ff806f02ea0fcc1368e5a826707fc04e812f9c5638a408b84db0251046602980fd1caa027400f8e3082130f445e240fd842a04ec04e805301fa009c27981ff112e32d207ec129066a045c0b6802704da07a204cc2f5015902360ff80ac80a702640298d89011a388c00f8e34811b08c460b80fd1c6620cc71a808d05fd03f61188e39005a13c402580bb172a0c340ae8fcb0231014e04c809d00a5034660d801f1829014e05684f101fa05b41188129066a014c0138e2b1e7e38a204cc09901a2008e118802281a3009c04e823101b9012e01689bb064a012c184409981320344278888b0382040e656801f197d0266068810309e2222c0e08c61013232fa081c0d1005a08c427880bb061a0c9404181bb02ba04046a38ecf198504060ae8fcb112e3302068c215046200b42b284f101fa05fc0d7862f013a0d8414480d081bf010463f40d1822e05dc0bf812909e20d840f7842501120aec11285f0817f0cf443840a199b23f2c66b404f8436013a04cc0c51979023620f8d20809f028406f808d009e026472a8e350202349204cc08d01be013c066812f04660a5c06f80991d75024e0208dc0811b023448681db0b2e02fc00f8045085a04240688297118204840c08093003e040c715818d1c5d040e2cb801f0162040a068c59701a104266c38f291b4503760208d9c817f0274046c04f003e037c04680dd1c4602fc71540dd811a013c00f80dd0212))) (q (q (ReplayFast.packedGroup 6 0x6bc25c84e900d900ee003800d0972152c1cc4035806a001401d80c7003e003402f80a48077001c0068035000a012425c8043009e016418e803b1d9d01662ba83ad1a85013e7358d31048e3982024c007006a00145ce8253174d00d6003800d0092064418f8303002e00d4054800d000e005c0c8819502ae0c340028ecf00f900d60038191032a055c186800d0092005c02e801501b1005e0ca816503220c8c18f84f3006a05041058016806b064405b819502ca0c8c18f84b9006a0d6408e828104de205c2be81cd012501260038191032a003402484b90a96055c18684f3149611f4002816f1f96056a01bc19502ca05840c8831f09e612e4032820b047e17bc0aa8036809306540b2816103220c8c18f8059016e01940278089009208da021c007008601a42cb8027078d01b60518281110d01a600684b9000e018e274864b05c203b2021c063001a001c2798195032205940218141063e0c8c10580a9002f13cc00b835900d2047200ac191063e12e400a80a880d30a04204405f897201ea021c043000e017c1298fc08087010c0038191032a0c340ab80051c6e3f2c71c40598a96064418f84b9049e025c0e680688093012406d81d700b1010e0218063800a2e5471a8e23075a026a021c007001a06440ca831f035206540b28191063e13cc25c8065041601c401bc281025d005601b835d00860dba003c0ad002a05dc0568015000e018c00684b903e63bc40dc8163049604aa003c0ad000e00540028cbf195a0c4400684b900ae05ac03d8cc880c7005400280ad193900560568063002a0014036810080c7003425c801503e6018a054cfb30286039c76c82f11f4602f2031c01500c6001405481671f66003425c82f301923a9461f80f91d51032600684b905e63bc40dc824b1a862f6c0f88d4681530054036c00d097207f2031c0051c7e38d420e800d0972021412d8062802b01b40028ba5002a397c2ba83ad1d2101b600280a90192032c00684b900f601b2065c961174d03260548015000a031e00684b9000201ec61140a9802a001406380c90626001405440c982be2e9a063ce6b173a08a47304015802a001c0028ba5001a12e40808065012e350474b83b70889001e0038005001a12e40638001016a2f6a063c00d0192031a057c21f015d032625c8229016a01ec6a640c7801a12e405a8b6c817b15c42724007814a003425c8005174e0c5c09e8065000e02a623f82fc812f001c03fc161033e041a03dc13d00ca001e278800700cf059404b4007800e042a032c13f127100560028e331c6a003425c80b51a410036033801500ca07fc279800d060a009c659802d196a009403cc1571f960c3445c8845066a15545e04067813a0052032c0ad002b00b40068005020600540128157001a00146628191061a21a4664800f02d500ee0ab8025827a0da42c386c7047a042a007c19502c205940c88323019e003c04b4015801a117c016800d002a00940028cbd195a3c0420f8c60804b00540068005197a003405a8c60802b00340a6400f813e0052006c00f001a13cc0168326801f00ec0068025013a13cc0328027000230b409288450402003c214833280cb009c73e403b8076019c01282b700f100ee0328067001a0094279803b0002034201dc03b064205f202dc4b500b6084a033c00d004a13cc0328027000202046134065813a0092021c4710a6d0096006802500ca12d4002806700f6010c5d6407b89e60ebc03d809b038a01fa04dc5751c4501ee1d78b95038a04ec78f8faf175d019e03b806580ce0194012800500f6010e0218e6680f700340c88195061a055c7678d4880cf00940328067038a001403d807f875e3b942ba8d3080f707141d7800d0322065418681571dca01ec03ecd471f96351203dc3af038a3b9425d850500f6034c6a6407b88b20462033c025075e01942ba800d000a38dc7118191032a0c340ab88691f9638fc01e8e3880cb0414012810f000a01e202ec00517523f2c5d54015827e099400a403d832a05840b2803d03220c8c25d809f027e0e4c00a82a7026500967dd805d004a001403b8e60804b3ee402e8025001a0014730819101520652012c02500bb0ee40028575174d00967af8fa5001a06540c88157061a12ec0028e3502ea05cc22c8e9e801b00940068eaf00ce007c739400d804a003402e801f077239040e2877909863ac202ec025001a0174032806701a6049c73b406580ca39b202ec1671c8238941d784bb130207cc0dc87791c95009602e800500f62584012407b801a001402e806500f501767cb800d00ba071403e8067024e0ebc39985a5083e34fa03ec065024e3a041258d3480bb001405e805d00cf0034032c167021a12ec4c080d70d62074c3368067018d01762d2841f1a3d003602e8065001a017400280f30772007c2ba8bb280bb003402e8005004a258403dc0991ccd018e04c8e2280bb018c006800500f6017418b898905f6079c19a8f971cfe3f74730407b817a3ea44b0898b1a3d018e006800502fe01e47cb8ba0801b00340318065800a0422031c005001a018c0328079875e07142d289031312158422b81e703ba0fb421e83d90a22026a032c0ad1d21018e00280df001b003400284bb004a02d404c8d48804b026474e400d801a0014012806300bb0ebc0e285a512060c5c4c48561081a) (ReplayFast.packedGroup 6 0x14c6bc8ddb191a01ac03680b31c1e024405740539bb6013603580ad1bf2381403c8e0b0016323402683af1c1e237c0298e0c80f302b46fc8e05001613b40748f111c1a024477d40759c0a02b4038cdf901ca3232036c0ad1bf2017c0314069801600246bb40638006008a01ecded1bf60b3c7084023811230240118c0700c6304c20e803d096e01d2031c06900c600f2034c03d1e2230140118c07181230341fb8bd4807b008c0428068804702246048023182600f40348bd5084216945de403d9812008c609803d1822152c25b8bd50076300201ec03d1812008c609806d074201c460283b117a901c625b82b506460acc443814706a60692036cc09004601e4609403d9812008c609858500d201c45de822b1815008e03e8c0900462d2405c801f1805008e00c807d09de01b460180ef061a01f40ca815700f600f4011407d810e01b403e8c02810f00a42778087011301b460140879802222c0e180e900d102165de8c09180e15145ea407d80fa0274602407d982230241ea849b00d2240c5de407b98120ba476c8c05074201ec46f8c1080f701ec03e80a680f701ec609407d89663d640b9807100d101ee6048ed9074201e64298bd480c712dc03c8063180d01e660484b7104e0c344c58bd480eb02146044071982230245de83af05d2237c602406d803e3022034c06d189a01a40098029181e00c462b800504ea30ea034c069000e1294607406d988a01b40038c0f025a314c0038c0f00d206540c8823102ae0c34043406d80522f342798897184101a6616801f189901960ae8b8480bb05745c74011800e004202cc2250855015e09180b1048603dc0ab80e102d501561ee8d1c80a334644348d1c802f005c6fd404f800e36540188e6a8093010c2264017802e010e0c48209023d00ae7028dfb1bda139c6044023981a3f2c605400b801600ac14b802280570074021802b013a375a021c01d1bc20144021801d001613cc02a8de3190e012c1548b808087007401bcdd70057007c6ee401d8056027400e402b803a02b42798205004e0076015801d006e382200ec043003a13c4024401d8086007400540438056010c6fc84f30093222c0e08c8a808700ac0058049009e3814707806b0122010c10f818b10a5013e279888b009e015627980e8809f03c409c40498056012402780571c1e01ac0218e0700aa092a02bc4f31116070464880f1027201560dc8535059e195c23484c90742119a027cdeb09e60812024c02b001601240278057095212b42798e0f00aa010a02bc0f10f5a04e4445405580763812027c06b1a2613cc1fa87ad1a3101266f58df71a1a13cc26087ad1be5010e70784c11c1500ae0158e131bfa110c68b402b801600ac0218a9715320bd42c280f11bf601144c5895501861aec18a830f0289010e27882f501e2013c024402b808637f402a8df11c2600ac05a8d1680ab010c70f825b1c25010e00580430b0a015454c8a971c06241439983e900ae1f7c18a830f06820a5202ac2f501e2013a021c2f501e237ec0988e168017002c05680f10026010c6f0800b00a3376c6ec833d1bba25546854043801602b407880130086325c07880130086380470e800b1c1a070419e80fb036a055c10b8153029e13c40b68e210a26145427c85db05f1010e00580f10026010c0288c8b038203ec0da8157042e054c2788e0304f2343a028c0511926070444584f11c3e09e468b405180a23bec02a8c8d0382222c278809080ab0f5419e8aff059a0aba028c04909e203c46478e1704f20112021c0f10026002c0218dfd1be2324c0a58e128087010c6fc8a99152e37a464581c109f606cc0da80fb0326077c0f2822d0cf21a0c6fd885104b6107c1104043808638140288a93151e32240e084fb036606d407d819303be0794116867901ea222c27880031bee05c405f4051809213c4048805080930124445404381e2010c027c3f70089010e646814b1bd5002e07880130016010c6438055011e2e04154804f1bc5015600580f1002637940218c871bb237741ea88df07420ebc6f18003096e0e7c600840b025e0d6c78a404381e2004c0058dd7190e094c6ee400b81e2004c005804309e603c44458139009f12dc0314043801603c400984f3112e009c644403789e600da005c0f10026013c00584f30085002e0058049040d002e279889719163bec46f840b07423c5419a800b04ad013e078801309e6222c0e08c8f09e6222c0e0801f191101260e08c8e8087225c64b4037912e324a00bc003181100367b98007801a001c00b803589e60c0200bc035002e003400384f303fe12e41828063004e009465980791969005e01a8017053600140814017806a0544003800d097200940ab8037006a0c0c0c88017061a0c7c1f580a91f960014660403b843e04a201bc03502a2001c00684b9004a055c23e8075006a152c0c88037061a010c02480a11f96339c01d8c6680933f2c6514043994a33b466c8c690077140c210821f00aa178a01ac035004e00340038043006a00ec000804f09e607fc25c80591dc60124060802500ca04f402f81ad02ca02246178c2918562f643ff81e70a6a04d202cc001000e13cc01d803503fe010c00684b9060a0094032813d00c606b40b2820b0112165c3ff8c31185e30a4615861103ce07ea027c0270972018c2cb8b4c8093)) (q (ReplayFast.packedGroup 5 0x2e2a01ac043005a04f408b802509e60c9c0608047003a012400f8013009a322401a80b31bee019c02f809f027e1b14108827307221c643cf87570f3a237c1fc806e809b00b401281570086011c00e80130322003c1868015009a3f2c70f824719250136023801d00263b3c6484015802a01da025c047003a004c01b8c871ae6012c00c8195032200e40ab830d1d9e2e02025c0470026012400e804b1bce00b4001802303fa08a45c0404b805a07cc0398b80808f0014024403989e6012a00ec049000a012400f8013005a343400e8cf500a200640238d1b009a0c3418b82b516d2059c77881870071013600980510032316c029804d0065014e00980510032007c686801d19ea00b414f8d17067a0154009802d03e61ecc5b44047802601240288019003a33d462d83d50006240c5ea8033008e2da418b82fd00be0242023c01300a2006400e8cf5005a0bcc0f980471a2d0146009801f1a1a007467a8c5b09e606540c88157061a013c68b8fcb1a2a014c0288d1b07aa240c01980610029014641587ad00a1014e0098062809f004c029401d8026342c078801d00a60112024c013009e343c6308d21000e33ec11c80130092343a027c01f0026017471181031bd2001c02782791b290176009805d00ca001c64581950322055c0b3807480cb0174009802d00e201b4645800b09e6010c02580bb00ca01d60bd8b8480db0174038800100d901c60148043012901b602e8011005a01b464e8c171c7e02ac2108b9502ba022c1ce406d80ba01b40088239199101b602e821f04722f0c0558b5d02ba06dc08880f680bb004c02e80c51b4a00647198cbd006207041258e9680bb004c003805d0031004e0ce801280d7010c0144049800e011201dc049007500d66eb8035009335d4024801c80b7375c02d8d750132006401ac421043e2354019803517063bfc644405b9bae00740ff805a80bb263406a8de880b702c400c404d875e0e6c15f82fa8077110c00c4033809a37fc019801900763462026c0330132006201dc4431c2900ce01d8dff1c2a00cc00f8df2806707fc70d804d1b0213cc25d8191032a0914019830d071a3f2c02d8e18807700ec70a40538086018a026cde30472325201dcde30006008c0218e1b003a3604016801f004a37cc0ab8077032215cc70c403382ae01740ca8d808033381403a8deb1bb6006401d804d1af1006603a8deb0032381c6468ddb038a03fc2d28989075e240c2b08563036a38340ed83cf0b5a17640198e0e80330064705403b80a600ec6f54053803201da01dce05060a01c200cc06b096e00640298d791c0a046c0c082491bb600ec688406b970e) (q (ReplayFast.packedGroup 4 0x274003800b001200141488cbe801701ac0664003813a0004005800d0016000400980190082004c04e80011bf6000c0118d13005a07f45c48317001e16e470b400f80260004016809d1bf6000c01181fd1712344c647809700361b1a005c09d0002004c078800b1bf6323c6ee8003004601a4459821710d9002e000809d01d6002c0788045001e0044018809d0002020a008cb030b71003e018800101e2011475882791995002e00080f1008a002400581791d55002e018809d00160a440008cbf19be105c66c400b8002002c02b8cd68017090c7dc40098002027407540018012027400480ad00160024279800f00020204068400f803e002c0088007001207fc06e8597000200ba005c009003e004c0058d75001e0c146f7400f8026007c0048037001635d4686805b1bee322401681f317060cc46fa809900320cfc01181ff1be202cc03f84f101fe00cc2a68025002a055c02c8021007e0522005c009011a002a004c01f0026012400e8047001203c4007803b1bad003e0238013001e0064062801c801f011c004800b009e0122004c0470026002400c801d08860122004c04b0092003c01480430011003e02380490026003c0314015813e04fc1ba400f808600b42798327008e007c009802502ae00d45c18b8d0322003c18680151f96) (ReplayFast.packedGroup 3 0x480070002000c0228d2518ca08e467f40038012001c0018001000a389c6588d99006207041258e80800b00240008027029a009c004800101d6009c0048007000600040028da7006209e407e4005800a002600180010026323c01b8ded004e0024020824100d100260008013000637b40048027007a00b42198b8903fa07cc179816703d600aa004cfb302ae050c0008013000637b46478d13005a3e4c5c4831d1d9d000e00480010016010400980031a26323c0ca81910072055c1868ecf1711002e00980030002002404e80f1002e01a2004c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32098 : (runProg 6 (evenMask 217) (s32098,get4 s32098 0) p32098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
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
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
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
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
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
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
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
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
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
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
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
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h54 h57 h68 h69 h73 h75 h85 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u4 := (R u68 Z141 68)
  have u74 := (R u75 (R u73 (R u65 Z434 65) 73) 75)
  have u77 := (R u75 (R u73 (R u65 Z443 65) 73) 75)
  have u89 := (R u75 (R u73 (R u65 Z446 65) 73) 75)
  have u105 := (R u75 (R u73 (R u65 Z447 65) 73) 75)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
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
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s32098 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5287,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1426 32),(R Z6182 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2275 112),(R Z7096 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u54 Z3167 54),Z7603,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R u75 (R u73 Z539 73) 75),Z5541,(R u75 (R u73 Z539 73) 75),(R u75 (R u73 Z539 73) 75)⟩,⟨(R u96 Z1646 96),Z6388,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2462 48),(R Z7212 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3579,(R Z7753 u105 105),Z3579,Z3579⟩⟩,⟨⟨Z924,Z5738,Z924,Z924⟩,⟨Z1899,Z6598,Z1899,Z1899⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z7405 u77 77),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z4836⟩,⟨⟨(R u85 Z1186 85),Z5855,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2050 48),(R Z6960 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2997,Z7498,Z2997,Z2997⟩,Z5141⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5364,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R Z1490 u21 21),(R Z6211 u74 74),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2314,(R Z7125 u89 89),Z2314,Z2314⟩,⟨Z3248,Z7632,Z3248,Z3248⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z5610,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6422 u105 105),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2483 112),(R (R (R Z7241 u74 74) u89 89) u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3688,(R Z7781 u105 105),Z3688,Z3688⟩⟩,⟨⟨Z989,Z5764,Z989,Z989⟩,⟨Z1954,(R Z6644 u105 105),Z1954,Z1954⟩,⟨Z2823,(R (R Z7435 u77 77) u89 89),Z2823,Z2823⟩,Z4933⟩,⟨⟨(R u96 Z1235 96),Z5872,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,(R Z6994 u105 105),Z2136,Z2136⟩,⟨Z3044,Z7529,Z3044,Z3044⟩,Z5178⟩⟩,⟨⟨⟨(R u3 Z307 3),Z5410,(R u3 Z307 3),(R u3 Z307 3)⟩,⟨(R u96 Z1548 96),(R (R Z6308 u77 77) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2360 48),(R Z7145 u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7705 u89 89) u105 105),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5650,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z6504 u89 89),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨Z2645,(R Z7259 u74 74),Z2645,Z2645⟩,Z3858⟩,⟨⟨Z1030,Z5809,Z1030,Z1030⟩,⟨Z1991,Z6710,Z1991,Z1991⟩,⟨(R Z2887 u118 118),(R Z7453 u77 77),(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z5062⟩,⟨⟨Z1315,Z6088,Z1315,Z1315⟩,⟨Z2179,(R Z7043 u74 74),Z2179,Z2179⟩,⟨Z3080,(R Z7548 u105 105),Z3080,Z3080⟩,Z5230⟩⟩,⟨⟨⟨Z377,Z5480,Z377,Z377⟩,⟨(R u96 Z1599 96),(R Z6345 u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),(R (R Z7193 u74 74) u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3451,(R Z7734 u105 105),Z3451,Z3451⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5700,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u68 Z1848 68),Z6556,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2677 u115 115),(R Z7279 u74 74),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3883⟩,⟨⟨(R u85 Z1122 85),Z5830,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2021,(R Z6911 u74 74),Z2021,Z2021⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R Z7473 u77 77) u105 105),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5108⟩,⟨⟨Z1369,(R Z6144 u105 105),Z1369,Z1369⟩,⟨(R u75 Z2233 75),(R Z7076 u77 77),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7584 u89 89),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,Z5256⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5298,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1440 96),(R Z6193 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2287 112),(R Z7100 u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3191,Z7608,Z3191,Z3191⟩⟩,⟨⟨(R u75 Z545 75),Z5558,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1650 96),Z6400,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2471 48),(R Z7217 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3615,Z7758,Z3615,Z3615⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5744,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6608,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2796,(R Z7410 u77 77),Z2796,Z2796⟩,Z4871⟩,⟨⟨(R u85 Z1190 85),Z5859,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u112 Z2065 112),(R Z6964 u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3006,(R Z7513 u89 89),Z3006,Z3006⟩,Z5145⟩⟩,⟨⟨⟨Z287,Z5374,Z287,Z287⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z6221 u74 74),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R Z2342 u105 105),Z7131,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3259,(R Z7691 u89 89),Z3259,Z3259⟩⟩,⟨⟨Z628,Z5622,Z628,Z628⟩,⟨Z1750,Z6436,Z1750,Z1750⟩,⟨(R u113 Z2507 113),(R (R Z7246 u74 74) u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3722,Z7793,Z3722,Z3722⟩⟩,⟨⟨(R Z1015 u4 4),Z5779,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1968,Z6664,Z1968,Z1968⟩,⟨(R Z2834 u115 115),(R (R Z7440 u77 77) u89 89),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z5001⟩,⟨⟨(R u96 Z1242 96),Z5922,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2142,Z7003,Z2142,Z2142⟩,⟨(R Z3050 u115 115),Z7533,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5185⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5414,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u96 Z1559 96),(R Z6318 u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2376 112),(R Z7152 u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3337,(R Z7710 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z724,Z5654,Z724,Z724⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6520 u89 89),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7264 u74 74),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z3862⟩,⟨⟨(R u85 Z1072 85),Z5813,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z2004,Z6888,Z2004,Z2004⟩,⟨(R Z2892 u118 118),(R Z7458 u77 77),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z5066⟩,⟨⟨Z1327,Z6100,Z1327,Z1327⟩,⟨(R (R Z2186 u74 74) u105 105),(R Z7047 u74 74),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨Z3093,Z7553,Z3093,Z3093⟩,Z5236⟩⟩,⟨⟨⟨(R u68 Z386 68),Z5499,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u96 Z1603 96),Z6352,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),(R (R Z7198 u74 74) u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3460,Z7739,Z3460,Z3460⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5705,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1856,Z6564,Z1856,Z1856⟩,⟨(R u113 Z2718 113),(R Z7287 u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4751⟩,⟨⟨(R u85 Z1129 85),Z5835,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2026,(R Z6933 u77 77),Z2026,Z2026⟩,⟨Z2982,(R Z7478 u77 77),Z2982,Z2982⟩,Z5118⟩,⟨⟨Z1378,Z6160,Z1378,Z1378⟩,⟨(R u48 Z2243 48),(R Z7081 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3147,Z7588,Z3147,Z3147⟩,Z5260⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z5306,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u96 Z1452 96),(R Z6198 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2305,Z7105,Z2305,Z2305⟩,⟨Z3222,(R Z7612 u105 105),Z3222,Z3222⟩⟩,⟨⟨(R u75 (R u73 Z554 73) 75),Z5563,(R u75 (R u73 Z554 73) 75),(R u75 (R u73 Z554 73) 75)⟩,⟨(R u96 Z1654 96),Z6410,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),(R Z7221 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3619,(R Z7769 u105 105),Z3619,Z3619⟩⟩,⟨⟨(R u3 Z944 3),Z5749,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u54 Z1930 54),Z6624,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7415 u77 77),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4900⟩,⟨⟨(R u32 Z1209 32),Z5864,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2073 112),Z6970,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7518 u89 89),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5160⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5388,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1523 32),(R Z6226 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2346 u77 77) u105 105),Z7136,(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3264,(R Z7696 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5634,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6444,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2550 113),(R (R Z7250 u74 74) u105 105),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3761,(R Z7802 u105 105),Z3761,Z3761⟩⟩,⟨⟨Z1019,Z5788,Z1019,Z1019⟩,⟨(R Z1975 u118 118),Z6690,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2839 u115 115),(R Z7444 u77 77),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z5039⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R Z6042 u77 77),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2151,Z7008,Z2151,Z2151⟩,⟨Z3055,Z7538,Z3055,Z3055⟩,Z5191⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5440,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1574 32),(R Z6326 u77 77),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2387 112),(R Z7157 u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3397,(R (R Z7715 u89 89) u105 105),Z3397,Z3397⟩⟩,⟨⟨(R Z746 u11 11),Z5671,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1830,Z6534,Z1830,Z1830⟩,⟨Z2668,(R Z7269 u74 74),Z2668,Z2668⟩,Z3875⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5819,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z2010,Z6893,Z2010,Z2010⟩,⟨(R (R Z2942 u89 89) u105 105),(R Z7462 u77 77),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,Z5070⟩,⟨⟨(R Z1355 u89 89),(R Z6126 u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2191,(R Z7052 u74 74),Z2191,Z2191⟩,⟨Z3104,Z7562,Z3104,Z3104⟩,Z5242⟩⟩,⟨⟨⟨Z471,Z5505,Z471,Z471⟩,⟨(R u32 Z1628 32),Z6364,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),(R Z7202 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3512,Z7744,Z3512,Z3512⟩⟩,⟨⟨Z883,Z5720,Z883,Z883⟩,⟨(R u68 Z1860 68),(R Z6576 u105 105),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z7291 u74 74),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,Z4771⟩,⟨⟨(R Z1169 u21 21),Z5845,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u48 Z2032 48),Z6946,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2988,(R Z7488 u77 77),Z2988,Z2988⟩,Z5126⟩,⟨⟨Z1395,Z6166,Z1395,Z1395⟩,⟨(R u48 Z2254 48),Z7086,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3154,Z7593,Z3154,Z3154⟩,Z5264⟩⟩⟩,⟨⟨⟨⟨Z247,Z5310,Z247,Z247⟩,⟨Z1476,(R (R Z6206 u74 74) u105 105),Z1476,Z1476⟩,⟨Z2310,(R Z7120 u89 89),Z2310,Z2310⟩,⟨Z3233,Z7620,Z3233,Z3233⟩⟩,⟨⟨(R Z588 u11 11),Z5586,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1658 96),Z6415,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),(R Z7226 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3656,(R Z7776 u105 105),Z3656,Z3656⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5757,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u54 Z1936 54),(R Z6632 u105 105),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2816,(R Z7420 u77 77),Z2816,Z2816⟩,Z4914⟩,⟨⟨(R u32 Z1219 32),Z5868,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6986 u89 89),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3031,(R Z7524 u105 105),Z3031,Z3031⟩,Z5167⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5394,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1534 32),(R Z6297 u77 77),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2350 48),Z7141,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7701 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z679,Z5645,Z679,Z679⟩,⟨Z1770,(R Z6496 u89 89),Z1770,Z1770⟩,⟨(R u113 Z2557 113),(R Z7255 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3829,(R Z7821 u105 105),Z3829,Z3829⟩⟩,⟨⟨Z1024,Z5801,Z1024,Z1024⟩,⟨Z1980,Z6700,Z1980,Z1980⟩,⟨(R u54 Z2844 54),(R Z7449 u77 77),(R u54 Z2844 54),(R u54 Z2844 54)⟩,Z5058⟩,⟨⟨Z1307,Z6062,Z1307,Z1307⟩,⟨Z2156,(R (R Z7038 u74 74) u77 77),Z2156,Z2156⟩,⟨Z3074,Z7543,Z3074,Z3074⟩,Z5211⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5464,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1579 32),(R Z6338 u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2403 48),(R (R Z7188 u74 74) u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3434,(R Z7720 u89 89),Z3434,Z3434⟩⟩,⟨⟨(R u75 Z767 75),Z5686,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R Z1844 u4 4),(R Z6544 u105 105),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2673,(R (R Z7274 u74 74) u105 105),Z2673,Z2673⟩,Z3879⟩,⟨⟨(R u54 Z1111 54),Z5826,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z2017,(R Z6904 u74 74),Z2017,Z2017⟩,⟨Z2962,(R (R Z7468 u77 77) u105 105),Z2962,Z2962⟩,Z5083⟩,⟨⟨(R Z1359 u74 74),Z6132,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2214 u11 11),(R Z7072 u77 77),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3115,(R Z7579 u89 89),Z3115,Z3115⟩,Z5247⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5529,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1639 32),Z6372,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2436 112),(R Z7207 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3536,(R Z7748 u105 105),Z3536,Z3536⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5727,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6590,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u54 Z2750 54),(R Z7401 u77 77),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z4781⟩,⟨⟨(R u85 Z1177 85),Z5850,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2041 48),(R Z6952 u105 105),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2993,Z7493,Z2993,Z2993⟩,Z5135⟩,⟨⟨(R u32 Z1414 32),(R (R Z6175 u74 74) u77 77),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2261 48),Z7091,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3158,Z7597,Z3158,Z3158⟩,Z5272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5289,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1430 32),(R Z6184 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2279 112),Z7097,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u54 Z3175 54),Z7604,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R u75 (R u73 Z541 73) 75),Z5543,(R u75 (R u73 Z541 73) 75),(R u75 (R u73 Z541 73) 75)⟩,⟨(R u96 Z1647 96),Z6390,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2465 48),(R Z7213 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3589,Z7755,Z3589,Z3589⟩⟩,⟨⟨Z927,Z5741,Z927,Z927⟩,⟨Z1900,Z6600,Z1900,Z1900⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R Z7407 u77 77),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z4848⟩,⟨⟨(R u85 Z1187 85),Z5856,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u112 Z2058 112),Z6961,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2998,Z7499,Z2998,Z2998⟩,Z5142⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5368,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R Z1491 u21 21),(R Z6212 u74 74),(R Z1491 u21 21),(R Z1491 u21 21)⟩,⟨Z2315,Z7128,Z2315,Z2315⟩,⟨Z3252,(R Z7688 u89 89),Z3252,Z3252⟩⟩,⟨⟨(R u68 Z611 68),Z5615,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6424 u105 105),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2484 112),(R (R Z7242 u74 74) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3708,Z7784,Z3708,Z3708⟩⟩,⟨⟨Z993,Z5765,Z993,Z993⟩,⟨Z1955,(R Z6648 u105 105),Z1955,Z1955⟩,⟨Z2827,(R (R Z7436 u77 77) u89 89),Z2827,Z2827⟩,Z4934⟩,⟨⟨(R u96 Z1236 96),Z5883,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2138,Z6995,Z2138,Z2138⟩,⟨(R Z3046 u115 115),Z7530,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z5180⟩⟩,⟨⟨⟨Z308,Z5411,Z308,Z308⟩,⟨(R u96 Z1556 96),(R Z6310 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2361 48),Z7146,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3331,(R Z7706 u89 89),Z3331,Z3331⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5651,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1796,(R (R Z6506 u89 89) u105 105),Z1796,Z1796⟩,⟨Z2646,(R Z7261 u74 74),Z2646,Z2646⟩,Z3859⟩,⟨⟨(R u68 Z1031 68),Z5810,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1993,Z6712,Z1993,Z1993⟩,⟨(R Z2888 u118 118),(R (R Z7454 u77 77) u105 105),(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z5063⟩,⟨⟨Z1316,Z6090,Z1316,Z1316⟩,⟨(R Z2183 u105 105),(R Z7044 u74 74),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3081,(R Z7549 u105 105),Z3081,Z3081⟩,Z5231⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5482,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1600 96),(R Z6346 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),(R (R Z7194 u74 74) u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3452,Z7735,Z3452,Z3452⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5701,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1852,Z6558,Z1852,Z1852⟩,⟨(R Z2678 u115 115),(R Z7280 u74 74),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3884⟩,⟨⟨(R u85 Z1124 85),Z5831,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2022,(R Z6913 u74 74),Z2022,Z2022⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7475 u77 77),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5110⟩,⟨⟨Z1371,Z6148,Z1371,Z1371⟩,⟨(R u75 Z2235 75),(R Z7078 u77 77),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7585 u89 89),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,Z5257⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5303,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1444 96),(R Z6194 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2295,Z7101,Z2295,Z2295⟩,⟨(R Z3208 u118 118),Z7609,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u75 Z548 75),Z5560,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1651 96),(R Z6406 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2472 112),(R Z7218 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3616,Z7763,Z3616,Z3616⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5745,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6616,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2797,(R (R Z7412 u77 77) u89 89),Z2797,Z2797⟩,Z4873⟩,⟨⟨Z1191,Z5860,Z1191,Z1191⟩,⟨(R u112 Z2067 112),Z6965,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3009,(R Z7514 u89 89),Z3009,Z3009⟩,Z5146⟩⟩,⟨⟨⟨Z288,Z5381,Z288,Z288⟩,⟨(R u32 Z1520 32),(R Z6222 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2343 u77 77) u105 105),Z7133,(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3260,(R Z7693 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z634,Z5624,Z634,Z634⟩,⟨Z1752,Z6438,Z1752,Z1752⟩,⟨(R u113 Z2508 113),(R (R Z7247 u74 74) u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3758,(R Z7797 u105 105),Z3758,Z3758⟩⟩,⟨⟨Z1016,Z5784,Z1016,Z1016⟩,⟨(R Z1971 u118 118),Z6668,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2835 u115 115),(R (R Z7441 u77 77) u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z5007⟩,⟨⟨(R u96 Z1245 96),Z5930,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2144,Z7005,Z2144,Z2144⟩,⟨(R Z3051 u115 115),Z7535,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z5186⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u135 135),Z5415,(R (R Z324 u5 5) u135 135),(R (R Z324 u5 5) u135 135)⟩,⟨(R u96 Z1560 96),(R Z6320 u77 77),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2377 112),(R Z7154 u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3339,(R Z7711 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z738,Z5656,Z738,Z738⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6524 u89 89),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z7265 u74 74) u105 105),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3863⟩,⟨⟨(R u85 Z1077 85),Z5814,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z2006,(R Z6890 u89 89),Z2006,Z2006⟩,⟨(R u113 Z2921 113),(R Z7459 u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z5067⟩,⟨⟨Z1333,(R Z6102 u74 74),Z1333,Z1333⟩,⟨(R (R Z2187 u74 74) u105 105),(R Z7049 u74 74),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨Z3099,Z7554,Z3099,Z3099⟩,Z5238⟩⟩,⟨⟨⟨(R u68 Z391 68),Z5500,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1605 96),(R Z6358 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2428 112),(R (R Z7199 u74 74) u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3462,Z7740,Z3462,Z3462⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5706,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u68 Z1857 68),Z6568,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2719 113),(R Z7288 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4757⟩,⟨⟨(R Z1147 u118 118),Z5836,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2027,(R Z6936 u77 77),Z2027,Z2027⟩,⟨Z2983,(R Z7485 u77 77),Z2983,Z2983⟩,Z5120⟩,⟨⟨(R Z1383 u11 11),Z6162,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u48 Z2247 48),Z7082,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3150,Z7589,Z3150,Z3150⟩,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z5307,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u96 Z1457 96),(R Z6200 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2306,Z7106,Z2306,Z2306⟩,⟨Z3225,(R Z7614 u105 105),Z3225,Z3225⟩⟩,⟨⟨(R u75 Z557 75),Z5580,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1655 96),Z6411,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),(R Z7223 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3620,Z7770,Z3620,Z3620⟩⟩,⟨⟨(R u3 Z953 3),Z5750,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1931,Z6626,Z1931,Z1931⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z7416 u77 77) u105 105),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4903⟩,⟨⟨(R u32 Z1212 32),Z5865,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2074 112),(R Z6982 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7519 u89 89),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5161⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5389,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1531 32),(R Z6228 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2347 u77 77) u105 105),Z7137,(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7697 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z676,Z5635,Z676,Z676⟩,⟨(R (R Z1762 u66 66) u97 97),Z6446,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2551 113),(R Z7251 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3762,Z7806,Z3762,Z3762⟩⟩,⟨⟨(R u68 Z1021 68),Z5792,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1976 u118 118),Z6692,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2840,(R Z7445 u77 77),Z2840,Z2840⟩,Z5053⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z6044 u77 77),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2152,(R Z7009 u105 105),Z2152,Z2152⟩,⟨Z3056,(R Z7539 u105 105),Z3056,Z3056⟩,Z5192⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5453,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1575 32),(R Z6328 u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2388 112),Z7160,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3399,(R (R Z7716 u89 89) u105 105),Z3399,Z3399⟩⟩,⟨⟨(R Z747 u11 11),Z5679,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1832,Z6536,Z1832,Z1832⟩,⟨Z2670,(R Z7270 u74 74),Z2670,Z2670⟩,Z3876⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5823,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z2014,(R Z6894 u105 105),Z2014,Z2014⟩,⟨Z2946,(R Z7464 u77 77),Z2946,Z2946⟩,Z5071⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z6128 u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2201,(R Z7068 u77 77),Z2201,Z2201⟩,⟨Z3105,Z7563,Z3105,Z3105⟩,Z5243⟩⟩,⟨⟨⟨Z472,Z5506,Z472,Z472⟩,⟨(R u32 Z1629 32),Z6366,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),(R (R Z7204 u74 74) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3514,Z7745,Z3514,Z3514⟩⟩,⟨⟨Z894,Z5722,Z894,Z894⟩,⟨Z1865,Z6578,Z1865,Z1865⟩,⟨(R u113 (R u85 Z2726 85) 113),(R Z7292 u74 74),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩,Z4773⟩,⟨⟨(R Z1172 u21 21),Z5847,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u48 Z2035 48),Z6949,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2989,(R Z7490 u89 89),Z2989,Z2989⟩,Z5127⟩,⟨⟨Z1404,Z6168,Z1404,Z1404⟩,⟨(R u48 Z2255 48),Z7087,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3155,Z7594,Z3155,Z3155⟩,Z5265⟩⟩⟩,⟨⟨⟨⟨Z261,Z5312,Z261,Z261⟩,⟨Z1479,(R (R Z6208 u74 74) u105 105),Z1479,Z1479⟩,⟨Z2311,(R (R Z7121 u89 89) u105 105),Z2311,Z2311⟩,⟨Z3234,Z7627,Z3234,Z3234⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5591,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨Z1712,Z6416,Z1712,Z1712⟩,⟨(R u112 Z2480 112),(R (R Z7238 u74 74) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3658,(R Z7778 u105 105),Z3658,Z3658⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5758,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u54 Z1941 54),(R Z6638 u105 105),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2817,(R Z7421 u77 77),Z2817,Z2817⟩,Z4916⟩,⟨⟨(R u32 Z1221 32),Z5869,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6988 u89 89),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3032,Z7525,Z3032,Z3032⟩,Z5173⟩⟩,⟨⟨⟨Z300,Z5399,Z300,Z300⟩,⟨(R u32 Z1535 32),(R Z6298 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2351 48),Z7142,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7702 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z694,Z5647,Z694,Z694⟩,⟨(R u3 Z1772 3),(R Z6498 u89 89),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u113 Z2558 113),(R Z7256 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3830,(R Z7829 u105 105),Z3830,Z3830⟩⟩,⟨⟨(R u68 Z1025 68),Z5805,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1988,Z6702,Z1988,Z1988⟩,⟨(R u54 Z2852 54),(R Z7450 u77 77),(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z5059⟩,⟨⟨Z1309,Z6064,Z1309,Z1309⟩,⟨Z2159,(R Z7039 u74 74),Z2159,Z2159⟩,⟨Z3075,Z7544,Z3075,Z3075⟩,Z5217⟩⟩,⟨⟨⟨Z353,Z5473,Z353,Z353⟩,⟨(R u32 Z1580 32),(R Z6340 u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2404 48),(R (R Z7189 u74 74) u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3436,(R Z7721 u89 89),Z3436,Z3436⟩⟩,⟨⟨Z770,Z5692,Z770,Z770⟩,⟨Z1845,Z6546,Z1845,Z1845⟩,⟨Z2674,(R (R Z7275 u74 74) u105 105),Z2674,Z2674⟩,Z3880⟩,⟨⟨(R u54 Z1113 54),Z5827,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z2018,(R (R Z6906 u74 74) u89 89),Z2018,Z2018⟩,⟨Z2965,(R (R Z7470 u77 77) u105 105),Z2965,Z2965⟩,Z5097⟩,⟨⟨Z1360,Z6136,Z1360,Z1360⟩,⟨Z2223,(R Z7073 u77 77),Z2223,Z2223⟩,⟨Z3121,(R Z7580 u89 89),Z3121,Z3121⟩,Z5253⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5531,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1642 32),(R Z6374 u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2457 48),(R (R Z7208 u74 74) u105 105),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3564,(R Z7750 u105 105),Z3564,Z3564⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5730,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6592,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u54 Z2754 54),(R Z7402 u77 77),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z4782⟩,⟨⟨(R u85 Z1178 85),Z5851,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u48 Z2044 48),Z6953,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2994,(R Z7494 u105 105),Z2994,Z2994⟩,Z5137⟩,⟨⟨(R u32 Z1419 32),(R (R Z6176 u74 74) u77 77),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2269 112),Z7092,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u54 Z3163 54),(R Z7598 u105 105),(R u54 Z3163 54),(R u54 Z3163 54)⟩,Z5280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5290,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1431 32),(R (R Z6190 u74 74) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2280 112),Z7098,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u54 Z3176 54),(R Z7605 u105 105),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u75 (R u73 Z542 73) 75),Z5555,(R u75 (R u73 Z542 73) 75),(R u75 (R u73 Z542 73) 75)⟩,⟨(R u96 Z1648 96),Z6392,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2466 48),(R Z7214 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3595,Z7756,Z3595,Z3595⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5742,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6602 u105 105),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2787,(R Z7408 u77 77),Z2787,Z2787⟩,Z4850⟩,⟨⟨(R u85 Z1188 85),Z5857,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2061 112),Z6962,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2999,Z7500,Z2999,Z2999⟩,Z5143⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5371,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u85 Z1501 85),(R Z6218 u74 74),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2329,Z7129,Z2329,Z2329⟩,⟨Z3255,(R Z7689 u89 89),Z3255,Z3255⟩⟩,⟨⟨Z621,Z5618,Z621,Z621⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6426,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2485 112),(R (R Z7244 u74 74) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3710,Z7786,Z3710,Z3710⟩⟩,⟨⟨Z1002,Z5767,Z1002,Z1002⟩,⟨Z1957,(R Z6652 u105 105),Z1957,Z1957⟩,⟨Z2828,(R (R (R Z7437 u77 77) u89 89) u105 105),Z2828,Z2828⟩,Z4935⟩,⟨⟨(R u96 Z1238 96),(R Z5887 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2139,Z7001,Z2139,Z2139⟩,⟨(R Z3047 u115 115),Z7531,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z5183⟩⟩,⟨⟨⟨Z309,Z5412,Z309,Z309⟩,⟨(R u96 Z1557 96),(R Z6314 u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2364 48),Z7149,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3333,(R Z7708 u89 89),Z3333,Z3333⟩⟩,⟨⟨(R Z721 u77 77),Z5652,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6508 u89 89) u105 105),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2647,(R Z7262 u74 74),Z2647,Z2647⟩,Z3860⟩,⟨⟨Z1037,Z5811,Z1037,Z1037⟩,⟨Z1996,(R Z6884 u74 74),Z1996,Z1996⟩,⟨(R Z2890 u118 118),(R Z7455 u77 77),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z5064⟩,⟨⟨Z1317,Z6092,Z1317,Z1317⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z7045 u74 74),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3082,(R Z7550 u105 105),Z3082,Z3082⟩,Z5232⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5490,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1601 96),(R Z6348 u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z7195 u74 74) u77 77) u105 105),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3455,Z7737,Z3455,Z3455⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5702,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u68 Z1853 68),Z6560,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2679 u115 115),(R Z7281 u74 74),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3885⟩,⟨⟨(R u85 Z1126 85),Z5832,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2024,(R Z6914 u74 74),Z2024,Z2024⟩,⟨Z2978,(R Z7476 u77 77),Z2978,Z2978⟩,Z5115⟩,⟨⟨Z1373,Z6156,Z1373,Z1373⟩,⟨(R Z2236 u105 105),(R Z7079 u77 77),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3132,(R Z7586 u89 89),Z3132,Z3132⟩,Z5258⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5304,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1446 96),(R Z6195 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2300,Z7103,Z2300,Z2300⟩,⟨(R Z3210 u118 118),Z7610,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u75 (R u73 Z550 73) 75),Z5561,(R u75 (R u73 Z550 73) 75),(R u75 (R u73 Z550 73) 75)⟩,⟨(R u96 Z1652 96),(R Z6408 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),(R Z7219 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3617,Z7765,Z3617,Z3617⟩⟩,⟨⟨Z936,Z5746,Z936,Z936⟩,⟨Z1924,Z6618,Z1924,Z1924⟩,⟨Z2807,(R Z7413 u77 77),Z2807,Z2807⟩,Z4874⟩,⟨⟨Z1193,Z5862,Z1193,Z1193⟩,⟨(R u112 Z2070 112),Z6967,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3018,(R (R Z7515 u89 89) u105 105),Z3018,Z3018⟩,Z5147⟩⟩,⟨⟨⟨Z289,Z5386,Z289,Z289⟩,⟨(R u32 Z1521 32),(R Z6223 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2344 u77 77) u105 105),Z7134,(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3261,(R Z7694 u89 89),Z3261,Z3261⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5628,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1755,Z6440,Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R Z7248 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3759,(R Z7799 u105 105),Z3759,Z3759⟩⟩,⟨⟨Z1017,Z5785,Z1017,Z1017⟩,⟨(R Z1973 u118 118),Z6670,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2836 u115 115),(R (R Z7442 u77 77) u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z5026⟩,⟨⟨(R u96 Z1247 96),Z5942,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2145,Z7006,Z2145,Z2145⟩,⟨Z3052,Z7536,Z3052,Z3052⟩,Z5189⟩⟩,⟨⟨⟨Z336,Z5417,Z336,Z336⟩,⟨Z1572,(R (R Z6322 u77 77) u105 105),Z1572,Z1572⟩,⟨(R u112 Z2378 112),(R Z7155 u105 105),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3394,(R (R Z7712 u89 89) u105 105),Z3394,Z3394⟩⟩,⟨⟨Z739,Z5658,Z739,Z739⟩,⟨Z1818,(R Z6528 u89 89),Z1818,Z1818⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7266 u74 74),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3864⟩,⟨⟨(R u85 Z1083 85),Z5815,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z2007,Z6891,Z2007,Z2007⟩,⟨(R u113 Z2924 113),(R Z7460 u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z5068⟩,⟨⟨Z1348,(R Z6110 u77 77),Z1348,Z1348⟩,⟨(R Z2188 u74 74),(R Z7050 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3101,Z7555,Z3101,Z3101⟩,Z5239⟩⟩,⟨⟨⟨(R u68 Z392 68),Z5501,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u96 Z1606 96),(R Z6360 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2429 112),(R (R Z7200 u74 74) u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3465,(R Z7741 u105 105),Z3465,Z3465⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5707,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1858,Z6572,Z1858,Z1858⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z7289 u74 74),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,Z4761⟩,⟨⟨Z1148,Z5837,Z1148,Z1148⟩,⟨Z2028,(R Z6937 u77 77),Z2028,Z2028⟩,⟨Z2984,(R Z7486 u77 77),Z2984,Z2984⟩,Z5122⟩,⟨⟨(R Z1385 u11 11),Z6164,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2248 48),(R Z7084 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3152,(R Z7590 u105 105),Z3152,Z3152⟩,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z5308,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u96 Z1458 96),(R Z6202 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2307,(R Z7118 u89 89),Z2307,Z2307⟩,⟨Z3228,(R Z7615 u105 105),Z3228,Z3228⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5583,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1656 96),Z6412,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),(R Z7224 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3652,Z7773,Z3652,Z3652⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5751,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u54 Z1932 54),Z6628,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7417 u77 77),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z4904⟩,⟨⟨(R u32 Z1215 32),Z5866,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),(R Z6983 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7522,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z5163⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5391,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1532 32),(R Z6230 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2348,(R Z7138 u105 105),Z2348,Z2348⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7698 u89 89) u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z677,Z5636,Z677,Z677⟩,⟨(R (R Z1763 u66 66) u97 97),Z6448,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2552 113),(R Z7253 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3763,(R Z7819 u105 105),Z3763,Z3763⟩⟩,⟨⟨Z1022,Z5794,Z1022,Z1022⟩,⟨Z1977,Z6696,Z1977,Z1977⟩,⟨(R u54 Z2841 54),(R (R Z7446 u77 77) u105 105),(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z5056⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6058 u89 89),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2153,Z7015,Z2153,Z2153⟩,⟨Z3066,Z7540,Z3066,Z3066⟩,Z5197⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5455,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1576 32),(R Z6334 u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2389 112),Z7167,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3432,(R (R Z7717 u89 89) u105 105),Z3432,Z3432⟩⟩,⟨⟨Z748,Z5681,Z748,Z748⟩,⟨Z1839,Z6540,Z1839,Z1839⟩,⟨Z2671,(R Z7271 u74 74),Z2671,Z2671⟩,Z3877⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5824,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z2015,Z6897,Z2015,Z2015⟩,⟨Z2958,(R Z7465 u77 77),Z2958,Z2958⟩,Z5072⟩,⟨⟨(R (R Z1357 u74 74) u89 89),Z6130,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2203,(R Z7069 u77 77),Z2203,Z2203⟩,⟨Z3108,Z7566,Z3108,Z3108⟩,Z5244⟩⟩,⟨⟨⟨Z475,Z5507,Z475,Z475⟩,⟨(R u32 Z1631 32),Z6368,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2433 112),(R Z7205 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3515,Z7746,Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5723,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1871,Z6580,Z1871,Z1871⟩,⟨(R u54 Z2748 54),(R Z7398 u77 77),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z4779⟩,⟨⟨Z1173,Z5848,Z1173,Z1173⟩,⟨(R u48 Z2038 48),Z6950,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2990,Z7491,Z2990,Z2990⟩,Z5133⟩,⟨⟨(R u75 Z1406 75),(R (R Z6173 u74 74) u77 77),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2259 48),(R Z7088 u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3156,Z7595,Z3156,Z3156⟩,Z5266⟩⟩⟩,⟨⟨⟨⟨Z262,Z5348,Z262,Z262⟩,⟨Z1482,(R Z6209 u74 74),Z1482,Z1482⟩,⟨Z2312,(R Z7122 u89 89),Z2312,Z2312⟩,⟨Z3235,Z7628,Z3235,Z3235⟩⟩,⟨⟨(R Z591 u4 4),Z5597,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1723,Z6418,Z1723,Z1723⟩,⟨(R u112 Z2481 112),(R (R Z7239 u74 74) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3660,(R Z7779 u105 105),Z3660,Z3660⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5759,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u54 Z1943 54),(R Z6640 u105 105),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2821,(R Z7422 u77 77),Z2821,Z2821⟩,Z4926⟩,⟨⟨(R u96 Z1229 96),Z5870,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6992,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3035,Z7527,Z3035,Z3035⟩,Z5174⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5401,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u96 Z1546 96),(R Z6300 u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2352 48),Z7143,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7703 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z695,Z5648,Z695,Z695⟩,⟨(R u3 Z1774 3),(R Z6500 u89 89),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R Z2574 u118 118),(R Z7257 u74 74),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3831,(R Z7830 u105 105),Z3831,Z3831⟩⟩,⟨⟨(R u68 Z1027 68),Z5807,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1989,Z6704,Z1989,Z1989⟩,⟨(R u54 Z2853 54),(R Z7451 u77 77),(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z5060⟩,⟨⟨Z1311,Z6072,Z1311,Z1311⟩,⟨Z2162,(R Z7040 u74 74),Z2162,Z2162⟩,⟨Z3077,Z7545,Z3077,Z3077⟩,Z5222⟩⟩,⟨⟨⟨Z357,Z5476,Z357,Z357⟩,⟨(R u32 Z1581 32),(R Z6342 u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),(R (R (R Z7191 u74 74) u77 77) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3437,(R Z7729 u89 89),Z3437,Z3437⟩⟩,⟨⟨(R Z774 u77 77),Z5694,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1846,Z6548,Z1846,Z1846⟩,⟨(R Z2675 u115 115),(R (R Z7276 u74 74) u105 105),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3881⟩,⟨⟨(R u54 Z1114 54),Z5828,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2019,(R Z6908 u74 74),Z2019,Z2019⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R Z7471 u77 77) u105 105),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z5103⟩,⟨⟨Z1362,Z6140,Z1362,Z1362⟩,⟨(R u75 Z2224 75),(R Z7074 u77 77),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R Z7581 u89 89) u105 105),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,Z5254⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5537,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1643 96),(R Z6376 u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2458 48),(R Z7209 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3569,(R Z7751 u105 105),Z3569,Z3569⟩⟩,⟨⟨Z920,Z5731,Z920,Z920⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6594,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z7403 u77 77),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z4829⟩,⟨⟨Z1181,Z5852,Z1181,Z1181⟩,⟨(R u48 Z2047 48),Z6955,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2995,Z7495,Z2995,Z2995⟩,Z5139⟩,⟨⟨(R u32 Z1420 32),(R Z6178 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2273 112),Z7093,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3165,Z7601,Z3165,Z3165⟩,Z5281⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 Z184 68),Z5293,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u32 Z1432 32),(R (R Z6192 u74 74) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2285 112),Z7099,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3181,Z7606,Z3181,Z3181⟩⟩,⟨⟨(R u75 Z544 75),Z5557,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1649 96),Z6396,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2467 48),(R (R Z7216 u74 74) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3614,Z7757,Z3614,Z3614⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5743,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6604 u105 105),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2795,(R Z7409 u77 77),Z2795,Z2795⟩,Z4854⟩,⟨⟨(R u85 Z1189 85),Z5858,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u112 Z2064 112),Z6963,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3005,(R Z7512 u89 89),Z3005,Z3005⟩,Z5144⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5372,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u85 Z1507 85),(R Z6220 u74 74),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2335,(R Z7130 u105 105),Z2335,Z2335⟩,⟨Z3258,(R (R Z7690 u89 89) u105 105),Z3258,Z3258⟩⟩,⟨⟨Z622,Z5621,Z622,Z622⟩,⟨Z1749,Z6428,Z1749,Z1749⟩,⟨(R u112 Z2487 112),(R (R Z7245 u74 74) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3716,Z7791,Z3716,Z3716⟩⟩,⟨⟨(R Z1014 u4 4),Z5772,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1959,Z6660,Z1959,Z1959⟩,⟨Z2833,(R (R Z7438 u77 77) u89 89),Z2833,Z2833⟩,Z4979⟩,⟨⟨(R u96 Z1241 96),(R Z5895 u77 77),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2141,(R Z7002 u105 105),Z2141,Z2141⟩,⟨(R Z3049 u115 115),(R Z7532 u105 105),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z5184⟩⟩,⟨⟨⟨Z310,Z5413,Z310,Z310⟩,⟨(R u96 Z1558 96),(R Z6316 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2375 112),Z7151,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3335,(R Z7709 u89 89),Z3335,Z3335⟩⟩,⟨⟨(R Z723 u74 74),Z5653,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6512 u89 89),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2648,(R Z7263 u74 74),Z2648,Z2648⟩,Z3861⟩,⟨⟨(R u85 Z1070 85),Z5812,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2002,(R Z6886 u77 77),Z2002,Z2002⟩,⟨Z2891,(R Z7457 u77 77),Z2891,Z2891⟩,Z5065⟩,⟨⟨Z1326,Z6096,Z1326,Z1326⟩,⟨(R (R Z2185 u74 74) u105 105),(R (R Z7046 u74 74) u105 105),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3086,(R Z7551 u105 105),Z3086,Z3086⟩,Z5233⟩⟩,⟨⟨⟨(R u68 Z380 68),Z5494,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1602 96),Z6350,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2410 48),(R (R Z7196 u74 74) u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3456,Z7738,Z3456,Z3456⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5704,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u68 Z1854 68),Z6562,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2680,(R Z7282 u74 74),Z2680,Z2680⟩,Z3886⟩,⟨⟨(R u85 Z1127 85),Z5833,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2025,(R Z6916 u74 74),Z2025,Z2025⟩,⟨Z2979,(R Z7477 u77 77),Z2979,Z2979⟩,Z5116⟩,⟨⟨Z1375,Z6158,Z1375,Z1375⟩,⟨Z2242,(R Z7080 u77 77),Z2242,Z2242⟩,⟨Z3133,(R Z7587 u89 89),Z3133,Z3133⟩,Z5259⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z5305,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u96 Z1450 96),(R Z6196 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2303,Z7104,Z2303,Z2303⟩,⟨Z3211,Z7611,Z3211,Z3211⟩⟩,⟨⟨(R u75 (R u73 Z551 73) 75),Z5562,(R u75 (R u73 Z551 73) 75),(R u75 (R u73 Z551 73) 75)⟩,⟨(R u96 Z1653 96),Z6409,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),(R (R Z7220 u74 74) u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3618,Z7768,Z3618,Z3618⟩⟩,⟨⟨Z941,Z5748,Z941,Z941⟩,⟨(R u54 Z1927 54),Z6620,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z7414 u77 77),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4875⟩,⟨⟨Z1199,Z5863,Z1199,Z1199⟩,⟨(R u112 Z2071 112),Z6968,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7516 u89 89),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5152⟩⟩,⟨⟨⟨Z293,Z5387,Z293,Z293⟩,⟨(R u32 Z1522 32),(R Z6224 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2345 u77 77),Z7135,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3262,(R Z7695 u89 89),Z3262,Z3262⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5630,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6442,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7249 u74 74),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3760,(R Z7800 u105 105),Z3760,Z3760⟩⟩,⟨⟨(R u68 Z1018 68),Z5786,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R Z1974 u118 118),Z6672,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2838 u115 115),(R (R Z7443 u77 77) u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z5028⟩,⟨⟨Z1255,Z5951,Z1255,Z1255⟩,⟨Z2146,Z7007,Z2146,Z2146⟩,⟨Z3054,Z7537,Z3054,Z3054⟩,Z5190⟩⟩,⟨⟨⟨Z346,Z5436,Z346,Z346⟩,⟨(R u32 Z1573 32),(R (R Z6324 u77 77) u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2385 112),(R Z7156 u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3395,(R (R Z7714 u89 89) u105 105),Z3395,Z3395⟩⟩,⟨⟨Z740,Z5661,Z740,Z740⟩,⟨Z1821,(R Z6532 u89 89),Z1821,Z1821⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7268 u74 74),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3874⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5816,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z2009,Z6892,Z2009,Z2009⟩,⟨(R u113 Z2930 113),(R (R Z7461 u77 77) u105 105),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z5069⟩,⟨⟨(R (R Z1354 u74 74) u89 89),Z6120,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2189,(R Z7051 u74 74),Z2189,Z2189⟩,⟨Z3103,Z7561,Z3103,Z3103⟩,Z5240⟩⟩,⟨⟨⟨Z403,Z5503,Z403,Z403⟩,⟨(R u96 Z1607 96),Z6362,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2430 112),(R (R Z7201 u74 74) u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3510,Z7742,Z3510,Z3510⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5712,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u68 Z1859 68),(R Z6574 u105 105),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2724 113),(R Z7290 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4763⟩,⟨⟨Z1167,Z5844,Z1167,Z1167⟩,⟨Z2029,(R Z6938 u77 77),Z2029,Z2029⟩,⟨Z2985,(R Z7487 u77 77),Z2985,Z2985⟩,Z5123⟩,⟨⟨(R u75 Z1394 75),Z6165,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2249 48),Z7085,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3153,Z7591,Z3153,Z3153⟩,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5309,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1466,(R Z6204 u74 74),Z1466,Z1466⟩,⟨Z2308,(R Z7119 u89 89),Z2308,Z2308⟩,⟨Z3229,(R Z7617 u105 105),Z3229,Z3229⟩⟩,⟨⟨Z565,Z5584,Z565,Z565⟩,⟨(R u96 Z1657 96),Z6413,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2478 112),(R Z7225 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3654,Z7775,Z3654,Z3654⟩⟩,⟨⟨Z967,Z5752,Z967,Z967⟩,⟨(R u54 Z1934 54),(R Z6630 u105 105),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2815,(R Z7419 u77 77),Z2815,Z2815⟩,Z4910⟩,⟨⟨(R u32 Z1218 32),Z5867,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2084,(R (R Z6985 u89 89) u105 105),Z2084,Z2084⟩,⟨Z3028,Z7523,Z3028,Z3028⟩,Z5164⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5393,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1533 32),(R Z6294 u77 77),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2349 48),Z7139,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7699 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z678,Z5644,Z678,Z678⟩,⟨Z1765,(R Z6494 u89 89),Z1765,Z1765⟩,⟨(R u113 Z2556 113),(R Z7254 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3764,(R Z7820 u105 105),Z3764,Z3764⟩⟩,⟨⟨(R u68 Z1023 68),Z5798,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1978,Z6698,Z1978,Z1978⟩,⟨(R u54 Z2843 54),(R Z7447 u77 77),(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z5057⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6060 u89 89),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2154,Z7024,Z2154,Z2154⟩,⟨Z3073,Z7542,Z3073,Z3073⟩,Z5203⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5459,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1578 32),(R Z6336 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2402 48),Z7171,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3433,(R Z7719 u89 89),Z3433,Z3433⟩⟩,⟨⟨(R Z749 u11 11),Z5684,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R Z1843 u4 4),(R Z6542 u105 105),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2672,(R (R Z7272 u74 74) u105 105),Z2672,Z2672⟩,Z3878⟩,⟨⟨Z1095,Z5825,Z1095,Z1095⟩,⟨Z2016,(R Z6903 u74 74),Z2016,Z2016⟩,⟨Z2959,(R Z7466 u77 77),Z2959,Z2959⟩,Z5081⟩,⟨⟨(R (R Z1358 u74 74) u89 89),Z6131,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2206,(R (R Z7071 u77 77) u89 89),Z2206,Z2206⟩,⟨Z3109,(R Z7578 u89 89),Z3109,Z3109⟩,Z5245⟩⟩,⟨⟨⟨Z478,Z5508,Z478,Z478⟩,⟨(R u32 Z1636 32),Z6370,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2435 112),(R Z7206 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3531,Z7747,Z3531,Z3531⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5724,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1873,Z6588,Z1873,Z1873⟩,⟨(R u54 Z2749 54),(R (R Z7400 u77 77) u89 89),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z4780⟩,⟨⟨(R u85 Z1175 85),Z5849,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2039 48),Z6951,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2991,Z7492,Z2991,Z2991⟩,Z5134⟩,⟨⟨(R Z1408 u89 89),(R (R Z6174 u74 74) u77 77),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2260 48),Z7089,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3157,Z7596,Z3157,Z3157⟩,Z5267⟩⟩⟩,⟨⟨⟨⟨Z263,Z5362,Z263,Z263⟩,⟨Z1485,(R Z6210 u74 74),Z1485,Z1485⟩,⟨Z2313,(R Z7124 u89 89),Z2313,Z2313⟩,⟨Z3236,Z7629,Z3236,Z3236⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z5603,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6420,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2482 112),(R (R Z7240 u74 74) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3684,(R Z7780 u105 105),Z3684,Z3684⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5760,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1951,(R Z6642 u105 105),Z1951,Z1951⟩,⟨Z2822,(R (R Z7434 u77 77) u89 89),Z2822,Z2822⟩,Z4932⟩,⟨⟨(R u96 Z1232 96),Z5871,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6993,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3037,Z7528,Z3037,Z3037⟩,Z5175⟩⟩,⟨⟨⟨(R u3 Z306 3),Z5408,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R u96 Z1547 96),(R (R Z6306 u77 77) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2359 48),Z7144,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7704 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z697,Z5649,Z697,Z697⟩,⟨(R u3 Z1783 3),(R Z6502 u89 89),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2628,(R (R Z7258 u74 74) u105 105),Z2628,Z2628⟩,Z3832⟩,⟨⟨(R u68 Z1029 68),Z5808,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1990,Z6708,Z1990,Z1990⟩,⟨Z2865,(R Z7452 u77 77),Z2865,Z2865⟩,Z5061⟩,⟨⟨Z1312,Z6080,Z1312,Z1312⟩,⟨Z2176,(R (R Z7042 u74 74) u89 89),Z2176,Z2176⟩,⟨Z3078,(R Z7546 u105 105),Z3078,Z3078⟩,Z5224⟩⟩,⟨⟨⟨(R Z375 u4 4),Z5478,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u32 Z1582 32),(R Z6344 u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2406 48),(R (R Z7192 u74 74) u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3439,Z7733,Z3439,Z3439⟩⟩,⟨⟨Z777,Z5699,Z777,Z777⟩,⟨Z1847,Z6554,Z1847,Z1847⟩,⟨(R Z2676 u115 115),(R (R Z7277 u74 74) u105 105),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3882⟩,⟨⟨(R Z1116 u21 21),Z5829,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2020,(R (R Z6910 u74 74) u105 105),Z2020,Z2020⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z7472 u77 77) u105 105),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z5104⟩,⟨⟨Z1364,(R Z6142 u105 105),Z1364,Z1364⟩,⟨Z2232,(R (R Z7075 u77 77) u105 105),Z2232,Z2232⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7582 u89 89),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,Z5255⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5540,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1645 96),Z6380,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2461 48),(R Z7211 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3572,(R Z7752 u105 105),Z3572,Z3572⟩⟩,⟨⟨Z922,Z5733,Z922,Z922⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6596,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R Z7404 u77 77) u105 105),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z4831⟩,⟨⟨(R u85 Z1185 85),Z5853,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2048 48),Z6956,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2996,Z7497,Z2996,Z2996⟩,Z5140⟩,⟨⟨(R u32 Z1425 32),(R Z6180 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2274 112),Z7094,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u54 Z3166 54),Z7602,(R u54 Z3166 54),(R u54 Z3166 54)⟩,Z5283⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32098 ok32098)
