import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s15724 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 1342291980) (lf 2113540) (lf 2113540)) (node (lf 1613893) (lf 8707755023276515573828) (lf 1613893) (lf 1613893)) (lf 139654621610166) (lf 7822257242551085383708)) (node (node (lf 13745439023113) (lf 129749619998734) (lf 13745439023113) (lf 13745439023113)) (lf 1071978771065200838) (lf 3547567) (lf 8855220876281263800364)) (node (node (lf 126456052433063) (lf 108856349179924) (lf 126456052433063) (lf 126456052433063)) (lf 6241820701) (lf 3293511) (lf 91270269943820)) (node (node (lf 3825655833) (lf 1126029657402867738) (lf 3825655833) (lf 3825655833)) (lf 62129722466349) (lf 6862900443329807499280) (lf 882795697723179044))) (node (node (node (lf 9740205152083657170948) (lf 91262015455244) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 126458200129735) (lf 9224434995226674561094) (lf 126458200129735) (lf 126458200129735)) (lf 8255135803) (lf 8043735265026314502172)) (node (node (lf 51129237069845) (lf 91262820859918) (lf 51129237069845) (lf 51129237069845)) (lf 1753300) (lf 3375385) (lf 9371864822732938641460)) (node (node (lf 1532077) (lf 130849266286612) (lf 1532077) (lf 1532077)) (lf 6375989279) (lf 3375457) (lf 88520752545806)) (node (node (lf 67624193450011) (lf 891802893152731172) (lf 67624193450011) (lf 67624193450011)) (lf 1135039063399170220) (lf 9298077826646756917264) (lf 141303082745906))) (node (node (node (lf 25840603766799) (lf 4966465548) (lf 25840603766799) (lf 25840603766799)) (lf 50033081294923) (lf 16980599021) (lf 6862999530218191224862)) (node (node (lf 86441664369572614550798350) (lf 107759119400974) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1761479) (lf 3162407) (lf 9372026955618059157562)) (node (node (lf 34637770711055) (lf 90163309215770) (lf 34637770711055) (lf 34637770711055)) (lf 1826977) (lf 3457393) (lf 107762944606228)) (node (node (lf 16980091061) (lf 8707745999584586399782) (lf 16980091061) (lf 16980091061)) (lf 140203773255855) (lf 6346391615862070296604) (lf 141303082745930))) (node (node (node (lf 15944596496389) (lf 130849266286604) (lf 15944596496389) (lf 15944596496389)) (lf 120960239378628) (lf 2105593) (lf 8043708244528061857822)) (node (node (lf 10773132750418941878276) (lf 3355656212) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 14564270233) (lf 3506491) (lf 9372081028500401651824)) (node (node (lf 16174686353) (lf 6979731482) (lf 16174686353) (lf 16174686353)) (lf 1892519) (lf 3416479) (lf 1125988427595989014)) (node (node (lf 516145) (lf 891820483057057842) (lf 516145) (lf 516145)) (lf 16711852213) (lf 8043537106642709839900) (lf 882780298318823432)))) (node (node (node (node (lf 4630585349) (lf 4966170636) (lf 4630585349) (lf 4630585349)) (node (lf 1459212463857246212) (lf 1062957271447322692) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 1693423836756377656) (lf 9150422815860589019164)) (node (node (lf 828750302635278472) (lf 891795194289242126) (lf 828750302635278472) (lf 828750302635278472)) (lf 5436448785) (lf 3244301) (lf 7600977387255553949740)) (node (node (lf 57727112241161) (lf 107757106135060) (lf 57727112241161) (lf 57727112241161)) (lf 14832853205) (lf 3244363) (lf 107762944606220)) (node (node (lf 3825541145) (lf 747687703063347236) (lf 3825541145) (lf 3825541145)) (lf 1639378441399271468) (lf 9371657637358869921808) (lf 882796790993436705))) (node (node (node (lf 110512261243017) (lf 882795691481792524) (lf 110512261243017) (lf 110512261243017)) (node (lf 57729796874311) (lf 137447141605450) (lf 57729796874311) (lf 57729796874311)) (lf 1144052860663447770) (lf 9298140883638609985564)) (node (node (lf 85837127663781805736280076) (lf 1062940778772611086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1531274456747122708) (lf 3522841) (lf 9371864823832450269238)) (node (node (lf 33538124849165) (lf 137447141605396) (lf 33538124849165) (lf 33538124849165)) (lf 17114587355) (lf 3490145) (lf 107762944606222)) (node (node (lf 137451705696443) (lf 90166933405732) (lf 137451705696443) (lf 137451705696443)) (lf 1648386740367253582) (lf 9372026932528314974224) (lf 141300398358596))) (node (node (node (lf 1216014782356914191) (lf 891820483057057804) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 181425459019851) (lf 14093889002893577273406) (lf 7379535385880762466334)) (node (node (lf 999903581619609750) (lf 108858631045134) (lf 999903581619609750) (lf 999903581619609750)) (lf 5973401673) (lf 3326247) (lf 9298086866831360507980)) (node (node (lf 12819226791) (lf 90166933094426) (lf 12819226791) (lf 12819226791)) (lf 1777873) (lf 3252619) (lf 141303082745876)) (node (node (lf 8523341883) (lf 8707755006783841157158) (lf 8523341883) (lf 8523341883)) (lf 9372022478413690945710) (lf 6862900449926877265948) (lf 141303082745960))) (node (node (node (lf 10182981059645553156100) (lf 137447141605388) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 1062970472298815684) (lf 3195139) (lf 8043744273325080887326)) (node (node (lf 99517413531813) (lf 6979534868) (lf 99517413531813) (lf 99517413531813)) (lf 67626206978075) (lf 3440961) (lf 141296371073032)) (node (node (lf 29140480991253) (lf 107759119400986) (lf 29140480991253) (lf 29140480991253)) (lf 62129453998121) (lf 3539325) (lf 141300398063642)) (node (node (lf 96718788214909369626001440) (lf 1126007667169984562) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16913170612) (lf 6862972507520915324956) (lf 882780298318872584)))) (node (node (node (node (lf 2483200005) (lf 3355607052) (lf 2483200005) (lf 2483200005)) (node (lf 14228750533) (lf 9224434994127162933316) (lf 14228750533) (lf 14228750533)) (lf 2056315) (lf 7600977378459460927516)) (node (node (lf 32437673631771) (lf 108856348983310) (lf 32437673631771) (lf 32437673631771)) (lf 14027448521) (lf 3293455) (lf 9372026947921477763116)) (node (node (lf 101716168335525) (lf 1126007667169984532) (lf 101716168335525) (lf 101716168335525)) (lf 14832804045) (lf 3490125) (lf 129749620105228)) (node (node (lf 12416639145) (lf 90166933209124) (lf 12416639145) (lf 12416639145)) (lf 139104127639725) (lf 8855220860888101011472) (lf 1157555957258895398))) (node (node (node (lf 109962438312073) (lf 91262820859916) (lf 109962438312073) (lf 109962438312073)) (node (lf 119310502125765) (lf 1071986461069115496) (lf 119310502125765) (lf 119310502125765)) (lf 1144052309766652090) (lf 6862963501421172195358)) (node (node (lf 120958896832669) (lf 108856349179918) (lf 120958896832669) (lf 120958896832669)) (lf 1810645) (lf 3391773) (lf 8043699252721969889338)) (node (node (lf 90673421238059478307602444) (lf 738672807227195414) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 761945) (lf 3178861) (lf 10805379086)) (node (node (lf 8389107771) (lf 882796790993535014) (lf 8389107771) (lf 8389107771)) (lf 140203907735783) (lf 8043483061248158040088) (lf 1126007669787672644))) (node (node (node (lf 26939175854089) (lf 1071964470836232204) (lf 26939175854089) (lf 26939175854089)) (lf 42336231399437) (lf 9445881521099197104318) (lf 7896044219945569435678)) (node (node (lf 270365) (lf 137447141359630) (lf 270365) (lf 270365)) (lf 5973385241) (lf 3457325) (lf 8855419053356566134862)) (node (node (lf 3288702993) (lf 91262820859930) (lf 3288702993) (lf 3288702993)) (lf 1712289) (lf 3449251) (lf 88520752775190)) (node (node (lf 8523341871) (lf 1062940778772906022) (lf 8523341871) (lf 8523341871)) (lf 111225898279994892218925104) (lf 7822131141761518780444) (lf 1157562559026380908))) (node (node (node (lf 47832447000599) (lf 82464848642062) (lf 47832447000599) (lf 47832447000599)) (lf 52232104534031) (lf 3293443) (lf 9371927861033094037534)) (node (node (lf 1324087980348211239) (lf 891802890870751252) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 16846135515) (lf 3547567) (lf 10804641804)) (node (node (lf 103366442524836) (lf 108858631045146) (lf 103366442524836) (lf 103366442524836)) (lf 16846266603) (lf 3506559) (lf 10805379098)) (node (node (lf 1548449) (lf 1126008766681628722) (lf 1548449) (lf 1548449)) (lf 17114800311) (lf 8043591149838238384156) (lf 7305649318299359805448)))) (node (node (node (node (lf 13745036271621) (lf 6979485708) (lf 13745036271621) (lf 13745036271621)) (node (lf 179226167279687) (lf 1071965570347909190) (lf 179226167279687) (lf 179226167279687)) (lf 68727731871803) (lf 9298077833243826683932)) (node (node (lf 1270046982769180699) (lf 891802890870751246) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 14027399313) (lf 3490065) (lf 8043708253324154880046)) (node (node (lf 828759099802173576) (lf 1071965570347876372) (lf 828759099802173576) (lf 828759099802173576)) (lf 8523604059) (lf 3359063) (lf 141303216979980)) (node (node (lf 16711622809) (lf 882795693897973796) (lf 16711622809) (lf 16711622809)) (lf 139104127393965) (lf 7600896307069098344464) (lf 141300532297778))) (node (node (node (lf 42334217707533) (lf 91266444738572) (lf 42334217707533) (lf 42334217707533)) (lf 972891882211819716) (lf 14020102025499227553852) (lf 7600842271570151194654)) (node (node (lf 52228882915351) (lf 130849266089998) (lf 52228882915351) (lf 52228882915351)) (lf 52232641372183) (lf 3490079) (lf 8855419042361449857082)) (node (node (lf 15906218149) (lf 891795194558070806) (lf 15906218149) (lf 15906218149)) (lf 729121) (lf 3285391) (lf 141304022384654)) (node (node (lf 8389107757) (lf 1071947978161668134) (lf 8389107757) (lf 8389107757)) (lf 140203773485263) (lf 8043618169236979400728) (lf 1126008769299300422))) (node (node (node (lf 82209907429036952849072136) (lf 1062958370958917644) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 100344827939109294114947084) (lf 1056889) (lf 9297996769550045495326)) (node (node (lf 1319069) (lf 1126029657402867726) (lf 1319069) (lf 1319069)) (lf 14564384981) (lf 3195187) (lf 9372026969911710318676)) (node (node (lf 11879702701) (lf 1125991174495322138) (lf 11879702701) (lf 11879702701)) (lf 1958119) (lf 3187075) (lf 88520753217558)) (node (node (lf 12819292319) (lf 1071947978162110502) (lf 12819292319) (lf 12819292319)) (lf 1153054011597390000) (lf 9150296715071022415900) (lf 882780298318807048))) (node (node (node (lf 117658348617879) (lf 107756703088654) (lf 117658348617879) (lf 117658348617879)) (lf 1071978771065200838) (lf 3416479) (lf 8043618178033072422952)) (node (node (lf 100617059377319) (lf 891803990382395412) (lf 100617059377319) (lf 100617059377319)) (lf 6241869901) (lf 3342661) (lf 88520752545804)) (node (node (lf 12819292327) (lf 129749620441114) (lf 12819292327) (lf 12819292327)) (lf 2056427) (lf 7526974222785304559632) (lf 141303216979994)) (node (node (lf 1450145) (lf 129749620686898) (lf 1450145) (lf 1450145)) (lf 17114652855) (lf 9371765730346996776988) (lf 1071931485487251464))))) (node (node (node (node (node (lf 872488965) (lf 3355557900) (lf 872488965) (lf 872488965)) (node (lf 46734143692805) (lf 8781541999571487998020) (lf 46734143692805) (lf 46734143692805)) (lf 139654621479094) (lf 7896044218846057807900)) (node (node (lf 84628054252200188107210772) (lf 137447140917262) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 130856783569094) (lf 3178761) (lf 9297942734051098345516)) (node (node (lf 1384489) (lf 4966465556) (lf 1384489) (lf 1384489)) (lf 8389369933) (lf 3342663) (lf 10804936716)) (node (node (lf 8120639543) (lf 1126030756914511898) (lf 8120639543) (lf 8120639543)) (lf 68726792233005) (lf 7526983229984559317008) (lf 882795695575695396))) (node (node (node (lf 92919001391241) (lf 107756703137804) (lf 92919001391241) (lf 92919001391241)) (node (lf 126458200178887) (lf 9224444002425929318470) (lf 126458200178887) (lf 126458200178887)) (lf 140204713140459) (lf 8043744272225569259548)) (node (node (lf 33537051025421) (lf 882796790993436686) (lf 33537051025421) (lf 33537051025421)) (lf 1786068) (lf 3408153) (lf 9372026952319524274228)) (node (node (lf 1532079) (lf 137447141359636) (lf 1532079) (lf 1532079)) (lf 8523603999) (lf 3408225) (lf 10804740110)) (node (node (lf 67623924949019) (lf 8707755005684329529380) (lf 67623924949019) (lf 67623924949019)) (lf 1957999) (lf 9371864802941729341456) (lf 141303216980018))) (node (node (node (lf 43432789811215) (lf 6979731468) (lf 43432789811215) (lf 43432789811215)) (lf 1486237360290627659) (lf 9445872513899808129212) (lf 8043591150937750011934)) (node (node (lf 86441664369572614550765582) (lf 1062957271447273486) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 14430036119) (lf 3211559) (lf 9371864833728054919240)) (node (node (lf 61027123585063) (lf 882795691481792538) (lf 61027123585063) (lf 61027123585063)) (lf 1810641) (lf 3482023) (lf 10805133332)) (node (node (lf 4228341815) (lf 8781532975879558823974) (lf 4228341815) (lf 4228341815)) (lf 9372026984762366017710) (lf 6420178592157042720796) (lf 141303216980042))) (node (node (node (lf 29139004497941) (lf 137447141359628) (lf 29139004497941) (lf 29139004497941)) (lf 129756332400836) (lf 2105585) (lf 8855364983772758523934)) (node (node (lf 1315075283132653572) (lf 107756703137812) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 16711884953) (lf 3350935) (lf 10805583884)) (node (node (lf 3691421747) (lf 129749620244506) (lf 3691421747) (lf 3691421747)) (lf 15503777959) (lf 3441021) (lf 10804936730)) (node (node (lf 499769) (lf 107757106135090) (lf 499769) (lf 499769)) (lf 16980287669) (lf 6862963500321660567580) (lf 891787497707782152)))) (node (node (node (node (lf 1409392645) (lf 129749619949580) (lf 1409392645) (lf 1409392645)) (node (lf 117111747322053) (lf 1071964470836281412) (lf 117111747322053) (lf 117111747322053)) (lf 13872528070709319761976) (lf 9297996768450533867548)) (node (node (lf 972878685320454294) (lf 82468338319374) (lf 972878685320454294) (lf 972878685320454294)) (lf 5436416017) (lf 3293453) (lf 9371864818334892130348)) (node (node (lf 57727112224777) (lf 107759119400980) (lf 57727112224777) (lf 57727112224777)) (lf 14832853197) (lf 3293515) (lf 107760797122572)) (node (node (lf 8120639529) (lf 882795691481907236) (lf 8120639529) (lf 8120639529)) (lf 132507057873101) (lf 7527055287578597376016) (lf 882796795087323174))) (node (node (node (lf 92369178460297) (lf 891802890870751244) (lf 92369178460297) (lf 92369178460297)) (node (lf 57730333745223) (lf 1071986461069115466) (lf 57730333745223) (lf 57730333745223)) (lf 1144052860663447738) (lf 9371927859933582409756)) (node (node (lf 85837127663781805736230924) (lf 1071947978161569806) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12544200349672429617172) (lf 3244315) (lf 9372026953419035902006)) (node (node (lf 59926403915789) (lf 738672804676976662) (lf 59926403915789) (lf 59926403915789)) (lf 14967070879) (lf 3514795) (lf 141300532297742)) (node (node (lf 4094124085) (lf 1071946878650236964) (lf 4094124085) (lf 4094124085)) (lf 1648386740367253550) (lf 5829873772398985314328) (lf 1062957275004371012))) (node (node (node (lf 1216014783430770703) (lf 107757106135052) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 1679437) (lf 115457138711704186097745982) (lf 7527109338470707314718)) (node (node (lf 122058542678175) (lf 1126008766681628686) (lf 122058542678175) (lf 122058542678175)) (lf 8120901719) (lf 3424553) (lf 9372026965513663807564)) (node (node (lf 16040452263) (lf 1062939679260966938) (lf 16040452263) (lf 16040452263)) (lf 2105561) (lf 3375481) (lf 141303216979988)) (node (node (lf 4228309023) (lf 8781541983078813581350) (lf 4228309023) (lf 4228309023)) (lf 62129856946281) (lf 7379409283991684235292) (lf 137449758998632))) (node (node (node (lf 1237015) (lf 1071986461069115404) (lf 1237015) (lf 1237015)) (lf 1695823) (lf 3219847) (lf 8855419026968287068190)) (node (node (lf 11544101029) (lf 130849265893396) (lf 11544101029) (lf 11544101029)) (lf 52232909840411) (lf 3473729) (lf 88519813005320)) (node (node (lf 11363464596172608667668) (lf 1071964470836232218) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 66527500509225) (lf 3359103) (lf 108862456250394)) (node (node (lf 1564857) (lf 108856617779250) (lf 1564857) (lf 1564857)) (lf 138555109834932) (lf 7600842270470639566876) (lf 891787497707831304)))) (node (node (node (node (lf 4630683653) (lf 107756703088652) (lf 4630683653) (lf 4630683653)) (node (lf 1630279) (lf 9224444001326417690692) (lf 1630279) (lf 1630279)) (lf 8523849851) (lf 7896125283639350624284)) (node (node (lf 50029859676187) (lf 137447140966414) (lf 50029859676187) (lf 50029859676187)) (lf 16174948559) (lf 3375377) (lf 9372080991117006307372)) (node (node (lf 92919941079177) (lf 108856617779220) (lf 92919941079177) (lf 92919941079177)) (lf 14832803997) (lf 3391829) (lf 129751030005772)) (node (node (lf 12416639129) (lf 1062939679261081636) (lf 12416639129) (lf 12416639129)) (lf 139104396091597) (lf 9371729694952907980816) (lf 1125991177113255974))) (node (node (node (lf 900812294652559497) (lf 882796790993436684) (lf 900812294652559497) (lf 900812294652559497)) (lf 119310502125705) (lf 2072701) (lf 7527046288075924013086)) (node (node (lf 1302559) (lf 4966465550) (lf 1302559) (lf 1302559)) (lf 1745093) (lf 3490077) (lf 8043708259921224646714)) (node (node (lf 11879686309) (lf 7231871356900223533078) (lf 11879686309) (lf 11879686309)) (lf 761937) (lf 3309933) (lf 129753177489422)) (node (node (lf 4094074909) (lf 891803990382493734) (lf 4094074909) (lf 4094074909)) (lf 132507192058063) (lf 6862900447727854010392) (lf 1157562556342026308))) (node (node (node (lf 44533509398537) (lf 1126007667169984524) (lf 44533509398537) (lf 44533509398537)) (lf 59929625469003) (lf 2105473) (lf 8043618172535514284062)) (node (node (lf 270361) (lf 129749620686862) (lf 270361) (lf 270361)) (lf 8120901705) (lf 3506477) (lf 9298140911126400680014)) (node (node (lf 3288670225) (lf 882796790993436698) (lf 3288670225) (lf 3288670225)) (lf 9445732885817342951584) (lf 3473785) (lf 882794047717539862)) (node (node (lf 8523341855) (lf 1071947978161864742) (lf 8523341855) (lf 8523341855)) (lf 1153054011731837104) (lf 7895918118056491204636) (lf 1126030759531855982))) (node (node (node (lf 47832447049751) (lf 90162369560590) (lf 47832447049751) (lf 47832447049751)) (lf 61028197556239) (lf 3318163) (lf 9298239963929923944478)) (node (node (lf 161631296618535) (lf 1071946878649925652) (lf 161631296618535) (lf 161631296618535)) (lf 16846151899) (lf 3178821) (lf 17247092748)) (node (node (lf 1499191) (lf 1071965570347876378) (lf 1499191) (lf 1499191)) (lf 1941739) (lf 3539327) (lf 17247830042)) (node (node (lf 2105533) (lf 6979928114) (lf 2105533) (lf 2105533)) (lf 16711999671) (lf 6863008536317934354460) (lf 891787497708077064)))) (node (node (node (node (lf 22541666230281) (lf 129749619998732) (lf 22541666230281) (lf 22541666230281)) (node (lf 179226167328839) (lf 1126008766681661510) (lf 179226167328839) (lf 179226167328839)) (lf 8523833435) (lf 9371864809538799108124)) (node (node (lf 1270064574955225115) (lf 90164919828494) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 16174948497) (lf 3522833) (lf 9298239972726016966702)) (node (node (lf 828759099802157192) (lf 1126008766681628692) (lf 828759099802157192) (lf 828759099802157192)) (lf 6376087583) (lf 3424599) (lf 137449758998540)) (node (node (lf 1531963) (lf 8781532974780047196196) (lf 1531963) (lf 1531963)) (lf 1135039063399416012) (lf 8043618164838932889616) (lf 17247584306))) (node (node (node (lf 42334217805837) (lf 1071947978161569804) (lf 42334217805837) (lf 42334217805837)) (lf 7969930299079227113608) (lf 14020102025499227422780) (lf 8043564129339985739806)) (node (node (lf 34636696870927) (lf 137447141163022) (lf 34636696870927) (lf 34636696870927)) (lf 1540282755513507862) (lf 3178789) (lf 9150566947541339553850)) (node (node (lf 1062952877965025444) (lf 891795196571336726) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 106390194915959185433296928) (lf 3309935) (lf 88520752545812)) (node (node (lf 8389107741) (lf 7305793449980110340134) (lf 8389107741) (lf 8389107741)) (lf 140203773485231) (lf 9371864807339775852568) (lf 1157562556476244038))) (node (node (node (lf 82209907429036952849055752) (lf 1071965570347876364) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 100344827939109294114897932) (lf 1056881) (lf 9371783745845017919518)) (node (node (lf 1319065) (lf 891795194289242132) (lf 1319065) (lf 1319065)) (lf 14564384969) (lf 3391797) (lf 9372026971011221946454)) (node (node (lf 11879702697) (lf 107756703334426) (lf 11879702697) (lf 11879702697)) (lf 16040911047) (lf 3219847) (lf 141297311350806)) (node (node (lf 17114325167) (lf 1125991174495862822) (lf 17114325167) (lf 17114325167)) (lf 1007667) (lf 9297870667660967264284) (lf 74768132980744))) (node (node (node (lf 963870386419859607) (lf 108856348934158) (lf 963870386419859607) (lf 963870386419859607)) (lf 122059751022790) (lf 3449251) (lf 9371846801737359360040)) (node (node (lf 127005338443943) (lf 91264431472660) (lf 127005338443943) (lf 127005338443943)) (lf 8389369947) (lf 3162439) (lf 141297310679052)) (node (node (lf 12282290327) (lf 137447141359642) (lf 12282290327) (lf 12282290327)) (lf 1941613) (lf 7600761199080276983824) (lf 137449758998554)) (node (node (lf 2105521) (lf 130849266532402) (lf 2105521) (lf 2105521)) (lf 17114521783) (lf 7379535384781250838556) (lf 891787497976676360))))) (node (node (node (node (node (lf 1409359877) (lf 107756703039500) (lf 1409359877) (lf 1409359877)) (node (lf 1459208065542299652) (lf 9224263857341322543172) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 136354878636214) (lf 8043618171436002656284)) (node (node (lf 84628054252200188107210760) (lf 82466727706638) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 5436465169) (lf 3211529) (lf 9371765739143089799212)) (node (node (lf 22542605918217) (lf 6979731476) (lf 22542605918217) (lf 22542605918217)) (lf 6241755165) (lf 3162443) (lf 17247387660)) (node (node (lf 3825639449) (lf 7231871364596804927524) (lf 3825639449) (lf 3825639449)) (lf 1639378441600868428) (lf 8043492064049366286352) (lf 141298250874916))) (node (node (node (lf 110511187435657) (lf 4966268940) (lf 110511187435657) (lf 110511187435657)) (node (lf 1646665) (lf 129749620686922) (lf 1646665) (lf 1646665)) (lf 139105067032763) (lf 8855419025868775440412)) (node (node (lf 51129237069837) (lf 891803990382395406) (lf 51129237069837) (lf 51129237069837)) (lf 1786070) (lf 3424537) (lf 8043618185729653817398)) (node (node (lf 128655344124076) (lf 129749620686868) (lf 128655344124076) (lf 128655344124076)) (lf 14967070935) (lf 3440993) (lf 90170758299662)) (node (node (lf 11585104751533025091610) (lf 8781541981979301953572) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 69826572574799) (lf 8043708236831480463376) (lf 891820489163980868))) (node (node (node (lf 43433863553039) (lf 129749620244492) (lf 43433863553039) (lf 43433863553039)) (lf 181424653697099) (lf 2089087) (lf 6863008537417445982238)) (node (node (lf 104464343359638) (lf 1071964470836232206) (lf 104464343359638) (lf 104464343359638)) (lf 1761431) (lf 3227943) (lf 9372026963314640552008)) (node (node (lf 61026049777679) (lf 891802890870751258) (lf 61026049777679) (lf 61026049777679)) (lf 2105565) (lf 3506545) (lf 17247830036)) (node (node (lf 4228341807) (lf 9224254833649393369126) (lf 4228341807) (lf 4228341807)) (lf 9372026984762365821102) (lf 6641539521041959993372) (lf 137449758998602))) (node (node (node (lf 46731190542357) (lf 129749620686860) (lf 46731190542357) (lf 46731190542357)) (lf 129757137731789) (lf 3162371) (lf 9371873817837565493278)) (node (node (lf 1315079681179164676) (lf 108856348983316) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 1794139) (lf 3375425) (lf 10805583892)) (node (node (lf 1378133375436881971) (lf 130849266090010) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 66528037642313) (lf 3473789) (lf 17247387674)) (node (node (lf 499761) (lf 1062957271447273522) (lf 499761) (lf 499761)) (lf 16913465556) (lf 8043555121041219354652) (lf 74773770125320)))) (node (node (node (node (lf 2483134469) (lf 90162369560588) (lf 2483134469) (lf 2483134469)) (node (lf 13691846853) (lf 1126007667170033732) (lf 13691846853) (lf 13691846853)) (lf 13872528070709319761976) (lf 9371783744745506291740)) (node (node (lf 7969822190145161576584) (lf 90162369609742) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 7583965201) (lf 3211535) (lf 8043708252224643252268)) (node (node (lf 89464347826477860678565896) (lf 1062957271447273492) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 16980353243) (lf 3342667) (lf 17247584268)) (node (node (lf 8120639513) (lf 891802890870865956) (lf 8120639513) (lf 8120639513)) (lf 132507057873069) (lf 7600842263873569800208) (lf 141298384846886))) (node (node (node (lf 109961364504713) (lf 90164919828492) (lf 109961364504713) (lf 109961364504713)) (node (lf 57729259986953) (lf 1126029657402867786) (lf 57729259986953) (lf 57729259986953)) (lf 1144052860663316666) (lf 9372026939125384740892)) (node (node (lf 14765260957) (lf 1125991174495322126) (lf 14765260957) (lf 14765260957)) (lf 14564368581) (lf 3277083) (lf 9372062982216054931510)) (node (node (lf 59927477723149) (lf 1071939182068449302) (lf 59927477723149) (lf 59927477723149)) (lf 778333) (lf 3539297) (lf 10805133326)) (node (node (lf 4094124077) (lf 1125990074983989284) (lf 4094124077) (lf 4094124077)) (lf 1648379043718479918) (lf 6862891440528599253016) (lf 1157554859760517188))) (node (node (node (lf 9346855575561) (lf 107759119400972) (lf 9346855575561) (lf 9346855575561)) (lf 59928820162635) (lf 17114816751) (lf 7600896314765679738910)) (node (node (lf 1318945) (lf 6979928078) (lf 1318945) (lf 1318945)) (lf 5973401625) (lf 3457321) (lf 9372062994310682837068)) (node (node (lf 1071961176731410598) (lf 1071946878649925658) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1777825) (lf 3408249) (lf 137449758998548)) (node (node (lf 8523341879) (lf 9224263840848648126502) (lf 8523341879) (lf 8523341879)) (lf 111225898279995991998988336) (lf 7526983236581629083676) (lf 141304022384744))) (node (node (node (lf 30238650343447) (lf 1126029657402867724) (lf 30238650343447) (lf 30238650343447)) (lf 61028197556295) (lf 3227907) (lf 9150566932148176764958)) (node (node (lf 12080971941) (lf 747687700647411732) (lf 12080971941) (lf 12080971941)) (lf 67626341195803) (lf 3506497) (lf 1157554855733985288)) (node (node (lf 12416622757) (lf 1126007667169984538) (lf 12416622757) (lf 12416622757)) (lf 1621357445551554600) (lf 3383707) (lf 10805133338)) (node (node (lf 1564833) (lf 108858631045170) (lf 1564833) (lf 1564833)) (lf 17114800359) (lf 8043564128240474112028) (lf 74771756908552)))) (node (node (node (node (lf 4630814725) (lf 108856348934156) (lf 4630814725) (lf 4630814725)) (node (lf 1468220762757857351) (lf 108858631077958) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 69827377979483) (lf 8043699236229295472668)) (node (node (lf 50031738724379) (lf 90163309215758) (lf 50031738724379) (lf 50031738724379)) (lf 14027432137) (lf 3440913) (lf 8043618181331607306286)) (node (node (lf 97318121808009) (lf 108858631045140) (lf 97318121808009) (lf 97318121808009)) (lf 6376087639) (lf 3424597) (lf 141303082745868)) (node (node (lf 12416622761) (lf 7305793448880598712356) (lf 12416622761) (lf 12416622761)) (lf 139104396091565) (lf 9371765723749927010320) (lf 108856349179937))) (node (node (node (lf 24740957921293) (lf 891803990382395404) (lf 24740957921293) (lf 24740957921293)) (lf 114912455598217) (lf 68727732019261) (lf 8043555122140730982430)) (node (node (lf 17044242358287) (lf 6979731470) (lf 17044242358287) (lf 17044242358287)) (lf 1761367) (lf 3359007) (lf 8043735281518988918842)) (node (node (lf 15906250925) (lf 891795194289471510) (lf 15906250925) (lf 15906250925)) (lf 729169) (lf 3162479) (lf 141303082745870)) (node (node (lf 8389107765) (lf 91264431570982) (lf 8389107765) (lf 8389107765)) (lf 140203907735759) (lf 8043492068447412797464) (lf 141300532330566))) (node (node (node (lf 82208726765350394861289480) (lf 108856617779212) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 59928551710733) (lf 1056895) (lf 8855274911780210950174)) (node (node (lf 270353) (lf 130849266532366) (lf 270353) (lf 270353)) (lf 5973286937) (lf 3522861) (lf 9371927887421373104206)) (node (node (lf 7583703081) (lf 891803990382395418) (lf 7583703081) (lf 7583703081)) (lf 1925351) (lf 3506553) (lf 891801246972297238)) (node (node (lf 12819325087) (lf 1125991174495617062) (lf 12819325087) (lf 12819325087)) (lf 9445818464107209818288) (lf 8043492070646436053020) (lf 1157562559160598638))) (node (node (node (lf 118208171548823) (lf 91262015406094) (lf 118208171548823) (lf 118208171548823)) (lf 61028197523471) (lf 3326211) (lf 9372026940224896368670)) (node (node (lf 161631833489447) (lf 1125990074983677972) (lf 161631833489447) (lf 161631833489447)) (lf 137453853442267) (lf 3195205) (lf 10804690956)) (node (node (lf 30239992635415) (lf 1126008766681628698) (lf 30239992635415) (lf 30239992635415)) (lf 16846282987) (lf 5829873768000938803216) (lf 129753177489434)) (node (node (lf 1515681) (lf 129749620441138) (lf 1515681) (lf 1515681)) (lf 16711868599) (lf 7527091322972686172188) (lf 74771757154312)))) (node (node (node (node (lf 40133852274697) (lf 137447140917260) (lf 40133852274697) (lf 40133852274697)) (node (lf 118211393167559) (lf 1071965570348154950) (lf 118211393167559) (lf 118211393167559)) (lf 8523833403) (lf 8043708243428550230044)) (node (node (lf 15944730714125) (lf 1071946878649925646) (lf 15944730714125) (lf 15944730714125)) (lf 14698602709) (lf 3178773) (lf 9372026949020989390894)) (node (node (lf 12550791341) (lf 6979928084) (lf 12550791341) (lf 12550791341)) (lf 8523604055) (lf 3539287) (lf 141304022384652)) (node (node (lf 33539064487963) (lf 9224254832549881741348) (lf 33539064487963) (lf 33539064487963)) (lf 1135039063399415980) (lf 7600977371862391160848) (lf 10805379122))) (node (node (node (lf 9887797121270329483268) (lf 107756703334412) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 972891882211819656) (lf 114852675792889672121417788) (lf 8855220868584682405918)) (node (node (lf 52228882915343) (lf 891820483057057806) (lf 52228882915343) (lf 52228882915343)) (lf 14564384967) (lf 3309861) (lf 9298140900131284402234)) (node (node (lf 1433647) (lf 82470352011286) (lf 1433647) (lf 1433647)) (lf 1827025) (lf 3342703) (lf 90170758299668)) (node (node (lf 12685107381) (lf 882796791396335654) (lf 12685107381) (lf 12685107381)) (lf 140203773452495) (lf 9372026936926361485336) (lf 10805379146))) (node (node (node (lf 114361021759633) (lf 1126008766681628684) (lf 114361021759633) (lf 114361021759633)) (lf 130306155323589) (lf 2105599) (lf 8043681222930297585694)) (node (node (lf 1319057) (lf 82468338319380) (lf 1319057) (lf 1319057)) (lf 14564368585) (lf 3424565) (lf 9372026973210245202010)) (node (node (lf 11879686289) (lf 108856349179930) (lf 11879686289) (lf 11879686289)) (lf 16040911015) (lf 3375485) (lf 1062938032812687382)) (node (node (lf 516157) (lf 8781713119864653971494) (lf 516157) (lf 516157)) (lf 16980582613) (lf 9371657643955939688476) (lf 675614712372772872))) (node (node (node (lf 117659959230615) (lf 4966219790) (lf 117659959230615) (lf 117659959230615)) (lf 130855844044998) (lf 3482023) (lf 9371864816135868874792)) (node (node (lf 126455515512999) (lf 1125991174495322132) (lf 126455515512999) (lf 126455515512999)) (lf 6241869853) (lf 3211591) (lf 10804740108)) (node (node (lf 855785096552431766) (lf 130849266532378) (lf 855785096552431766) (lf 855785096552431766)) (lf 68727060930637) (lf 8043483056850111528976) (lf 141304022384666)) (node (node (lf 2105505) (lf 891820483325509700) (lf 2105505) (lf 2105505)) (lf 15503909047) (lf 7527109337371195686940) (lf 891787499989942280))))) (node (node (node (node (node (lf 2483101701) (lf 108856348885004) (lf 2483101701) (lf 2483101701)) (node (lf 1459212463588810756) (lf 107759119450180) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 139653413519542) (lf 8855274910680699322396)) (node (node (lf 84628054252200188107194376) (lf 882787994900283406) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 5436448841) (lf 3178765) (lf 8043618180232095678508)) (node (node (lf 57727112241189) (lf 891820483057057812) (lf 57727112241189) (lf 57727112241189)) (lf 8389369885) (lf 3195211) (lf 107756703195148)) (node (node (lf 8120639541) (lf 7305658340891777351716) (lf 8120639541) (lf 8120639541)) (lf 1639371844329504812) (lf 8855148803294062952464) (lf 1157554857613033508))) (node (node (node (lf 110512261177481) (lf 129749620047884) (lf 110512261177481) (lf 110512261177481)) (node (lf 57729259987013) (lf 130849266532426) (lf 57729259987013) (lf 57729259987013)) (lf 140204578791643) (lf 9150566931048665137180)) (node (node (lf 85837127663781805736280084) (lf 91264431472654) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1744981) (lf 3490073) (lf 9371846809433940754486)) (node (node (lf 1417261) (lf 130849266532372) (lf 1417261) (lf 1417261)) (lf 14967070927) (lf 3473761) (lf 141298384551950)) (node (node (lf 16845889723) (lf 9224263839749136498724) (lf 16845889723) (lf 16845889723)) (lf 69826572574767) (lf 8855364976076177129488) (lf 107762944655428))) (node (node (node (lf 43433863667727) (lf 130849266089996) (lf 43433863667727) (lf 43433863667727)) (lf 181425459003467) (lf 14093889002893577404478) (lf 8043600158137004769310)) (node (node (lf 122056529404054) (lf 1126007667169984526) (lf 122056529404054) (lf 122056529404054)) (lf 14430036119) (lf 3309863) (lf 8855365009061525962828)) (node (node (lf 91277957943850287122137102) (lf 90164919828506) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1810593) (lf 3539313) (lf 129753177489428)) (node (node (lf 4228341791) (lf 891803990651093030) (lf 4228341791) (lf 4228341791)) (lf 9372026984762097385646) (lf 6715326497336932417564) (lf 141304022384714))) (node (node (node (lf 46732801155093) (lf 130849266532364) (lf 46732801155093) (lf 46732801155093)) (lf 129757137707204) (lf 3187075) (lf 8043735266125826129950)) (node (node (lf 1315079681447600132) (lf 4966268948) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 51133398212635) (lf 3408193) (lf 137449759055994)) (node (node (lf 1482805) (lf 107757106135066) (lf 1482805) (lf 1482805)) (lf 66528037642281) (lf 3506557) (lf 107762944606234)) (node (node (lf 1056825) (lf 1071964470836232242) (lf 1056825) (lf 1056825)) (lf 16913465524) (lf 9297933718055750565916) (lf 675614712372822024)))) (node (node (node (node (lf 4630618117) (lf 91262015406092) (lf 4630618117) (lf 4630618117)) (node (lf 14228717765) (lf 8781713136357328388164) (lf 14228717765) (lf 14228717765)) (lf 2040025) (lf 8043681221830785957916)) (node (node (lf 972878685320454280) (lf 3355656206) (lf 972878685320454280) (lf 972878685320454280)) (lf 14027448525) (lf 3244303) (lf 8855364991469339918380)) (node (node (lf 97318121824421) (lf 1071964470836232212) (lf 97318121824421) (lf 97318121824421)) (lf 14832853149) (lf 3457357) (lf 17247830028)) (node (node (lf 12416639157) (lf 90164919943204) (lf 12416639157) (lf 12416639157)) (lf 139104127639757) (lf 8043564121643404345360) (lf 1157554857747251238))) (node (node (node (lf 109962438246537) (lf 1125990074983677964) (lf 109962438246537) (lf 109962438246537)) (node (lf 57729259970569) (lf 1126030756914511946) (lf 57729259970569) (lf 57729259970569)) (lf 1135045110511911098) (lf 8043537107742221467678)) (node (node (lf 120958896832669) (lf 107756703334414) (lf 120958896832669) (lf 120958896832669)) (lf 14832804037) (lf 3375389) (lf 9372080996614564446262)) (node (node (lf 11068532865974057410572) (lf 7305649325995941199894) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 778329) (lf 3178857) (lf 17247584270)) (node (node (lf 4094124061) (lf 9224434976534976888868) (lf 4094124061) (lf 4094124061)) (lf 1648386740299874350) (lf 7526974227183351070744) (lf 1071964474259128388))) (node (node (node (lf 26939175854093) (lf 1062957271447273484) (lf 26939175854093) (lf 26939175854093)) (lf 59928551710789) (lf 17114816703) (lf 7822257243650597011486)) (node (node (lf 270367) (lf 129749620441102) (lf 270367) (lf 270367)) (lf 8120901717) (lf 3391789) (lf 9372081008709192351820)) (node (node (lf 3288719377) (lf 1125990074983677978) (lf 3288719377) (lf 3288719377)) (lf 2105553) (lf 3424633) (lf 738678859641421846)) (node (node (lf 4228243487) (lf 91266445033510) (lf 4228243487) (lf 4228243487)) (lf 111225898279995991730552880) (lf 7600770212876601507868) (lf 1126029660020228204))) (node (node (node (lf 47830836387863) (lf 1126030756914511884) (lf 47830836387863) (lf 47830836387863)) (lf 43435743043599) (lf 3260675) (lf 9298140884738121613342)) (node (node (lf 12081004709) (lf 882795691481792532) (lf 12081004709) (lf 12081004709)) (lf 67626072629275) (lf 3522881) (lf 1157555955245629448)) (node (node (lf 12685058213) (lf 108856617779226) (lf 12685058213) (lf 12685058213)) (lf 16040960235) (lf 3408255) (lf 17247584282)) (node (node (lf 2105535) (lf 1071965570347876402) (lf 2105535) (lf 2105535)) (lf 17114800343) (lf 6862999529118679597084) (lf 738665108095582216)))) (node (node (node (node (lf 1122313) (lf 4966219788) (lf 1122313) (lf 1122313)) (node (lf 179225630408775) (lf 1062958370958950470) (lf 179225630408775) (lf 179225630408775)) (lf 69827377979451) (lf 8855355975473992138780)) (node (node (lf 50031738740763) (lf 882795691481792526) (lf 50031738740763) (lf 50031738740763)) (lf 16174948557) (lf 3457297) (lf 7600977388355065577518)) (node (node (lf 828759099802173604) (lf 1062958370958917652) (lf 828759099802173604) (lf 828759099802173604)) (lf 6376087631) (lf 3539285) (lf 130852689133580)) (node (node (lf 16711622837) (lf 882795691884707876) (lf 16711622837) (lf 16711622837)) (lf 132507057627309) (lf 7527109330774125920272) (lf 108860308766770))) (node (node (node (lf 42333143965709) (lf 91264431472652) (lf 42333143965709) (lf 42333143965709)) (lf 119310502109321) (lf 14020102025499227553884) (lf 6862972508620426952734)) (node (node (lf 34636696870935) (lf 129749620244494) (lf 34636696870935) (lf 34636696870935)) (lf 48934106488855) (lf 3408159) (lf 8043744288718243676218)) (node (node (lf 12684992677) (lf 8781532967083465801750) (lf 12684992677) (lf 12684992677)) (lf 1056857) (lf 3244399) (lf 141303216979982)) (node (node (lf 4094009373) (lf 91266444836902) (lf 4094009373) (lf 4094009373)) (lf 140203907735727) (lf 9371765728147973521432) (lf 1157555959406379078))) (node (node (node (lf 82209907429036952849072140) (lf 108858631045132) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 59928551661581) (lf 1056893) (lf 9150422816960100646942)) (node (node (lf 1319071) (lf 137447141605390) (lf 1319071) (lf 1319071)) (lf 8120901657) (lf 3506479) (lf 9298239990318203011150)) (node (node (lf 7583703057) (lf 1071947978161569818) (lf 7583703057) (lf 7583703057)) (lf 1917158) (lf 3539321) (lf 88520752971798)) (node (node (lf 12819292335) (lf 1062940778773151782) (lf 12819292335) (lf 12819292335)) (lf 1153054011731607728) (lf 8855148809891132719132) (lf 74768132964360))) (node (node (node (lf 118209782161559) (lf 3355607054) (lf 118209782161559) (lf 118209782161559)) (lf 61029271330831) (lf 3350935) (lf 9371765736944066543656)) (node (node (lf 161631833538599) (lf 882796790993436692) (lf 161631833538599) (lf 161631833538599)) (lf 6241869909) (lf 3293509) (lf 17247141900)) (node (node (lf 12416639143) (lf 6979928090) (lf 12416639143) (lf 12416639143)) (lf 1958123) (lf 6862891436130552741904) (lf 130852689133594)) (node (node (lf 2105529) (lf 130849266286642) (lf 2105529) (lf 2105529)) (lf 17114652887) (lf 8043600157037493141532) (lf 74773770420232)))) (node (node (node (node (lf 9740205152083120300036) (lf 90162369609740) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 127007486189767) (lf 1126008766681907270) (lf 127007486189767) (lf 127007486189767)) (lf 69827243499579) (lf 8855364982673246896156)) (node (node (lf 33537051025429) (lf 1125990074983677966) (lf 33537051025429) (lf 33537051025429)) (lf 14631485652) (lf 3277077) (lf 8043618184630142189620)) (node (node (lf 1433773) (lf 129749620441108) (lf 1433773) (lf 1433773)) (lf 6376054815) (lf 3318163) (lf 10804690958)) (node (node (lf 67624059232283) (lf 891802891139465252) (lf 67624059232283) (lf 67624059232283)) (lf 1135037413930401964) (lf 8043699229632225706000) (lf 17247830066))) (node (node (node (lf 9887797121271134789636) (lf 108856349179916) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 972891882211803272) (lf 14020102025498287898684) (lf 9371729702649489375262)) (node (node (lf 52231030431771) (lf 107757106135054) (lf 52231030431771) (lf 52231030431771)) (lf 14967038103) (lf 3326245) (lf 9371927876426256826426)) (node (node (lf 26941189316623) (lf 747687700647411738) (lf 26941189316623) (lf 26941189316623)) (lf 2105567) (lf 3441009) (lf 17247387668)) (node (node (lf 12685058221) (lf 882796793409601574) (lf 12685058221) (lf 12685058221)) (lf 140203773452463) (lf 6198817663272125448220) (lf 17247830090))) (node (node (node (lf 936845490254913672) (lf 6979928076) (lf 936845490254913672) (lf 936845490254913672)) (lf 1062970472298815684) (lf 2105597) (lf 8043699237328807100446)) (node (node (lf 1351717) (lf 90162369609748) (lf 1351717) (lf 1351717)) (lf 14564368537) (lf 3359035) (lf 9372063014101892137072)) (node (node (lf 16174686377) (lf 4966465562) (lf 16174686377) (lf 16174686377)) (lf 1892551) (lf 3391869) (lf 1071945232067444758)) (node (node (lf 516153) (lf 9224443984833743274022) (lf 516153) (lf 516153)) (lf 16980582581) (lf 6862945485923151052828) (lf 74770146246664))) (node (node (node (lf 117659959279767) (lf 6979485710) (lf 117659959279767) (lf 117659959279767)) (lf 130856783577295) (lf 3514795) (lf 9372026945722454507560)) (node (node (lf 126456052383911) (lf 107756703334420) (lf 126456052383911) (lf 126456052383911)) (lf 8389369941) (lf 3227975) (lf 17247191052)) (node (node (lf 3825655861) (lf 137447141605402) (lf 3825655861) (lf 3825655861)) (lf 68727060930605) (lf 6346391609265000529936) (lf 882795691481792545)) (node (node (lf 9445588753034933305504) (lf 891820485338775620) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 139654621610198) (lf 7600896313666168111132) (lf 74773770616840))))))
set_option maxRecDepth 524288 in
private def p15724 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x30c0a980510cfe00a437444e988ba118c23086df030e15341b5c45308110096011802506d5136e0c380d105ae018c04144cd88c2117c52f44a58aa21292265c4e903d112fe1ad8a70896b034c043805b092b12942a88494894f0d2c0fe81f70115126e29584a6881b06ec055436b88c61174206836506d51036231845d081a1b1224bc33b094a1544292447d88fa125a240c56d09690e0e08980ec86fb118c22f845d06fa0e0c370436b86d619fa206c3670cf50e0e1c0869286fb118c22e837d07061a4209dc4bf01c9009e22e85e708c61b2c22f86cf03e607ec013813b0d160dfc3c381f70e9210343d044778902126a206c17102d21a82200c1e909d211ec2a78408804f037c2f3846108ba1b3422f86cf08c61b2c1a7834b068a07f40fd81f703e610041b283670d8619f401385a301aa103407486a1036a02c430d8477047a046404783630b760ddc031874b07961d2223bc187002e00a42dd82d700c6021c0b584db09450dde1bb8a32881b117423086cd08c61b2c20083650d860d9c33e80270b46179c22f86cf068a07f40f9868b06fe1c5401a80b10c35009e1a781fd03f6009c02f440183e61174387834503fa02c43a2861b013a1dca1f5c4b10ac2128a12fc47d0a81038622e84630d561184356825f0d4e0d9422f86af01c21f241be86a9069e0d14132425f88ba0fac354825f002e0d3c0fe81fb00be11dc2ca43eb84be005c1a7834b1502103212fc0e108ba118435684630d56117c357834f069607ec0fb825f06ce19dc20086ed047e046c1bf837d0d0a1aa4074820b07d5100622e84630d561184356825f06ce19dc013859508021aa423bc45d08c61aac22f86af06fa038438a80370995100622e84630d561184356825f06ce19dc013859501c20d3c1a282690416100423b8685006a132e39f85f888ef117423186ab08c21ab41b3867701c2117c0fd81f3027603a41f5440188be1174357846101c2118c35581fb03e61c541bf83eb0d0a0cd6074813a84bf038422e84630d56117c357834f068a10041be86a9081a0cd412f440d88c2117c1f2440181c21f221f3c207078f13cc27d433581c2117423186ab08be1abc10586a906fa1f220aac157051a0f42086c5610abd038607080df14b5038622e84630d56038433b815508c21ab40c5840106f6114c1a581fd03ee0f1c206833505ae0f442db853f011e11ec00b84cb02190f1e22e84630d56055423086ad031610041bd8453069e07f40fd854f0aa611ec23e853f099a0f44086828d002e017c2ca439b89f2039e26c80e681c3118c22f83c70736092c1ce81270802118408183e507ce0a9c159816701d21e143d48745002211dc07044bf897a147c27b4477897e11dc1044401878e117423086ad08c61aac22f834f06960d9c1b286770d4e0e741cd83e50802082c11c44a9890212a2200c46108be07ec0fb835707ce0d8c0748116878f11841aa845d08010f161e3835507891cfe1a281fd03e602c2241c4c10ab2120a264c4c90e7e086254bc2c304451e8e1ed87a28bcf118c22f8373073506e60dc81b1035a179a0dcc5e30372182a11dc29504752a560f7833f01952a4e19d84490ad614820adc15b01f2046211dc20b047508c61938a9304610c46105831104c10f6623183d895270c2418582109523139c0f44a8f87960eb2118c29104620d4a543c449150e07a2546c0e9023508c6118827a95171204296452988f6153a267c561099d144e2b0851288ff11fc294833a95130c0c1c1813104b6134c288c52b0a212a1e272856b8ada15aa26dc56109b52a1623c854d081112ae2a484aa873f0dc41cf4a8386c20d5a540c20b047d29fe06d808d069607fa26ec55109b929f61bc83568113036c0444a7b86e20d5a53cc37514e529de15982a2811b036c04640c581ae07540624a7586ea29b2539c35b06ad29c61bb835694df0ddc536c35906ad29ae2628549091d11ae10b84fd08d6141c1224a69889a0d6420344df8ada137a533c457060e07a405584e714cb15842584a6388b60f3c530c1e90a82150c27545198ada1462298c5590a61297652c824888db11b40004a4f94ae12aa23bc47709f111ce000847188e611c2520c249149e085a3b2c47709911cfe23b8502891b156c24645018a02147c26345098a9214220b2c45f08ba0de40b284288e0b005407344d988ee12fa261c0011482039a24ec14501ed119e113821682fb118422e81f703de0ffc20082c502f905961bc845f08c605942338a5d0f41119e3b282e50f36118422f870504aa091c2828467093a0f941f382a702ce1cfc034c09d001601a2201c3cb0d8d05961bc845f08ba10ac52d846108be0f941f3829d02ca0484075416582ce066c230845d0206100c0b9816509b211ac26180f494bf0acc1f24a5d873a04e452d44bb8ab212ea52dc46108be07dc0f9817107cd121e2ac848694b300042848a578a9211b2341c01501c51a06231845f0d061a02285c51f0a1529561368a538492294610d8a4f9476141a526c2470412292e28284f38ab213ca524c46108ba0b041ff4a478566084234dc20b04bd1a0e231845f07020e0c34d46818d060df43404a4581ca290e0008a41897615642324a3f802204ac12a809d007d28f612782089477156c27e4a3985860a9251bc55b098528d6136821a9467118c22e814b0785) (q (ReplayFast.packedGroup 6 0x85a054c22d015105f60138377004e05f21d2c51f09210e8608480f486ff0054104437d86fe0df43db437f84e609d43da437d84de1f0a011c46308be008c20a86d686c7086c1d6834b89fe0d162a4853685a728dc27a42cf85de09220b2c1650f750b2e1ed879e81ef03dc0fec00108e2131a0fdc00d01c507ce10d81ef800213f42ad846882cb0f6c3cc4123856a086a090c4130d7904763d187d4815f089c1024051801600f2013c34f067e009c165827e804f009c0b2845d06aa117c2158121023a118c1ce8123068a07cc0fe80af03f60d3c02e83c500a21c343e1878d0f820d8c3df87b5079609d430f868f006a169a028c45d06aa117c013842b0246118c1e28165024204741a78345073a09940fe8a9503f601740f78047059e1c5438c80510d0209cc1d385a6859f07ec0fe834f00ba2a5422e835508be009c2158123068a118c090839d04ca059408e81ef008e0d2c52d80eb04aa09443c787ad06c6044c11e820c808f162c2ce80470b0507be22e835508be009c215812308c60f140b28121023a0d3c1a2839d04ca07f454a82d30e2a1c640f78273059e1a02169c45d06aa117c013842b0246118c1e28165024204741a78345073a09940fe8a9503e602bc0268a5b01d60df413982d300821a5c01b85ea86fb1e4408986ee859f010416941ef84e60b3a08ec34f068a0d54231845f073a099419f86f30e5e1c9c39a835d06c6095413f87370e5609b4167402786b20d1419f82f503fa2a540f980af03f60d3c02e81ef04fe009c3b7872f0f8604741b5c36102990476231845d023a0d843c681450b2216341d28592823b118c22e836b0086011431e83a50c7d009e1a2833f05ea07f454a81fb069e01740f78027023a09cc13787790faa1edc1778363029a047c2c280470b1d047e02180450c75047639b826d06be1caa013c33f069e09fc1a282f503fa2a540f980af03f6017422f845d004e1de438c87370faa0bbc369861d0daa16943308417006a0104359868d023a1a62013c345067e0bd40fe8a9503e602bc0fd834f00ba009c39c877d06fa047c09082d306d61664048857a86fb1c741aa846308be0d3c1a2839d04ca1f4412a82ce86d70b4c02085eb01261a62169c46308ba199433183a70c71009e16984cd05de1bfc22f834f068a09843b48251004e105436442d388c6117c22e86d10da61b541d384170d32048c35942cf804e118c22f86c7074a1a241bf86c885970d6c13d41f7816a012c0008a57091d05760ae805c83170eb4122850b0a75061e14a830b06a5060e22d83ce81c306ec21e40ab81aa00dc18280aa819303440db8035015502c60008a4f013102a626480f4811b0d7c52440778a56126203ac157051a015a035c307081a01ac21f405188c6117c028802680d7159c02fc52b09650096012862b0c1a025c2ee4025804a196c04986be805329841e84025812a0244338402388ba118c0fe834503e6008c058862c80471174231834f03fa07ec0fb81f303de008c035802500be29fc2d485bd0052009c01b86e901021bda028c3a106fa1c52014c34f068a0324132402588be117423186e103760c1c23086df08a60d3c1a280750b7a0b5c0c68025004e00a4132402581a2117c22e84630dc20c1c0dd801700ee1b64028808d004a02a2064c45d08c6117c3708307037601d42de84610dbe0b5c0c6845300530dec014843e811b12c423c854d08ba118c03a85bd08c21b7c16b818d06d501d6011806b094d0146011806b08c611741a5833f03fa07dc0f780c90cea024c36e805100e901de011806b08be117423186e103760c1c23086df08a60d2c1a2833f03fa07dc0f782cf00ee032433a80930dba0bd4208843b0ac611ec28a82a900ca01d203bc45d08c2118c36f845f0dc2008c03581bb060e0d2c0fe81f700ea0b3c068818d00ca021c1f580a680eb022c2de405188ba118c0f7833f004601ac0fe80c90cea01bc14e86da809f06ec183843b00532a142af4025869e07f40fd80370119008e01184790abe117c22e84630dc206ec18384530876104422f845d08c61b841a2833f03e607bc0d486c108320bd436e402388be117423186e10376034423086df069e0d2c0fe81fb0946013c35180230b7a0b5c0c680850106005c032805f0db216a400d801d0cfe1b1401280df01d21a4401a823f02a20804105802705122a22012c1fb03ee046a011c34b03fa07dc045854d08ba118423186df08a60d3c0fe81fb00a21b6c16580290b52017c01280230cfe062c205402988ba118423186df00a21b6c03a818b005219fa03ac45d08c6014436d854d08ba118423186df05960daa014c1fd03ee0d2c047845d08c2118c36f82cb0a46117c370830701a2114c01486c505160cec18f8a950ce9014622e846309ce117c37081bb01a2118436f845300ea01dc33a80e10306072c0f4845d08c60d3c0fe81fb00a2023602e85a880a3118c22e8151029e1a4408f869c809f139c25b84a308be117423186e10376034423086df08a60d3c0fe81fb030e136c2de84e9065e0b2c16986db0d8a129c03a80770cea03840e581e900ba16a4028846308ba0d2c0fb81e102a6013c33f80c3005219d403a808c80a3117423184610dbe13a416986c505961b6c19784a309b616f40c384e7096e117c37081bb01a2114c37d807500ee19d407081cb03d2) (ReplayFast.packedGroup 6 0xfbc03d805305da068c2a1831f0122188c2fb80730ea10c7e06b80db00f6191c33480710ea10bb606b80db068e07c4208827d01ba033406c835103f2194c2cd86bd0c0a16e435b86a508ae0c1c0dd82cd063e06040e583d90d72055c146817c80a710441a081ed05060d1c0f8827d01ae033406d82e905da1584204852d08ae014c04985530a2a194416682bb878a0fac15d405388ae035c06d807b01ba033406c85c90aee17cc301806d0302072c16682bb0eba147428c8435095205941be80530109158606b80d90ad9067e090834703e2104413e80d701b2067c2b0856d812e025420c85da8ac310441a081ed0506037406c85590ac2154c0498577051a0a1430383b50bfd158620482d7031a0d1c0f8841104fa14b422b82ed05d2157e066851a8ab7037406b858102ae19522acc0d701b2195c04986088a5b035c06c852c8aa7037406b8581051a0a1432a83b50c99102606b80d901b616b404985b2833f10441a381f104fa037406b80cd06a207e406d83d90aa6067c329859b0d7a16e435d86b908ae06ec0c682d702ae102423b84a9023a02ec05b855180ea0274041419f81ba035c066819f0342150c048866d0cde16142a8866a8aa7037406680d901b6181431486270afa16c4312819f0342154622b818d05ae10060ab84008813155c204454f8c4e0244336454981220c1c337454381ae036406d85b5012216c22a0c35103f20f62090c0d701b200941a381f1082209f429f85390241122603681810912030a29fc0d701b2107c20b852e8a73035c06c84150a5b14b432c449586820d4413f436b8eda1bf412a877483b7076c1df836a84cf0a44133447b85be023a233c00d002a096a148c2210522088a1d9c371088210ba149c3b305260cfa1d2c27314b903060e381a508f603020fdc12b03f50e6e00a839a853312942654195837610ea09dc06500c604ea0c7c195031e03fa018c02b00620a640ae434384ea119a16ec18d05ae021424a8058832301040e780c282b706440ad41d5831a1022062c0c503aa032c15f832b05490b6616e82d904410b6e1d2853a84cf08fc1104187830e099c139827513d5099e4fb826f13dd05260a481fe830f22e4458826d116501361928186803f013400f4263822603ac0df80ec8103099c1a1826280430204010418785b6061a29bc2730491139e06e80db022600aa267c35f152d13260ba84e686730cc419b8339082e0724264449f858a0a82171c4cf025d06661718199011d07060e0831386ae0dd413e430f861e0c4c15140238046127a0c3c023030d08c6011823086a7008c1a941ff804607fa297c5210cdd14b6049860a8a57005409dc13b040d149e30a865f01221ac2292c5c10c6a02543184523800e290a290c6bd012218a2102c0150409147e29483c48a3711fc2aa8408874b0e9402545158ca2191403885b28a1f105432d446b84de11aa23ac2a7002611d4103450788c20eb20e8c47f03a215c4223408d8ad6111a011c08d004513f608380f289f7044c07544f786de0d5a27ac0b500950e6e1cd820489e3040c34144ef820e03d2276c14501e513ae1b9835689d304341d644e783fa03d2272c11301f9138e1138205078f0f1c10b44e18ace10fa26dc30905e913560f7821689a309b412244cd8eb61d640ff44c9887604345484209849e082412384b9854e0b9415143d5813a00fc1ea846c896f0a9c1504465824e119204dc3a707ce026a259c255049e20f2258c255049e20ca22fc22f08bd12b623a8208894f0b9415a82a4893f0bc417983528933004447b449185660a82247c4750409122e0c6817c851f0a3c1064489888607a2242c2e5049111ee22184e088f3292c122447589e60002238c00b08e511be172824688d308b410c4465820603aa231c26f14a20912230c10d0875117e127800904091176085800701c500f6026800308da0f5401e4453819e28ec10c444b84aa091210dc26f043503461e6825f079d013e22b804e80d70344035444981a2299a070c45701c1102e22c840a814f0344053444788aa112221cc4550895035622a844680ab035402a440988b21022069c4570871016e06a805a80af035402b408781a6021a041c0d30105021606980848877115c21d443f88ae10fa21bc457086d10f622b843c879b116c1e6445189e21352221c52b09710c4627183108827147c245440d8a86143a1ffc54309a10fae2a8851a87cf14e425643d78a72127a1eac54909110f4e2ad848487a31564297433b8a5a0cea1e7c52706750f16292833a875b148c19d437d8a420cea0f4c4ed03d10d3e27581e880031194000431188ea0002067c4690001030606780c080b3035402c40c3819e030a0aec0dd02b901d606a807482ab116c0aa423b85ba08ea14ac2950621017606e805c815b0364056433f88c60f5a19ec46307a90b2e23183d2811f036c047408b81b6022a063c0d7018d032e06b80ca85071174228427d88be110a0bec1e906762a2c277416589ca07a208ec1e909e213ba013c283067a09f2011c02714fa05940be802708c211741a7833f07fe0ad41d6837906e609e408e837d043613f42ad85070596008c3e887c7048a093c26687b280470f6c3d083c50796008a08ec17d075a0de408e43c584921e6a165c2cb0f990eb6013835686fb0df4136872e874f11bc000437787ce))) (q (q (ReplayFast.packedGroup 6 0xf7432086450a5a06d40318185039a11220a3c0d701ba160406c85c906a20d1c01b869b0c95046e06b80dd0b020d440fc80ab851a02aa041c04f01ae036403985c905fa03341a881f908fe0eb419d856714ca144c23b84a9010602ae1ec86548107013c06b80d900e6172417e80dd0b021024029815701ae03742c080d90b92065432c83dd07be193c320818503660fac0554073809e102406e80d7019a0364049831b0aee01cc01284550a82181c1468083023615641ee83df0c0217bc17b82d100ce0eb428982a882370d1c03980dd01b2013c04985770a82181c14680d7004a115418d840906a2063416b818306ca17ec0a380d9009e024c2a0811b0c0d060e06687bd08160b9c28f414785f20bdc2fe869b0c01020e04180d9009e024c2a0860700e6014c21680f18f9e1f4c1e587ca8107037406c804f012615dc2a08607051a035c039802508aa020c18d840900a603340f88347074610e42b8810d04fa14b417d847f05ae03c42ac410d86ea10c2078c56f021a15c406680d905f610ec23f81b505a217bc1f0860080e70364027809306a207e403983d90c0d01ce04180d9009e024c204805301ae036c0e5807301e215641f883ef0be601ec036844d0ec103c61d180dd01b2024c2bb85e900820a340ab845b0636102406682d701e211fc1be833b09ae15142408477028e060c0c8805906ce01b407a801903f903c606c834d03e20d441a382fb05ee182c300827d08460d5c1ad873106ca0acc11c85fa80e7013c04980d9039617a406e8577063610241a081ed050603c42ac82d702360bec305842306ae07541fb83f90a96180c2f9848100e606420e5c04f01260d0406c81f903da02ec14180f10ab2046c17d860b084606760ed83568237013c20482d7031a037406c80930aee0a3422d831b0abd03c60f680d9012610240fa80d703e207e406d83f107de17cc03d806d0eba1d7c1e584cc81770eec05bc3bf06ad020e06e80d9009e024c2bb840900a6035c0f081d3017602dc0e781cb004a17a42f9819d07e2181c2ac828d05ba006c00c84730bbe131c21a80f901e20f8c2268792809f013c1a881f901060f6435c408381b6013c2dc811b0d760b5c0c683b101b2181406e859b01ae194c0fa80cd03f2055c146808300ea06cc0db809f01461a7c34384b5017f005c00d8a8d0cf1020e06d85b901ba166c06b8653017602dc0e781cb05ba1a5435280170036056c33c4075817e0a340ab817d03d202840528077093601d405a8082817f055c05f80bd017207a403b849b0aa1046e1d8804f01b616e406c80dd0b36035c32980530532046c0c081850d4a1a7c2a083f10d720094146832301b616e406c860501ae194c06683e107be1ad4290830105a2141a1d8c04f01ae194c02980d906a207e422d845508ae1b9c35c80250a4205ae211833d07620d5a08dc04f066e0a6408d80dd0b36014c2a0816b051a1ae219bc0d70ca603640e981cb004a0fc4352429981b2013c30280d70ca606cc0dd869f07be14820b5c0db0b72036430280d70ca603340f48a91093604340b586b506020b44032817d0172020a134c49b00ee0b541f5416b87ba1484183843a823703742cd81570a821ae2027c05301ba035c0668543023602440d78585009e0cdc19882d105ae199c33681530312067c0b5811c833f035c0c283e10c85062606b856907ba10020a9c0d701b2070c0e4864707e2009202fc18902a6006c0f4829900ee09a2027c0d70236024406e85850a86014c06680d9033e013c0ef8181031a0614323866d0c861504335828d07e200941fa8669063a111c2b8847f07be1522027c11b0122035c02980d900be070c0e48647004a10d433780d707e2013c33643e3868207b41f1443583e20d1c13e842307f20d5a1f1c121050506761a881f9076e0cf202fc11b0122037406b858500be05ae0ab819c80bf046c04880d702d6190c2a180dd0b0a03340cf81af099612940f4807707d6017c08e85170ad210d41f18667060202aa0b5c0cd023602440cf81af099612942a1806302d6021a055c065010e02ac1558019091d10d608d81af0122014c06b8549080310ec33743eb803a0a2c19ac08704d3027402d419f81ae116c0cec5410cd505ae06b811b01220d440fc816b08b60f64335416b8236035c048854301ba161400e865d002e018c0d7834d019a03641a8811d03d2145c02f80ab0a4e05ac540866682d70d441a3830104d20804155411b8a8607d406e80d7019a03640fc85d50afa071c0cf8629033a0f7c1ee85f10c4206ac0c2806705a21b9414c85e10a8218940ab84cb094a1374043816b002e037c08d42998036054c14c8086833b036406b85d5038e150c1a881f90c4e0f6431283eb035a06ac0ce85e50be20cd42f083670f390cd60f881f906690fae06c80dd0afa055c16b818d08b2033408e855703a90c7e1bc8430833f035c06c85d5038e150c0d8819f0c4e063416b831e878b0b5c0ea431f88ae036406e857d019a0d440fc83d9080218920cfc1b108ae10cc06b80d90baa071c06e857d0a86014c066835103f2067c21680250f9e0f643e586250796055c06a856f0ae6043408e843b030a0bfc2f882ed87c218820d1c375085d067e21980d701b217542a1805301b60fc41f785f700f601b43b0812186f210ba029c0d701b2036c090819f07e2) (ReplayFast.packedGroup 6 0x36c32985b90b36027c03580a30106116416b83b3024200940e980750d720cfc1b780bf0d66051e1498356817f033402380d70ca603742cd80db0b72028c041845905ae01ac04f80d9008a0ecc090802503a601d435c832306f60a1402180a502a21a1c1ca80ab060e11fc27040a5869e05f423e80a500ad028e023833700d6027c06e859b01b616e406b8653008a0dec06680d907660484012845501461ae40ab8075023a0cc416885690d6a10fc1ee86bc81470304022406b813e03742cd80db0b72035c3298047008a0dec06680d903ce06040c6818500f6020c34f83f1004a0c8c1ef83e101561ad418382d100ca10fc0358567006a00dc23f86870a4e0a341cb86b8813f011c02281e303ca06dc05181b3013e06ec343869f0d7a0e5435c80bf01ba166c14680db0b7212d416882d70d6a0f8404140bf8d0e1a7c06e859b01b616e40fa81f9017d04b621f828909d100a60ab828d005104861a081ed0237014c141410d872614e205dc0d7008e01141d9810d00ce024c20483dd0c9e01940904067808e0434204804507660dec06b80d90176009408d83dd07be18042f7806702431d3417787428237035c06c85c903a60c6c296853905f6046c21b410d808a0ecc023837b01ae036404a80970176009420f8319039204342ed81b101a7034c08dc08d0ab9043606b80db01b216ac1ee83df0ba21714078c0670e99034606b80d90c4a024433540c186a207e4029833e81770d040f6828307da13da041c04701061aea055c04701ae036429740a783f207b40a681248107035c06c854e80f7011c06b80d90d4a191404985f2808f01141d9804680e30b04152406382ae0f32029c36f14d901460ab828d01a1013e16b848a808f014c3bd404580a201c406c804f06d607c41a386fd008e00d430a85fd008a104420c827d0c310116022807101b2013c1b581270dfa011c01a8615063617f43ba812d0ef603041bc84310086049430883c10929011e027807101ba0dac1a083510b2e167c031877b008e09ec53c827e80c703740f883470822106413e85a0808f011406b804f06d601c406e859f0636165c3ba86fd025a07e43bd80c106f210c40ce804680a301c406c804f0eea1db41b5804501ba1bf4031877b024210cc1c485330826142c1238245010615e42cb805105fa071c03d408380861c8a03dc1af014e069426f84ae80e30d441a3826480c7013c029c3db0ec501160228071089a014c02780630ee901c618f8045809e035c1a081ed0ef601c4022828300e701cc20c84170ce101ce2878652808b035c027877b00e2011403986530c6e105405d865a80e7035c20c84170c7602ec338404581ae013c3bd807101ba01cc20c84170b0a19c4022816b0cc101ce06b804f0ef601c406e86530b021054022865b02d61932038c0d7009e1dec1a381f104fa19bc210865880a707e41a880d7068e07c4029827d009e1dec1ec86550cd610643394053863e01cc06b805306ea150408d866280a70c7c0398053009e01c43ba877701ae03741a881f9067a161c22283a90a6a14c41c280370df901ce029804f00e20c7c1a881f907b2037406b85870ce6108c03980450c7901ce06b80dd0b0e19ac2228775027a01cc05b877680e70eac29a8531070a00dc120882480e310cc090405381ae03641a881f900a60f642eb4053809e1dd402980638eee0f2c3b8405381b2037406b8575009e07c41a380530bb609f40868063077e0ef42e185cf008b01143914063868e07c4189405381ae03642ea85c9009e10cc20c81a30ef5013e06b80d903e20d1c029804f00c6025c04a807300e20e8c03d8025021a072413e84390bb615bc17d81b108c101ee0278063012e0254055807100e6036406e80d70aea15042eb828d08b6014c06681f1068e113413e85db05f606c4283407181ae03640278063012e02542a085d701b616ac04180f107ee0fe403d85d30b8e01c43af875d07961d62078c08306aa03640278063012e035c04a85410bae014c21880f08157036406b80db0b560b3416b85d307de1762041c07301b2013c031809701ba035c04a85750a82175c146815708b6036c2d58053019a020c2ed82fb036210ec2b3847f05a20b3416b85d10ba617641f083ef0b8a00940c2833881070d1c0f8827d063e0d1c0f8827d08460d5a039c04f00c6025c06c80d7012a0c5418b85d30b9e020c06c804f00c6025404b80d7062e173c18c8025068e0ef403981b10356176c0e085c480e7018c0278097012a035c06c8319004a0c5c2e783c10b8607141d180db0b560c542e983ef0bb2063419780dd0aea15042eb828d02ae116c029834d019a0d4453181e906ca01dc24d85cb043a08f422680170f72016c0438215001607ba031c0dd01ae0d440fc80730b0202ac06b8073009e102406c85c900c6156416b814705fa03340c180250632065623f855503a9060e027840900c6156416b818d028e035c06c80730b920bf406681830a35064625484770669060e02780d700e60c5418b86510c9a020c0b5c3b902370ef41ab408386820d44160827880c7051c06b8073009e036408d806301060c5418c865107de00920a3c0d700e6014c06c835103f2116c22a84570dce1954012816b0cb1018e06b807301b21724027840905a20b3416a864f0ca219241f780250a82156c0a383e107ea)) (q (ReplayFast.packedGroup 6 0xe542fe812d0a59010e06c80cd081203742bb80d70b920c6c035860703a6010c1448061021a17f2035c157051a010a033c047008a0ecc02082e705d21f1202cc1f503f2005c08c80fb06ad010e021833b08ee0162030c0dd01b215dc1bd80cd06660a242fe8397072606e4296811d0ad210f202fc36702a9015e00e828b00ab064419d404f8082011c027809301ae025432b82fd008a0dec06c835103f20ecc09080bb004a14b418c8539037610fc2ae856b00aa07842ad843907460cfa02ac04f008e010404a809301ae195c05d852d03760bf4022837b087e15742b580d9076604840128539063201540ef844680ab013c0238041012a024c06b8657017614b40dd82fd008a0dec21f856901b20ecc090802508aa033408e8055039a01ea02ac3f309d5013e020804700ce035c06c8559012e1762020c047008a037406c80550c0a15f4020815701820342021c0b5017a125c042404181ae036402a85d501b616c406e857d0c0a011c0fa81f9009e015c05a805f03c606b40d585e50be20f7c04182d70082021400b801b151a1782020c04501b2015402b80d70baa03742be80410bda010c30e806b0c0a011c0128061017a071c04684a080d70d040fc81ed0782076c051405f80be018606c805501ae011c30280610089015e06c80550c0a011c06b804500ae01862088121083a009202bc0d900aa181406d85b101ba15f402b801b0032178423984bd00be06b40d585e501c617c4074872480bf036c06c80550b62013c02f8083031a116430280d70baa071c06684cb0a52036c06c80550b62017c1e2808280bf036c06c80550b6201141d983df07ba17c4078862080af036406e80550afa015c02c84930ad601dc30280d70baa071c06d85b1008e017c04182dd00da01bc05c85f70c46111c1fd802480bf013c06c80550c0a035c2ea81c7019a018403581e90356017a035c0d9008e011406b84550dce00941b8806387da0d5a030c0db01b201542d8818500bf0f7c2f8405b84161ec2027c0d900aa035c2ea804700be0094027805b065a181405581b1038e01141bd80d280bf036406b80550baa03742be805f0c3a018402085ed07820f8a030c05501b2017c30e80ab009e0bfc31080d7008e0c0c293832d0c0a06c422b80570baa071c06d85b101ba15f406684890bee0fc4041818d069e07a423e844300b2030c00b801d00de183c311821d0475017e06c80550156013c17f862101ae011c1818527065a18140d8845700ae17540e380db0b6203742be80cd008612242fb83f1010606341a7847d00b2007414a860e80b702ac06b80d900aa18140238045068207b4208841702360092027c0d900aa181405581b108ae015c06b85d5038e036c2d880dd0afa011c066805b082e009402f861d00860c84244804f0bee0fc4041405f88220d040f680d701b2011c05580550c0a105c012816b0505016e06c80550c0a06c422b805701ae17540e380db0b62011c022837b019a10f42b38569023a06040c681850bee020c2f883f1004a0c8c23f82d105d9015e06c80550c0a035c06e857d008e01140fc8289051a0a1429380d10c3a0e2c0a34055808e01141bd80dd01ae01ac2a180910b0a01cc04f805f03be06840e2815301060b5c02b80ab0a9203842b185650ad2129423e805b010e0644042809d00c20a140fb805480b7011c035809101ae03742c2854300e6027c02f81c50c76070c052864680af011c0358543012201cc04f805f02a6020c16b80d701b2072401281c50c76070c32380dd0b0a06bc022837b068203341a880a101a20a3402d85250732197c01b830500c6151403b851108fe015c12c82710cc20f0413f406381ba035c2c2828d068207b403180bf87460a0c1fc8a7c80b70a3401a812f09a601dc02d80a5802e006c0ad862e81430d440fc83b7067d027e06e80d7008e01ac0488585008a116c22b80d10cde0e4c32f80370dc501ce06e80d7008e01ac0488585008a0d0406c81ed02a2053c0ab85250c7603441c6839500e601d61db842f050501ce06e80d7008e01ac048858502ae034402280d902a214941cb865f006e0e54055842d00e61c6a02fc0d7008e01ac04881af0a86033406c805f06620b3416882d70cd2199c04183ef033e009408e818907ba14fa02fc0d7008e01ac0488543008a0dec06c805f030206340c286470106190c1f8802507be02ac2a4853f01c215742b58447063a0fd4334405f81ba035c023806b012216140d78543069a033406c8351069e047454881e907fe103412f856914ca126c134865d00ea017c04f80a502fa0c1405083010a4e021c333801715010296023806b0122035c32e80dd0b0a06bc022837b06a207e419680a5079a034419f80bf015610f403983b5076e047c33040bf81ba035c023806b012216140d78543008a0dec06c83950726149432f80350262032412d84670275029606b804700d60244022834101b20d440f683a304ee1984140821d043e19a418e8025014729ec141409f819a01ac0d78a9100ea04742b4834f04be11f406e80d7008e02442c2804506f60d0406c81ed014a015c1968035006e14942938399072e02ac068843d00c6104403983a3050501d606e80d7008e01ac0488585035e01141bd80d905120a3429380d1072e149401a82e280d7011c02280dd01ae033406c835103f2) (ReplayFast.packedGroup 6 0x3aa0a4c2b10545011e00a8046828f002c067413b874204242418020821f043c09d405d82c2017209dc13301d50136026820e82630944123404d84220134151412f864e0d4a039c00f00e502ee1af80ba810f003c04340fd82960d7407e412d888210a200fc22f0216007a091c441073d0486547834b042d047e09c8441073904761b08a7c8237003c18840218026008208cc1fd0939044622083e8821b29f44bd40a1862209cc05040ff83520062076c4e701d9020e007808281db098c272811309f603fc076815903ae063c0ff40f782ea03da00dc2c1003504061af8a7c81f7041c06940f994860192078c53b151d02de05c8145016e1312064c0b504e60322074c009045e123a010c22f0041039e1ed89d481c30b0453440d383fa13b2068c4790409033615382c1053d03260a280be818709cc0c540c182560e1a05fc2db151d02ee15e8233044102e60ba849c816f0d1454740ab84de294a053c31103e6143415c82b704920b9c1e585030a7a085c54783a904520742052ca930751028e188826f01431434122409f8a1a134204bc00f105901860078060812b021c4144085801e0212049c12b01cd02461358122811b016c08384c109760192044c12b0985021e006800b11dd0216009880c8107095c256407b80f6003c005890c80f7213c009881a80ef01dc007800b122101de4298013103901d612b848e80e7095c057406b84ea05140fb4067802a004c4764065802205a40724061844e123a02fc2a703e60ad414f405b82ea13ba02cc3db1339015e1ed88ca80ab0f6c463405187b6227a017c02f0055009611383c70049013e11384bb09e60f44341802507020db2017c08901160b840174047844e1352022c2270431010e16982068083041c113852a805303fc0808111021e0522012c2270409007646488d504da233200dc35f0445006606b80d9008e007401280410032025c04a80450052006c18a85d307ee29ec09040298822048200dc0d701b2011c00e8025009e010400c809501b6025c2d582d701ba15d422c804506f60d0406681ed005207740e181c50b8e170c02a801b0bb610f42b3847f05120a342e685d7071601d200dc045009e116402380410032025404b80d701b603642d582d70052077400e80250386171c0e285c300aa015c22881e101ba15d41bd8341019a07b400d83cf04be010c2e680590a4a0e542eb80bf00a1016601c812e8087006c1bd80d701b20e4c1c783990086175a02ac0d701b20bec17c85db0b9a0e3c05b834103da0a0c1fc8a7a8087036406e80d70aea017c1e685bf074603e4053402981ae0364023801d004a013c0208019012a036c04b85ab031a0b5c06e857508b201141bd834d068203341a881ed0086151c02a8525035a054402b833305f60be417b85db0b9a17441c985d700520f341b283a30b960a0c1058a7b06be08e202bc56906f6035c06680d9067610f400d85da80ab036406e80d70aea033402a833b05120a342e683970bad015606b80d900ad010e02780470082006404a80d701b6036404b85ab031a03742ba8459008a033402a85250086015e17d82f90bb60e642e64043808e036406b80410032025c066804f08b2025406e857501b616ac0c680550a4a0b5c022837b03ea07e402185db00360f3c12f8391072a175c0ab805f02fa16fc0d585c501d20d5c1b0811680ab06b40a8811c8087013c02380410032025406b80db01b2025c2d5818d05ae03742ba8459008a0dec06681b1087a04742b3815702a211fc2eb852505120e5c2e6401d809e011c0208019012a035c06d80d9012e16ac0c682d701ba15d422c804506f6033420f8319039200742ed82fb036210f42b3856908fe0474144828d02a217342eb83970a49007600c81c900820c6420f804f008e025406b80db01b2025c2d5818d01ba15d422c8045019a007417c85cd07260e642eb852502ae06b4543401d808a011c0208019012a025c00d81c90632107c02780d701b603642d582d708b20334549401b81b2037406b857505120a342e683930bad006602784590082011c022837b01ba035c06680d908120b5c0c683b30036024c17e85810242009418c8019003a0a2c02b805508fe07940a88567087e14941ca852c8033010406b80d9008e01141d9801b01260484012831901ba160417e804f08120b5c22c80cd00320a240ca40198082011c00d809301ae192406c804507660484012831905fa013c204818d05ae11641a6835103f2192c00c8043040201541c5823914e60cfa02ac0d701ba160406686550ab60a3402a404381ae011c02283b30082006c04982fd009e10240c682d70086193c10587b105de1e9a021c065010e0aac28984a28033035c325864901ba160416b834d06a2005c00c848f078a08fc2a6820b0a26193c03282aa803701141d980470082102406e80d90aee010c00e80190bf6006c17c82f705d217f4247805b0c01006e020804701ae03642e480dd0aee102402283b3024200940e9831b009e063416b8459019a006c1e285550aae11fc08e8289051a17f43038397072606e200dc0d901ba15dc02380410812010c00d85df008a055c0a8814f0c0e178c2f4838d00b1010e06b80d9008e01141d98121004a01042e4831b01ba15dc0278409031a0b5c22c837b019a019c0358607008607940a885e3072e)))) (q (q (ReplayFast.packedGroup 6 0x129c124415b858a056a079c19114fa25641ed8950812328dc51d844d06ea03d40798173027a29a404883c8832300fc0c8419987b6224a0cbc2a7093d064653e8191032b25b41ed895a8323011453e84eb028e063c08b819103260614537818c832725fc1ed8960832325c40c88a6f12e5064612783cb0186224204fc311013d063e4c083db12c506364c183db12c9062e4ba83db12b9051e0a3894e8313041c00a815988e629142638158830b09b4023402b849e00aa086c1270e0903fe128806080eb0b0c07f8a38808b01144b388e712be04344b78977044e0f6c4bd807508ea00e203ac96711ce004c086896f12ee089c4bc80751049056e1b0849f02f60a94203815b06ad0116022849082b70ca421384da808b011401f8966808b25dc086896f056a0114281815b11cd060e1608490821b0d7c4af83db0219020e1598a7709220fa41928083061a0bd2097c145025d0526178814882eb089c06b403b846e00ea088c943056a083c46f82250222207a0a3c3db128104ee12b806082130a9424882e5006e250a054c2b50921010e00b894107b6253c0a3893f021202a446f8005027624ac01e849f092225141538947128608b41bb804304da05cc534894c8277237c09d81828153042415a82c5058224ac4a281750151051e0c282b5058225142348a3b11be051c40f418586c225041ed894f11be001453d894b128e0c4427c845f030712444a1404381ea089c0214181858a01fa00ec01d0302289c1378a1c830309d41398a1482fb0f6c4e6407984da2972037c06f00f105e61ae84f6807708d401d40b5926a22c405a895c82ef097411a820c82e30acc01c416b855e0bc415140238076008c15f82a481b7127c16282a701b60a92096c50d0259057e43c80050fc105660b180f48157124453b82b505ca02aa0aac145017229ac27a40ad861e02b209ac46d06221424096c4f90411047e46c8a2104de28b2088c00b08a503e6083801101f1042e291810a8053055401440c3828a030a085c10b000e0392075c371023d025600880130129031e13784d480c7233c4618251101500e622083710222018c0df83e5032e031c01c844f034e10aa063c13500c7048c1b88441073a0a5c1f28111032e018c185812d00760ca421581bd018e03ac0b8412d8882103c1f2406386e2018c096415582f205dc01c406780ce12644c2413b82ea04ea0a7c41b075d04b61b8812c807b133c163835f093e28e401e814e8107109404140d9844e0364022414f85b2099a0a6c2b3041d052e00583a680fb01f40cc8404825f09d4090400380060026009800f00121f5a001c12f0fd2000c409412f801600143ec412b86be045e16082a501ff0a841118291064e0c2416c803a81a30944068409986b2026206ec27304a2091206dc2e51499036615a84b7040d035e127846a819b095c095839a8197041c0ac40c782be052a04cc44d06ea0f0a047c32b0195020e14e83e880df031c065406d802a28f2026c9e504a227d201ec32706120ab401d803d051d0126005809d010500b603c807f05be00b201fc2b300330a8400c804c8053006401440238032008a01ec019046100ee00c8352807300640ff4037844e2902019c01906be0c241608291025e088a016c193011d00ae1378244803709b41674019803600b400c8a6f00660d041a382f506f229f41af835103f20cfc108820f04ca05ac08f81f501ba07e406d8117005500ce53b8018805b0d040f8834703da047407f401b856600661a3835104c200b439487090036035c06c8767016a00642e6809d0e81006600d802d003200cc3948767016a1e9c38482550f5604e43c0800d019e123401c8037009209cc13787af14f21e9201cc01b074e0f9c01d4033805a1c2401c802d00361ca405a8766805b053c01686fd005a00cc128876c807300e40aa4033805a0c442868033062213e43b880af095a03343b5403388de1db2016c0190036035c06c80db02fa11b4255803f04a200cc016871f013a17342d7806f00da29f430983fd0be900b6128801b01ba035c06c80db016a00e42e68155007a027409c87470dd601d4112802c807f006c3a1872d013a00ee05a8099029a020a019c001090e00cc392871f0e5a28fc04e8733007e049c09140338036035c06c80b50072173401e809d0dd600cc39e403981ba035c06c80390b9a00d42c1403981ba035c06c803b007215d20bec01906f21bc40678a370e060d5c00d836106b21c0405c871682ab037406b80d90c66170401b857e81370dbc5394083816a026a00cc1ed03e206a41a0834705ea006200dc0830566020c00d824b0421020e0aa875700361d4c12886f8803705543ab81550e42006c3aa80a302fa0554390801b0eaa1d74231846b056a12443a9820301061be200dc34106a212fc13f801a82fb05f40c040ff85ea03fa0c0c1550ec20f6c3a8417d82aa05f43a7872100a61d7c13982450a12055437c800d08d905f60aa872106e60d440fc811f0df21cec005833f14f2028c3aa416b869a0d4411e4161858a0a920adc0130621056600a80e482af05a4034415581ae036c162807882a70acc24f4033802a037406d848f0002089425d84f1006505461b084ea829f004c00786f4829b0b940cd801882970cfc02983d8818f076403e80c682670a5c130405d8536017208ac133022a) (q (ReplayFast.packedGroup 6 0x217205dc03f140a02ec008824f0141030e1ed891a8177054451040b584a22802049c00d012604b203cc2ef002201e2058c1791325026e0bc809a800b00144d240a587b6286a04bc24f004901761b080d680970034008881c80330f6c5024005874600d4095898d113200140698097016100160958035113200144c6804b012e261c4cf8945134201744978019134620ac12a808e812f04740254005806a04ac0028097132a029444c40b1930e05144cf83a501ee0b940b0892e814b04ac188850d133e03744154097806a04ac002899f11320e941728a76809700d4020c12b0082269a002c8f1000a1fc2020c3db1319006e52c801a806b00d4020803f0095010601a889d013226aa01ac041012e00d40cf40978082025c02080b509aa089c4d4406b802623d2020c06b007e0102035c0bb08220de403587830efe262c4a18997133202c4010c26d0042135418884c901ee29740f982c9045214f41b4814305d60b9c052406b833e00ec1bc82b31506127c4c4893100d6226a05dc19f010502e600588f4816b09b413a889a81632a0c4c2407d86c205ec162807c81370f6c4d7409584ea1352048c3db1451023e1e580c2811b003c00588fe802f003c00b40878026003c40b408587b62832041c98f00ff0f6c4d6407191660f6c468406f90a2002c4874065909a002c485405b91ee002c419404b9336004c47940438086225c00888788087005400988728083021c04a8035102500f63b282730a1a14f40a78536801300240af4035802a0212003c0df000d00ce45083db115900b61ed89de8047089c0904021862214f4281826d013e28d452e84d5050e0c5417382c90576116c22a83a8803f093c04f4017862214341288131097212b2003c03b003e008400f8023000e010c23984c7005a00fc00b8886805b11cc263804b00660c4427c8473097a00e41538207095a089c12588b5024605a40864023803e008400f8007005a067c01a849f056629d4462401982ee05ac00c82ad004500d6003801f062213e40cf8033093e0a9c0298207044e2352019c1350402234c01e8107008100b643e88cd01f222ca010c00d00222002003c01f000e00ca00bc8af00b62302003c035000e041400b802d08e612f4263804b00ca001c08280cf07a6221445a82c100421244457404b90e221dc02d887e808721f444588cd011a22ca016ca3905860bcc150806f005a11ec0f5808e808311cc25e813500ca22da01ec879026a220201ac8b1000e012a019c01f00661f8c3ed87df0fca023401e87dc8067007c01988b110f603e4464401f806a007c0068011000e1f5a00fc043006a007c04c8041009704140ac4041819e28dc020805b01f21fac01e87e6808304043fe401f808602640678a37009601041ba8071074205cc0708473097a117409380cf146e13f409e810b02ce0f4c092808313c2007c41f407194f227b2020c041019e0f4c4fd803f13ce007c423404b806a012c3fc8a790fe5012e07d87f6808700d4021807f019e012c03881050122045a03fc03500fe010e02180cf08e628dc25e8071020a0194489891d007a016c46e40718ffe03e43f6404380e20e8c239804313d501c608487f4806b00d4008800d002a00fc409405d84e6055201ac05d006a02640678a37013601c401980b100b603e446d40b194ea2872038c0cf146e0c4428680b90a6e0344172807081370c441d383d70a1a0b1424f8a75054a0a9c1728537006624640ab885a80bb00d402e8075801a004440b405d80ba012c53a811680bb033c51b805d006624e402d8a1480bb29d402e8a1901f6285202ec35f00e900d601a805d0132240c008807f819e012c03f409984de067201ac03500bb00340088810806b00cc01a40438222026c4fb403593da041c3cb879506f2104406784730086291451b84bd13de13f407a80e3107e04f40a0813f02e605fc093812902ca04942b5819b018a060405a80b101aa00d4226809900ba1622019c071058202ec01982a0822f289c07c892080ff27cc4fb81070121012e067848d04ea051403580fb023207cc025807f1279044625e89f513e6041c059c1fb108101fe0b982b5016601fa084c04113ed034e47880131329017e02f84ac81230d6404840d1927603ec444404393da03ec4584041800e0414069403b8076035c1af818b008a0d640c681470082061401f81948083064c01dc04501ae00ec021804101a20d8408b40d186b20d841af895512ae089c13680d11041010602280d70076010c1af83590082042401f80f911c5042601f895a80830424088818511d602340b4892d032e0102088c0f911c904264b2818512b9010e02280d70076010c4b488e900220d7c4b8835912fa291c125809e80870d7c01d835912fa25c41368015033900ee4a4810912860d7c4a280430fde0acc088829f041e0bcc178803a821325241af894506c224fc1138359129a09b410b85030eca250408482c5125602e44464117807e254a079c49101e629da06bc0d714fa060c08b8045029a0894523824b031611ac0cc411781ae060c022888f128225744708011029a089406340f3856a0b9452a40d781e606540798045022e064c11384eb031e035c0cc888e804b09b40124117822e062a0d0c377042e0a9c27f82a30a1212120cfc26d033903ce08e80f2833b07cc2538a5c8323) (ReplayFast.packedGroup 6 0xfc00488af00ba22d201bc00300660d84076807c806700cc010c11d004200b4453812b114a228c0798a75115500860168875114e04ac4528013033e04d40104031938e20dc4e8813b139d00be017803101160572016c007004f000c0024025800626540038a048047003c009880e804322a402988aa803f0154095803f003e26c400f89b5137226cc4db802504a220c200fc12b003b007c00e89d2803f007400f8021138e05c44de89cf044e005404a88a68043007401f89bd13a2271c4e7822711f605a40668836803f039c00ec01d003e272c010802302e2270a011c01513b2089c24782511075008600f89cb004200fc4e1402193ba093c00a848f044e276200fc01d003e008c01081711375008600e801f0046005401082511069008e0b8826d0046011c06f803b00720a9c47b816900d220ca011c26d137e014441c401f803e00fc4dd80151392093c010c0a11149007e01080f304da104406f803b003e270402389d6803f037c00f809704da24cc3c5878900ce029a00fc9bf002a007a010c15304da127c0b082a705ca092428284f30a62008401b806d13ad00864e089bf079612c40608832803b00b40be826d07b623f400dc01103390066025804280070064001800d82e2002a001c003001a240c1ed8922801b04ac00c803f0016006c00180c300360064001803f00160f6c4948911110601dc006401b80062044480803f11fe0234128801b09c6241200dc26f10ed006609580030032247448980030032240c48f83db124601d41e5887d04ea051401183630152242200cc12b000600fc00c881b122e243407f8924803300fc0018019120e2054041824f122a29bc06d891911b62394064887a8033000c00c8a6f04aa006c188809f09f2243c057892680370954007806500de023c43c4019902620640ba8800800704ac001401784de140c28681910435000e001801710aa00fc4fe80190016285c12b808106f228545368045143202741e580e90ff6045416580ad0c2d006600d80170006029200bc01d003200fc001800b002e215c42c8a75049e216c0478806803b006401f8003001621240498a0113fe29d4501808f1179006601f801b000600641ed801710b9006e001803f107e27ac00b89e08007000c010801b007e002c0438a75008a0204188850309f2009c020809d00920134512801d04ae02b4308404d80c201cc1a18062809328ac0398a268083217c43083431011006e010801b007e000c04383db10c601045144021807e000c53780211416002c504884b140e022445f4021800600fc50683db0037000c01f89e3010e01744f94003807e000c00d800b00a60f6c03b8021002e0f6c0cf886e80430f6c0cf8a12803700fc046801b0042005c423826d0092210a00dc03f011a000c010800b003627a2010c0530005002e09c80eb029204cc0914003809a00fc001807b00160084128809f00c229bc518402194de067c507400b80f6002c43587110e260f6c413802110c9002e1d1809a8007000c005804d007e04d412a800b0622143412382e5013e29bc0058161126e25ac26484650155000e026800300260f6c1278311013e13e403f4003809a00fc0018a6f033e2142001ca6f10a209b4001824d04a6208c3858707109a201409780b7079608ac0a28363017e02f415d400394de21441368003022a214404082cb109a009c201404d807e02d405c89e5009a01844fc40b9807e02d404683110a1a112c5378186816b0234422883d0966123c11388428163014c4fb408988e2051404440ab80160f52043c0870016212a04dca6f10d5006e4f3801b12b5024e12a80b481170d24045406980d2052a046c08d1022004c41e408984ea03c2041c00f0016241a03fc08314ea21ac03f8866810721a4436807f849e02ba03aca75124101a61eb806880d704ac53789ee80bf094406d4051801e094408d805f0a1a014202cc3430a0213b202ac0df0001010608d8056800b01040958a6f000901461728242808329bc01a402b918e017446b400d84de0122000c001001a263c01588950082264401a81750161012611381a08057000400688950082262c055898e801b0004015800d00a100ae1ed802b00020154006806b00b100ae000800d00aa010401d8035062201fc28680490056026a024c99d0092265a02ec31100af13e428180d880ab003402080010156020a021c0b9105d0036020800114ea00d2000c00d000200fc021400d8002004400680151026010405580750001013e1ed891080030474000804f117600fc45788b3111e296417781311005013e1b084eb007e000408e805507b6234409a88d880030544000803f009e279402089f5018e089c4fc404f807e0004020811d00ae11cc18884bd0a061434027802b068627ca02bc04113c627a41378a5d05de0172027c04f0056015c4fb404f93c609bc225883c800300041ed804104260474516811f0339000604483db0082047418880010a061434015809301fa040c0278a28812728bc1a18a2881130f6c01f8089023a2842044c03f07b602ec1ed81690112024a05dc11d1221024e08e885280af21040fd810301f9012613782ce80830474020812b00ae22c408e883f13d627c44ae82ef120201240ad893480af04ac08e8057023a04ac1ed80a5123605a401f8a050176288c0bc8a210126))) (q (q (ReplayFast.packedGroup 4 0x2341ed800a801b00340078013003a007c00080070121007e00a800100ae13643b280cb02c613ba00ec00f00260004003803f0109004e000800f003a004c4fa800d007e278c4f9810700ae1364059401d8022240a009c00f007e004c4f18001001a02c44f9810700b222ca009c03f0002003c00383db141a0624514400f804e0002006c12b13d60004001899f000e0292005c001005a2442004c3db143d0006000801f001100060008009807e04ac0058009139223e44dd801300550026005812b136600340298008801b04ac00589b3001a0072005ca6f001e002c01f802300b6067a011c00b0046067a007c83b001600fc4e18251001e028c019402b826a002a00ec3db0055002600e8008805700fc01589c4805f094428684f9026212e41bf402b8056004c47e402b82562734188805713b500a6003812b0185008601f88fe803f043c00f80ef02de043c1b08028803f0d8409b802880330064188400b936a002c01f89bc801704ac100801f13120f6c4ea800b0061007e4da801f14ea039a004c035130d0016537800900560084002802f117621dc03c88b8805f0004019800500420f6c44180f911ad00ae01080708013000c019803700120e0c27d811302da00ba004c0210256002446583db11610026010803f001200e41ed802a8073) (ReplayFast.packedGroup 3 0x24007800d002e007418880110041002e004800f001a005c000800700060f6c00c40098012002c0008029001d0026007800b0002001c012812b00110096007800b02d200440008007001a04ac08380e509b20f6c01f8025005e2172005c00b001e003409589351202004401f89e100be20fa005c03f001600040078007001a04ac009801f09920c4408380170011007e1ed8001001e001c09588c71196007c46b4013802600fc4578023003a22da011c12b1162003c0068053116a061445c40138002003c003800d0256004c4f889ed020e01ac0a2803d09d90076006800b0269004e0068099001700fc0078011002a)) (q (ReplayFast.packedGroup 1 0x601f80130002003c003804f001a0024001826f0036003a001c003007e001445b8023115d001601f801e8007000400180090016001401d400b8016) (ReplayFast.packedGroup 0 0x4800f001a000c00080150131)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15724 : (runProg 6 (evenMask 217) (s15724,get4 s15724 0) p15724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h69 h74 h85 h89 h105 h114 h116 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s15724 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R Z6884 u70 70) u71 71) u74 74),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1712,Z7736,Z1712,Z1712⟩,(R u123 (R Z3047 u121 121) 123),Z5141⟩,⟨⟨Z567,(R (R Z7048 u71 71) u74 74),Z567,Z567⟩,(R Z2028 u71 71),Z3339,Z5427⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z7239 u74 74) u89 89),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,(R u48 Z2361 48),Z3649,(R Z6050 u70 70)⟩,⟨⟨(R u32 Z1419 32),(R Z7482 u77 77),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2750,Z4773,Z6362⟩⟩,⟨⟨⟨(R Z165 u3 3),(R (R Z6933 u70 70) u77 77),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R (R Z1815 u67 67) u97 97),Z7790,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,(R u57 Z3124 57),Z5173⟩,⟨⟨Z678,(R (R Z7096 u71 71) u89 89),Z678,Z678⟩,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z3432,Z5624⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),(R (R Z7268 u74 74) u101 101),(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,(R u48 Z2410 48),Z3758,(R Z6106 u71 71)⟩,⟨⟨Z1482,(R Z7533 u116 116),Z1482,Z1482⟩,(R Z2786 u114 114),Z4874,(R Z6516 u89 89)⟩⟩,⟨⟨⟨Z308,(R (R (R Z6984 u70 70) u89 89) u101 101),Z308,Z308⟩,Z1873,(R u122 Z3189 122),Z5236⟩,⟨⟨Z748,(R (R Z7131 u71 71) u116 116),Z748,Z748⟩,(R u123 (R u105 Z2229 105) 123),Z3498,Z5749⟩,⟨⟨Z1165,(R (R Z7400 u77 77) u89 89),Z1165,Z1165⟩,(R u112 Z2476 112),Z3829,(R Z6194 u74 74)⟩,⟨⟨(R u96 Z1558 96),Z7592,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2833,Z5058,(R Z6612 u101 101)⟩⟩,⟨⟨⟨Z470,(R (R Z7012 u70 70) u101 101),Z470,Z470⟩,(R (R Z1972 u70 70) u101 101),(R u112 (R u96 Z3309 96) 112),Z5287⟩,⟨⟨(R Z904 u17 17),(R (R (R Z7191 u74 74) u77 77) u89 89),(R Z904 u17 17),(R Z904 u17 17)⟩,(R u112 Z2286 112),Z3595,Z5871⟩,⟨⟨(R u96 Z1247 96),(R (R (R Z7438 u77 77) u89 89) u116 116),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u123 (R u113 Z2616 113) 123),Z3875,Z6290⟩,⟨⟨(R u32 Z1629 32),(R Z7688 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u122 Z2988 122),Z5083,(R Z6738 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z6893 u70 70) u71 71) u101 101),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7743 u101 101),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R (R Z3075 u58 58) u59 59),Z5145⟩,⟨⟨(R Z612 u74 74),(R Z7059 u71 71),(R Z612 u74 74),(R Z612 u74 74)⟩,(R u48 Z2045 48),Z3375,Z5473⟩,⟨⟨Z999,(R (R Z7249 u74 74) u101 101),Z999,Z999⟩,(R u112 Z2375 112),Z3665,(R Z6062 u70 70)⟩,⟨⟨(R u32 Z1430 32),(R Z7493 u101 101),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R (R Z2759 u50 50) u53 53),Z4783,Z6409⟩⟩,⟨⟨⟨Z187,(R Z6949 u70 70),Z187,Z187⟩,⟨Z1824,(R (R Z7807 u101 101) u116 116),Z1824,Z1824⟩,(R Z3152 u121 121),Z5185⟩,⟨⟨Z695,(R Z7102 u71 71),Z695,Z695⟩,(R (R Z2159 u41 41) u58 58),Z3439,Z5679⟩,⟨⟨Z1112,(R (R Z7282 u74 74) u116 116),Z1112,Z1112⟩,(R u112 Z2430 112),Z3762,(R Z6130 u71 71)⟩,⟨⟨(R (R Z1515 u77 77) u89 89),(R (R Z7540 u101 101) u116 116),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R (R Z2808 u51 51) u53 53),Z4900,(R Z6548 u116 116)⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R Z6992 u70 70),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z3234 u59 59),Z5258⟩,⟨⟨(R Z773 u77 77),(R (R Z7139 u71 71) u116 116),(R Z773 u77 77),(R Z773 u77 77)⟩,(R u48 Z2247 48),Z3506,Z5794⟩,⟨⟨(R u85 Z1185 85),(R (R Z7405 u77 77) u116 116),(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R u112 Z2481 112),Z3854,(R Z6216 u74 74)⟩,⟨⟨(R u32 Z1576 32),Z7600,(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2839,Z5062,(R Z6656 u116 116)⟩⟩,⟨⟨⟨(R Z484 u9 9),(R (R Z7026 u70 70) u116 116),(R Z484 u9 9),(R Z484 u9 9)⟩,(R Z1976 u70 70),Z3319,Z5298⟩,⟨⟨Z920,(R (R (R Z7196 u74 74) u77 77) u116 116),Z920,Z920⟩,Z2305,Z3616,(R Z5956 u70 70)⟩,⟨⟨Z1315,(R (R Z7447 u77 77) u116 116),Z1315,Z1315⟩,Z2647,Z3879,(R Z6312 u77 77)⟩,⟨⟨(R u32 Z1642 32),(R Z7696 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122),Z5104,(R Z6754 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R Z6906 u70 70) u74 74) u89 89),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z7762,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,Z3105,Z5157⟩,⟨⟨Z621,(R (R Z7073 u71 71) u77 77),Z621,Z621⟩,(R u112 Z2061 112),Z3388,Z5505⟩,⟨⟨Z1017,(R Z7256 u74 74),Z1017,Z1017⟩,(R u112 Z2385 112),Z3677,(R Z6081 u70 70)⟩,⟨⟨(R u96 Z1444 96),(R (R Z7516 u89 89) u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2769,Z4822,Z6436⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z6960 u70 70) u89 89),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1846,(R Z7833 u116 116),Z1846,Z1846⟩,(R Z3157 u121 121),Z5211⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R (R Z7119 u71 71) u89 89),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,(R u122 (R u105 Z2168 105) 122),Z3452,Z5720⟩,⟨⟨Z1121,(R Z7312 u101 101),Z1121,Z1121⟩,(R u48 Z2461 48),Z3810,(R (R Z6146 u71 71) u116 116)⟩,⟨⟨(R u32 Z1523 32),(R Z7578 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2818,Z4916,Z6566⟩⟩,⟨⟨⟨Z359,(R Z6997 u70 70),Z359,Z359⟩,Z1931,Z3261,Z5262⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7151 u71 71) u101 101),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2255 48),Z3531,Z5828⟩,⟨⟨(R u32 Z1215 32),(R (R Z7412 u77 77) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2485 112),Z3861,(R Z6250 u89 89)⟩,⟨⟨(R u32 Z1581 32),(R Z7607 u101 101),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2866,Z5066,Z6688⟩⟩,⟨⟨⟨Z522,(R (R Z7037 u71 71) u74 74),Z522,Z522⟩,Z1992,Z3325,Z5306⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z7206 u74 74),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,(R u105 Z2327 105),Z3620,(R (R Z6030 u70 70) u71 71)⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R (R Z7455 u77 77) u116 116),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u113 Z2712 113),Z3885,(R (R Z6326 u77 77) u116 116)⟩,⟨⟨(R u96 Z1650 96),(R Z7704 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u123 Z3032 123),Z5122,Z6797⟩⟩⟩,⟨⟨⟨⟨Z152,(R (R (R Z6911 u70 70) u74 74) u116 116),Z152,Z152⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7772 u101 101),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z3115,Z5163⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z7086 u71 71),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,(R u112 Z2074 112),Z3397,Z5561⟩,⟨⟨(R Z1040 u116 116),(R Z7261 u74 74),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u48 Z2404 48),Z3716,(R Z6088 u70 70)⟩,⟨⟨(R u96 Z1458 96),(R Z7525 u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2780,Z4851,(R Z6500 u89 89)⟩⟩,⟨⟨⟨Z263,(R (R Z6965 u70 70) u116 116),Z263,Z263⟩,(R Z1865 u116 116),(R Z3180 u58 58),Z5227⟩,⟨⟨Z737,(R (R Z7124 u71 71) u89 89),Z737,Z737⟩,Z2207,Z3465,Z5743⟩,⟨⟨(R u85 Z1128 85),(R Z7362 u101 101),(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R u48 Z2467 48),Z3823,(R Z6168 u71 71)⟩,⟨⟨(R u32 Z1534 32),(R Z7584 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2827,Z5007,Z6598⟩⟩,⟨⟨⟨Z378,(R Z7004 u70 70),Z378,Z378⟩,Z1948,(R u48 (R u32 Z3283 32) 48),Z5266⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7166 u71 71),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2269 112),Z3555,Z5849⟩,⟨⟨(R u96 Z1229 96),(R Z7422 u77 77),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u123 (R u113 Z2612 113) 123),Z3866,(R Z6270 u116 116)⟩,⟨⟨(R u96 Z1604 96),(R Z7619 u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z2892 u116 116),Z5070,(R Z6721 u70 70)⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z7043 u71 71) u74 74),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R Z2024 u101 101),Z3331,Z5368⟩,⟨⟨Z967,(R Z7218 u74 74),Z967,Z967⟩,(R u48 Z2350 48),Z3641,(R Z6038 u70 70)⟩,⟨⟨(R u123 Z1404 123),(R (R Z7463 u77 77) u101 101),(R u123 Z1404 123),(R u123 Z1404 123)⟩,(R u113 (R u85 Z2725 85) 113),Z4759,(R Z6336 u77 77)⟩,⟨⟨(R u96 Z1655 96),(R (R Z7718 u89 89) u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u123 Z3043 123),Z5137,(R Z6835 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z6890 u70 70) u71 71) u89 89),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1727,Z7737,Z1727,Z1727⟩,(R u123 (R Z3048 u121 121) 123),Z5142⟩,⟨⟨Z588,(R (R Z7052 u71 71) u74 74),Z588,Z588⟩,(R (R Z2029 u71 71) u101 101),Z3351,Z5429⟩,⟨⟨Z989,(R (R (R Z7240 u74 74) u89 89) u101 101),Z989,Z989⟩,(R u48 Z2362 48),Z3651,(R (R Z6058 u70 70) u89 89)⟩,⟨⟨(R u32 Z1420 32),(R Z7485 u77 77),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2754,Z4775,Z6363⟩⟩,⟨⟨⟨Z184,(R (R Z6936 u70 70) u77 77),Z184,Z184⟩,⟨(R (R Z1817 u67 67) u97 97),Z7793,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z3133,Z5178⟩,⟨⟨Z679,(R Z7097 u71 71),Z679,Z679⟩,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z3433,Z5649⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),(R (R Z7271 u74 74) u101 101),(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,(R u48 Z2411 48),Z3759,(R (R Z6110 u71 71) u77 77)⟩,⟨⟨Z1485,Z7534,Z1485,Z1485⟩,Z2787,Z4875,(R Z6520 u89 89)⟩⟩,⟨⟨⟨Z309,(R (R (R Z6986 u70 70) u89 89) u116 116),Z309,Z309⟩,(R (R Z1893 u5 5) u33 33),Z3208,Z5242⟩,⟨⟨Z749,(R Z7132 u71 71),Z749,Z749⟩,(R u105 Z2230 105),Z3500,Z5760⟩,⟨⟨Z1166,(R Z7401 u77 77),Z1166,Z1166⟩,(R u112 Z2478 112),Z3830,(R (R Z6202 u74 74) u101 101)⟩,⟨⟨(R u32 Z1573 32),Z7593,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2835,Z5059,(R Z6616 u101 101)⟩⟩,⟨⟨⟨Z471,(R (R Z7015 u70 70) u101 101),Z471,Z471⟩,(R (R Z1973 u70 70) u101 101),(R u112 (R u96 Z3310 96) 112),Z5288⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z7192 u74 74) u77 77),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,(R u112 Z2287 112),Z3613,(R Z5879 u70 70)⟩,⟨⟨(R u57 Z1258 57),(R (R Z7439 u77 77) u89 89),(R u57 Z1258 57),(R u57 Z1258 57)⟩,(R u113 Z2617 113),Z3876,(R (R Z6306 u77 77) u89 89)⟩,⟨⟨(R u32 Z1632 32),(R (R Z7689 u89 89) u101 101),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u122 Z2991 122),Z5091,(R Z6739 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6896 u70 70) u71 71),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1749,(R Z7744 u101 101),Z1749,Z1749⟩,(R Z3077 u59 59),Z5146⟩,⟨⟨(R Z614 u74 74),(R (R Z7060 u71 71) u101 101),(R Z614 u74 74),(R Z614 u74 74)⟩,(R u48 Z2048 48),Z3378,Z5480⟩,⟨⟨Z1005,(R (R Z7251 u74 74) u116 116),Z1005,Z1005⟩,(R u112 Z2376 112),Z3668,(R Z6063 u70 70)⟩,⟨⟨(R u32 Z1431 32),(R Z7512 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2763,Z4817,Z6411⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6950 u70 70),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1826,(R Z7808 u101 101),Z1826,Z1826⟩,(R Z3153 u121 121),Z5186⟩,⟨⟨Z697,(R Z7103 u71 71),Z697,Z697⟩,(R Z2162 u58 58),Z3445,Z5704⟩,⟨⟨Z1114,(R Z7293 u77 77),Z1114,Z1114⟩,(R u112 Z2431 112),Z3763,(R Z6136 u71 71)⟩,⟨⟨(R u32 Z1520 32),(R Z7542 u101 101),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R (R Z2809 u51 51) u53 53),Z4904,Z6550⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z6993 u70 70) u101 101),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,Z1924,Z3235,Z5259⟩,⟨⟨(R (R Z774 u71 71) u77 77),(R Z7144 u71 71),(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,(R u48 Z2248 48),Z3510,Z5813⟩,⟨⟨(R u85 Z1187 85),(R Z7406 u77 77),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u112 Z2482 112),Z3858,(R Z6220 u74 74)⟩,⟨⟨(R u32 Z1578 32),Z7601,(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2841,Z5063,(R Z6670 u116 116)⟩⟩,⟨⟨⟨Z512,(R Z7027 u70 70),Z512,Z512⟩,Z1977,Z3320,Z5303⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z7198 u74 74) u77 77),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,Z2310,Z3617,(R Z5962 u74 74)⟩,⟨⟨(R Z1333 u58 58),(R Z7449 u77 77),(R Z1333 u58 58),(R Z1333 u58 58)⟩,Z2648,Z3880,(R Z6314 u77 77)⟩,⟨⟨(R u96 Z1644 96),(R (R Z7697 u89 89) u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u122 (R Z2998 u114 114) 122),Z5107,(R Z6755 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z6907 u70 70) u74 74),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1765,Z7765,Z1765,Z1765⟩,(R u57 Z3106 57),Z5159⟩,⟨⟨Z622,(R (R Z7081 u71 71) u77 77),Z622,Z622⟩,(R u112 Z2064 112),Z3392,Z5508⟩,⟨⟨Z1018,(R (R Z7257 u74 74) u101 101),Z1018,Z1018⟩,(R u112 Z2387 112),Z3708,(R Z6083 u70 70)⟩,⟨⟨(R u96 Z1445 96),(R Z7517 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2774,Z4825,Z6446⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z6961 u70 70),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1853,Z3158,Z5213⟩,⟨⟨Z724,(R (R (R Z7120 u71 71) u89 89) u101 101),Z724,Z724⟩,(R u122 (R u105 Z2170 105) 122),Z3456,Z5727⟩,⟨⟨(R u85 Z1122 85),Z7322,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u48 Z2462 48),Z3816,(R Z6150 u71 71)⟩,⟨⟨(R u32 Z1531 32),(R Z7579 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2819,Z4926,Z6568⟩⟩,⟨⟨⟨Z372,(R Z7000 u70 70),Z372,Z372⟩,Z1932,Z3264,Z5263⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7158 u71 71) u116 116),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2259 48),Z3533,Z5830⟩,⟨⟨(R u32 Z1218 32),(R Z7413 u77 77),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2487 112),Z3862,Z6254⟩,⟨⟨(R u32 Z1582 32),(R Z7608 u101 101),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2888 u116 116),Z5067,Z6698⟩⟩,⟨⟨⟨Z531,(R (R Z7039 u71 71) u74 74),Z531,Z531⟩,Z1993,Z3326,Z5308⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7211 u74 74),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u105 Z2333 105),Z3632,(R (R Z6032 u70 70) u71 71)⟩,⟨⟨Z1360,(R Z7457 u77 77),Z1360,Z1360⟩,(R u113 (R u85 Z2714 85) 113),Z3886,(R (R Z6328 u77 77) u116 116)⟩,⟨⟨(R u96 Z1651 96),(R (R (R Z7706 u89 89) u101 101) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u123 Z3034 123),Z5127,(R Z6830 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z6912 u70 70) u74 74),Z158,Z158⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7775 u101 101),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u57 Z3117 57),Z5164⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R Z7087 u71 71) u101 101),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,(R u112 Z2076 112),Z3399,Z5582⟩,⟨⟨(R Z1041 u116 116),(R Z7264 u74 74),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u48 Z2405 48),Z3719,(R Z6098 u70 70)⟩,⟨⟨Z1466,Z7527,Z1466,Z1466⟩,(R Z2781 u114 114),Z4854,(R (R Z6504 u89 89) u101 101)⟩⟩,⟨⟨⟨Z267,(R Z6967 u70 70),Z267,Z267⟩,Z1866,(R Z3181 u58 58),Z5230⟩,⟨⟨Z738,(R (R Z7127 u71 71) u89 89),Z738,Z738⟩,(R (R Z2212 u41 41) u59 59),Z3488,Z5744⟩,⟨⟨(R Z1147 u70 70),(R Z7364 u116 116),(R Z1147 u70 70),(R Z1147 u70 70)⟩,(R u48 Z2471 48),Z3824,(R Z6170 u74 74)⟩,⟨⟨(R u32 Z1535 32),Z7588,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2828,Z5028,Z6600⟩⟩,⟨⟨⟨Z379,(R Z7005 u70 70),Z379,Z379⟩,Z1950,(R u48 (R u32 Z3284 32) 48),Z5267⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7179 u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2273 112),Z3564,Z5859⟩,⟨⟨(R u96 Z1232 96),(R (R Z7434 u77 77) u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u113 Z2613 113),Z3868,(R Z6272 u116 116)⟩,⟨⟨(R u96 Z1607 96),(R Z7622 u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u57 (R u49 Z2911 49) 57),Z5071,(R (R Z6731 u71 71) u74 74)⟩⟩,⟨⟨⟨(R Z561 u73 73),(R (R Z7044 u71 71) u74 74),(R Z561 u73 73),(R Z561 u73 73)⟩,(R (R Z2025 u71 71) u101 101),Z3333,Z5381⟩,⟨⟨Z969,(R (R Z7219 u74 74) u101 101),Z969,Z969⟩,(R u48 Z2351 48),Z3642,(R Z6040 u70 70)⟩,⟨⟨(R u123 Z1406 123),(R (R Z7467 u77 77) u101 101),(R u123 Z1406 123),(R u123 Z1406 123)⟩,Z2734,Z4760,(R Z6346 u77 77)⟩,⟨⟨(R u96 Z1656 96),(R (R Z7719 u89 89) u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u123 Z3044 123),Z5138,(R Z6848 u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6891 u70 70) u71 71),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1735 u33 33) u50 50),Z7740,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R u123 (R Z3049 u121 121) 123),Z5143⟩,⟨⟨Z590,(R (R Z7057 u71 71) u89 89),Z590,Z590⟩,(R u48 Z2039 48),Z3352,Z5453⟩,⟨⟨Z992,(R (R (R Z7242 u74 74) u89 89) u116 116),Z992,Z992⟩,(R u48 Z2363 48),Z3661,(R (R Z6060 u70 70) u89 89)⟩,⟨⟨(R u32 Z1425 32),Z7491,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R (R Z2755 u50 50) u53 53),Z4779,(R Z6380 u116 116)⟩⟩,⟨⟨⟨Z185,(R (R (R Z6938 u70 70) u77 77) u101 101),Z185,Z185⟩,⟨Z1818,(R (R Z7803 u101 101) u116 116),Z1818,Z1818⟩,Z3141,Z5183⟩,⟨⟨Z680,(R Z7098 u71 71),Z680,Z680⟩,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z3434,Z5658⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),(R (R Z7278 u74 74) u116 116),(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,(R u112 Z2428 112),Z3760,(R Z6114 u71 71)⟩,⟨⟨(R Z1490 u21 21),Z7535,(R Z1490 u21 21),(R Z1490 u21 21)⟩,Z2795,Z4878,Z6534⟩⟩,⟨⟨⟨Z310,(R (R Z6987 u70 70) u89 89),Z310,Z310⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3211,Z5247⟩,⟨⟨(R (R Z771 u71 71) u77 77),(R Z7133 u71 71),(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,(R u123 (R u105 Z2231 105) 123),Z3501,Z5785⟩,⟨⟨Z1167,(R Z7402 u77 77),Z1167,Z1167⟩,(R u112 Z2479 112),Z3831,(R (R Z6212 u74 74) u116 116)⟩,⟨⟨(R u32 Z1574 32),Z7596,(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2837,Z5060,(R Z6626 u101 101)⟩⟩,⟨⟨⟨Z472,(R (R Z7022 u70 70) u116 116),Z472,Z472⟩,(R (R Z1974 u70 70) u101 101),Z3317,Z5291⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R (R Z7193 u74 74) u77 77),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,Z2295,Z3614,(R Z5887 u74 74)⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R (R Z7440 u77 77) u89 89),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,Z2645,Z3877,(R (R Z6308 u77 77) u89 89)⟩,⟨⟨(R u32 Z1633 32),(R Z7692 u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z5097,(R (R Z6742 u71 71) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6903 u70 70) u74 74),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z7747 u101 101),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R Z3078 u58 58),Z5147⟩,⟨⟨Z616,(R (R Z7068 u71 71) u77 77),Z616,Z616⟩,(R u48 Z2050 48),Z3384,Z5483⟩,⟨⟨Z1015,(R Z7252 u74 74),Z1015,Z1015⟩,(R u112 Z2377 112),Z3670,(R (R Z6072 u70 70) u101 101)⟩,⟨⟨(R u32 Z1432 32),(R Z7513 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2764,Z4818,(R Z6420 u101 101)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z6951 u70 70) u101 101),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1828,(R Z7811 u101 101),Z1828,Z1828⟩,(R Z3154 u121 121),Z5189⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u77 77),(R Z7106 u71 71),(R (R (R Z719 u70 70) u74 74) u77 77),(R (R (R Z719 u70 70) u74 74) u77 77)⟩,(R u105 Z2164 105),Z3446,Z5706⟩,⟨⟨Z1115,(R Z7303 u77 77),Z1115,Z1115⟩,(R u48 Z2456 48),Z3764,(R (R Z6138 u71 71) u101 101)⟩,⟨⟨(R u32 Z1521 32),(R Z7545 u101 101),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R (R Z2810 u51 51) u53 53),Z4910,Z6552⟩⟩,⟨⟨⟨Z354,(R (R Z6995 u70 70) u116 116),Z354,Z354⟩,Z1927,(R u123 Z3248 123),Z5260⟩,⟨⟨Z777,(R (R (R Z7146 u71 71) u101 101) u116 116),Z777,Z777⟩,(R u48 Z2249 48),Z3512,Z5815⟩,⟨⟨(R Z1199 u71 71),(R Z7407 u77 77),(R Z1199 u71 71),(R Z1199 u71 71)⟩,(R u112 Z2483 112),Z3859,(R Z6230 u74 74)⟩,⟨⟨(R u32 Z1579 32),Z7604,(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2864,Z5064,(R Z6672 u116 116)⟩⟩,⟨⟨⟨Z518,(R Z7030 u70 70),Z518,Z518⟩,Z1989,Z3321,Z5304⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z7202 u74 74),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,Z2311,Z3618,Z6012⟩,⟨⟨(R u122 Z1348 122),(R Z7452 u77 77),(R u122 Z1348 122),(R u122 Z1348 122)⟩,(R (R Z2651 u50 50) u51 51),Z3881,(R (R Z6318 u77 77) u101 101)⟩,⟨⟨(R u96 Z1646 96),(R (R Z7699 u89 89) u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u123 Z3030 123),Z5110,(R (R Z6756 u74 74) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z6908 u70 70) u74 74),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7770 u101 101) u116 116),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z3108,Z5160⟩,⟨⟨Z628,(R (R Z7084 u71 71) u89 89),Z628,Z628⟩,(R u112 Z2067 112),Z3394,Z5537⟩,⟨⟨Z1027,(R (R Z7259 u74 74) u116 116),Z1027,Z1027⟩,(R u48 Z2402 48),Z3710,(R Z6084 u70 70)⟩,⟨⟨(R u96 Z1450 96),Z7522,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2775,Z4848,(R Z6497 u89 89)⟩⟩,⟨⟨⟨Z261,(R Z6962 u70 70),Z261,Z261⟩,Z1857,Z3167,Z5217⟩,⟨⟨Z735,(R (R (R Z7122 u71 71) u89 89) u116 116),Z735,Z735⟩,Z2189,Z3460,Z5733⟩,⟨⟨(R u85 Z1125 85),(R Z7344 u89 89),(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u48 Z2465 48),Z3818,(R Z6152 u71 71)⟩,⟨⟨(R u32 Z1532 32),(R (R Z7580 u89 89) u101 101),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2821,Z4932,(R Z6572 u101 101)⟩⟩,⟨⟨⟨Z374,(R (R Z7001 u70 70) u101 101),Z374,Z374⟩,Z1934,(R u48 (R u32 Z3274 32) 48),Z5264⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7159 u71 71) u116 116),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2260 48),Z3534,Z5831⟩,⟨⟨(R u32 Z1219 32),(R Z7414 u77 77),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u113 Z2511 113),Z3863,Z6258⟩,⟨⟨(R u96 Z1601 96),(R Z7611 u101 101),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2890,Z5068,Z6700⟩⟩,⟨⟨⟨Z545,(R (R Z7040 u71 71) u74 74),Z545,Z545⟩,Z1996,Z3327,Z5309⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7214 u74 74),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R (R Z2345 u77 77) u101 101),Z3633,(R (R Z6034 u70 70) u74 74)⟩,⟨⟨Z1374,(R Z7460 u77 77),Z1374,Z1374⟩,(R u113 Z2718 113),Z4751,(R Z6330 u77 77)⟩,⟨⟨(R u96 Z1653 96),(R (R Z7707 u89 89) u101 101),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u123 Z3035 123),Z5129,(R (R Z6831 u89 89) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z6916 u70 70) u74 74),Z159,Z159⟩,⟨Z1796,(R Z7783 u116 116),Z1796,Z1796⟩,(R u57 Z3118 57),Z5167⟩,⟨⟨Z676,(R Z7091 u71 71),Z676,Z676⟩,(R u105 Z2110 105),Z3412,Z5583⟩,⟨⟨(R u85 Z1070 85),(R (R (R Z7266 u74 74) u101 101) u116 116),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u48 Z2407 48),Z3724,(R Z6100 u70 70)⟩,⟨⟨Z1472,Z7530,Z1472,Z1472⟩,(R Z2782 u114 114),Z4868,(R (R Z6510 u89 89) u116 116)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z6982 u70 70) u89 89),(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1869 u116 116),Z3182,Z5231⟩,⟨⟨Z739,(R Z7128 u71 71),Z739,Z739⟩,(R u123 Z2223 123),Z3495,Z5745⟩,⟨⟨Z1148,(R (R Z7371 u101 101) u116 116),Z1148,Z1148⟩,(R u112 Z2474 112),Z3825,(R Z6178 u74 74)⟩,⟨⟨(R u96 Z1546 96),(R Z7589 u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2830,Z5053,(R (R Z6606 u101 101) u116 116)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),(R Z7008 u70 70),(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,Z1962,(R u112 (R u96 Z3300 96) 112),Z5272⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7180 u74 74) u101 101),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2279 112),Z3566,Z5865⟩,⟨⟨(R u96 Z1241 96),(R (R Z7435 u77 77) u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u113 Z2614 113),Z3873,Z6274⟩,⟨⟨(R u32 Z1627 32),Z7623,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u122 Z2984 122),Z5072,(R Z6732 u71 71)⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),(R (R (R Z7045 u71 71) u74 74) u101 101),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R (R Z2026 u71 71) u101 101),Z3335,Z5389⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z7226 u74 74),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,(R u48 Z2352 48),Z3644,(R (R Z6042 u70 70) u77 77)⟩,⟨⟨(R Z1407 u89 89),(R (R Z7475 u77 77) u116 116),(R Z1407 u89 89),(R Z1407 u89 89)⟩,Z2748,Z4763,(R Z6348 u77 77)⟩,⟨⟨(R u96 Z1657 96),(R Z7733 u101 101),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u123 Z3045 123),Z5139,(R Z6850 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6892 u70 70) u71 71),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z7742 u101 101) u116 116),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R u123 (R Z3051 u121 121) 123),Z5144⟩,⟨⟨Z591,(R Z7058 u71 71),Z591,Z591⟩,(R u48 Z2041 48),Z3372,Z5459⟩,⟨⟨Z993,(R Z7248 u74 74),Z993,Z993⟩,(R u48 Z2364 48),Z3663,(R Z6061 u70 70)⟩,⟨⟨(R u32 Z1426 32),Z7492,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R (R Z2757 u50 50) u53 53),Z4780,Z6384⟩⟩,⟨⟨⟨Z186,(R (R Z6941 u70 70) u77 77),Z186,Z186⟩,⟨Z1821,(R (R Z7804 u101 101) u116 116),Z1821,Z1821⟩,Z3145,Z5184⟩,⟨⟨Z694,(R (R Z7099 u71 71) u101 101),Z694,Z694⟩,Z2136,Z3437,Z5671⟩,⟨⟨Z1095,(R (R Z7279 u74 74) u116 116),Z1095,Z1095⟩,(R u112 Z2429 112),Z3761,(R Z6120 u71 71)⟩,⟨⟨(R u85 Z1507 85),Z7538,(R u85 Z1507 85),(R u85 Z1507 85)⟩,Z2796,Z4879,(R Z6538 u101 101)⟩⟩,⟨⟨⟨Z320,(R (R Z6988 u70 70) u89 89),Z320,Z320⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z3233 u59 59),Z5253⟩,⟨⟨(R (R Z772 u71 71) u77 77),(R Z7136 u71 71),(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,(R u123 Z2235 123),Z3505,Z5792⟩,⟨⟨Z1173,(R (R Z7403 u77 77) u101 101),Z1173,Z1173⟩,(R u112 Z2480 112),Z3832,(R Z6214 u74 74)⟩,⟨⟨(R u32 Z1575 32),(R Z7597 u101 101),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2838,Z5061,(R Z6628 u101 101)⟩⟩,⟨⟨⟨Z475,(R (R Z7023 u70 70) u116 116),Z475,Z475⟩,(R (R Z1975 u70 70) u101 101),Z3318,Z5293⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R (R (R Z7194 u74 74) u77 77) u101 101),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,Z2304,Z3615,Z5951⟩,⟨⟨Z1307,(R (R Z7445 u77 77) u101 101),Z1307,Z1307⟩,Z2646,Z3878,(R Z6310 u77 77)⟩,⟨⟨(R u32 Z1638 32),(R Z7693 u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z5100,(R Z6748 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z6904 u70 70) u74 74),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z7759,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R u123 (R u122 Z3081 122) 123),Z5152⟩,⟨⟨(R Z617 u74 74),(R (R (R Z7071 u71 71) u77 77) u89 89),(R Z617 u74 74),(R Z617 u74 74)⟩,(R u112 Z2058 112),Z3385,Z5484⟩,⟨⟨Z1016,(R Z7253 u74 74),Z1016,Z1016⟩,(R u112 Z2378 112),Z3675,(R (R Z6080 u70 70) u116 116)⟩,⟨⟨(R u96 Z1440 96),(R (R Z7514 u89 89) u101 101),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2768,Z4821,Z6432⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z6958 u70 70),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1834,(R Z7814 u101 101),Z1834,Z1834⟩,(R Z3156 u121 121),Z5203⟩,⟨⟨(R (R Z721 u70 70) u77 77),(R (R Z7118 u71 71) u89 89),(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,(R u105 Z2167 105),Z3451,Z5707⟩,⟨⟨(R Z1119 u21 21),Z7311,(R Z1119 u21 21),(R Z1119 u21 21)⟩,(R u48 Z2457 48),Z3793,(R (R Z6140 u71 71) u101 101)⟩,⟨⟨(R u32 Z1522 32),Z7560,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R (R Z2813 u51 51) u53 53),Z4912,Z6554⟩⟩,⟨⟨⟨Z356,(R Z6996 u70 70),Z356,Z356⟩,Z1930,(R u123 Z3250 123),Z5261⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7147 u71 71) u101 101),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2254 48),Z3528,Z5816⟩,⟨⟨(R u32 Z1209 32),(R Z7410 u77 77),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2484 112),Z3860,Z6238⟩,⟨⟨(R u32 Z1580 32),(R (R Z7606 u101 101) u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2865,Z5065,Z6686⟩⟩,⟨⟨⟨Z519,(R Z7033 u70 70),Z519,Z519⟩,Z1990,Z3323,Z5305⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z7205 u74 74),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,Z2315,Z3619,Z6016⟩,⟨⟨(R u122 Z1351 122),(R (R Z7453 u77 77) u101 101),(R u122 Z1351 122),(R u122 Z1351 122)⟩,(R u113 Z2708 113),Z3882,(R (R Z6320 u77 77) u101 101)⟩,⟨⟨(R u96 Z1647 96),(R Z7701 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u123 Z3031 123),Z5116,(R Z6779 u77 77)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z6909 u70 70) u74 74) u101 101),Z141,Z141⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7771 u101 101),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3109,Z5161⟩,⟨⟨Z634,(R Z7085 u71 71),Z634,Z634⟩,(R u112 Z2070 112),Z3395,Z5551⟩,⟨⟨(R Z1037 u116 116),(R Z7260 u74 74),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u48 Z2403 48),Z3715,(R Z6086 u70 70)⟩,⟨⟨(R u96 Z1452 96),(R Z7523 u101 101),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2776,Z4850,(R Z6499 u89 89)⟩⟩,⟨⟨⟨Z262,(R (R Z6963 u70 70) u101 101),Z262,Z262⟩,Z1859,(R Z3179 u58 58),Z5224⟩,⟨⟨Z736,(R (R Z7123 u71 71) u89 89),Z736,Z736⟩,Z2198,Z3462,Z5738⟩,⟨⟨(R u85 Z1126 85),Z7358,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u48 Z2466 48),Z3821,(R Z6156 u71 71)⟩,⟨⟨(R u32 Z1533 32),(R (R Z7582 u89 89) u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2822,Z5001,Z6588⟩⟩,⟨⟨⟨Z377,(R (R Z7003 u70 70) u116 116),Z377,Z377⟩,Z1943,(R u48 (R u32 Z3280 32) 48),Z5265⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7162 u71 71) u116 116),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2261 48),Z3542,Z5833⟩,⟨⟨(R u32 Z1221 32),(R Z7419 u77 77),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z3864,(R Z6262 u101 101)⟩,⟨⟨(R u96 Z1603 96),(R Z7618 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z2891 u116 116),Z5069,(R (R Z6714 u70 70) u74 74)⟩⟩,⟨⟨⟨Z548,(R (R (R Z7042 u71 71) u74 74) u89 89),Z548,Z548⟩,Z1997,Z3328,Z5362⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7217 u74 74),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u48 Z2349 48),Z3639,(R (R Z6036 u70 70) u74 74)⟩,⟨⟨(R u123 Z1395 123),(R (R (R Z7462 u77 77) u101 101) u116 116),(R u123 Z1395 123),(R u123 Z1395 123)⟩,(R u113 (R u85 Z2720 85) 113),Z4757,(R Z6334 u77 77)⟩,⟨⟨(R u96 Z1654 96),(R (R Z7708 u89 89) u101 101),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u123 Z3042 123),Z5133,(R (R Z6833 u89 89) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),(R (R Z6932 u70 70) u77 77),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1797,(R Z7786 u116 116),Z1797,Z1797⟩,Z3121,Z5168⟩,⟨⟨Z677,(R Z7094 u71 71),Z677,Z677⟩,(R (R u105 (R Z2130 u97 97) 105) u121 121),Z3417,Z5603⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),(R (R Z7267 u74 74) u101 101),(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,(R u48 Z2408 48),Z3756,(R (R Z6102 u71 71) u74 74)⟩,⟨⟨Z1476,(R Z7531 u101 101),Z1476,Z1476⟩,(R Z2785 u114 114),Z4871,(R (R Z6512 u89 89) u116 116)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z6983 u70 70) u89 89),(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1870 u116 116),(R Z3184 u58 58),Z5234⟩,⟨⟨Z740,(R (R Z7129 u71 71) u101 101),Z740,Z740⟩,(R u105 Z2228 105),Z3496,Z5746⟩,⟨⟨Z1154,(R Z7398 u77 77),Z1154,Z1154⟩,(R u112 Z2475 112),Z3828,(R (R Z6192 u74 74) u89 89)⟩,⟨⟨(R u96 Z1556 96),(R Z7591 u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2831,Z5057,(R (R Z6608 u101 101) u116 116)⟩⟩,⟨⟨⟨(R Z405 u70 70),(R (R (R Z7010 u70 70) u101 101) u116 116),(R Z405 u70 70),(R Z405 u70 70)⟩,(R Z1971 u101 101),(R u112 (R u96 Z3306 96) 112),Z5280⟩,⟨⟨Z883,(R (R Z7188 u74 74) u77 77),Z883,Z883⟩,(R u112 Z2281 112),Z3589,Z5870⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z7436 u77 77) u89 89) u101 101),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u123 (R u113 Z2615 113) 123),Z3874,Z6278⟩,⟨⟨(R u32 Z1628 32),Z7629,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u122 Z2985 122),Z5077,(R (R Z6737 u71 71) u89 89)⟩⟩,⟨⟨⟨(R (R Z564 u67 67) u73 73),(R (R (R Z7047 u71 71) u74 74) u116 116),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R (R Z2027 u71 71) u101 101),Z3337,Z5414⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R Z7238 u74 74) u89 89),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,(R u48 Z2360 48),Z3645,(R (R Z6044 u70 70) u77 77)⟩,⟨⟨(R u32 Z1414 32),(R (R Z7478 u77 77) u116 116),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2749,Z4769,Z6361⟩,⟨⟨(R u96 Z1658 96),(R Z7735 u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u123 (R Z3046 u121 121) 123),Z5140,(R (R Z6857 u101 101) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15724 ok15724)
