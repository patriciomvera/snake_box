import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s21703 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 693631310845132812) (lf 1138821) (lf 1138821)) (node (lf 8120639529) (lf 137454523727976) (lf 8120639529) (lf 8120639529)) (lf 8255299691) (lf 3506557)) (node (node (lf 9731948684) (lf 9002812826777043746830) (lf 9731948684) (lf 9731948684)) (lf 1515697) (lf 139104933028053) (lf 954857689941966892)) (node (node (lf 10551960982613844549658) (lf 7748380193164053757978) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 13758931085) (lf 140204511772910) (lf 6641530507245635469328)) (node (node (lf 7583703081) (lf 1126015363751493668) (lf 7583703081) (lf 7583703081)) (lf 67626072629275) (lf 3178821) (lf 801722100888010760))) (node (node (node (lf 4899151881) (lf 97865930522636) (lf 4899151881) (lf 4899151881)) (node (lf 138001394393243) (lf 9224263847445717893170) (lf 138001394393243) (lf 138001394393243)) (lf 1639378441197944876) (lf 810737553325326360)) (node (node (lf 117110136348821) (lf 9224480000436622770190) (lf 117110136348821) (lf 117110136348821)) (lf 117111747289221) (lf 1684415537923153974) (lf 963869287243235380)) (node (node (lf 30239724216359) (lf 7748515301152875118618) (lf 30239724216359) (lf 30239724216359)) (lf 7583965257) (lf 3547567) (lf 8043699245025388494892)) (node (node (lf 168229171806259) (lf 9224254833649393369126) (lf 168229171806259) (lf 168229171806259)) (lf 1745101) (lf 3277139) (lf 130849265975304))) (node (node (node (lf 1207006483456327693) (lf 7748542315054057996300) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12685107381) (lf 9224317900536851087428) (lf 12685107381) (lf 12685107381)) (lf 1144046262788374734) (lf 918823944650850332)) (node (node (lf 84628054252200188107194376) (lf 97866467393556) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 57729259987013) (lf 113643749955257345633878072) (lf 1116994973108994106)) (node (node (lf 128104984289447) (lf 945847186716147748) (lf 128104984289447) (lf 128104984289447)) (lf 64327135043605) (lf 3277083) (lf 9529729038)) (node (node (lf 103915996995733) (lf 134152364916786) (lf 103915996995733) (lf 103915996995733)) (lf 1876163) (lf 3342691) (lf 15570108424))) (node (node (node (lf 96216999387275) (lf 7231871352502177021966) (lf 96216999387275) (lf 96216999387275)) (node (lf 12819325111) (lf 9224444009022999085138) (lf 12819325111) (lf 12819325111)) (lf 16846348531) (lf 1134996726899245086)) (node (node (lf 981886983818403978) (lf 9002902902068126203924) (lf 981886983818403978) (lf 981886983818403978)) (lf 1486246157188956235) (lf 140204578791611) (lf 981901277938794580)) (node (node (lf 11142328850567594819598) (lf 909834881834975268) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 135804116164807) (lf 3326245) (lf 16509747233)) (node (node (lf 135802102669491) (lf 135253218738246) (lf 135802102669491) (lf 135802102669491)) (lf 1621357445551554600) (lf 3342709) (lf 909835981346619400)))) (node (node (node (node (lf 106663500660868) (lf 7748326142271943819276) (lf 106663500660868) (lf 106663500660868)) (node (lf 12416639129) (lf 135256305746036) (lf 12416639129) (lf 12416639129)) (lf 16040943819) (lf 734172510832263184)) (node (node (lf 1220629) (lf 8781532962685419290638) (lf 1220629) (lf 1220629)) (lf 1663171) (lf 139104664330421) (lf 1116987276527599660)) (node (node (lf 105014032031887) (lf 108861986488346) (lf 105014032031887) (lf 105014032031887)) (lf 43435743043599) (lf 140204243271870) (lf 5829873772398985314328)) (node (node (lf 11879702673) (lf 107763280150566) (lf 11879702673) (lf 11879702673)) (lf 16846119115) (lf 3342661) (lf 10334978056))) (node (node (node (lf 40134926082057) (lf 115458116829196) (lf 40134926082057) (lf 40134926082057)) (node (lf 855787295844221082) (lf 9224281861844227407922) (lf 855787295844221082) (lf 855787295844221082)) (lf 62129856700463) (lf 918823944382414872)) (node (node (lf 954862087250813060) (lf 9076491719979493965844) (lf 954862087250813060) (lf 954862087250813060)) (lf 8412634141899923931268) (lf 140204444672183) (lf 1135006073083625524)) (node (node (lf 819750800968704162) (lf 9076689881661633511450) (lf 819750800968704162) (lf 819750800968704162)) (lf 185823237144659) (lf 3244301) (lf 8043618181331607306286)) (node (node (lf 1089971177462849698) (lf 7748542329347709157414) (lf 1089971177462849698) (lf 1089971177462849698)) (lf 1679517) (lf 3424597) (lf 882796790993436680))) (node (node (node (lf 112709673787525) (lf 6567707501054132387854) (lf 112709673787525) (lf 112709673787525)) (node (lf 12685058221) (lf 9224281872839343685702) (lf 12685058221) (lf 12685058221)) (lf 1144045712696787118) (lf 981874339434151964)) (node (node (lf 32437673631771) (lf 115458653700116) (lf 32437673631771) (lf 32437673631771)) (lf 48933166948361) (lf 136905574121656) (lf 954873083104755784)) (node (node (lf 127555698237606) (lf 13153894436) (lf 127555698237606) (lf 127555698237606)) (lf 14295916693) (lf 3391773) (lf 294945)) (node (node (lf 134702859460757) (lf 111063828348996) (lf 134702859460757) (lf 134702859460757)) (lf 1925283) (lf 3342697) (lf 16778215432))) (node (node (node (lf 96217938911371) (lf 9224119712466432475150) (lf 96217938911371) (lf 96217938911371)) (lf 12819292335) (lf 16846315699) (lf 900812295390167080)) (node (node (lf 10478020867438799962132) (lf 9003083046053221351444) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 8043708269824413548682) (lf 9372081034555501002938) (lf 1135024764781297750)) (node (node (lf 105015105872015) (lf 909835981346619428) (lf 105015105872015) (lf 105015105872015)) (lf 135254360342726) (lf 3162419) (lf 9395339272)) (node (node (lf 12282388647) (lf 130855440597066) (lf 12282388647) (lf 12282388647)) (lf 136905372803273) (lf 3408249) (lf 1126010965704917000)))) (node (node (node (node (lf 107762072780933) (lf 801717702841630732) (lf 107762072780933) (lf 107762072780933)) (node (lf 12416524441) (lf 7453367409167124955186) (lf 12416524441) (lf 12416524441)) (lf 8389484621) (lf 918823943845543952)) (node (node (lf 1243039680132481045) (lf 7748524301755060109326) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 1459212463857270853) (lf 9150688575524852891828) (lf 927848737299611694)) (node (node (lf 270361) (lf 130852219371546) (lf 270361) (lf 270361)) (lf 113813078204559) (lf 1056881) (lf 6198817663272125448220)) (node (node (lf 16174686381) (lf 127554489745446) (lf 16174686381) (lf 16174686381)) (lf 120410684874907) (lf 3195211) (lf 1107970178647539720))) (node (node (node (lf 13624254603) (lf 137448349712396) (lf 13624254603) (lf 13624254603)) (node (lf 1126004372998078618) (lf 9224443991430813040690) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 13503584176538449985582) (lf 734173611149213724)) (node (node (lf 14429905049) (lf 891794094777729044) (lf 14429905049) (lf 14429905049)) (lf 5839069255) (lf 1144050661371822262) (lf 1135007172595253302)) (node (node (lf 1384489) (lf 9076743924857162055706) (lf 1384489) (lf 1384489)) (lf 981902380739748034) (lf 3178773) (lf 9371927876426256826426)) (node (node (lf 31339638579237) (lf 9224416963235979001894) (lf 31339638579237) (lf 31339638579237)) (lf 6376087583) (lf 3440993) (lf 1098969576328445960))) (node (node (node (lf 7527046286980976582794) (lf 84671925010446) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16980091053) (lf 9224317903835385970762) (lf 16980091053) (lf 16980091053)) (lf 16175186152) (lf 1144003926019784732)) (node (node (lf 1270064574955225115) (lf 135249863294996) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 13490503876) (lf 68727731871803) (lf 963882481382768716)) (node (node (lf 3020201997) (lf 15570108452) (lf 3020201997) (lf 3020201997)) (lf 16443416773) (lf 3522845) (lf 11945787425)) (node (node (lf 1098981675319574676) (lf 134153572876356) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 16443580645) (lf 3244399) (lf 1071954575231434760))) (node (node (node (lf 927828394321764490) (lf 111060204470286) (lf 927828394321764490) (lf 927828394321764490)) (lf 17114325167) (lf 68727597867093) (lf 1080956280485314600)) (node (node (lf 103914386186389) (lf 909811792090529818) (lf 103914386186389) (lf 103914386186389)) (lf 1679437) (lf 8389615733) (lf 1135026963804553306)) (node (node (lf 1071953480082833550) (lf 1126008766681628708) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 8120901717) (lf 3326259) (lf 9529573384)) (node (node (lf 135802505322663) (lf 127557442535506) (lf 135802505322663) (lf 135802505322663)) (lf 1117024664621449416) (lf 3219847) (lf 78074720927756)))) (node (node (node (node (lf 319503) (lf 1098955282677268492) (lf 319503) (lf 319503)) (node (lf 67624193450035) (lf 7453376416366379712562) (lf 67624193450035) (lf 67624193450035)) (lf 8389533741) (lf 734172511369134104)) (node (node (lf 117108525703317) (lf 8781695092272004923406) (lf 117108525703317) (lf 117108525703317)) (lf 178126521466949) (lf 69827109511223) (lf 837768497676632116)) (node (node (lf 160531650773029) (lf 7305712378589747757082) (lf 160531650773029) (lf 160531650773029)) (lf 113813011087502) (lf 3318163) (lf 7527046293573482151976)) (node (node (lf 1466419) (lf 137450094542886) (lf 1466419) (lf 1466419)) (lf 1794261) (lf 3342667) (lf 97859890610184))) (node (node (node (lf 1155085) (lf 7453367388276404027404) (lf 1155085) (lf 1155085)) (node (lf 8389107771) (lf 8781560013969997512772) (lf 8389107771) (lf 8389107771)) (lf 140203907735727) (lf 810737553593761820)) (node (node (lf 14362787992) (lf 1125981278890655764) (lf 14362787992) (lf 14362787992)) (lf 113263121064130) (lf 2039929) (lf 963872585778118714)) (node (node (lf 57727112241189) (lf 9224480007033692536858) (lf 57727112241189) (lf 57727112241189)) (lf 1744981) (lf 3326229) (lf 1056776)) (node (node (lf 64324987412501) (lf 111062620389426) (lf 64324987412501) (lf 64324987412501)) (lf 12987084340326780502048) (lf 3195235) (lf 13153894408))) (node (node (node (lf 25840603766799) (lf 882783596853886990) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228341807) (lf 9076870052035007725642) (lf 4228341807) (lf 4228341807)) (lf 16577896691) (lf 837759151492251678)) (node (node (lf 102815008776331) (lf 7453286327881157722132) (lf 102815008776331) (lf 102815008776331)) (lf 50033081294923) (lf 13946306040904549089338) (lf 1135019267223158860)) (node (node (lf 12617883788) (lf 16778215460) (lf 12617883788) (lf 12617883788)) (lf 1761367) (lf 3195173) (lf 14093533217)) (node (node (lf 34638307680295) (lf 115462009143366) (lf 34638307680295) (lf 34638307680295)) (lf 66528037642281) (lf 3539313) (lf 945863679390810120))) (node (node (node (lf 9346855575561) (lf 134149948997646) (lf 9346855575561) (lf 9346855575561)) (lf 1564857) (lf 1675407239156768852) (lf 837764099630121004)) (node (node (lf 10537312397) (lf 1107970178647621658) (lf 10537312397) (lf 10537312397)) (lf 5436448837) (lf 2089087) (lf 1144052854756982908)) (node (node (lf 3288719405) (lf 1098989367538040868) (lf 3288719405) (lf 3288719405)) (lf 67626341195859) (lf 3408193) (lf 1125977980355592200)) (node (node (lf 3825655849) (lf 137453047332946) (lf 3825655849) (lf 3825655849)) (lf 1925227) (lf 3375485) (lf 81373255860236))))) (node (node (node (node (node (lf 1335429) (lf 84671790792716) (lf 1335429) (lf 1335429)) (node (lf 8120639513) (lf 134156391448686) (lf 8120639513) (lf 8120639513)) (lf 7449960523) (lf 3359103)) (node (node (lf 96766755192972) (lf 9224173755661961019406) (lf 96766755192972) (lf 96766755192972)) (lf 104466222612656) (lf 139104933028021) (lf 963864889196724268)) (node (node (lf 86441664369572614550798350) (lf 9224119719063502241818) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 112713499443340) (lf 1148555360443678910) (lf 6862963493724590800912)) (node (node (lf 7583703057) (lf 1126030756914511908) (lf 7583703057) (lf 7583703057)) (lf 14698569931) (lf 3227973) (lf 1071938082556772360))) (node (node (node (lf 4899282953) (lf 107761535320076) (lf 4899282953) (lf 4899282953)) (node (lf 105015911276699) (lf 8560199075189475590194) (lf 105015911276699) (lf 105015911276699)) (lf 1639378441600598060) (lf 819744752580083736)) (node (node (lf 810733705035423876) (lf 693635708891643924) (lf 810733705035423876) (lf 810733705035423876)) (lf 125907840311429) (lf 1684412239320891446) (lf 981883685752750132)) (node (node (lf 3154452519) (lf 9224254827052323602458) (lf 3154452519) (lf 3154452519)) (lf 7583965201) (lf 3227913) (lf 9371864818334892130348)) (node (node (lf 102816619602099) (lf 7453376409769309945894) (lf 102816619602099) (lf 102816619602099)) (lf 2072789) (lf 3293523) (lf 134148203511816))) (node (node (node (lf 1207006484530069517) (lf 9002920912068589207564) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12685107373) (lf 9224444001326417690692) (lf 12685107373) (lf 12685107373)) (lf 1144046262788374702) (lf 927831143905607708)) (node (node (lf 12416393365) (lf 107762072190996) (lf 12416393365) (lf 12416393365)) (lf 40136939708425) (lf 136905775554793) (lf 1135009371618508858)) (node (node (lf 128105521160359) (lf 1098969576328445988) (lf 128105521160359) (lf 128105521160359)) (lf 12544308436063486623764) (lf 3293467) (lf 9932382228)) (node (node (lf 134702859460787) (lf 135251876560946) (lf 134702859460787) (lf 134702859460787)) (lf 1876131) (lf 3178857) (lf 15972810760))) (node (node (node (lf 96217938927759) (lf 8560036925811680657422) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819325103) (lf 9076897093423981297774) (lf 12819325103) (lf 12819325103)) (lf 16577880275) (lf 774711505823563816)) (node (node (lf 981886983952621706) (lf 8781559987581718446100) (lf 981886983952621706) (lf 981886983952621706)) (lf 1486246157188972619) (lf 140204578660539) (lf 1135023665269669972)) (node (node (lf 97318524477583) (lf 945863679390810148) (lf 97318524477583) (lf 97318524477583)) (lf 14430134471) (lf 3522857) (lf 1108000964973576225)) (node (node (lf 12416639143) (lf 137452242026566) (lf 12416639143) (lf 12416639143)) (lf 1621361843598065704) (lf 3211639) (lf 1107994367903711240)))) (node (node (node (node (lf 10000375941) (lf 9224065668171392303116) (lf 10000375941) (lf 10000375941)) (node (lf 12416622761) (lf 137455329034356) (lf 12416622761) (lf 12416622761)) (lf 16846250187) (lf 756694357259911184)) (node (node (lf 46731190542357) (lf 9002893891570336563214) (lf 46731190542357) (lf 46731190542357)) (lf 1728707) (lf 9298276040563618513108) (lf 1135001675037114412)) (node (node (lf 104464276209806) (lf 111061009776666) (lf 104464276209806) (lf 104464276209806)) (lf 61028197556239) (lf 1056895) (lf 6641539518842936737816)) (node (node (lf 16174686383) (lf 108862791794726) (lf 16174686383) (lf 16174686383)) (lf 14698504347) (lf 3211591) (lf 801725399422943240))) (node (node (node (lf 9740205152083657228297) (lf 127552744914956) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 1126004373065261234) (lf 9002956961756329164850) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 13503584177088541573198) (lf 954852741401444376)) (node (node (lf 954862087519248516) (lf 747678904554389524) (lf 954862087519248516) (lf 954862087519248516)) (lf 8412670170696942895236) (lf 136905775308983) (lf 837769597188259894)) (node (node (lf 95668787273890) (lf 9224263834251578359834) (lf 95668787273890) (lf 95668787273890)) (lf 185823505580115) (lf 3293453) (lf 9150548929844295155764)) (node (node (lf 1089973376486105250) (lf 8781559997477323096102) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 2072733) (lf 3359063) (lf 891803990382395400))) (node (node (node (lf 112711552868493) (lf 7453151216593801478158) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685058205) (lf 9224317901636362715206) (lf 12685058205) (lf 12685058205)) (lf 1974385) (lf 1080953531236483100)) (node (node (lf 50029859676187) (lf 127553281785876) (lf 50029859676187) (lf 50029859676187)) (lf 57729259970569) (lf 2056315) (lf 963880282359513160)) (node (node (lf 127555698294953) (lf 13288128548) (lf 127555698294953) (lf 127555698294953)) (lf 134704470319301) (lf 3440925) (lf 11140382753)) (node (node (lf 846777897163571348) (lf 115461874925636) (lf 846777897163571348) (lf 846777897163571348)) (lf 1990851) (lf 3178861) (lf 882803388063301640))) (node (node (node (lf 113810124955787) (lf 97866064740366) (lf 113810124955787) (lf 113810124955787)) (lf 12819292319) (lf 16309182643) (lf 918826693899681832)) (node (node (lf 10478020867438799962124) (lf 10335059994) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 8634004080183119200394) (lf 9372081034554964132026) (lf 1144031964036055126)) (node (node (lf 131404458746023) (lf 945864778902454308) (lf 131404458746023) (lf 131404458746023)) (lf 5973401685) (lf 3195187) (lf 945832893064773640)) (node (node (lf 135801968418983) (lf 134153975529546) (lf 135801968418983) (lf 135801968418983)) (lf 136905372803241) (lf 3424633) (lf 1126015363751493640)))) (node (node (node (node (lf 122889) (lf 882782497342259212) (lf 122889) (lf 122889)) (node (lf 16711622825) (lf 7748515314347014651954) (lf 16711622825) (lf 16711622825)) (lf 8389484589) (lf 954852740864573456)) (node (node (lf 1243039680132513813) (lf 7748542316153569624078) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 1459212463857270853) (lf 9298262528114529304756) (lf 981880387217866798)) (node (node (lf 270353) (lf 134150754304026) (lf 270353) (lf 270353)) (lf 131405532717199) (lf 3187075) (lf 9371927859933582409756)) (node (node (lf 11879653521) (lf 130853024677926) (lf 11879653521) (lf 11879653521)) (lf 138003407855771) (lf 3244363) (lf 1125984577425457160))) (node (node (node (lf 10403045515) (lf 7231925394598193938444) (lf 10403045515) (lf 10403045515)) (node (lf 1548349) (lf 9224263857341322543172) (lf 1548349) (lf 1548349)) (lf 140203907735787) (lf 756694358065217564)) (node (node (lf 14429905055) (lf 909808493555646484) (lf 14429905055) (lf 14429905055)) (lf 5839118407) (lf 1117028513516011702) (lf 900822190994817082)) (node (node (lf 26940786663461) (lf 9076843004048964386842) (lf 26940786663461) (lf 26940786663461)) (lf 1089988771796639938) (lf 3227925) (lf 2416189448)) (node (node (lf 33538661834789) (lf 9224443984833743274022) (lf 33538661834789) (lf 33538661834789)) (lf 6376054863) (lf 3514795) (lf 1107976775717404680))) (node (node (node (lf 7527046286980775231620) (lf 747675606019506190) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9298010295745849426076) (lf 8781695125257353756746) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16175186096) (lf 756694358199435294)) (node (node (lf 1270064576834273307) (lf 137448886583316) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 15570903238) (lf 69827243499579) (lf 981896879892283468)) (node (node (lf 103365905588364) (lf 15972810788) (lf 103365905588364) (lf 103365905588364)) (lf 14295802005) (lf 3359007) (lf 13153894433)) (node (node (lf 1098981675520925844) (lf 135253084520516) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 15638241477) (lf 3260783) (lf 1098976173398310920))) (node (node (node (lf 927837190414786698) (lf 115458251046926) (lf 927837190414786698) (lf 927837190414786698)) (lf 17114325151) (lf 68727597867061) (lf 1134999476013858856)) (node (node (lf 10537361557) (lf 945840589646364698) (lf 10537361557) (lf 10537361557)) (lf 5167996997) (lf 14020102025499227619388) (lf 1144034163059310682)) (node (node (lf 1071961176731410574) (lf 945866977925742628) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 5973385241) (lf 3359035) (lf 909805195020582920)) (node (node (lf 16577388711) (lf 130855977467986) (lf 16577388711) (lf 16577388711)) (lf 1117024664621449384) (lf 3244411) (lf 8781289767206029213708)))) (node (node (node (node (lf 581647) (lf 91268860657676) (lf 581647) (lf 581647)) (node (lf 67623924949019) (lf 7748524321546269409330) (lf 67623924949019) (lf 67623924949019)) (lf 7583932461) (lf 734173610880778264)) (node (node (lf 99516071190661) (lf 9224443971639603740686) (lf 99516071190661) (lf 99516071190661)) (lf 117111747322053) (lf 66528440148023) (lf 900818892459933748)) (node (node (lf 160532187643941) (lf 8781451904489196240922) (lf 160532187643941) (lf 160532187643941)) (lf 130855776895118) (lf 3350935) (lf 8855211866882985787432)) (node (node (lf 1378133375436881971) (lf 7305712385186817523750) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 1794253) (lf 3162451) (lf 108856349065224))) (node (node (node (lf 24740957921293) (lf 7748515293456293724172) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094009373) (lf 9002920942854914785348) (lf 4094009373) (lf 4094009373)) (lf 132507191861423) (lf 819744752848519196)) (node (node (lf 14362787998) (lf 91269397528596) (lf 14362787998) (lf 14362787998)) (lf 117661167575234) (lf 66528440393833) (lf 981886984287633466)) (node (node (lf 57727112241161) (lf 11140382756) (lf 57727112241161) (lf 57727112241161)) (lf 64327135158341) (lf 3408153) (lf 127550328414216)) (node (node (lf 64324987297813) (lf 115460666966066) (lf 64324987297813) (lf 64324987297813)) (lf 2900074) (lf 3228003) (lf 13288128520))) (node (node (node (lf 43433863553039) (lf 1071934784022020110) (lf 43433863553039) (lf 43433863553039)) (node (lf 4228341791) (lf 9076897073632771997770) (lf 4228341791) (lf 4228341791)) (lf 16846332147) (lf 878304192522305566)) (node (node (lf 120409073901723) (lf 9002812830075578630164) (lf 120409073901723) (lf 120409073901723)) (lf 58829979623499) (lf 140204713140467) (lf 1144026466477916236)) (node (node (lf 1433647) (lf 891810587452260388) (lf 1433647) (lf 1433647)) (lf 65426781003847) (lf 3227941) (lf 15570108449)) (node (node (lf 65424633258023) (lf 127556637229126) (lf 65424633258023) (lf 65424633258023)) (lf 62129453998121) (lf 3178869) (lf 1071964470836232200))) (node (node (node (lf 82209907429036952849072140) (lf 135249460641806) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1564849) (lf 1675407239156768820) (lf 900814494413422636)) (node (node (lf 12684861589) (lf 1125984577425539098) (lf 12684861589) (lf 12684861589)) (lf 5167947789) (lf 69827243729007) (lf 5756068777307456864272)) (node (node (lf 3288703017) (lf 1107996566926999588) (lf 3288703017) (lf 3288703017)) (lf 67626072694859) (lf 3440961) (lf 693635708220506120)) (node (node (lf 8120639543) (lf 130857453863016) (lf 8120639543) (lf 8120639543)) (lf 909419) (lf 3391869) (lf 7231790286609372577804))))) (node (node (node (node (node (lf 1335435) (lf 7231817308207136849932) (lf 1335435) (lf 1335435)) (node (lf 12416639157) (lf 135255903092846) (lf 12416639157) (lf 12416639157)) (lf 8255266891) (lf 3383707)) (node (node (lf 11812348046) (lf 7453367389375915655182) (lf 11812348046) (lf 11812348046)) (lf 1614019) (lf 136905641205941) (lf 981879287706239020)) (node (node (lf 10551960982613844549646) (lf 97866870046746) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 1695823) (lf 140204511772862) (lf 7527046280379342618640)) (node (node (lf 11879702701) (lf 1126034055449444388) (lf 11879702701) (lf 11879702701)) (lf 16846119123) (lf 3260741) (lf 1098959680723648520))) (node (node (node (lf 22541666230281) (lf 108861046964236) (lf 22541666230281) (lf 22541666230281)) (node (lf 138001528610971) (lf 8781560004074392862770) (lf 138001528610971) (lf 138001528610971)) (lf 1957999) (lf 837759151089598488)) (node (node (lf 954848893111279748) (lf 84672327663636) (lf 954848893111279748) (lf 954848893111279748)) (lf 8412670172896167502018) (lf 1684415537855774774) (lf 1080962877555081268)) (node (node (lf 3691323431) (lf 7453376403172240179226) (lf 3691323431) (lf 3691323431)) (lf 1728595) (lf 3260681) (lf 8855419034664868462636)) (node (node (lf 837769598330101922) (lf 8781541983078813581350) (lf 837769598330101922) (lf 837769598330101922)) (lf 1745053) (lf 3342675) (lf 11140382728))) (node (node (node (lf 1207006484530167821) (lf 9224470992137856385036) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12685107357) (lf 9224480030123436720196) (lf 12685107357) (lf 12685107357)) (lf 1080995317913600174) (lf 954852741669879836)) (node (node (lf 12349284500) (lf 108861583835156) (lf 12349284500) (lf 12349284500)) (lf 57729259986953) (lf 136905708437688) (lf 1144016570873266234)) (node (node (lf 101166882300070) (lf 1125991174495322148) (lf 101166882300070) (lf 101166882300070)) (lf 14295916741) (lf 3326235) (lf 10335035418)) (node (node (lf 134702322573461) (lf 137450899849266) (lf 134702322573461) (lf 134702322573461)) (lf 1990891) (lf 3211625) (lf 16375513096))) (node (node (node (lf 113810124972175) (lf 9002758783581515202574) (lf 113810124972175) (lf 113810124972175)) (lf 12819325087) (lf 16577880243) (lf 810740302842593320)) (node (node (lf 1286173) (lf 9224281845351552991252) (lf 1286173) (lf 1286173)) (lf 120410416439435) (lf 9372081034555501134042) (lf 981902377450422358)) (node (node (lf 131403519221927) (lf 1098986069003108388) (lf 131403519221927) (lf 131403519221927)) (lf 16577650899) (lf 3359023) (lf 693631310173929480)) (node (node (lf 135802102669479) (lf 115462277578826) (lf 135802102669479) (lf 135802102669479)) (lf 132506789388489) (lf 3252619) (lf 1126008766681628680)))) (node (node (node (node (lf 13221601413) (lf 747674506507878412) (lf 13221601413) (lf 13221601413)) (node (lf 12416622745) (lf 137455463252086) (lf 12416622745) (lf 12416622745)) (lf 137454927306954) (lf 774708755769425936)) (node (node (lf 46732801187861) (lf 9076680867865308987406) (lf 46732801187861) (lf 46732801187861)) (lf 1613893) (lf 9298276040563618513076) (lf 1144008874291871788)) (node (node (lf 270367) (lf 115459056353306) (lf 270367) (lf 270367)) (lf 61028197523471) (lf 1056893) (lf 7822131139562495524888)) (node (node (lf 11879686313) (lf 111061815083046) (lf 11879686313) (lf 11879686313)) (lf 16846119067) (lf 3293511) (lf 882790193923571720))) (node (node (node (lf 9597722763) (lf 130851279847436) (lf 9597722763) (lf 9597722763)) (node (lf 1126004373065261210) (lf 9224317890641246437426) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 13503584177088541573166) (lf 981874339165716504)) (node (node (lf 12282224793) (lf 9932406804) (lf 12282224793) (lf 12282224793)) (lf 8412670172895966150788) (lf 140204310192311) (lf 918834390481076278)) (node (node (lf 100066833784994) (lf 9002920919765170602010) (lf 100066833784994) (lf 100066833784994)) (lf 185823505596499) (lf 3326221) (lf 9372062981116543303732)) (node (node (lf 1089973376620322978) (lf 9224281855247157641254) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1135026967093543068) (lf 3318163) (lf 909818389160312840))) (node (node (node (lf 6346382602072256233604) (lf 9002677718788222386190) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16980091061) (lf 9224471024023693590598) (lf 16980091061) (lf 16980091061)) (lf 7584211049) (lf 1116982328255512604)) (node (node (lf 50031738724379) (lf 130851816718356) (lf 50031738724379) (lf 50031738724379)) (lf 128106595147973) (lf 69827377979483) (lf 981894680869027912)) (node (node (lf 1417261) (lf 13556596772) (lf 1417261) (lf 1417261)) (lf 117112149942421) (lf 3473693) (lf 11141128230)) (node (node (lf 1098981675520925874) (lf 127556503011396) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 1990819) (lf 3244397) (lf 909824986230177800))) (node (node (node (lf 113811198828687) (lf 107761669537806) (lf 113811198828687) (lf 113811198828687)) (lf 17114325175) (lf 9224480056519836713138) (lf 954855490918711336)) (node (node (lf 10478020867438799912972) (lf 801725399423025178) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 8634058123378647646346) (lf 9298289549712696230074) (lf 1080983768276009050)) (node (node (lf 131403384938639) (lf 1071965570347876388) (lf 131403384938639) (lf 131403384938639)) (lf 5973401673) (lf 3277107) (lf 1125976880843948040)) (node (node (lf 16577388723) (lf 135253487173706) (lf 16577388723) (lf 16577388723)) (lf 132506789159081) (lf 3449251) (lf 1126030756914511880)))) (node (node (node (node (lf 319497) (lf 909804095509135372) (lf 319497) (lf 319497)) (node (lf 16711622809) (lf 9002893911361545863218) (lf 16711622809) (lf 16711622809)) (lf 7181279277) (lf 981874338628845584)) (node (node (lf 86321931657349) (lf 8781559984283183562766) (lf 86321931657349) (lf 86321931657349)) (lf 178125984563269) (lf 9298276040562678857908) (lf 1080959579020197934)) (node (node (lf 1368227) (lf 135250265948186) (lf 1368227) (lf 1368227)) (lf 131405532684431) (lf 3252619) (lf 6862963501421172195358)) (node (node (lf 16174686377) (lf 134151559610406) (lf 16174686377) (lf 16174686377)) (lf 138003407790235) (lf 3260747) (lf 91262015537160))) (node (node (node (lf 13624270987) (lf 7453286323483111211020) (lf 13624270987) (lf 13624270987)) (node (lf 4094124077) (lf 7748542345840383574084) (lf 4094124077) (lf 4094124077)) (lf 132507192090831) (lf 774708756574732316)) (node (node (lf 12215107736) (lf 945837291111481364) (lf 12215107736) (lf 12215107736)) (lf 1468220762757857351) (lf 1144050661371592886) (lf 918836589504331834)) (node (node (lf 31338833174565) (lf 9076897047244492931098) (lf 31338833174565) (lf 31338833174565)) (lf 1089990970819895490) (lf 3277077) (lf 91262015512584)) (node (node (lf 29140480991253) (lf 107764085456946) (lf 29140480991253) (lf 29140480991253)) (lf 6376054815) (lf 3539297) (lf 1125991174495322120))) (node (node (node (lf 7527046286980976582788) (lf 9529753614) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1564735) (lf 9076843030437243453514) (lf 1564735) (lf 1564735)) (lf 132507124957360) (lf 774708756708950046)) (node (node (lf 1270064576834289691) (lf 7231925398996240449556) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 15570903236) (lf 13946306041455445885018) (lf 1080976071694614604)) (node (node (lf 12617908397) (lf 16375513124) (lf 12617908397) (lf 12617908397)) (lf 16443416725) (lf 3490079) (lf 13288128545)) (node (node (lf 1499191) (lf 137452107808836) (lf 1499191) (lf 1499191)) (lf 16443547845) (lf 3285391) (lf 1107983372787269640))) (node (node (node (lf 927837191354318991) (lf 127552879132686) (lf 927837191354318991) (lf 927837191354318991)) (lf 96718788214909369626001440) (lf 66528305913909) (lf 783720904101576748)) (node (node (lf 103914386186381) (lf 1044919782924910618) (lf 103914386186381) (lf 103914386186381)) (lf 42336231399437) (lf 16980599029) (lf 1135039058432458864)) (node (node (lf 1071961176664227982) (lf 1044946171204288548) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8120901657) (lf 3350935) (lf 945833992576417800)) (node (node (lf 9076653869361651925158) (lf 134154512400466) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1080992018976014504) (lf 3277179) (lf 5682263784414951669772)))) (node (node (node (node (lf 581671) (lf 7231871351402665394188) (lf 581671) (lf 581671)) (node (lf 11585104751533025091610) (lf 8781541989675883348018) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 8389238829) (lf 756694357796782104)) (node (node (lf 117110136316053) (lf 9076897040647423164430) (lf 117110136316053) (lf 117110136316053)) (lf 112713432342661) (lf 69826975031351) (lf 918833290969448500)) (node (node (lf 160532187676709) (lf 9224173762259030786074) (lf 160532187676709) (lf 160532187676709)) (lf 1071970524325265550) (lf 3449251) (lf 8855274919476792344620)) (node (node (lf 168228903354419) (lf 8781532975879558823974) (lf 168228903354419) (lf 168228903354419)) (lf 2072795) (lf 3195219) (lf 111055640756232))) (node (node (node (lf 42333143965709) (lf 9002893890470824935436) (lf 42333143965709) (lf 42333143965709)) (node (lf 8389107757) (lf 9076707919149887209540) (lf 8389107757) (lf 8389107757)) (lf 140203773485263) (lf 837759151358033948)) (node (node (lf 10330573028833030774804) (lf 7305658332095684329492) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 117661570228418) (lf 113643749955258445950812216) (lf 981891933633462330)) (node (node (lf 57727112224777) (lf 891803990382395428) (lf 57727112224777) (lf 57727112224777)) (lf 46734814781461) (lf 3424537) (lf 9395511308)) (node (node (lf 101716973740181) (lf 127555295051826) (lf 101716973740181) (lf 101716973740181)) (lf 1925349) (lf 3260771) (lf 13556596744))) (node (node (node (lf 5301854223) (lf 91268994875406) (lf 5301854223) (lf 5301854223)) (node (lf 4228243487) (lf 9224471026222716846154) (lf 4228243487) (lf 4228243487)) (lf 16443662547) (lf 918823944785068062)) (node (node (lf 837756402579759242) (lf 7453367392674450538516) (lf 837756402579759242) (lf 837756402579759242)) (lf 12175328519692063703115) (lf 140204713140459) (lf 981897979403911246)) (node (node (lf 61026049777679) (lf 909824986230177828) (lf 61026049777679) (lf 61026049777679)) (lf 12617996333166656897094) (lf 3260709) (lf 15972810785)) (node (node (lf 101717107957927) (lf 130855172161606) (lf 101717107957927) (lf 101717107957927)) (lf 66527500509225) (lf 3277173) (lf 1107993268392067080))) (node (node (node (lf 82209907429036952849055752) (lf 137448483930126) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1548473) (lf 1675405039931916340) (lf 918828892922937388)) (node (node (lf 846763051944411276) (lf 91269800181786) (lf 846763051944411276) (lf 846763051944411276)) (lf 13758980293) (lf 115457138711704186097745982) (lf 5829855753602429288464)) (node (node (lf 3288702993) (lf 1126010965704917028) (lf 3288702993) (lf 3288702993)) (lf 50033349713947) (lf 3506497) (lf 81366276538376)) (node (node (lf 3825639465) (lf 134155988795496) (lf 3825639465) (lf 3825639465)) (lf 1007723) (lf 3416479) (lf 7453151215494289850380))))) (node (node (node (node (node (lf 1597579) (lf 7453178237092054122508) (lf 1597579) (lf 1597579)) (node (lf 12416639145) (lf 137454926381166) (lf 12416639145) (lf 12416639145)) (lf 16846282987) (lf 734170311808974864)) (node (node (lf 11812348044) (lf 7748515294555805351950) (lf 11812348044) (lf 11812348044)) (lf 1630403) (lf 136905641074869) (lf 1080958479508570156)) (node (node (lf 10671579279) (lf 107762474844186) (lf 10671579279) (lf 10671579279)) (lf 61028197556295) (lf 140204511707326) (lf 8043618164838932889616)) (node (node (lf 11879702697) (lf 97867675353126) (lf 11879702697) (lf 11879702697)) (lf 14698569883) (lf 3293509) (lf 84664811470856))) (node (node (node (lf 40134926016521) (lf 111060070252556) (lf 40134926016521) (lf 40134926016521)) (node (lf 138001260109979) (lf 9002920932959310135346) (lf 138001260109979) (lf 138001260109979)) (lf 69826572574767) (lf 878304192119652376)) (node (node (lf 954862087519273109) (lf 9002704743684521541652) (lf 954862087519273109) (lf 954862087519273109)) (lf 7822338331541218279556) (lf 140204444672215) (lf 1116991674574110772)) (node (node (lf 100617059377319) (lf 7748524308352129875994) (lf 100617059377319) (lf 100617059377319)) (lf 50033618231379) (lf 3293449) (lf 9372026947921477763116)) (node (node (lf 8929061901273753084066) (lf 9224263840848648126502) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 2072781) (lf 3391829) (lf 801731996492808200))) (node (node (node (lf 86321394720901) (lf 81373390077966) (lf 86321394720901) (lf 86321394720901)) (node (lf 16980091067) (lf 7748542346939895201862) (lf 16980091067) (lf 16980091067)) (lf 1144046262788145326) (lf 963859940924637212)) (node (node (lf 1269787) (lf 111060607123476) (lf 1269787) (lf 1269787)) (lf 44535120437257) (lf 136905708339384) (lf 918844286085726280)) (node (node (lf 127555161366694) (lf 11945787428) (lf 127555161366694) (lf 127555161366694)) (lf 16443416787) (lf 3375389) (lf 91262015537185)) (node (node (lf 134702591025301) (lf 108864805060676) (lf 134702591025301) (lf 134702591025301)) (lf 1925315) (lf 3309929) (lf 16509747208))) (node (node (node (lf 113811198713999) (lf 9076545759876487626766) (lf 113811198713999) (lf 113811198713999)) (lf 17114325179) (lf 16846315731) (lf 837761900606865448)) (node (node (lf 15944730714125) (lf 9076843000750429503508) (lf 15944730714125) (lf 15944730714125)) (lf 8634058124478226456770) (lf 9372081034555501134010) (lf 1117010366271782998)) (node (node (lf 131403519221903) (lf 1126007667169984548) (lf 131403519221903) (lf 131403519221903)) (lf 16577650887) (lf 3506479) (lf 76968229961736)) (node (node (lf 105015642841255) (lf 127556905664586) (lf 105015642841255) (lf 105015642841255)) (lf 136904835899593) (lf 3277175) (lf 1107996566926999560)))) (node (node (node (node (lf 13221666949) (lf 9395535884) (lf 13221666949) (lf 13221666949)) (node (lf 16711622837) (lf 7305793456577180106802) (lf 16711622837) (lf 16711622837)) (lf 7584178253) (lf 837759150552727568)) (node (node (lf 1243039678521868309) (lf 9224254820455253835790) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 46734412161093) (lf 9298276040563618382004) (lf 918829992434565166)) (node (node (lf 270365) (lf 127553684439066) (lf 270365) (lf 270365)) (lf 131405532717255) (lf 1056889) (lf 7527046284777389129752)) (node (node (lf 11879686289) (lf 115459861659686) (lf 11879686289) (lf 11879686289)) (lf 138003407855819) (lf 3162443) (lf 1098962979258581000))) (node (node (node (lf 10403029131) (lf 134149814779916) (lf 10403029131) (lf 10403029131)) (node (lf 1126003273486450842) (lf 9076870038840868192306) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 13503521126143666798638) (lf 1134996726496591896)) (node (node (lf 14429708441) (lf 882786895388770324) (lf 14429708441) (lf 14429708441)) (lf 1630279) (lf 1144050661371822294) (lf 981884785264377910)) (node (node (lf 100067236438178) (lf 9002956948562189631514) (lf 100067236438178) (lf 100067236438178)) (lf 120410953392339) (lf 3457297) (lf 8855419042361449857082)) (node (node (lf 1482805) (lf 9224317884044176670758) (lf 1482805) (lf 1482805)) (lf 6376087639) (lf 3408225) (lf 1044926379994693640))) (node (node (node (lf 7526974222789667537028) (lf 9076464695083194810382) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12684992669) (lf 8781596046065551425610) (lf 12684992669) (lf 12684992669)) (lf 111225898279995991730552880) (lf 1134996726765027356)) (node (node (lf 50031738740763) (lf 134150351650836) (lf 50031738740763) (lf 50031738740763)) (lf 127556839325892) (lf 69827377979451) (lf 954875282128011340)) (node (node (lf 3288703013) (lf 14093533220) (lf 3288703013) (lf 3288703013)) (lf 134704470319253) (lf 3490077) (lf 1044926379994693665)) (node (node (lf 1098979476296319124) (lf 130855037943876) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1089999767986520226) (lf 3211631) (lf 945853783786012680))) (node (node (node (lf 783713206245908618) (lf 108861181181966) (lf 783713206245908618) (lf 783713206245908618)) (lf 12819226783) (lf 2007157) (lf 981877088682983464)) (node (node (lf 86322065875085) (lf 891797393312612378) (lf 86322065875085) (lf 86322065875085)) (lf 8634058124478159274122) (lf 2072701) (lf 1117012565295038554)) (node (node (lf 131404458745999) (lf 1098987168514752548) (lf 131404458745999) (lf 131404458745999)) (lf 5973401625) (lf 3309875) (lf 747675606019325960)) (node (node (lf 12819292327) (lf 137452510462026) (lf 12819292327) (lf 12819292327)) (lf 136904835670185) (lf 3187075) (lf 1126035154961088520)))) (node (node (node (node (lf 581641) (lf 1044912086343516172) (lf 581641) (lf 581641)) (node (lf 1531963) (lf 9224254840246463135794) (lf 1531963) (lf 1531963)) (lf 8389533773) (lf 1134996725959720976)) (node (node (lf 99516339658901) (lf 9224281842053018107918) (lf 99516339658901) (lf 99516339658901)) (lf 178126521434181) (lf 2023543) (lf 1135002774548742190)) (node (node (lf 1466531) (lf 137449289236506) (lf 1466531) (lf 1466531)) (lf 130855776895174) (lf 3285391) (lf 9371783745845017919518)) (node (node (lf 16174686353) (lf 135251071254566) (lf 16174686353) (lf 16174686353)) (lf 1126020317460381850) (lf 3293515) (lf 294920))) (node (node (node (lf 13624369291) (lf 9076599801972504543244) (lf 13624369291) (lf 13624369291)) (node (lf 4094124061) (lf 8560199085085080240196) (lf 4094124061) (lf 4094124061)) (lf 140203907735759) (lf 783715955829489692)) (node (node (lf 14362591384) (lf 1098959680723779604) (lf 14362591384) (lf 14362591384)) (lf 118211393167559) (lf 1144050111280234678) (lf 954865386523361338)) (node (node (lf 22542605918217) (lf 9224470999834437779482) (lf 22542605918217) (lf 22542605918217)) (lf 1089990970954113218) (lf 3293461) (lf 270344)) (node (node (lf 64324987412517) (lf 108863597101106) (lf 64324987412517) (lf 64324987412517)) (lf 8523603999) (lf 3162467) (lf 11945787400))) (node (node (node (lf 1171471) (lf 801718802353258510) (lf 1171471) (lf 1171471)) (node (lf 4228341815) (lf 9224416983027188301898) (lf 4228341815) (lf 4228341815)) (lf 16175136944) (lf 810737553727979550)) (node (node (lf 87421711769739) (lf 7305712375291212873748) (lf 87421711769739) (lf 87421711769739)) (lf 1663051) (lf 13946297033705294348346) (lf 1117004868713644108)) (node (node (lf 11812577420) (lf 16509747236) (lf 11812577420) (lf 11812577420)) (lf 134704470204565) (lf 3178789) (lf 13556596769)) (node (node (lf 31339772796967) (lf 111063962566726) (lf 31339772796967) (lf 31339772796967)) (lf 1908841) (lf 3375473) (lf 1125997771565187080))) (node (node (node (lf 927837191354310794) (lf 130851414065166) (lf 927837191354310794) (lf 927837191354310794)) (lf 1564861) (lf 68727329169461) (lf 810742501865848876)) (node (node (lf 12684861595) (lf 1098962979258662938) (lf 12684861595) (lf 12684861595)) (lf 5167996941) (lf 16980549821) (lf 1135043456478969976)) (node (node (lf 1450033) (lf 1071967769371164708) (lf 1450033) (lf 1450033)) (lf 1794139) (lf 3375425) (lf 1071934784021839880)) (node (node (lf 1515577) (lf 135254024044626) (lf 1515577) (lf 1515577)) (lf 1117020815994978472) (lf 3309947) (lf 666609713080860684)))) (node (node (node (node (lf 1677860873) (lf 7305658327697637818380) (lf 1677860873) (lf 1677860873)) (node (lf 103916399648923) (lf 9002902918560800620594) (lf 103916399648923) (lf 103916399648923)) (lf 1639371844128178220) (lf 774708756306296856)) (node (node (lf 117108525670533) (lf 9224470993237368012814) (lf 117108525670533) (lf 117108525670533)) (lf 117111478853765) (lf 1684415537923154006) (lf 954862087988478004)) (node (node (lf 1368103) (lf 7453367395972985421850) (lf 1368103) (lf 1368103)) (lf 5436465225) (lf 3482023) (lf 9371783753541599313964)) (node (node (lf 168229171789875) (lf 9076680881059448520742) (lf 168229171789875) (lf 168229171789875)) (lf 1794205) (lf 3227987) (lf 115454224138248))) (node (node (node (lf 42334217805837) (lf 9224254819355742208012) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389107741) (lf 9224281871739832057924) (lf 8389107741) (lf 8389107741)) (lf 140203773255855) (lf 900809546141335580)) (node (node (lf 10330573028833030774792) (lf 9002758786880050085908) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1646665) (lf 113643749955258445145505848) (lf 1080966176089964602)) (node (node (lf 89464347826477860678582280) (lf 909818389160312868) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 64327135158293) (lf 3244315) (lf 9396297740)) (node (node (lf 134702591025331) (lf 130853829984306) (lf 134702591025331) (lf 134702591025331)) (lf 1990885) (lf 3309923) (lf 14093533192))) (node (node (node (lf 43433863667727) (lf 6567788565847425204238) (lf 43433863667727) (lf 43433863667727)) (node (lf 8523341855) (lf 9224480033421971603530) (lf 8523341855) (lf 8523341855)) (lf 16443662515) (lf 981874339568369694)) (node (node (lf 981871590655615114) (lf 7748524305053594992660) (lf 981871590655615114) (lf 981871590655615114)) (lf 1486246156383649867) (lf 140204713140443) (lf 1135020366734786638)) (node (node (lf 11142328850567662002190) (lf 1125997771565187108) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 12618104422856315822162) (lf 3309861) (lf 16375513121)) (node (node (lf 12416639155) (lf 134153707094086) (lf 12416639155) (lf 12416639155)) (lf 1621361844068098120) (lf 3309941) (lf 1126007667169984520))) (node (node (node (lf 97316511015053) (lf 7231925395697705566222) (lf 97316511015053) (lf 97316511015053)) (lf 1548465) (lf 1675407238955171892) (lf 927836092177694764)) (node (node (lf 1302559) (lf 7453232287984164061210) (lf 1302559) (lf 1302559)) (lf 13758980237) (lf 140204578889967) (lf 5829873768000938803216)) (node (node (lf 7583703085) (lf 1098993765584617508) (lf 7583703085) (lf 7583703085)) (lf 67626072694811) (lf 3547567) (lf 9932275720)) (node (node (lf 3825541145) (lf 135255500439656) (lf 3825541145) (lf 3825541145)) (lf 876619) (lf 3441021) (lf 9224038646573628030988))))))
set_option maxRecDepth 524288 in
private def p21703 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa140044b21850a116c5904b679596178c25143df893e0f7c27c844b08812d961828af896c70bcc14c4b6188d2089c0d54b33956e0ca2595c5bd0b992bde56b82e08be32b0419445ef805e03bc07045ed850e2a422f2c2f705bd17762b885988bb70bcc14a45d586fa0b8a2e6c37d065916ce0c480848b5b0d5c1ea8b1a8b4f043c57b457f86e62caa2bcc50d0b4d15d6087857881830dcc060452f82222cca285c10f0a5d130628784c0897f143c25f40eb821e03aa074c10f01d103b608780ec89fb142c27e44bd8a1e12f203ec11300f902f608880bc89e7143427945518afe15422aac5b30aa915c62ba85708a8b15d42a245398aea14e2296c5750a59150e2d685428a6f16b429b452b8b5a14aa293c5ad0a4d16a62f685a88b8b17542ee45418baa150229ac5d50a69170e2f285cc8a53179429445bf8be217122dac5ef0bb516c62f785c2877716fc1dd43b98b6a0ee22bec5b1077109d62be827496bf045c0044a7d850a29f2080c10d0201040e0868102820b0434082407b822601ea58dc28516352bd61428af495c70a1457142a9850a0aa2175c28905d50a9e14282a6855b0a14156433385160cca198c28b06610c862888320854b0a1415242bb850e0aea15cc28705710cd61458334866f0a2c19b42e785120b9a177c28905dd04ae08a812a85d30a2417442ed85120bb20d6c117035904b608a812c825f04540974129822a04a20d4c1170351069e08b81a6834b045c0d241ab822e06aa2bbc57704e91e7e00a879e96bb041c03842bd850e0c5415e4b3b80662cea5adc35b16b30dec534c2e30ba32b5c1964175877629a42e8415d82ba262a0b8c17104f605d2302c2f3152510c620084308acb18142b24b5786b22cf22e7c557023116e61dd85b90be2173c2174b55880629e22fbc37714f1165e26c85f70b2d2c0e0838b02960b085c55845e78baa179a2fac5d50be92a162018a84953b2a740cf455787762c142ab4b5386ee0cb25a8c5e50ba12d3e20084fb06fe14525a6c40109f614525a5c4fb09b12d26202838114f117ce202838105c5145626c85150be52d1e1bf8b3c968b0fec2e04acf89b22b3c1964b43820e02ea5a0c1d515192cfe1ad8b3d8b7a0cb2218c4fb08612cee0838076967317c42e745c18b820eea59bc2f10ac52cd616082948e43134c39044a18702101453f40c1821e022c0ff80c087b310b41ec84a0889f14442274237821e08dc06680e896670dbc05e4b31836e06ec46b4b2f88ba0a2c1a78334965b002c5484b2b8116125203dc183064601ea594c459164f0f441e74b258c02153e2d9854e964711641e74b2187aa0f3a535c287079d15ee143845d14d512560888494817f09d405f857b0a7b17b429e4b1f8af609d22d7c10f01960ec42d780ea963b00d4004452f847e03b228fc51f0a5d175e2eb85538c0a154a58dc00f05592bd60078af4892b030424a80ec8ad715ac2f1c5f10bc52c6610d8a8c962f045422f81c503d206a2158c2b1052d2c2e14c8b0b023529b653683ba952300bc00445fd8b020a622dbc5b70775158e1dd8a9105bd152614a8b0b023112562a485fd0a75123e24a83bf091d14862908562962b00c40044b13806e00222fdc5fd0bf5169e238837109820d0c2d385e896232c3414c4b0f8776144c2db4b0d8b12146c08e4b0b8abe161e2d6858696132b4c2f44b07852a16061dd8581160b17bc2db4b038066038a580c10701bd29d617a8a7495ff0d8c57c4afd8066002257dc1bb02392bde1d78af695f30a1c15e4af78b5e03b257ac3d305592bce122826105052bc6142839907360ab2217c44d085d0aae14282aa95df04540a24aed879600222f5c02f0099147628e85ea8b5f0ee42a485fd0b5d169e2fe85a68c0718143014aeb93020df44be4ae981aa167c29fc5e50a7d2b9e10d882095cb086c4da4ae387a60aaa570c3ef09912b7e1f7848a95bb11841e74adb84920732568c28515a12b6623483ce95af164c2cf4ad58a8617de2d685f68af308fc2bc45738c0a15ca2bcc50d04ea03b42bc8ad38bfa1522568c34d06692b3e2cf8acd8bca17ca2d5c0070579168e30285aa8a33168c23f85190bbd172e2f785ca959716e41dd458d8b5a1632564c30514f12b1e1b180ba8b17162c2f8859c8b2717942c9456d8b0217bc2b445178a2e15b22b0c33b1569146e28d85608a27144c2ab811c958b0cec561c32b15830a6455fca730b352af600780088a6317bc2984abb81ce034a55cc35906592abe0cf8aaf06552ade2d685a28b7b16f41dd4ab587760cac2dec5bd0b4317542d04ab3859a0fc228bc517150316f45404ab1865a0684557c5a30b5a15ba556c1db151b0eec54681a095570bdc53f4aa985ee2a4a553c0e701252a960ed81a0954716f41dd4aa1952a2a7e08e8a9d8ad22a6e2f7855695332a5454bca8d07752a560db819e95270ffc53f4a9194d2164a547c3bb033e2a362de8a8b8baa15b2544c02d00e52a1e1788a7e94f329e41714a8587760c1c2df8a8305c529d61708a7505292a0e2d6859695030fec1dd4a7f94f20b8253ec00d14dd29ee2898581052d29e628a859294ef0bcc170829914eb163c539c5ef0b0129c6073804494df00b40044a6d8b7217c42c545158a2a16ee2dd83ba94d70d8c19b4a698bca16ea533c30705c50c86190818107b6113a532c2b7059d) (ReplayFast.packedGroup 6 0xa5a601c287185d2e7e65081a88aab0594097420383e604ba05fc375040602fa082c555020914660db85190651142625d8c0289d313b427484610a11136e26d8b9e82eb10040ba4cc5862632ca252c4fb0949329e1e884c307e10fce1e884c307e510b659c842c8ba317441704c5386f629fa4b2c3fd194d22de1db8c528bd317a426048af86b62eca2cbc40304360e042f984fb0b2d1d3e1cd8b728e771cec45b833d12c91cee19d833f115d1cd610f81aa877314fc06843b387661cec09c8734876704dc09e874e86db0db41d983b8998707cc6404413882611fa574cc9f06fe2ba2660c5bf0ab132fe0ab867c997b00045804cbb8b0a168465b4079801a01e265cc46718bd32de19e832a996b0fec2db4cb388120bba658c5350ab932be16683d307e932b60a8811899570fec38c4acf88022b3a038c31100e12a3e0da8a8e995306d40cf448d89861232653c4f11795097e07481010aa6151a081c3b704be040a652c23f09e5328e22f81a889c313842834ca18416081409640218a6e161c0488021052d327e1bf832c993b00cc602c10716060e7c06e415981760da423581a9048206b20abc15704fe0562227c4031809060e0c18323089d1eae00c87aa99370dfc1954c99878a325e097812d035206b41318187041632560e1828299270cec55fc329157e0a5a648c03506220baa223caf9088a111c20384ac991f0b5415c4c8d88120c4c1754c8b83de04ba644c2730215321e104812c88931104224818b8316115a5dcc37b177132161bd832a99070b2c14a45458a8a1662640c16d025d31fe1b380b898fb13242584c7b85860a5263cc211016931de1ad8b8298eb0d0414b4c73856e12ba3d6c017003a1eb2638c18b08a931be2218b8f025531b60ea80b898d70e3c1764c6985e60b7a633c03508160bb2632c36508c60cca570c21315c112b613684ad0a09318e0cb808698c3002c0514c5f87360e8419a423180a6013c0c78084845f050c0f2812c83a308bc13b8230839f074413e81ce98bb0a6462dc5870bbd316623f832b156e177a55cc3771571315e2ab8b8a98ab0cfc55a4c5384be13f2628c1b9152d0f8656585bf07c1300e2df85e307c62e6c251458395f2160c1828c02989f03942988092989b2adc1954c4b956e0b8c1828ab915f12b261ac8ac915f12d760198b5c8b1f172c2c745cf82a2173a624c5570235311e1be832a985308042604c17982e30a2622ca8b0339310e01780ef00a5310617982950b0e0ffc1dd4c3f87b6046261ec1af1877002c07780aa967b0ddc59e4acf89f62b3a61cc03707220bb261bc2d5057530d61ff85629867161c14b4c3186b62cca617c115079d30b60438c2b816601ba614c4fb093d2f2e5e58420984f06ec08d417582ea10c2612c363066d308e20083ba961b2c3414a4c2185ea158a60fc03301ba011c0374c1d8b020a5a60dc37b065930661bd8b3c982f179c5514a97952e067260ac36715f1304e1b382ba80eb02cc03a4c1185822c1a284c43f0a1130360368c0c981f062c229417182e205cc0c3812c981b09bc0854c0b8422031238cc44d1796107a387c46707260cd2382c2f70e0a1c3c0128718981301c4603c189010d1e3600a878c980b0c1c16f4c038b260b7a600c2bf05752ffe06280b497a70bcc5e94bfd83aa04b25fdca1d0fa3005c3e84bf9848208a25fbcbcf17412a461458a9097eb0a2c57e4bf3849206141414bf189760f8a244c45b091213b25f7c33b08fd2fb60ed819c88f712ec23d483385ee0bcc419481d85ee0bcc40e4beb844e2c0a5f4c37d0b760eec2c98ab717112f9e5c385cc97cb0d6457c4be394e62d8a3d5c0130f552f861ac832897bf0ca45eec2bf06b20aea5e3c4b909152dd65ba82e28adb0d8c1c28bc680ab15b40cf405180aa00040284bdb88ce0e1419a4b6596ca0b8a5ecc12b07da11123e7c0170f9d2f5e233800317ab0ab41cd833497a70b841bb833506720a625e8c36305752f3e1828afe979b0bcc5e243df89760f7a5e5c5cb0b6d2f261a58332978f119c19b4bc587762dee2c38ba1060a2dea5e1c07f00992dbe0a1812a844b03bc00585ef014a02ac110822516dd0a46194859f0b36164c53982df16ee0a425e0c407164d2efe0a181e302592ef607a80dc97770c1c2b14ba3859a2e9415c83050ac60f4c1ac82f117460a925dcc2e312db2b5c19547a192da005c3d04bb7880e2c821f0c44d07c12ed60b28141828204aa5d9c33f06512c9e22d8b2697632a2c0cf4b8386fa2e0a5d7cad705c52eb625c83f297570ce419544eb859a0ae2274c4eb078a13a25d4c13702312e9e18382b48f3700543cd4ba5859a0aea5d1c33916652e861798562972b0f4c1dd8a83156e0b7c1788b9505492e7e14283d3079d2e760db819c97370754098812c973312ec23e4b3396660eea5cbc10700dd2e5619c832897270bcc1be8a7e8bf7088411282828bd317a42fd84f280f30c04156404380f2010a5c8c1c516c12e3e0ca8456971b0bcc19e8298971704f408c4b898b9a0b8c5c3c35916c92e161be82b905760c141ac8b8385c62b5c2e64b81826204aa5bfcab70abd2df60b6812a96f70ae415f829496f30c5415c4a9f836a2a7a5bbc2bf16eb0c1415c4b7388b613d42764b71836e2a7e54f819c96df08341414b6d83d204ba5b5c46903d206b25b4c02f001a)) (q (ReplayFast.packedGroup 6 0x100c44b4ded86b62b3a6f5c37f0ac137a622c84c30915365e54585f5033e365c26b4de786fa27ba158c5b7166629cc1584de593c610144eb4de393c610044ee4de186fe0df45244ddf86b60c1c5c14ddd86fe29222dec35b193e10142de4ddb880a2a8a4bbc97d080225da26ac4fb09a93766201840514612e261be85a50b322e226ebc86b1bab004c3db4dd3880a17026e8c01910a9373e2028ac89b9b33d42494d938672364a5a5c4011695129620084a49b9721546e4c0130f2d12be19d84ae95830cf417582ef05e20ddc5608cb69b8f004c3d24dc593f210044f94dc393ca10144fc4dc193de10044f44c4b9506312a5efc33b17bd36fe29f80d28fd704dc3f54dbd836e36c2564c37b159230626ddc40506f615826dcc0130f6936de1be89ac9b6b06e466a4db3831e347a658ccb1023536760ea8d9c988b31146a44db19a06170255ccab905d136be1888af899db281c22d8a02895f06dc6828d0306b233b2136c26d095d36b618a8b7d00ea111e22383ed0571129655185e7094936ae00987c29977004c4384b8d971a0dec65d4c7388b231ca6d4c21b0341369e29f85ba98e7130c2484435886a10f422c8ca7098631ca6d2c3550925368e1c082e09b4300543df4d9f87160ba26cec3590949111e18a816d088e32026cdc4930916083c2634cd38812334a6ccc21b1559365e2778d929b2b086c4ac4d93835e124a6c8c1b912dd363e00987ba9b1b0efc1b384b29b1709c421f85069b130d6464f4d8790e6361600987be9b072a6c5c54c3f85f6054461f442f87f610ba6c0c4030b8135fe1a088c89ac70ffc6b14d7d827a35226bdc3ff179935360da8d4c98d30bcc2c38a8318d20a526bcc1b507f635326b5c85d062a264a5f3c37d08062f9a6a9cd530341350e6b58d429aef09ec0aa4d7588060c2c53c4be79ae62adc5f38a7899e3100c6784d7388060eea6b8c39505d934f61c48d708b070fec4664075857a0c540b68c8116fa34f403a429185220d642c14d7185fe0bb26b7c2cb07c135b62d2858917bd35ae19e8d2499e30cf46788d60982f0a6460b832a99e30afc6784d698436278a290c3050a41359e165813d07c11c661fd82fb02a21c62667c99107a22652136c4b304da141a648cc910622333a57bc3ff15ed359619f832a95ef0bcc57b4a6d880629b26adc3ff1abd35362e08a970a36356a5cdcd4d0b81066e5cd819a9ac70fec4f44d61867a30726afc37d077629e455b8c47856617322d4cab71a0d0d0e2d4834295ef0df457b833b188d3576295855e9ab72e6c6a44d5587fe0bcc6084afb802e1e222ecc15115f516e617d85fc8a43056c2dc4321867a355209fc321027e14842ec4b3585f62cd26acc1b7036a233a6abc1511035355619d88ce9aa703546a8c5430add353e00b87a49a9b146c6a44415868206ec20a4d4b872a0bba6a4c1b50235351e1fe8b189a8b005c3dc4d43836a341a6a0c3fb139d34fe0978207025534f60c98d3491d30fec4744bef89e22fba69dc0a71a7306bc08d4d3787f626fa209c33b036e104a69ac12b025e078c0a54475827a11d2682c33b1a0930fe1dd85bb0b6e161c2e18a9b187e0a522c5c1f302590ad62c582b4996332c40484d3384360ff454c4d3196fe309a63ac2c318e934be1ff85c09a5b170428d8c269a570fec4ee4c3f987e107a694c33b067a2382634cb7718d1349e17885fc9a4b161c55b8bdf97be0a5a691cc5b08f934861d082309a3f09240aa44c9841e132268ec0e501a5346e098811a9a3308340524d1787fe21c2674c0f90149339e1bb86048ab7047421085c30ab5104e6748ce70825345607c80528eeb005c3ba4d1384e212c2687c2611a1d2e0628d815b1702046a061c0c3016204b4688c12f030e052a5ddc3fb05e62eea63cc1e318f204b2687c263025d22061fd83ba909b03e40554849909221340da888080a3090c0284d0d82363116622855c9a07146c2b88d02909306dc0dd884887bb166c54d8a730b6a046c14b83dd08f9342e1be82e09a13085c54a4d078abe15bc681cd030235144e20e85129a0b06dc19485190b362a6c539811d083a0a62681c13117fa06725f1c37d17c60caa680c1eb035133fe1ff8581171933f60f481a887cf0f9c2594cfb979e17ca67cc3fb10ed33c667882ba99ef157c08d4cf587320e841764be397c6166a679c30f15f132e61878afe90970ffc4254b5f80162d7a635ccb918d533b62c48cec99e30d645994cef953615a454a4b9387fe2e4a676cc01052d160e2c18b6292db25b41704475823611d41f14ceb87fe339617985fc882b33a420a8413853216242c2851b0b8a104c08e4415882a104408e8ce508fd33a655185c10bfa171428d847f083a0472549c3771525339e20a8411023a2fbc672c5c50ab9338e1fe83ff112d29de1bd840514ed33861bd84051569337e1ac81d5097212ca66ec30f1829336e0d084d919b3075427c84b699af086c1bf8ab099ab086c1bf8aae99a70c3c668c2eb199f0e6c1774c1786ee0bc417645b987f616e25d0c401182d02fe08880be87c30fec1f0436d87fe2e8218fc31f06d92f2622e8bc8999b101c56e4c6987fe31a25ebc3c317ad05261ea800f06ae0aaa0a3c1490502051a3d5c01b0f5501c601a80709887002c6214c6b881631aa665c2730a09332610a84c8998f11ac0d64c2f8596) (q (ReplayFast.packedGroup 6 0xa6608a800301220f0c1548989000a0f24176898d01420f3419b82bb131e262c14c89970986264416086cd0d961b1c19382db05610a661ad86e50d961b4414782db1665024608a83cd01220cdc4c780a108de0f0c002811707520e841d385df0926262414c85190dc21924378833d047e22ec0e48303007203b42a7860109e6132c2c486bb0cd3074432bc22b04ca037a2c4c115022e261c00282170436157607088fc8a33045414c898d01220e841e183cd01420e9c24981af022e261c19b898f07920dec4cc8b73042e0f760cf8a8b05930ffc5514299874204541e68091066e263c49d82ff07b9024617880a1022a045c4c3893b079a0f0c1d483a118be0e9c24981af0122263417f881b02ae054408e86850d1615741638bb081230f0c1e680a10916124c10781af022a045c4c3898f06b2000c0028091042e067c2b78ab70b9a23f406f8241039608c605780a481230454050800507922dcc070899911fa101411840298142045408b898712760f341e18335165e0ce41a588bb131206d414c8b0b0b1204c429c80910f4a04f401489910d36121c1fb42318b9a2b5c685422181de037a050c115022e261c49d83cd00060f0c1e4899505920d6405089890cae263c11882ad0736146419f88bb0cd22a542b78ab7065a0bf44c6837b0b9a266447e83a709da08841d480a51c2202aa334c519022a0b2400180a113120f0c11882ad0736045c4c3893b132a06dc1e683c9042e19a435183a70de213b423889990dde133c10786f3094e1312334c115000602844c483c304620ab41d38115000602844c483c304620ab41cd82170cae263c1e683c909da26641bd82fd13190b1e10b83cd022a0f2427782c68a3304541648003014226241e18231055a0e6c08b89870cae263c1ac899512760f341e483290a321b842d284ef0ae22a5410b82c789a213b44cc4231822a195c4c780a113120b241ac823106720a6c19482c70b35195e08a80a113120f3400183c3068a2f52050c23105920d6415f8115132a045c4c383cd1926263c0508339066a0e144cc839d070e23f40e8821b09e21b0a050c1151276045c4c3899504620afc16483591926263c0db82970b12161428d85710b8a047423f8657152a0b2419784ef022a045c4c3893b132a06dc1e683c9042e13b44cc84d10d4602840e74657879a0cd41cd841d0d9d028610b8115022e261c1e680050792028419780e109da195a164c231057e045449d8995022e261c0db82c9131219a44c7833b157e0a5c2c485850ae216842e2868308f919a608b8669039e0f341a483328cd3045449d82c9131208c415f8995022e261c0db83cd0d4219a419c82970b1216142b885a10b8a11f4341898f0d930e6419b4683822a24ec08b8987036e0f3466f819d0936265a334c115022e261c49d81b7079a0ccc34f833b131d0b2616485de8caf23f410d89988bbf04541e68333131e000c1e1893b15e201e41eec81b02ae05443428681064e1a0a164c231022a045c4c3893b132a06dc00183c3000a0f2414d8af106a60e941a28cf5039e263c4c686a306fa0b1c47e85691a120382163c339022a24ec4ca8117130e06dc0018005153616d408e847f029a10740a8869d1036073c050805284630f7408a8117130e24ec4ca81b7079a000c1e18e23131208c434f833b0682263c45d8335073e02aa118c1150f4a045c4c3893b132a06dc1ee869b0786000c712898b0572388c4c482c9058e1d3400283c9074a0e8c1d08cf5073218e4354869d131a1a8c11f82f5103616bc118804f00ca195a1eec1150786000c2ef898b0576388c4c48359022e0f744c886c9039a09fc4ca8aef07ee13141b08e1b131d177e08b811507ba264436481cd04fe073c49d8995130e06dc00183c315de0fdc25c866913120aac19c809d069a11f44c785df0bc22adc2b88329033a0d646364669822a0f744c883c30d92045c0e6827f15de0fdc25c893b0f4a092c0e78995130e06dc00182c30cd2029419c8d23052d1b261e1820b041e0fda334c117039e04541ee8991132a0f0c106809d039a1b2413f833b15de263c1fb8c6509890b161eb81151276051c3d282c5027a19a2712c1151a9d0f7608a8e1d022a265408b89871276000c1e182bb06b20d8c4c783dd1312388e15583a105510f760db833b07ba0ca2710c01b10b9387e179898c9c3b353c4c54e1b822a045c4c38d0512751a5634a867508321a5a6bfc33b1afd38660a8811c9c2f00dc4754add822a2b72591c115164512361e8848c9bd30f446f44d4b806e352a68dc0371a352f4e1ff8bd29c2b00dc47e4e1381de0372708c20d0399383e63d87c094df0a1c5374e0d8062334a3f0c0150fc1382e144811508162c9a704cd031ad9337e19d81b708fa0ca466f819c9c0f21e4659c0130f89305e2d28589182d16ae187832b06520ddc1ac85ab1965381608a8b1d85122c72701c311057138063e4801310f9324601a8c90891b1164246458d88060c1c1dd8b330b1a2e9c147856295830c145604dff802e1eda6fec0170f8d37ee00b87968b5316a465b4df98806357a6fbc2c11beb0d6c55f4d718b4a162419d8c169a97102c6b84d1b8816352a2b9c1af1a35128e249848b035e12e40ce856b094508762b9821c811f043c088808e9be707c40b4812e9be30fdc0ca84529bdf005c3e448979136) (ReplayFast.packedGroup 6 0x3a433c80c704ca2fe209dc3d7022a0ecc3a3813b0e652d66007834d17a92d5605b87a3935202ea3ccc107016d1e160f9836715f20aec097812d186e0fbc3a68d8b096910b6226842d15951df63c287990f4606e43be47858f0a1f4c0dd87808f0b06dc0da87848d931b241994aed822e2bb40d644918416124259cc065021609ec0424b2386f629e2589c3fd07fe27ba575c01d003221ba571c40b19212b5e0d681a91a1e09041414a9d877e292e6128363148d25b619d896c948f0e6419945d1880a0dec2e842c583da0b12520c035198928d60838b43016e26a610480c4924f1ed400b8013134e21a41b182bd13660d141998331078a0ddc57f8c91060a2d544d649259aba010a490c28507aa2c8a48fc37d155124060a88b8a91ff0c1c2f942e186f60b8216fc3ff05bd136600584d891e700d464648f1880a2d623a6c46109651bae0db8d0c8dcf0ffc2f246d1867a2afa365c13702351b1e0da8c4485430a8419a46a1880a2a62341c2cd15c510ce258843307e1196e1bb8a7e8c4f0f4c1fb462586ee2cba2ffc1eb030f04b40c3812e8bbf119468045d38326021a2cec26904c609e413b81d30396162622f81ac8ad709ac05c455d8aba24946ee8a468abb15745258381124d15761be837b125514de1448b128a5f189431380088a33196432d80088a27092c0e543b98772167a27cc2f5008113ce1a380a089b300c417f8d14893f117c64b4499867e36d2181c43109f60c0a0f0c1e1037a06a20b5c16b1915124605183a5015106ae22f81aa89131224248837d06fe28fa248ca41070228d2244c92312420dec48f4481890223ec479837b11e11206575838106fe25ca208c411135e24041c089a8882310441bf837b11fd10466db8902881f11ac19a432b8876303a181c4d90bea174a16dcb3908610b3e10680b48593037413581ac858b11940d642a983d204a20d8c1970105028622e83348123116c6cd405585ea206a014c029073200a41bb811501420d64048898f065a166c54d8054812300a41c18115131a04541e18003079a2f54048898880ab0154014811512760e7c1cd82a88143015401480a1022a24ec1e6800307860b144c582bb073e0afc1cd8af1073a06c44c4848b023a157c54d8587052a0b541f485b70822103c37a42c5822a045c4c383cd0666263c02a802906ee028416282cf132e0d6c196859d0b4a178c2b8819f033a075416480ba859f0e746f442c5855e00a408a800307862644162839b055a0b3a164c115079a0ccc4c7802901420f0c4cb835b059213e4665849f09be2f1a164c0550d42085c05083cd022a0f2437584990dce120c37484e7099e2662163c2f505c102661d580aa80ab02841e683c3035e0154249839d00510246673802880ab0e64014c0a1022a00141e4809105da2634014833900aa22ec1ab8ceb1311015608a8099133224ec08b8987036a00a400283c901220bb44c680a100aa085c244869d05e60d444c4405580aa14dc2b781151276045c654898680ab045449d8117130e06d401483390126015454e81151276045c4c381b501ca0244154c11d0363045449d8003000a05340298d5680ab039402a8115000a085c066855c8133045449d8117130e06d40148339013214d454580930362067a04cc115000a0f2404882ed1bb6263202ac0290672028408a8117130e24ec02a88bb036a02644cc82a913120d2c4c7832b155e166c6278588855304540488302836303942c44099814200a408a893b022e261c02a88bb036a1a8c04886d3067200141e482ed131a122410b8aaf131e0d2c154405581221b4c0148115000a0f24176898d05920282014c115000a0f2404882ed131a000c1e182ad13120bcc08a893b000602441e182ad13120f3401480a1092206bc24584ef066a263c00283c905da263436786d3067a0df445d88fd07fe156c0a681511886206a014c0910142045408b898700060f0c01482bf01320ab44c481b1035e120c16d86d30db20a54163805485b704540018091078602641568989000a0f241768e1e853303e41d641b1822a0f3404c800301220f0c1568989000a0f24176898d0142124c1798115079a026419a898f000602441e182ad131200141e482ed131a1b3c369833d06fa22ec2ef88fc8133045400283c901220bb44c680a108de045c4c3893b0672120424382990da61b6434e81b5036206cc45d8357069e26244c785f106f60df427985ff0c0214f42a780e90c8202642978628853302842438481022a00141e4809105da263414c88bb05930d5c154c2f313110a6608a8117130e24ec0da86a30d520b1c0cf85130ad100a608a800507920244176898d00060f0c15489890532263c179802885330a641ac8115000602441e182a9131212e400283c905da26340508117130e0f3416d89970a320dec1be899911fa0b241948339067a22ec2b582f30bbd15ae24984e509da06bc27c8217093e15ac0cf45df8142045449d84831876206c0a88cbe8593045400283c901220bb44c685a10591146608a800301220f0c1548989060700141e482ed131a0bcc36942db822a000c04883c30552262405084c313220b6c36682c11826262a16dc1150142130c4c88299094e24ec001809107860aa44c4800507920bb44c683cd06f60df44cc88fd09ca120424183ff19fe30fc45d8c3b1035)))) (q (q (ReplayFast.packedGroup 6 0x1b14266807c826b00141e4837705de141c18984370106042c35f860f0cb20c8c01d85ae8243033448940bf87920f341bb84ed0c6a193c31e84d100fb26140a88844809700141bb80e107920f3427683350006029408a8481082201f4025864f0c7a1344505404b8112000c08a80050196033428c80af015a0514025407d925a24bc1bd893680971b0c36086b70d721aac333832703f604e42bc4025813a000c08b824d075600940e78d19039900961ce83c9000a0e9c17683cd013a0cd41d5824d004e06bc08b846f090613d401281cb0112012c03e80bf01be099407040bf84f62c4c001800500a6045408b81d10902104405f80e5026a18f4067863115de09ac13786330c76048431b41358476033435a86c10d6e00fc1b8813501d902fe0a9863480fb0f3404e839d066a000c1d384f5004e09341d5846f0906009408b81cb0112029402583c9000a0bb411580e1022a1044240828302ee2c4c02981af017e18d432686450c7a03942878371046a033c03e8631015a02bc31d8647096607ec12b832709361d8c58f40bf817e054e34086890cf20dc411b813580fa152a05fc0bf019a03960a8880280fb147403e8c48817f08ec35a86c10d6e00fc1b880ed0a96147403e8667032a106c35f407d840204e4260404b822e1a1437786e10da6192411d8371007e043c076854b0a9e147403e822b00961aea03ec50f04aa09ec577866f02f6080413a404b850605dc02582010cde065420d86ec8097143c08a811704ea12f412b849703ea1aba012c003000a014c1e482ed07860ab41e68335022e09e414081f70416083410281c70456038401286850c5a1b843698649011600fc3fe82f30ff50096001800500a604542408411004a18d432686330c3218ec31e850f02f604dc12b8235017d0096043811508221204012860d0c22184c303860b047600fc09b857e804b0f0c00182ad09120454208848100b6012c03e86b70c5619b406680250ec901f6045833d0c3a04dc3b5407b8d9e022c314405b807600f433e404b8ffa1ffc1c087f4804f012c01383a707560dba025c249013a000c08b81cf15b60a041068ce902a5009e124809d079a0f0c08b848b041e072c03d8377004e0a640ab40279a3e012c08780e5013a045c12483cd0786122c10781cb05e201ec044846f090e05340d783c904f605dc0c78185031a055c17f82d9026a0fd42638c13004e1b8c37a805b0a220c8c18b83430886129c3744027822e142c2a6854f0a3e180465284cb09a208ac33386bf0d660c8c013807c85b3045c30b850b0a9e180465284cb09a208ac3074135813a121c08b8249079a0f0c245820f0396022403d80e50096063c0c2818d02ae0bfc0bb827b021e0ea41788377066a11bc0a68005026a142c2a6854f0a3e180465284cb09a208ac35f80e106460be403e41358786027403c83cd06ee0cd423781af0dc61bd4288832306861ba402d8a65056e0fcc1b4405b8d2e1bd41e484450dbe2a246b1805b0852156c42d404b87520394325864f0a1a0274322811704920f341e1848b041e072c00180a500f60ddc044846f022a00140ab8d1f00f2012c17f827b030a063430482d90c6e18cc08983230686191c09a863f092a0fcc0fa863b015e048406f8374892b18dc30483cd022a0f242638a650956129c3218a890c76139402d812110d104d631986090c960f0c08a82bf004e0f6c1fa87af0162048431d40e58322347a03dc07b01ca0ea41cd864881cb045c12483cd013a0f0c245820f0396055c07c813480f7045c12483cd013a0f0c245820f0396022423780e500f61bc41cd836e80f703942438249000a045c285854d0a9e055c68f851f0c0204d413d818f030a0644652839b0c2a1a4c37684cb00f608ac02b805901c2042c32f44878072055a1a1c3af064e0dac1a1857c86eb0f3462f81150792045c114874f082102761d283a1013a0dbe09a815685f3132c08a84d10902104409b866685b3045c26584d1045618f209ac003000a013c6d98052813b0e9409a83a30d160e8433e83c900060014029839919ea045c20b8687013a073c5d884870e8e0d1c2298375104e1a2c20b86870d0a0f341e482f305b220ec33f837b086e139441f409d874a04d431a83a30d1608fc28683990d0a0e8433e8003000a014c1e48cf5022e02241aa83530692027430f837506de0be440a436f85e6208a17cc8431072210441a8d0505f20dbc2d3437585f60bdc4e44135800600141d283a100a60e8c1e48cf5067206bc08b8375039e02241a98349013a2e2c09a803f02a200a44a7894d12920a461ff801d0522252a09ac80f0476045c01488271052208c410882f05e62c2c6828629026a04dc1b7849486eb0d545d884870e8e11bc1d183a1000600141d28053022e2e2c11d8bc70db21bdc01f841b0dea115c1eb88070482072c13c81f7041a08a431780c706ea03ac58484c0900f0e641d186f107421b641a383a50792001467a8b7301c21b0c24480cd05e6201a5e3c3a107460e945c5823b06aa2ec41a3848708de0f24001800500a60e6467a841d08321b4c36b86d508ae0f5c5e3824116e6038435a848109a203340a8880a978f045c0e5827903ee083431483750bd2132c268822b0d692ec608b827f0502072a5c5c64f083a19023a3c3cd00060f0c1a882ad074e122a399c117046e) (q (ReplayFast.packedGroup 6 0x4d60fd8830821304d441140db90260bcc40a409781ca200203dc07b00b2107435a807d0c820274012804b0006001401380530786025c11e850d079a122c08b84190daa036c02d81510c22251c4ac81970362086c22b88eb09860374084850481b71ad441881c70c82043c00281170052203c410814f0436039407580dd0a9e332c13a84a903ae1ab203dc059083a1ad403e8641013a0094025846f00060014013805307860eb404b823d055a0f3424584cb070a0e241c68ca50bf218042b2854f08321b5409080eb01da0324044807b0cba2ec40568c8908ae114c356805707d6109421c82570cd61a3c0bd815e812f0f341e484e7083a1ad436d84cf1062020e0a8895880b3009403e81531716054c08b8241012e08ac131826704f6009404e807d075a074406d80c7079a0f0c025848b041e072c0448003000a009c029823b01d2151c2a98179083a1be433086970206015c02c80830c2d05e636d865d0d1e040c02b8059010618420a9c1170482025c115826704aa009404e807d075a074406d80c7079a0f0c025848b041e072c04480270d1618d43468655047e0edc12f40978482009c012809d00fa0eb4025846f022e132c271838d045209ec1328263012e1a2c31a868d0caa19d465285f90c0622dc212842708a61a1a04bc025013a01f41d6838d07120e1400183c3055a025c090c151129e25344a48b9311d5025e08b8241004a027403e83ad071a08a4132827b04aa138c26583cd0786012c245820f039602242378b8b047603b42a3854f0c06180404b8ca50db1025e20d841d0dea1be43308453076e109427e407d879a009404e83c30096122c1078027035e0f2408b824b07520e7c0e580f301f201f411481d104ce139203ec3c9079a13b403e82190cf101f61e683350786000c156807d0d16054c090407d87920f0c00282ed16260f3419a8003055a025c03e8120812f0f2400282ed079a0cd43428b0f0901012e0128027013a0f3408a80050792045c0e7804b04960ea41cf80f301f2025c0e6833505da09e40fb820f041608a427681790d161a1430f86810cf21a243318411090213441b9823908e204e42f4417987920f3427683350786000c1568219024201f40a9c3c9000a0bb43788151090104861e4800505da20c409086d90de2122409ac2f3104d048620e84d10da501f61e4800505da054420e84810da5012e08b81cf01120094013809d079a000c08a80050792029410681cd04ee09fc119824100fa043c02584ed09ce0e6c02981210d161b64361803f01da106c2a786f508a610e427f869703ea05e412c86b100521cfc41081d704e904860018005004e0f2408b809d039e029410681cd04820f34012804b09da0e6c029807d04fe022409086010a9e142c02d813502a504861e48027004a045c04e81cf0006029410681cd04820f3402584ed0736139c265807d04fe32940be867d0d02105c23886870d120484229417d883a106436786d508e2114c36b812189fe1312025c07d0096045c04e81cf0006029410681cd04fe009401383c302422bc403c86f10d0a021c30a803b030a20c2090c07d021e012c08b809d039e000c052820d039a0904119827f04ee02240128027079a00140bf8c5f07361bc407086850dc21aec286817d00720134076855103f2197c064812083f3042c03280af15f21b7437282d1063e1b320bec089022a021c30a803b02fa20bc10080c90cbe02b40a286af0cde095c0fc85748403201419d880882ff01f408b809d039e000c052820d039a09040128027000a0eb4029817f0432080401f81510db2255427889588403080441842198d86107435a4201830a1b640fdc11710462084179821b104e0e2c40141c7822e0864410418589e220ba0bfc027004a000c002805300fa045c04e81cf014a08340e6823304fe022433e868b0d02105c343845708a60f5c0bb80ed0a9614740bf828f0cf62bbc1f486630d120dc42388c2882ff20f4278883e82ef19f401e82fb05ee183404188f31391054e043860c826b00fc0438610819f041c06e407d8096009401386350c920e6c5c5404b800a045c04e81cf0006029410681cd04820ddc07083c9079a009427683ad04fe012c03e80cf0dc61adc05fc0cd017d033e10684c50792045c0e68241079a00941bb84ed013a0cd406786c3019a243448b832709a61ba425386f8819f083426284c90792045c0e68241079a00941bb84ed013a0cd413f82770006045400280cf0242032c28c810b015e02b40a284b70d56199c2838a41024a1042090c91709e2244a067c3cd06ee0cd40018115019a0484268890d12060cec491868305fa00742ae407d800a0ddc07083c9079a13b419a8003014a045432786450c7a134448b80cf0c6202bc0a286470c660c9c4d787eb1301012e0028117013a073c00180a5041a0734120837701c20224012804b00fa193432784710c8901f604e8025048201f41e483cd06ee13b419a823304fe09dc013810f019a08dc2a5854f0a3a02fc34586f70dc6143c1b8891709a61be42828497121a0c9c37484ad0d6207ec12b8275097e05fc1eb84570de902fe268891680fb1b0c36084710d6d012e0028117013a073c00180a5041a0734120837701c20f241e6802509da0eb4119827f04ee009c02582ff017e048433c86c30d821adc2868371026a) (ReplayFast.packedGroup 6 0xf3400183c3022e1aa420b841d0d4a19dc0c8815702aa09f412782430c7202341cc8af109261a7c055808b11b2235446d807d070613c419d8a2c8117009404580c50c4101de012811700ee027434e809705ee19dc410841d00761aa204ec025079a000c1e1811718be0e9c1d483a11376124c34f80ab13820cfc460409782ae00941e680030786045c34e803b05e61aa420b86a5032205541278243011a0e6457884930d3e02ac46a8a15067e13c45098385142d023634c86390d520f3400283c9022e1a8c07084ed019a134448e4077822e025c03b882100f7054417b8cbe80ef025c1e68003000a0f2408b803b00ee02340dd833907320e94029804f031e055412184ed00f60d1c4e28ce1137500ee00180050756014c02782510075023604b83c300060ab401283cd022e01dc24981bb142a0bcc367833d011a28ac320839f0669025e01283cd0786045c1d383a100ee124c0dd89c0810701dc0dd8025079a0f0c00283c9022e01ec6e689b880f7045c4e04077804a0f3400183c3000a0f2408b8077092601ec05580f907520e7c15682ed010620cc50882fb1069020e08b86d90d9e11dc4e0407d800a0f2469e407b822e230203bc3c9000a33d419c8117118226e41a983ff19ca26d2031cd7f13960cfc461405f8d4618e435483cd000a0f2434c84ed0269016608b89c1004a0e141c381d11416244c10d8698809b0c844e8404b800600141218157009e00ee0c78154804f001408b8668804b00a4031805f00b20f24025803b0e9e045c10b81af004a20840cf85691536046c09b8768804b00a404e807d00060f3401283c30096122c1078059079200ec3a78241073613941338283029e009c002804d032e06240c98695024619cc20c867080c7017c02c83c9009600ec3a78217035e045c407894705fe0f744a6405f80fa045c1e68025009601641e4803b0e9e09041cd84e504ce08a40a7800501be00a40a881071ba100ee0a7811700be01ec01d8063043605444a3406380b20e6c03e805f000a054c070814f007202f201dc07d00b20e6c0a7815300be01dc041809700720014070863d0076183c03180bd81ca23aa031c6bb0072000c00283c901961464644827300c601942838c630889025e00280e10ca21bcc05f86c4810701dc03e80590736054c03d84cf099a1aea03dc14f0106017a03bc00500fa01641cd815301c2009432786c30de2033403b86f909a6245a03bc025013a1b8c02c839b0de2001403e815301c20f3462f86c30c9e033448683270dd2053c02f803b0c2e00e41e1804b0916129c282827b010d017e002807d00b20e6c0a980e1029e0f3462f8025013a0f0c025848b00be193c37186c30de208ec06680eb121a01dc2a38379064e134c2a986e90df2129c2828ccb04aa0404330405f80fa01641cd8153013a01ec02f86b70dc20334268807680f701f402c839b02a60f3462f863d0c92134403b883105fe379c4fc4077800a01f402c839b02a601ea02fc14f047a01641cd83cd004a02741e1804b0916083c08b815f017a017c0e5827700ee1344267865f0de6096c064850501d6129c2a386e50aa60ed40804077822e0f34012809d0786012c245820f02be02f402f81cb04ee053c11e807d00b20e6c0a986bb0cb213341d880cb0d8a03ac2828547092e129c2d186b9064e0dac1af405f800a01f402c839b02a603840a783cd18be009404e83c30096122c10780270392106402f86bb0cb2032c04b84d912160dec486405f8006001426884cf0dda197c37980c9012e01340cb828308a609c421b869300ee1b7402f8850817b057c002807d00b20e6c0a980e1029e0f34012809d0786012c245820f017a072420c80ed09a2133c37680c10de503b6002807d00b20e6c0a980e1079a009404e83c30096122c10786bb0d7e133436280c19912332c1398de90506141c0c58197086e01ca05ec15f029e08f4002807d00b20e6c0a980e1079a317c012809d0786012c245820f000604545d8817b02f20bfc0a280bd0a762b4c07580ed02fe05f205ec0c109a218b405e866e82ff045c066821b0c5a022c46040c18006001435d852f0cce0be40604179847a000c08a800502fe152c29e8145012e05e42978667017b022c1b981ff017905fe001800501d603b40bc817d811614ba0bdc3cd004a02741e1804b0916083c0624179822e2b9a0afc14f047a01f402c839b02a60f3462f8025013a0f0c025848b041e11bc65285f90c02168c2a780eb01da0224045815f018a18b20afc003022a001406680cb0a5e146405786b9075e0c9c1b5835d003a26ba0a7c059073601f401280270d16057c0a74177964a32920a9c005022e054a0afc027004a1a2c03e8635047e01641cd8685079a02741e1804b0916083c23780050792045c265874f09ca329412082670c02072c114854f01121ccc06f414f800a045c0a7867902a70904334414f8d0a18d40028217026b0334268807b81c2245a02cc07d004a009c04e800307860014156805300f619f4345863500b200f430684170d0e065c0bb845280b3009c012807b0d1601f431a823f00b219e404e86810cfa0f0c001800500a60eb415683cd0096122c107846f026a132c65286010a9e03b4044808b018a187a03dc0590786009c0128003000a01f4029809d075a0ab403d864f0db21b0c01f81090712))) (q (ReplayFast.packedGroup 6 0x1ef20b9cdf3030e0a0a0b7c1691915059e0168bc282bf0c2459b82ac82ab077c0de81a482a700b40838153050617ec5de4153805a059c03f806e829f07842ef81eb0bfe06b402c812e826b0d843644129878a2be425b8267087a1382091c33b192606dc14b8d6d0b0a15c42e2819d093611f2090c40b164104260b181288207167c2c98b7482030b3407640f98752037a04cc45f07aa124c007809881e70bec63d406780ce16ca06bc0d7046103b60078353055503ae2e9806e81d30ccc061c0c301520294650824b0399036e17d81510ab5034e66083e281970d6428440c185f6054458640bf94e62a0c5e940bd871e0cd2051c2f712c9027613b827f02e5025e166835105fa0a9203ec2710a0901e61a2809d0662103c0018285060a0adc04b8079055a0cd458d807d00020f14233845d08c60f5c17683170632109402b80a3017e030421d843f00ce01b40b780bd00be2c0c07b822a817b074448580bd1256007448140bd82ae02f406580d30e3e1c0c38a81030bae060a069c80305ee1c8439140cb8e4a1c74269872681830adc18b83190182318c0438443019309ec28240c1860a01bc05781071996110c589844b07da242c05e81570192030448940c98f261c1440540c1817a200c17b85e509e2163c21140a3814602fe5da8c8102da30b2051c0a3003a1eb400b89270f621e9c06487948147028c05f80c08193086c35040c194322d2451040bf8fc202fc2cc85f3002a1f9205fc571002a1f8c3be8bec8147268c45e899b103e269c073821b070217cc2a280d2812f0d1404b409d854a025e1df8334811b0b9c17483bd00020ab2045c3d3156632bc10984c480fb0b4c152407b88ba0d3c1994077824e0fd202fccbd15f90146122805080b7252c0a8882480b30904131828280a707a424f404b86c633d4198403f865e124a01dc21b0f91009e00a87c6804b15ac0854003800600141e48059004e0e841d183a519ea00ec025805300b6009436c868b007e01dc06d405b804e0e8c1d0803b00960e945c58634804b0f2401383a10076012c0018005074a014c67a805f00b2009408b807b00b601f44a3894d12aa0bdc23981b909e232fc30886d7115a256420c80a306a60d2436a82150242065c2fd407d804e01ec1a883470792001467a833900b200a44a6894f12920bdc148407b804e0e8401d804b000600141d2805300b2203a03bc003000a009c1d083a50076012c029805906a20d4c046403b804e0e8c1cc8059079a0f2408b84ed007601dc03d807d0702251c6ca86ba80fb009c1cc84f306920f240028cf500be016408b895d116606e44bc407b804e0e6401d84f306920f341e483a309da017c02c811712be22e40dc898480ef009c1cc803b09e60d2400283a501c2017c02c811711da23dc0dc88a28097009c1d283a1009500ee1e48005004e33d41d283a3073201641e6811701c213b403b86bb00fa251c10d88ea804f016401283cd00060f0c03d83a7073a0eac15683350156009c04580970d0200ec0ab409780f60e9c02c83c300060ab401283ab01560f341ce8335004e022c3678645000a053401f80530119009e1e6807b073a0cd41e48005074e0bb41e18003055a0eac02c84f509ee00ec013815701c2120432486d30d0a00fc084408d9032017c02c81170fee06e4408407b879a00941e1849300be016400180050792045c4a38955037222b405580f307520e7c47582ad05da0cd44a4894d15ee253a02fc059004a000c1e180050792017c1d4839f074a1a7415682ed12920bcc4a6405f811a00943548059079a000c1e1805f09261a7c0558955115a13c419f809712b2253c5eb894880bf0234012839900f6017a04bc08d00b200941e683c306720d042498954811b016401283cd00060f0c00283c9074e0e741d183ab055a0bb435183350d3e02ac04584f509ee120401380e081171cec4b1897f068222d203ec11712be365447d407b804a1aa401283a507421a74025841d0ced01de1e6800507920384276848080b3016403d802500060f0c00283c9074e0e741d1803b0d3a0bb415681570cee05440844059805201ec03b8025079a000c1e186a900b21a741cd8c5f07520e8402f84930d3e02ac10b807d08e2018c353830105562b840ab86650cee04dc0a8876880fb27d4190819f13a215a41808a9b1c3220ba02cc02500f61aa41e680030786105c20e86a50cee064422b815702aa093c121805f07322bc4249869f00fa022c190828f0d360fa4353847100b227d2045c9d109e2018c1c289d480f701dc01283cd078606dc0468097011602fc04e849300fa01ec417409d817e025c045808d00ee06d40d981b706720e941a983550692274404e89f4817f025c045808d00ee06d40d981b7004a0f341e18d5909260d441a38339074a230c464809d85e629dc5f186d90106190204bc08d00ee06d40128003074e0e8c1d5803b015601ec3fc408d80ee06d40128003000a0f2404683a7073a0e8c1d582ed0156231a046c077036a06dc01283cd00060f0c00283c90116023467a82ed09260e7c0558d58811b00941e683c3118e36944f5408b80ee00941e6800307860ea41d080ab09263562041c17701d101f60128003109901de00283c9022e01dc03e8083074e022a03ec09d00ee00141e4811700fa022e1ce82ed137101f6012869d00ee) (q (ReplayFast.packedGroup 6 0x36121dcc86d076f004c3dc43b3861e10241d081b28763000466943a9861e1024055839f07520b9a1d7c30f09d50eb603a83ab859a2de21c7c1e919310bce179842086f307140d5437590e20dce00987bc86e30ffc6e042d989f60b621b7c24305050d7e0f6835e86d70cec6fa435f98fe33246c64099838a02621aec35916850d561ad8b4686a3070439a4347861209320afc00f069a057a1a1c1e107750d060018ccc866f0ef419e8c16866707a4181425f84be06a2197c2fb02a22494656432399de099218fc02f1c250c561448b148607061c1df8b9f15ad0c0649d82ff802a1e5a17ccc2716fe2eca177c0130f4d0bb61088c8685b30fec21642c9813a34d2162c1db0d8d0ade13c814a85430ffc6d8429980261f6a148c0130fb10a3e6988d6484ef2ebc6b242759a062d12135c3ff17d1099e6f883f081972be415f80ca84cb06dc12b425f821e06b212dc16303ca05ca12cc1f30175095e09e811a84ab0ef42194251880a314a11fc4051771020e11f8082849f100426a409787a6025a04cc3570131088e11182c8849b10145ad41cd8016073205ec467017904061e9810084970f44639423d898611641e8848b049a31ca11dcc71025508e60f480b8846f0a1455e423382a22ea2118c151105908a619e8c30841f083c50f8b3112b5087e13b8d76843b00744a5421992120d6c4864215843a15da107c20f036a06dc470420f9b2222c20f8c00f069a11ac5ea4129836e05445504117850e045c0f68465058a04a41e74109870e0d24198409b83d200cc0838c79016a07c404d8223050604240b1819300dd026e0d2809b15d907c6078821f01b907266098c1506ce07cc101858b01760fbc13784b5087e07220f2c1f103ca0a0a0dfc1bf19290836205838f05cd0806200830283ff137426d41fb806a334a0fcc2f7195507de15f83e083c3161c55b8bde83bf118c19b413f87b604fa0e6c0ef0bd507261b3874d0a0e12d20e3c32910e500ae166802a80cb0a1c14480650631018e09b81390f810136031804d13e9064623581e90321051600c8770810b130c1de8ca707ee06540a24067810a019c0c9812a83670e64173413588c604d2050c34b014106c65368ba6832306a40878cc68307099c283410f8482343c0c3810e82ff0f4c5ac417d81de318209dc03518d5044e19f81bb18b1044600d8770821f3284141410d803a1eea068c3bf096612140d440b1859a1ee2015c3d31c4500a6058817f0eaa1cdc0c1874b15f200a405d812f00da06c2014c17f0eaa1cdc05881830e960aec01585270b8e0afc5d2875b00521d645e4875f03e61d8425d80d107c5035e1ea834b08ba0a9415082aa816305fc3aa802906c61d62056c3bf066501062028b22805300a40bf87548057044408982bf059a00ac068875a805301043a98111022602b40148ba501721d6c0ea873705760afc00a874b03d21d4405885250056034609e8748816301043a98a8b033a06bc05480b10e8502a60078353015102c654581b3033900a61b38761015a01043a98111021e02c43a280d1016600a4007828500120d4c06b40d1801e0a140888113021a186c37e81f715fa0202058c0410ea6043c00783670ec20d640568111021a03443ab80b10166186c09d40b1815a04440588029822e00a40be8622821f1cdc1ac80410ea6043c05981910e8a03443ab80030162000400681c719a61d2439e87410eba0c44275875b196a05446c14191839a043e3a180ad0222043c0868709016a07243a481910ea206d4289870a83930444086820503be1c2c3a881b3836a1d2208ac22d034902b60568737002a1d2c60589a9025902b60d9874500821d4c089810d001e02b4058811507861d2408083b3028e194c30580af16722be2058c73701620d64068875702772c740e440d1821e04341be83b90b9902c60208753050a002405d80130e8201ac57c40ad8e6e01043a9800f03661d1405880ad174a1d6c09d81b1021e043458e82bd0eae1d741be840301a215042ca8b64836701043a981b3001e078439b413b821a045409d81470ca507de087810d0bda03bc31841e1802a01043a9828500522bf40d841b3839a1e8c058873717fe084409681b2839b041c0e4c741038f004c39b41918e6e00543a581e9030b31e45ff408f857e0cec53d40418e6e01043a1833d011e14cc29a85310b2616142cd8c2f0eb6061400b8754830b1cdc0c88185036700543a541858e6e2efc0628013030a1d020c8cbe115f106161828111021e043418a83110eba1d5c0c285d50e8a041c38483a50e19010639b8111021e044c0868041030600a43a5817f0eaa0a1c15d8af9057e0c140c8802b0a46164c00987411b5e0af43ab875d030a17543a28afd020e1e6459680950dfe174c38841918e6e04c4096812b03c607bc03381910363004c3a04191821e044c086806d02c61bfc0c5c0fb0505060e00a873680831cdc00a835902fe1d543a58029050e1cdc087811300261d040c1875d030a16ec1dd8529156e0cb41bb80410eae17343a28b2d09f21cf2020c10f02263814188803505d2002c17880410e79060e0c18074830b0fe42018c910ead060e5df8bb502d60a0c07d818316fa0c5422341838222043c089810d010a1bec05786fe82ff005c39b417d83b61d420bdc1c51945023e19e808e82f30cec6fb417787fe) (ReplayFast.packedGroup 6 0x6c406583d9121610844758443122e241403e84b081a7032c210810301a623aa0aac5f70661034e486836317a22e9415f80d2820707ec48640cb8362032c0818915121605541ec4219864a110c10c8c19122d05560f48155025d08b60f4825e82ab242448b8347049a21440b6891081db07a464040cb921606c4221842107b2032c49c819112620dec0768935045a24cc49c837b11f21e4409e828f02aa22a2116c10109d622a418282768197242c0d884210206032c16e811282ab07a40968187029609e413e822d02a9044e221891712260dec2788113114a040448784bb07762b2c2e085b7156e16fc28d85b508de11e43c482bf08e9032e1ec82dd0666032a16ec42101da0f62081c3d903222432076c3d505b9032e19283d91216110c21088fb090223dc08188f518aa010456588a3060a032c0764103859a040445181031ac90b7622f838f180507ee0fd82dc836310841ec890b070a12ac2568915083224140d888a5054306d415041b187fe10642348325094e052448882bf043206c448444ad921612ac475890507b210842568913036e0a82256c3ff095a12c66a688a4895b0f54080809186ae13d404840d3920a244c3c4890f0976099409e80d28957020c1ec438587b2242c4868083070a24141ff846911d503a6007817f069a03a2234cdbd1225108657d8420887b00b4255414182c60502158c3070b1a0ac41938a78884310f44844365861601020efc5b7153607a45b6812d02e204c468784ac821f0d940ef408388d207a40878b6a808b054402280830841108e18384228337157c2b7819b023512b608d81af034912ae0058008811f0cec1bd8405190a166c047810288ff2d8c62d847e89530c1c02043e78aae09921afc51b1b010346068835e84db130c22c83e704d910d60db833b155d0f9e22c841d086a3052136c36704d907b62d08bab1b2d06760da819c822f11940f6836718260f9c08b4419883223ba068c36703da034408b43a98016126a001c003075104860018120862b000c18a4237800608da253c003176d017e001805e893f000c29b449b800629ba24bc003163912560018bc08917000c548448780062fd2242c00316d1120e0018afc88fb000c5904477800617b2215c0031659105e0018a7c8013000c00443cf80060f3a156ca8705590f361668bd080fb0f541ab807d163502b605683630799035e1a5841701ad07ee16683d3069607ec20bc39b05490936183824c86c3246400b878a85bb0d845e4424f880a13ec183824f0856105c16e447380820c145f28c1a88db1014236446f88de0aea238c2f516f511be1ac8c1a88db0d6c60c446b880a2f32231c2f50bf9115e60e8339066111265e7836c888f2bec4844443880a245a220c363085110fe2778d92887b241c6bd890a887306dc36540bf996a02fc1dd43d98f12005447e430380060c0c56c41e583ca0a0c689812e84ab11940f5825e84170cec0db8d2519ed081e095812d02b607540ba8b87094907fe098812b025a056c0ea83d8810b000c142845909862ca4042862704f2081c10584b104aa12340ff8506886f0b34609443386ae2bd41d38de886bf0d9c1af8116885b155c119436b85860daa20ec0030839077e632839903bd072e11e81cb04950d861b0830f86960c3a214c45d148e15ea213c46b1495108e20081751702170220ec3d114d5106e036810a87e704ac60783f28833005c3c34385870a13ca165c2cb1881043e08781a8882306d4658433186c60cc2207c3fd13c510261838c2087ef24a400b879087e3005c01d40b790a20c244854025804a02da1f7c0150fad0fb65d284eb06b20c1447843eb86c62d521f4c0c504122b1a1f2c36701750ece1d98c3887bf086c0cf40ad86c6003c1a680ad05590f7623586c887b70e0c03c808c879b0e6c1de43c987360e8419840498326012404343c3936e35a448443bd869a0cc21d9c3c506690ebe56f8d9a8753003418a432f953632b2187c3d508ba366c1ce80a0858b0b341e982668537347405541fb859a035a064c003164d02f609c82c4816300cc6048b3a80fb0bc4128400583f6102418780bd07520ae466e8af91c1a0afc03e835901920ebc05880051c02327c2cd8a7301820a563b480130fe1030617d8294800b10241878e0d0572337403e83bd017a03241f28cd3006e0a240fd83a907660fa400283cf075e02c415f80c1006e200c3c488eb1c2a214409b832e81830c940b5812d0256042c0f4829b08da13dc24781af1006030447540b1857221b400980b08193115c0648448877b0fb45c743a9997207ec6c3438982a220a203ec0bd061e1024222807d08810b9e4ea8ae5120d0a4e42381b380261dfa05ec30f0572000c14480bd1782048416a40bd83f60ea41d783b907520ebc0d983b3017a01340fd8409061e33cc15c838905ce0bc41ac82bf052617c42c288730b420ef21d8c5e30b7e0f7a1d4c30f08120e2417382fd061e323a14dc16518f20a0a0d9c30f081206cc1c482e6852f36844c741b385e206cc1878003081207ec14482b91c1a0bf416a8b2705722be415f8aff06b206bc1dc8d871b962c340e38abf067632ca106c0191275071e3f8815110a906ce1d883a9061e102415c81c7053606ca0e3c3b107520c3c679835905720afc19c81fb074208341dc82970b0a16840e383bd8b56))))) (q (q (q (ReplayFast.packedGroup 6 0x21dc02e80f70ada127c43e88510802086c2208a9910f1017607b82af025208d409480f70ada0a1c09a849f001207444ac8e1700ba255a094c0f70ada066c157849f062a281c154821b105a11040948a02833703dc2b68287026a127c00481d100ce11e4137891504362f4457f8441057e0b945048331036e0ce4619819a84df100410385c10262146c08d81b700ba1104489405d880213ec10d8a8d03aa04bc0ad817102ea09bc138805d0e2d11e61738401153211044e844298802081c2e081310a3632b21f4ca39147e1104200821b153228ea15bc187025a0adc0b841b98372250a1edc8ab036e22fa1a4ca83069101462b6842700a10f362018405140d0e8e20683ce859310144ac40518882014206cc2d701b10866201840513050366202889680a304d402882d70746338c5e882bf004a0eec2c38219079a036416443cd8bb6216210cc5db111903665518a8b03b635ec5ce888a804b2bfc1b180d9004a02b41f4821901890e8e00c805085932f3443f418d831a04aa13fc27f05910146213805085df0bd45e24155880a2662028c56d00a1030e1c085f30436165454585f519b501460aa805107460f3422083db110610146e9851b10ae35ec43f80c305de212412b41ff8b762d4425d84fb174207fc1ac8c0117e10f6e16b8ce3088221e46de8854879b0e8c028887487470e8c00983bd17ee0bbe57f830505ae1f5c3e585bb01b2164c17743bd880a27121d1c15500261f2420284410f2e36f43e242ef8be601f20aac56d026a055443380130f6505560aa83a305de0d8c2e0851b077a217c430885317921dbc1328864877b0bbc2e085710746014400984410f2a1e9c1de87b1039e12ec1b181b7173a075456380b919963324396849d0e550ef654e83630f52003c57883bc87472fdc0aac40502a90e1e17a83488607004c43640518ada01420c0c287060504fe0c0813e84230844248436785fa0f6a1a4c4051b450bbe028887500261f02140c08b058a114c14084c480a30f34213805110ba109c02882ef06c62be41828429084e014416b834900fa36e410d85f30b2a004c5458795152a1ec21a4c36308520e1c0848331067236e449d8989132a3564278847e84a7101420189b28217004c3ef405180a20d8c57c830504a605ac0858b5506920cc41bb82d7162629e2129c2d70635014602882d701ed019e00987c880a30d8c2148af900ce014206cc363079203620aacdb910d103de18d8afe81c30d240aa40d9870e01e2028cbbf06c62e941458bb502d60e1c08483c905060cc40e783eb01ee0e8c028801102ae002406c825280a300bc02880e085ab00cc1b38c1305aa08dc51a446180521e6a221c0290f3d0ec62b88aa48053007401480150ada1eea1d5c393016e1c3a014c0291b4103a60748ab4805300a40a28417083600a414283ab028a057c00a876907621dfc0078483123e01f21d8c3ff024900a61c2801d00510eae00e84430756106c1d8815f028a089c23043b1828a057c20b83b115522092230c26b00f90eae1c28029875600a21d8c37706fa2fac03e43ab99fe106a1d2c0150f8100a60148384868b0df45624029802a106c014877e83b32fa403e4029805205143dd83a90ed100a601487c103af0ffc61f413786b20afc1d88558813f120c04f805e8053007401440b7874a017a014c029068a118401480b7002a1c3c19c8ceb0f7102de0148325095900a60a284610066075c11b8da1003a075c01481d9028a1184063815f099604dc08183ab002a02da1c6c2cd050a00cc083838d054b03e402f83a5054902de3bf87390f86100c05b4137918e1ef44eb8137174a0d6423c82f913d507662308145002a089c3db41d782be00543dc87bd003a35ec3dd40b1820e02c2099c1af16c102de0da85b715462a5c54d8a8b03b2075c6a4811d033e04cc05b4227844e3272230c01d020615b42308da0895b057c4f2856d13ad12ae20b882689470ce4626448b9726271a23cc28701920fe409288c688eb0034015441d88b61072237c35b165511a620b87f888c3057c03e8419089f00741358102888700543db4421802a1f3220dc15f0831074e26181d2883300543de43f7802a1dfa092c1b51736049454b43e5801611da1ecc00b09150ebe00a8770868b0d145ed42a587a60a921c2c0150f710d1e1668b84864f0afc2a442dd803200543b942ad85f61522119c151124a08ca154c909000a244214dc00f093d0a3e00a876884ef0bf46a542739b1e21ba11ac94b000a254a10cc2790215085619c8327053506c609c8cac82bf00740818ae3028b00540a2411380160c52081c0150f7503a619c82ac8197056c67e8573055102de11a821480fb0f6403e810f1216243406589170082034c484890b016e0c1c661891081a7080c0f98c15181a0f92065c461088e080c0f98c1506ce0f9425b8273083501f603e83f700fa242c0d8821901a606c4065807d07b2242c22181030841030e00780e9069a0efc58d80c305e2196c1de410391d6243448489050776353454188a5001e03a41a683c5077e2c6c0af82ab05e2214453f8563089e0ddc1828911077a05b45ec80c281a706c403e890b0432034a06bc2d30291034e065842107b20f54486890508ba2f241a580d701420d641ce84a3075e2ff203ec915121606c421080d300fa044c475407d81a6) (ReplayFast.packedGroup 6 0x416682d7050e0d1c0098a6900fa21a41bb8107054903860fb8091024609ec09b801302aa06d416b83bb0b8204245cd8a97156e146c03e813d03aa0384431835d183507de1508137852e0ffc048805504f60b5c5f4807d026e234c4238041090a01d209bc287001e120c6e7887c812307dc048812300aa099413d833f002604dc5d284eb06b22ccc2018d6a826f004c10583f9080604da132c1f70122048c02a827b04ca0b345d284eb06b20c141ff8b9484cb082c1fc847d1329082e5cd813d132107de0fb809100aa082c09183ff04f104de42e8991132635ac1328b79026e0af214bc013024509e61f3899083ef0244091805503ee082e08088ba83ef265425388bb1322264c0a4813d03ed02460918091036a015413d8db11a060fe420185a50bc211f4009820b067e2ecc5cc8359174a09e2105c879075a280a048c12300aa0b5c04881010416004c6de884b08060eb4466420b80aa04045d284eb060a0d64166827b052e2e52048c12300aa082c0488dbd0806004c13cc875075a27ea048c20b1196082c4fe809100a9082e091827b027a082c0db8dbd0646340c68683f9042e16942e485e103aa2fc423d812d025e061c15f84ef02960aec15c827906b22d4c274420b824601540ebc1d704160a5e1fc847d119d082e0eb813d0b6e004c54d811902a211a442341d7827a003c1ff827b05ae0a1c2db8be900262a6c03e81190856120c0e34129880a1f22091c12304f6373c3e4412387fe048c0da8db10f49048e02a812302021dfa091c0550f4a1dfc6de87c501230f5404840558042005413d8dcf005700a43e440238ed21dfc21587888043075c022827b050e00840aa8be90776349419e812900aa2dea010c1d7008a00ac13d87a500420fe420e8997132a082c0118122804301140eb87a504f60a1c5f483bb004204a440e8b7a825300e409441d7808a26220ccc4ef05e501166bd87b907fe09ec00982d717d201f46a68287008a230c215886d13aa010403ac305016101166de8d4d17d20a1c022842b1185011626585bb0b860eec295882305ee0112015c199005626244c881d7103500ae6bd81990056208c14b8403139e01d41814297939a04f42e741998056066414b8988804306d419e8020852f0b2c4c841999af60a5c0cc828710da01d44e78403087a03da14bc013005735ec3dc4001800200aa075c0eb025509ee012829704f600944a7427b804a1efc190801310e60eb420b89f310520e2417b81f913e213ac080830511920b7c0da827a86bf00946c243219af60c82198c35f1af90c8601289ca84f72a0c683426986b22c120fac2f704a1012e1bd804a83730bd4128413585de203a02ec32100b903161bd82f514ea2f742e840c39a9a230a05cc21b0a2902b66de89f480d701ac0614079880a100c530406b86b22e0a02ecd591c11012e17a8ac2804b109c1b180251b5e017405c804b121501761b180c50049012e05c856d004a0d8c15e81f517922e94056804b145225745138a2514461f3446c8401027a34b2025c025015a0fac1b18ba5179202e42b682bd00d606e402580b90ada009409a8363057a29543f3805d12f501ae143802500d6002407f8363017215b457c82bb00da0a744f7812f00f2086c0ea83771aa5017652c8a5b00ba10041f341f5817226e40fa856d004a0d8c15e80b91b822f4415f8135183a0ce4198837713de094e10d81fb93d22d344f641f5817215b40128363057a0fa44b0404b809608640fa840114a602f447141f591ca02f452b404b83b6012c55640b9884e00942b681f501720d8c15e8bf7080a100c00a87ec83eb02e408f82d70ada00941b182bd03ea07ec6ec807d0b76164c67d83ee83f702e408f81f503f501ae012806b15fd07d6012813506c60a1c083803309061e645a1820903ea09ec134826100de307c04341fb817215b4012813506c60af40fd8bc9015a0f34129891503b600543bd8c510f1d094e1c1802683f7009405c856d026a0d8c15e825303f61e321c1c3cd155a005401d41fb83f600540ed87dc84a710142018a4283f72a3410d80150fbd02e6224836307ba02e20dcc02506c60af45d2856d04a606e4084c5b715462a6c54583df01c325144d882570f6902e616b856d004a04d41b182bd070607ec57f8305018a01f44da80b9134226742cb899e817300941b182bd026a07ec4da8bbf017103160848a3481732bfc18280250ada0d8c15e83cd01c215b40128363057a0f3451a80c505ce2d0405c438387920e0a0dcc363179202b40dc43c9804a15b41b182bd079a2be418283c90bee01e21c1c363186d0d3e0a8893a843308644bb425384a626ac20089ac85cb0d3c263848e8097086c02541fb83f60a020dcc3db036a06e2164c2c912990abe46083a908e22082154c9c31a9a2342138c2f5094109be21284031b8108361c08b4c81ef25244618d4d1369017609a8a5e8097297462888e4804b009402540519ab236c2025c4270096001402888710096001402883728097017407b800114960f141c1804a825323f440d842b1175017602e812910d5066e106885480bb01740cd88770032264a11ac1b507bd066e02e80f70ada04a443e8401093e04d442e88511b3221ea094c05d0032371a02ec0f70ada01744df82870012271420089b517a22bfc15f82e508ad017602e885500ba)) (q (ReplayFast.packedGroup 6 0x1346e28dfb00920954195404d9c0a0c4c6fd804904aa0e0c154839f04aa0c8c2008aa304fa16841bf8c9b193e0d640e5804d08b20d8c4608cb713690d8e5518a8b0436068466c85148397095419184010b6e2a6c13e8417039626f43db89011041072e1bf85bb159a2a8c10d80510a2a135c22c83d503950c8e4698d7913890aa670283131bf6012412a8383055226fc50388cd122206d424c8cd506c6280a154cdfb009209541c183fb1546168410e827d06fe326c19c804700a227046b288c084fb12c4482421d91a635344e24049870601244ec8e050626277470283131bc6278c48488c513c213ec1bf851518aa085c1e189df03d21622024c04902b3005c3df411583d204b40978187029605a413e8ca102290126702831307160e0c024815903d2097c097812d030e0f140a5821d00da31e20acc3fb1bf60aa41fd8dfb196a2a6c0ac8355140227144698d7d0f9105664878905114a35f43c440498706012414b815913b22efc70283130762378c191890886bb2d3c4f1432386460d741bf8a2082b3105c702831300920e0c0b7850302ae016c1d6814102de2efc14181e9025e097c1e28158875b07441e189e10e3e277427d89e280930e0c7028313177e01241d683b18666014c26282d104cd0eb66fd83ad1c0a0c4c6e2832a875b381418983ad072a38141898dfb006a0ec44e7838d002e1e0a1d8ca31145e0d5448d43ad9bf600d41d68401138a234c1c689d4875b37ec1548c3101ee0cf41d5c0170efd01265df81410706381420b804903d204bc12f8169078a0a0c0acc21d00da0562024c3131bf601241cfc395137e353446640499bf60fec024832b91920ba66a689ba80930fec6fd82a907f637ec1ad8a81196a168454d832d06ee01240988cad1006208402f883080930f4c096812b03aa01241958bad16cd01de0a887f880930f4c189803505d20a740248c0f00ed0e561fe8a06871b06d419e8d4d1a060fe460b4313806a0c4c0b6804911e50e2e00b87c28707061405a43638672011a05ac10701690c8e1918a1b1a9a237a191caa30b420d7419188d686bb35344624323996e283a180c0170fa90bce6ac8a9684c7100448b421d806a3342024c073009204aa0cdc26301bd038e0718af301bd02d61b48b54802337ec05a8025002224f405a80bd804a0872008c0b5084a064400840b585e6066c21282f3017a02d42218940816b109400880bd0602089c03e829705e60fec5f480b486432fa44a64301884a02f40af893b05e7109405e8083002107660ba8b77183902f605e894e822f2b040ba40d1822e034205ec30106420bcc16b80bd052e07640eb801085e70bcc190c011034b07a45b681711a1e16740d242fd83d20adc5b642f3852e0044171c94d04d332441e2822c817f100c05f4011802208ee012829680eb08ec0ca84548023372c4a38011052e2b8c03a807d04d22f9c4a640758f2e0bcc4a38297002201d45718269115a2534678894880eb0a5c00882e3082e203c17b807518690b8e20b8ae300660e3408380b112ea14840754185820e07cc0c240119bf6004416dc025129500466e58011128d09a613d8972802325640088269052e0c04165c481072e074413c4269852e09a418882b91b5e0afc1ac82ca85ab2aec56a8b4a84d3253c00881d112b20a5c1348397090209e46e780b484f301f410d80d30a021cc427d895684d30c4400184eb11d622b410d837f080209e46d38abb04d21d9a13cc21b06fe2be415c8359057e327c66b859f03aa14fc0968abb02620f8440b4269802a2032008c3011b96251c16a829704f209ec45689590f2e25241bd833d196e166c5398c2f12a200cc143810700222efc1bb839f17fe28d406e81d504d10b564a3829704f202f413d895906f600cc20b810701d602c40ad830507da0b8c16a859105b6255a13cc2791b950bce00a893a85bf025c21b8280854300dc144800905720a746cf427984f20a944b988b312c20cf46fd8969054225f2165c8ad129e1b444a442a585120e2c00842a19a4a308a14bcdfb129509e64a68dfb071600cc4a5831105fa0ba2122c381150907b619d85b880d70c1c03541cb899a07b205ac79d002a24fa02fc37f043637b2023c22f0395004624181071606017c0238245045600441308095016909961458b0300be098e1228d0f045503e614583aa816f00d41458391020e03e405b83b2808f041c0168b0300be0914023822b04c601ba105cd1b00da082a0dfc1bf1945082e01b8d4b072a03e20fbc3691685075e04d81e9020e06120aac3d508ba2d6209bc00f050a00d40044123851210aa05ec9590802254a02ac02b00aa02f2084cd73156e11ca05ec1f318fd015617681f31a22162a015c3ff04f601545d180e1017a101400a802a817b02f4070827b002a00a46e787ee817b038400a827b00aa038400c810905ae00ac091807d006608dc3e080bd0efd048e10d83b1171104260148dcf0ef103861ff805501c2024413d810907da2832084c27b00aa024407082d7068e01f40918013071a21ea070c091132e0ffc15080e10122048c009805504f60b5c5f4807d021200cc11b88d08213373c45040e19a9a0b5c13d80550122048c6de801310f62fa403e8033046e075c473409180aa03845d284eb060a0d64048812304f607dc0aa88f104f62e941ac84eb060a) (q (ReplayFast.packedGroup 6 0x377c522405f86e20954007806106fe01a402f89d680d30d544f684a9140901861b882451492378402fc33301d1015e06e8048807b016402480bb007a015c1cb805f00fa36b40e8837100c22fa44dc406180fa0dfc6d6821b00c22724069802a80c3040403a80550e5e27a422689e680bf016401e8049017636b402b807d06e2017c5f48a2880bf27544f7810100a9015e1d48497062236bc0078c8f06b20b9c0a0808700e203fc4ea8ae9120d00f60848059009203741cb8057023e074401e842502da320403e81d500be26dc4dc8185040611bc4e1405f86fe086c66b8d530e520ed412e8161020a159a01ec04900b202ec06e80f103a2042403e803d137e26dc25489b8807b086c1b8839700be026c03589c7104a08dc1bf820300d2018412c870706b2327c2e8859f007a36fa035c21b01ae20b40358a9908b220ba06bc21b05d2157c2b781a103aa04b40988cac8137272454c89eb0866035a02fc21b06fe0dc402f816313ba026c4f0416382c605be4e7824d13a5058e10d82e90ade067c0d7800f02c611bc502416384360dfc18388ff14d208fc2ca85410429017e4eb89e900be27b2084c04900b203744f1891713de27141be82451902330c0ea8a0d06b60fc455840f183a20e5c01684170016002417384890d790376702800f1a8a271a05dc05900920a5c05d8397090236b40e8894712b209e44a940bb892e003c4a4409b89f62b3c39883591996140c0f780ba80b3012404d805881630c4c7024095806610ac00580ef0796088c12f835103ba0a0c0b1818d02cd01e603c8a510802293a02cc09500b20424056c9bb04f6279202cc09500b202b203fc15913b101660248033020e066c02c816d02d634fc03f81ab0736050418f836f188501660248107012a01646e18317016205cc18f80b586d2085c5a08b4280b3025402c80ad8f9e286a02cc04900660a242158107012a38141898dc518f205bc0d58163050603c406e8217048e01640eb8091091a02b405a41d79b8a2d040fb40eb93e62d344fb40b59bf625aa04ac049006608dc04a8dad07521e14083819b01d602d41bb815b180a085c058830503ae27144df82011385075e6d6811f03ae00840fd89ee83af25644a9820112ad06161de89b882e7075c0cd4095830a02540b981e3198628720f1ccc30fa105ce04a8173030a041c0cd825906ee2d5a0c2c0950092078c0c28bfb02da013469f8141020e066c0b7831f05060e6c1218c4283c702540e58bfb030b07dc04a89b703aa0c041ad8017094a1f5a0b9c401138902560c2819b02e602520ebc0ef0016041c63c8203063e096c12080aa82e70ddc0248033020e31e40f98cc304b202440b9835901e20cb406e85a5042e09041238571091a1e8454a8a02812b066c1bb8049012a0da4083816f16860c7c0ea8217045609040d08c3b094615ba04ac185039627740e5819b030a01240fb8095062e02c204ac1ef03c6041c1bb8033046e38140eb821701ba03c404a82830f32058c0a08359167627ec1968305139e0b0415a41d783aa2ac41ad8a04839705b40e1c107035502ae1cc80aa814f029c0d78db0835700cc07541858092041c08481ab0122012408481ab020e00cc0b78c7900fe058c14180f101ba085c0c2407f9a6a01bc03f80ea8357041c212803302822efc0b7828301e2037406f8243062e0e6c62180b0830b0da45a181d504de2a32084c049006608dc15240918406162c63c8163029502366f98141045e08f41414049811a23240248dad012202346e2894f16da07a40b78163025a06fc0988d2d13e9024604688c9009236b4046809113e6004448689f91376145c11a4091809202344dd827b016a2792046c0491b5a0234134809100fa042405c88c6821301240468269012201f46d680b91b8227bc1bf8c5500a627aa048c1d7011b012404880d3011902e61e68be881230614046c08d0356012408f80b911a2231c04888c08173012404681ab1b5a02e44dc89c5021226fa05ccdad005637046a6408d8092070c0698049038632441fc8dad011a234445288cd1182234c27d837f0171023618882b9057e36bc1ac8c9107f2125c36880f7053e0a7459e808c838702d402441ab809236b40cec01112a502d618882a1054901260ce89d9016a09540ce80491296278c46289d7136e0dec0d589c7082e20941c1807d078608d46a88aba835706d42d440b5833a2764024819d1bca275c05a81d700fa0e5c07689e306f6278446289dd09f62e3462a89c713be105c22f882501ce0b5410b81ab035a070c0f380fd0a061c4a05ac19d13c601244eb837b118a252c4db81b5016a01f41e1823519aa15bc19e8543138e2aec20b8824833b01241c1819d04aa01f40e5894f13ca23244fc89bb046a15bc54188ff198627ca0e5c3830092067403e82551bf6330c122837f03960cac54288cc86570ba42b782351ae626fa174ca83156e311c2f9424593de37e4503419d870601240ce8dc300fa253c4f288c913f209144f98c8103d20ba20cec049070601f46fd82a91bfa0cac64081e906b617342d2857103aa16f4469819d13890cae1e683239bfa31dc183838a8553005c3de427d86b6335a0e5cdc1118e35344dc419b820e00cc0cd8b02809b2df40b680331a6a064c5cb40499c0a0c4c02682971bc6012412a88c51a9a26da026ce050626) (ReplayFast.packedGroup 6 0x172c5398a9b139201d404189b880eb002401e8ae31b7a35344f588c70752209c61f82fb02a232b406089e7083e04c415f83d108960fd2008c009007a2b8c6d68001129a358c4a9894900220ea409a4001800201b601e800915c6020c0564001801200f46d68001082e01b4041803d1b5a26fc01e800915c636b44dc8d630b762fa45a8807d0386056c6038b5d060a10bc4de406d882e00f403a807900aa01b203cc03d00ea072401e84171b5a047c070800100db002401e8ae31b5a358c2e0851b104e279c48087bc8003105c0808141059a13ac16283d308a60fd41098001024e01b45ff4075801200f45718dad00ea01e403e407f801e0d4c05480a51942062a03ccd63064101d601e8dad006608dc0ce40018256174c0978ba5000230aa037c4ab139100f60048083007a01fa034c3070dcd01666ff89b6807b00f44db803d1bfd01266de89de807b012401e8059001201f403489d71296122c64081d5082e129c02d8b7113bd01a603e8d6313ae122c1be84171556209202cc049001201645be8131190207540b68d3f0066041c03781930bf601a44a586c7118901a6083831f039501660248059129627744ef8cb5082606dc54d89c7082e016c08e4059807a358c01980490012116c4eb894b13ba016403489da80e7016c0fc882480d334bc6a688c5046e271c67587191a060ce461e882480b316dc2e58d2f07a235344628237138e33ac6818339035e30ec249805b0331012601e800900b2330c024807d05520ffc1be8b3f1bf90126083816d009206aa02cc03d0012358c034805900fa0aa41be8a8500e3181453f89cf05ee105c41640599ac60eec55b81f3020e09640c3835916a60162034c03d00d201f46b18323055101a601e8d63055201a41c5406b802e008a034c3bb1506299c1bb80b5160501660838059160501260b68d3f02d6054a01ec03d13b2056401ec297007a002402489b71c0a00d420580690016271c035820f1a52340c60b406b88160a2422d83cf118a06d4681833680d3102c01a8e05138e01c418989dd104a277c38c8e0b13b501266ff8297007a381418980350092002c03480c3071a0eaa024c313001201240354071836e340c6b8406b9b7a16dc5398d4500c2382c03582fb01a901ae6088e0e80d335041c6858280c3005c3e2405998f217ea01ece05062600242058289001e0a5c01e8add12420a8c633837700b234dc4608c551381016602880491a55015e1fd87c280930fec1c5403d807a0a5c0048121082e38140078313009226dc69b85c1154614e42d0805700b20cfc0dd88af154e20da02cc0170f01015e00b87d280933814189800f024201446958049036e340c2d283fb0b0622bc502404986260484007840b0512132c024837718ce0a8c1e783fb19d9012647481b51a061694196835b07f6298a01ec297001238140078313007a0d84090804907f62442024cd4d1b7a229a01ec4170416070a010c011130500260248059001200841d48dad007a01e403e80ad04aa27e44f989e5105227dc1c0805713ea0de410b80ea80af12845518acb05ea179c2df89cb03fe04044f8403d804201241d48009092e0c446d7800f0572323c15f8141010e01c4059812d129e04c441489cb07120ab2010c07f00130164024803d001236b402b807d00420dc40308be906fe07a40bd856113d5018605c89ee804300f403080590012015c02483a900fa0084069837f1b5a0dc4034802b018a2082034c2531371008608f828d138a034c01089ee80c300246d680570432016403e8be900b200246d6805705c625644a982cb128d015e0048049075200f41468059192200d418882691b5e0fe415c8c8f06b20afc0a0808700e201cc0598169025a02bc0988143050603ec02b806100d2327c55f859b06722a6c69d406990060394156406187f2271455f8339014d015e4ac8b4711d5002600480ed0012095402c8057007a01241b8806100fa0dfc03a837104aa01a2030c03d00920164004805706e201f4122855d0ac22c5c526400980b2015c1cb803d0092002464081d103aa01846f2855d07861af421e89d7136e20940d085dd058d018602b8059001201f464081d500c2330c035846d05d215bc6d489c280d726e413e89ec80c3015c02c807d13de2c4c6af400980b2015c1cb803d00920744004855d00fa0f0c35e89e3087a275c02fc2711049002601e829700ae0dc402c81d1072e012402f807d06fe0184035802d0016002435e821b011a26fa035c08d137e01ac4f4408d89520aa2030c35513da0ac4502405f80ae0164122807c80af00f402c80491c0a0c4c02b825500be111c1bf80611bc601d64f089dd169a158410b837913bd018604d807480af38141898049007a016414b808d00be0ff4702800b062601841bf8091078626dc4ee88250f7610d44ef858b02620bec6b78ac300ae276a06ac0170ed102466ff837f043610d42dd8ab51b6214fc00b8339035e03543e2824b01fe0242030c0611212200c3c480bb87760b0c2c380c0811b017c223808d1bc6026e200838a811b0dfc03a83c313c22d344ee407586aa37f2030c2631221017e6f789e280af0ce4046403d80b2012401e80571b5a09a403e837100be2fa44e4405f8202045202bc03d00b2012402b807d01da09541b8805f00c2271c12a816f139101865198a3f1486)))) (q (q (ReplayFast.packedGroup 6 0x1361fe83fb0fd9011e012827b112500fe0e480e080770c6c2754033856e04ba00fcdd71b9600cc00f8273004a02b401d82931a860c0c01f403b85260a1c08f803b07a613ac023887101c20d0418d404780762e941ac81b5004a02b408f8d03002616943de83291766038419c80470f89007e0198273004a007c028804d10e6350c4364051800a009420588c9119a230c02e841d1196359c3bf404d803e004c01fc0250f72350c3df401f800a0094205847d0006073c6ac8081009209fc13b80fd007e214443988470fe221e43b8887501ce0cfc09e8701003e1042024c00505bd00fe205847d000a004c3e183fb00a100ee02a8cbb00aa1ef2019c03304e6040401d8055007e21c40908878807f0dcc0908cb2807706dc080800f007e004c43a813d1a1a075401d403f836e040402a87bd000a09d43e1403b825a061c108814a806700cc139829500160c5401d4033806609cc1dc803b007e381c0028e0b008b011443b871910e9011600987c30e321f0201fc4af1b0d00ee3c2802b06e900ce0128272805b000408780118002009400889b71bfe0046000801100662df40988c8103aa05b469f8407005a0094145894b0d8e34340d781b7118a277c24a804518dd00ce01680010022119c01d82d7004a00cc03e89dd007e02fc4e3403f8002105c012882508ce016c03989db1a5e0bdc0bf852d14e22312019c03305ae0004012828b0e1e0e4c6b18b03013e085c54788c480670b6c000402d800200440168b7d026232040ea840702da00ec6fd8d0d0d8e06dc0198d35032a111418283ff14f2005c1bb87c5165e1dfa019c28b01920182016c38b00760b5c0008011005a01f46fd846708060c1c00b8033154629e429a8a8b06ee0cd419c803f0f8235543dc403f86ee2b44050877d033e0334049877e8067005c20184671a9a1dfc5dd817f0f7100b607c8000802300440008025136e37fc008c001004a00b44f1803316fa04c464081d502da004401d82d705161b1c462843d00b620940e1811905ee01f41a4855e805b00cc5be813119020754008803b05ae0004145802d009a01f458986c7151a086c469843d0b9e20c2016c0331902075401d82d7162600b403e8b191bdd00b601980111902075401d82d71626000414581cb005a10f4179403380760b5c0008025006601f401f89e113c627741e1820c807f000401d82d7002200fc019807d051601ac024828b087a0f341dd8a83061e2cbc02c837711fe01c2035c03b079a000416b8011007e2a8c545803300fa01ac6ac83df1bdd01ae187806c807f00ec16b8001006601f42068011004a0a2c01f804913c634cc4ef4049879a2a8c2dd8d4d1516164c024843d00d623fc03d406b9b7a282a024cd5900f100fe145845d07a20f3a019c03b00220004012828b007e00cc4ee89db00e610f446283310f7500ce01f8033018e00ec1e6801100020a2c55185bb0bea164c5a88049011210f411b805900de01ec18386e700d501be0198237165e0ddc0378d551a8901be4fd824f13fd012601d83cd007e16dc53985c10a3600440248def1ab204740a8806f00ee355412b87b880ef232c4e687c118ea27f2037c41700ee01ec41583310ed1012601f803b00220124036c3cd01ee35346aa88ca809300ec16b806c807f000401d83cd00220094016804900660f3414585bb16a200fc21e82370386056c02c807b060e01bc1b689d280f7280c4168231014501be183843080b30f3450388310812275201fc3cd1a9a08746ac88cd08462342016c03b05ae0004145845d07a20f3c206816d16de32040a08033090e070c0838c1f01c60e74130828300020a2c21e802d08ba041c13280f5019e2d54120803e807700ec02c89b900de2df40988c8103aa00ec375803b00b22532037c00100760164012807b137201bc6b185c080df146c000828b036e01bc463843d010d01be2ec841500dd0166000813b0002009402c8001004a0a5c0db80b100ea36c203cc8d307be229201dc03b13d6000401289df0002009403c89c10162000409d8075000200d41458d4d011a0eec2c388cf087a20bc07987c4811b35344e88237119d01e66fd896e808b2cbc26f82e4807700ec03c8044810f3864413407b9bf625a203cc13b000100ee01d80b1008b000401282a913ad00f669382ea807700f4008803b008a00041b889b9004a0a2c6a685b7118e29cc4eb89e7087a2cd441340458076004401e800100ea0094022805880eb0fec1ca40458002009403a800100f20094022807b002e27746b389da80f717042b887c9043606840ea812f02b61f0416c87c280f302dc000403b8002117414583d1079e10340008011004a02dc02c8025008a00ec03acdfd13c100ee145845d07a20f3c1fc80251a9a00ec00b89e3078627744628625169900ee145845d07a20f3c1fc85bb159a01d459783770f861f2401d8b4a80eb35343bf4045804a111a01ec011007a0dc4000804500da28e451f8a11147a28dc6a682d9159623740ad85e300f63674097406d8002117414583d50745011601e800108ba0a2c1e883a2807b000401e80011a82274c07b8b2f06ee0e4417389d5169a273a01ec34b06cd004611d800080131604641400180da004401e800100ea01140048ae31b5a358c04189b519fe0abc1dd40758022002401e8ae31b5a27a46b18001196a) (q (ReplayFast.packedGroup 6 0x32440098cf880af00dc026805702be00c4002898b0162004c4374057806e01d4002840e806f00c46b1805700da345c6d68017006d015e1ff8057131901b6009803080af0054018404d802e00c602b803102be00a41ff879c806300c402b804d000a0432035c2f118b9015e0bb806b00ae001408887ba80d705dc3d280b100ad019e3e387c10f761f143df81790f71018e000893a808b00944fc4021802a008416683ff07762a0c00c87790572105c18286e70ed900860108015012e1fa2010c2cd18260a041668b79000a0b7414682cd00422de423a88310f92011443e402180422de46e54061929600a44f1402192ce00b4010405d880a0b8202dc0d100750166012803a80ab03bc01786570bdd014e6dd883080a30e14016c02d005202f4016802902be372c142800f00a2120c03e805508362fa42214051803a1184016403787fe275a016c02d006e07c41e98050806f00b401b8051869a00940078053077e2b441cd82d3054d00de0168051026e00dc1a68025001e0a1457a82f10906016403e4037805a014409b8155004a2c4c2db8a9b003a00da02cc2c900b200744b8838112d1016653f894c80a70d34012800f05a60aaa028c02d004a2baa022c2f7046500fe17885ac805b00b401dc01d020500de4ef87bb087226da016c02d026e0512016c101005a2c4c01b803f00c616dc01d8a9b0b6201141ab81490b5a0afc1f183a7097234e42474045995a1da441083e7105d00fe142843d028900f600a87c8806f04040168099006e00f44fc89e513ea20a41c480a2807b2c4c00782850b6e2a6c0a2848300fa2fa44f381b1104d00ee3e0842d105500de007849b028900ce6c482bc805b372c09b8dcb050a003c2418481082e01444a68a7f05ee203a011c02d003d0046008801e8003000400fc01f0006215200fcdc90007007c0c88002803f008c439801b00462764019802300b227944fc846b003d008e01d800300b200dc00f8023007a017412a837b080a07a45c68561109e05ec44e403d88da21f2011c03b006e00cc011403b806e21bc001803700b200ec43e801f006621c4047803c807700cc01b8059008a007c001887115920d0c02d40378036363c001801f00b200dc02980130f8a023c3e4403786e600ce0198037007e001401d403f806600dc00d800513b100ee3ba8890806f00cc439801b006e000c019825513ed00de01989f3000600cc01b8dc513b227e410381a50b8204c4089851b0712046201bc40b13b207a40c04033803e000c0198037007600fa02ec2551141016e029889e807f00fc12a887a807f00f41b58770807b07a40b58555037e21e201dc01b006f00cc002886f006600146c74033806e00cc00d80378006095401b886f10f6007c02c887700062db40ad803f10fa076419d805310f100de02d89e100b2016c001801f007a277422f81e9071e05ec0d6805d1bc6278c01d88c50b8200dc08b851b0195017610b835c807b016402d89dd003e000c02e81e9045a04bc1e2815b1bc6278c4ef890902ea0cec01b8305007901766f189e31bd6277a02dc00300a6016400f8cb303c2004c3e18c230f9100ee48483331805007e00f80330036007a018c1290f79007e00f886f003e00c401d88870006020c44780051b9e221201dc87300b2000c12a805d16da07a40b2812d0296000c176823906b200146718aa30b4221f460d88708063007c436805b05be00ea00fcd8f000609540188003003e018402e829080c3007c0188059139600146e180030b6e2a6c5b681e902d6059409681bf0262052c4fa8c2705da328405488c88063000c00f8031076e01762758b6d00a610ec04540318062373c00f80051392000c0028b6d03d205ac0b2812d037e052c09889eb05da328411c80a906b20be44634031803e0164085800316da07a40b58165025a06fc0a5813105da08e403f835914160be4469401f80b2007c6f181df0005007e00f805b00760a4402c801f00b600ec4e489d506ca0a6200fc05900b6007c0018465029e07ac11785ff025e05c404e8d0f03ca074c0d3401f85be000c03a828713a627544e785c1040e146c098811b003e00c45af88c30376014c4e8405b85fa000a02cc083000501561ff894c80a30ff44ac4047880a357a022c0d9112e100444a403f90ee100443e401f995a208a001c01f000600ce00b87708047005c3b9401f8036000e6e5800310de363c001c00310d63754001c01f023e008c0018047006600fc257887110f209b4070403f808e21f443683ed10e100ce001805510e1000e0028877004a000c002803310fa21cc6a184af108e21e408983d10fe210a443d84c307e6071c133813105f60c9a019c02510ea21cc6a1884702261c643f84003800a00cc44d888905be001400187f302a20ff43bb8c57113100ce3b8886d000a0b7c00183fb10ea071c62b4023804600cc009811f007e1ef2019c05900470d7c011800500a2007c6d583b700ce00cc08980130ed210a40e487c68067350c0d94023804a3614028801f000a36ac002803303aa0edc6a1804500b610046a18287151a086c009802280b720c408988d2808b00140224051804a007c028805b174a13ac1ac8305015a0dcc478806680b7014402cc05506e5014600282df003e014400980030ed101460098151000a1f2401981d51a8e2a7c3c4829b0efd) (ReplayFast.packedGroup 6 0x2a00bc009002e270c0158b8d003e2344023800a802f0044000800308da2e3400f8019005623041d4886a80270044007c001070a000a004c0110002000c20c8011051a0004001802900122e3401e4007812216840208c1b056611cc00f40059a4a007a001c7a50006005c00f40038022003c002898d131e001c40d8d57000626240fa8999094e2654036826b035e06dc47e8b61130d003e008898f000e206c009899102ae355c4c9844d0f4a051c09e84510e35001e0018989001a126c05c40038022003c4c680031036263c6758b93005e001c47e400f9c3a000c40d8011131e044c03988ba80070d3c0078023003e0bec038808f010201b403c852b0b86146c15f808d023207f409f804300062de44c9402385f602cc047808100da01e42e1851b011a04640fe813e801f00e400882fb084a355c00780b7130e117c008898f01620bec38c806d014e026c667843e803f004400080368017001c03e400980120fdc011800900162e4401e80090016001c00f837b011e164c052828e8047002400f800b0046230c45688cf005200b2011c007070a008c05d880f0052014a011c955105e00a417a80228013004400480011311002600f800b0012009445d402d9b76234a004c011000e000440d82f5001200b44c58b91038a02744cc8991009611b419c824b132d00b600880b6804709440558a0a803f00444e589e500160044464800710520bd403c80ad13b20b0c3df400b8022007c012807d0046002c4e589e51192263c4f9894f011e00a42c989f90be60e1c47f830b105227641d488728017009400584191319002e005844f00f9002e012807d06fa008c00f8993131222ec542898b0012206c1d4800a8047008c012c0110001007e0088001003e008e03e8023131a00b446340238046356c012826b13150096016826b1189008e00888c9005a263a00fc01f0022000403e898f131a0df46a78071013e262a00fc07d0046007400f894b12922534056880e803f047c014801f00ae275c02f89c6803f01c455b808f0b26009400f80330079009600889cb13ca20a41c380448047004403e80710076008c00f89e518d2272a00fc019003d008e00883a9118e09ac464401180b2008c087802500220644012403f827201d2001c00310b9008e01181910091008e00e8325004600fa012c025006f040c4c5401b83b6006a017c33d1175007e1358870803706d404b400b9aea2172003c01b000e310c1cd800b003e17bc12080548017001c621839b07ca002a00dc00718860e8461d400b801600bc07780df000e07341ec8001006e01341128189032e10ac1e38065088a006a026c0070742310a01bc02f01de2c02005c02f01de037c0838060800f087c0038dcb029a019c005800701de00bc6908c3a8037217400d807e800f00bc0038249020e00dc1418bf30099001e0838006803f0f642428051003e03bc0178123131a020c1a88223129a27244f2802900ba27bc0d781bd038a0a0c4f5804f17de0cec0354067835e01b2028c08300a2019c0be80ef005e0d4411181a904120a0a033c0ef005e06f40e0808304460a0c028c04f01de00bc1cd80df020e007c028800b10ba11dc3d5405187b20b5c028805d01de020c1a8802f044606f4141804f05e22a4c034802d01060d4401780ef044606f414181cd001611dc16881c502ce01840cb81930b6617bc0d1831916be0f1c1e0844507ea060c63e801500cd01a60418351005e03bc11181bd0506013c0d7839b01be041c03d8dca809f03bc017800b009d017601780ef0106088c1a8800b035205f4104828300ba013e027818f1885017661d833905e2026200fc095003d00fe024898e801f264c4c7881b1aae01dc08e81b5036e22ec4ca803f1322004c4c58881150601a44c6800f131202cc3d2400f9176003c05a403f8e3232ac01f89888093009470e4009931a004c4c882f500121e92009c049131a017445d801313120cf40574013864a018c166808b132a021401589870f4a0b3415d82b901520d6418288fd11e2004c4cc822710b9022e166833f01260aea024c08b00922622045c0b905f60c4415c82bf00f1017649d805d0202262202ec98d004a263c02e8987005602bc19c833b132a37a412584ef035e028a02ec98d05ea00e41eb8025131e02f44cc837b0096017405083390b2a265466785f508be0de40e28493042e13bc04540bd804a263c6ab80bd132a2e445c988fc817b0cec1a28b11026623f205dc33b015d024e1ac80928173371c42e40b7931e2654055c33b0131001e21e800b01de02ac00340b5892e3882018c031045102ce01880ba801300c400440b1806207b2057c03108c502b601882ee815300c41a340a7806216e2052c031058d028e01880da814300c44b6409f8062312a04ec0311821026e0188bca813300c42fe409780622a5a049c031166502460188aa2811f00c42dd408d8062107a045c03109ad02260188aac80eb0cbc03a408780623582041c3cb0855020601885c080ff21741438289063a01fc3484007800e088200dc01b02ba269203fc07f13460c2c4d2407f861a0c244d5407b829a01b203cc031160d01de54d8075806216da039c33d1a4a01c601883ba80df00c4092406d80622c3a030c0291b95015e030898a809b063c5cb4037840a0b3a018c03700620fe402680571a56))) (q (ReplayFast.packedGroup 3 0x44000803f00050036008800500020a3c001400580220014005c01f00020074001400580220014006849b000f000400183af0022000400c8002800b004400380010006002c002806f136900160088001000600240038005010e0afc609803a80170044002800100b6000a003c007002200041fb8002800f002408980110002000c014803d002200040018015000e1ef2004c0110011001600880050013002c3df4005802200040018029007a004c00480050022000401380028017004400080150005001600280110002000c08983f6800b01c419e80310009002600880010006002400b89ed0842006c04488c70436) (q (ReplayFast.packedGroup 2 0x440048007000a000400180290ed21ef40dc87c8800f00440058009000e004c008800d001d001e0088006802702442d080350622380c15f807905e22ae46d7400d80220004001800d00260b3400b8e030289005e0088001000600240068013005200841f6841880270044005400d80220004001800d074a) (ReplayFast.packedGroup 0 0x4400082ff00c50006008800d001e00440008003002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21703 : (runProg 6 (evenMask 217) (s21703,get4 s21703 0) p21703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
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
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h73 h75 h82 h85 h110 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21703 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6932 u82 82),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1431 32),(R (R Z7677 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u49 Z2692 49),Z3878⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),Z7125,(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,(R u96 Z1652 96),Z2984,Z4342⟩,⟨⟨(R Z747 u11 11),Z7416,(R Z747 u11 11),(R Z747 u11 11)⟩,(R u110 Z1968 110),(R (R Z3258 u111 111) u128 128),Z4755⟩,⟨⟨(R u32 Z1219 32),(R Z7551 u82 82),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2315,Z3632,(R Z6753 u68 68)⟩⟩,⟨⟨⟨(R u3 Z150 3),(R (R Z6971 u21 21) u85 85),(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1502,Z7704,Z1502,Z1502⟩,(R u54 (R Z2759 u50 50) 54),Z4070⟩,⟨⟨Z504,Z7172,Z504,Z504⟩,Z1756,(R (R Z3021 u51 51) u57 57),Z4446⟩,⟨⟨Z941,Z7446,Z941,Z941⟩,(R u48 Z2047 48),Z3339,Z5476⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7596,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 (R u110 Z2385 110) 112),Z3703,(R (R Z6802 u68 68) u82 82)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z7009,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1546 96),Z7753,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R Z2834 u115 115),Z4154⟩,⟨⟨Z591,(R (R Z7227 u21 21) u85 85),Z591,Z591⟩,Z1821,Z3078,Z4542⟩,⟨⟨Z1022,(R Z7494 u82 82),Z1022,Z1022⟩,Z2156,Z3446,(R (R Z6121 u21 21) u85 85)⟩,⟨⟨Z1339,(R (R Z7640 u21 21) u85 85),Z1339,Z1339⟩,(R u113 Z2509 113),Z3774,(R (R (R Z6823 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨Z329,Z7097,Z329,Z329⟩,⟨(R u96 Z1599 96),Z7829,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2930 113),Z4246⟩,⟨⟨(R Z669 u73 73),Z7262,(R Z669 u73 73),(R Z669 u73 73)⟩,(R (R Z1896 u5 5) u33 33),Z3146,Z4654⟩,⟨⟨(R Z1174 u21 21),(R Z7523 u82 82),(R Z1174 u21 21),(R Z1174 u21 21)⟩,Z2229,Z3496,(R (R Z6485 u21 21) u85 85)⟩,⟨⟨Z1390,(R (R Z7658 u21 21) u85 85),Z1390,Z1390⟩,(R (R Z2651 u50 50) u51 51),Z3849,(R Z6848 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z6939,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u96 Z1445 96),(R (R Z7685 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u113 Z2719 113),Z3978⟩,⟨⟨Z459,Z7133,Z459,Z459⟩,(R u113 (R u65 Z1704 65) 113),Z2991,Z4358⟩,⟨⟨Z764,(R (R Z7425 u21 21) u85 85),Z764,Z764⟩,Z1990,(R (R Z3262 u111 111) u128 128),Z4904⟩,⟨⟨(R u96 Z1235 96),(R (R Z7568 u21 21) u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u110 Z2329 110),Z3641,(R (R (R Z6781 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨Z161,(R (R Z6975 u21 21) u85 85),Z161,Z161⟩,⟨(R Z1513 u85 85),Z7711,(R Z1513 u85 85),(R Z1513 u85 85)⟩,Z2797,Z4086⟩,⟨⟨(R Z509 u73 73),Z7200,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1761,Z3032,Z4462⟩,⟨⟨(R Z984 u115 115),Z7459,(R Z984 u115 115),(R Z984 u115 115)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3375,Z5537⟩,⟨⟨(R Z1304 u73 73),Z7605,(R Z1304 u73 73),(R Z1304 u73 73)⟩,(R u112 (R u110 Z2389 110) 112),Z3710,(R Z6808 u68 68)⟩⟩,⟨⟨⟨Z286,Z7042,Z286,Z286⟩,⟨(R u96 Z1556 96),Z7775,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R Z2839 u115 115),Z4170⟩,⟨⟨Z621,(R (R Z7231 u21 21) u85 85),Z621,Z621⟩,Z1833,(R (R Z3104 u108 108) u128 128),Z4562⟩,⟨⟨(R (R Z1039 u68 68) u82 82),(R (R (R Z7502 u21 21) u82 82) u85 85),(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,(R u110 Z2169 110),Z3452,(R (R (R Z6353 u21 21) u82 82) u85 85)⟩,⟨⟨Z1352,(R (R Z7644 u21 21) u85 85),Z1352,Z1352⟩,(R u113 Z2517 113),Z3800,(R (R (R Z6828 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨Z340,Z7106,Z340,Z340⟩,(R u96 Z1603 96),(R u113 Z2937 113),Z4274⟩,⟨⟨(R Z694 u46 46),Z7287,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1919,Z3154,Z4686⟩,⟨⟨Z1191,(R Z7531 u82 82),Z1191,Z1191⟩,(R (R Z2236 u108 108) u111 111),Z3553,(R (R (R Z6719 u21 21) u68 68) u85 85)⟩,⟨⟨(R u75 Z1400 75),(R (R Z7663 u21 21) u85 85),(R u75 Z1400 75),(R u75 Z1400 75)⟩,Z2671,Z3859,(R Z6862 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z6948 u82 82),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u96 Z1456 96),Z7689,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u54 Z2742 54),Z4014⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z7138,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R (R Z1733 u33 33) u50 50),Z2996,Z4392⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7430 u21 21) u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2016,(R u48 (R u32 Z3284 32) 48),Z5057⟩,⟨⟨(R u96 Z1242 96),(R (R Z7572 u21 21) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2339,Z3663,(R Z6791 u68 68)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6981 u21 21) u85 85),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1518 u85 85),Z7729,(R Z1518 u85 85),(R Z1518 u85 85)⟩,(R Z2813 u51 51),Z4122⟩,⟨⟨(R u75 Z548 75),(R Z7206 u82 82),(R u75 Z548 75),(R u75 Z548 75)⟩,(R u3 Z1774 3),(R Z3047 u115 115),Z4506⟩,⟨⟨Z989,Z7472,Z989,Z989⟩,(R Z2131 u73 73),Z3412,Z5746⟩,⟨⟨Z1309,Z7622,Z1309,Z1309⟩,(R u48 Z2405 48),Z3760,(R Z6815 u68 68)⟩⟩,⟨⟨⟨Z297,(R (R Z7070 u21 21) u85 85),Z297,Z297⟩,⟨(R u96 Z1560 96),Z7802,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R (R Z2887 u104 104) u118 118) u128 128),Z4186⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R Z7236 u21 21) u85 85),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,(R (R (R Z1866 u68 68) u104 104) u108 108),Z3115,Z4598⟩,⟨⟨(R u54 Z1114 54),(R (R (R Z7506 u21 21) u82 82) u85 85),(R u54 Z1114 54),(R u54 Z1114 54)⟩,(R u110 Z2179 110),Z3458,(R (R Z6449 u21 21) u85 85)⟩,⟨⟨(R Z1358 u82 82),(R (R Z7649 u21 21) u85 85),(R Z1358 u82 82),(R Z1358 u82 82)⟩,(R u113 Z2550 113),Z3821,(R Z6835 u68 68)⟩⟩,⟨⟨⟨(R Z348 u67 67),(R (R Z7110 u21 21) u85 85),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u96 Z1607 96),Z2958,Z4298⟩,⟨⟨Z703,(R Z7403 u82 82),Z703,Z703⟩,Z1924,(R u54 Z3163 54),Z4702⟩,⟨⟨(R Z1197 u85 85),(R Z7538 u82 82),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u48 Z2254 48),Z3561,(R (R (R Z6736 u21 21) u68 68) u85 85)⟩,⟨⟨Z1404,(R (R Z7667 u21 21) u85 85),Z1404,Z1404⟩,(R Z2675 u115 115),Z3868,(R (R Z6889 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z6956 u82 82),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1479,Z7697,Z1479,Z1479⟩,(R u54 Z2749 54),Z4050⟩,⟨⟨Z498,Z7159,Z498,Z498⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3006,Z4426⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7435,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R (R Z2025 u104 104) u111 111),Z3326,Z5318⟩,⟨⟨Z1254,(R (R Z7577 u21 21) u85 85),Z1254,Z1254⟩,(R u112 (R u110 Z2375 110) 112),Z3670,(R (R Z6795 u68 68) u82 82)⟩⟩,⟨⟨⟨Z247,Z6993,Z247,Z247⟩,⟨(R u32 Z1523 32),Z7744,(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2822,Z4138⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z7214 u82 82),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,(R (R Z1814 u67 67) u115 115),Z3052,Z4530⟩,⟨⟨Z993,Z7488,Z993,Z993⟩,Z2136,Z3420,(R (R (R Z5983 u21 21) u68 68) u85 85)⟩,⟨⟨Z1317,(R (R Z7635 u21 21) u85 85),Z1317,Z1317⟩,(R u48 (R Z2471 u46 46) 48),Z3767,(R (R (R Z6819 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨Z308,(R Z7085 u82 82),Z308,Z308⟩,⟨(R u32 Z1574 32),Z7813,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u113 Z2921 113),Z4210⟩,⟨⟨Z658,Z7240,Z658,Z658⟩,Z1873,(R Z3131 u57 57),Z4614⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z7511 u21 21) u82 82) u85 85),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,Z2189,Z3489,(R (R Z6465 u21 21) u85 85)⟩,⟨⟨Z1371,(R (R Z7653 u21 21) u85 85),Z1371,Z1371⟩,Z2646,Z3832,(R Z6841 u68 68)⟩⟩,⟨⟨⟨Z354,(R (R Z7115 u21 21) u85 85),Z354,Z354⟩,(R u96 Z1644 96),(R (R Z2967 u50 50) u57 57),Z4326⟩,⟨⟨(R u110 Z715 110),(R Z7409 u82 82),(R u110 Z715 110),(R u110 Z715 110)⟩,(R u54 Z1936 54),Z3211,Z4730⟩,⟨⟨(R u32 Z1203 32),(R Z7543 u82 82),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2307,Z3615,(R Z6747 u68 68)⟩,⟨⟨(R u32 Z1418 32),(R (R Z7672 u21 21) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2681,Z3873,(R (R Z6905 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6934 u21 21) u85 85),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1432 32),(R (R Z7682 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u49 Z2693 49),Z3880⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z7127,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2985,Z4346⟩,⟨⟨Z748,Z7422,Z748,Z748⟩,(R (R Z1973 u104 104) u118 118),(R Z3259 u128 128),Z4802⟩,⟨⟨(R u32 Z1221 32),(R Z7563 u82 82),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u110 Z2326 110),Z3635,(R Z6760 u68 68)⟩⟩,⟨⟨⟨(R u3 Z151 3),(R (R Z6972 u21 21) u85 85),(R u3 Z151 3),(R u3 Z151 3)⟩,⟨Z1504,Z7706,Z1504,Z1504⟩,(R u54 (R Z2760 u50 50) 54),Z4074⟩,⟨⟨(R Z506 u73 73),(R Z7188 u82 82),(R Z506 u73 73),(R Z506 u73 73)⟩,Z1757,(R (R Z3023 u51 51) u57 57),Z4450⟩,⟨⟨(R u3 Z942 3),Z7452,(R u3 Z942 3),(R u3 Z942 3)⟩,(R u48 Z2050 48),Z3353,Z5480⟩,⟨⟨Z1281,Z7597,Z1281,Z1281⟩,(R u112 (R u110 Z2386 110) 112),Z3704,(R (R Z6803 u68 68) u82 82)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z7013,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1547 96),Z7765,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R Z2835 u115 115),Z4158⟩,⟨⟨(R u75 Z594 75),(R (R Z7228 u21 21) u85 85),(R u75 Z594 75),(R u75 Z594 75)⟩,Z1822,Z3080,Z4546⟩,⟨⟨Z1024,(R Z7498 u82 82),Z1024,Z1024⟩,(R Z2159 u46 46),Z3447,(R (R Z6185 u21 21) u85 85)⟩,⟨⟨Z1340,(R (R Z7641 u21 21) u85 85),Z1340,Z1340⟩,(R u113 Z2510 113),Z3793,(R (R (R Z6825 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨Z334,Z7101,Z334,Z334⟩,⟨(R u96 Z1600 96),Z7849,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2933 113),Z4254⟩,⟨⟨(R Z670 u73 73),Z7268,(R Z670 u73 73),(R Z670 u73 73)⟩,(R (R Z1897 u5 5) u33 33),Z3147,Z4666⟩,⟨⟨Z1180,(R Z7524 u82 82),Z1180,Z1180⟩,(R u75 Z2230 75),Z3515,Z6645⟩,⟨⟨(R u75 Z1394 75),(R (R Z7659 u21 21) u85 85),(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R (R Z2652 u50 50) u51 51),Z3852,(R Z6854 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z6945,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1450 96),(R (R Z7686 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u113 Z2724 113),Z3986⟩,⟨⟨Z472,Z7134,Z472,Z472⟩,(R u113 (R u65 Z1705 65) 113),Z2993,Z4362⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z7426 u21 21) u85 85),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z1993,(R u48 (R u32 Z3274 32) 48),Z4924⟩,⟨⟨(R u96 Z1236 96),(R (R Z7569 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u110 Z2330 110),Z3644,(R Z6782 u68 68)⟩⟩,⟨⟨⟨(R Z167 u2 2),(R (R Z6976 u21 21) u85 85),(R Z167 u2 2),(R Z167 u2 2)⟩,⟨(R Z1514 u85 85),Z7715,(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R Z2808 u51 51),Z4094⟩,⟨⟨(R Z510 u73 73),(R Z7202 u82 82),(R Z510 u73 73),(R Z510 u73 73)⟩,Z1762,Z3035,Z4470⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z7460,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3378,Z5640⟩,⟨⟨(R Z1305 u73 73),Z7608,(R Z1305 u73 73),(R Z1305 u73 73)⟩,(R u112 (R u110 Z2390 110) 112),Z3716,(R Z6809 u68 68)⟩⟩,⟨⟨⟨Z289,Z7045,Z289,Z289⟩,⟨(R u96 Z1557 96),Z7781,(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2840,Z4174⟩,⟨⟨Z622,(R (R Z7232 u21 21) u85 85),Z622,Z622⟩,Z1834,Z3105,Z4566⟩,⟨⟨(R (R Z1041 u68 68) u82 82),(R (R (R Z7503 u21 21) u82 82) u85 85),(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,Z2170,Z3454,(R (R Z6401 u21 21) u85 85)⟩,⟨⟨(R Z1354 u82 82),(R (R Z7645 u21 21) u85 85),(R Z1354 u82 82),(R Z1354 u82 82)⟩,(R u113 Z2518 113),Z3810,(R Z6829 u68 68)⟩⟩,⟨⟨⟨Z341,(R (R Z7107 u21 21) u85 85),Z341,Z341⟩,(R u96 Z1604 96),(R u113 Z2939 113),Z4278⟩,⟨⟨(R Z695 u46 46),(R (R (R Z7399 u21 21) u82 82) u85 85),(R Z695 u46 46),(R Z695 u46 46)⟩,Z1920,Z3155,Z4690⟩,⟨⟨Z1192,(R Z7532 u82 82),Z1192,Z1192⟩,(R u48 Z2243 48),Z3555,(R Z6724 u68 68)⟩,⟨⟨Z1401,(R (R Z7664 u21 21) u85 85),Z1401,Z1401⟩,Z2672,Z3860,(R Z6868 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R Z6949 u82 82),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u96 Z1457 96),Z7690,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u54 Z2743 54),Z4022⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z7145,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R (R Z1734 u2 2) u33 33),Z2997,Z4402⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7431 u21 21) u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2019,Z3318,Z5186⟩,⟨⟨(R u96 Z1244 96),(R (R Z7574 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2340,Z3665,(R Z6792 u68 68)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6982,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1519,Z7740,Z1519,Z1519⟩,Z2815,Z4126⟩,⟨⟨(R u75 Z557 75),(R Z7207 u82 82),(R u75 Z557 75),(R u75 Z557 75)⟩,(R u3 Z1783 3),(R Z3049 u115 115),Z4514⟩,⟨⟨Z990,Z7477,Z990,Z990⟩,(R Z2133 u73 73),Z3415,(R (R Z5973 u68 68) u82 82)⟩,⟨⟨Z1312,Z7629,Z1312,Z1312⟩,(R u48 Z2406 48),Z3763,(R Z6816 u68 68)⟩⟩,⟨⟨⟨Z298,(R Z7082 u82 82),Z298,Z298⟩,⟨Z1570,Z7804,Z1570,Z1570⟩,(R (R (R Z2890 u104 104) u118 118) u128 128),Z4190⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z7237 u21 21) u85 85),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R (R (R Z1869 u68 68) u104 104) u108 108),Z3121,Z4602⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R (R Z7508 u21 21) u82 82) u85 85),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u110 Z2180 110),Z3460,(R (R Z6453 u21 21) u85 85)⟩,⟨⟨(R Z1359 u82 82),(R (R Z7650 u21 21) u85 85),(R Z1359 u82 82),(R Z1359 u82 82)⟩,(R u113 Z2551 113),Z3822,(R Z6836 u68 68)⟩⟩,⟨⟨⟨(R Z349 u67 67),(R (R Z7111 u21 21) u85 85),(R Z349 u67 67),(R Z349 u67 67)⟩,(R u96 Z1608 96),Z2959,Z4306⟩,⟨⟨(R u110 Z704 110),(R Z7404 u82 82),(R u110 Z704 110),(R u110 Z704 110)⟩,(R u54 Z1930 54),(R Z3181 u46 46),Z4706⟩,⟨⟨(R Z1198 u85 85),(R Z7539 u82 82),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u48 Z2255 48),Z3589,(R Z6740 u68 68)⟩,⟨⟨(R u75 Z1406 75),(R (R Z7669 u21 21) u85 85),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R Z2676 u115 115),Z3869,Z6897⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R (R Z6959 u21 21) u85 85),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1485,Z7698,Z1485,Z1485⟩,(R u54 Z2750 54),Z4054⟩,⟨⟨Z499,Z7169,Z499,Z499⟩,Z1749,Z3009,Z4430⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7440,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R (R Z2027 u104 104) u111 111),Z3328,Z5323⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z7579,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u112 (R u110 Z2376 110) 112),Z3697,(R (R Z6797 u68 68) u82 82)⟩⟩,⟨⟨⟨Z261,Z6994,Z261,Z261⟩,⟨(R u32 Z1533 32),Z7745,(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2823,Z4142⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R (R Z7215 u21 21) u85 85),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,(R (R Z1815 u67 67) u115 115),Z3054,Z4534⟩,⟨⟨Z999,(R (R (R Z7489 u21 21) u82 82) u85 85),Z999,Z999⟩,Z2144,Z3433,(R Z6005 u68 68)⟩,⟨⟨Z1327,(R (R Z7636 u21 21) u85 85),Z1327,Z1327⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3769,(R (R (R Z6820 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨Z310,(R Z7091 u82 82),Z310,Z310⟩,⟨(R u32 Z1575 32),Z7815,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2924 113),Z4212⟩,⟨⟨Z660,Z7245,Z660,Z660⟩,Z1879,Z3132,Z4618⟩,⟨⟨Z1148,(R Z7513 u82 82),Z1148,Z1148⟩,Z2203,Z3491,(R (R Z6469 u21 21) u85 85)⟩,⟨⟨Z1375,(R (R Z7654 u21 21) u85 85),Z1375,Z1375⟩,Z2647,Z3842,(R Z6844 u68 68)⟩⟩,⟨⟨⟨Z377,(R (R Z7116 u21 21) u85 85),Z377,Z377⟩,(R u96 Z1645 96),(R (R Z2968 u50 50) u57 57),Z4330⟩,⟨⟨(R u110 Z716 110),(R Z7410 u82 82),(R u110 Z716 110),(R u110 Z716 110)⟩,(R u54 Z1943 54),Z3222,Z4733⟩,⟨⟨(R u32 Z1212 32),(R Z7544 u82 82),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2312,Z3616,(R Z6749 u68 68)⟩,⟨⟨(R u32 Z1420 32),(R (R Z7674 u21 21) u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u54 (R u49 Z2682 49) 54),Z3874,Z6907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z6936,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1440 96),(R (R Z7683 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u49 Z2698 49),Z3881⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u104 104),Z7129,(R (R (R Z404 u68 68) u80 80) u104 104),(R (R (R Z404 u68 68) u80 80) u104 104)⟩,(R u113 (R u65 Z1695 65) 113),Z2987,Z4350⟩,⟨⟨(R Z749 u11 11),(R (R Z7423 u21 21) u85 85),(R Z749 u11 11),(R Z749 u11 11)⟩,Z1977,(R (R Z3260 u111 111) u128 128),Z4804⟩,⟨⟨(R u96 Z1229 96),(R Z7565 u82 82),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u110 Z2327 110),Z3637,(R Z6761 u68 68)⟩⟩,⟨⟨⟨Z158,(R (R Z6973 u21 21) u85 85),Z158,Z158⟩,⟨Z1508,Z7708,Z1508,Z1508⟩,Z2787,Z4078⟩,⟨⟨(R Z507 u73 73),(R (R Z7190 u21 21) u85 85),(R Z507 u73 73),(R Z507 u73 73)⟩,Z1759,(R (R Z3025 u51 51) u57 57),Z4454⟩,⟨⟨(R u3 Z944 3),Z7453,(R u3 Z944 3),(R u3 Z944 3)⟩,Z2083,Z3355,Z5499⟩,⟨⟨(R Z1301 u73 73),Z7601,(R Z1301 u73 73),(R Z1301 u73 73)⟩,(R u112 (R u110 Z2387 110) 112),Z3706,(R (R (R Z6806 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z7035,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1548 96),Z7768,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R Z2836 u115 115),Z4162⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R (R Z7229 u21 21) u85 85),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,Z1828,(R (R Z3101 u108 108) u128 128),Z4550⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R Z7500 u82 82),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,(R u110 Z2167 110),Z3449,(R (R Z6301 u21 21) u85 85)⟩,⟨⟨Z1343,(R (R Z7642 u21 21) u85 85),Z1343,Z1343⟩,(R u113 Z2515 113),Z3794,(R (R (R Z6826 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨Z335,Z7104,Z335,Z335⟩,(R u96 Z1601 96),(R u113 Z2934 113),Z4262⟩,⟨⟨Z671,Z7271,Z671,Z671⟩,Z1912,Z3152,Z4674⟩,⟨⟨Z1181,(R Z7528 u82 82),Z1181,Z1181⟩,(R u75 Z2231 75),Z3536,(R Z6716 u68 68)⟩,⟨⟨Z1395,(R (R Z7660 u21 21) u85 85),Z1395,Z1395⟩,Z2666,Z3854,(R Z6855 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z6946 u82 82),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1451 96),(R (R Z7687 u21 21) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R (R Z2731 u85 85) u118 118),Z3990⟩,⟨⟨Z478,Z7135,Z478,Z478⟩,Z1712,Z2994,Z4366⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7427 u21 21) u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1996,(R u48 (R u32 Z3280 32) 48),Z4930⟩,⟨⟨(R u96 Z1238 96),(R (R Z7570 u21 21) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u110 Z2331 110),Z3649,(R Z6783 u68 68)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6978 u21 21) u85 85),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1516 u85 85),Z7717,(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R Z2809 u51 51),Z4102⟩,⟨⟨(R u75 Z544 75),(R (R (R Z7203 u21 21) u82 82) u85 85),(R u75 Z544 75),(R u75 Z544 75)⟩,Z1763,Z3044,Z4478⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z7465,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3380,Z5651⟩,⟨⟨(R Z1306 u73 73),Z7611,(R Z1306 u73 73),(R Z1306 u73 73)⟩,(R u110 Z2399 110),Z3756,(R Z6810 u68 68)⟩⟩,⟨⟨⟨Z294,Z7050,Z294,Z294⟩,⟨(R u96 Z1558 96),Z7795,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u54 Z2841 54),Z4178⟩,⟨⟨Z628,(R (R Z7234 u21 21) u85 85),Z628,Z628⟩,Z1847,Z3108,Z4570⟩,⟨⟨Z1095,(R (R (R Z7504 u21 21) u82 82) u85 85),Z1095,Z1095⟩,Z2171,Z3455,(R (R Z6403 u21 21) u85 85)⟩,⟨⟨(R Z1355 u82 82),(R (R Z7646 u21 21) u85 85),(R Z1355 u82 82),(R Z1355 u82 82)⟩,(R u113 Z2519 113),Z3813,(R Z6831 u68 68)⟩⟩,⟨⟨⟨Z346,(R (R Z7108 u21 21) u85 85),Z346,Z346⟩,(R u96 Z1605 96),Z2942,Z4286⟩,⟨⟨(R Z697 u46 46),(R Z7400 u82 82),(R Z697 u46 46),(R Z697 u46 46)⟩,Z1922,Z3156,Z4694⟩,⟨⟨Z1193,(R Z7535 u82 82),Z1193,Z1193⟩,(R u48 Z2247 48),Z3559,(R Z6730 u68 68)⟩,⟨⟨(R u75 Z1402 75),(R (R Z7665 u21 21) u85 85),(R u75 Z1402 75),(R u75 Z1402 75)⟩,Z2673,Z3861,(R Z6880 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R Z6951 u82 82),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u96 Z1458 96),Z7694,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u54 Z2744 54),Z4030⟩,⟨⟨Z496,Z7148,Z496,Z496⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z2998,Z4406⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7432 u21 21) u85 85),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2022,Z3322,Z5211⟩,⟨⟨(R u96 Z1245 96),(R (R Z7575 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2341,Z3666,(R (R Z6793 u68 68) u82 82)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6984,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1521 32),Z7741,(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2816,Z4130⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R Z7208 u82 82),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,(R (R Z1786 u33 33) u51 51),(R Z3050 u115 115),Z4518⟩,⟨⟨Z991,Z7486,Z991,Z991⟩,(R Z2134 u73 73),Z3417,(R Z5977 u68 68)⟩,⟨⟨Z1315,(R (R Z7633 u21 21) u85 85),Z1315,Z1315⟩,(R u48 Z2408 48),Z3764,(R Z6817 u68 68)⟩⟩,⟨⟨⟨Z299,(R (R (R Z7083 u21 21) u82 82) u85 85),Z299,Z299⟩,⟨Z1572,Z7806,Z1572,Z1572⟩,(R (R Z2891 u104 104) u128 128),Z4194⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z7238,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R (R (R Z1870 u68 68) u104 104) u108 108),(R Z3126 u57 57),Z4606⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z7509 u21 21) u82 82) u85 85),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,(R u110 Z2181 110),Z3465,(R (R Z6457 u21 21) u85 85)⟩,⟨⟨Z1360,(R (R Z7651 u21 21) u85 85),Z1360,Z1360⟩,(R u113 Z2556 113),Z3823,(R Z6837 u68 68)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R Z7112 u21 21) u85 85),(R Z351 u67 67),(R Z351 u67 67)⟩,(R u32 Z1642 32),Z2962,Z4314⟩,⟨⟨Z705,(R Z7405 u82 82),Z705,Z705⟩,Z1931,(R u110 Z3190 110),Z4714⟩,⟨⟨(R Z1200 u85 85),(R Z7540 u82 82),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u48 Z2261 48),Z3613,(R Z6741 u68 68)⟩,⟨⟨Z1408,(R (R Z7670 u21 21) u85 85),Z1408,Z1408⟩,(R Z2677 u115 115),Z3870,Z6902⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z6961,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R Z1490 u21 21),Z7701,(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u54 Z2754 54),Z4058⟩,⟨⟨Z501,Z7170,Z501,Z501⟩,Z1751,Z3018,Z4434⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7443,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R Z2029 u111 111),Z3333,Z5460⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7593,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 (R u110 Z2377 110) 112),Z3699,(R (R Z6798 u68 68) u82 82)⟩⟩,⟨⟨⟨Z262,Z6998,Z262,Z262⟩,⟨(R u32 Z1534 32),Z7746,(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2827,Z4146⟩,⟨⟨(R Z588 u11 11),Z7218,(R Z588 u11 11),(R Z588 u11 11)⟩,(R (R Z1817 u67 67) u115 115),Z3075,Z4536⟩,⟨⟨Z1005,(R Z7492 u82 82),Z1005,Z1005⟩,Z2145,Z3434,(R (R Z6053 u21 21) u85 85)⟩,⟨⟨Z1336,(R (R Z7637 u21 21) u85 85),Z1336,Z1336⟩,(R u113 Z2507 113),Z3771,(R (R (R Z6821 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨(R u3 Z318 3),(R (R Z7095 u21 21) u85 85),(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u32 Z1580 32),Z7816,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u113 Z2927 113),Z4218⟩,⟨⟨(R Z665 u73 73),Z7249,(R Z665 u73 73),(R Z665 u73 73)⟩,(R Z1892 u33 33),Z3133,Z4630⟩,⟨⟨Z1167,(R Z7514 u82 82),Z1167,Z1167⟩,(R Z2211 u11 11),Z3493,(R (R Z6477 u21 21) u85 85)⟩,⟨⟨Z1388,(R (R Z7656 u21 21) u85 85),Z1388,Z1388⟩,Z2648,Z3847,(R Z6846 u68 68)⟩⟩,⟨⟨⟨Z379,(R (R Z7117 u21 21) u85 85),Z379,Z379⟩,(R u96 Z1648 96),(R (R Z2970 u50 50) u57 57),Z4334⟩,⟨⟨(R Z718 u80 80),(R (R Z7411 u21 21) u85 85),(R Z718 u80 80),(R Z718 u80 80)⟩,(R u110 Z1955 110),Z3235,Z4734⟩,⟨⟨(R u32 Z1215 32),(R Z7545 u82 82),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2313,Z3618,(R (R Z6750 u68 68) u82 82)⟩,⟨⟨(R u32 Z1424 32),(R (R Z7675 u21 21) u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u54 (R u49 Z2686 49) 54),Z3875,Z6909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z6938,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1444 96),(R (R Z7684 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u113 Z2718 113),Z3974⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u104 104),Z7130,(R (R (R Z405 u68 68) u80 80) u104 104),(R (R (R Z405 u68 68) u80 80) u104 104)⟩,(R u113 (R u65 Z1701 65) 113),Z2988,Z4354⟩,⟨⟨(R u75 Z761 75),(R (R Z7424 u21 21) u85 85),(R u75 Z761 75),(R u75 Z761 75)⟩,Z1989,(R (R Z3261 u111 111) u128 128),Z4854⟩,⟨⟨(R u96 Z1232 96),(R (R Z7567 u21 21) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u110 Z2328 110),Z3639,(R (R Z6779 u68 68) u82 82)⟩⟩,⟨⟨⟨Z160,(R (R Z6974 u21 21) u85 85),Z160,Z160⟩,⟨Z1511,Z7709,Z1511,Z1511⟩,Z2796,Z4080⟩,⟨⟨(R Z508 u73 73),Z7199,(R Z508 u73 73),(R Z508 u73 73)⟩,Z1760,Z3031,Z4458⟩,⟨⟨Z967,Z7454,Z967,Z967⟩,Z2084,Z3357,Z5505⟩,⟨⟨Z1302,Z7604,Z1302,Z1302⟩,(R u112 (R u110 Z2388 110) 112),Z3708,(R Z6807 u68 68)⟩⟩,⟨⟨⟨Z284,(R (R Z7041 u21 21) u85 85),Z284,Z284⟩,⟨(R u96 Z1549 96),Z7769,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R Z2838 u115 115),Z4166⟩,⟨⟨Z618,(R (R Z7230 u21 21) u85 85),Z618,Z618⟩,Z1831,(R (R Z3103 u108 108) u128 128),Z4554⟩,⟨⟨(R (R Z1038 u68 68) u82 82),(R (R (R Z7501 u21 21) u82 82) u85 85),(R (R Z1038 u68 68) u82 82),(R (R Z1038 u68 68) u82 82)⟩,(R u110 Z2168 110),Z3451,(R Z6349 u82 82)⟩,⟨⟨Z1349,(R (R Z7643 u21 21) u85 85),Z1349,Z1349⟩,(R u113 Z2516 113),Z3799,(R (R (R Z6827 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨Z336,Z7105,Z336,Z336⟩,(R u96 Z1602 96),(R u113 Z2936 113),Z4270⟩,⟨⟨Z676,Z7281,Z676,Z676⟩,Z1918,Z3153,Z4682⟩,⟨⟨Z1184,(R Z7530 u82 82),Z1184,Z1184⟩,(R u75 Z2235 75),Z3542,(R (R Z6717 u68 68) u82 82)⟩,⟨⟨Z1397,(R (R Z7661 u21 21) u85 85),Z1397,Z1397⟩,Z2668,Z3855,(R Z6861 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R (R (R Z6947 u21 21) u82 82) u85 85),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1452 96),Z7688,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u54 Z2737 54),Z4006⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z7136,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,Z1723,Z2995,Z4386⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7428 u21 21) u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2015,(R u48 (R u32 Z3283 32) 48),Z4957⟩,⟨⟨(R u96 Z1241 96),(R (R Z7571 u21 21) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2338,Z3661,(R Z6790 u68 68)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6979 u21 21) u85 85),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1517 u85 85),Z7728,(R Z1517 u85 85),(R Z1517 u85 85)⟩,(R Z2810 u51 51),Z4114⟩,⟨⟨(R u75 Z545 75),(R Z7205 u82 82),(R u75 Z545 75),(R u75 Z545 75)⟩,Z1765,(R Z3046 u115 115),Z4494⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z7471,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,Z2110,Z3395,Z5743⟩,⟨⟨Z1307,Z7617,Z1307,Z1307⟩,(R u48 Z2402 48),Z3759,(R Z6812 u68 68)⟩⟩,⟨⟨⟨Z295,Z7051,Z295,Z295⟩,⟨(R u96 Z1559 96),Z7799,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2865,Z4182⟩,⟨⟨Z634,(R (R Z7235 u21 21) u85 85),Z634,Z634⟩,(R (R Z1865 u104 104) u108 108),Z3109,Z4594⟩,⟨⟨(R u54 Z1108 54),(R (R (R Z7505 u21 21) u82 82) u85 85),(R u54 Z1108 54),(R u54 Z1108 54)⟩,Z2172,Z3456,Z6425⟩,⟨⟨(R Z1357 u82 82),(R (R Z7648 u21 21) u85 85),(R Z1357 u82 82),(R Z1357 u82 82)⟩,(R (R u113 Z2521 113) u115 115),Z3820,(R Z6832 u68 68)⟩⟩,⟨⟨⟨(R Z347 u67 67),(R (R Z7109 u21 21) u85 85),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u96 Z1606 96),Z2946,Z4294⟩,⟨⟨Z702,(R Z7402 u82 82),Z702,Z702⟩,Z1923,Z3158,Z4698⟩,⟨⟨Z1194,(R Z7536 u82 82),Z1194,Z1194⟩,(R u48 Z2249 48),Z3560,(R Z6735 u68 68)⟩,⟨⟨(R u75 Z1403 75),(R (R Z7666 u21 21) u85 85),(R u75 Z1403 75),(R u75 Z1403 75)⟩,Z2674,Z3866,(R Z6883 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R Z6953 u82 82),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1466,Z7696,Z1466,Z1466⟩,(R u54 Z2748 54),Z4042⟩,⟨⟨Z497,Z7151,Z497,Z497⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z2999,Z4414⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7433 u21 21) u85 85),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R Z2024 u104 104) u111 111),Z3324,Z5267⟩,⟨⟨(R u96 Z1247 96),(R (R Z7576 u21 21) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R Z2347 u111 111),Z3668,(R (R (R (R Z6794 u21 21) u68 68) u82 82) u85 85)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6990,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1522 32),Z7742,(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2821,Z4134⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z7212 u82 82),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,Z1796,(R Z3051 u115 115),Z4526⟩,⟨⟨Z992,Z7487,Z992,Z992⟩,(R Z2135 u73 73),Z3418,(R (R (R Z5981 u21 21) u68 68) u85 85)⟩,⟨⟨Z1316,(R (R Z7634 u21 21) u85 85),Z1316,Z1316⟩,(R u48 Z2411 48),Z3765,(R (R (R Z6818 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨Z300,(R Z7084 u82 82),Z300,Z300⟩,⟨(R u32 Z1573 32),Z7807,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R (R Z2892 u104 104) u118 118) u128 128),Z4202⟩,⟨⟨Z646,Z7239,Z646,Z646⟩,Z1871,(R Z3130 u57 57),Z4610⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z7510 u21 21) u82 82) u85 85),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,Z2182,Z3488,(R (R Z6461 u21 21) u85 85)⟩,⟨⟨Z1362,(R (R Z7652 u21 21) u85 85),Z1362,Z1362⟩,Z2628,Z3826,(R Z6838 u68 68)⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R Z7114 u21 21) u85 85),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1643 96),Z2965,Z4318⟩,⟨⟨(R u110 Z707 110),(R Z7408 u82 82),(R u110 Z707 110),(R u110 Z707 110)⟩,(R u54 Z1934 54),(R u110 Z3203 110),Z4722⟩,⟨⟨Z1201,(R Z7542 u82 82),Z1201,Z1201⟩,Z2295,Z3614,(R Z6744 u68 68)⟩,⟨⟨Z1413,(R (R Z7671 u21 21) u85 85),Z1413,Z1413⟩,(R Z2678 u115 115),Z3871,(R Z6903 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z6962,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1498,Z7702,Z1498,Z1498⟩,(R u54 (R Z2757 u50 50) 54),Z4062⟩,⟨⟨Z503,Z7171,Z503,Z503⟩,Z1753,(R (R Z3020 u51 51) u57 57),Z4442⟩,⟨⟨Z936,Z7445,Z936,Z936⟩,(R u48 Z2035 48),Z3335,Z5463⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7595,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 (R u110 Z2378 110) 112),Z3701,(R (R Z6799 u68 68) u82 82)⟩⟩,⟨⟨⟨Z267,Z7000,Z267,Z267⟩,⟨(R u32 Z1535 32),Z7747,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2833,Z4150⟩,⟨⟨(R Z590 u11 11),Z7224,(R Z590 u11 11),(R Z590 u11 11)⟩,Z1818,Z3077,Z4538⟩,⟨⟨Z1014,(R Z7493 u82 82),Z1014,Z1014⟩,Z2146,Z3445,(R (R Z6055 u21 21) u85 85)⟩,⟨⟨Z1337,(R (R Z7639 u21 21) u85 85),Z1337,Z1337⟩,(R u113 Z2508 113),Z3773,(R (R (R Z6822 u21 21) u68 68) u85 85)⟩⟩,⟨⟨⟨Z320,Z7096,Z320,Z320⟩,⟨(R u32 Z1582 32),Z7817,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2928 113),Z4234⟩,⟨⟨(R Z666 u73 73),Z7258,(R Z666 u73 73),(R Z666 u73 73)⟩,(R (R Z1894 u5 5) u33 33),Z3134,Z4642⟩,⟨⟨(R Z1172 u21 21),(R Z7521 u82 82),(R Z1172 u21 21),(R Z1172 u21 21)⟩,(R Z2212 u11 11),Z3495,(R (R Z6481 u21 21) u85 85)⟩,⟨⟨(R u75 Z1389 75),(R (R Z7657 u21 21) u85 85),(R u75 Z1389 75),(R u75 Z1389 75)⟩,(R (R Z2649 u50 50) u51 51),Z3848,(R Z6847 u68 68)⟩⟩,⟨⟨⟨Z382,Z7118,Z382,Z382⟩,(R u96 Z1649 96),(R (R Z2971 u50 50) u57 57),Z4338⟩,⟨⟨Z724,Z7415,Z724,Z724⟩,(R u110 Z1959 110),Z3248,Z4751⟩,⟨⟨(R u32 Z1216 32),(R Z7549 u82 82),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2314,Z3620,(R (R (R Z6752 u21 21) u68 68) u85 85)⟩,⟨⟨(R u32 Z1430 32),(R (R Z7676 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u54 (R u49 Z2687 49) 54),Z3876,Z6916⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21703 ok21703)
