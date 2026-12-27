import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s26194 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 8043600158137004769310) (lf 1138821) (lf 1138821)) (node (lf 1044936279962452104) (lf 891801246838079508) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 999912930287337614) (lf 945840593672814606) (lf 999912930287337614) (lf 999912930287337614)) (lf 3490065)) (node (node (lf 43432789811215) (lf 918828890305691692) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703081) (lf 17248337958) (lf 7583703081) (lf 7583703081)) (node (lf 1558297154291458074) (lf 8560027923010472411158) (lf 1558297154291458074) (lf 1558297154291458074)) (lf 3490121)) (node (node (lf 117658348617879) (lf 9150539933640156676168) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228341815) (lf 137454926700654) (lf 4228341815) (lf 4228341815)) (node (lf 15906709733) (lf 16778477594) (lf 15906709733) (lf 15906709733)) (lf 6420169578360718196752)) (node (node (lf 86441664369572614550765582) (lf 141304022499336) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729259987013) (lf 9932275724) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407344877742) (lf 127554758180906) (lf 131407344877742) (lf 131407344877742)) (lf 7526983236581629083676))) (node (node (node (lf 319503) (lf 981871587702292510) (lf 319503) (lf 319503)) (node (lf 1053937981860438154) (lf 747686059164614682) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119861130453186) (lf 8781415869095107444750) (lf 119861130453186) (lf 119861130453186)) (lf 3375389)) (node (node (lf 927837191354318991) (lf 837765195719196718) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639143) (lf 141304022777898) (lf 12416639143) (lf 12416639143)) (node (lf 9224371956933029609626) (lf 7453367393773962166294) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440993)) (node (node (lf 1269787) (lf 112158642765900) (lf 1269787) (lf 1269787)) (node (lf 516153) (lf 78074452492296) (lf 516153) (lf 516153)) (node (lf 66528037642281) (lf 108862657576996) (lf 66528037642281) (lf 66528037642281)) (lf 8043537100045640073232)) (node (node (lf 1319057) (lf 108862456250380) (lf 1319057) (lf 1319057)) (node (lf 128107668906121) (lf 115459727065100) (lf 128107668906121) (lf 128107668906121)) (node (lf 8389599317) (lf 1126029662368923716) (lf 8389599317) (lf 8389599317)) (lf 774704906270769180))) (node (node (node (lf 110510650499205) (lf 7527172394363048755240) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062952877763674276) (lf 1157518573728776228) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1761367) (lf 16778379278) (lf 1761367) (lf 1761367)) (lf 3309863)) (node (node (lf 46731190542357) (lf 95665834033198) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622839) (lf 1157552660871446598) (lf 16711622839) (lf 16711622839)) (node (lf 6376087631) (lf 1044950572338053142) (lf 6376087631) (lf 6376087631)) (lf 3482023)) (node (node (lf 120409073868939) (lf 8456732784) (lf 120409073868939) (lf 120409073868939)) (node (lf 1728707) (lf 90169080578056) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 8707755006783841157158) (lf 15906726059) (lf 15906726059)) (lf 7527172381168909221904)) (node (node (lf 1026919682362613892) (lf 725162012908371982) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8043708269824413548682) (lf 13153894412) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 138004414546106) (lf 1126030762014785606) (lf 138004414546106) (lf 138004414546106)) (lf 7527172387765978988572))) (node (node (node (lf 11476885643) (lf 7600842279266732589100) (lf 11476885643) (lf 11476885643)) (node (lf 105015105904783) (lf 765703206922960934) (lf 105015105904783) (lf 105015105904783)) (node (lf 8120901717) (lf 8560181044298291658772) (lf 8120901717) (lf 8120901717)) (lf 3375425)) (node (node (lf 954862087519273109) (lf 8043699252721969889338) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16845856939) (lf 129756466258028) (lf 16845856939) (lf 16845856939)) (node (lf 1827033) (lf 945849390571274266) (lf 1827033) (lf 1827033)) (lf 3539325)) (node (node (lf 846764701413228692) (lf 1157518571849728008) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8412634141899923931268) (lf 108860778528776) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307900154029) (lf 1126007670391210026) (lf 130307900154029) (lf 130307900154029)) (lf 8043492068447412797464)) (node (node (lf 57727112241161) (lf 115459526606862) (lf 57727112241161) (lf 57727112241161)) (node (lf 129756131049668) (lf 15972810764) (lf 129756131049668) (lf 129756131049668)) (node (lf 3252619) (lf 137454927102062) (lf 3252619) (lf 3252619)) (lf 85770363600924)))) (node (node (node (node (lf 10000343173) (lf 9150422816960100646942) (lf 10000343173) (lf 10000343173)) (node (lf 163830319906859) (lf 1157515274254319638) (lf 163830319906859) (lf 163830319906859)) (node (lf 5436465229) (lf 90169483231246) (lf 5436465229) (lf 5436465229)) (lf 3277077)) (node (node (lf 96216999387275) (lf 927836089694666796) (lf 96216999387275) (lf 96216999387275)) (node (lf 1523892) (lf 1157532867782803498) (lf 1523892) (lf 1523892)) (node (lf 138003542139035) (lf 6272640665065582018582) (lf 138003542139035) (lf 138003542139035)) (lf 3244363)) (node (node (lf 13745439023113) (lf 8043708269816829296716) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 738665108095467528) (lf 4228309039) (lf 4228309039)) (node (lf 15906676901) (lf 945847192219074596) (lf 15906676901) (lf 15906676901)) (lf 8043483056850111528976)) (node (node (lf 8191075032088930599054) (lf 141297176444940) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259970569) (lf 891795194289242124) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856946281) (lf 130853293113386) (lf 62129856946281) (lf 62129856946281)) (lf 9150296715071022415900))) (node (node (node (lf 581671) (lf 1116979577060458526) (lf 581671) (lf 581671)) (node (lf 26941055131661) (lf 1157533966220705818) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544200349672429617172) (lf 108861181181966) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3359007)) (node (node (lf 44531361898509) (lf 9150503890549486485550) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282290327) (lf 1157536168062566468) (lf 12282290327) (lf 12282290327)) (node (lf 6241869853) (lf 8781532967083465801750) (lf 6241869853) (lf 6241869853)) (lf 3539297)) (node (node (lf 50031738740763) (lf 113258154393678) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564833) (lf 6124994647185017716744) (lf 1564833) (lf 1564833)) (node (lf 1621361843598065704) (lf 14094204964) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 7527046280379342618640)) (node (node (lf 160532187676709) (lf 14094180364) (lf 160532187676709) (lf 160532187676709)) (node (lf 1044953874296242312) (lf 882796790993436684) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8121032761) (lf 8707773038774536716358) (lf 8121032761) (lf 8121032761)) (lf 8043564128240474112028))) (node (node (node (lf 92919001391241) (lf 918826690477129768) (lf 92919001391241) (lf 92919001391241)) (node (lf 1433647) (lf 1157533966891794468) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 82473304375316) (lf 119311441649815) (lf 119311441649815)) (lf 3162411)) (node (node (lf 1243039680132481045) (lf 7527172400960118521908) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12416524441) (lf 17248600134) (lf 12416524441) (lf 12416524441)) (node (lf 6376054815) (lf 8707908120375079010326) (lf 6376054815) (lf 6376054815)) (lf 3375481)) (node (node (lf 981886983818403978) (lf 2105377) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 178126521434181) (lf 91268592222216) (lf 178126521434181) (lf 178126521434181)) (node (lf 16846250187) (lf 14094221350) (lf 16846250187) (lf 16846250187)) (lf 79173293834256)) (node (node (lf 1324087980348211239) (lf 738678859104550926) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1679437) (lf 1071965570347876364) (lf 1679437) (lf 1679437)) (node (lf 14020102025498287898684) (lf 14094516298) (lf 14020102025498287898684) (lf 14020102025498287898684)) (lf 8043699236229295472668))) (node (node (node (lf 24740957921293) (lf 783720901618548780) (lf 24740957921293) (lf 24740957921293)) (node (lf 131404458745999) (lf 891803996489564198) (lf 131404458745999) (lf 131404458745999)) (node (lf 14564384969) (lf 945866982354927636) (lf 14564384969) (lf 14564384969)) (lf 3506497)) (node (node (lf 2080579607) (lf 9150566947541339553850) (lf 2080579607) (lf 2080579607)) (node (lf 4094124061) (lf 16778936481) (lf 4094124061) (lf 4094124061)) (node (lf 2105565) (lf 945864783734292506) (lf 2105565) (lf 2105565)) (lf 3506559)) (node (node (lf 990895282853224596) (lf 1157533965012746248) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 47834058006599) (lf 1044950571398529032) (lf 47834058006599) (lf 47834058006599)) (node (lf 1067481769849749676) (lf 8707755008982864412714) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 7600842268271616311320)) (node (node (lf 101716168335525) (lf 1157554856136638478) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028197556295) (lf 6124994650483552600078) (lf 61028197556295) (lf 61028197556295)) (node (lf 3449251) (lf 16779165806) (lf 3449251) (lf 3449251)) (lf 6862963501421172195358)))) (node (node (node (node (lf 13221666949) (lf 8043681222930297585694) (lf 13221666949) (lf 13221666949)) (node (lf 96218878664843) (lf 1157533965952270358) (lf 96218878664843) (lf 96218878664843)) (node (lf 7583965261) (lf 91268994875406) (lf 7583965261) (lf 7583965261)) (lf 3408153)) (node (node (lf 113811198713999) (lf 1116987273641852972) (lf 113811198713999) (lf 113811198713999)) (node (lf 3557072917) (lf 1157536166317735978) (lf 3557072917) (lf 3557072917)) (node (lf 138003676356811) (lf 1125991176374370326) (lf 138003676356811) (lf 138003676356811)) (lf 3391821)) (node (node (lf 84628054252200188107194376) (lf 954875279510765644) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341871) (lf 1071931485486940168) (lf 8523341871) (lf 8523341871)) (node (lf 15638257863) (lf 7231889378995314442276) (lf 15638257863) (lf 15638257863)) (lf 6862900443329807499280)) (node (node (lf 1318945) (lf 90170758299660) (lf 1318945) (lf 1318945)) (node (lf 119310502125765) (lf 1062931982679457804) (lf 119310502125765) (lf 119310502125765)) (node (lf 111225898279995991730552880) (lf 945864786552864836) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 8043537106642709839900))) (node (node (node (lf 4899151881) (lf 6420241649148895789096) (lf 4899151881) (lf 4899151881)) (node (lf 59927477723173) (lf 1157554856941944858) (lf 59927477723173) (lf 59927477723173)) (node (lf 121510330785941) (lf 1044950571801182222) (lf 121510330785941) (lf 121510330785941)) (lf 3195173)) (node (node (lf 82209907429036952849072140) (lf 927837188266770478) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639543) (lf 1157555959272161348) (lf 8120639543) (lf 8120639543)) (node (lf 8389369885) (lf 945864783465857046) (lf 8389369885) (lf 8389369885)) (lf 3309933)) (node (node (lf 87421711769739) (lf 116556689277012) (lf 87421711769739) (lf 87421711769739)) (node (lf 2105533) (lf 7453160220494521352200) (lf 2105533) (lf 2105533)) (node (lf 1117020816129425608) (lf 7231889380094826070054) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 7379481334988652527632)) (node (node (lf 99517145063557) (lf 141303082745868) (lf 99517145063557) (lf 99517145063557)) (node (lf 181424653697099) (lf 891806189405683724) (lf 181424653697099) (lf 181424653697099)) (node (lf 1153058409375531192) (lf 1062964974068793414) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 6863008536317934354460))) (node (node (node (lf 756688309946753156) (lf 954855487496159272) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 61027123585067) (lf 1157552658589745188) (lf 61027123585067) (lf 61027123585067)) (node (lf 122609976533143) (lf 91269397528596) (lf 122609976533143) (lf 122609976533143)) (lf 3326251)) (node (node (lf 117108257235077) (lf 1116991671688364084) (lf 117108257235077) (lf 117108257235077)) (node (lf 1414164371881811994) (lf 1157552661139882058) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14967070927) (lf 129752439291926) (lf 14967070927) (lf 14967070927)) (lf 3506553)) (node (node (lf 33537051025421) (lf 1157503178686709768) (lf 33537051025421) (lf 33537051025421)) (node (lf 112713432342661) (lf 93467615510536) (lf 112713432342661) (lf 112713432342661)) (node (lf 1941613) (lf 1126029660355657766) (lf 1941613) (lf 1941613)) (lf 6346382606463792283672)) (node (node (lf 127005875364007) (lf 765700456868823054) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 13556596748) (lf 59928551710733) (lf 59928551710733)) (node (lf 2105473) (lf 129755928952906) (lf 2105473) (lf 2105473)) (lf 8043708243428550230044))) (node (node (node (lf 1206988891270283277) (lf 7527109346167288709164) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1071961176664260750) (lf 115459862306854) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16711885013) (lf 14094073876) (lf 16711885013) (lf 16711885013)) (lf 3195205)) (node (node (lf 47832447000599) (lf 102263038115898) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107757) (lf 137454524047464) (lf 8389107757) (lf 8389107757)) (node (lf 1153043565163249824) (lf 1044950572606488602) (lf 1153043565163249824) (lf 1153043565163249824)) (lf 13087260796)) (node (node (lf 52228882915351) (lf 1044923633363648520) (lf 52228882915351) (lf 52228882915351)) (node (lf 127008023060679) (lf 137453047447560) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826572574799) (lf 8560199070791429079082) (lf 69826572574799) (lf 69826572574799)) (lf 918817895189413912)) (node (node (lf 128105521160359) (lf 17248141326) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405532717255) (lf 7453160223793056235534) (lf 131405532717255) (lf 131405532717255)) (lf 3383707) (lf 7600842271570151194654)))) (node (node (node (node (lf 188425) (lf 918821193724297246) (lf 188425) (lf 188425)) (node (lf 129205167055019) (lf 10805755926) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965201) (lf 7453250295785603809294) (lf 7583965201) (lf 7583965201)) (lf 3162395)) (node (node (lf 113811198828687) (lf 94566456721452) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685058197) (lf 1157555957527330858) (lf 12685058197) (lf 12685058197)) (node (lf 138003407790235) (lf 945849390302838806) (lf 138003407790235) (lf 138003407790235)) (lf 3359063)) (node (node (lf 6789122479188201341064) (lf 1117004865827897420) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819325087) (lf 6124958618387998687240) (lf 12819325087) (lf 12819325087)) (node (lf 15503777959) (lf 107763145932836) (lf 15503777959) (lf 15503777959)) (lf 711647914417700880)) (node (node (lf 270353) (lf 93469293232140) (lf 270353) (lf 270353)) (node (lf 119310502125705) (lf 10334978060) (lf 119310502125705) (lf 119310502125705)) (node (lf 991285) (lf 1062964973934575684) (lf 991285) (lf 991285)) (lf 7527046286976412385308))) (node (node (node (lf 40134926016521) (lf 783718701655769128) (lf 40134926016521) (lf 40134926016521)) (node (lf 90673421238059478307602444) (lf 141304022646810) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990910679573217428) (lf 137453047496718) (lf 990910679573217428) (lf 990910679573217428)) (lf 3326245)) (node (node (lf 87970662170760) (lf 954858786970566702) (lf 87970662170760) (lf 87970662170760)) (node (lf 8120639513) (lf 1157536168196784198) (lf 8120639513) (lf 8120639513)) (node (lf 14832804045) (lf 1126008768560676886) (lf 14832804045) (lf 14832804045)) (lf 3309935)) (node (node (lf 120407060603019) (lf 119855224062042) (lf 120407060603019) (lf 120407060603019)) (node (lf 1153025970829459616) (lf 82472499068936) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 1117020815994978472) (lf 8781415882289246978086) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 7527082309176361648144)) (node (node (lf 125906229502117) (lf 16778534924) (lf 125906229502117) (lf 125906229502117)) (node (lf 113813212455051) (lf 11408850956) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846241978) (lf 1126027463479853126) (lf 16846241978) (lf 16846241978)) (lf 837755300114546716))) (node (node (node (lf 900812294652559497) (lf 1116985075021316136) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 91277957943850287122137102) (lf 11007172644) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 972895731106496662) (lf 93468420816916) (lf 972895731106496662) (lf 972895731106496662)) (lf 3359035)) (node (node (lf 117110136348821) (lf 8043618185729653817398) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819325099) (lf 17248632906) (lf 12819325099) (lf 12819325099)) (node (lf 14966972575) (lf 90170288537626) (lf 14966972575) (lf 14966972575)) (lf 3416479)) (node (node (lf 85837127663781805736280076) (lf 1157515273314795528) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111747289221) (lf 7453376393276635529224) (lf 117111747289221) (lf 117111747289221)) (node (lf 68726792233005) (lf 8560172049193664806954) (lf 68726792233005) (lf 68726792233005)) (lf 7895909108658213191704)) (node (node (lf 126456052433063) (lf 891801246435426318) (lf 126456052433063) (lf 126456052433063)) (node (lf 130305886871749) (lf 1720332) (lf 130305886871749) (lf 130305886871749)) (node (lf 1056881) (lf 1071984268756762728) (lf 1056881) (lf 1056881)) (lf 9150566931048665137180))) (node (node (node (lf 1171471) (lf 7822338316140471222316) (lf 1171471) (lf 1171471)) (node (lf 7583703087) (lf 1157554857747251238) (lf 7583703087) (lf 7583703087)) (node (lf 1794139) (lf 84672461881366) (lf 1794139) (lf 1794139)) (lf 3211591)) (node (node (lf 118208171548823) (lf 927851481917931592) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107357) (lf 137454792482924) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 127553684439066) (lf 1925351) (lf 1925351)) (lf 6420151563962208682000)) (node (node (lf 34636696838159) (lf 1157555955245629448) (lf 34636696838159) (lf 34636696838159)) (node (lf 1035941177416278210) (lf 675618010907656204) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1648379043718479918) (lf 1062964972189745194) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 83571340443672)) (node (node (lf 128104447385737) (lf 747686058761961492) (lf 128104447385737) (lf 128104447385737)) (node (lf 122609439662223) (lf 82472901722126) (lf 122609439662223) (lf 122609439662223)) (lf 3326221) (lf 783713205037154334))))) (node (node (node (node (node (lf 1597573) (lf 7527109338470707314718) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1157552657516003348) (lf 1400875) (lf 1400875)) (node (lf 1071970524325265550) (lf 84671925010446) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3522833)) (node (node (lf 43433863553039) (lf 927836088755142700) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703057) (lf 137450094862374) (lf 7583703057) (lf 7583703057)) (node (lf 121510733439179) (lf 8707601875600417259542) (lf 121510733439179) (lf 121510733439179)) (lf 3539273)) (node (node (lf 117659959230615) (lf 109959485194312) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228341807) (lf 141304023335022) (lf 4228341807) (lf 4228341807)) (node (lf 15638241477) (lf 6272640672762163413028) (lf 15638241477) (lf 15638241477)) (lf 6862891436130552741904)) (node (node (lf 87421577519247) (lf 88520215609356) (lf 87421577519247) (lf 87421577519247)) (node (lf 40136939708425) (lf 738672804676943884) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407344681134) (lf 8781713122063677227050) (lf 131407344681134) (lf 131407344681134)) (lf 7600770212876601507868))) (node (node (node (lf 581647) (lf 9150566932148176764958) (lf 581647) (lf 581647)) (node (lf 1053944578930204810) (lf 765700457674129434) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1744981) (lf 93468018163726) (lf 1744981) (lf 1744981)) (lf 3391773)) (node (node (lf 927837191354310794) (lf 837765196658720814) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416639127) (lf 891820489163980868) (lf 12416639127) (lf 12416639127)) (node (lf 9224362949183415074970) (lf 945863683954212886) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3473761)) (node (node (lf 32437673631771) (lf 1117005965339525198) (lf 32437673631771) (lf 32437673631771)) (node (lf 96718788214909369626001440) (lf 1125977981295116296) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 62129453998121) (lf 111061680865316) (lf 62129453998121) (lf 62129453998121)) (lf 756683910691487760)) (node (node (lf 1351717) (lf 141300532297740) (lf 1351717) (lf 1351717)) (node (lf 1044953874296258756) (lf 1062939679260966924) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8389599285) (lf 130855037943876) (lf 8389599285) (lf 8389599285)) (lf 6862972507520915324956))) (node (node (node (lf 92919001325701) (lf 7600959370658021179432) (lf 92919001325701) (lf 92919001325701)) (node (lf 129753983303844) (lf 882795697723179044) (lf 129753983303844) (lf 129753983303844)) (node (lf 12617996333166656798742) (lf 6124994653782087483412) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3457321)) (node (node (lf 46732801155093) (lf 95665968250926) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622761) (lf 1157554859894734918) (lf 12416622761) (lf 12416622761)) (node (lf 8523604059) (lf 1062964970847567894) (lf 8523604059) (lf 8523604059)) (lf 3506545)) (node (node (lf 837756402579759242) (lf 136347898577016) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1613893) (lf 7231871349203642138632) (lf 1613893) (lf 1613893)) (node (lf 16846282987) (lf 108862791794726) (lf 16846282987) (lf 16846282987)) (lf 7600959357463881646096)) (node (node (lf 1026919682631049348) (lf 1157507577135939598) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8634004080183119200394) (lf 909835981346619404) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8389501021) (lf 16778838086) (lf 8389501021) (lf 8389501021)) (lf 8043681221830785957916))) (node (node (node (lf 13624369291) (lf 8043564137036567134252) (lf 13624369291) (lf 13624369291)) (node (lf 131403384971407) (lf 1157518573862993958) (lf 131403384971407) (lf 131403384971407)) (node (lf 8120901705) (lf 8707754996888236507156) (lf 8120901705) (lf 8120901705)) (lf 3408193)) (node (node (lf 954862087250813060) (lf 918836586081779770) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16845856923) (lf 141303083581548) (lf 16845856923) (lf 16845856923)) (node (lf 2105567) (lf 8707628899397204787226) (lf 2105567) (lf 2105567)) (lf 3359103)) (node (node (lf 990879889489084564) (lf 882794046778015752) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8412670170696942895236) (lf 1126008767621152776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497500845) (lf 7453376411968333201450) (lf 130307497500845) (lf 130307497500845)) (lf 756688308603781144)) (node (node (lf 57727112224777) (lf 1044923633766301710) (lf 57727112224777) (lf 57727112224777)) (node (lf 129757137707210) (lf 2048012) (lf 129757137707210) (lf 129757137707210)) (node (lf 3318163) (lf 2048210) (lf 3318163) (lf 3318163)) (lf 85770363699228)))) (node (node (node (node (lf 11074084997) (lf 837756400431480862) (lf 11074084997) (lf 11074084997)) (node (lf 163831125213227) (lf 747686058896179222) (lf 163831125213227) (lf 163831125213227)) (node (lf 5436465225) (lf 1125990076325855246) (lf 5436465225) (lf 5436465225)) (lf 3293461)) (node (node (lf 113809185431691) (lf 954857686519414828) (lf 113809185431691) (lf 113809185431691)) (node (lf 1523894) (lf 891806195512819754) (lf 1523894) (lf 1523894)) (node (lf 122610245066955) (lf 7231871356900223533078) (lf 122610245066955) (lf 122610245066955)) (lf 3260747)) (node (node (lf 31337759285257) (lf 927853680941187148) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309023) (lf 747672307484426248) (lf 4228309023) (lf 4228309023)) (node (lf 15369543845) (lf 8707610890496253411364) (lf 15369543845) (lf 15369543845)) (lf 702640715162943504)) (node (node (lf 8191210140627843104918) (lf 141297310679052) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754527527676485877828) (lf 909809593067159564) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129856946257) (lf 1126030760135737386) (lf 62129856946257) (lf 62129856946257)) (lf 711654511353249820))) (node (node (node (lf 1122313) (lf 86869875228702) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 909815645750247450) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530437) (lf 1126008768023805966) (lf 119311307530437) (lf 119311307530437)) (lf 3408159)) (node (node (lf 44531361898505) (lf 918829989817319470) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015642742935) (lf 1157552660737228868) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369941) (lf 107762206408726) (lf 8389369941) (lf 8389369941)) (lf 3211625)) (node (node (lf 1270046982769180699) (lf 1117009263874408532) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 2105535) (lf 6272568599774962565128) (lf 2105535) (lf 2105535)) (node (lf 128108608430249) (lf 129753378816036) (lf 128108608430249) (lf 128108608430249)) (lf 7600833256674315042832)) (node (node (lf 99517413531813) (lf 17248698380) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 1062940778772611084) (lf 1663051) (lf 1663051)) (node (lf 13872528070709319761976) (lf 8781560015069509140550) (lf 13872528070709319761976) (lf 13872528070709319761976)) (lf 783712104586002460))) (node (node (node (lf 110511187435657) (lf 918826691282436136) (lf 110511187435657) (lf 110511187435657)) (node (lf 34637770743847) (lf 909817295487451172) (lf 34637770743847) (lf 34637770743847)) (node (lf 122609976631495) (lf 84672327663636) (lf 122609976631495) (lf 122609976631495)) (lf 3195179)) (node (node (lf 1243039680132513813) (lf 7822338320538517733428) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16711622825) (lf 137452242346054) (lf 16711622825) (lf 16711622825)) (node (lf 6375989279) (lf 127553416003606) (lf 6375989279) (lf 6375989279)) (lf 3408249)) (node (node (lf 981886983952621706) (lf 88519812939784) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 178126521466949) (lf 7305676339897124077576) (lf 178126521466949) (lf 178126521466949)) (node (lf 16846250155) (lf 127554489745446) (lf 16846250155) (lf 16846250155)) (lf 1116971880881782800)) (node (node (lf 100617059377319) (lf 1157515273717448718) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928820162635) (lf 13288128524) (lf 59928820162635) (lf 59928820162635)) (node (lf 1720445434923434078) (lf 137453047988298) (lf 1720445434923434078) (lf 1720445434923434078)) (lf 918820093407363100))) (node (node (node (lf 42333143965709) (lf 7527082324569524437036) (lf 42333143965709) (lf 42333143965709)) (node (lf 855780147877691534) (lf 1157533967026012198) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16711885015) (lf 1044950572203835412) (lf 16711885015) (lf 16711885015)) (lf 3522881)) (node (node (lf 30238650343447) (lf 981886981670387770) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107771) (lf 1157554862176436328) (lf 8389107771) (lf 8389107771)) (node (lf 1810593) (lf 8560181047596826542106) (lf 1810593) (lf 1810593)) (lf 981891931620196380)) (node (node (lf 1302559) (lf 909815644542287880) (lf 1302559) (lf 1302559)) (node (lf 1468220762757857351) (lf 1062964969908043784) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 130307833036972) (lf 108863060230186) (lf 130307833036972) (lf 130307833036972)) (lf 7527091320773662916632)) (node (node (lf 92919941079177) (lf 1071945231530573838) (lf 92919941079177) (lf 92919941079177)) (node (lf 43435743043599) (lf 6272568603073497448462) (lf 43435743043599) (lf 43435743043599)) (lf 3482023) (lf 7527046288075924013086)))) (node (node (node (node (lf 13221798021) (lf 7600977379558972555294) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431499) (lf 909815645481811990) (lf 102815948431499) (lf 102815948431499)) (node (lf 5436448785) (lf 1125991175837499406) (lf 5436448785) (lf 5436448785)) (lf 3424537)) (node (node (lf 96217938911371) (lf 94566322405420) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416622757) (lf 141301338423338) (lf 12416622757) (lf 12416622757)) (node (lf 138003407855819) (lf 7231889371298733047830) (lf 138003407855819) (lf 138003407855819)) (lf 3457357)) (node (node (lf 84122774184073) (lf 963882478765523020) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341855) (lf 9126903816) (lf 8523341855) (lf 8523341855)) (node (lf 15638257831) (lf 7305676355290286866468) (lf 15638257831) (lf 15638257831)) (lf 7379409277394614468624)) (node (node (lf 270367) (lf 141298250317836) (lf 270367) (lf 270367)) (node (lf 128106595147973) (lf 1071939182068416524) (lf 128106595147973) (lf 128106595147973)) (node (lf 111225898279994892218925104) (lf 108864805060676) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 6420241642551826022428))) (node (node (node (lf 4899282953) (lf 7527046293573482151976) (lf 4899282953) (lf 4899282953)) (node (lf 59926403915789) (lf 1157555956453589018) (lf 59926403915789) (lf 59926403915789)) (node (lf 117112149942421) (lf 1062964970310696974) (lf 117112149942421) (lf 117112149942421)) (lf 3227941)) (node (node (lf 82209907429036952849072136) (lf 9150512897748741242926) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639541) (lf 13154656324) (lf 8120639541) (lf 8120639541)) (node (lf 14832853205) (lf 8707754997987748134934) (lf 14832853205) (lf 14832853205)) (lf 3342701)) (node (node (lf 102815008792731) (lf 117656200806486) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515681) (lf 8559964864919107715080) (lf 1515681) (lf 1515681)) (node (lf 1117020816129425576) (lf 7305676356389798494246) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 7527055287578597376016)) (node (node (lf 125906229469349) (lf 141303216979980) (lf 125906229469349) (lf 125906229469349)) (node (lf 181425459003467) (lf 115460129767436) (lf 181425459003467) (lf 181425459003467)) (node (lf 1153058409375531192) (lf 1071972173323550790) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 7379535384781250838556))) (node (node (node (lf 900803498022609028) (lf 1116985074618597416) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 61026049810447) (lf 1157554857613033508) (lf 61026049810447) (lf 61026049810447)) (node (lf 999917878962176198) (lf 7231889370199221420052) (lf 999917878962176198) (lf 999917878962176198)) (lf 3391789)) (node (node (lf 117110136316053) (lf 98964368916532) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685107371) (lf 1157554860163170378) (lf 12685107371) (lf 12685107371)) (node (lf 14967070879) (lf 130851950936086) (lf 14967070879) (lf 14967070879)) (lf 3187075)) (node (node (lf 51129237069837) (lf 1157506477221642248) (lf 51129237069837) (lf 51129237069837)) (node (lf 125908377215173) (lf 945863683014688776) (lf 125908377215173) (lf 125908377215173)) (node (lf 68727060930637) (lf 130853024677926) (lf 68727060930637) (lf 68727060930637)) (lf 6862891440528599253016)) (node (node (lf 100067236446375) (lf 1157518572252381198) (lf 100067236446375) (lf 100067236446375)) (node (lf 59928551661581) (lf 127557442535436) (lf 59928551661581) (lf 59928551661581)) (node (lf 1056895) (lf 130855440597066) (lf 1056895) (lf 1056895)) (lf 927827292662120476))) (node (node (node (lf 1207006483456327693) (lf 7527172396562072010796) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 1071961176664227982) (lf 1044926383820439590) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564368537) (lf 16778428436) (lf 14564368537) (lf 14564368537)) (lf 3227973)) (node (node (lf 3691241495) (lf 918844282663174216) (lf 3691241495) (lf 3691241495)) (node (lf 8389107741) (lf 141304023285864) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 1062964971116003354) (lf 1892581) (lf 1892581)) (lf 5756068777307456864272)) (node (node (lf 34636696870927) (lf 1157552656710696968) (lf 34636696870927) (lf 34636696870927)) (node (lf 127008023109831) (lf 127552476479496) (lf 127008023109831) (lf 127008023109831)) (node (lf 69826572574767) (lf 8707773023381373927466) (lf 69826572574767) (lf 69826572574767)) (lf 1116976278525575192)) (node (node (lf 128104447402121) (lf 137449759162382) (lf 128104447402121) (lf 128104447402121)) (node (lf 113813078204559) (lf 945838394649526286) (lf 113813078204559) (lf 113813078204559)) (lf 3178765) (lf 7822203200455068467230)))) (node (node (node (node (lf 319497) (lf 927828392173748254) (lf 319497) (lf 319497)) (node (lf 129204361715851) (lf 17248206870) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410953392339) (lf 945849389765967886) (lf 120410953392339) (lf 120410953392339)) (lf 3244315)) (node (node (lf 783713206245908618) (lf 810743598894448686) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12148056213) (lf 11409825834) (lf 12148056213) (lf 12148056213)) (node (lf 9224371956933029675210) (lf 8560054944608236683286) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359067)) (node (node (lf 7969822190145161576596) (lf 112158508449868) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819292335) (lf 6272532570977943535624) (lf 12819292335) (lf 12819292335)) (node (lf 1071984270166769830) (lf 945864784405381156) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 6346436645261274316816)) (node (node (lf 1319071) (lf 141298653020172) (lf 1319071) (lf 1319071)) (node (lf 128106595147913) (lf 747687700647411724) (lf 128106595147913) (lf 128106595147913)) (node (lf 1024085) (lf 1071972173189333060) (lf 1024085) (lf 1024085)) (lf 8043555121041219354652))) (node (node (node (lf 40134926082057) (lf 9150368779262130241576) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739125925) (lf 747687708901818404) (lf 130303739125925) (lf 130303739125925)) (node (lf 972894631594852500) (lf 127552879132686) (lf 972894631594852500) (lf 972894631594852500)) (lf 3162407)) (node (node (lf 10738606216) (lf 981880383795314734) (lf 10738606216) (lf 10738606216)) (node (lf 12416639157) (lf 115462009790534) (lf 12416639157) (lf 12416639157)) (node (lf 14832803997) (lf 8707773012386257649686) (lf 14832803997) (lf 14832803997)) (lf 3342703)) (node (node (lf 102815008776331) (lf 119855224160346) (lf 102815008776331) (lf 102815008776331)) (node (lf 1614019) (lf 84671522357256) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 93469628776486) (lf 16040960235) (lf 16040960235)) (lf 810727106220032016)) (node (node (lf 810742502202318980) (lf 17249026060) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 120410282221707) (lf 137450362322956) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846110906) (lf 129755660517446) (lf 16846110906) (lf 16846110906)) (lf 9150422815860589019164))) (node (node (node (lf 10403045515) (lf 92367433465896) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904807) (lf 17248321572) (lf 105015105904807) (lf 105015105904807)) (node (lf 999917878962077846) (lf 7305793440084505690132) (lf 999917878962077846) (lf 999917878962077846)) (lf 3473723)) (node (node (lf 117110136283269) (lf 1116992771199991862) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819325083) (lf 137452510781514) (lf 12819325083) (lf 12819325083)) (node (lf 778333) (lf 7305658335394219212826) (lf 778333) (lf 778333)) (lf 3441021)) (node (node (lf 85837127663781805736230924) (lf 747686057956655112) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125907840311429) (lf 945864782526332936) (lf 125907840311429) (lf 125907840311429)) (node (lf 1639378441600868396) (lf 8707746001783609655338) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 8043483061248158040088)) (node (node (lf 1384489) (lf 1157533965415399438) (lf 1384489) (lf 1384489)) (node (lf 130306960629963) (lf 16778936332) (lf 130306960629963) (lf 130306960629963)) (node (lf 2105593) (lf 15570976872) (lf 2105593) (lf 2105593)) (lf 981870488995971100))) (node (node (node (lf 2080514063) (lf 8043699245025388494892) (lf 2080514063) (lf 2080514063)) (node (lf 3288702993) (lf 1071947981584711718) (lf 3288702993) (lf 3288702993)) (node (lf 51133398212635) (lf 6125057705276382412822) (lf 51133398212635) (lf 51133398212635)) (lf 3375433)) (node (node (lf 118209782161559) (lf 9150512912042392404040) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058221) (lf 141304023318636) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 129752707727386) (lf 1892547) (lf 1892547)) (lf 7526956208386795044880)) (node (node (lf 52228882882575) (lf 10805641224) (lf 52228882882575) (lf 52228882882575)) (node (lf 1035945575462789314) (lf 115458250489868) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 131407411798191) (lf 1071972171444502570) (lf 131407411798191) (lf 131407411798191)) (lf 6346391615862070296604)) (node (node (lf 828755251310133384) (lf 1157516373631746068) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131405532684431) (lf 1125982379744346126) (lf 131405532684431) (lf 131405532684431)) (lf 3408145) (lf 8043591150937750011934))))) (node (node (node (node (node (lf 1597579) (lf 8043618172535514284062) (lf 1597579) (lf 1597579)) (node (lf 32438747504683) (lf 17248190484) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998050958) (lf 6125057700878335901710) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 3178773)) (node (node (lf 43433863667727) (lf 9150512896649229615148) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550856885) (lf 141304022745126) (lf 12550856885) (lf 12550856885)) (node (lf 138003542139091) (lf 90170020102166) (lf 138003542139091) (lf 138003542139091)) (lf 3162443)) (node (node (lf 117659959279767) (lf 109959619412040) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228341791) (lf 2105594) (lf 4228341791) (lf 4228341791)) (node (lf 15638241445) (lf 7231871364596804927524) (lf 15638241445) (lf 15638241445)) (lf 7379400270195359711248)) (node (node (lf 122606218043535) (lf 141296773742604) (lf 122606218043535) (lf 122606218043535)) (node (lf 57729796874311) (lf 765694402843820044) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407076245678) (lf 129753781469226) (lf 131407076245678) (lf 131407076245678)) (lf 8043492070646436053020))) (node (node (node (lf 319511) (lf 981871588507598878) (lf 319511) (lf 319511)) (node (lf 1053944579064422538) (lf 1157518573057687578) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6241820741) (lf 945863683417341966) (lf 6241820741) (lf 6241820741)) (lf 3473693)) (node (node (lf 1187857) (lf 7600959373956556062766) (lf 1187857) (lf 1187857)) (node (lf 12819292327) (lf 1157533969039278148) (lf 12819292327) (lf 12819292327)) (node (lf 9224371956382669815962) (lf 8560172038198548529174) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490145)) (node (node (lf 50029859676187) (lf 113258020077646) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564861) (lf 7305577260705321746440) (lf 1564861) (lf 1564861)) (node (lf 66527500509225) (lf 1062964971787092004) (lf 66527500509225) (lf 66527500509225)) (lf 6420241635954756255760)) (node (node (lf 160531650773029) (lf 111061479538700) (lf 160531650773029) (lf 160531650773029)) (node (lf 972888033719779464) (lf 11006148620) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8120868917) (lf 16778821700) (lf 8120868917) (lf 8120868917)) (lf 7527055294175667142684))) (node (node (node (lf 110511187370117) (lf 7822320299542938452008) (lf 110511187370117) (lf 110511187370117)) (node (lf 129754989961386) (lf 1157532867380150308) (lf 129754989961386) (lf 129754989961386)) (node (lf 119311441748167) (lf 6272568606372032331796) (lf 119311441748167) (lf 119311441748167)) (lf 3506473)) (node (node (lf 1243022086335823893) (lf 1116988373556199470) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12416622745) (lf 1157555959406379078) (lf 12416622745) (lf 12416622745)) (node (lf 6376087583) (lf 1071972170102325270) (lf 6376087583) (lf 6376087583)) (lf 3539313)) (node (node (lf 981871590655615114) (lf 93469293944874) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1459212463857270853) (lf 7453232278088559411208) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16040943819) (lf 111061815083046) (lf 16040943819) (lf 16040943819)) (lf 7600977371862391160848)) (node (node (lf 1368103) (lf 725164211931660302) (lf 1368103) (lf 1368103)) (node (lf 8634058123378647646346) (lf 115462009045004) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8389500989) (lf 1062964974337228874) (lf 8389500989) (lf 8389500989)) (lf 7600977378459460927516))) (node (node (node (lf 13624500363) (lf 783720900679024684) (lf 13624500363) (lf 13624500363)) (node (lf 105015105872015) (lf 882796797234806822) (lf 105015105872015) (lf 105015105872015)) (node (lf 8120901657) (lf 8781541973183208931348) (lf 8120901657) (lf 8120901657)) (lf 3440961)) (node (node (lf 954862087519248516) (lf 918836586887086138) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 138001260044443) (lf 141303217799278) (lf 138001260044443) (lf 138001260044443)) (node (lf 1826977) (lf 93468823470106) (lf 1826977) (lf 1826977)) (lf 3383707)) (node (node (lf 8117414157133615939732) (lf 1157532865501102088) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8412670172895966150788) (lf 945866981549621256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307833233612) (lf 945864784808034346) (lf 130307833233612) (lf 130307833233612)) (lf 7527046284777389129752)) (node (node (lf 89464347826477860678582280) (lf 1157552657113350158) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 129757137707204) (lf 945837295137882126) (lf 129757137707204) (lf 129757137707204)) (node (lf 3350935) (lf 129757942218856) (lf 3350935) (lf 3350935)) (lf 8043537107742221467678)))) (node (node (node (node (lf 13221568645) (lf 837756400565698590) (lf 13221568645) (lf 13221568645)) (node (lf 163831125229611) (lf 1157518572789252118) (lf 163831125229611) (lf 163831125229611)) (node (lf 5436465169) (lf 7453232281387094294542) (lf 5436465169) (lf 5436465169)) (lf 3326229)) (node (node (lf 96217938927759) (lf 981879284283686956) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 1157533967294447658) (lf 1482805) (lf 1482805)) (node (lf 138003676356819) (lf 8707610882799672016918) (lf 138003676356819) (lf 138003676356819)) (lf 3293515)) (node (node (lf 84628054252200188107210772) (lf 927853681746493516) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341879) (lf 891787497707765768) (lf 8523341879) (lf 8523341879)) (node (lf 1062977070777794724) (lf 91270471270436) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 6198817656675055681552)) (node (node (lf 8191210140627843104910) (lf 88521021014028) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485877768) (lf 115458787426316) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129856946225) (lf 16778608682) (lf 62129856946225) (lf 62129856946225)) (lf 711654511487467548))) (node (node (node (lf 1677860873) (lf 1116979577463177246) (lf 1677860873) (lf 1677860873)) (node (lf 59926403964965) (lf 1157536165243994138) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311307530389) (lf 111060204470286) (lf 119311307530389) (lf 119311307530389)) (lf 3490079)) (node (node (lf 44531361882121) (lf 7822347324439237607470) (lf 44531361882121) (lf 44531361882121)) (node (lf 855785096552431766) (lf 1062957275004371012) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6241820701) (lf 1126007669049032726) (lf 6241820701) (lf 6241820701)) (lf 3178861)) (node (node (lf 1270064576834273307) (lf 116556554960980) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1548473) (lf 7231799291609604079624) (lf 1548473) (lf 1548473)) (node (lf 128108474212521) (lf 130852890460196) (lf 128108474212521) (lf 128108474212521)) (lf 774698308261478416)) (node (node (lf 95119098552453) (lf 127554154201100) (lf 95119098552453) (lf 95119098552453)) (node (lf 50033081294923) (lf 1071947978161569804) (lf 50033081294923) (lf 50033081294923)) (node (lf 140754200363224) (lf 111063962566726) (lf 140754200363224) (lf 140754200363224)) (lf 783712105525526556))) (node (node (node (lf 110512261177481) (lf 927833889731887144) (lf 110512261177481) (lf 110512261177481)) (node (lf 25841409253391) (lf 1157536165915082788) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609976631447) (lf 6125057704176870785044) (lf 122609976631447) (lf 122609976631447)) (lf 3244331)) (node (node (lf 99516339658901) (lf 918833287546896436) (lf 99516339658901) (lf 99516339658901)) (node (lf 1531963) (lf 141304023007302) (lf 1531963) (lf 1531963)) (node (lf 8523603999) (lf 1126027460258627606) (lf 8523603999) (lf 8523603999)) (lf 3449251)) (node (node (lf 1286173) (lf 141296371073032) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 945849389363314696) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772246187) (lf 1126027461332369446) (lf 15772246187) (lf 15772246187)) (lf 79173293932560)) (node (node (lf 127005338443943) (lf 747686058359308302) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928551710789) (lf 137452241600524) (lf 59928551710789) (lf 59928551710789)) (node (lf 1720445434923302974) (lf 8707908148962381332554) (lf 1720445434923302974) (lf 1720445434923302974)) (lf 9150503880653881835548))) (node (node (node (lf 42334217707533) (lf 810742498443296812) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664260774) (lf 909818394999078950) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14564384921) (lf 1062964970713350164) (lf 14564384921) (lf 14564384921)) (lf 3547567)) (node (node (lf 47830836387863) (lf 981886981804605498) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107765) (lf 1157555961688080488) (lf 8389107765) (lf 8389107765)) (node (lf 2105561) (lf 108861986488346) (lf 2105561) (lf 2105561)) (lf 117660831432790)) (node (node (lf 17044242358287) (lf 1157536164036034568) (lf 17044242358287) (lf 17044242358287)) (node (lf 118211393167559) (lf 1071972169162801160) (lf 118211393167559) (lf 118211393167559)) (node (lf 130307430383788) (lf 1126008769902854186) (lf 130307430383788) (lf 130307430383788)) (lf 8043618169236979400728)) (node (node (lf 128104447402149) (lf 1157555955648282638) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028197556239) (lf 7231799294908138962958) (lf 61028197556239) (lf 61028197556239)) (lf 3514795) (lf 8043555122140730982430)))) (node (node (node (node (lf 882795696851320965) (lf 8043699237328807100446) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 129204227498123) (lf 1044923634303172630) (lf 129204227498123) (lf 129204227498123)) (node (lf 7583965257) (lf 7231889366900686536718) (lf 7583965257) (lf 7583965257)) (lf 3473689)) (node (node (lf 113810124955787) (lf 94566456623148) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416622741) (lf 1157552658992398378) (lf 12416622741) (lf 12416622741)) (node (lf 120410684874907) (lf 7305676347593705472022) (lf 120410684874907) (lf 120410684874907)) (lf 3490125)) (node (node (lf 119307280507017) (lf 981896876469731404) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819325111) (lf 5534662808028219293704) (lf 12819325111) (lf 12819325111)) (node (lf 16040911047) (lf 945849391242362916) (lf 16040911047) (lf 16040911047)) (lf 7526983229984559317008)) (node (node (lf 270365) (lf 91270269943820) (lf 270365) (lf 270365)) (node (lf 110514274869385) (lf 10066509836) (lf 110514274869385) (lf 110514274869385)) (node (lf 1024121) (lf 945866985576153156) (lf 1024121) (lf 1024121)) (lf 6862963500321660567580))) (node (node (node (lf 22541666230281) (lf 774711502401011752) (lf 22541666230281) (lf 22541666230281)) (node (lf 59927477723149) (lf 17248239642) (lf 59927477723149) (lf 59927477723149)) (node (lf 990910679573217476) (lf 1071972169565454350) (lf 990910679573217476) (lf 990910679573217476)) (lf 3260709)) (node (node (lf 82209907429036952849055752) (lf 927837189072076846) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825541145) (lf 17248583748) (lf 3825541145) (lf 3825541145)) (node (lf 14832853197) (lf 8781541974282720559126) (lf 14832853197) (lf 14832853197)) (lf 3211631)) (node (node (lf 120407194837147) (lf 117656200904790) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105529) (lf 8707538817509052563464) (lf 2105529) (lf 2105529)) (node (lf 1049465172316979368) (lf 945849391376580646) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 7600842263873569800208)) (node (node (lf 125905424130181) (lf 1318924) (lf 125905424130181) (lf 125905424130181)) (node (lf 181425459019851) (lf 1044928579017981964) (lf 181425459019851) (lf 181425459019851)) (node (lf 138004481663163) (lf 14094483526) (lf 138004481663163) (lf 138004481663163)) (lf 7527109337371195686940))) (node (node (node (lf 900812294115631236) (lf 92367299149864) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 34637770711055) (lf 1071946882073083940) (lf 34637770711055) (lf 34637770711055)) (node (lf 8191327264458147414166) (lf 7305676346494193844244) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3506477)) (node (node (lf 99516339626117) (lf 98964503134260) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685107355) (lf 1157555959674814538) (lf 12685107355) (lf 12685107355)) (node (lf 14967038159) (lf 16778444822) (lf 14967038159) (lf 14967038159)) (lf 3219847)) (node (node (lf 51131384569877) (lf 725164211529007112) (lf 51131384569877) (lf 51131384569877)) (node (lf 117111478853765) (lf 8707745983091911983112) (lf 117111478853765) (lf 117111478853765)) (node (lf 68727060930605) (lf 16778575910) (lf 68727060930605) (lf 68727060930605)) (lf 7379400274593406222360)) (node (node (lf 126455515512999) (lf 882794047180668942) (lf 126455515512999) (lf 126455515512999)) (node (lf 100344827939109294114897932) (lf 129756465823756) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1056893) (lf 16778870858) (lf 1056893) (lf 1056893)) (lf 8043735265026314502172))) (node (node (node (lf 1207006484530069517) (lf 900814490990870572) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3288719405) (lf 1157552658723962918) (lf 3288719405) (lf 3288719405)) (node (lf 16711885001) (lf 945840594209685526) (lf 16711885001) (lf 16711885001)) (lf 3293509)) (node (node (lf 5838725143) (lf 9150503904843137646664) (lf 5838725143) (lf 5838725143)) (node (lf 12685107381) (lf 1157555961956515948) (lf 12685107381) (lf 12685107381)) (node (lf 1925349) (lf 1071972170370760730) (lf 1925349) (lf 1925349)) (lf 6198790635077291409424)) (node (node (lf 52228882915343) (lf 1062938031873163272) (lf 52228882915343) (lf 52228882915343)) (node (lf 8486466157489772093634) (lf 129751499767816) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129856700463) (lf 111062083518506) (lf 62129856700463) (lf 62129856700463)) (lf 83571206127640)) (node (node (lf 101716168319113) (lf 141304022548494) (lf 101716168319113) (lf 101716168319113)) (node (lf 122609439694991) (lf 8707538820807587446798) (lf 122609439694991) (lf 122609439694991)) (lf 3244301) (lf 8043564129339985739806)))) (node (node (node (node (lf 581641) (lf 927828393113272350) (lf 581641) (lf 581641)) (node (lf 837765199746654346) (lf 137449759227926) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 117661972979906) (lf 8560054940210190172174) (lf 117661972979906) (lf 117661972979906)) (lf 3277083)) (node (node (lf 927828394321764490) (lf 7600878309163263246382) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 846777897163456660) (lf 17248370730) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8191345281055680184474) (lf 8707628897198181531670) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3318163)) (node (node (lf 7969822190145161576584) (lf 1117004866096398412) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819292319) (lf 7231763262812585050120) (lf 12819292319) (lf 12819292319)) (node (lf 1908841) (lf 8560181053094384680996) (lf 1908841) (lf 1908841)) (lf 6420223621556246741008)) (node (node (lf 1319069) (lf 107762944606220) (lf 1319069) (lf 1319069)) (node (lf 119310502109321) (lf 765702099425329164) (lf 119310502109321) (lf 119310502109321)) (node (lf 1024053) (lf 14094467140) (lf 1024053) (lf 1024053)) (lf 774704905331245084))) (node (node (node (lf 84122371432581) (lf 783718702461075496) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304812884133) (lf 1157516374705487908) (lf 130304812884133) (lf 130304812884133)) (node (lf 990909030104334484) (lf 1126027459721756686) (lf 990909030104334484) (lf 990909030104334484)) (lf 3211559)) (node (node (lf 1220629) (lf 981880384734838830) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 141301338652742) (lf 12416639145) (lf 12416639145)) (node (lf 14832738461) (lf 8781559988681230073878) (lf 14832738461) (lf 14832738461)) (lf 3441009)) (node (node (lf 120407194820747) (lf 136347764326512) (lf 120407194820747) (lf 120407194820747)) (node (lf 1630403) (lf 6125057697579801018376) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 7305793449980110340134) (lf 16846266603) (lf 16846266603)) (lf 7600896307069098344464)) (node (node (lf 1026919682631073957) (lf 725160913396727822) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 120410416439435) (lf 115461874810892) (lf 120410416439435) (lf 120410416439435)) (node (lf 138004414546106) (lf 1126029662503141446) (lf 138004414546106) (lf 138004414546106)) (lf 837755300919853084))) (node (node (node (lf 11476787339) (lf 6862972516317008347180) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 137449960644644) (lf 96218744414351) (lf 96218744414351)) (node (lf 999917328870719638) (lf 7453376399873705295892) (lf 999917328870719638) (lf 999917328870719638)) (lf 3506491)) (node (node (lf 810733705035423876) (lf 1116992771602710582) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16845889723) (lf 141304023040074) (lf 16845889723) (lf 16845889723)) (node (lf 106390194915959185433296928) (lf 8707610884998695272474) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473789)) (node (node (lf 121508719730843) (lf 1157516372826439688) (lf 121508719730843) (lf 121508719730843)) (node (lf 8412670172896167502018) (lf 8707754990291166740488) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1639371844329504812) (lf 8781532978078582079530) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 6862900447727854010392)) (node (node (lf 22542605918217) (lf 909815644944941070) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970472097464516) (lf 15570108428) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 3187075) (lf 137454524448872) (lf 3187075) (lf 3187075)) (lf 981870489130188828))) (node (node (node (lf 3154255887) (lf 918828889500385324) (lf 3154255887) (lf 3154255887)) (node (lf 7583703085) (lf 1157555957258895398) (lf 7583703085) (lf 7583703085)) (node (lf 52232909840411) (lf 7231862349700968775702) (lf 52232909840411) (lf 52232909840411)) (lf 3424585)) (node (node (lf 118209782210711) (lf 927851482857455688) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 15973228654) (lf 12685058205) (lf 12685058205)) (node (lf 1925315) (lf 1126029659550351386) (lf 1925315) (lf 1925315)) (lf 5829873768000938803216)) (node (node (lf 86440483642843358226989070) (lf 17248092168) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1035945575865442498) (lf 891794094777597964) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131407143362735) (lf 14094254122) (lf 131407143362735) (lf 131407143362735)) (lf 6715326497336932417564)) (node (node (lf 1044936279962468516) (lf 765700457271476244) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 131406606491791) (lf 6125012664882062114830) (lf 131406606491791) (lf 131406606491791)) (lf 3440913) (lf 6863008537417445982238))))) (node (node (node (node (node (lf 13020250244) (lf 837756399626174494) (lf 13020250244) (lf 13020250244)) (node (lf 1342104577880981547) (lf 141304022597652) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1071978770998018190) (lf 945846091231035406) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 3227925)) (node (node (lf 87420906365067) (lf 927836089560449068) (lf 87420906365067) (lf 87420906365067)) (node (lf 1491124) (lf 882798996258062378) (lf 1491124) (lf 1491124)) (node (lf 121510733439131) (lf 1125990076862726166) (lf 121510733439131) (lf 121510733439131)) (lf 3195211)) (node (node (lf 1253401) (lf 109959619510344) (lf 1253401) (lf 1253401)) (node (lf 8523341883) (lf 675614712372756488) (lf 8523341883) (lf 8523341883)) (node (lf 15906676933) (lf 7305658340891777351716) (lf 15906676933) (lf 15906676933)) (lf 7600761199080276983824)) (node (node (lf 7010483411371519295630) (lf 88520618311692) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 57729259986953) (lf 882787994900283404) (lf 57729259986953) (lf 57729259986953)) (node (lf 1076488969238724782) (lf 1126029660624093226) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 711654510547943452))) (node (node (node (lf 581655) (lf 981871588641816606) (lf 581655) (lf 581655)) (node (lf 1417261) (lf 891801247240732698) (lf 1417261) (lf 1417261)) (node (lf 5704818709) (lf 107761669537806) (lf 5704818709) (lf 5704818709)) (lf 3490077)) (node (node (lf 9346855575561) (lf 918829989012013102) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819292311) (lf 909834887673495620) (lf 12819292311) (lf 12819292311)) (node (lf 8389369947) (lf 8707745990788493377558) (lf 8389369947) (lf 8389369947)) (lf 3514795)) (node (node (lf 50031738724379) (lf 113258154295374) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564857) (lf 6051207670890045292552) (lf 1564857) (lf 1564857)) (node (lf 1621357445551554600) (lf 1071972171041849380) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 7379472327789397770256)) (node (node (lf 160532187643941) (lf 141300800765964) (lf 160532187643941) (lf 160532187643941)) (node (lf 1044953874296258696) (lf 765703198936973324) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8121032793) (lf 945866985710370886) (lf 8121032793) (lf 8121032793)) (lf 7600842270470639566876))) (node (node (node (lf 110512261111941) (lf 900812292907139112) (lf 110512261111941) (lf 110512261111941)) (node (lf 129754989961380) (lf 891802896977936420) (lf 129754989961380) (lf 129754989961380)) (node (lf 119311441748119) (lf 8559964871516177481748) (lf 119311441748119) (lf 119311441748119)) (lf 3522857)) (node (node (lf 1243039678521868309) (lf 95665968349230) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16711622837) (lf 13288874054) (lf 16711622837) (lf 16711622837)) (node (lf 8523604055) (lf 14094090262) (lf 8523604055) (lf 8523604055)) (lf 3252619)) (node (node (lf 981886983952629915) (lf 141302814277665) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 178125984563269) (lf 8707610875103090622472) (lf 178125984563269) (lf 178125984563269)) (node (lf 16040943787) (lf 1071972171176067110) (lf 16040943787) (lf 16040943787)) (lf 918813497142902800)) (node (node (lf 3154452519) (lf 1157509776159227918) (lf 3154452519) (lf 3154452519)) (node (lf 8634058124478159274122) (lf 1062958370958917644) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389369917) (lf 1071972173591986250) (lf 8389369917) (lf 8389369917)) (lf 7822338307344378200092))) (node (node (node (lf 909820593553129611) (lf 783720901484331052) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 131403384938639) (lf 1157532867514368038) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564384981) (lf 108861583835156) (lf 14564384981) (lf 14564384981)) (lf 3473729)) (node (node (lf 1237015) (lf 981886980865081402) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 2105554) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810649) (lf 107762474844186) (lf 1810649) (lf 1810649)) (lf 3473791)) (node (node (lf 990895282853224602) (lf 891801246032773128) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1630279) (lf 111059801817096) (lf 1630279) (lf 1630279)) (node (lf 130307833233580) (lf 8560181056392919564330) (lf 130307833233580) (lf 130307833233580)) (lf 774702706307989528)) (node (node (lf 89464347826477860678565896) (lf 1062938032275816462) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1695823) (lf 6051207674188580175886) (lf 1695823) (lf 1695823)) (node (lf 3416479) (lf 16779149420) (lf 3416479) (lf 3416479)) (lf 6420241643651337650206)))) (node (node (node (node (lf 11074183301) (lf 7600959365160463040542) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 891801246972297238) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436448841) (lf 945847190742679566) (lf 5436448841) (lf 5436448841)) (lf 3375385)) (node (node (lf 113810124972175) (lf 981879285088993324) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094074917) (lf 909820594022334506) (lf 4094074917) (lf 4094074917)) (node (lf 122610245066907) (lf 91269531746326) (lf 122610245066907) (lf 122610245066907)) (lf 3342667)) (node (node (lf 84628054252200188107210760) (lf 954875278705459276) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228243487) (lf 115457847820296) (lf 4228243487) (lf 4228243487)) (node (lf 16040927463) (lf 1125991177313894436) (lf 16040927463) (lf 16040927463)) (lf 6346391609265000529936)) (node (node (lf 8191210140627843072142) (lf 141297579147276) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485861384) (lf 1044917583901540364) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 111225898279995991998988336) (lf 7453376426261984362564) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 6862945485923151052828))) (node (node (node (lf 4899086345) (lf 86869875327006) (lf 4899086345) (lf 4899086345)) (node (lf 59926403964941) (lf 1157552657918656538) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510330785989) (lf 1126010967047094286) (lf 121510330785989) (lf 121510330785989)) (lf 3178789)) (node (node (lf 82208726765350394861289480) (lf 8043708253324154880046) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825655833) (lf 1157554859760517188) (lf 3825655833) (lf 3825655833)) (node (lf 8389369933) (lf 7453376400973216923670) (lf 8389369933) (lf 8389369933)) (lf 3244397)) (node (node (lf 1270064576834289691) (lf 116556689178708) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1548449) (lf 7305586267904576503816) (lf 1548449) (lf 1548449)) (node (lf 136904835670185) (lf 16778559524) (lf 136904835670185) (lf 136904835670185)) (lf 774698309201002512)) (node (node (lf 125905692598437) (lf 141302814277644) (lf 125905692598437) (lf 125905692598437)) (node (lf 1486237360290627659) (lf 11140382732) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 140754200232120) (lf 1044950575559278662) (lf 140754200232120) (lf 140754200232120)) (lf 6862999529118679597084))) (node (node (node (lf 110512261243017) (lf 9150512894450206359592) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026049810471) (lf 1044925284308811812) (lf 61026049810471) (lf 61026049810471)) (node (lf 118211661586583) (lf 7305658332095684329492) (lf 118211661586583) (lf 118211661586583)) (lf 3309867)) (node (node (lf 99516071190661) (lf 918833288352202804) (lf 99516071190661) (lf 99516071190661)) (node (lf 1414164371881812010) (lf 115462278225994) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 14967070935) (lf 8781713111068560949270) (lf 14967070935) (lf 14967070935)) (lf 3473785)) (node (node (lf 15944730714125) (lf 725157614459142152) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840344261) (lf 8560054936911655288840) (lf 125907840344261) (lf 125907840344261)) (node (lf 9224444023324234301610) (lf 129753513033766) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 5829873772398985314328)) (node (node (lf 127005875314855) (lf 1157516373229092878) (lf 127005875314855) (lf 127005875314855)) (node (lf 42336231399437) (lf 115462277513228) (lf 42336231399437) (lf 42336231399437)) (node (lf 14093889002892771967038) (lf 127556905664586) (lf 14093889002892771967038) (lf 14093889002892771967038)) (lf 918820094212669468))) (node (node (node (lf 42334217805837) (lf 819749697698054188) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071952929991475342) (lf 1157536166049300518) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14564368585) (lf 1071972169968107540) (lf 14564368585) (lf 14564368585)) (lf 3178821)) (node (node (lf 3691192343) (lf 102263038017594) (lf 3691192343) (lf 3691192343)) (node (lf 4094009373) (lf 17248878696) (lf 4094009373) (lf 4094009373)) (node (lf 1777825) (lf 111061009776666) (lf 1777825) (lf 1777825)) (lf 13087260784)) (node (node (lf 34636696870935) (lf 141301338144776) (lf 34636696870935) (lf 34636696870935)) (node (lf 127007486189767) (lf 14093975560) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 945866983831322666) (lf 1957999) (lf 1957999)) (lf 900803496679899160)) (node (node (lf 101716168335497) (lf 10805690382) (lf 101716168335497) (lf 101716168335497)) (node (lf 61028197523471) (lf 7305586271203111387150) (lf 61028197523471) (lf 61028197523471)) (lf 3547567) (lf 7379481342685233922078)))) (node (node (node (node (lf 122889) (lf 918821192918990878) (lf 122889) (lf 122889)) (node (lf 102816082649227) (lf 1157552657650221078) (lf 102816082649227) (lf 102816082649227)) (node (lf 5436416017) (lf 7305676343195658960910) (lf 5436416017) (lf 5436416017)) (lf 3490073)) (node (node (lf 113811198697611) (lf 1116987273910353964) (lf 113811198697611) (lf 113811198697611)) (node (lf 12685058213) (lf 1157554858015686698) (lf 12685058213) (lf 12685058213)) (node (lf 138003407855771) (lf 7453250300183650320406) (lf 138003407855771) (lf 138003407855771)) (lf 3473749)) (node (node (lf 119307280490633) (lf 981896877275037772) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819325103) (lf 6051171642093026263048) (lf 12819325103) (lf 12819325103)) (node (lf 16040911015) (lf 93469494558756) (lf 16040911015) (lf 16040911015)) (lf 8043492064049366286352)) (node (node (lf 270361) (lf 141298384551948) (lf 270361) (lf 270361)) (node (lf 128107668906183) (lf 115459055894540) (lf 128107668906183) (lf 128107668906183)) (node (lf 991317) (lf 1044950575425060932) (lf 991317) (lf 991317)) (lf 7379472334386467536924))) (node (node (node (lf 40133852274697) (lf 774711503206318120) (lf 40133852274697) (lf 40133852274697)) (node (lf 90671650296583557193433100) (lf 137449759260698) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8117540287063797563540) (lf 14094024718) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3309861)) (node (node (lf 10738606222) (lf 954858786031042606) (lf 10738606222) (lf 10738606222)) (node (lf 8120639529) (lf 141304022990916) (lf 8120639529) (lf 8120639529)) (node (lf 14832853149) (lf 108861718052886) (lf 14832853149) (lf 14832853149)) (lf 3285391)) (node (node (lf 102814874558603) (lf 119855089844314) (lf 102814874558603) (lf 102814874558603)) (node (lf 2105505) (lf 8781325793804024987656) (lf 2105505) (lf 2105505)) (node (lf 1117020816129196200) (lf 8707628905994274553894) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 783705507516235792)) (node (node (lf 99517413499013) (lf 2105356) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416455883) (lf 1071950177184858124) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846242010) (lf 127556637229126) (lf 16846242010) (lf 16846242010)) (lf 8043618171436002656284))) (node (node (node (lf 900812294652502148) (lf 92367433367592) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61026049777679) (lf 1157555957124677668) (lf 61026049777679) (lf 61026049777679)) (node (lf 999917878962176150) (lf 945849390168621076) (lf 999917878962176150) (lf 999917878962176150)) (lf 3457327)) (node (node (lf 117108525670533) (lf 98964503232564) (lf 117108525670533) (lf 117108525670533)) (node (lf 16845873339) (lf 13557309514) (lf 16845873339) (lf 16845873339)) (node (lf 14967038111) (lf 945846092036341786) (lf 14967038111) (lf 14967038111)) (lf 3391869)) (node (node (lf 85837127663781805736280084) (lf 738678858701897736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125907571875973) (lf 107761266884616) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129722466349) (lf 945863685296390186) (lf 62129722466349) (lf 62129722466349)) (lf 7526974227183351070744)) (node (node (lf 126456052383911) (lf 1157532865903755278) (lf 126456052383911) (lf 126456052383911)) (node (lf 121509793849541) (lf 130855977467916) (lf 121509793849541) (lf 121509793849541)) (node (lf 1056889) (lf 1062977069502005352) (lf 1056889) (lf 1056889)) (lf 981870488190664732))) (node (node (node (lf 1207006484530167821) (lf 7600977387255553949740) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3288719377) (lf 1062940782329954342) (lf 3288719377) (lf 3288719377)) (node (lf 14564270233) (lf 8707556839604143472662) (lf 14564270233) (lf 14564270233)) (lf 3342661)) (node (node (lf 100615985504407) (lf 918844283468480584) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107373) (lf 17248911468) (lf 12685107373) (lf 12685107373)) (node (lf 1876163) (lf 14094123034) (lf 1876163) (lf 1876163)) (lf 6346364587667236257808)) (node (node (lf 52231030431771) (lf 1157554855733985288) (lf 52231030431771) (lf 52231030431771)) (node (lf 963883583378350274) (lf 16778330120) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 69826438094895) (lf 1044950573680230442) (lf 69826438094895) (lf 69826438094895)) (lf 83571340345368)) (node (node (lf 128105521160357) (lf 1157507577538592788) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405532717199) (lf 8781325797102559870990) (lf 131405532717199) (lf 131405532717199)) (lf 3293453) (lf 783713204097630238)))) (node (node (node (node (lf 188431) (lf 954849990877544478) (lf 188431) (lf 188431)) (node (lf 1053944579064430763) (lf 738678859909857306) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 119860996235458) (lf 8707628892800135020558) (lf 119860996235458) (lf 119860996235458)) (lf 3293467)) (node (node (lf 927837190414786698) (lf 7600896323561772761134) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1499191) (lf 137450363297834) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 93468555034646) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408225)) (node (node (lf 7969822190145161560200) (lf 1117004866230616140) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819226783) (lf 7305550239107557474312) (lf 12819226783) (lf 12819226783)) (node (lf 66528037642313) (lf 8707755005684329529380) (lf 66528037642313) (lf 66528037642313)) (lf 7527028265980833103888)) (node (node (lf 1319065) (lf 141300398063628) (lf 1319065) (lf 1319065)) (node (lf 128106595131529) (lf 891802890870751244) (lf 128106595131529) (lf 128106595131529)) (node (lf 696373) (lf 137453047939140) (lf 696373) (lf 696373)) (lf 774704906136551452))) (node (node (node (lf 92918464454789) (lf 783718702595293224) (lf 92918464454789) (lf 92918464454789)) (node (lf 103365704237220) (lf 765702107411333156) (lf 103365704237220) (lf 103365704237220)) (node (lf 990910679573102740) (lf 129751902421006) (lf 990910679573102740) (lf 990910679573102740)) (lf 3227943)) (node (node (lf 29139004497941) (lf 1116988373153480750) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639129) (lf 1044943976006484038) (lf 12416639129) (lf 12416639129)) (node (lf 6376087639) (lf 111060741341206) (lf 6376087639) (lf 6376087639)) (lf 3457393)) (node (node (lf 120409073901723) (lf 136347898544240) (lf 120409073901723) (lf 120409073901723)) (node (lf 1663171) (lf 7453223270889304653832) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 107763280150566) (lf 15906726091) (lf 15906726091)) (lf 8043618164838932889616)) (node (node (lf 1026915284316102788) (lf 1157506477624295438) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8634058124478226456770) (lf 1062957271447273484) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 138004414546106) (lf 130855172161606) (lf 138004414546106) (lf 138004414546106)) (lf 837755301054070812))) (node (node (node (lf 13624270987) (lf 7527055302971760164908) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 141304022728740) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120901719) (lf 945864783331639316) (lf 8120901719) (lf 8120901719)) (lf 3350935)) (node (node (lf 954848893111279748) (lf 100064014860342) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12550758555) (lf 141302815146088) (lf 12550758555) (lf 12550758555)) (node (lf 1827037) (lf 91269800181786) (lf 1827037) (lf 1827037)) (lf 3506557)) (node (node (lf 121508719730837) (lf 765700456466169864) (lf 121508719730837) (lf 121508719730837)) (node (lf 7822338331541218279556) (lf 8781541966586139164680) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1639378441399271468) (lf 107763548586026) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 7526983234382605828120)) (node (node (lf 57727112241189) (lf 1157536164438687758) (lf 57727112241189) (lf 57727112241189)) (node (lf 120960038027460) (lf 15838576652) (lf 120960038027460) (lf 120960038027460)) (node (lf 3219847) (lf 15839412332) (lf 3219847) (lf 3219847)) (lf 85770229383196))) (node (node (node (lf 25840603766799) (lf 9150503889449974857772) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288670225) (lf 11141390374) (lf 3288670225) (lf 3288670225)) (node (lf 12765570287955624935450) (lf 945846091767906326) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3457353)) (node (node (lf 100066162573463) (lf 954873079682203720) (lf 100066162573463) (lf 100066162573463)) (node (lf 851282596235411612) (lf 17248927854) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 128658297356482) (lf 130852219371546) (lf 128658297356482) (lf 128658297356482)) (lf 6198808649475800924176)) (node (node (lf 86441664369572614550798358) (lf 137449759113224) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1646665) (lf 115458653192204) (lf 1646665) (lf 1646665)) (node (lf 131407344877774) (lf 8707908131370195288106) (lf 131407344877774) (lf 131407344877774)) (lf 6862900449926877265948)) (node (node (lf 1044936279962468488) (lf 1157518572655034388) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1071978770998051014) (lf 7305604285601620901902) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3457297) (lf 7527091324072197799966))))))
set_option maxRecDepth 524288 in
private def p26194 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2164773c0071dcb004c771c00d04013b8619a81fd03fe3b7e00580069dbb01e415781970ba217f433280b306461d24184808d11853b6e0fc81be9db315d457a4ed782ce3b5603180069da7056c27684e9017a10fa768c2830832164a767c34b1d9b19dc765c62f03513b2631b86758d3a19d2763c047000d23762ed88dd0b2a237a54bc1271471294e54b89b10456294a2c2c4e90a12004c2b3856d0a7e0f7a2c1c58509f2160a762c2df05153b0e0078ec180c2001a75fc2e305153af656683e916053aee02d814a9d7314ec2b24eb78a8616e275ac2e302853ace28a8ea09d63060c0a24eaf8b6e125c2ef4ead889e3a82755c05b000d3aa614881a89d4f15042b24139896e04e40b34ea5863204ec0c64e9f895212fc74f4ea38bae117c25f84dc9d430cf41be4e9f9cea056a73cc4e31cf13a7619584e303193a6e09b80069d330b141434e9783560a722d9c5db0b653a560ce82f9062a0ce2749c19d02cd3a4616282bf050d3a3e28581c09d1b0d341d24e8b8af613fa4cfc99d133e0ce2744c34d09720f7a743c31b0515203e2c485788fdf203c04180810fdd203e407807f11493a160fd82010a260762741c33b06c53a0618e8319051539fe0d582009cfb189c16885ed0cb939ee19e80069cf3100420385450b0139de2f786a89ceb137431186d90d3d39ce16182bd050d1a962f686a509b939c60ce84bb02cd1a5617882388cab0d3421f4239895e156411c83d50caa1a9c34a46e38dca1b8a30dc6c70c3529165228a43067139be28183629cdb146427f4e6b85ba39a6152828a8b6714bc2d94e6785f606ac4c8c99313220ce2732c2fb035608fa731c2f70511297652e8a5f067139860cf8e4b09da0ce272fc54b09fd397628984fe9cb7140427f4e5985f60ce272bc5090a160f7208cc19f023139561a683a893f714f427f49f993f227ec19c4e5394c2298c19c4df581ba39446fa4e498a863922728c4731c95393e14d80dc93ff27f44ff83389c270ec4709820a9c9b067c23b811c9c97067c08e418783360c640c34e498a2a13fa723c2bb0559391619f854d078d390e2a58e428cb31b9432c4e3f868238fa721c2e1044939062a184fe86eb0cf41ba46678bb2164419186bf0d82199a2adc5d50bb2156a71fc433083d38f632486ad8da61ab271dce13076538e64948573124938de2748007001a0f9271ac3310026091a719c337016d38c657b822f136d194610685e58bca19422efc5df005238c428a8ac89c6300a42ef85430b720b8416685b708f20714195857f0b020f9c124826b07ee0fec55c8a8d1c5f0ed4716ce13041938ae27184930802113c0824e298a1e14c2713c37f07020e1c55a897d001a0d82344c00f000d19361a08381070e2ad44be8639801a001a2f1c6c70d11177e2ef85e30b6d178632681a50bc218ca317c5e50c71178e2f18ae68bbb177431781a89c4b06a430cc8390c9104b60a7812d01961864302c6d30c09388e0a7812c9c43036c0034e1f80da26c270ec5db127e168c4a04e1b8476159a70cc3930a61385e12782088bc7177c24985b905c2178a708caff07d22b22704c14f019537d600780e49be713b4274800f002610fa460c0070426070a41cc6d30c5d19be36985f28bc72bfc33784f3059a11e441c8565059a2a7423c83c91bea193c2f1868d07662b62433c595124920e60e2832b04da219c28888391539219e5648a9d1bea2b6432783e91077382c1da48319182219a337c32b038a09b4166834108f2176c27484ff15fe20ec41885050a060f747048df31c22385c54b8a4106fe0f3429b83b303b61a142ee862f0cde069c2cf834a9be70cc41208a9115a637cc5264e179c222a5c1e683b31c2b1a1c1a34e119bea3844709c64f1c171a743464e09866209045448aaf148a37ce1278e0a906320ec0e2832b04da11e44188e09107237ca708c3b3079a2bda704c50b107213a41ee85db15222a5c54a8a890b120f3445fc91b107b165448c483190760714195826d0bb613a4418850b07ba20e45488a97152a2a242c483cd1236246442485a30366233241cc24f117d20c60e2832b04da0cd4198824103fa38241278df5107220f441f88310c9e15c42aa85e315a61a341da4e09866a07140fe833104822a5c5208a950b1220d452dc233133520ee0e2832b04da141c28485011076296c0ef8aee90772ad419a81c503fa20ec54e8aef049e37d441c883d0c92147c2d085dd0cde0d2241dc5db10b2214c2b9883a8bbf14f42a4854b1c1216ec57b85df1539383e1d9834b0d0f1a1431ec6d30cdd177e56c81c5065609b457f84e909c6127423c828b049e1a1c2ef86b50c7a13f427c84f5038a176c19a832b053e072401481db0a660ab470782090c9e178c34683b3076a0f441f389a3089e0df2707c4fd09f208bc4d1844f06fa0f9c2bc8e0d8b122bba343c64b0d0e08241d988c18aae15644604e0b845a217c433c8670aa62192704c5b51c1122fe2ed8af715de162445f859511813826012802915ce2b246fe8a1a9c0f08cc1e88e05829e01da701c3cd069519e636a86789c031b1c3264dff845e0f4443d4dfd89fa37ee22784209bf3155c2ac8936942300940148a109bef1b5431e425f84be16026fac24f041937ce54a81df148137c654a824f15d937be20a82810a4616426f6c335039607f26f5c36d0745) (q (ReplayFast.packedGroup 6 0x176c49f833701761d2411c892f0b462354209885900d222540d580f7120a20fc069830881ef0cdc05d8749128212c40ca80a90bce188c2ed893f0b462354209885900d6171c11c892f09da03dc72a4413847224bc19b80bb0e921a443118941096213b42748335017a17ec08f843f0eee0d0c1a685c700d6104c1ea882d129a06ac01a88568bf70cdc19a84ed017a047c3bb80bf11aa02ec3a48905107e056c0d5806911290c2619b80bb0e9213b419a811f12a600dc3bb42399dea25020c0c4ed066e0cd405e80c10301056e19b80bb0e92250417984b1032a13b419a815b129a02f401b8181823e1dda07bc5e9066e02ec3a480a90bce188c4a082f30962065407b834d0b8e01ac0ac89970242177c4dd40f78a0a0cdc05d87490152179c311894105e612c42ed893f09da0e94288853301ee01a444a81ab02fb168c46a40f7832a3b4a054c94105e606542ed893f09da13a419b86111c3a2354054877708ca0ae4087810d005602f406080bb125e1d2401a803710ae241407b81a303562254034843f04f60d0c1a685c7082608e207bc33506620a72054c4ed066e0cd405480ab9e2a046a054c6cb0bb624fc2e8833702fa24cc22f80a90e9202ec794804910ae0adc2d540a98bb624fc0be893308be387446a869f0c56250425881950ba23cac1848321056e0ac442b88dd0bf603dc089882b099213740c080ab01522532184ce1d11aa05f44998f150cc606544a082f30ba23cac191869f09da0cdc19a8331023e17ec184800b05390c2619b833509da047c05286ef00aa001c2ed893f08be250425881950ba2138c184882b09920c3c26e88c3082610342e38927138e025c1dc839508010c26271833701ee2374180830911de230c0498ea48bf70cdc19a84ed023e00ac2ed893f08be1a7c2fd89410962065437785d1009e010c482841709ba3a8c05984c9127201e44158efb1d393cae37784ed066e0cd413f827b04ee215c44a88c31cca084478a811f0086001a0bec66312820bcc0ca85db127e174407c80fb10562374158830b06463c5470e88d50c5606542ed893f09da0cdc19a811f1e563cb43a48049016e3ca42058079140626bc0a7817c9e5b1bbc13f827b04ee215c44a88c30086399410880069e57012c027874904fe215a794c0490096211a793c4ed075200441a680e48c87185436086429e4b1b3430946658cca0c8a791c5030a613c861fd85829e3f0cac03c824d04d6230a73cce790b053c760cb8111016a3c6e30986cd0bf93c6649780d911a93c5e28285309e2b25042ed893f0b42168c49780d311a93c4e1298a7c938f13a419b833107be0eec02f8063077224e405b81671d3a249c3a487e11056020409289c69e231a9c30b4df19be229d2787ca6b151a093c5624f0d95122ac41278a669e17017c0034f0987be14e24b4c52312d13c1e28b82670b013c165608ad107d22bb2773c0fb1c952166179815a88131044204892684f3216413c8aa5070e2aaa423c8470a3e3b9a423c84712093c0e19a8e7e8db3148436c4ed789d20cdc1988ed701bd3c0626e8eff8c261b343504efd8bd617fa314c6e50c513bee09e80069df3022c0034ef780ca001a77ac5db0b4224fa779c01106c93bbe19b81d901fe024c7774ef1866e3a8408080951ddf04c474e4eed866e0de4029808b016d2316089810290b309e41c48858905b20b446289409dd70cc4123882d11353b2676483489dd302ec3a44ee78a4a215a76ecab5079a2b62423c521108d25a601c8972923f176c4a1894109da0ea4483851f006e25ca462c5571131226e4a08337066202ec123874d113201b42ab89b090b30e0c560483f8bb6102c49f877710ae2414292803b12e520b62a985591129207e2ed84ed066a07ec1d285130a611fe61cf83608e970d2c39dcec9034d1c8e2ed851303e614ca38cc0b70ddb017400345ef8bde180a36cc03512e519ee232811084bf151c12f45e98a0a176c28981ed0a65171e49085db0b2a247a2c2c3471d9206922b6c6230db218422b5c5eb0d7d14e62b684f50ad514de1988537036e091a29bc3370662001c24081ab00aa02dc02e824489030cc412344558aaa01a44d8440b8a7213cc29b427992d225941c08972811f039c46e80eb011e03c405e84e3066e0cac13c84550816063a22ac5db105e20b42d0881e88170cac27180e7066e062c02d88dd017a03c422a833506620a1c14e840b000d115627684e3067a0d0422a86ec881706dc005858512ed023e27183370656105420b840b10561d24493808f031d09e627684e9087e10e427183370656120413c818f10560a0c05b871884f313b4274843f06760cdc2e3882b04f20a0c3fc87190112001c00680ba8b8f176c2e3893f04f20a0c462808d0e95171e27684e90656138c19b818b00b610fc19d83350662171c70e88d5053a37cc00345c784f209f414082830b8e168c3a6808d118d171e19a83310b8e023439d872f1d2e1c8a2e3c3350662226c4348e97107d12061a184e3066e0cac2e38481031d171e2ed85d1105620b428f838f0b2619f436686bc890301e41a181970ba2138c19b832b0316048402d8859071e19ec33e85f10bd21a6c2fe86bd0166164c3a4894112663b74047841b0b8e249c49c84c10901216619d83350a3a216428f85251dce215a42cc51d0676176c19a893f0a46) (ReplayFast.packedGroup 6 0x1a6e076845b12691a4e1e983e51241198e15b82b910b6013c3bc40f181e2237a067c0cf000d194e040882e8c57023c276833504020e9c42d862792d2241a311c22d14a118462278100830306042e345fb811e155403487e28be30cf4006839506c103c607889348bdb14441d445eb8bb6144429945e7872a015a078c0f1143516f62a684fe8adb13cc27c85190a2214542b38a7d14ea162453c440988121f743df81290f191026204880d024a23b2265c9af145e053c50144c1867a37ea25fc129147110e627484e30942104e29e85b8842b171c29c882d042910260938123104d08e611c87ac87ab14542bf4239917a2a5c4514215866226c41228205840a1c2c037872e840b01ac03687a082b314f42de408f866213a419b808f0fc205a44a085db127e16842d18f1881571a2412340a98a7220b470f408f9282176c49f8337066a0cc419580a901ce023c05d8e610e921ddc05585c700d6253401b8035120a215c2d188d502b2060629c882d136105661988f030356399429680ad9d4e091a055c5db127e0cac19883350152039c0478e610eee0ae4232833701761d24056894105e612c42d085a3125e23540c08e89120a20fc01b894d042a01a405e8e971129023e0ca894109620bcc0158239125e06041ea815901561ddc2ed893f08ca0ae410a80bf11aa02f405686ef09da13a42718337066a0cc421f829d001a142c04785c706c201ac1ca86530e923ae405b83ff000e249c02d8a2d14520fa4519408f928212c4179802b047224bc0c080ab0eee176c49f84650572085405e84ed09d202fc46a8335066210fc006829d032a0f540ac80ad01521bbc19b834d07c624142098551011e1d2414280b711de001c02b805b00ba02240d58a251186081444a43d5928212c417980ad0ba213a431385ed0dbe0f5433185c687ab250425882f3005608e4497818101561ddc2ed893f08ca0ae410a80bd09da13a405f88d5066a0cc414e843f0a1600341a186250bd61a4c31185e70d3e02b40ca86ef0ba2138c19b83c906c20e5421c83d500d6194c3a48eb9016e0ffc00389270812021c26e84cb10550f561e484e307aa26c42048eb907fd10e64a084b105e600ac11c892f030202ac3bb85db127e119415c8215017a13b4274843f0662003421c80ad0aa220b41a88653048a26ec2a582df092e16f21a8ca2d07a2263a10ac1950981060605480e709da138c19b8335065604840c5882b024a060449c40ad8152039c4a082f30962176c49f84ed066e0cd410a812106a200ac056892f0ada1ddc25f811a8adb11840ca82b901821306088856d02ad12fe1a8821500c61bbc1acc009000d02b61a88215015a24e424a806309da13a421a86ef0c710d4611c892f042a018c377800706560cc419a80a901ce39843bb833701761d2410a80ad1272125424c8351120a00dc4c0435189da13a41aa8434815b02a407384ed09c60cdc19580ad0982131425f8927105624cc0c783f308b503de006843e815b11e410a8063029a052423c821500c6048405480e7029a1bbc27684e909c60cdc19a832b028a063c1a8811b015a1ddc05f80c111aa24bc14288dd01e224cc1ac83c501ee0f6421f447f847e159a1acc4ed09d2138c27c853f08b60fcc1e08379000e0d541f24351842a04841d5894105e612c40ca80bd02ae18842f8869b08fd03de10a80630dde13a41e283e501ee001a056c0a901ce13b419b8335023626240568776842b02a407384e3066e0cac0c5882b042a24e40928a39061315242db40ad8bb624fc15c846512820bcc25881950ba20cdc0ab86230bce184434f811109ba00ac0568ee8815702a4073833709da0cd40554215842a08e449742158152039c19b84ed066a06060c087770236060478a877683030cac27180a901ce0cdc0c5882b09da03b4499841b08ad056e20d843481ef0044006835106b2241449781810611036e198823f0b8e14e44168a528153250417984b10ba202a42f386d70c56036c07b80a90bce188c37784e9066a0cc4195824707ca0f8c44a82150bf62644116899b00ca38dc11c815b125e0d3448245fb842a0cc407b8247112a13a406d83e30dde0cdc034822f04661d2452080bb00ca38da10ac33101ee091c44a84e901b60f8c37783371362294c03480650e9238dc05d40db81ee0cc42e380db048e2254416817d80de26c206dc5c701ee02a42f38623128212c40ca86ef0bb624fc19b8335066214e42d1823f11aa168414e892f017a036c42c806b0e321d2207bc0a90bce1b5c4a082f309621744315817d1282176c49f84e901ee0f941a685fa81ef03dc2e3800b0dde0cc432989b1105a001c4dd8245042a1a4610985b88ca71bbc19b833100d601bc3a48895016e1bb4122417d9282176c49f817d0bf71684497427b8a160d8a11bc55109d20cc40308063048a0f8c41685c682fb25042ed893f0bf609ec11b817c84f703dc00586ef0bb624fc19b8847081626bc0a78055145e3aac05b42378bf602f407b800b034602a42f386d70ca606cc0d581eb03f2225411b86ef09da13a421f83610d223b8211bc94105e60cdc05b874900d209ec4cb8237130a080c78f469192820bcc25885d109d2017c331c3e30c5715442e445fb9282176c49f85a311aa0a6c5024413814a01a444a800b0356015207bc0a90bce188c4a084b1032a))) (q (ReplayFast.packedGroup 6 0x44478e86170c261a9c36686c30bfa02cc2f5858f0ade09cc46386cb04ae094c2028a7914c615342848e1a8bd71bc427485510cc60f943f1846180d6248211bc74d03320e3c40682810056079405e81a30bb6250c04785d1046e15bc2c886bf0d8a1b0433686150c8e079c42d804f0ef20ae433d41e7856e079a11bc155071e0e6c4f281e5001e1bc419b84e3065608dc0f5851903aa01441388113031e285c417816d1d8628ba11bcaed13ca0cac11b8a74871f00ac0f2800f02aa0d9c2ed8943011e17441958907082a147c231838d0d021a9c361821b13ca38cc3a68055050607ac2c88a750ade08de12b87188437176c10d41e5866e07943bb421b8a223c5a0f2c15503ca08dc1ca821a846f0cc4274833703ca002c0b487e30056023c20c80a502aa0d9c2ed89430de2174448380550a3e118c0fc84cb071a1a0400386a7046e1b0c768421b940a1d2455a41e5866e0cd4276811f0ef2068c0aa808f09d20cc40b485fb0fc6030405f893111ae10fc28581e500d201ac44c892103560d3442d85eb0c4d07961a185db1286023c19a832b129a0e3c01a890710b60d34733818082ab1a0c19b815501721d342ed86530c56140c349851303ca118429841e58ca60cac19b815501721d3427184070d9609c449486830c56140c0f286f1000e0844030821b031a159c41780810f19118619b815501721d34329862b0d06140c2ed86930a2614cc28e808f08320a0c4a185d109da0cc42b78e7904be16440e5823f0d7e237c44c86c10562036c3678e8d126211842d546938d060cdc0aa80b90e9a18ac28185db066a1cbc0fd850f0a65194e0f2833702aa02e43a686f109da138c1958653074e17a4397850f1cf209ac2a3857f1dee1002329c33702aa02e43a685db1286023c483851f0dde1a0c285833702aa02e43a685db0bd2194a341c33702aa02e43a685db09da0e94301890704f217a428286539c521cba0f2c33702aa02e43a681e50022003c301c4ed074a176c274862b0816207c28083e5113624820f2c33702aa02e43a684ed09d20cd4198811f02d21de43f181e5002619142fdc98912a6029c4df438f88ca106414181990a3e00dc05a838f0c0619b434141e5866e0cd4276811f0ef213a41d2843f120e24c401b80c112a505562ed8943011e00ac0f2851f0a42241c42d8281009e01343bc874d032e0ae423284190bf602d478e86010c0617fc353866d0d8219a43548615021e138c195833701ce063c41780bd0ba213a4198898502d205e40bd87e30646055426e45fb811e176c4a181e50a3e241c290885b009a1d340278779008e13b428e83a3050200ac19b84e90662194c0f5872f0ade17ec05e81690fc601a405f88990356235a2fdc08f0832176c4a1877908ca0ae40cb86f10ba2044430b86a70d86163c33187e30bf601ac44c892103560d343d64663866e13a41988167046e001a329c08f0bb6250c0f2851f120e148442d804d0e9a1064027877908ca0ae40cb804709da14741d1828100561bc419b84e909c60cc432281110c261b342fe80b3140a198c00380df1dae059c20081310ca624a2331c6f1066e13a4198834d124201ac03687e31132059c760823e8c8b0cdc2748335066202f40b4829d0fc602fc46b41e58bb6250c34d86630d360a04385839f101a38cc3a68199005619143538601016602d434986c50cda191c30b85db1286079442d804f03f21de42328111017a1efa349c08f0ba213a42c885930fc215443498aa483cb076c2ed84e9066207940f381c503461cbc28785330a020f94123892100da2262322ce330e9a1a6c385880d050200ac2ed8943011e174432286c30b2215bc39781c503e6216c15b81e4901b023c19b880c8e171a6c140808f0ba20cdc4f28ac10fc21c2c2c8880d88321dde05b874c8e1713b434d83a3001a0a0401585db12860cd419886bf0d8a1b0433686470eee1de4027885b056e079c0d1870b02261f76501829d0522235a3bbc6cf0bb6250c2e882b908ca16aa140c08f05020a0c42d804d0e991a6e01585db1286023c2e88907082a118c34d87770ef2044c3ee89e51582280c3a4838f0d021a9c36187e10b2237bc141885b00921d323f0c4e30ade0fbc20389288e9313b42748343084e1d223eec69b0eee1de408985db081607cc0fc80490e9a1cbc28785310a061efa397c4e306561cba3dfc5db128613b4274833506620a7421f87ad91ae1e862d289308eef176c4a185d10572241c231802b0d36039c0cb810f0c2e1a9c36885aa8d370cdc271832b031e20bc3bb87790f421a6c50b47a18eee1de42ed840b03f21eb43d080091c66014a3d0c33506620a743d088d68f5b1ddc3bc84e306560cdc0c7882f0d3628223d0c4e306560cdc0c7882f05221a6c4fb477789c60cac19b818f105e064c0478907082a00ac37885db0ba213b419a811b00121c2c20581f303f201243a68283000e1ddc05986010d4e1b0c3c685511da11e364e58481113227a411989848eef138c195808100fe24a4463840100ca09aa385c4e306560cdc0c7882f0de227945608a1702da28bc00380630e151a6e27684e30d351d2621f89308e5f101c13986ca8e3309cc463470b95a210041f589288d9724a404788c70aea1b2a377c9e512e61b5e05389ae8d9724a44638583010627b234fc6a70c0102c614184190161) (q (ReplayFast.packedGroup 6 0x79405d874d08320a0c02d81670fc60654061851d1286138c19585130a1e14ac13683ff10b6231c49482b70aea26cc5198a7d15320544125866683cf011c09d80ed00be017406680c30a061bc42ed84ed09c60cac48383630a6210cc289850f08a609b41ff8935118e24a41b48f0e83cb140c1cf840b06c214c40fc83e309f211fa0bcc047027603b44c484e900b60cc419b81670fc6017406680c30bb6250c27683350176047c4a9874d0ef200d401b806b00d2216c483892111323a3473287ac8277176c4a1833709da13a419a8331001a004c008816901760a7408f87e30e9a235c3bc80bf12a6169401b893106aa241a076c6f1000d03362ed89430de2023c27680ed019a04ec28f8521120e216c76383a6827703343788179027605ee009800682f3033437881538022001a066c0ed008e01e42ed8943011e0cdc27684e90662016c02e81670fc60654066851f0a42241c42d83a7009a00ac140804f0e9a1de420c82b908ca02cc2ff86c10c2a044406080bf0c8a24c446b834d03560852066c4e9008e0cc419b805b02ce1f8c02e8001135e2a542658adf0866039414d8a51047e0332078c35f06c6141c1f140ed8686011c2ed89430de2023c2e8833709d2138c198836701e2241c20a851f08c60e2c4a3867d0cfe1b3436086a10d2e03b400389af00b6017c517816715a21f8c2658153029e137423e893b093a10cc214893081db003400980ec82b3097411241558872056209ec93101821f8a078c395066a176c4a1808f01e2148442d81ff008e03b400986f1066e13b42748331000e02ec02d805d02ce1f8c09e811f140a1de406080bf126209cc46b413d866a0a6c6fa80f985520a1a078c047072a03b400986f1066e13a419a833101e2216c0ff851901f20a6c00380bb135e016c3a681670fc63c9c23040f992e6011c378833709da0cd4501811f0ef2042450b82a9000e03fc04981d881e303b428580130bb6250c047833703b6070407887790db202ec3a640f1866e13b419a829b023d03b602385db12861bc404783350662080442d852114a204ec008800700ba26bc11f8a95019b08ac44c40c38bb614441c98f22808f011c4f840b9847e3c22023c155066e0334023839b01721d344be80a7136d012e1548104808f033402581550bb6250c04784ed09d20cd41988047053a04ec46b852110b608041ca804f140a10fc3bc80c31261011e066804b02aa176c4a1808f066e138c19a832b15de148442d8201009a013c3a68779008e063c417807f0102231c4948ded06da03c2023c08f00960cd4100804702aa0e54026874d017a0a04406802b0bb6250c027877908ca0ae478e85eb0ba2066408886170d4e1b0c2c7856f03fa1464378833709c60cac00382a903b203fc138806103190336025815506ce176c4a1808f120e105428f846301da0e3433f86c10c2a03e44a3813b017a03343bc82b90221033609e88d70096023c2ed8943120e147c07680f90276251c4b9841508c605541b3838d0cfa1b3435085d1066e138c195811301a603340c78a1712621f8c417817b095a137209ec0ed011e176c4a189070a3e03e44b9804b027602f44a38a51082a118c0aa8367071a19fc36086150d021a9c33485d1066e138c19582b3051e04443bc8113031e285c4178179016e0c8c141874c8277294419a83310fb903e62ed81550096144429885030f7e176c0aa85110a621404205808f120e10544a1846306ce147c1c686810d4e1b0c33480f912fa138c1958337031e20bc0c9804b0bb6250c04785d1066a07cc24082ad1132237c13e82b10616164c19182350462264a07cc1550a221bc41bd844f12de00240898eed000d03b6483804b02aa1bc419b84ed066a00ac05c874d014e00dc01c877910b60474100851106f6113c4d5404b82aa176c4a1808f066e012c05c874d03ce03b4483821b0a3e03e2076c1e701da04ec00d89ce8277005c0f340f98dae2792076c6f103ca003c00381e7011e0cdc02580b90e9a10640cc80bd02aa176c4a185d109c60cac07c836d126a117c076818d026204ec09e87e311e224ec17489f1014e3a7a076c5e901da079c19b804b01721d342ed8943011e20bc08289f1014e01fc46381cb10b614844d740f982aa146411b80ed066e012c05c874d0de224a41be80f9105e02044f842378de2079400780ed000e079c19b804b01721d340aa84e306561de401b8035120e216c11b851903da247c221836d0d96072c07f8eef071d110e19b80b909c60cac0808ef1071f063406f80dd00c209ce1a68f03042908de19b804b01721d340cc81e5017a03b407385db1286119415c810d0c261b342fe86170d4e1b0c0f3803510b600dc483800f011e106414181550ba20cd419581ff0a3a0e4c2c985910bd615bc0588273118e095c4cb40ed83ce0cdc02580b90e9a06640f2800f017a05541b386f109da138c19a832b023a063c3bc882f006e00d4483885b01da0db449486cb0102270c07588df03960a6c1358007042e0a22076c5db1286119415c893501da1324086860f0dca1a6422141e792fa012e0f280bd0346176c4a1808f00560e3c1408237009a012c42d87790a420adc0f3819708ca190c0884237871e176c4a1808f046e148442d804f0ef207ac3a6819902aa0e5440682810056079400780bd0ba2138c19585a90b4e) (ReplayFast.packedGroup 6 0x26c403787aa82fb15dc2b98e390fa615640be40db89e613e42b384e907c60acc0008337043620b406d80bb14f213260f581be88ff082c327869d0d1a0ed423f85710aee2192256c9b307a22bd223fc08f105a3b64434409388fa13a4198833700b6059c27984f90ace0eac1f182b3153a138c19582e70942110c23f8b03095a10540498460895b0eac1b1447f8b8e24544848571160511f602d84f309f2159c1598a9d0a2e160c124809308c2177c2dc85b7132e29e4166847907a238ec106446186620cac1738443075613a427184a107c626ec51c8afb1bfe08bc43881290fd5110e4dd83d115f50da61c683ab05662a74195827304e227b427984f90ace27a41d584e906d20f8c4c2824f045e0f4442f44398b120fa4491438d844e0acc54e84f909e60cc41228565079227c41c685b90b6e0b3423c84119c76082a1c6c4f309f20acc19882450aca0f241c68227153a0cac208824904da082428c864f0d3a1a3475e83b0882313a402d84e306620acc19582e7066e059c27984f9048a15941e4838d044e10e434686850d3a1b4c32785f30822062c05080a500ea26ea21cc3ab09d2138c25083b307622c0c20ac415085315dc2ba808e882b08e42b888a1152e1eaa208c33105660cac1738a9d04120a2c154838f950a093c581438d844e0acc54e84f909e60cc42c18249048a08242b2864f07921a7434683b308f216dc582438b8e661d140428714856713e4159837d85c216e21b4c4e909e613e42b383e309c626144ef89cf13d2145c28c83d1080a27b44ed83e904f90ace02e806100ca0acc27185150802160c10884f309f2159c4fa84e907c6128419b8e9d15ba13a4198833702ce26ec51c8acd15f60fac1e889090f8a049440942b380ca2b7402e82b313ea0fb458142b380ca138c02e840516060194274806109c6128419b805d1d3a0cc40b380b713ea28e41b1821104260ac4159873d02461c1a1b1c9bb09f213cc274856707c62bec1e8827c85670ac403f87a7024a22ba158c81d103615cc3f8428f89f205062dc81410b6d0a0648b89150aaa21ea13ec5c7121609e62b888770aaa2432139c4f909c6079c28a840084970e04452823791fa15cc47c423591ee21cc2aa88f284631fbc3a141e78656160c2bf851704d507962bc83b11c161ae20c0c2a705160c6407f4179896a13c20b4c5d90b2105460ce8168827b083c122413b85e6172208ec00d0a061fe2027c0fb057e013a076c50706c9033626f83e2817f11a426a84f0815b0654174812702ad02a615c846509ba3bfc086404f88da046a023c0ad008e02a4027805d0de20d62056c0470152013c02e80cd0de2001c00587be815303342ed8943066e13b4274833101761d340cc80ad01ce02fc3bc82b908ca02a43668613021a02f421f8169027902fe2768047066e013c02e85db12861bc419a811f019e235c00380d10f4102b619b80bb0e9a066406685db128613b419a811d0ef20ae423280a90d9a184c0568907006e259408880bd0e9102b619b833509da04743bc80a90d9a184c05d874d019a247c2ed894308ca0ae40cc83a50a2202b442d8533006a14143228110815b0cdc05d874d019a0cd4276811d0ef2247c1d28047009e0174378852d015a02fc00340ad866e02ec02e84e909c60cd4198832b03f6097404d809f03160fcc16f83df015a087205fc5db128606c46f987ac81530cdc05d874d019a247c28e808f08320a0c0cc804700f2174427485fd0d7a02cc0588ed1006a154442d83e5124202a477581ad0bd5013e066813b009e002c00487be809f13a4066804f07be011c02f80ec809f011c09d86f1066e13a41988921009e091444c818101b601bc00587e31d56059a027c08f1242104409d85db12860cc419585510a7208fc28485651d7213e429f804f0e9a02fc02681f903d6241c136851f1be2231a05fc0cd0bb6250c047885b0a6614840bc404f827600ac02380790bb6250c04785d1066e13a41988199050602cc30085ff0d4e1b0436186151da2147c290890710b6013c732877911ae0ae42328111017a02fc0b487e2827703342ed8943011e0cdc276833101761d3409d89210152091411f81510a120ea42b289070a7e147c0bccad115560f3c4d740a9924202a444c41518a3a04ec490833701761d340cc80cd008e01e404785d106620cac2a885390a023b4411f85651d721b0c2f4853f0d4e09b430088c701623c341e78a9114de093c56a413b866e02ec06680470de213b4274833106560f7c1f2805f0a7e04ec1f9809f07aa09b428c8379075214042f4847e82771544047833701761d3420c82830332033402380790bb6250c2e884ed06560e9430189070a12147c13c85311da217a428786c304da1a9c46386011e1a3c3c1c180b2819b011c03c86f1011e176c2e8833709da13a419a8331019a1474061813b01da016c02e805f02ce1f8c0ca81e501761d3414184190436154476886c30d4e180405980b100d624840a88179023e1de401b80c1120e3a34498415189d2011c09d80ed00b60cc419b81670fc6176c37880cd00ba017c0f280bb0e9a023c0ca80790ba2147410d85511da21b0c3538601016201a444c806b1242030c28184ed03ce05442998e8d1cca039210dc4e9066209141f1821482a3023c19b8047027603b419884e90bb61bc4066805d00be)))) (q (q (ReplayFast.packedGroup 6 0x1b1c2fa46018daa1aaa26ec6a909b917fe35184dc864719a41914193807a15fa0bfc19302fd02ce0cc80b284f7004c13d413d85ee04f2076c33b01d902c60cc80b0815b12a405645fd8bb23b422fdc33b1de504e60ce81388be7066c75245eb867639ba2dec4291c7102ee0d080ba82cb06740b2436186760d8205bc1a1016d058e0ce816282c306740b043c3867e0f0a0c7c19b031d062e0cd818a86bf0cec1af436586760d9220ec34108390d7619d835c86f70cf41bd4377867a0dda1bcc33d06f1107e1a0841e88430d0421043bf867e0efa1e3c33f078d047e0cf811e8237067c08d43c1867e0f021e2c33f078916c62ed85b08b5f176c2d745ad8bb616b20c4c19b031106360cd818c823b0cec08e404f833e013a2d4c0651c89169e0b58a8c84bf145c12f45938646137473b866a8b231984191457d864619b433545778a2a0fec750456d83063aea10dc05b043514ae2f4803d0bb614cc391881e82b301740ac452380c20b7c11244fb8a960df2265c25d03b112fe2ca859d11a111fe06a829c85670cfc2de416b82d6024e2a58b04807b00f404984fb066a0cc41598513039e001c14381b1051e080223ec4970b6d11560148acc83cf2b142c48ac2807b0acc28c84e3007a01e428b84070a26079c5778ac915fe0fbc11c41e78a32144c0f3423984721154292852111f111562ed89230a4623ea20ac495078d0da624985b681a3001c06881008473176c11c423786d208dc56243bd9162155445a438d871a093412b8a98871b3c4c531436987da0fbc55c423787d62b5201ec03d09f205ae1be8b04825f168442840a38aa6171a01eca9d160a0acc4f884f90b7216dc28b851905c608dc27d8ae50a26079c27184e9093a13cc1988aef159200f41db85651c4e2bdc2c4890311e615641228874807b13e42dc82e3146a08dc28c8ac9059a16dc23c84ed09c6114c0518249041a193c34e861f025e009c0b5803d143508de28c85170a26079c11b433795a23c1471740a389f6024c003833709c60cd419580a3013e062c154828703a606c401f8e84846f138c27c85b709260ffc23c85b9059a024c56c8aef1c222bfc564864d046e38ba159cb0509f216e4158c2e30bbe2a02102c5db04090a3e004829c807b024c27d83370202001c04e803d017508e6426884f0a3e210a10dc1830145085636a86b4840b24f442a85251205079e04984fb09da0e8c31c83a682cf08bc4d7415595ea0fa4561409389f213cc19b84e909c60cc419582b3153a024c03c81e704e208142dc85b7051e3a940aa83bd077602dc0b38565048a085415884f9040a16dc0aa849303ce2b920aac205051e177c049815514de14640118ab8840b0554102806315b9081604982b3153a079c2718079040a13cc27c8567071a08e42038519065609c41dc83bd0662086a11cc4e906620cdc0b38079016e0cac173827106d20eec5818253082a08e413987350f4e01a44dd436989d20cc419b816700f202dc1958e9d04e2085458182b184a609cc15888b1116a1cd422a87a6856315c439b80810fed09ce432857110c108160498079056613e42798331056208141dc827285630da419882b306560b9c19b809300f23a740f3827109d2059c23e8b03082a0ac445784bf113d105611c84150ae222ea23ec2b303ce024c54e825316050e36159809300f2019a1b4c2b309f213cc27484e3066212841dd82738aca09120f3c09305662a7428b807904e613cc27c81e7077215942be8063077a16dc19882450656086e173821b00420d8e4cb822f14f1086e19b80791d3a2a14126885f10c61f9c42e8831025228c20aac09300f20acc54e84f909e60cac1d5815504e609c41b4828f071a159c10d8363071f0e3c444438d8566024c03c83ab04e62a7427c84f30662089c1228565079211f41c683b088fb0acc0498079075609cc1f68afe86c70d8c0be438f875613a41f18877110621842b984ac84370eac27484f309f2159c1f1809300f20cac159827304e22a741f6821b095a05f4126885e871b1a3434e864f0412094c57f4369812601e415983ab00cd086e1f683eb14fa146456240938436017c049815515b1086e049815509f2277c1de821a82ab0f9c1598a9d000213ec27c84f309d2138c1d5820500b602541b483ff0a320dbc0aa856707c611841b085df14ce265c53c856d079e08bc43e415585662a741d584f909e60cc411382450aca0f241d8868d0d3a193c1058209059a05541c7436985662a7427c84f30a2e0da42b384610bbe16e42db899714f20b3423c83d1045e10421b4c2b3153a0eac27c84f30662089c122856507920ec4346869d0c9e082c16681551609081627182730809024e049820500be2b62102c09305662a7427c84f3066e13a4198832b03ce09c44f689df00c602dc4c2816706d2159c4f4822f040a27d42db83bb042a09e443e4205840a20c42bb857311050da619882b309f213cc12285650776086e2db89f481b70e041a3409385662a7427c84f309d20eac1c6856706d2016c1f1847d0126177c2dc85b7059a11e406d85c707661a3434e864f041608340be85770ae6242a0bec9b3045e2bd206dc4e906620cdc0b384f309f2159c1598a9d065612b406d824904da38bc28c83e913460f4456140db89e613e42b384ad07560acc54e847f01b605f471788310ae2) (q (ReplayFast.packedGroup 6 0x29741168aa08127147c292851d01720cd41988093015a066410082410a6e20d20ccc38506fe00f41bc833d09c6066447c8b05070a0dfc01e837907f6066412480ad07ce235c23c851f0b760b340f28a9115aa15e432886ba83cb235c23c85bb059a06641c2837f007a0de41fd8093049202b41f3851f042a2a6445787f90792079210ac0b9041a192c32782151c1615e41d88af507920f343fc8ab08333024c1c2837f007a0de41bd88d708f2138c19581d904be101458281990b76000405d809b01fa0b8c0c5425f807a16042a18b04833300f40ec80ad11ae11e458285bb032f02e41988285048a070a056c385007a0cf472f8b0481270e141bf803d06f20cf405c84e3066213f4056825f08f6101402e824701260882056c0ad06fe147c1c2833d007a13f41bc88d7032e07540cc80531df202da0ccc3310172090404784c308c617442748009007e054429b872d112621943b3879d0332105c13b84a706220ae41798592832f0dfc28f8525070a0cf427e833101720904056808f11ae130c23185d109d20f8c29b8893106a1d9c43e84a70396065c20786a510de1ba418685cc91f33a2c20240ad86fe0e1419e803d06f202b40eb81d90086001c2bd84fe8a6f294c29b8a41045e264a29bc22d14b511ee271825f04ba1012056c37f0a3e0e1419e803d06f613f41bc88d708f2118c02780bd001214dc19e803d09fe0f9c04780b909d2138c003848111f2101402d83e30be223bc57b84c3146a2b6455a89b71dba11ec05648f981720cd4198832b0a8e150c57d8aa114ba08b444985a310d9231e274833100b63a4a2bdc4e30af6025c202453781f6013c27684e301a6107c22b44fd817207ac00581bf0a6e07021c2cb0511ae11e42db84fd0a860e12421c37f1086231c4b6438589c60ffc28f808f11ae130c23185d112922b645648aff1c220e1471389250792129c0f286a506221ba42e648d7817213a446b8ac907022ad419d83e31c4d23c600584c891df00f45828e5f1539235e28f88df06fe235c01e8595126e2b9c20d837a91af02e427488d707ba3b742ca891a91db165c49648df81722bda46ecadd079a2ada46bc0b909d20f8c1ae48d586fe02e41c08387155e25dc463c00d06c1230e45d8360917b06ac12048bb866a3b9245cce2d076122de15480fe916716dc2dc8479059a38ba457ca8907122582456c03d06f1229e14881a6908b176c48088450a4223fa452c3e71c5d02e605c8b04914728341548e2a817314f401e8ae7068213fc28384fb0171226e2dc85b705c6127241fc53b09fd1ae635c83b0906f20dc29088928173226c27483df107e02e242bc54109fd163e42b858e9143010404e489f9d9a0d1a44dc53f11332c142db849315cd056e27684e902b522562f0820a907720ec327488989d20cd413d8ee301e121d645c88b70ae222b2434c09b0809218e271832b013e028402d80fd0315218611588390349217600e895c90b70fb41f489da90b3094c12789ce90af15ac373484f83d60752426c5951165211e700820c90872b4455c8381155120fe2848564905f2b3455b838115e520b62b888a6905714f42db40b989d20cc405c4273904e09cc43448278852220c2b98888903f142427f481d85e612c436f85c882c7058c74982fd01c5206e25d82f91d25203625984a08ff3004c1b047f79032048c3e747e393aa275c27847e1892e107a3eec01b16b51f4e00d8b528f7f006c0128b2e8f5b0fa41d847ab942e285419c47a188da047a3c6c3cd06961de61d9842308f2107a3bbc29b05111d3628784fe8e93125c210474386823aaa39ec51506f11cde4d589a906711cd61e883cd17511cbe14b86828e33144c0f681d48e17053403b46f1845e01d235cc6b90d1d1bbe2f286ba8bd70e7c2f546d5889e1b52372c34b0846107a36bc24904191b561bd8421072e0652369c41f083a11140ca46cf8396102a366c1cb0cc51b2e16085ae8d8f18cc700820a8c8710c420f455b86fe190a0cac485091a13c2056c3b11c2a0ec434286ad0cde08bc03b80750ab6384c0ca80ad082e39d2361c01717d91b062d7840a8d7f17e433b46bd9c2a0ec235cc5e504111ade00683951d051ad6288839306f11abe12982088bd700342f546a98a221aa2355c01d1651185e30b83228d530e4c1bd46a78a6a14c416586a388d616ba350c61904111a7619d850309fd1a6e08986998012015a34bc68707611a4e23c83b28d1b07ac0dd468385ae0a22340c2cd041519fe05380748cfb08b433d46438c860de233dc1e3034919b610581a90c3f0b3430f466b88f216fa334c5f70c9d199e13381d48cc707640eb824903b617841044661859a197e154828a8caf19cc301855e8ca708240ed824903a9193617b82448c8f044c06f4645845e0f442af464387ce0ec2316c2e3051118ae1ca80528c4f0f441d8461f851a0a222ffc56b0bfd1186101846081e30cec07840a9832e02a220ac0630829179e00685e68277175409d461d858639622d5c5d70b55055e0ca81568b9b174c2e645cf8ba6173a2e5c5d30b9502be0cc80ae816b066405a4111832e0442086c1970219043e0cb810e8b9317542e4458f8bb2163a30bc6a70c59183632f860c8bf3197c2fc46158d3a187a305c69d0c1517de34e85f68c271b0432b460f8d6e1872304c6b70c11180e36386ae8beb) (ReplayFast.packedGroup 6 0x90413e8ad907a226bc1c689a283cf138c1ff80b915aa2bd40f38aec88bf02e40518099066a14b422f820088c70f342c2445f872a1432207c0b906d22b4c285850503662aa456883d3061b1624102412f89c60cac202827104e5028e1b48ad9025e05ac46f830d01450ebe0d283578762382c31b430d879a141419880b904820da4274850307ba0adc05c85050a6d09f62e384e307fe09f413c83370c9615e2051c0a3025d0ade2ed8463110104be0978aee840f176c48e855510fd08162ed891b1232168c466412f813204bc0d984f515fe08140adc0b902b6162457d8ae31d5e29e20adc5db02b6234c2cc893c840b0da4274812f1cae026428580b903d605ac55a8af712fa0f341c4830c825f2bbc04c8aff017214341b484f709ea00f45738b05081e16dc1bd841b1111026646f820501322bfc2c4823915de0f34051c5031569026657f812f008e08142b988df0b12028c10383690bb6138c1ab834f121a22ac425891d080a0db404c82b71226206422f84c7062616ac36486e30b990d3e1b480b909d20d3c1ee43578bb6102c57f88df1c1a0816097820711be19441b480b906620d5c48d86bb040a0f441238a4d0466224a102c8550a0608141ca879c840b140c10289ae86af0da41a9c0b909d20f8a097c0a311be194457f83690172176c274812f07ba08e4286840b06a61aec41e435386fe15542a9836909d202e41ee85c70ae61ae458284f50b6e11e41d786850c7a13ec1a38a88825f04bc58284f50b720b8c27a85b9007a177c0ad872d1501056e2ed84be825f140c46f8e0d15fd028e10388df15fe00f41f3815b0fc604bc051834f06f104be3f1815b0a0608e41f3820711be194401e812f06f20d3c1ab8353072a20a424089af07a2188a240c4f70172001c240805d0ee614dc1e8887c905302e44248559090220d2097c7e302b6140c57f823907da0f9c10386510bb6272c4f288ad06a60e5409789508fc7056c2818aff04720f9c10388df0ca200f4023857110aa0de41a7839512360f443cec9af0ee7264c0f1894c82b702e4328815b0a19192e116887c82b70da427480b907ba08e410388df0ca22bfc2ed840b07361dcc051836909d202e41ee83ed08520f9c19a83310656056c3258a4482b70da427480b907ba056c3ce859b10a1056e1b484e901720f740ad864b879a192a0adc4f5007a2adc750815b0b6d1e7605c84ed09d2138c198859b121e21d41e685590fc6259444581dd04820974533477387ce00f42ed80470ae224f448d8ea1075a24dc0ad88ec825f078c0978852814715c4051423986d22b62103c8df0ca202e41b48aff09ea0cc40b582410ee616e4166823908520cdc2bc822d0f3a081c32488390b3a06a22bcc16b15220fa42d34337949a0fa452442398ca20cc405c816b04820da427183ff11be2bfc2748239110e24942c48557121a0f7428185788473194419880b902d609041b484e307fe237c57f84e9066e156413e83dd069e140c11c85798af22a5219bc4f50ee616e416685b708f2194419880b902d609041b484e307fe237c57f84e9104e220c2c4855304fa0f74281833715291dce1b48add1d7a1dca3cec0470ae2224a3b9c651066202e40b5824106d2138c1ff8aff0ee602b441347738ca20cc405c816b04820da427183ff11be02b455088871106154c35c476784922292396c28503ad194605c8af70a0a2bfc57786510a161aee1b48edc8ca316241b484e91cae1744325c5db1079188e2ed89190b42243a2e8c5db1236212c290891c8af302e43118aea8a4b180c2ae408f811e154c023436995ce13d41b48b048a3f019411144fd80ca089221cc5570aaa2392207c56f0756103a1dec5db110a1654443438f817213a4198824507c60e3c1de84391366094c4cd443987a208bc13e8a9882fb0cc405c824507da2a640be87290106217a188c40f11be2b6405c803d09d2138c1f1843907ce100427e85a713462b341e8822f0a860c4435c44fd80522c1454085431e0d11ee12488b2887302e401e857f0a86110c0b589bb066202e412285db08722a8411784638b2a21fa21cc33101720914440822f1541103e46f8ad9017213a427183ff07c6079e20781e707a2268a0f3c0b90bb6079c45f440f95fe0e362ed858907d2219c491430d8172176c19888f311ee23d41c685a30a4221cc18688c8871b23cc2aa88f6870f262c1c2c01912990c461248580861b22f442040939d5e0e32021c0930086147405c84e915720e1c1f188428127010c2718311007a0e141a084ff0a860ffc04985db061a3844491430d8086138c188803d070a0d0427f854307fe0dfc28e80b909d2079c1c08387061a08e4207858907c62352207c0b909d22ac41f188c2861b02e427483e915620c344bc43858622010c049838d0a86138c1ff838515b10e3627484e311350e1605c8ae3157a176c21c8ae48623010c1bf851d017213a44178acd070e2604186c00d05630f8c1b0404380862c1212fcadd0172110a021c04315cd085601e833d1c81010e46f833d01260dfc01e85db09c60cd4198832b09fe150c57f8589115a24f42ce859b11a224ac1bd844f0836286c2dd828505c6236c2ef818b150220a40ec81d701d615ec3b98007008639820f2c38d13d9024e04988d7160a11e415885ba833300f472f40ad81720cd4198832b15f6))) (q (q (ReplayFast.packedGroup 6 0x3261338f208183032407384e30656062c0c7805b02f613a405c83dd017a039c271832b0316063c02d88df09da0cd40a681e7156e02ac08d8a070ee20304084834b130219cc00586031376297c119855e8157237c049833d0d1202ac4dd8a5f046622020a6c4e901720f7405e80e709c60cac0c5818f00b6024c19e8ad9029a1a2405580a3110206c629b854b05ca088a0a6c0e709d202e41ee80bd09c60cac0c58099007a176c0c9814d001602ec3a381e5119e06dc0d888810a66174403489ae83cb13b4274843f0b4a24420c9c0a315b1032605e8ad9017213a406483dd01461f3a064c0bd01ce138c195818b031e016c3ef88df01260cf405c800706a638d43e785570f3d02f605e82f3019102f605e80c88157024c19e80b9066202aa064c0e709c60cac0c58b05019204cc09a85ba81932c1407384e30656063c0c5805b02f60d4c2d088df15b202e419880c90326004405182470f9615543cc419395b203240a6c33506620a7431640c9802637cc05187c6817b039c271832b0316063c02d8093067a13b419a8331017a39841ac811a817b168407384e30656062c0c7807900b602f405c84e907c62b64276814d0192064c00980a3087e168c46540c9829a039c271832b0316063c03c805b017a02e427483e303ca03240db817a83cb024c19e8099007a176c27684e9000e004c0d8800b0a660ea44d7843f00862112064c8df15b2026401e85db09da0f440d980130362002c064853314060ea402182348367039c271832b0316063c0c9c05b02f5032656c88df07a20a340498099007a176c27680130362002c29983a906f20f9c1d886850c0a18f40648109069625920a6c0e709c60cac0c5818f00f2016c05e80b909d20f8c46f8331048e0cd419885a3053a05344368559119905362a9855510d502f605c84e907c612c40a6812101260cf456c8331017a1a240ab82470c4a3bf42d085a3032606cc06e8009002202ec0518739040a21ac03480b08367024c19e8e20832702e427483e311be2b6404c85fb014606cc43c417b9cf6024a023c595008d023e04785c682d705ac43d888f0aa622320b5c2271bf20a02056c013037d024e0568455015a05ac2a1809282d705ec05685df038a05ac271832b07fe09b410d8a1082f702b456c84e30802064c0bd81e50052169a0f2c16b038a0cac13580b903ca00a445888b5158615541a7417b95b2216c11b89ec82cf0cec0bd40ad82d62b6401e84e3066a0cc419580ad07ce0ffc20081670a863c1c2c0847b1ca5059e13985db007a02640b3853303b602b41f38ad901722a142f48a5f08860eba139c16702d602e419a8331065609cc1b18e5284e705ac05c85e90a6d059e056831114ea0c4427183ff080200f413381d915820cd4198832b05520da20aac0b915d62b641e889ae815b0c440568a7502aa09cc0b382b08327150c0c942b181720c44575816b15b213a419883dd15560f34122887682cf09cc0aa80b906222bac0b584e90662059c12088871106154c1f1887684e70c445608ad91e0a0fac2c1826713c9059e04c816b01720cc40098167048a13220b3c013013202e427684e9074e0ac20aac0b906222bac0b58167152902b60568a6b0bb600f404c853315b20cac19a833102d6394c0aa81f910b9055605c8a79013200f42ed853106fe14cc0ed8335147a07ec116839f08c6299a056c099007a176c299816b0bd205542c181930a86092413381cb154205ac056816b066202e41208ad904e602e435c8883110e154c57d427395b200f43318a4907d6272a0aac16b066202e42f48241013214ac01e85db0a662b641de835702aa0f2c19b822d0d9a09ca1e5c0990e462b1400e897886af026401e85db0bd214ac1de8ad902d60cc405c82410a66076c1e58af514ae08b44418887034a154c1ab43cb95b20264391852b077a02e41e58977003a2b0a1e5c0990a560d0c2f485db007a14cc0ed816b079618cc22f840f1491117e2f480990e4600f42ed853303b600744ac840f845a06921e5c3310172090470085e307620ed41e883cb08f2103c16685bb015a209c104440f841a082c13a85bd045a1a521dec33b013223ba1b4c0270f550d3e35c855311610796101885903c90c3605c8e308473026410a420791d6048c3ed4099813208e20f3c0b911ba2bea0dac207123106ce2aa890e813313d401e80990afe0f9c2c08249160a22cc2dc82e309ea16dc01e80990afe0da427484e3066a0cc419585df093a13ec7298f07031a274c00f88a2835f04943f5415b8d5a1a120a0c22f0d71028e19a8331065606bc1e8899f079a06ba04cc14101460d3c04c81e706d22c0c0ad840f134d056e0a080a3069e02640f3852d160606cc0ad41af81722abc1e789b082b702e42218afb061a2bca0a0c4fb03ce026427680a30a5a142c1d481eb036606d41b484f509c6050420281af071a177c53e815b14e90e3627b8eaa835f0da404c81e7035e05040da84f71542001c27184050172016c04a846115b905060f3809909da028c296850b075207ac195826d009a0e8c0d9803d1d4205044318286828302640f381b509ee0e340038b0509ea05021c6c09903ce06d41b484f704fb019c00341e7817205ac29b80a3013214b422f836909c60ffc19880b902d609041a781e715a605541de41e783ce138c1ff83310172) (ReplayFast.packedGroup 6 0x702231c0b700a10b0628981ed0582075a230c5090ad1117e04880b6847708ec1f2427b88ea11c413d44558a9a0c6c18a84fc8657133c19544438b12157221cc3cf068d10a61e7840f8d2e0d2a1eec4bd02a10f2e25d8150877b070c16181be83eb002c0fa81c0875f108420f846708b50eb600581eb07090e3e28b826703b10e1e25c80b8870b06fc17d81c086d301941e1436391e207ac1abc4f303ad0d56005868c8093012408f435387060d1a1a8c1ef03a50d3e28c81d88673134426a8420866f124c2104335844a0bdc110433183e60752195c46902110c4628c81d5044a088418a82bd05610c3618e80fd09ae063a15bc54d0a3d0ac617b80a2850307540e984f9062a089212fc1a1033e002c12f42798336067c45b42738336067416f814284bf07ac02842398342066c11a4237801e06740cf8e4e846b097404d421b833a067c06f42158a320de2102c4f909e6159a0f3c46703cb135405c41b789260f1209fc31909a604fc0c541b585f6398a0cbc2cb0b650656050809f09ae03f418e805b0315064e112822105ee091a0bec02d00e505ee0bd806b00de1c9a0bdc79700da1c120bcc4d70be50556249841e829b12d425c841e826f14f472d403d807a396209ac03d0da904ce01e86d2825f00f40ca4109807a05e205fc03d017d030e01e861c817b00f474a40b9807a13c2051c03d0671026601e81d503b20af419c403d807a2c142a48898812b081c4124093824a1ef2047c73b0691010e1f983c6807b2c14049833d06a6053456c803d014605f201ec093067a00f41a98ae7029a237c047804315b202e471a81370022004c29b8109089e262c50683d1025d00f61a980bd11be024c19e8ad901320cd4198832b000e030c09983d1014617c41b28737012600f42768335089e3ab42198095023e0402099c09901260cf401e8155000e030c02d84ff026a0cc405c8245118e237c1a9808f017a2b640998ead1bfa02542da8197131e28cc512822f025d04ce0aa8135066202e412288df06a6023c56c8ae515260c34097c19310f9030e0498099042a0554195827111be2b6405c83311c66091409783d1106212b44cd8253130902f61a988df011e138c195817b02aa02f40c584e906623a4c09940bd8086283446f8ad9017213a427183310656016c1f1898b048a063c71989c307a202f2021c8df01260cf405c85db0662010c06181b5036e24f40a68557048a225a0dbc1b511be030c0218093067a02e42ed83310aa61564448814d048906d612f80c283670c4c2e741378126026410a8afe818713a405c83e315b2237c04780430bb6246448e855501862c140aa80990126085409b8aff032715c42b986b8826f176c48c808f06562a642c48573152a22a42f4826c8187010c46f80b90bb613a419883e3048e06d2021c0e7012602e427684e9066a010c0c980c3002238d40068013026e046c1f180bb036606dc29b84fb11be26ec1198a5e836f1d94394887d0db220ca0d9c0430326003456c88df07a20e120c9c193160906c626683130b25064e27d819309d202e41ee817d81260cf404c80b9066223bc122830d056d04de06188ba8213024c01e84ed09d20dec20e8355087d010e021817a81831f2440a812311c1011e24b81448087024c073804700860424060813300b638cc0aa8099026e0854097c3310172091446f84e306561014138817d130a27b4097822f13a505f605c84e907c6237c56c817d071d04de19880b9048a13a41f188df01262b64271832b07a2261411c840504e20e3c09b84ac82670cc405c8155048a13a41f188df026628d40d8819782d6065c21c88e2832f1fdc2aa881702461f2a0b5c8710f32048c3f5413382aa04d42ef83310172091427483e311be024c19e8099007a13fc2da816b026615ec51a83310172091427483e3032e06c40d74197866202e412284e907c6237c56c8aff032e15642ab83ad1249065e13c8817024a1f2a099c2cd02660cc405c824511be13a41f1816b15b2026401e8335065606cc4cd8e5307a207640d781970a6d06ce19880b9048a13a41f18099007a06c40d7853706c6065c0ec41b1817213a41f188df01262b6404c83d1014617c41c341af835e1e62099c0b909d20f8c46f8ad9144a28cc1a8898f045e04cc7094199845e384a0aac093067a053604c8198818302e427483e311be2b6427180c114721284221814d00ba27d40b68781102a205c40c81270aaa200c10987ea829b26ec05c8ad9088613a427184a114720f8c46f83310656091455082e702d608bc09c812910e104e63bd87ed024e1fa209ac23901250426198810902f604e409a4137885220c4099413589d20cc42dd81371d2504ce214882c821313a41988e93008605ec060c8df15b202e4274833100c2016c550824507c602dc22189bb13ea02f611787eb0e5202ae040807f0d71010e0738093067a138c195818f0316016c05e8043026604d42dd800709d20cc41a980c103ce02ac0a840c189d20cc40088150808702f407384e30656062c0c7805b01260cf405c80c10186010c0038e351176004c0d88353110220dc0aa40438182039c271832b0316063c02d8093067a054c06080bd01ce138c195818f09da0cd408d8a07008604244c0800d0365010e04c809301862bcc02188df066a1dd43b785210b120e543b18b0303fe)) (q (ReplayFast.packedGroup 6 0x1e14182819f0eb600dc2a884ef066606442e486e10afa044615c85af059d02be0ce80a90f6e068438482b5016902a605a80370aa206840cd80a90d9a048c38b82f3082e065c1908139059e119404a86d302761b6c36e8f251dfa0c04088810f029e007c0574301816a02a4091819b03421c5c36682f3082e065c01b85510da6025409d86dd0ad60c0c3fa8301100200ac01a87e509da14742fe8306882f066c05a80a902461c9a179c1a1033602d405481230e2e0abe1418306832f02d405486cd032e119412082ce832f066c05a80a902461b3417982af057220040cb82ce85e7066c05a80a905d206442be86e105e6105c3698592882f02a417480370aa2136c2e4809485e706840cd80b50152048c38b82b588320c1a054c1a10e7e02a414188e68153025447385d505e6068439f819f0eda066c40280b5006e15442778333032202a416785b1056a14742fe86c50afa0abc0cb820685e70bcc4754313883217fc2fe4307833606743eb812310410b3e05a82cf11d1025605a819b033a0252167c19b033a1b52103c0b50336067446c87fd024a1ec20d9c50f0d3905de29d852a82e30ca4135851704e105be2de85c6816309240d0819b07ce02c201bc037016b066c0ce81470b7628da058c0a10106271201bc16f033a02c401b81290342066c09386fd0f0e106414185d9033e1d3c27783330f16102425382eb060e05c423280b482e3066c0cf819d0e9e13bc0c88593055e0ae43be86cb0f1105be058819d0336130c20440b58b5e1e2201bc1a1033600dc38880b502d3106440340b581621b6412086e308ca06440cd819d006e1dfc25480b50812130c35286d10dd20ae42d581690ade172a0b4c19b006e02c436c819d0efe09043718465016a12a40c884090986201c35280930b7620742c48b00816b066c01b85d5101500de0b481a1033a02c409287030f721064141819b0812174c05a84c50db2064404985bb094e2be458085550aa616243ca87b515e200dc37182b908ca17142c9403783420674381870512fe00dc01a87b30a5e1e3a0b4c1a1033a02c409287030f721064141819b0812174c05a84c50db213bc19981910ade173c37386e90ad605a428e8093094e1a9423285b10dc502d60ce819b06261022058c0b50162239a086c4cd036502c60cf80b50eda090447482cf033a1edc0d0873f033620140c8820701530a0c23282b905e602a40bb817502e20c8c34f8f11021902a617984b108320a0c23282b90b2613740b9816f0bde02c40a780a8859f02d40cd8805033a175410342b583362014185819711b102d60cd86cd0b86048c05a84651046090627783330b5d04e60cd8301032e200205ac19b0b86048c0ce81390fca102436682b50342066c091871704fe00d417481910ba60c1c2d38323029e1a7c05a8419104104e60cd85c302461b3409c82af05722004411819789de1b2a09cc19b033a04e418384088273170c09181a103361c5c09c8283104104e62e181230e5a06840cd871705d21b3427781910cca0c8c792869f082e204409c8197104504e62e181230336064439682e91042164432c857d0dc2170c17481230336067419786d3104a04ec2d185550ff604e40d5824104060b3a20bc037082e04440a780b48e5b066c393c5d910411c8e2a484fe8b8706742e187da8b4f00d413f85a70221170e0cd819d0f0a0c1436682eb0e461f6415c84650b7606740cd8af90812066c0ce8785099a17540d0870903221f5c14184190b86164a391c6cd09de0ccc2dd85b115f206740d0870903361f5c2a9855501821e6c382897f006e00d43e1852f0f211c162758705073e0f92382c1a1065e067c02c81f9048d1b8e0cd819d101204943dd40938336067404946d9833606740cf8753024a1d72086c0b1029e043236ac7d90246208a369c12309622092366c19b033a067c3b081230eb5024e049880a8d9312dc0b246bb85aa0a2234bc22b03491a5616280d30d1b11cc08f466784ba0752328c4b71d2503f607e84d703150da62a683688c970b1c2d842638a8e098c11246359d660cac39e46299c4a082a312c2970511188e1ca837a8c430004758417d82fa031a30ec00b0dd9184624a84208c130a2415d828a8bdb138475085ed06ed079e0a6842103ce107a302c22b1c1206a430486348b3314441c985988bf708cc0d245f380b217a6029800b03f9177e275869d09fe14041f245db8342066c04e45d189de06840cf805100b200341d145cd8342066c1f9809c8b8f07742c245bd944e0e0c4aa45b58336067c30845b382ae05fc31486208b4f3c9433245a589de139428c845a8b4300a44d045998a0614d22cac28501fd0e261c4838112cd15ee16b85b88af30afc0eb457385860aec0eb457185aa028a2acc05b030615b40a18557896e054229bc39b06f114b614382f5051514ae280874c8a430cb415d81c103761424122445d857211940878f1b0165116622e84e108b1147e19e833f09aa100227ec33b067a13bc1d144f188d2114a276c2bd039607fa0c3c4f10516061c18c818d089a13b2278c31d061a0634276c4d3084113a6237846706f508f611e80a289c7065475044c980be0fcc1e144c78a32085475084bf88d20ea225ec5170ccd12b61e883b285570aac0ec44818c1a19da23dc1d706360aec01e43578016118c16282bf06ae) (ReplayFast.packedGroup 6 0x3661428421083e03640a3814900b60c32371c2fd02a11b7617e83ca882b0afc36e430f857610541878e428abb157410446e181ba39c407146df859a0a2236ec46d1dcd1b6e069811a8db30a94154818a86270c4c20f436980263a3a141c2a503a5079614181e4806b0da401a46d585421b4414346d38516391c14446d185460b1407f445988b2115c234837886d3127c25a83688d9b050c18e828a8963026c258809e844b091c2a0822482cb12ec0b246c58552074a35fc31b0145079e27c81e70789079623381e486570cac74146a5879e0eca195c3650656107a343c4d101710e1e741836108ce0e1a332c24d04a6351a329c5010ca5196606a83dc897f146425f4653867e1c8a13dc54904f511ee282847a8c6b0d0472f44158a961052315c00d0c5514de0318536855f144415742638a22098a301c33f1ded013628c804c835700fc20c416d82da01740d542ed8a260bb22ffc33d06b117f672584e71d2517be2a081588bb3002c0e045d780ba088a23dc00308f508e602f83f3047112fe087839b03e6002425f4575867e3c2a1d6c3f31d4105d61d6825f03d605d229bc5490a6d05d60ba80a28a4f15d4293447b8a2611ea25fc1d508be0152026c3fb0aee013425f83788bab0e641bb45d3879e2eaa2e7c49d005917361e7822b0821172e1e78b9086230c440d241c7834a071c10445538cee1a3c2a9423986f208e475045c984be172211cc12307e608e426445c9875a213c0f581d703820c6c2b980a28b8b0fec0874553879a154a23dc71903da070423d81be8b87005c59545bd8ae600f22d8c019004a2d120d5c25d03550ae62a282b88b5736bc2808db08b4f13cc176850c8abb38f42ae45a3879e2f522b8c5710875164e1488591884e12022c7c22d041112061e784808afb109c62b4571879a15522b5c3f90171156e31b85558cea382c2a9c55b068d14de24c83c4899b08cc266452f80322c5a266c3d3029e13341a543d987b20d2a176c2ed04c501362bb83fb04ce0e3c25e8195009a0de2295c31b04d5057e0af80e086330c640c545258d0e036a290cd770a0235e2276c3811ae113761e984819c1212041a544db8bee18da26cc22f0415133635f8076898708cc76544b189b2062a257c1df0d2d12ae1178e04894f08ac75444a585221812251cd3704662e9a23bc01d004e2cb2235c1ff037511960138c7a887b08b4314443b845a18dc3278653034910de14681a6883307540ec82bd0401105e029805106fe076c2c243118622157220ac2e10445102608c805087b31494339431f863e062a1abc2a103b1046608c811b08ee0152191c4d110190bb608781f303ae02bc1764321858a11b4725431388ce10fa188c6030c650c3e18d803c86170c54185430789e60c1a185c317069d0c1e22284e9083907960f283c6860b137c270843e860313d42db42f3857e046a175c41d05d61082178c19f033a0372176c36d08150bae259843e859f11141cb810c85730fc41e3863507850ad61278c1a855f0e5c224837a850712cc25c83c48503111c20e427f85c20a2213dc49302e6079e0f383c684e712cc05c426387360dea12dc2df0511090621e84e7087508e619583c6846b109c5f242119c9639342368374840f037472880e4836f0c542b841358a2204d20d8c1eb06ad06ae188834e832f0af4290417584b60a020b9c549036d05b602e823882d308bc104413b80ba08d209cc341082903f618e80fc82530174131412380be1732088c5191d41043e2888536821b14641bd40c180c209ca05ac33b04f502be23586ca8153142c3fc4095867a39b2049c573050d00de14582f5053900d625284df094500b60cd819d016a102405480b5005a00d4093819b033e0674094874f08ca068437e85d7006e15440c884c30f16129c17585c90dbe1a9420c8786806b02a405a802d0db20ae423285d7034206440ce80af098a049438187b90506106401a810d012900d601680b5012600b405a80af024a067436c81a10e0600d43c7802b021e1e543dc84190506131405482b908ca175c01b855106660644253831309ba030428e857d04020bb40d587ae821f00b405a810d0342067401680b5015e049438187b908320a0c36c810f0125030605480b5005a1b6423281a1033a02bc09287030f7210642eb84c5032213742f780370aa20c4c28e82b901821e3c1418173061e0c2c05987a3040e00ac276410f815211940c885d7057202d40cd819d05e206c4204410d894e024a060c03504fe025604a84dd0bde02ca057c1a103361c440b480b5005a066c0ce840909861dfc25480a90db211942eb80370aa2064435286df0276024a054c0b5005a02a4093819b024a090440440a9805a02d4120819b033a1b8c0948788805b02d40d0819d01521edc38482af005902560b681751e02043a016c0af033a02a40d08709018200b404a80b2805b067c0ce875b034200b43844095833a02a43db809505d617540cd8785060a067c3ad84ef0666064434f8111064503062dd819b033a02d409180a9012a12ac3ea84af01821e140d087090dd600dc27784e509d60ca403c816d00fe020450e87a90fa204342038271080a16d415b821107b210dc4dc80a706b225fa086c0a9033a066c3c280b5081202bc3db80370aa215bc086858f060d048e04a819d01521edc17585d50336))))) (q (q (q (ReplayFast.packedGroup 6 0x21ca395c4e509d6018430184a08e27152c10b85b8835b13bc0d0819f035a0e9234ec5130d3917ce19981a1033e17ca384c06302851c062da8ac68ac30004272819b033a13ac0168143093905061e8824d028102060d0819b0ac20204380806f0e1e021439247018342066c0ce8701010a1bf2040c19b033a01b4040806b0ef51586383806b0ac11c1e0d0819d0e5601bc383400589ca066c0ce84eb000a0d0424d81448d8316242ae416f80b60512075c6c101d605bc12f86df803225ea360c0eb04f228621e3c517078d19e64e08019129d092e28c824a81d703ac2e7ca7f00522b1a2d8c02114d9169617184970059168600c89668acb0ca43694563804229a22b0c19b033a1e9c03f8782882316844ca40eb865e03ac1224383867a3922075c16f07060df4075833d0496145457e437d89ca0cbc275832906f90e0e075833d02de0cbc2b0841107051586075833d02de0cbc0108a7b0823145420844418a2a0f1a208c245078f14ec40f43bb8342066c1fd809c870706840cd832904da27ac096c05b013503ae19e816f09ca0cbc2758329070603ac02d8245025a207c29e837d85ce1284016412d877605bc1138237070603ac02d81a103360ca42b7826d01420cbc122837d0a120004199819f09f20dbc1b986d3055a014c210841d059a0a1c23c84230aca0a341e4812d082216c4509412d93fa288c0968998877705bc1c180eb00b606840cd83290ade09b4050832f048a0df450c802514e10df619e84e503360cbc2758329033e16d4080849d06e600b412582e681d703ac1be438381d60ca42b7826d0342066c04d837d939a00944e0836b8b6a2782125c53d103d03ae07585b5048f008453840eb865213942b7824700f2101413683330336067c156824b0ed21fc444e80eb1431091e199832f0652091a125c3ed15ad091e12982571ca508ee41d82088427380436f820a839b109c4de41ad80a207cc1d1417189ca066c0ce84eb028a050c172849a82df0cbc11f407b89ca13ac10980610b9d00d603d81ad00ca0cfc1a184eb047613940d0819b065e067c0b7803502e200b42d4820f0496040404d82470ac60dac20381cd10ad0dae1b98856849706840cd809b0496273401289c08497008400f8a0a82e301ec0d68065067e001c0b8816f035a00d411383c900121cfc0d0819f049601640ed81a50c6e19d4213834a84970dfc1a386770c5e3aa20e6c3330a2a143c0fe85d082e30d0c275807b047606b41db8035147601942ed8021139100d60b7807b035a153419f834309d608ec27781a103360cbc09d82470ac600d44e48857012a05c42898517148e0e8c2e88a4f14aa0fbc0e6824a806b0d0c275807b04760cbc0b781ad067e091c2b1854d079200d40b8c1a1033604ec2728857012a145c2034035865e0cfc03282470a9a13941e380c106fa09e401a8857012a144c2d285d1083a076c1dd81ce82df01ec0d6854d067e0d0c275823b044e0f240d0819b065e05c41238563088205bc09d836b0342066c09d8857012a144c1c18585068e078c33985f50ac105be0b7854d0cf2048427284eb06fa127a33cc49300362a0a2b0c9ad0cfe278a220c1ad02e20edc03d81ad00ca06840cd8561027611044a745618342066c4ad8021013a253a220c3430882131c01189668883153419f85130bbd0dae00b89c882df089c1b580c102de005c4e2416f8342066c091813b02dd0eee14684230e9505be510895502de287a1b5c0c112a90d164ec801f141d08c614682f0835b0d0c27583de82e301ec0168213041e0d0c275823b044e0cbc12385630b52066c1a183c90342026c3018015056606b4016819b0686180c00a81a101360cfc710841f02e106b627781ad06860f9c0ce84eb033e03842118435084211041b98383136a25ec1a286710ce619e42fa836b0cfe27620d6c4e50a22143c20341718686180c00a84ef06660674275819f086a03841428e8503a61c244f0407b8686066c0ce832f09d60ca412283df0ac201ec1db83b9005a05143a3407b8342066c1dd8001013a0cbc11f81ad00f609142b084eb06860f7c277874f0e2605c4360851907520e0c11889ee8d8313bc19986c08e9f0eec00081a10336027403d8709139a006c4a74709802e00844ad43bb89d60d0c1ef833f065e09142b08329000e1c241dd802d0e8f16dc1734713867e207a118c1a1033608c2360c511074a1b0203dc4eb06860f7c1e4871300f501f61fb826c80f713bc2758343087e0cbc11f825f0016089c0d0819b0652067c3a3874f06fe0d1c33985f500a207e41d1812304d6109c3a98995139a01d403d807d0fe51d4e0918021130601dc0a7870913891d3e005874d8342067c029474784be1cfe199832f065227e40108029137a048c5004713865e08dc11f4389887e107a1c1c38912e20e0c55f42318fde08c439880850e2508c60d0819b04611cee27281a10336026c04e826707fd105e0d0819f082d1ce61498286839f073c143472d85160c5c0c086c502263a12393c3cf1c1d046e236811a8e47004c15881c288bf117c02c47198842107c23384d508b51c5e238841c88db11b4239841c8db711cc36d471188d237aa18ec5051db5062618e810303111c2619f8ed4851f002c147413182620632382c31505591c0e28581be8dd73a6c40d46e98bea181a373c5190b91) (q (ReplayFast.packedGroup 6 0x92471686a4839b08ac07389c90032253c12f802513990506073819b033e1d9407487ea825b06840ce874510ee01a43e2400584060df400281a103360f9c0a08e13045e04b42728401080a272422089e6832306740cf875100d61d92092c08301ce06bc4c18125004e26820bdc02701cd049610181a10336048c1be89a501e7016c040809d013611e43b3408381ce0b340c8808301e6007c4c140f3859a00b4079819100fe020c23c812502f62b6c1e781af139208dc0e68e0e835f007c073417b81ce05de00f89d4824b0b34016847901e605ec000872b032201fc041812501d60a2c144834109de0684194819f035e26744ea8aa7045607841d983b50e8e0f441f383eb0a56072c1388aad1546085402881770751078614685dd0d0906be14689b900fe11e4073822b035218dc70586a5003e2772092c12501cd0646166802d02f6139427584a100be05fe073801f13e505ee166819b033a050c27284eb005a12840b7c0e7003e27cc09180271595049600f89d08217009c54540f3805a13940cd819d09d6127c384849a81df039c0cd819f01de03cc3af40f784560822073c003143102c616686288157076c1bf808e814f140442b407f8336067403f4083833606740414085894e08ac363408380b6050a03fc49500c6051203ec0030ac901ee19981a1033e17a40ff403b88661072018c1a1033604ec199832900060ab4017c2e10515000e27284eb00060304017873f004200a401d807b05c200c4016894f12ce176c1f985b5093900ee39f8021005e00ec1bf8003000201743a6894e80f71c04574403389ca13ac19f8341093900c600182e1051200ec1bf8333065e0a3c3a6402f807609e40d0819f005600c4019802f003a006c37a8a690336067c07f85b5067a00ec1bf8279000603042728333034213ac0fd81ff0a2214141bc8e5f093e00b414288c1056613fc00082190a8e21a201dc07d0b6a00ec4f0807d067a000c02e807b000d00ee00b803a80fb09e401d8741003629a201dc03b0e822b1a01dc5b5007601ec1b58279048d01ee000819b033e04042da833d0006068427585db01360db41b989b502461584107821902f613fc1ad83de8077067c0cd81010b6a0cf400180c109ca06842758603000e127402e807b005a085c4bd874d0c560db41ef8752800700ec13c8003082100ee00185b51351000e03e84ef09ca06840cd84eb0652067c01d810104f201fc001809b04da0eec2298341083e0d6407b8006800701f4016827900fe066c0cf80ff050a040400184ef09ca0ccc0d084eb00021d3402882f103fa0e6c1cf83888103066c0ce816e80ff25ec00d8a7e807702c401d894f04f2006c4e6403b8162000c1c580eb00fa039c19981a1033606440ce832f0652067c13c826b03f600ec4a28e5312be28fc0ee80a70e421bfc37a870d0e3a1c6c25482ef024a131413a82550b6605fc08586168077000c19980b104f207ec194826b010601fc1c580eb00fa00b416681a1033e020451d8957005209340538a470e3a1be401d81e107261cc2040c1a103360674115820b0c9e19242fb88390102256c12687250fce1e4c03580aa810308ac27281a10336067c05380810cfe19ec38786f70e36021412683c90e0e29cc01d8401072605ea058c07f00060ccc0d0819f001a1d34028839f04f207f2041c38b13ba09e42d8407f80060e2c075807d005a0b340d084eb06520f7c13c826b010602c403f83e709fa06bc5478a6d12d6105c52541af879e06ba27ec1a1150e29944b18a43082f093404041af866607ec0d081af1476255c51f824d014e1cca0d7c33303420cbc19481411ca6257c0ee80a70e3d05061158e1281630ccc0fd84eb07be03ac4a789c9139a27444ee89d5045607741e7883281070ca413c826b09d60e2c1ef800301d601f401682cd0342066c0ce8083139227444ee89d5045617341e784170e52217c0d78e13000205140584083833e066c1c58101065209e413584eb07be03ac272807f07ce147c20084050b6a0db42f9817714e22b3c54d814115c1000e13c8595071603ac03e802d059a13bc0d0819b09d60ca40cf800301fe002c3a6805103f2040414f837f0e2213f40ed83a3000e0a142da81c31cae020c03c806704d60b8c03f89b8810726a40d0819b13de02841248a7f0392190431f86751c02020c1068a8e810710e455940038b2a13bc0cd819d00fa020c0a2800306ce08dc27284eb033e04041c4c38908a5020e1c580eb00fa00b4199819b033e000407f8285038606ec28281fe80070e2c075807d06660df42b1800303fe0c040de400386520e2c1be859501d613940d0819b09d614140e1800100061d2c1ef826d0136101404185b50ea726a403f89e08e9f28040a789a08e97143c7204595871603ac009850b0386158e03e802d0336067c2ca438b8ac601f40168329065e018c1c541e183ba0784527456380fa00b4194832f033606740a2838b86120b9a03ec1a103360ca413c874b0e9e017c04d807d0139020e2b189d88103029c115872480ff06840cd819d01020e2c03f885f00d21e9203fc07f0106204a3a7c27914fe00844f7474b84f213940cd819d09d61c0424e849b1d6a016c3a5474788f21d1a3a5ca71004227823a3c3b3076a0f9c04047018e021d06014873f84f229fa0bdc1a1033a05ec3e0874100d2) (ReplayFast.packedGroup 6 0x134c26b842082d7044c080414183de01ea091c4d5024504d620e8323084104ce1a08136825f0e6c02a412d8a9208e2001c003083904ae145828706160bd403d400380060caa092c0030b79048e00183868217000c35f41098006079207ac00303cd03ce001830e81df000c39140eb800611ea074c0030ad5039e001827a8187000c15c40c1800606da05fc003047902e600182b08133000c04c403d800600f2056c003026902ae00181328147000c097408380060422040c003017d01fe00180c280fb000c05c407b8006028a037c00309e63a84268841d060e09ca036c01306d21414741840b08e20b1c2d74069857e047a01ac003001a0e54227837706f613cc01a8e83098205342158686808f136c33f403589e60dbc1b040318a1602b2016c507107d000e073802700062b1a002c511026d000e0cf8003034218ac36f80e68007000c0028ab3006a13ac1f284f3008e159a001c031000a066c0ce802d00c605141db807f000613bc27281a1013a01a422b8ea080d3039c013801f13b1011e018800509d600ce29f83e4805b00c419f8005008e01a429f802d0a22177a016c031008e048c016837f00da1d34019406d8062011c0918033005a0dfc07380470342067c02c800b0012076c03d8215003e001401883b7008e048c55983c9137a272445386370cea0d2c211841f13c100b655980e700da00c40028047024600d41e4819d033e01f4037800b0012007c1a3802d130626f4339814f0bea186c03b822b13a20adc1668e23025611e407a80e90b521d64388875480fb00c40238123006501be0738031000a011c0918ab30792067c23181db00de007c1a38025137a19dc4e6862f04be229c016406f833e00c400280470246118c0ed8ab30792039c012801f068e273433b825f0c5e272411881a680db00c4073804702460302034c00509d60f92023c00509d60f94023817b01ce16845598005006a13bc0d0819f00d6002c1d18052808f05ec0348a470b9e039c018806d03b62b2c2d080470ba101b655989a101ce00141e481a1033e173c0368a8b0d2e08ac31b85850bee00641bf807712ce014c004874e80db000c0d0819b02760d12035c00b063901a603e80e68067020c073403189d60f7c002402d81ce007c4e4400581ce00b40bb802d010200b400280e70342067c0d789d5006203ac019899d01d201a4036806b00de1bda036c1a1033a067c034875100da1bca019c02d00662672016c1af005901f60138a26805b0014016807d0002017c4f08549000613940d0819f09260cdc1df80ab080e0db402986788157124c1f8871880fb039c002802d02e6278409180271575011e2898652805b00b4023898d00fa011c199832f06521cdc00284ef09d610fc3f0407d800a16940554047800a066c0ce807d01de0184023817081df039c016800500fa00c4060407d81ce03ac019807d01d201a2055c0ab000901f603e802d000a0f3c51585a5015713bc0cd819d09d6067c21a80df00023ad203ec02d000a13bc275807d079e28ac21f87e1159d01f600280e700fa00c4075806901d200ce019812480d306740cf80690ead01f60738005005a007c0cd819d138a01f4055806105ca050a055c0e701d627440128019139a253c12f8069139203a4115812480d306840cf876500d21bea03ec0e7033606740cf878101d21d5a019c1a103360674019878100d21c52019c1a103360674037806d0df900b600280e7066606841978329033e009400c80f3006203ac08580ef059a00b44ca894b04be2644144828d053a002410d805100a6108c055402d80622a6c166819b033a0f3c0b58121005a00cc0738019004e08ac117807d025a259c4ab824b12e904b612f8a588217068407580e7003200940cf8a8f134a25ac536825f149608ac09280e9025903be00280f3006203ac073802501de265453083cf028208ac1178a3b02de29da077c1a1000a03cc01880e7003213bc0cd84eb0216026c04e873b04920f9c07783cf1332252c71784791352107c2ff843e81df092407380190342066c0cf80ef1172257c1d886850c7a0d1c1bf805903961ffc074876a82170014079803101d6039c00c810b04be252c4af83cf028208bc4ba816f8a7a1182085c00501e600c407580e70032042c4a5895f12ae0f3c11581408217000400280f3006204840d0819f00a2014c0ed81f306fe06b4026800106660cbc194810b132226b40b786310c6e180433a85290b2e0d220b7c8a7034e08c44c3410b879e0d1c33886730cee180470085e30c5e042c51f8a55149e0ec4293820c82170004199832f0652067c34b81a7051a0a4437089fe81e7039c00f8019004a06840cf89cd129e277412f89c901e60004028805303b60dfc4c183cf0b260d1c4de867705e218bc21b40f381ce007c01289cd0032253c01389d9067a260c12f89c90b260d644de40838032007c4a74005810600141be817f0342066c09d80e7004a2a0a060c01f1389001600280c1153d020e002817f0246020c07381a1033604ec085408382fe048c2e74005800a080c04181a1033605bc1be8aa7035e03cc4ea412d83221bda092c1a1033606743f5877b00d61c3a040c0e70246009c5514005810604940b781af15b6080c1be80eb079e050404083b1025a1a3c00285e50dad02060d0819b07ce073404080a108f2))) (q (q (ReplayFast.packedGroup 6 0x10740bd842083bb14441cb837a81eb018c24a80f4808f077402340e5803e006458d40df81ca084406f41bf864206fa294c233045a2eca197c48b065d0fc61f885150a8a15fa266cd571af2345467084cd18ad08461628210872f0e5c03e452790c21922112c31b062a0c94112821c89fb07a403d421386963b3c339828d042500e632786490bee19d441c8075068e00e40d244f783523b3c31b84231c161a4c20f44eb89ea16e224dc4f504c30b742dc41e184c200f40f085d6863305bc18c448f85a60bec10f42239ce601ea0ddc23d03750226279849d054a02240ea849b04462ee427a82d3091d088e22f8551027a022424e822309ea09ec5f1422385120b345d2845f09e607540ed8119845a2252044c49d01120a9423a8be28113117c2a8813d09ee0224003800d0b4e022427a849d054a0a8401e828504460a34124845f0aa204f4255811917062e1422f8355845a1a840d44279970e09e45c54089893a072c15082a509560144044829900f504660138bca811300040448118827b127415084f3109e04f414b810a827b0d5409e8288817b003c05e445f97be0e2e0d084f709e613d440f8ba4834306845ec431f811602da0d0c31f09d6068420f844b088a01f42428be283432f7c18f84eb04e2108c27e8b950a3e0534218811b170206840128bae83430a442838bc109e6024c152838b06fe06841138538871713cc1bc852708be0e2a293c141036a14e228fc44b088a01f227ec31f04e213be5ca8019162513ae037831e89d30a2414586d305760c9414e41778916120c0bb841c82bf0a64218815e863f0c7c5e584ab004e2e5218fcbaf00522f2a098c2d300f503761458287059a0a340d388470c65021e089831f00ae021c0fe8327058604c406e44e589ee3b7a028c0010112014224cc2d70b750df600082e30c5a14dc24c837d0291036620f828b0512052406c86dc89bf018c07340e3800213dc14d80e305121bac06e44db8aaa076c32781d5049203da26bc3cf0ab61a5a262c1db04920e2a255c2a9093912a6115866c893f19dc3c6449d89e60792024c2c9009107ee15e81fa82fb18340a7817c808f0f4c11980470bf5126e0a081d4882f105c143448f843e01fc144412b845e1572049c093025511ee1e884aa88eb1a0c1438471854201ea230c36900f60a541518286878b0f141edc3db00f9116600e802916790fd61fa807c88ab0e44222837a87db139c078438787da00941c343ed87da2fa400d8b1487db008400f83ec88a70b242bc43ed802e2ca21c3c01f00322c62180c4f31d4211642678300869b0fb41c3424d849a0392066c4b5019a128210ccb7b0456301a0fdc1cb03f5083e107834d043105ee25984e902f502e605c828888830a9c396443788de195221ac2db0d9903be28580ee882f0b0c73f441180161b9a203c2d30c49100600585c887f30fec39e420f88de083a198c51306610fae154810282a70cec0a943df814610821eec31700790f5e25a84cf00f90eee1a4848f00f90ede34785e50d0a20e4116866c8753133c22d84e7094103ce01780f304fd092e03082df0496088a126c24d08390e8e00487428187017c061439f858a1b6a1c5c51903a901b60fc839f00d90e26288821a863f044c1c2409d813a0c7c04f438784a61abc377880e81671a7c05943858002014a1bec2fd0cb10dce15481e486df19cc2f187ac86670ccc3bb41e583ca0a1a019c0630916137c09c8033078107660ec857303c10dae281819086d30a64341436187a608cc32b834a86b7017c0734353889e01a420e43498842107c1a2c44b066f10bc03e4333853602e605c8286865f120c03e432b888e04540814329822603fa191c4690839054610b856d05f20542190c385048902f6185829b063a0a2414380bd040d0c7614d80f886230d043a5430f8c4a01ea185c2a10e710bd6149803c80ab07cc02a404380be010a178c42105df107475084d1096613a403e42e5817e0812165c4750b5d0ae628182630bd617c408784670972135403e40eb8a0a03ac72e40b9862a070c0e082bd0171015628981d506760e7c0068055000e022604480b6856f0f3c35e411b823611cc1798e9885670f4c117855e851f0b84144828f05150a062168280828b12541eb8063086610ac03e81450297135c30841458296051417c83dc85630f4c1a942af817606ba147c2bb056e115401e427b850a16e20ebc51903ad09e61e685ca84eb11e4372427387a608cc44f4271889e01ba135c4870c85097e21987e084ab32fc2278dac82c7058c06f424d8642037a037c06f084104262108109083d092e14486090079091e0308ebf01e6096a11ec2bd00f508de16e85c0846310bc20f421b8a0638642cc82cb0d461aa210cc3a507f217b20c6c4d30319085e3108eaa841f12e403e41ff83fe07bc6b48233176107fe68f8b9f045e344a0f7c22d04562f1a0f3cc0f0cca34d20f2c1d90ae60a2c0f0c2f5062e01ea0e6c23307a2162418841b78a2e0d5a0d7c3fb032a15da092c0130a3207540eb83690e060c6c09241ad89ea13e435341a19d9206a20c4c1890319067e2be8d56833b08ac5d5419b9ae60f3c6ad4191802210cc001417f89a217b20bdc11109a201f20bbc42b00f901a6080810508e601a20b9c183020105c62888ead0982113c05682af09a204d4243807c82df) (ReplayFast.packedGroup 6 0x113c242848d083a079c21f44cd8a0e0642248cdab02e232f2224c1710b2e2cd4596839116550e4e5ac817116610dd62888393015610ac1ba439998aa0ae46294307886602aa0c4c4c1089e044c0b5848d031101be037838282d7113c0b5406f860e01bc225807c86fb141c2f8435f83be375a0d9c54303650d76283835c867f008461b4005867a0012061c0f7178900e6184803906be0e6466b403986fa0cfc1be835b00720df41478ce1172e1524248822b0186112467a83b319e112460148ce886fb0e641be80390612009463a437d80520e6401c85a1092613042cc433f867e0df4755439980c60cfc1be800681070e6404144498a2208e21afc0391a51086616e828a83fb124c71f4039805200e20f3c449022a0dc2093c01b163d01960938076808f13c402c4039808e0c240f385150a2200e402f8065043207f201cc5150a920a3c01c835f0992086610c851a86bf077c19f83c906be2f5c6bd8697045618dc2fb8e0518de0d641dcc01b16d90d7e10c835f06c20ecc115801b161d0d8600d8b4c86bf15240218491096a0fcc03e839906ee112415b8025076608ac5c642b7804a326210cc0210432306a01cc5110a2a0cfc5e98dd91aee08ac70b8039079213240fec021186100e632785f71c0a31ac1ac815316d200e46cb41e7861236d2023c549067e13fc184858503fa011c5e281fd0b0a147418480470b56140c6c882b7033f0d841f84047825a0d7c090828f0a02140c28e856f038a079c6ab852104de306c5d9824307a614a442f83b9033e17fc0238b4c833f067c26643b987720de4087837f0b8e2d321afc5010a06080c2b0835f004230cc6128b7b06c3167c2ce83608b0b07f418485851b5e0adc1d9822b17891616096858500420a3c60d4585825a0084618821984320eca2a0cbd307e308ac1afc5bd03510c26249830883fb07f41f8812d06be146e0108c3486bf04b41f882ef004200945fb41fd83fa36d215bc28f1ac907f61ad8129804230a208dc07f19ed03ce01a86b70236179c73981fc80ff340403f835f056e03cc094448f9cd601ea094c48f0a2e161417081290a81123e2ca851b09f200bc13f8e6b03a20a84247807a8b2b146466f40f3856e03cc02e80211805161628b851519b50ade2ca8cd900fe13e427982b719ca00a46738cdf1cd6007459d800d000610ac5cc822b01620a8405185bf05ae01ea15bc59519b20d7c03f8cef19f20e04672858519be145c67f83e9056e2e622c2c38103be2e6411583cf0b091656676807f0a32337c03f835f19b214546728cff19f216941d9454180462ff21afc07f0a22144c2ca8cec85e700a467642c78b5e1b2c16382868277132c05d80fd027501fe1af82f300fd0c7e11581a885e70dcc0138c7880ff33b41af807f06e633dc63c85a700a7079422a833b001a048c1ca800705e6085418f805286df0d1405542ab86de036a03fccf700fe34020d5c13b04ba017433381ab000d02662a0825d00ba0aac19a809880ff0d7c66c8ce719de01fc67d839109f6339203fcce719de01fc6728b990b970f3c27bc22b09ee167c10945c9890a190a2d8c02718ed01fe29e80f305c209fc735871303aa01fc10f45a780322cea1d9c1df0bc2385a1afccdf07663402118c5a706bd048e01d81230c460c1c22583d704610d7e00884331c7e10741d48447089a12840a684b706be191c1d345a7807610cc71f814d083a112c250402d867600b21d9c5b119de33642e48cf919ee0e7419d8cfb076633942d38e5e8767077c1168b99039a0f441db889519fe0ecc16685430cd5048e0068623072a048c1bc45c999b216c467b8503067604cc0c88e410c6a33ec6258cff19ca093c116858f0c9220e475445bd8c32385a1cec33b0a0e27ea078c39d01e116d61e785548b6316c468045b3844e06a22d8cce719de336466f8cf70b6233942d386348b63337c1a0839119f614f427f85a780520094676827118f116961158b988b430084600459980422ffa106c61f041908de051823687230f341db822d0ef2084a1bdc39106f5165e31a82e109361b4a2cac02919bd02c6143828b051a02c2228c395010d04c616c8130857b002c0fc810f063e04ba043c69b010e0af40fe40878bfe0024462832908a2021a199c00f06650d8e0f5836307ba074a2bfc05d01e515f6397807a87230e441bc457981d20dda177c44f05de13022b9c30510190afe1438289062a0ab415e82bf0d310e761ce807c88e708ac314405182820034003807b03a60b14028441b88e611bc0294391888a03a21b8c189020106961e8822f034a18dc44a85f71c1601dc09383b285eb127427f42b59d0e0bd212bc56507e6017c20d83c081bf0c5c136403b802210cc01d835f072a00441c884330896113c1af836d06e20d2403e84b701bd079e2b781e704ae0ad2191c46f0645134e03484d309810dd6217834507be0eec09a8374872310ac1c8830706b915962b284c8807f00fc05d456b8086159627c83ac8ac711141a2832f083d15862b08bd5045634922b0c22f0a522e822afc05f065e01f4234c14d07810fb6006846908ce0fb22aec00d072a0d7c0a680f08ab7381462f45478c9e17dc70245458176027229bc24f0d8114ae2888132846308c403e44b5899212d4021449f885e121420f439780fa028c226842084231a3c24f417b8a32)) (q (ReplayFast.packedGroup 6 0x206227841d0312108c1778515098215fc6ae8bb708f21c9a038ccb7018a03545e581df03ce00e408d81290b9612bc11581a5026e18c40588895003617dc30a8df7053e0b340e4828904920a345b080710b920a041cb4071845603740a782170c0a01c407e80fb0846029420f819501361214040838481bb316c0c68c6281ab00146db40c5848e04a2032c087025200e46da833d00ca046c75580c50c5a0b8c02d81830ada3ad424480d50dc50196094820d010e08ec6da8065018b33141fd8301070501960028ddb17b2077c0028129038a12bc11581370c6218cc44a85f70c16006c0588df71c020b3414f81c90512092414680651b3a03146388451055e2db2062c14f00e203140528107035e18ac5b640658b0a0f3c03240878072021c08d81e70072021c08d80050476093c3168ebf051a0a7c19f81df039218ec41c81a6810f021c0ef80dd0485062626084850311090e1218087041a04a41238311056e0d842bf8bb886c3006c0948005062215fc0ef81c5039a0d8464e8b2b0b26324c079c50701e50d86094857f089e130420e847908461c9c5a880351abd0c462bf8bb90afe327c2bf844f04e2130420e819108f2108c3938d5e856f15fc62c42478afe35aa121c08703be037411dc1290afe35f2043c20d000a04a42bf8243010e36dc1278005038a08ec1238c4700362ccc5c785cb073232941e880f30a0e3322123cb8f0b960c1c652423b800a2f74260848508f2113c127822b04760f9c1bb8323072d021e0948005041a15fc121824f1b5e33040438c6b00362da45e9839907920f3c1e88d9706fa375a043cdaf049e07145e980f70c9e19d400d8b6908a2021c6cb837f0871090e6bb8c9b1ace113c260841d08f2108c00d8bb5169e00d43938d58841b083409480391b5a090c6e942178842107423c84231c46187c302420d842e00e4094857f1aea077c06ec24f01ba0a7c0e4863b0c7e20e4700820d034d085e01c80051b9d068627986b6818706841c14005800a091c00281e70185035e75580d7042d054610b84bb02a1067e1cd837a8187030c0cf80050252016c0a9419f8186067c094800500b609f4281833b0c5a1d2c08e828d003607bc0128b0683df0fc40128b36833f04a4002805b018609f41b040c381861f4c0618005025200e400d805b169a2d94587822b05c60f3c0cf40c38052030c002812900b60adc2ff846103de00945c441ef80b617fc1718d911aca0f3c0f742b78186001409482b70252001408e802517190ade08e82b7004a328a15bc11d05c6016c1e782b703df08ac0cfc585026e11e42fb870b0291030e01c8129000a00a4061411d85c618b402d81830ab20bf475a40c38c5a2f3c1468da70b8a35bc1f88dc6800b04a42bf80290186140c0028311032200e41ba811b023a067c2d2824f00362c9458680f70c9220e4253419f80362d2a08ec3750a060c440cf85eb084607bc08e836b094a2f2208ec11d07920dd4127802507260e645c48291031a0d545e343998456151c07b439386ea14820f7c5eb0846140c0c8837506862ec41cc814f0522032c0128607192a17d40c68e071b75067e28183431ac6149c2ca81ee800b00a400240658456019410540058072046c061819f0726140c19d874b0772006c5ad8b4d161e1ad4002824f04560f9c5b583d10d710e4e281833b057204746b283c9178a08ac5e2874b1b66385c012864f196217dc230855a833f369c15c81ee826f193c31b84a8818700a409b8393018600e4214819e8893006c5ab44298036144429581c5004a11221c9c0c3038f006c5b741378186006c5b040c3833e04a406181c70b8a043c1cd826307ce0dec2bf813686f714441bd41378a220cf46ab8d9b177a08ac12786b907a204dc6cc41c79b26030e094857f033e04a406185110736098c0e3837b86f611142428371858e16dc27a8530838f043c1f3851106e200142b081c70d1e154c2d183b086e314445d98005079e35e42aa85290c6e10a42cf81a8818700e408d819f004a030c2878db5026607fc1b881c70422172c5e341c78c5e17940e340c38072067c01280c30726172c5e5439382360dc65d8859306e1030e01c811b1aca36cc658824f08c2317c5e280c3079e08ac2a34371992a11841b8419f8072067c0f7c01b004a07ba121c57704aa37220f7c39316c9067e094857f007204a42d585a1033e143c2e28da7026636a412181ef07c22f0c1e988810b36084a0cfc0390b7a067c6e380250921067e19e8511026e171c012819f0b4d171e5e78025015a2e2a2dec0391b5916ae6b78d63015a009464b45a19b2a363c05685a08b4f37146d480ad19751186089818108c1169600d8b5e8b43009465082b9195d166600d8b588b2b363c19d8503023a1d2c5e183c91b5608ac70286691c2d161635286850d1e20e42a0c5e50951149e6d3819118b90dae6d9836b18c914866da836b18cd146e29380f689e3305c60d80ad17d50dc662a8c5702e2311219fc2471aee18b4146854084fb0cec31c4129804200e4094811b186e079e24b82e30b7506360068507093e000c0c4c42b072d04a6014801b025101a6260844f091a10741b880690d1a0c9c0c6412980422c840f3833f00420484094818909e1079e27d833f03ce00341a08121007209f20f3c021067e048461481e709e300945fc41e78982) (ReplayFast.packedGroup 6 0x1ea11cc505061607b42d785328183146418581e501820a9418741ad9c0e17e42a9407180a60b7c12d826b029201c2049c05300ba097404986d9013504e6029805d03de15fc210841d05e212cc27c81ad026a12841bb816f114205fa04ec05300ba0fcc2a685a9008606b4245809d027202ea0a1c2df0da6182474081428357014c28c825d083103f6029833d0a32024c33381ab02020a940a0814901f9089600a874282bb014c13584310c86151425b80010499037e029826b0862190c25b824d00020384145831901be026a070c41501fa038414a82ad0636026a0a4c05b090e0b540ae814883bb144423881e481230a0427440598a320242021c04300a5013e1cd810f04c6144402981e503e60cc425f804f00b1010e02f853f008506be28c81af0201063e1ad8d54809b014c28c804d0202017c1f9848308d10136029833d0a320794026810105420a9403d81dd090a126209cc05300ba09f42a684c9096a0f92021c05307e604e4021409b8176026a0a5c053021614441f983ad0896157a091c0110245010e021848b065e151422285d48203147c17840dd8a7e08e2048c3cf09ae13141cc405981220162029c053029605dc0c780dd089e09c42608101083a0ccc24182ce81bb0894620801f01ba008464742258612014a06ec053031e0c2415b80dd044a2fea06ec18f056e007c06e408386ee122c04142bd88a6392a029c053185a008415e80531ba90af60298d45031e0956397830b091d05de2b181770841063e15e82551881052e0c38e8102961254260818e857b008415e82551aa90c0624a806302110af612a851906e6091a12ac30904aa113c0bd8053057a0954227817b00a600846a2425580a6095418082bd857a30ba180c01f197d0956029836702f630b400f825485fb18d417084ea85970b2c29942bd82523032092c51903ca049415284fc828f051c14540bd86660af409e80bc856f04f42084147861a051a0ddc72f06660a6c284849b04fe09140dd428184be0c54156832d05cd097e143852d053a0c9c17341a1884215cc20e4171850e1c1414441238b92097c2198e3f083a09340b184450ca20cb47254069886606840914053856e0a04029844f0e9201a2029c05302e22fe2176c50b0321014e012805283770a6c00781bb050d01a60c3844f04e201a42608101083a0ccc24282cf88da10fa15ec33305361ddc00784f504e20a1c18a82ad065a3a440cb800f053606b437042b78502014c0e5817118110ad614685b2850305c462041dd8a1a153c27f416b889e1304080841d08da2034175816b02fd05c601080528217139c270844503b9034e00c8b50815b00645ba405381a614640f282a1054a0a04029872f09fa042c0ea40538502034c0bd844500a614f405185b680df09ec10640538502034c28c806f05de13ec0568171056e007c15a8053184e308c1c88c08856f2fe46428cd3193e08b41a642b5803e0892056c0d30a320bbc0568c3b003e332a157c01916ad0a7e203807a80df034c1408543053e0b5c2df848500dd0a7e28c81e505420a9403d428181a614641778c41048f007c66a422580322c820b8c51905de30fc00f8cd081a73554069817100d234fa069cd55067a08940b8844f09f211f40c3810108da10741a183ab05d60344069827f00cd089617781718502323a079c44f083a13044068231006a091a030c2df04b6018406b86d301b20a5c2ab843481cb065c15640d785be3b1411286d280d3113c13880350e92064403440ad815a0394282851103da0b3c06b853281cb02b406a851105de0e1a06ac33d00160af400340ad8a3a05c414f82ed015a03540728be7002e2c9a072c0d505da03ca06ac2ed07560dd405680e5055e0ad412580d4856b039417680ad06ce13ec2e184f0855f14ac0568cd081cb0bb41d58375056a0abc17684fb01c90ad6295801f187d0abe1258019003e2c7214fc51d02e214ac1d58375015a14441408c8b191a31ec2cb839119110a0600f8c10849f10ac19b424b8a3215c2123c44f09a5090e18e844081af035c2d6423b856a0a2209ec5090279085e215834481271464049420f8a7e0f12106ce6b08e907c6237820e82ff133c0bf417589ca05d20f7c341000d077e2a8838a83af12e421b41cb83460012065c291084e032a0d6cec504960c6c291414386820b7c030825b1d82050c17e847e82e306b46a681ad075605c4648801f182506b628c8373035a333400f8c3c835f06bc0a68538835f06d411f41ad8a3207940bd8445035e0b1c0e5836d0d9e0db428c81ad0b01072e28c858307aa072c27a8532835f05ec22583ab080a06ba0e4c895045a08ac22f41af8a32043c1b98cd5003e0064591418d990a00645a04151888a041e1dd8487069103ce00f852e81bb2ce400b8bf881af16bc36581f103ad03563618b2c818b05a464140c3800a34a2043c41b01160dda040c323074d01c6304829c800b0094002406581ae0542002c029041a021c0328005025201c40408ccb01aa030c5c983f90aee0c8c1b78b868187035409480c50722030c5c940d583be04a400281e7018a00e408d81c50b9612bc11581a50c66225400d8e01059a03dc1448249051a037406a81ee81bb150c28a83fb0b0d03566548ccf060e03ca062c57f193d020603882ef0a2a04a4227841d031202045f085cb1b45)))) (q (q (ReplayFast.packedGroup 6 0x11ec685882b08f2388c1668412806f0aa401b828b065614b416680491cd605043628249117238bc1e783cd08f220ac5d14049855214b414583ab015a0b9c740831703020a0c0258049089a0ffc05040bd814e346200acd23017a005404b40bd802a34a41ad8063804e321a019c495083e1084233845b09aa00ca00ac0151a4500de1d1818305521b5401b80f8802b005469480bd00c6061c06680c101a30aa407c86d50a5a0ca414e40cd8046302a031c06301ea039c1b980aa817b0054694835b01560d0402f835900ca02f200ac015003a2cfa060c0390046301200acd29014e005422c8373055203e407a818700961b5407f84470d2a047c0aa80ac817b0d6c1548086802b0d0402f800706b6019400a8459015b0aa407c828b0a5a0a5412182e680cb0d0424a8065083d02ae0148d0e814f029c0148d0c814f027469480a3004e3212051c33b01f20aa4255852d03220a741938050813b00745a040978046009c5f34093804600a46024091803a009c593408b80521192043c25f0515020e21583de80b3125420f842108ce018c217814500b1018629f805f07ea0f6c1e1405987ea0f02029c54b02d9013e0028bbd04962f52022c045087500d61e78519006901360068395000a0cf4086821509aa0fb40038457012e022c1a780fb0c550116705862680871624095403589b6135a002c053000a113c20e803507e6159403081f106ed00d6002844f083a014c19e8035009a00d400282ef0a22113c20e84210086016201ac005089e108420e84b30086014c01a8045009d0186002844f00a60fcc2b580830ac90166079817f10190116002844f00a60cf47558173022a01142bc404f901a06140b5404d8306016c068835280870c24021804d0396348c027801b16cd0136002844f0612010c0bd8d448087010c02c804f009a0014227841d0846108423c872700362c4a02cc043009a00140e5844f083a108c21084790e4e2e92026c005089e10740bd8423084211e43938bae80870014227841d031205ec021804d0892013e0298005089e10740c48271067a002c0038333010d0136002844f02f610740c48d3e808734fc0e58d1880771cd42e940058076014c2bf8cd5000a014c01d805d03de004c1c4804f035615fc026403b800a00ec285801301720a5c092804f008501360128d548077013c0028177009a001401d8151012100ee002805900760184246848500fa10ac0554059800a014c027851902f611542258349042e0f5c277818d08f2028c02c8cd501a602b41db84ac81231074215810680e3079c6aa403b80760242034c23f0409018620f821708410166076835d00020db42a2404f80a600140bb855d072a10bc21580e9042e0dda01dc053000a05dc0c8815300d200ec71f850700b6048c066400580a60014288810b05e2112c02c805d013a013c03880c10a0a018412d4071800a1444178851f0896013c02c80710126010e021826c809f00140a5804f014e08dc6a240a7800a052c06a805900a6013c02e80d700fe0cf428880a7013a02f406f8025190a31245ca81ad19a1037e6868baf18a206b46a740bd9956009469f409d867a0014288805900a60174178851f0896042c218864304d60d6416384b70a8a024c070836d050e0a2c298829505b213d40f080bb096101660028059013a144405e810b04720abc136409d8a22042c11c81e704ad016604e8059055a071405e822500a5016605e80050296013405e826d00a602f404e8015000a052c3a1807f04fa13bc0c680df00b2327a06fc3cf09ee034a05ec09d00a6001428882f10a3e042c06a839b009e067c163809109d2052416d82230815027600280530a220bc428f844b021602740ae83fb01be079415282bd02be077204ec00500a61444178851f0c8611e40a580bd067a043c1cd804f06b200242e283e701160afc097828d03b602740728d751a462f441f88dd281cb0ed43428839034e06ba04ecd3b175e34346a284d71a7d0016072804301ca001404e813901fa030413640fd80a615fc0d58d5481cb0394029800500ba07bc04e81390afe002c07e81431aaa098c0da8237804a32fa0dac09d00a601740f7800b00fe0b3c0128c850b263122072c053000a15fc02e833d0d120d640d582d4800b03940028043804a006c59c4005800a02f416f81b5049a08dc02141b585be0adc00280e504da1464185817b03ca0a94222844b00f60a5c0da807d098e0a240a6853907ce0b34140804d09de0f3c66a8e13045e02b216fc00501ca095413642b784fa039600282b701ca0b561578d54859f00945ca4225844a0242140cb510032327a026cb67003232fa002c005009a0a0415682af804a3352156c1cb035d0a060298d0d1a762ebc2e5818f831e3512002cd19009a34fc0028da480b30164624427d855e32aa136cc8f00322d22131c025195506be0128c84809b06bc026413b8afe3552060c053067a187428c80c10275096e2a2836d058e14c212bc0530a220bc428f80d50a0a042c1c18485017616ec1b882dd06320db413680a0849b184411bc44b088a014c1f9855e8087014c210841d0342120c12b804307c90396029800b03de06ec0728237083a021e1758323010d08de00584f301720a4c27c872f088a040611b807a81cb014c005833d0e5e187408084850b760b7407282870526) (q (ReplayFast.packedGroup 6 0x314063807d019e31545be8c6118ba318c0708c64819f0014014802b0026142c07e830901720a3400184231796382430385f51b5a36ec23d8d6a80fb00ac00980fd061207bc03e8066818f00ac009850b01fa0c2401480b9051a000c2118005018a01b463380c71c12006c06f8607020e2d2a063c01b161902be29e80130a1602e41498297000610ac080407d8026142c05c8293052e000c215842f00fa038c03d402b805613ec014802b015e0d0400586ed000a008461540af8052033a015c02b000a00a46b5402b800a00ac1794095842217e423d402b818a0014014810301fa1cbc0498c6700560014010807306b630a2039c0051b5900ae04a8427018a00ac085814f079e120439380210696103c012828d08f219cc33b8287084203a42fa860d015e05347028073018e1f34114840d08b9042e0028bca820f2d742fa847a820700a400d800516c1033e00280ce81fb00a404840f5884e1372079c0290f7d03c6153821881271b2404940ed883e0c1406040e986261082073c1a1000a039c1d4841e81cf0c1440680c081c709a41fe858281c308bc1e8853680d7002c0fc832100d503361e48e048003000407340c5818a038419981bb000a0d04014835901c6044c0128cb8818b03840028341001e033437680c4819b06ec07083330eee0a6c1438315038a003c282819701d20b9c1a08eab019903a617b846a80bb045c273805c81cb14fc18040d781ae1b82070c1bb1bc5037e014859881af17f410340d38cea382c1e782750d49011e1e6804681a338fc24685c9086607f400880f0819f006c5b140cd80423102062c021018903261158bda818b00a4093403b868600ea060c005075d02b6185829e814b001438c4045804e0112051c1b10095023e0168d08805f068c017402d805a012a028c33b00a1013e0278c08811b05a471e82b280bb10b40b1404f80960084686404b805e028c604402f80ba028c06080a318820314051802f0a2e0dcc5fc402f80ba0d0405180c5030e00bc101804b015a2fe2025c02f018a017402580a3000a124c0aa8549014a1c641df842316f2023c5f6402f80ba028c062804b030e033c06b80d3019a007401780c917d6034458d402f819a013c017808d055218bc1088bf4819314f4064404f97d600dc02740d797e2032c60c40d397da032c60a40cf89260a3c0528bea819b001460b8bef01970aa401740c980de00ba025c0a31882028c062805d03ce061c0258bf8818b017405180270187001461440c183ce310205ec1db039102b615480f90daa03fc296829d00ce033a052c37309f216da051c0230145019603282868147028c048805c814701740f38187003e001465b82a901f21b5400b852d053a0ca45b04095800a364a048c0051b85023e11583c904250236017827f05fa0b842a581d10119012e05182a90956012c36a80ff0322111c08f408d856a087a03ac51706e5017602e8023186d0196145828d059a10f202ecc371b6a14641b9801f198d014e1e88198809f307461080ad183d013600e8b1480870f4c12980428093130c1084045803e006458f4035829e032a019c065006500b66f1802d0a3204b402980450aa214f41ce80951b9234a46ce845f006a35f2023c3cf08bd01160228de3005a14640968053008e01246bc8dc51b3200d40274049808a011c6f1802d00a601246ab80530a3204b46b78529176616d431b81a9051a0832024c047008a378c0168519025a37241258d9c808f00b40648090808b00b46f180531afa00b46f180470a3204b402680491a5201145b583730032330a022c22d1bc600b428c812d009a032421d86630bee01745b48b0f16da0f44022807500860f9c0528249032a044202ecde3005a1464096804d0876382c11686631bb6078c33e81190c660b34700858f049202ec27183e7076a11e42dd40499bc600b428c812d1b91011e28c821a805b00b412e805d1c86378a016c047017a36d46f1808d0a2e00b41c784bd054a099c69481db036e36746ed838100f60da43418c71051a109c04740479afa36d40138cc71bc639ac024865f01f20b3416b828d008e11cc00e8b0e817b03046da851706e602f2060cd7d1b6a01246ef822d01620aa405ec027198d02362a184bd071e39ac280823d041a0bec2b340478552050403d81d3058a1b540818185011a011a056c3cd055502ae221815b0f5902460488d26814f145c016409d85f2081a01fc03f0ae901260248d1a8133017412e809909f2144c0ac8221066a0b6403d82a106a2105c0e9409980ba09742658357054a01ec169828905f6087204bc2cb0a6900fe28b805f07ee099c04f803f03a9024e0b2841e812334a4002856f00ff3484031c0150122018c04b80630092005403f818701260aa436a828b0a5a0b6403d407f9d8a0aa4049406380c60054055805d00fd02462bf8093002a0b842bf865f012d012600a8d2f005e01240138c7e80930aa4024407f80fe17bc12e809902621b1416181ce80ff0aa412e84cb09f2064a024c0c31a11005669680151a2d00de2898372802b00540118c08802b005469480a7006e022c04880630092009c63e4049804e2e0c1e787ad0d0a1a3c31e85e501b632041988513026609240624037802a0fa41d58d2906ce02f404e80370156079c03f802917360f3c3d686850d1619bc3078461189a) (ReplayFast.packedGroup 6 0x13c02d849f000a014402b8083011601a606a808e80af013c283819100b602bc04982c51ce614f408a8069001a000c02b823f03ae15a2034c04f00a2031424f806880ff00140404069810603ca028c04f0a0e064402d8069015e024c15d828d0c120b3424f8115000a029c03f80510106040c07080dc820711cc27740e1803a2d4206ec115000a2f2c2398d6a818b072c08b409f839604540138baf013e3222057c53d0af5024e02785070322016c03d8069864a0c9c73580f1053a05c202dc0af009f14f41a0804f103e038402780dd00d2016c012810b0126314406283cf1a8a124c41540c5884e0d2c66f8677021e2d22049c04f004a2eba02dc04f02161cbc06e8093018a39ac002802500d2016c0768479092635145d78727084e0444627406980d214f41a0804f103e038673580e080d3013c01280051a7a009c645805b003a2d0a027c11500d2040c0928103009e0454002801b0052344a027c12d0206013c03480051a0e063c069810c820701a4096812f039604540818d3a825f01a40e58d3e825b04bc096811500362e72097c1cb025b01a45d740a5814a13441ff4069825a14f408a806f0a5a01a2096c3410a7a01bc17a412b822a355400d8d8c825337941588b72824f099403d406189160182092cd0500363442091c01b0b960e445d5411d800a0ea4052411982de062a08bc0051a85045604c8029013202b40e58090815b0264012804f0afe34ba04cc099022a02b415282d90515026604c8114820f041c28281ed0a26025a083c505020d04566a480051a86008c09d8c10822714941d84111804e310a083c1e90a26041a02ec00b00990026004805c81e70d9c07940d78a92035a087c5f902f901e619682450779011601281cb00c5005e03c8023008a005c597408f811e0014683410d821a00740138b4900b6323a086cbaf1a1a008c09b8c110afe34ea085c62d1d7e14f413d4107858214ca079c0f3004e1aaa082c01d161502c611580b08207172c1848d44820308bc1e880ce81f7008c60840f586123552074c4a3045a067204fc291013d032e006809e819308bc22140c387d21af205bc13d01d1028e18582a901f20d8c145406782f20a2a026c0b90616013447881eb0d8a0f7411d404d861607ac074829b016d00f60008c40800f0b7416b84fc8003000402580f4800303d400384df007a001c0808005009a07ac074800108c60e7c0aa4007800e030c0138bf8800f0404065840109f203a406483410016001c0f580a308c6019c3a4849701f60d8c2e040cb800a30a400e8b20807b061c01e40c98202152c064800501960132080c0051852009c2558bf8809b01140268bee80d71cbc199813d019900f6735830b095603e432f831d055200f41b1806a81eb3044075c025025103a60f585d881c700fc02540e186160b9206ec509066501060208d3281070e5c223808280d703fc08287a1058a01aa06bc35b01d6012a066c30b001e0a6c06b402f834600bc1ad802c8073009401c40c981921a4447840c9814605d205bc0b7081102fe284830b017e23c2041c0830839026604c804a813f08ac0d486050c6e108c2fb80cd06c901060128d13039635b2010c2330155006e07080d50042035407080c900360354070800501c60fcc08780f5045603a406e837906fe017c2ba8137008219d404f834704920f4c1af851a81eb072c0028bda81c7035407080e3045603a40e58005026e16d46e540e983960014288851501e9038e06a800517b1032606a80e101d2072c0028d9f01c6001415c81cb019203d607a8ddc8193001406440f583960ecc6f040e981aa006c07040e381c600860e580050041038e00281cb07f2006c1ca8d9e8037006c00281cb16e1038606a8025000a34a2010c021187103660e58de280c3017c0308483041d035606a8025039600a469040d58052370a067ce050dd23822035c2c90379016e28480cf01e215f2012c0d900b601ac01240c58a12033c03d80bf05ae0a5c17f406b8a12033c29e872f04c201ea015c293032e0a1a012c0d90056002c01280210aea30da012c05b09f60092023c50500d5009601280d901aa040a012c02b1afa00ac6e480250a1600ac06280d9008e3674638842719ee377c70186730bea11ec5ec404780160314015850b0482016c316838d037236741f0804701c2008411a40e190f22f6411780211865036601581c6804b009406c800b0386193414440df85ba3ada055c3d101550096083802501b20a5c01580c502c2038462b8d6f1af235dc5d98ce11af60f440a785890052359406f83e10f95038601281070056036414680e1018a038c6ca80df0052369a070c02b018a03840808bd901be03a42c880f481c331b46358c6f01c22dfa083c05b0706040e0158101805236d2012c0d90016016c01580c5005200840128101023a30da080ccb117e60cf475540e999e233cc0708cf481b3036402d83830056006c07440f59b2e36645de8d9b01c2355a074cb4d16d62d945b48b0f01c22db2071ccef1b8a31a407a8bce81b300ac06c40df8be21adc25c83e2816b02d432540d980521f72067c29303e901f6282829303ee070202dcde300570314015807d01fa0b8c3f084970e9203641e5805b028d031e16386a30e2d01f614b86ba805703f427d8029000a33b401580fd015e03f41848029000a))) (q (q (ReplayFast.packedGroup 6 0x16e427c81d480670024002800d1b7500c60048005001a36ec006801f000a370c1848d21179607346d6401f801a00146df4019801a00146c98005001a2f2c002802f001a006401e804b006237040028085003e32d2018c005005e0064025800d007a008400480310066021400f8cb2806700240028dbc806300140218db6803300340028dbf001a00146c9802f004200340028031003200cc1ad8dc28067003403940198012001406983cf0c9e1ac400c8db9019236f200cc5cb001200140198d1f00a202145ae8019196500ce0f383cf0b960014117821109b2110c2fc82cd1a3a33ac23d877718c100c60048005178e2f341ad8bc307222e7c0288085161a00645c4402f80420034013c01b022d008608a80051ad60036010800d009d008601d800d009600cc01082ed1b4900860198da50076003408a804b002600242858079000610ac026811f00220aa41f580ff00ce059a008ccd500322dda006c115007600840068015004e0d040088eab0aea08c2013c0350552015c0434015802601442ba850b0026000c217800900fe0f8c054400d8076005412a8063001a13cc27a849d09d615ec15082cd024e02f40ea400d8076008412a800900c6005401382a1005e0034100820d00de0a3427c81d504920d545ef831f0c3203da017c03b002a008412a8063004e000c10682850b761234127402780120a2c14382cd051a01942398bde804300ec0188015006601ac0318081001200846d0802700ea32b2010c02f00ba00240108027194d00860138b8719420084652408188ee002415480f905160a34166843d01010176154828b059a03e41468009087a368402e8bbe80d700ec019806a810300745aa406b80a200745ab40518012045400581eb027a06fa01dc06b00a200ec0198009002a35540c78d3f1a9e0bb4009850b0172314414680030846079c66f8101175d01ae028803b006600c400a8c1104a60fbc69f8d55022a09bc00280130a160c2420180b9116a02d4426405180760144030c0091a9d014601d80511a8a00c401d80631a9600845d7405180a200ee00d8014806300546f4801b1aa62f8402e802719a5005608a803b00c200540358d89004a045469d850b002604546c6830901720a5c73584fd0062089c00481151b0a35d40558bb880d700cc08a8d5e80c300ec08a80610346012c0048d8d01062ee46c2835b004235d2030c11500d6018401480fa80d734e40e58d8a80c3002408a8061005234dc010818e80c32e9c0e58bba807704546c04033807600cc5ee403b80c200cc040801d0046009c01e808b00760eac046806b17290236040801b031d00ee00d8381001202340358d450076030a046c343171609e4061406b80ea01ac584808516ed022e00d8bad162201d45c94081822a2ee2035c2a900c90186019800917bd00ce1a18009022a0004024806100d6012c03180330236015c0408dcd0b9635fa040c0490686002408a80771b06066c1558d7280ef012400485cb004e32ea019c009000a0d6c0198cfc80d701840248001001201ac67e80850b6101ae0f380490012379a030c02900920004004806103ce3542030c009022a338c00d8cdc809300041e98049045e01ac030834b07b219cc2c6858b0bea3804378807702d2136435782e904a20b4400e80b30cb901ae024801b045e0f4c0008061069619cc2fa8e010de201dc0b484d904ee0ba418182d10cb6184c011825880c308bc1e9859b084a109c04682b30d621acc2fb85e500ee136417483031cfa055a02ec2a906e6145c04280b100c5000602e864f0102018400480230002034c1ad8dd080bb0204030805d00d60124004808b04560214695408b8cc2082a040c05d00d6012403a8049003a0f4c030805d00d60024040864f0cea034c06d812901ae2d9a040c66109b101860308049001201740358de700eb04541b982a90146145c032801480d700d402e8049024200240138cd1004600f41ad8cbf0b960254642806b189101760248009003601746a285cb1a9e34341178095042231442f286810eed0176024801b00a301446aa40498052045469d80690686002408a8081009235fc0288d730336017408983e900ea360a024c069009201461ad804f80460002024c051010201a4014811501f20a34042804f04e6012427640858cbe0b5c078830b00f5020601b805080bb002408a80271939014608a8027193d013e03180751a05002602780090102006c6aa805100ba018600e8b76806b009c66a40098116014408a8015009e00246d284cd18e6013c040801b1aaa01445f18085059a009c14582a919a900260458051022a00540278081003635540258be30b9604dc6ea860b0a7e039402f8d010212007401a806116ee0024639408b809e020400d8d55068214ec053808b0a2e0f1c27f8da5007e077c6ea85cb1a5d023e08e813481170f1c025405d8a120172041c1151b11017605f805d03d609941414081809e01a608a8d8c80b705bc09f80c080af015c07c82a903061b44296807a80af0b6c7344051809e0242020c115000a0102027c05b015e024c028820d050e0a8c02b804f0a0e01a4006819100b602bc0498051050e0a8c10683090216046c0e580c5013e0442034c0af0126014414382a3041a01a407980c480d3016c057809300a20a1c151820d00af022c002806880a3) (ReplayFast.packedGroup 5 0x3441e8800b18a2166c2ce80ce801f001c038400b8c8a1acc317854080070004001800b022a004401580df0af9000e00780130a1602e408a8009001e004c2858007000a0a340088191031e000c5d7842318a2079c5a48cdf1c12181c00e85f51a6611ec6a04011800e3552007c007001200140068d41003a2d1a006c0071a7e001c0028d43000e01245d74007800e000428b837303ce00d400381e70121001e000851706e6001c071804b04ce00340478582801b00042a180071e0e012a003c00d05420a94000851706e6004414480ef001e005401e803f097a001c07340158022000428b8373041a091a007c0b7019a003c04e4011801a0a94150829700f50036000851703c90006006800105160a1c008851303b1004600a81150256011469d8015025601140048d4f0022005409580451a8a005c1f4800105160b340298bae802f005409580451aa5004607a803901f9000600b800900320454000801b002a018c0e58d61177201246c3400180220eac0008015031e008c01e4011802a00a400c80150002004400080191a7e00046a28015002e018c00481228033005400b8063022a006400d81cb1b19006600a801700c600040068503032204546aa830903ce046c6288d3b052200745a480cb175d005e0068505002e004c03e80b9052e01ec000800d002e01b400a82a701e5005e0008025001a002408a8d3f008e0054004801d020a01245a340118012045469b8d3100922e9a000c00d006e0044144805b054a0a8400c804b00f61aec1068005018e009c00f800103e607ec010833907fe017c04d4001802e012c00a8089005e046c0008da4805f13d4006805f021200cc1974011822a0a14013801f002213ac6c640278542003400c804b054a00dc28980050a060154018401185420a9400c807b018e0a64142801500c6007c2758da5001a00dc07680150022005c20583a101120cbc03b401183e6004200fc2a1001a144c04b81f3003d0056013800d002a144c0f24027801a00542898005054200bc0f98027012d00ce191840a805f003400a82a10032012c15280370a260014017850300631a7404b81fb017600c408c84b10042017c05240318012045402c81e70a9d005e0068005002e102a017c005001a00541508513003e009e27a806f1b85008605d80a0803f031c0068531000a005a00cc1070019005e19183a4802b009c020400d801a008400d8117003e0064009850b001a001400a803d1b8602140268016802b007c00a8018803f00140068db7003e00bc019803103b600840068009022a00140ff8dc306122f2c01d86490d5a110c1e88dac8077082c10482cd0492)) (q (ReplayFast.packedGroup 2 0x3524000c0050002000c0758068800b006c001c0070002001407d8d428003000c0008025022a345c00081cb00d2000e00d8001800e018408a80071a76001c0018d0d000e063c0038d5500060eac007811b000e003400081b300122ebc5a48d4b03c60692004c00d000e000c1d5800f0236045400480e9175e) (ReplayFast.packedGroup 1 0x28003000e000401640078346001c004800104aa378a004c007000200946a44007800234a2002c01b000a000404c80d9015900160008d7c8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26194 : (runProg 6 (evenMask 217) (s26194,get4 s26194 0) p26194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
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
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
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
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h58 h70 h73 h88 h89 h104 h120 h122 h123 h126 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u59 := (R u58 (R u57 (R u49 Z2895 49) 57) 58)
  have u61 := (R u58 (R u57 (R u49 Z2898 49) 57) 58)
  have u41 := (R u58 (R u57 (R u49 Z2901 49) 57) 58)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s26194 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5253,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1041 u88 88),Z6198,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z2025 u104 104),(R Z7075 u41 41),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3397⟩,⟨⟨Z309,(R Z5479 u126 126),Z309,Z309⟩,⟨(R u32 Z1219 32),(R (R Z6444 u59 59) u123 123),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2318 u41 41) u61 61),Z7314,(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,Z3658⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5771,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1573 32),(R Z6698 u61 61),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2549 113),(R (R (R Z7488 u59 59) u61 61) u123 123),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z4754⟩,⟨⟨Z749,(R Z6028 u61 61),Z749,Z749⟩,⟨Z1821,(R (R (R Z6915 u59 59) u70 70) u123 123),Z1821,Z1821⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7676 u59 59) u123 123),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,Z5064⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z5303 u120 120),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R Z1091 u81 81),Z6298,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z2135 u73 73) u121 121),Z7114,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3451⟩,⟨⟨(R Z351 u67 67),(R Z5538 u120 120),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u89 Z1388 89),(R Z6492 u61 61),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2345,Z7354,Z2345,Z2345⟩,Z3760⟩,⟨⟨Z618,(R (R Z5816 u126 126) u127 127),Z618,Z618⟩,⟨(R u32 Z1628 32),(R (R Z6746 u59 59) u123 123),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2646,(R (R Z7537 u59 59) u123 123),Z2646,Z2646⟩,Z4794⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6066 u70 70),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1864,(R (R Z6952 u41 41) u70 70),Z1864,Z1864⟩,⟨(R u58 Z2958 58),(R Z7762 u61 61),(R u58 Z2958 58),(R u58 Z2958 58)⟩,(R Z5101 u127 127)⟩⟩,⟨⟨⟨Z180,Z5373,Z180,Z180⟩,⟨(R Z1143 u88 88),Z6356,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2189,(R (R (R Z7172 u59 59) u61 61) u123 123),Z2189,Z2189⟩,Z3505⟩,⟨⟨Z472,(R (R Z5582 u120 120) u126 126),Z472,Z472⟩,⟨(R u96 Z1446 96),Z6580,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2403 48),(R Z7377 u41 41),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3830⟩,⟨⟨Z664,(R (R (R Z5871 u120 120) u126 126) u127 127),Z664,Z664⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6804 u59 59) u123 123),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2714 113),Z7600,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4859⟩,⟨⟨(R Z933 u81 81),Z6106,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1919,(R (R (R Z6999 u59 59) u70 70) u123 123),Z1919,Z1919⟩,⟨(R (R Z3157 u121 121) u127 127),(R Z7793 u61 61),(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩,Z5148⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5423,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1188,Z6402,Z1188,Z1188⟩,⟨(R u48 Z2254 48),Z7259,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3614⟩,⟨⟨(R Z508 u73 73),Z5720,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u89 Z1510 89),(R Z6634 u41 41),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2473 112),(R Z7427 u41 41),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3879⟩,⟨⟨(R Z718 u70 70),Z5984,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1761,(R (R Z6854 u59 59) u123 123),Z1761,Z1761⟩,⟨Z2770,(R Z7651 u61 61),Z2770,Z2770⟩,Z4932⟩,⟨⟨Z999,(R Z6142 u41 41),Z999,Z999⟩,⟨(R (R Z1973 u70 70) u104 104),(R (R (R Z7032 u59 59) u70 70) u123 123),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z3322,(R (R Z7829 u41 41) u61 61),Z3322,Z3322⟩,(R (R Z5189 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5265,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z6240,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2032 48),(R (R Z7093 u59 59) u123 123),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3417⟩,⟨⟨Z329,(R Z5487 u127 127),Z329,Z329⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6456,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2331,Z7320,Z2331,Z2331⟩,Z3665⟩,⟨⟨Z567,Z5791,Z567,Z567⟩,⟨(R u32 Z1577 32),(R Z6717 u70 70),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2555 113),(R Z7494 u41 41),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4763⟩,⟨⟨Z772,(R Z6036 u70 70),Z772,Z772⟩,⟨Z1834,(R Z6923 u70 70),Z1834,Z1834⟩,⟨Z2841,(R (R Z7683 u59 59) u123 123),Z2841,Z2841⟩,Z5070⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R Z5307 u120 120),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1098,Z6316,Z1098,Z1098⟩,⟨(R Z2158 u41 41),(R (R Z7143 u59 59) u123 123),(R Z2158 u41 41),(R Z2158 u41 41)⟩,Z3460⟩,⟨⟨Z357,Z5556,Z357,Z357⟩,⟨(R u89 Z1400 89),Z6540,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2352 48),Z7358,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3764⟩,⟨⟨Z634,(R (R Z5837 u126 126) u127 127),Z634,Z634⟩,⟨(R u96 Z1646 96),Z6766,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7550 u41 41) u59 59) u123 123),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z4804⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6074 u41 41) u70 70),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1870 u104 104),(R Z6961 u70 70),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u58 Z3067 58),Z7771,(R u58 Z3067 58),(R u58 Z3067 58)⟩,Z5110⟩⟩,⟨⟨⟨Z184,(R Z5386 u120 120),Z184,Z184⟩,⟨Z1148,Z6368,Z1148,Z1148⟩,⟨Z2224,(R (R Z7186 u59 59) u123 123),Z2224,Z2224⟩,Z3517⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5608,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1456 96),(R (R Z6596 u59 59) u123 123),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2408 48),Z7383,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3858⟩,⟨⟨(R Z669 u73 73),(R (R Z5946 u59 59) u123 123),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6816 u59 59) u123 123),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2724 113),(R (R (R Z7616 u41 41) u59 59) u123 123),(R u113 Z2724 113),(R u113 Z2724 113)⟩,(R (R Z4900 u120 120) u127 127)⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6114,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1924,(R Z7005 u70 70),Z1924,Z1924⟩,⟨(R Z3182 u61 61),(R (R (R Z7801 u41 41) u59 59) u123 123),(R Z3182 u61 61),(R Z3182 u61 61)⟩,Z5160⟩⟩,⟨⟨⟨Z261,(R Z5430 u127 127),Z261,Z261⟩,⟨Z1194,Z6414,Z1194,Z1194⟩,⟨(R u112 Z2273 112),(R Z7265 u41 41),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3618⟩,⟨⟨(R u3 Z517 3),Z5744,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u32 Z1522 32),(R (R Z6650 u41 41) u61 61),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2479 112),(R Z7454 u41 41),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3885⟩,⟨⟨(R Z723 u70 70),Z5996,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1770,(R Z6863 u41 41),Z1770,Z1770⟩,⟨(R Z2783 u120 120),Z7655,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z4971⟩,⟨⟨Z1017,Z6152,Z1017,Z1017⟩,⟨Z1989,Z7055,Z1989,Z1989⟩,⟨Z3333,(R (R (R Z7851 u59 59) u61 61) u123 123),Z3333,Z3333⟩,Z5211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5272,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1071,Z6260,Z1071,Z1071⟩,⟨(R u48 Z2044 48),(R (R Z7105 u59 59) u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3433⟩,⟨⟨Z336,(R Z5503 u120 120),Z336,Z336⟩,⟨(R u58 Z1327 58),Z6464,(R u58 Z1327 58),(R u58 Z1327 58)⟩,⟨Z2335,(R Z7331 u61 61),Z2335,Z2335⟩,Z3672⟩,⟨⟨Z591,(R Z5800 u126 126),Z591,Z591⟩,⟨(R u32 Z1581 32),(R Z6727 u70 70),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2604 113),Z7502,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4773⟩,⟨⟨Z777,(R Z6046 u70 70),Z777,Z777⟩,⟨Z1846,(R Z6927 u70 70),Z1846,Z1846⟩,⟨Z2865,(R Z7734 u41 41),Z2865,Z2865⟩,Z5083⟩⟩,⟨⟨⟨(R u3 Z150 3),Z5313,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1113,Z6332,Z1113,Z1113⟩,⟨Z2169,(R Z7152 u41 41),Z2169,Z2169⟩,Z3489⟩,⟨⟨Z377,(R Z5562 u120 120),Z377,Z377⟩,⟨(R u32 Z1420 32),Z6556,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2364 48),(R Z7363 u41 41),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3816⟩,⟨⟨Z646,(R (R Z5852 u126 126) u127 127),Z646,Z646⟩,⟨(R u96 Z1651 96),Z6771,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2675 u120 120),Z7568,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z4816⟩,⟨⟨Z923,(R Z6084 u70 70),Z923,Z923⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6973 u70 70),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z3103 u123 123),(R Z7777 u41 41),(R Z3103 u123 123),(R Z3103 u123 123)⟩,Z5127⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z5399 u120 120),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1163,Z6380,Z1163,Z1163⟩,⟨Z2233,(R (R Z7225 u59 59) u123 123),Z2233,Z2233⟩,Z3525⟩,⟨⟨Z500,(R Z5647 u120 120),Z500,Z500⟩,⟨(R (R Z1489 u25 25) u61 61),Z6608,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u112 Z2429 112),(R (R Z7390 u59 59) u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3863⟩,⟨⟨Z679,Z5960,Z679,Z679⟩,⟨Z1751,(R (R Z6827 u59 59) u123 123),Z1751,Z1751⟩,⟨Z2734,(R Z7626 u61 61),Z2734,Z2734⟩,Z4906⟩,⟨⟨Z980,Z6122,Z980,Z980⟩,⟨Z1934,(R (R (R Z7014 u59 59) u70 70) u123 123),Z1934,Z1934⟩,⟨Z3264,(R (R Z7810 u59 59) u123 123),Z3264,Z3264⟩,Z5167⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5455,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1198 u88 88),(R Z6422 u41 41),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u112 Z2280 112),(R (R (R Z7276 u41 41) u59 59) u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3633⟩,⟨⟨Z522,(R (R Z5752 u126 126) u127 127),Z522,Z522⟩,⟨(R u32 Z1534 32),(R Z6670 u61 61),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 (R Z2487 u104 104) 112),(R Z7468 u41 41),(R u112 (R Z2487 u104 104) 112),(R u112 (R Z2487 u104 104) 112)⟩,(R (R Z4732 u126 126) u127 127)⟩,⟨⟨Z737,Z6006,Z737,Z737⟩,⟨Z1799,(R (R Z6868 u41 41) u61 61),Z1799,Z1799⟩,⟨Z2795,Z7661,Z2795,Z2795⟩,(R Z5027 u126 126)⟩,⟨⟨Z1024,(R (R Z6164 u59 59) u123 123),Z1024,Z1024⟩,⟨Z2015,Z7060,Z2015,Z2015⟩,Z3341,Z5227⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R Z5283 u126 126),(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1083,(R (R Z6286 u59 59) u123 123),Z1083,Z1083⟩,⟨(R u48 Z2050 48),Z7110,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3441⟩,⟨⟨Z346,(R (R Z5508 u126 126) u127 127),Z346,Z346⟩,⟨(R u89 Z1339 89),Z6480,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2341,(R Z7336 u41 41),Z2341,Z2341⟩,Z3716⟩,⟨⟨Z612,(R Z5811 u120 120),Z612,Z612⟩,⟨(R u96 Z1601 96),Z6735,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2617 113),(R (R Z7529 u59 59) u123 123),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4783 u127 127)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6054 u70 70),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1853,(R (R (R Z6944 u59 59) u70 70) u123 123),Z1853,Z1853⟩,⟨(R u58 (R u57 Z2950 57) 58),(R Z7749 u41 41),(R u58 (R u57 Z2950 57) 58),(R u58 (R u57 Z2950 57) 58)⟩,Z5093⟩⟩,⟨⟨⟨Z160,(R Z5336 u120 120),Z160,Z160⟩,⟨Z1121,(R Z6348 u61 61),Z1121,Z1121⟩,⟨(R Z2185 u122 122),(R (R Z7157 u41 41) u61 61),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3496⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z5571 u127 127),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u32 Z1432 32),Z6572,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2385 112),(R Z7369 u61 61),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3824⟩,⟨⟨Z653,(R (R Z5865 u120 120) u127 127),Z653,Z653⟩,⟨(R u96 (R Z1658 u88 88) 96),(R (R Z6777 u59 59) u123 123),(R u96 (R Z1658 u88 88) 96),(R u96 (R Z1658 u88 88) 96)⟩,⟨(R Z2680 u120 120),Z7574,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z4829⟩,⟨⟨Z927,(R (R Z6098 u61 61) u70 70),Z927,Z927⟩,⟨Z1901,(R (R (R Z6980 u59 59) u70 70) u123 123),Z1901,Z1901⟩,⟨(R (R (R Z3153 u121 121) u126 126) u127 127),(R Z7786 u61 61),(R (R (R Z3153 u121 121) u126 126) u127 127),(R (R (R Z3153 u121 121) u126 126) u127 127)⟩,(R Z5144 u120 120)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z5416 u127 127),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1173,(R (R Z6394 u59 59) u123 123),Z1173,Z1173⟩,⟨(R Z2239 u123 123),(R (R Z7236 u59 59) u123 123),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3589⟩,⟨⟨Z504,Z5658,Z504,Z504⟩,⟨(R u89 Z1503 89),(R (R Z6624 u59 59) u123 123),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2436 112),(R (R Z7409 u59 59) u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3875⟩,⟨⟨Z695,Z5976,Z695,Z695⟩,⟨Z1756,Z6848,Z1756,Z1756⟩,⟨Z2754,Z7646,Z2754,Z2754⟩,Z4915⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z6134,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1956,(R (R (R (R Z7020 u41 41) u59 59) u70 70) u123 123),Z1956,Z1956⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7819 u41 41),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5184⟩⟩,⟨⟨⟨Z300,Z5474,Z300,Z300⟩,⟨(R u32 Z1210 32),Z6432,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2295,(R (R Z7305 u59 59) u123 123),Z2295,Z2295⟩,Z3644⟩,⟨⟨Z545,(R Z5764 u120 120),Z545,Z545⟩,⟨(R u96 Z1548 96),(R Z6686 u61 61),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u113 Z2511 113),(R (R Z7477 u59 59) u123 123),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z4737⟩,⟨⟨Z741,Z6016,Z741,Z741⟩,⟨(R Z1814 u67 67),(R Z6885 u70 70),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7668 u41 41),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,(R (R Z5056 u126 126) u127 127)⟩,⟨⟨Z1031,Z6182,Z1031,Z1031⟩,⟨Z2021,(R (R Z7066 u59 59) u123 123),Z2021,Z2021⟩,Z3380,(R Z5234 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5259,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,Z6212,Z1042,Z1042⟩,⟨(R Z2026 u104 104),(R (R Z7080 u59 59) u123 123),(R Z2026 u104 104),(R Z2026 u104 104)⟩,Z3399⟩,⟨⟨Z310,(R Z5484 u120 120),Z310,Z310⟩,⟨(R u32 Z1221 32),(R Z6446 u61 61),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2326,Z7315,Z2326,Z2326⟩,Z3660⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z5784 u120 120) u126 126),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1574 32),(R Z6700 u61 61),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2551 113),Z7489,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4757⟩,⟨⟨Z761,(R Z6030 u70 70),Z761,Z761⟩,⟨Z1822,(R Z6918 u70 70),Z1822,Z1822⟩,⟨(R (R Z2837 u120 120) u127 127),Z7678,(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩,Z5065⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5304,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R Z1093 u81 81),Z6302,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2136,(R (R Z7116 u59 59) u123 123),Z2136,Z2136⟩,Z3452⟩,⟨⟨(R Z352 u67 67),(R Z5541 u127 127),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u89 Z1389 89),Z6534,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2346,(R Z7355 u41 41),Z2346,Z2346⟩,Z3761⟩,⟨⟨Z621,(R Z5832 u120 120),Z621,Z621⟩,⟨(R u32 Z1642 32),(R Z6747 u61 61),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2647,(R (R Z7544 u59 59) u123 123),Z2647,Z2647⟩,(R Z4798 u127 127)⟩,⟨⟨Z883,(R Z6068 u70 70),Z883,Z883⟩,⟨(R Z1865 u104 104),(R Z6954 u70 70),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u58 Z2959 58),(R (R Z7764 u59 59) u123 123),(R u58 Z2959 58),(R u58 Z2959 58)⟩,Z5104⟩⟩,⟨⟨⟨Z181,Z5374,Z181,Z181⟩,⟨(R (R Z1144 u70 70) u88 88),Z6362,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R Z2214 u59 59),Z7175,(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3512⟩,⟨⟨Z475,(R (R Z5583 u120 120) u127 127),Z475,Z475⟩,⟨(R u96 Z1450 96),Z6584,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2404 48),(R Z7378 u41 41),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3831⟩,⟨⟨(R Z665 u73 73),(R (R Z5872 u126 126) u127 127),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1712,Z6808,Z1712,Z1712⟩,⟨(R u113 Z2718 113),(R (R Z7603 u59 59) u123 123),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4860⟩,⟨⟨(R Z934 u81 81),Z6108,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1920,(R Z7001 u70 70),Z1920,Z1920⟩,⟨(R u58 Z3175 58),(R (R (R Z7796 u59 59) u61 61) u123 123),(R u58 Z3175 58),(R u58 Z3175 58)⟩,Z5152⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5426,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1190,Z6404,Z1190,Z1190⟩,⟨(R u48 Z2259 48),Z7260,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3615⟩,⟨⟨(R Z509 u73 73),(R Z5721 u120 120),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u89 Z1511 89),(R Z6636 u41 41),(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2475 112),Z7429,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3880⟩,⟨⟨(R Z719 u70 70),Z5990,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1762,(R Z6855 u61 61),Z1762,Z1762⟩,⟨Z2779,Z7652,Z2779,Z2779⟩,(R Z4950 u126 126)⟩,⟨⟨Z1005,Z6146,Z1005,Z1005⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R (R (R Z7036 u59 59) u61 61) u70 70) u123 123),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z3326,(R (R (R (R Z7832 u41 41) u59 59) u61 61) u123 123),Z3326,Z3326⟩,(R (R Z5192 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z5266 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z6242,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2035 48),(R Z7094 u61 61),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3418⟩,⟨⟨Z330,(R Z5490 u120 120),Z330,Z330⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6458,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2332,Z7322,Z2332,Z2332⟩,Z3666⟩,⟨⟨Z579,(R Z5792 u120 120),Z579,Z579⟩,⟨(R u32 Z1578 32),(R Z6718 u70 70),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2558 113),Z7496,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z4767 u127 127)⟩,⟨⟨Z773,(R Z6040 u70 70),Z773,Z773⟩,⟨Z1839,(R Z6924 u70 70),Z1839,Z1839⟩,⟨Z2843,(R Z7684 u61 61),Z2843,Z2843⟩,(R Z5071 u126 126)⟩⟩,⟨⟨⟨Z141,(R (R Z5309 u120 120) u127 127),Z141,Z141⟩,⟨Z1101,Z6318,Z1101,Z1101⟩,⟨Z2164,(R Z7144 u61 61),Z2164,Z2164⟩,Z3462⟩,⟨⟨Z360,(R Z5557 u126 126),Z360,Z360⟩,⟨Z1403,Z6548,Z1403,Z1403⟩,⟨(R u48 Z2360 48),(R (R Z7360 u59 59) u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3794⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z5847 u120 120),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1647 96),Z6767,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2664,(R (R Z7559 u59 59) u123 123),Z2664,Z2664⟩,Z4805⟩,⟨⟨Z920,(R (R Z6076 u41 41) u70 70),Z920,Z920⟩,⟨Z1871,(R Z6966 u70 70),Z1871,Z1871⟩,⟨(R Z3077 u59 59),Z7772,(R Z3077 u59 59),(R Z3077 u59 59)⟩,(R Z5111 u120 120)⟩⟩,⟨⟨⟨Z185,(R Z5388 u126 126),Z185,Z185⟩,⟨Z1159,Z6370,Z1159,Z1159⟩,⟨Z2226,(R (R Z7200 u59 59) u123 123),Z2226,Z2226⟩,Z3519⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5618,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1457 96),(R Z6598 u61 61),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2410 48),(R (R Z7386 u59 59) u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3859⟩,⟨⟨(R Z670 u73 73),(R Z5954 u70 70),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6820,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2725 113),(R (R Z7621 u59 59) u123 123),(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R Z4902 u127 127)⟩,⟨⟨Z967,Z6116,Z967,Z967⟩,⟨Z1927,(R (R (R Z7007 u59 59) u70 70) u123 123),Z1927,Z1927⟩,⟨(R (R Z3232 u59 59) u61 61),(R (R Z7802 u41 41) u61 61),(R (R Z3232 u59 59) u61 61),(R (R Z3232 u59 59) u61 61)⟩,(R Z5161 u120 120)⟩⟩,⟨⟨⟨Z262,Z5434,Z262,Z262⟩,⟨(R Z1195 u88 88),Z6416,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u112 Z2274 112),(R Z7272 u41 41),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3619⟩,⟨⟨Z518,(R Z5745 u126 126),Z518,Z518⟩,⟨(R u32 Z1523 32),Z6656,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2480 112),Z7455,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4172⟩,⟨⟨Z724,Z5998,Z724,Z724⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6864 u41 41),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7658 u59 59) u123 123),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩,Z4993⟩,⟨⟨Z1018,Z6154,Z1018,Z1018⟩,⟨Z1990,Z7056,Z1990,Z1990⟩,Z3335,Z5213⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5277,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,Z6262,Z1076,Z1076⟩,⟨(R u48 Z2045 48),(R Z7106 u61 61),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3434⟩,⟨⟨Z340,(R (R Z5504 u120 120) u126 126),Z340,Z340⟩,⟨(R u89 Z1335 89),(R Z6468 u41 41),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2338,Z7333,Z2338,Z2338⟩,Z3675⟩,⟨⟨Z593,(R Z5805 u126 126),Z593,Z593⟩,⟨(R u32 Z1582 32),(R (R (R Z6729 u59 59) u70 70) u123 123),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2605 113),Z7503,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4774⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6048 u70 70),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1847,(R Z6928 u70 70),Z1847,Z1847⟩,⟨Z2866,(R (R Z7739 u59 59) u123 123),Z2866,Z2866⟩,Z5088⟩⟩,⟨⟨⟨(R u3 Z151 3),Z5318,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨Z1114,Z6336,Z1114,Z1114⟩,⟨Z2171,(R Z7153 u41 41),Z2171,Z2171⟩,Z3491⟩,⟨⟨Z378,Z5563,Z378,Z378⟩,⟨(R u32 Z1426 32),(R (R Z6562 u59 59) u123 123),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2375 112),Z7365,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3817⟩,⟨⟨Z647,(R (R Z5859 u120 120) u127 127),Z647,Z647⟩,⟨(R u96 Z1653 96),Z6773,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2676 u120 120),Z7569,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z4817⟩,⟨⟨Z924,(R Z6088 u70 70),Z924,Z924⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6975 u41 41) u70 70),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z3104 u122 122),(R Z7778 u41 41),(R Z3104 u122 122),(R Z3104 u122 122)⟩,Z5138⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z5412 u120 120),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1164,Z6384,Z1164,Z1164⟩,⟨(R Z2236 u123 123),Z7228,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3528⟩,⟨⟨Z501,(R (R Z5648 u120 120) u126 126),Z501,Z501⟩,⟨(R u89 Z1497 89),Z6612,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2431 112),(R (R Z7393 u59 59) u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3866⟩,⟨⟨Z680,Z5964,Z680,Z680⟩,⟨Z1752,(R Z6841 u41 41),Z1752,Z1752⟩,⟨Z2748,(R (R Z7628 u59 59) u123 123),Z2748,Z2748⟩,Z4910⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6124,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1943,(R (R Z7016 u41 41) u70 70),Z1943,Z1943⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7813 u59 59) u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,(R Z5168 u120 120)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5464,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1199 u88 88),Z6426,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u112 Z2281 112),(R (R (R Z7292 u59 59) u61 61) u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3635⟩,⟨⟨(R u3 Z529 3),(R Z5757 u120 120),(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u32 Z1535 32),(R Z6672 u61 61),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2506 113),(R Z7469 u41 41),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z4733⟩,⟨⟨Z738,Z6008,Z738,Z738⟩,⟨Z1808,(R (R Z6872 u59 59) u123 123),Z1808,Z1808⟩,⟨Z2796,Z7662,Z2796,Z2796⟩,(R Z5051 u120 120)⟩,⟨⟨Z1025,(R Z6166 u61 61),Z1025,Z1025⟩,⟨Z2016,(R Z7061 u41 41),Z2016,Z2016⟩,Z3372,Z5228⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R Z5288 u120 120),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1084,(R (R Z6288 u59 59) u123 123),Z1084,Z1084⟩,⟨Z2110,(R Z7111 u41 41),Z2110,Z2110⟩,Z3445⟩,⟨⟨(R Z347 u67 67),(R Z5520 u127 127),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u89 Z1341 89),(R (R Z6486 u59 59) u123 123),(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2342,Z7337,Z2342,Z2342⟩,Z3733⟩,⟨⟨Z614,(R (R Z5812 u120 120) u126 126),Z614,Z614⟩,⟨(R u96 Z1603 96),Z6736,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2626 u123 123),(R Z7532 u41 41),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z4784⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6056 u70 70),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1854,(R Z6946 u70 70),Z1854,Z1854⟩,⟨(R u58 (R u57 Z2952 57) 58),(R Z7750 u41 41),(R u58 (R u57 Z2952 57) 58),(R u58 (R u57 Z2952 57) 58)⟩,Z5097⟩⟩,⟨⟨⟨Z161,Z5337,Z161,Z161⟩,⟨Z1128,Z6350,Z1128,Z1128⟩,⟨(R Z2186 u122 122),(R (R Z7161 u59 59) u123 123),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3498⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),(R Z5577 u120 120),(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨(R u96 Z1440 96),(R Z6574 u41 41),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2387 112),Z7372,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3825⟩,⟨⟨Z658,(R (R Z5868 u126 126) u127 127),Z658,Z658⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6791 u59 59) u123 123),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2708 113),(R (R Z7576 u59 59) u123 123),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4837 u127 127)⟩,⟨⟨(R Z930 u81 81),(R (R Z6100 u61 61) u70 70),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1906,(R (R Z6981 u61 61) u70 70),Z1906,Z1906⟩,⟨(R (R (R Z3154 u121 121) u126 126) u127 127),(R (R Z7789 u59 59) u123 123),(R (R (R Z3154 u121 121) u126 126) u127 127),(R (R (R Z3154 u121 121) u126 126) u127 127)⟩,Z5145⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z5417 u126 126) u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1185,(R (R Z6396 u59 59) u123 123),Z1185,Z1185⟩,⟨(R Z2240 u123 123),Z7248,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3594⟩,⟨⟨Z505,(R Z5702 u120 120),Z505,Z505⟩,⟨(R u89 Z1504 89),(R Z6626 u61 61),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2456 48),Z7414,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3876⟩,⟨⟨Z697,Z5978,Z697,Z697⟩,⟨Z1757,(R Z6849 u41 41),Z1757,Z1757⟩,⟨(R (R Z2756 u50 50) u53 53),Z7647,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z4916⟩,⟨⟨Z989,Z6136,Z989,Z989⟩,⟨Z1958,(R (R (R Z7021 u41 41) u61 61) u70 70),Z1958,Z1958⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7821 u41 41) u59 59) u123 123),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,(R Z5185 u126 126)⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5476,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u32 Z1215 32),Z6434,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2304,Z7307,Z2304,Z2304⟩,Z3652⟩,⟨⟨Z548,Z5765,Z548,Z548⟩,⟨(R u96 Z1556 96),(R Z6688 u61 61),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2513 113),(R (R Z7481 u59 59) u123 123),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z4742⟩,⟨⟨Z742,(R (R Z6022 u59 59) u123 123),Z742,Z742⟩,⟨(R Z1815 u67 67),(R (R Z6894 u41 41) u70 70),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2829,(R Z7669 u41 41),Z2829,Z2829⟩,Z5058⟩,⟨⟨(R Z1036 u88 88),Z6184,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2022,(R Z7067 u61 61),Z2022,Z2022⟩,Z3393,Z5242⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z5263,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R (R Z6228 u59 59) u123 123),Z1044,Z1044⟩,⟨(R Z2027 u104 104),Z7082,(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3412⟩,⟨⟨Z320,Z5485,Z320,Z320⟩,⟨(R u89 Z1281 89),(R Z6448 u61 61),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2327,(R (R Z7318 u59 59) u123 123),Z2327,Z2327⟩,Z3661⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z5785 u120 120) u127 127),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1575 32),(R (R (R Z6712 u59 59) u61 61) u123 123),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2552 113),Z7491,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4758⟩,⟨⟨Z768,(R Z6032 u70 70),Z768,Z768⟩,⟨Z1824,(R Z6920 u70 70),Z1824,Z1824⟩,⟨(R (R Z2838 u120 120) u127 127),(R (R Z7680 u59 59) u123 123),(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩,Z5068⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R Z5305 u126 126),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R Z1094 u81 81),Z6304,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u58 Z2153 58),(R Z7130 u41 41),(R u58 Z2153 58),(R u58 Z2153 58)⟩,Z3455⟩,⟨⟨Z353,Z5543,Z353,Z353⟩,⟨(R u89 Z1397 89),Z6536,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2347,Z7356,Z2347,Z2347⟩,Z3762⟩,⟨⟨Z622,(R (R Z5833 u120 120) u126 126),Z622,Z622⟩,⟨(R u96 Z1643 96),Z6755,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2648,(R Z7547 u41 41),Z2648,Z2648⟩,Z4799⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6070 u70 70),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1866 u104 104),(R (R (R Z6957 u59 59) u70 70) u123 123),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u58 Z2962 58),(R (R (R Z7768 u59 59) u61 61) u123 123),(R u58 Z2962 58),(R u58 Z2962 58)⟩,Z5106⟩⟩,⟨⟨⟨Z182,Z5375,Z182,Z182⟩,⟨(R (R Z1145 u70 70) u88 88),Z6364,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2217,Z7176,Z2217,Z2217⟩,Z3514⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z5585 u127 127),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z6588,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2405 48),(R Z7379 u41 41),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3832⟩,⟨⟨(R Z666 u73 73),Z5907,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6810,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 Z2719 113),(R (R Z7610 u59 59) u123 123),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4868⟩,⟨⟨Z936,Z6110,Z936,Z936⟩,⟨Z1922,(R (R Z7002 u41 41) u70 70),Z1922,Z1922⟩,⟨(R u58 Z3176 58),(R Z7798 u41 41),(R u58 Z3176 58),(R u58 Z3176 58)⟩,Z5157⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5427 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1191,Z6410,Z1191,Z1191⟩,⟨(R u48 Z2261 48),Z7261,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3616⟩,⟨⟨(R Z510 u73 73),(R Z5723 u126 126),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1512,(R Z6640 u41 41),Z1512,Z1512⟩,⟨(R u112 Z2476 112),(R (R Z7432 u59 59) u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3881⟩,⟨⟨Z720,Z5992,Z720,Z720⟩,⟨Z1763,(R Z6856 u41 41),Z1763,Z1763⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7653 u41 41),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,Z4957⟩,⟨⟨Z1014,Z6148,Z1014,Z1014⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z7046 u41 41),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z3328,(R (R Z7835 u59 59) u123 123),Z3328,Z3328⟩,Z5203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z5267 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z6248,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2039 48),Z7099,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3420⟩,⟨⟨Z334,(R Z5499 u120 120),Z334,Z334⟩,⟨Z1307,Z6460,Z1307,Z1307⟩,⟨Z2333,Z7327,Z2333,Z2333⟩,Z3668⟩,⟨⟨Z588,(R Z5794 u126 126),Z588,Z588⟩,⟨(R u32 Z1579 32),(R Z6722 u70 70),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2574 u122 122),(R (R Z7499 u59 59) u123 123),(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z4768⟩,⟨⟨Z774,(R Z6042 u70 70),Z774,Z774⟩,⟨Z1843,(R (R Z6925 u41 41) u70 70),Z1843,Z1843⟩,⟨Z2844,(R (R (R Z7687 u59 59) u61 61) u123 123),Z2844,Z2844⟩,(R Z5072 u127 127)⟩⟩,⟨⟨⟨(R u3 Z146 3),(R Z5311 u127 127),(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1102,Z6320,Z1102,Z1102⟩,⟨Z2166,(R (R Z7150 u59 59) u123 123),Z2166,Z2166⟩,Z3465⟩,⟨⟨Z366,Z5559,Z366,Z366⟩,⟨(R Z1411 u123 123),Z6550,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u48 Z2361 48),(R Z7361 u61 61),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3810⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z5848 u120 120) u126 126),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1648 96),Z6769,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2670,(R (R Z7562 u59 59) u123 123),Z2670,Z2670⟩,(R Z4809 u120 120)⟩,⟨⟨Z921,(R Z6078 u70 70),Z921,Z921⟩,⟨Z1873,(R Z6967 u70 70),Z1873,Z1873⟩,⟨(R (R Z3099 u122 122) u123 123),(R (R Z7774 u59 59) u123 123),(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩,(R Z5114 u127 127)⟩⟩,⟨⟨⟨Z186,(R Z5393 u120 120),Z186,Z186⟩,⟨Z1160,Z6372,Z1160,Z1160⟩,⟨Z2228,Z7202,Z2228,Z2228⟩,Z3521⟩,⟨⟨Z497,(R Z5621 u120 120),Z497,Z497⟩,⟨Z1466,(R Z6600 u61 61),Z1466,Z1466⟩,⟨(R u48 Z2411 48),(R Z7387 u61 61),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3861⟩,⟨⟨Z671,(R Z5956 u70 70),Z671,Z671⟩,⟨Z1749,(R Z6822 u41 41),Z1749,Z1749⟩,⟨(R u113 Z2726 113),(R Z7622 u61 61),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R (R Z4903 u126 126) u127 127)⟩,⟨⟨Z969,Z6118,Z969,Z969⟩,⟨Z1930,(R (R Z7008 u61 61) u70 70),Z1930,Z1930⟩,⟨(R (R Z3234 u59 59) u61 61),Z7803,(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩,Z5162⟩⟩,⟨⟨⟨Z263,(R Z5439 u120 120),Z263,Z263⟩,⟨(R Z1196 u88 88),Z6418,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u112 Z2275 112),(R Z7273 u41 41),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3620⟩,⟨⟨Z519,(R Z5746 u127 127),Z519,Z519⟩,⟨(R u32 Z1532 32),Z6660,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2482 112),(R (R Z7459 u59 59) u123 123),(R u112 Z2482 112),(R u112 Z2482 112)⟩,(R Z4692 u127 127)⟩,⟨⟨Z735,Z6000,Z735,Z735⟩,⟨Z1796,(R Z6865 u41 41),Z1796,Z1796⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7659 u61 61),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩,Z5007⟩,⟨⟨Z1019,Z6156,Z1019,Z1019⟩,⟨Z1993,Z7058,Z1993,Z1993⟩,Z3337,Z5217⟩⟩⟩,⟨⟨⟨⟨(R Z87 u70 70),Z5280,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1078,Z6270,Z1078,Z1078⟩,⟨(R u48 Z2047 48),Z7108,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3436⟩,⟨⟨Z341,(R (R Z5505 u120 120) u127 127),Z341,Z341⟩,⟨(R u89 Z1336 89),Z6472,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2339,Z7334,Z2339,Z2339⟩,Z3677⟩,⟨⟨Z600,(R Z5807 u120 120),Z600,Z600⟩,⟨(R u96 Z1599 96),Z6732,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2613 113),(R Z7505 u41 41),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4775⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6050 u70 70),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1848,(R (R (R Z6930 u59 59) u70 70) u123 123),Z1848,Z1848⟩,⟨(R u58 (R u57 Z2947 57) 58),(R Z7741 u41 41),(R u58 (R u57 Z2947 57) 58),(R u58 (R u57 Z2947 57) 58)⟩,Z5091⟩⟩,⟨⟨⟨Z158,(R Z5323 u120 120),Z158,Z158⟩,⟨Z1115,(R (R Z6344 u59 59) u123 123),Z1115,Z1115⟩,⟨(R Z2183 u122 122),(R Z7154 u41 41),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3493⟩,⟨⟨Z379,(R Z5564 u126 126),Z379,Z379⟩,⟨(R u32 Z1430 32),(R (R Z6564 u59 59) u123 123),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2376 112),Z7366,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3820⟩,⟨⟨Z648,(R (R Z5862 u126 126) u127 127),Z648,Z648⟩,⟨(R u96 Z1654 96),Z6774,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2677 u120 120),(R Z7571 u41 41),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z4818⟩,⟨⟨Z925,(R (R (R Z6094 u59 59) u70 70) u123 123),Z925,Z925⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6976 u70 70),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z3151,(R (R (R Z7780 u41 41) u59 59) u123 123),Z3151,Z3151⟩,Z5139⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z5413 u120 120) u126 126),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1165,Z6386,Z1165,Z1165⟩,⟨Z2237,Z7229,Z2237,Z2237⟩,Z3533⟩,⟨⟨Z502,(R (R Z5649 u120 120) u127 127),Z502,Z502⟩,⟨(R u89 Z1498 89),Z6616,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2432 112),(R (R (R Z7397 u59 59) u61 61) u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3868⟩,⟨⟨Z690,Z5970,Z690,Z690⟩,⟨Z1753,Z6843,Z1753,Z1753⟩,⟨Z2749,(R (R (R Z7632 u59 59) u61 61) u123 123),Z2749,Z2749⟩,Z4911⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z6130,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1950,(R (R Z7017 u41 41) u70 70),Z1950,Z1950⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7817 u59 59) u61 61) u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5173⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z5469 u120 120),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1203 32),Z6428,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2285 112),(R Z7300 u41 41),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3639⟩,⟨⟨(R u3 Z530 3),Z5758,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1546 96),Z6676,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2507 113),(R Z7470 u41 41),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z4735⟩,⟨⟨Z739,Z6010,Z739,Z739⟩,⟨Z1812,(R (R Z6876 u59 59) u123 123),Z1812,Z1812⟩,⟨Z2797,(R (R Z7665 u59 59) u123 123),Z2797,Z2797⟩,(R (R Z5052 u120 120) u126 126)⟩,⟨⟨Z1029,(R Z6168 u61 61),Z1029,Z1029⟩,⟨Z2018,Z7063,Z2018,Z2018⟩,Z3375,Z5230⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R Z5291 u127 127),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R Z1089 u81 81),(R Z6290 u61 61),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R Z2133 u73 73) u121 121),Z7112,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3446⟩,⟨⟨(R Z348 u67 67),Z5524,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1359 u122 122),(R (R Z6488 u59 59) u123 123),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2343,Z7338,Z2343,Z2343⟩,Z3756⟩,⟨⟨Z616,(R Z5814 u126 126),Z616,Z616⟩,⟨(R u96 Z1604 96),Z6738,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2628,Z7533,Z2628,Z2628⟩,Z4785⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6062 u70 70),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1859,(R Z6947 u70 70),Z1859,Z1859⟩,⟨(R u58 (R u57 Z2953 57) 58),(R (R (R Z7752 u41 41) u59 59) u123 123),(R u58 (R u57 Z2953 57) 58),(R u58 (R u57 Z2953 57) 58)⟩,(R Z5098 u120 120)⟩⟩,⟨⟨⟨Z178,(R Z5338 u126 126),Z178,Z178⟩,⟨Z1139,Z6352,Z1139,Z1139⟩,⟨(R Z2187 u122 122),(R Z7162 u61 61),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3500⟩,⟨⟨Z459,(R Z5580 u127 127),Z459,Z459⟩,⟨(R u96 Z1444 96),(R Z6576 u41 41),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2389 112),Z7373,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3828⟩,⟨⟨Z659,(R (R Z5869 u120 120) u126 126),Z659,Z659⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6793,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2712 113),Z7588,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z4851⟩,⟨⟨(R Z931 u81 81),Z6102,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1912,(R (R Z6994 u41 41) u70 70),Z1912,Z1912⟩,⟨(R (R Z3155 u126 126) u127 127),(R Z7790 u61 61),(R (R Z3155 u126 126) u127 127),(R (R Z3155 u126 126) u127 127)⟩,(R Z5146 u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5420,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1186,(R Z6398 u61 61),Z1186,Z1186⟩,⟨(R Z2241 u123 123),Z7257,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3595⟩,⟨⟨(R Z506 u73 73),(R Z5706 u127 127),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u89 Z1505 89),(R Z6628 u61 61),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2471 48),Z7418,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3877⟩,⟨⟨Z707,Z5980,Z707,Z707⟩,⟨Z1759,Z6851,Z1759,Z1759⟩,⟨(R (R Z2757 u50 50) u53 53),Z7648,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4926⟩,⟨⟨Z992,Z6138,Z992,Z992⟩,⟨(R Z1971 u104 104),(R (R (R Z7025 u59 59) u70 70) u123 123),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3318,(R (R Z7822 u41 41) u61 61),Z3318,Z3318⟩,(R Z5186 u127 127)⟩⟩,⟨⟨⟨(R u3 Z306 3),(R Z5477 u120 120),(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R u32 Z1216 32),Z6436,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2310,Z7310,Z2310,Z2310⟩,Z3654⟩,⟨⟨Z557,(R Z5767 u127 127),Z557,Z557⟩,⟨(R u96 Z1557 96),(R (R Z6694 u59 59) u123 123),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u113 Z2516 113),(R Z7482 u61 61),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4751⟩,⟨⟨Z745,(R (R Z6024 u59 59) u123 123),Z745,Z745⟩,⟨(R Z1817 u67 67),(R Z6908 u70 70),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2832,(R (R (R Z7671 u41 41) u59 59) u123 123),Z2832,Z2832⟩,Z5061⟩,⟨⟨(R Z1037 u88 88),Z6186,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2023,Z7069,Z2023,Z2023⟩,Z3394,Z5247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R Z5264 u120 120),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R (R Z1064 u17 17) u53 53),(R Z6232 u61 61),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z2028 u104 104),(R Z7088 u41 41),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3415⟩,⟨⟨Z328,(R Z5486 u126 126),Z328,Z328⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6454,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2328,(R Z7319 u61 61),Z2328,Z2328⟩,Z3663⟩,⟨⟨Z565,(R (R Z5788 u126 126) u127 127),Z565,Z565⟩,⟨(R u32 Z1576 32),(R Z6715 u70 70),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2554 113),Z7492,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4760⟩,⟨⟨Z771,(R Z6034 u70 70),Z771,Z771⟩,⟨Z1828,(R Z6922 u70 70),Z1828,Z1828⟩,⟨(R Z2839 u127 127),(R Z7681 u61 61),(R Z2839 u127 127),(R Z2839 u127 127)⟩,(R Z5069 u120 120)⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R Z5306 u127 127),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1095,Z6314,Z1095,Z1095⟩,⟨(R u58 Z2156 58),(R (R Z7135 u59 59) u123 123),(R u58 Z2156 58),(R u58 Z2156 58)⟩,Z3456⟩,⟨⟨Z354,(R Z5555 u120 120),Z354,Z354⟩,⟨(R u89 Z1398 89),Z6538,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2351 48),Z7357,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3763⟩,⟨⟨Z628,(R (R Z5834 u120 120) u127 127),Z628,Z628⟩,⟨(R u96 Z1644 96),Z6765,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7548 u41 41),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z4803⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6072 u70 70),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1869 u104 104),(R Z6959 u70 70),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u58 Z3066 58),(R Z7769 u41 41),(R u58 Z3066 58),(R u58 Z3066 58)⟩,Z5107⟩⟩,⟨⟨⟨Z183,(R Z5381 u127 127),Z183,Z183⟩,⟨(R (R Z1147 u70 70) u88 88),Z6366,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2219,Z7182,Z2219,Z2219⟩,Z3515⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R (R Z5586 u126 126) u127 127),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),(R (R Z6594 u59 59) u123 123),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z7381 u41 41) u59 59) u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3854⟩,⟨⟨(R Z667 u73 73),Z5930,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6813,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2720 113),(R Z7614 u41 41),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4874 u126 126)⟩,⟨⟨(R u3 Z942 3),Z6112,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1923,(R Z7004 u70 70),Z1923,Z1923⟩,⟨(R u58 Z3177 58),(R Z7799 u41 41),(R u58 Z3177 58),(R u58 Z3177 58)⟩,Z5158⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z5429 u126 126),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1193,Z6412,Z1193,Z1193⟩,⟨(R u112 Z2269 112),(R (R Z7263 u59 59) u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3617⟩,⟨⟨Z512,(R Z5743 u120 120),Z512,Z512⟩,⟨Z1516,(R (R (R Z6648 u41 41) u59 59) u123 123),Z1516,Z1516⟩,⟨(R u112 Z2477 112),(R (R Z7451 u59 59) u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3884⟩,⟨⟨(R Z721 u70 70),Z5994,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1765,(R (R Z6861 u59 59) u123 123),Z1765,Z1765⟩,⟨(R (R Z2782 u120 120) u126 126),Z7654,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,(R Z4962 u120 120)⟩,⟨⟨Z1015,Z6150,Z1015,Z1015⟩,⟨Z1977,Z7054,Z1977,Z1977⟩,⟨Z3331,(R (R (R Z7848 u59 59) u61 61) u123 123),Z3331,Z3331⟩,Z5208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5269,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1070,Z6258,Z1070,Z1070⟩,⟨(R u48 Z2041 48),(R Z7100 u41 41),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3432⟩,⟨⟨Z335,(R Z5501 u126 126),Z335,Z335⟩,⟨(R u58 Z1325 58),Z6462,(R u58 Z1325 58),(R u58 Z1325 58)⟩,⟨Z2334,(R (R Z7330 u59 59) u123 123),Z2334,Z2334⟩,Z3670⟩,⟨⟨Z590,(R Z5798 u120 120),Z590,Z590⟩,⟨(R u32 Z1580 32),(R (R Z6724 u41 41) u70 70),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2602 113),(R Z7500 u61 61),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4769⟩,⟨⟨Z775,(R Z6044 u70 70),Z775,Z775⟩,⟨Z1844,(R Z6926 u70 70),Z1844,Z1844⟩,⟨Z2864,Z7733,Z2864,Z2864⟩,Z5077⟩⟩,⟨⟨⟨(R u3 Z148 3),(R (R Z5312 u126 126) u127 127),(R u3 Z148 3),(R u3 Z148 3)⟩,⟨Z1105,Z6328,Z1105,Z1105⟩,⟨Z2167,(R Z7151 u61 61),Z2167,Z2167⟩,Z3488⟩,⟨⟨Z374,Z5561,Z374,Z374⟩,⟨(R u32 Z1419 32),Z6552,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2362 48),Z7362,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3813⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z5849 u120 120) u127 127),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1650 96),Z6770,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2674,(R (R (R Z7566 u59 59) u61 61) u123 123),Z2674,Z2674⟩,(R Z4812 u127 127)⟩,⟨⟨Z922,(R Z6080 u70 70),Z922,Z922⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R (R Z6969 u59 59) u70 70) u123 123),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z3101 u122 122) u123 123),(R Z7776 u41 41),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩,Z5116⟩⟩,⟨⟨⟨Z187,Z5394,Z187,Z187⟩,⟨Z1161,Z6378,Z1161,Z1161⟩,⟨Z2230,Z7218,Z2230,Z2230⟩,Z3524⟩,⟨⟨Z499,(R Z5623 u126 126),Z499,Z499⟩,⟨(R (R Z1488 u25 25) u61 61),(R Z6602 u41 41),(R (R Z1488 u25 25) u61 61),(R (R Z1488 u25 25) u61 61)⟩,⟨(R u112 Z2428 112),Z7388,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3862⟩,⟨⟨Z676,Z5958,Z676,Z676⟩,⟨Z1750,Z6823,Z1750,Z1750⟩,⟨Z2731,(R (R Z7625 u59 59) u123 123),Z2731,Z2731⟩,Z4904⟩,⟨⟨Z971,Z6120,Z971,Z971⟩,⟨Z1931,(R (R Z7009 u41 41) u70 70),Z1931,Z1931⟩,⟨(R Z3235 u61 61),(R (R Z7806 u59 59) u123 123),(R Z3235 u61 61),(R Z3235 u61 61)⟩,(R Z5163 u126 126)⟩⟩,⟨⟨⟨Z267,(R Z5450 u120 120),Z267,Z267⟩,⟨(R Z1197 u88 88),Z6420,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u112 Z2279 112),(R Z7274 u41 41),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3632⟩,⟨⟨(R u3 Z520 3),(R (R Z5749 u120 120) u127 127),(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u32 Z1533 32),(R (R Z6668 u59 59) u123 123),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2483 112),(R (R Z7466 u59 59) u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩,(R (R Z4720 u120 120) u127 127)⟩,⟨⟨Z736,(R Z6004 u41 41),Z736,Z736⟩,⟨Z1797,(R (R (R Z6867 u41 41) u59 59) u123 123),Z1797,Z1797⟩,⟨Z2787,(R Z7660 u41 41),Z2787,Z2787⟩,(R Z5019 u126 126)⟩,⟨⟨Z1023,(R (R Z6162 u59 59) u123 123),Z1023,Z1023⟩,⟨Z1996,Z7059,Z1996,Z1996⟩,Z3339,Z5225⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R Z5281 u120 120),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1082,Z6272,Z1082,Z1082⟩,⟨(R u48 Z2048 48),Z7109,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3437⟩,⟨⟨Z342,(R Z5506 u126 126),Z342,Z342⟩,⟨(R u89 Z1338 89),Z6476,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2340,Z7335,Z2340,Z2340⟩,Z3712⟩,⟨⟨Z606,(R Z5809 u126 126),Z606,Z606⟩,⟨(R u96 Z1600 96),Z6734,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2614 113),(R (R Z7510 u59 59) u123 123),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4779⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6052 u70 70),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1852,(R (R Z6939 u41 41) u70 70),Z1852,Z1852⟩,⟨(R u58 (R u57 Z2949 57) 58),(R Z7748 u41 41),(R u58 (R u57 Z2949 57) 58),(R u58 (R u57 Z2949 57) 58)⟩,Z5092⟩⟩,⟨⟨⟨Z159,(R Z5325 u126 126),Z159,Z159⟩,⟨Z1116,(R Z6346 u61 61),Z1116,Z1116⟩,⟨Z2184,(R (R (R Z7156 u41 41) u59 59) u123 123),Z2184,Z2184⟩,Z3495⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),(R Z5568 u120 120),(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R u32 Z1431 32),(R Z6568 u61 61),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2378 112),(R (R Z7368 u59 59) u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3823⟩,⟨⟨Z652,(R (R Z5864 u120 120) u126 126),Z652,Z652⟩,⟨(R u96 Z1657 96),Z6775,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2679 u120 120),Z7573,(R Z2679 u120 120),(R Z2679 u120 120)⟩,(R Z4822 u120 120)⟩,⟨⟨Z926,(R (R (R Z6096 u59 59) u70 70) u123 123),Z926,Z926⟩,⟨Z1899,(R Z6978 u70 70),Z1899,Z1899⟩,⟨(R (R (R Z3152 u121 121) u126 126) u127 127),(R (R Z7785 u59 59) u123 123),(R (R (R Z3152 u121 121) u126 126) u127 127),(R (R (R Z3152 u121 121) u126 126) u127 127)⟩,Z5143⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R Z5414 u120 120) u127 127),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1167,Z6388,Z1167,Z1167⟩,⟨(R Z2238 u123 123),(R Z7231 u41 41),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3540⟩,⟨⟨Z503,(R (R Z5652 u126 126) u127 127),Z503,Z503⟩,⟨(R u89 Z1499 89),(R (R Z6622 u59 59) u123 123),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2434 112),(R Z7404 u41 41),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3874⟩,⟨⟨Z694,Z5974,Z694,Z694⟩,⟨Z1754,(R (R Z6846 u59 59) u123 123),Z1754,Z1754⟩,⟨Z2750,(R Z7645 u41 41),Z2750,Z2750⟩,Z4912⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z6132,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1955,(R (R Z7018 u41 41) u70 70),Z1955,Z1955⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7818 u41 41),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,(R Z5183 u120 120)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5473,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1209 32),Z6430,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2286 112),Z7302,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3641⟩,⟨⟨Z544,(R Z5759 u126 126),Z544,Z544⟩,⟨(R u96 Z1547 96),(R (R Z6684 u59 59) u123 123),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2509 113),(R (R (R Z7472 u41 41) u59 59) u123 123),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z4736⟩,⟨⟨Z740,Z6012,Z740,Z740⟩,⟨(R Z1813 u67 67),(R (R (R Z6883 u59 59) u61 61) u123 123),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2807,(R Z7667 u41 41),Z2807,Z2807⟩,(R (R Z5053 u120 120) u127 127)⟩,⟨⟨Z1030,Z6172,Z1030,Z1030⟩,⟨Z2019,Z7064,Z2019,Z2019⟩,Z3378,(R Z5231 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R Z5297 u127 127),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R Z1090 u81 81),Z6294,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z2134 u73 73) u121 121),Z7113,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3447⟩,⟨⟨(R Z349 u67 67),Z5534,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1360,(R Z6490 u61 61),Z1360,Z1360⟩,⟨Z2344,(R (R Z7341 u59 59) u123 123),Z2344,Z2344⟩,Z3759⟩,⟨⟨Z617,(R Z5815 u127 127),Z617,Z617⟩,⟨(R u96 Z1606 96),Z6739,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2645,Z7534,Z2645,Z2645⟩,Z4790⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6064 u70 70),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1860,(R Z6950 u70 70),Z1860,Z1860⟩,⟨(R u58 (R u57 Z2956 57) 58),(R (R Z7753 u41 41) u61 61),(R u58 (R u57 Z2956 57) 58),(R u58 (R u57 Z2956 57) 58)⟩,(R Z5100 u126 126)⟩⟩,⟨⟨⟨Z179,(R Z5339 u127 127),Z179,Z179⟩,⟨(R (R Z1142 u70 70) u88 88),Z6354,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R Z2188 u122 122),(R (R Z7165 u59 59) u123 123),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3501⟩,⟨⟨Z471,(R Z5581 u120 120),Z471,Z471⟩,⟨(R u96 Z1445 96),Z6578,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2402 48),(R (R Z7375 u59 59) u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3829⟩,⟨⟨Z660,(R (R Z5870 u120 120) u127 127),Z660,Z660⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6798,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2713 113),(R (R Z7595 u59 59) u123 123),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4854⟩,⟨⟨(R Z932 u81 81),Z6104,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1918,(R Z6996 u70 70),Z1918,Z1918⟩,⟨(R (R Z3156 u121 121) u126 126),(R (R Z7792 u59 59) u123 123),(R (R Z3156 u121 121) u126 126),(R (R Z3156 u121 121) u126 126)⟩,(R Z5147 u127 127)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5422,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1187,(R Z6400 u61 61),Z1187,Z1187⟩,⟨(R u48 Z2248 48),(R Z7258 u41 41),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3613⟩,⟨⟨(R Z507 u73 73),(R (R Z5707 u126 126) u127 127),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u89 Z1509 89),(R Z6632 u41 41),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2472 112),(R (R Z7421 u59 59) u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3878⟩,⟨⟨Z716,Z5982,Z716,Z716⟩,⟨Z1760,Z6852,Z1760,Z1760⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7650 u59 59) u123 123),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4928⟩,⟨⟨Z993,Z6140,Z993,Z993⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R (R Z7029 u59 59) u70 70) u123 123),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z3320,(R (R (R Z7825 u41 41) u59 59) u123 123),Z3320,Z3320⟩,(R (R Z5188 u120 120) u126 126)⟩⟩,⟨⟨⟨Z308,Z5478,Z308,Z308⟩,⟨(R u32 Z1218 32),(R (R Z6442 u59 59) u123 123),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2317 u41 41),(R Z7313 u41 41),(R Z2317 u41 41),(R Z2317 u41 41)⟩,Z3656⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z5770 u120 120),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R Z1570 u126 126),(R (R Z6696 u59 59) u123 123),(R Z1570 u126 126),(R Z1570 u126 126)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R Z7484 u59 59) u123 123),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z4752⟩,⟨⟨Z747,(R Z6026 u61 61),Z747,Z747⟩,⟨Z1818,(R (R Z6910 u41 41) u70 70),Z1818,Z1818⟩,⟨(R (R Z2834 u120 120) u127 127),Z7673,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩,Z5062⟩,⟨⟨(R Z1040 u88 88),Z6188,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z2024 u104 104),Z7073,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3395,Z5249⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26194 ok26194)
