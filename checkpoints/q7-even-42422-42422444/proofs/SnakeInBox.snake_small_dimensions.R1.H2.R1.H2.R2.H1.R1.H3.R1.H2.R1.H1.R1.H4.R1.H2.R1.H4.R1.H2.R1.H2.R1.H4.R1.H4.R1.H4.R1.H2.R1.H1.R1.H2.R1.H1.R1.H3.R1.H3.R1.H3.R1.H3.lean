import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s25112 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 9371657637358869921808) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 882794047717539862) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465169) (lf 909809593067552790) (lf 5436465169) (lf 5436465169)) (lf 139104933028053)) (node (node (lf 43432789811215) (lf 7896161310237346398232) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443154597) (lf 137449758998638) (lf 16443154597) (lf 16443154597)) (node (lf 8120901657) (lf 882795694300626980) (lf 8120901657) (lf 8120901657)) (lf 139105067245805)) (node (node (lf 828750302635278472) (lf 6862972508620426952734) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389107771) (lf 7748380185467472363532) (lf 8389107771) (lf 8389107771)) (node (lf 14967038159) (lf 9076743933653255077930) (lf 14967038159) (lf 14967038159)) (lf 3424553)) (node (node (lf 160531650773029) (lf 7822347331036307374138) (lf 160531650773029) (lf 160531650773029)) (node (lf 1646665) (lf 7231889366900686536718) (lf 1646665) (lf 1646665)) (lf 16846250155) (lf 3342709))) (node (node (node (lf 1188972293469110281) (lf 9297996761853464100880) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 97318524510351) (lf 88521021702170) (lf 97318524510351) (lf 97318524510351)) (node (lf 185823237144659) (lf 738675008666370074) (lf 185823237144659) (lf 185823237144659)) (lf 136905775538391)) (node (node (lf 82209907429036952849072136) (lf 8855148809891132719132) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12282290327) (lf 7453223270889304653832) (lf 12282290327) (lf 12282290327)) (node (lf 67626072694811) (lf 7453250308979743342630) (lf 67626072694811) (lf 67626072694811)) (lf 115457138711701987074490430)) (node (node (lf 120407060603027) (lf 8043618172535514284062) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341883) (lf 76973196492812) (lf 8523341883) (lf 8523341883)) (node (lf 1827025) (lf 945863681269973060) (lf 1827025) (lf 1827025)) (lf 3522881)) (node (node (lf 12215238823) (lf 725156514947497992) (lf 12215238823) (lf 12215238823)) (node (lf 129207314784459) (lf 1107963581578133518) (lf 129207314784459) (lf 129207314784459)) (lf 139104127639725) (lf 3539325))) (node (node (node (lf 221199) (lf 5829873772398985314328) (lf 221199) (lf 221199)) (node (lf 7583703081) (lf 945847192018108454) (lf 7583703081) (lf 7583703081)) (node (lf 121510330785989) (lf 882790194058133530) (lf 121510330785989) (lf 121510330785989)) (lf 16712130777)) (node (node (lf 3557007385) (lf 6862999529118679597084) (lf 3557007385) (lf 3557007385)) (node (lf 12416639129) (lf 1098953083654291464) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675162) (lf 1125991174495584294) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3350935)) (node (node (lf 846764701413228684) (lf 9298239963929923944478) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 516145) (lf 1098955282677874700) (lf 516145) (lf 516145)) (node (lf 133056612303042) (lf 1126015363751493702) (lf 133056612303042) (lf 133056612303042)) (lf 3162451)) (node (node (lf 101716168319113) (lf 725162012774154252) (lf 101716168319113) (lf 101716168319113)) (node (lf 130305886871749) (lf 6051225692985136201750) (lf 130305886871749) (lf 130305886871749)) (lf 9298240007367613317292) (lf 1080971123556745246))) (node (node (node (lf 86321394720901) (lf 7379481339386699038744) (lf 86321394720901) (lf 86321394720901)) (node (lf 16308936851) (lf 1098986072023400516) (lf 16308936851) (lf 16308936851)) (node (lf 135804250415315) (lf 8707809043382299934746) (lf 135804250415315) (lf 135804250415315)) (lf 140204578791611)) (node (node (lf 1252047979033116695) (lf 8043681221830785957916) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685107355) (lf 7748308127873434304524) (lf 12685107355) (lf 12685107355)) (node (lf 16980353237) (lf 7748515309948968140842) (lf 16980353237) (lf 16980353237)) (lf 3211543)) (node (node (lf 105014031999119) (lf 9298140892434703007788) (lf 105014031999119) (lf 105014031999119)) (node (lf 1728707) (lf 7748326143371455447054) (lf 1728707) (lf 1728707)) (node (lf 581671) (lf 1126010965705211978) (lf 581671) (lf 581671)) (lf 3539297)) (node (node (lf 1417261) (lf 725162012908371982) (lf 1417261) (lf 1417261)) (node (lf 52232104534087) (lf 747680006213517334) (lf 52232104534087) (lf 52232104534087)) (lf 2007283) (lf 5829873768000938803216)))) (node (node (node (node (lf 9463472261) (lf 7600833256674315042832) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884109) (lf 88520753266710) (lf 130304812884109) (lf 130304812884109)) (node (lf 7583965201) (lf 1107967979624644630) (lf 7583965201) (lf 7583965201)) (lf 139104664461493)) (node (node (lf 96217938927759) (lf 6198817663272125448220) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633159703) (lf 630578722004631560) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384921) (lf 1062939679261245476) (lf 14564384921) (lf 14564384921)) (lf 139104664527069)) (node (node (lf 1269787) (lf 9371729702649489375262) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 9076545758776975998988) (lf 12685107381) (lf 12685107381)) (node (lf 14966972575) (lf 1107978974741250090) (lf 14966972575) (lf 14966972575)) (lf 3522861)) (node (node (lf 95119098552453) (lf 9298140900131284402234) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964745) (lf 9076563774274997141518) (lf 48933166964745) (lf 48933166964745)) (lf 68727060930637) (lf 3449251))) (node (node (node (lf 110510650499205) (lf 7896107262643771342864) (lf 110510650499205) (lf 110510650499205)) (node (lf 105015105904783) (lf 747687708901818404) (lf 105015105904783) (lf 105015105904783)) (node (lf 8929206034056162730178) (lf 7453232287984164061210) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 136905775308983)) (node (node (lf 114908697059465) (lf 6862945485923151052828) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505322663) (lf 8707610875103090622472) (lf 135802505322663) (lf 135802505322663)) (node (lf 138003542139091) (lf 9224137740059081523238) (lf 138003542139091) (lf 138003542139091)) (lf 9445881521099733975230)) (node (node (lf 981871590655615122) (lf 9371783745845017919518) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325111) (lf 8707773006888699510796) (lf 12819325111) (lf 12819325111)) (node (lf 1810641) (lf 1098986069003452484) (lf 1810641) (lf 1810641)) (lf 3227973)) (node (node (lf 10920724719606218145800) (lf 738678858701897736) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1053955576194228418) (lf 9076707889463073259534) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 139104396091597) (lf 3539327))) (node (node (node (lf 614427) (lf 8043483061248158040088) (lf 614427) (lf 614427)) (node (lf 11879702673) (lf 882798996258062378) (lf 11879702673) (lf 11879702673)) (node (lf 134705007206597) (lf 9002893898167406329882) (lf 134705007206597) (lf 134705007206597)) (lf 9445854497302812229816)) (node (node (lf 151736094523416) (lf 8043600157037493141532) (lf 151736094523416) (lf 151736094523416)) (node (lf 16711622837) (lf 9002920909869565952008) (lf 16711622837) (lf 16711622837)) (node (lf 6241869909) (lf 9224281855247157641254) (lf 6241869909) (lf 6241869909)) (lf 3547567)) (node (node (lf 1302559) (lf 7379535391378320605224) (lf 1302559) (lf 1302559)) (node (lf 1564857) (lf 5682272792713718054926) (lf 1564857) (lf 1564857)) (node (lf 1876133) (lf 134148204118086) (lf 1876133) (lf 1876133)) (lf 3293523)) (node (node (lf 6789194545579406164104) (lf 747686058225090572) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130306155323589) (lf 693636810684973078) (lf 130306155323589) (lf 130306155323589)) (lf 69826438094895) (lf 927848737299611694))) (node (node (node (lf 95118293049477) (lf 7379517368183718068248) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308986003) (lf 17247879238) (lf 16308986003) (lf 16308986003)) (node (lf 122609976631447) (lf 1062934181837635610) (lf 122609976631447) (lf 122609976631447)) (lf 9372081034555501134010)) (node (node (lf 819742003801809042) (lf 8043735265026314502172) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819325099) (lf 6272586616372495335436) (lf 12819325099) (lf 12819325099)) (node (lf 1826911) (lf 909820588183830570) (lf 1826911) (lf 1826911)) (lf 3440925)) (node (node (lf 8191210140627843072142) (lf 7822239241346715402292) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 178126521466949) (lf 7231862345302922264590) (lf 178126521466949) (lf 178126521466949)) (node (lf 16712081577) (lf 1108019656671527022) (lf 16712081577) (lf 16712081577)) (lf 3342701)) (node (node (lf 59926403915789) (lf 765700456868823054) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556239) (lf 9002758787979561713686) (lf 61028197556239) (lf 61028197556239)) (lf 16846315731) (lf 6862891436130552741904)))) (node (node (node (node (lf 13221601413) (lf 7527055287578597376016) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 747686059164614682) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448465) (lf 9002920917566147346454) (lf 14027448465) (lf 14027448465)) (lf 9298276040563618513076)) (node (node (lf 113260302041231) (lf 6715326497336932417564) (lf 113260302041231) (lf 113260302041231)) (node (lf 12416639143) (lf 6051225685288554807304) (lf 12416639143) (lf 12416639143)) (node (lf 16711885001) (lf 7748542328248197529636) (lf 16711885001) (lf 16711885001)) (lf 9445872513900345131196)) (node (node (lf 6107144219) (lf 8043591150937750011934) (lf 6107144219) (lf 6107144219)) (node (lf 12685058221) (lf 9076563773175485513740) (lf 12685058221) (lf 12685058221)) (node (lf 778321) (lf 107759522070596) (lf 778321) (lf 778321)) (lf 3359035)) (node (node (lf 1026915284316102788) (lf 8043744303011894837332) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 13490495625) (lf 7748515294555805351950) (lf 13490495625) (lf 13490495625)) (lf 1639378441600868428) (lf 3187075))) (node (node (node (lf 900803498022609028) (lf 7600977371862391160848) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 792729753094504590) (lf 909817295487451172) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8929206034056095482002) (lf 9076545766473557393434) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1144050661371822262)) (node (node (lf 7674638256168252850312) (lf 7822194192156302082076) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825655833) (lf 7453250292487068925960) (lf 3825655833) (lf 3825655833)) (node (lf 122610245066907) (lf 9002893904764476096550) (lf 122610245066907) (lf 122610245066907)) (lf 1056893)) (node (node (lf 1286173) (lf 8043708244528061857822) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 9224281840953506480140) (lf 12819292335) (lf 12819292335)) (node (lf 1712289) (lf 945866977925742662) (lf 1712289) (lf 1712289)) (lf 3162439)) (node (node (lf 92919941079177) (lf 88519813414920) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 1062927584767868942) (lf 59928551710789) (lf 59928551710789)) (lf 139104127590573) (lf 981891931351760920))) (node (node (node (lf 5167521805) (lf 7822131139562495524888) (lf 5167521805) (lf 5167521805)) (node (lf 16174686381) (lf 93469293789226) (lf 16174686381) (lf 16174686381)) (node (lf 1098999269653364932) (lf 84669777887258) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 68727731871803)) (node (node (lf 1237015) (lf 7896044218846057807900) (lf 1237015) (lf 1237015)) (node (lf 9150418326558640242840) (lf 6272532573176966791180) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6241820701) (lf 9224317884044176670758) (lf 6241820701) (lf 6241820701)) (lf 3457297)) (node (node (lf 52228882915343) (lf 7822230229749414133804) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548465) (lf 675618014128947214) (lf 1548465) (lf 1548465)) (node (lf 16443547845) (lf 1126035154961088582) (lf 16443547845) (lf 16443547845)) (lf 3539291)) (node (node (lf 102816082665643) (lf 88520081850380) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886822541) (lf 693636813369327638) (lf 130305886822541) (lf 130305886822541)) (lf 13577380161132323012656) (lf 981891933365026870))) (node (node (node (lf 774704907479523460) (lf 7527172385566955733016) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 133053390684306) (lf 137449758998598) (lf 133053390684306) (lf 133053390684306)) (node (lf 9076798002144061571222) (lf 747687702794911780) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9372076526007534436538)) (node (node (lf 963870386419851410) (lf 9371927859933582409756) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12550758555) (lf 9076491715581447454732) (lf 12550758555) (lf 12550758555)) (node (lf 6376087583) (lf 1098971775351963690) (lf 6376087583) (lf 6376087583)) (lf 3473695)) (node (node (lf 270361) (lf 7896161325630509187124) (lf 270361) (lf 270361)) (node (lf 8412670172896167502018) (lf 8707601871202370748430) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 136355549839528) (lf 3482023)) (node (node (lf 130304007577771) (lf 909815644944941070) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858300559) (lf 7453250300183650320406) (lf 114912858300559) (lf 114912858300559)) (lf 68727597867061) (lf 8043483056850111528976)))) (node (node (node (node (lf 22541666230281) (lf 7379517363785671557136) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049810471) (lf 909815645750247450) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948553) (lf 7231862351899992031258) (lf 16174948553) (lf 16174948553)) (lf 8523817079)) (node (node (lf 1187857) (lf 7600770212876601507868) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 7748326140072920563720) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 1062939679395774500) (lf 52232909840411) (lf 52232909840411)) (lf 69827243729007)) (node (node (lf 50031738740763) (lf 7527109338470707314718) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091053) (lf 9076680866765797359628) (lf 16980091053) (lf 16980091053)) (node (lf 729121) (lf 8707773037675025088580) (lf 729121) (lf 729121)) (lf 3408193)) (node (node (lf 100617059377319) (lf 9372081016405773746266) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 945833992576876558) (lf 1663051) (lf 1663051)) (lf 1639378441399271468) (lf 3391869))) (node (node (node (lf 122893) (lf 9298122862643030704144) (lf 122893) (lf 122893)) (node (lf 1450033) (lf 882796797234806822) (lf 1450033) (lf 1450033)) (node (lf 7852433491) (lf 7748398207562563272730) (lf 7852433491) (lf 7852433491)) (lf 113643749955258445950812216)) (node (node (lf 14161207443) (lf 6862972507520915324956) (lf 14161207443) (lf 14161207443)) (node (lf 8120639529) (lf 9002893888271801679880) (lf 8120639529) (lf 8120639529)) (node (lf 138003407855771) (lf 1062940778772873254) (lf 138003407855771) (lf 138003407855771)) (lf 2105597)) (node (node (lf 51129237069837) (lf 8855419026968287068190) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325167) (lf 9076743917160580661260) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 1107996566926999622) (lf 1876163) (lf 1876163)) (lf 3490125)) (node (node (lf 12416524455) (lf 1098966828892192776) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947084) (lf 1107963581578461198) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9298240007368016167084) (lf 878304192522305566))) (node (node (node (lf 24740957921293) (lf 9297915701458217795608) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550856885) (lf 107762944622660) (lf 12550856885) (lf 12550856885)) (node (lf 65426781003847) (lf 7748542322750639390746) (lf 65426781003847) (lf 65426781003847)) (lf 140204713140467)) (node (node (lf 47832447049751) (lf 9297996768450533867548) (lf 47832447049751) (lf 47832447049751)) (node (lf 67623924883483) (lf 9076437672385918910476) (lf 67623924883483) (lf 67623924883483)) (node (lf 14832853197) (lf 1107976775717994534) (lf 14832853197) (lf 14832853197)) (lf 3195157)) (node (node (lf 87421577519247) (lf 8043699245025388494892) (lf 87421577519247) (lf 87421577519247)) (node (lf 1450145) (lf 9076473702282449567758) (lf 1450145) (lf 1450145)) (node (lf 909383) (lf 9003074068540780544074) (lf 909383) (lf 909383)) (lf 3440993)) (node (node (lf 102266259734699) (lf 88520082178060) (lf 102266259734699) (lf 102266259734699)) (node (lf 8707854109071898132620) (lf 7453223278585886048278) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1153054011597390000) (lf 963886881576763476))) (node (node (node (lf 918828892453707908) (lf 9298059816646293913624) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416622757) (lf 1098993768604794962) (lf 12416622757) (lf 12416622757)) (node (lf 1777753) (lf 765702101304426532) (lf 1777753) (lf 1777753)) (lf 68727329366077)) (node (node (lf 5972893719) (lf 8043537107742221467678) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150619963546) (lf 6272640659568023879692) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967070935) (lf 909820590599782442) (lf 14967070935) (lf 14967070935)) (lf 3195173)) (node (node (lf 1319065) (lf 7896161326730020814902) (lf 1319065) (lf 1319065)) (node (lf 8412670172895966150788) (lf 7231871352502177021966) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16846266603) (lf 3195253)) (node (node (lf 103915460059277) (lf 1107974028549603342) (lf 103915460059277) (lf 103915460059277)) (node (lf 114363102478478) (lf 7453367393773962166294) (lf 114363102478478) (lf 114363102478478)) (lf 1675407238955171892) (lf 6862900443329807499280))))) (node (node (node (node (node (lf 1597573) (lf 6420241635954756255760) (lf 1597573) (lf 1597573)) (node (lf 103915460010125) (lf 88520752939030) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448841) (lf 945838390623387670) (lf 5436448841) (lf 5436448841)) (lf 139104933028021)) (node (node (lf 43433863553039) (lf 8043735262827291246616) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702859460773) (lf 1126035157578367094) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564384981) (lf 9002893903664964468772) (lf 14564384981) (lf 14564384981)) (lf 139105067245789)) (node (node (lf 972865490711134344) (lf 7600842271570151194654) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094074909) (lf 8707610877302113878028) (lf 4094074909) (lf 4094074909)) (node (lf 17114587351) (lf 1062942977930657834) (lf 17114587351) (lf 17114587351)) (lf 3457321)) (node (node (lf 160532187643941) (lf 8043735281518988918842) (lf 160532187643941) (lf 160532187643941)) (node (lf 44535120453701) (lf 765690006676520974) (lf 44535120453701) (lf 44535120453701)) (lf 15772246187) (lf 3252619))) (node (node (node (lf 1188989885655154697) (lf 9371783738148436525072) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 97318524477583) (lf 1098966830100152346) (lf 97318524477583) (lf 97318524477583)) (node (lf 185823505580115) (lf 6272640667264605274138) (lf 185823505580115) (lf 185823505580115)) (lf 136905775538359)) (node (node (lf 82209907429036952849055752) (lf 9150296715071022415900) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16577388711) (lf 738665113061720072) (lf 16577388711) (lf 16577388711)) (node (lf 67626072629275) (lf 7748398214159633039398) (lf 67626072629275) (lf 67626072629275)) (lf 140204578693311)) (node (node (lf 120409073885339) (lf 8855274911780210950174) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309023) (lf 1098955282677547020) (lf 4228309023) (lf 4228309023)) (node (lf 2105567) (lf 9224317900536851087428) (lf 2105567) (lf 2105567)) (lf 3547567)) (node (node (lf 1384489) (lf 725157614459142152) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 1125977980356050958) (lf 129207314800843) (lf 129207314800843)) (lf 130307900154029) (lf 3359103))) (node (node (node (lf 352271) (lf 6198808653873847435288) (lf 352271) (lf 352271)) (node (lf 7583703057) (lf 91270270533670) (lf 7583703057) (lf 7583703057)) (node (lf 134705007206611) (lf 7453367395972985421850) (lf 134705007206611) (lf 134705007206611)) (lf 16712130745)) (node (node (lf 5704491033) (lf 8043591149838238384156) (lf 5704491033) (lf 5704491033)) (node (lf 16711622839) (lf 1107960283043250184) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 7748542329347709157414) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3449251)) (node (node (lf 990879889489084556) (lf 9372026940224896368670) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 499761) (lf 1107962482066833420) (lf 499761) (lf 499761)) (node (lf 1941733) (lf 129749754937414) (lf 1941733) (lf 1941733)) (lf 3195219)) (node (node (lf 12416524453) (lf 725164211797442572) (lf 12416524453) (lf 12416524453)) (node (lf 112713566560397) (lf 6125012669280108625942) (lf 112713566560397) (lf 112713566560397)) (lf 8523751535) (lf 981891932425502760))) (node (node (node (lf 112709673787525) (lf 9297942723055982067736) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550856851) (lf 111061479538758) (lf 12550856851) (lf 12550856851)) (node (lf 119311441748119) (lf 945840591525789722) (lf 119311441748119) (lf 119311441748119)) (lf 140204578660539)) (node (node (lf 100615582834835) (lf 9150485866255372320796) (lf 100615582834835) (lf 100615582834835)) (node (lf 16845873339) (lf 8707538819708075819020) (lf 16845873339) (lf 16845873339)) (node (lf 14832803997) (lf 882798992835510314) (lf 14832803997) (lf 14832803997)) (lf 3424537)) (node (node (lf 7010483411371519295630) (lf 7379508373079091216430) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1613893) (lf 693632415322816526) (lf 1613893) (lf 1613893)) (node (lf 16711983305) (lf 9003074072938827055186) (lf 16711983305) (lf 16711983305)) (lf 3244397)) (node (node (lf 24741897609229) (lf 725164211931660302) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556295) (lf 7453232285785140805654) (lf 61028197556295) (lf 61028197556295)) (lf 16846348531) (lf 6346382602065745772560)))) (node (node (node (node (lf 11074084997) (lf 8043555114444149587984) (lf 11074084997) (lf 11074084997)) (node (lf 6936768500368374268044) (lf 1098966829831716886) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448525) (lf 1125982378402562070) (lf 14027448525) (lf 14027448525)) (lf 139104664330421)) (node (node (lf 113811198713999) (lf 6346391615862070296604) (lf 113811198713999) (lf 113811198713999)) (node (lf 11437260579666835849238) (lf 7231763262812585050120) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14564368585) (lf 90167336026148) (lf 14564368585) (lf 14564368585)) (lf 139104664527037)) (node (node (lf 2080612379) (lf 6862999530218191224862) (lf 2080612379) (lf 2080612379)) (node (lf 12685107373) (lf 765688907164893196) (lf 12685107373) (lf 12685107373)) (node (lf 17114587295) (lf 1125993373519167530) (lf 17114587295) (lf 17114587295)) (lf 3359031)) (node (node (lf 125905692598437) (lf 9371927876426256826426) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101460473106039078920) (lf 9224137726864941989902) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 68727060930605) (lf 3473785))) (node (node (node (lf 92919001325701) (lf 8043681215233716191248) (lf 92919001325701) (lf 92919001325701)) (node (lf 105015105872015) (lf 765702107411333156) (lf 105015105872015) (lf 105015105872015)) (node (lf 8043744303020015894674) (lf 7748380193164053757978) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140204310421719)) (node (node (lf 97316510998665) (lf 7379454319987958022172) (lf 97316510998665) (lf 97316510998665)) (node (lf 135801968320663) (lf 747672312316477448) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439131) (lf 882796791127900198) (lf 121510733439131) (lf 121510733439131)) (lf 1153061709118423230)) (node (node (lf 981886983952629915) (lf 8043681222930297585694) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325103) (lf 909804097925365772) (lf 12819325103) (lf 12819325103)) (node (lf 1810593) (lf 1107993268392411204) (lf 1810593) (lf 1810593)) (lf 3260741)) (node (node (lf 10920724719606218129416) (lf 747686057956655112) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1053962173263995074) (lf 945833994456023054) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 139104396091565) (lf 918841536031588368))) (node (node (node (lf 614443) (lf 6198817661073102192664) (lf 614443) (lf 614443)) (node (lf 16174686383) (lf 93469293461546) (lf 16174686383) (lf 16174686383)) (node (lf 990910679573217476) (lf 909811792090808346) (lf 990910679573217476) (lf 990910679573217476)) (lf 2056315)) (node (node (lf 151738242007064) (lf 7379535384781250838556) (lf 151738242007064) (lf 151738242007064)) (node (lf 12416524441) (lf 9224281838754483224584) (lf 12416524441) (lf 12416524441)) (node (lf 6241869901) (lf 945847188595556390) (lf 6241869901) (lf 6241869901)) (lf 3211529)) (node (node (lf 17044242358287) (lf 8043618178033072422952) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564849) (lf 6051207674188580175886) (lf 1564849) (lf 1564849)) (node (lf 16443613413) (lf 135247849963590) (lf 16443613413) (lf 16443613413)) (lf 3342675)) (node (node (lf 1400875) (lf 765700456734605324) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 7453178242589612261398) (lf 114912724033677) (lf 114912724033677)) (lf 1974385) (lf 954870335063883822))) (node (node (node (lf 112710479093893) (lf 7896026202248525037592) (lf 112710479093893) (lf 112710479093893)) (node (lf 102266796671122) (lf 134151224066118) (lf 102266796671122) (lf 102266796671122)) (node (lf 135804116164759) (lf 9003074042152501477402) (lf 135804116164759) (lf 135804116164759)) (lf 9372081034555501002938)) (node (node (lf 963857191877664914) (lf 8855419025868775440412) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819325083) (lf 693631313126834188) (lf 12819325083) (lf 12819325083)) (node (lf 6376087639) (lf 945849385739665450) (lf 6376087639) (lf 6376087639)) (lf 3473693)) (node (node (lf 1318945) (lf 7822257255745224917044) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 738668408912248846) (lf 117111747322053) (lf 117111747322053)) (node (lf 16174882985) (lf 1126035154961088622) (lf 16174882985) (lf 16174882985)) (lf 3285391)) (node (node (lf 90673421238059478307651596) (lf 882794047180668942) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028197523471) (lf 9076545764274534137878) (lf 61028197523471) (lf 61028197523471)) (lf 2056435) (lf 7379400270195359711248)))) (node (node (node (node (lf 13221798021) (lf 8043564121643404345360) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 765700457674129434) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432137) (lf 9076707893861119770646) (lf 14027432137) (lf 14027432137)) (lf 9150688575524852891828)) (node (node (lf 113261375783055) (lf 6862900449926877265948) (lf 113261375783055) (lf 113261375783055)) (node (lf 12416639127) (lf 7231817306008113594376) (lf 12416639127) (lf 12416639127)) (node (lf 14564270233) (lf 909817292064899108) (lf 14564270233) (lf 14564270233)) (lf 9445872513900345000124)) (node (node (lf 50031738724379) (lf 6863008537417445982238) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058205) (lf 882782497476739084) (lf 12685058205) (lf 12685058205)) (node (lf 761945) (lf 1098986069003124804) (lf 761945) (lf 761945)) (lf 3522875)) (node (node (lf 1026919682362613892) (lf 9298122900026426048596) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14027399305) (lf 882783599672721422) (lf 14027399305) (lf 14027399305)) (lf 1639378441600868396) (lf 3219847))) (node (node (node (lf 900812294115631236) (lf 8043699229632225706000) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 855780697969082510) (lf 945846092506480676) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 1744981) (lf 9224119719063502241818) (lf 1744981) (lf 1744981)) (lf 1117028513516011702)) (node (node (lf 7674638256168252833928) (lf 8043555121041219354652) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825639449) (lf 765686710825992200) (lf 3825639449) (lf 3825639449)) (node (lf 122610245001371) (lf 9076680881059448520742) (lf 122610245001371) (lf 122610245001371)) (lf 1056889)) (node (node (lf 1946378253) (lf 8855364983772758523934) (lf 1946378253) (lf 1946378253)) (node (lf 12819292319) (lf 8707809035685718540300) (lf 12819292319) (lf 12819292319)) (node (lf 9445732885817342951584) (lf 1062960569982206022) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3211591)) (node (node (lf 11342766245) (lf 909815644542287880) (lf 11342766245) (lf 11342766245)) (node (lf 42336231399437) (lf 9003074035555431710734) (lf 42336231399437) (lf 42336231399437)) (lf 130307497500845) (lf 878288799225069596))) (node (node (node (lf 3020136461) (lf 8043492068447412797464) (lf 3020136461) (lf 3020136461)) (node (lf 11879653521) (lf 1098971778372239402) (lf 11879653521) (lf 11879653521)) (node (lf 1098999269854716100) (lf 1098962979258941466) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 69827243499579)) (node (node (lf 30238650343447) (lf 8043618171436002656284) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 639588117598289932) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 1062940778907402278) (lf 6241755165) (lf 6241755165)) (lf 3490065)) (node (node (lf 52231030431771) (lf 7527109346167288709164) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548449) (lf 7453160223793056235534) (lf 1548449) (lf 1548449)) (node (lf 16443547813) (lf 945866979804856394) (lf 16443547813) (lf 16443547813)) (lf 3318163)) (node (node (lf 129204361732267) (lf 909815644810723340) (lf 129204361732267) (lf 129204361732267)) (node (lf 130306960629901) (lf 9002704744784033169430) (lf 130306960629901) (lf 130306960629901)) (lf 13577380161132188794928) (lf 954870335869190202))) (node (node (node (lf 918820095555379332) (lf 7822320290746845429784) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 133053390700690) (lf 945866983227408458) (lf 133053390700690) (lf 133053390700690)) (node (lf 1108004270019068054) (lf 8707610890496253411364) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2072701)) (node (node (lf 1253401) (lf 9372080982320913285148) (lf 1253401) (lf 1253401)) (node (lf 16845856939) (lf 738667309400621068) (lf 16845856939) (lf 16845856939)) (node (lf 8523604055) (lf 1107978974740922410) (lf 8523604055) (lf 8523604055)) (lf 3490079)) (node (node (lf 270353) (lf 8855392017465150701620) (lf 270353) (lf 270353)) (node (lf 7822338331541218279556) (lf 738668411596603406) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131956697792680) (lf 3506545)) (node (node (lf 103915460059301) (lf 945844441963970574) (lf 103915460059301) (lf 103915460059301)) (node (lf 122609439694991) (lf 765694407407386646) (lf 122609439694991) (lf 122609439694991)) (lf 1675407239156768852) (lf 9297861653864642740240)))) (node (node (node (node (lf 40133852274697) (lf 7379535378184181071888) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026049810447) (lf 945844442769276954) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027399313) (lf 738675005982015514) (lf 14027399313) (lf 14027399313)) (lf 8121147479)) (node (node (lf 9346855575561) (lf 7822131141761518780444) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819292327) (lf 8707556831907562078216) (lf 12819292327) (lf 12819292327)) (node (lf 67626341195803) (lf 1107975676206366756) (lf 67626341195803) (lf 67626341195803)) (lf 69826975227999)) (node (node (lf 6107389979) (lf 7600896314765679738910) (lf 6107389979) (lf 6107389979)) (node (lf 4228341815) (lf 909804095509413900) (lf 4228341815) (lf 4228341815)) (node (lf 106390194915959185433296928) (lf 909834884250943556) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440961)) (node (node (lf 100067236446375) (lf 9372081028500401651824) (lf 100067236446375) (lf 100067236446375)) (node (lf 5302231115) (lf 1062927584633339918) (lf 5302231115) (lf 5302231115)) (lf 132507057873101) (lf 3416479))) (node (node (node (lf 221197) (lf 9298140877041540218896) (lf 221197) (lf 221197)) (node (lf 3288703017) (lf 91270270205990) (lf 3288703017) (lf 3288703017)) (node (lf 7852433477) (lf 765696606430642202) (lf 7852433477) (lf 7852433477)) (lf 13872528070710259286072)) (node (node (lf 1269907) (lf 7379481341585722294300) (lf 1269907) (lf 1269907)) (node (lf 8120639513) (lf 909801896486158344) (lf 8120639513) (lf 8120639513)) (node (lf 138003407790235) (lf 91266847653926) (lf 138003407790235) (lf 138003407790235)) (lf 2105593)) (node (node (lf 85837127663781805736280076) (lf 9150566932148176764958) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325151) (lf 1062926485256241164) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 1126010965704917062) (lf 1990891) (lf 1990891)) (lf 3539277)) (node (node (lf 11342766217) (lf 1107974028146950152) (lf 11342766217) (lf 11342766217)) (node (lf 114912724082885) (lf 1125977980356378638) (lf 114912724082885) (lf 114912724082885)) (lf 8855504637150434525356) (lf 918841536971112478))) (node (node (node (lf 42333143965709) (lf 7379472332187444281368) (lf 42333143965709) (lf 42333143965709)) (node (lf 12282405011) (lf 909834887673495620) (lf 12282405011) (lf 12282405011)) (node (lf 47834326425623) (lf 8707773014585280905242) (lf 47834326425623) (lf 47834326425623)) (lf 140204713140459)) (node (node (lf 1252030385236410391) (lf 9371783744745506291740) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 11585104751533025091626) (lf 7231799293808627335180) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16980353243) (lf 1125991174495911974) (lf 16980353243) (lf 16980353243)) (lf 3277077)) (node (node (lf 122606218076311) (lf 9298077842039919706156) (lf 122606218076311) (lf 122606218076311)) (node (lf 9445588753034933305504) (lf 9224047654872394416142) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 909351) (lf 9076861044835752968266) (lf 909351) (lf 909351)) (lf 3473761)) (node (node (lf 128654538801323) (lf 1098966829160628236) (lf 128654538801323) (lf 128654538801323)) (node (lf 8707854109071898083468) (lf 738672809643114518) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577896691) (lf 981901280086278228))) (node (node (node (lf 1171471) (lf 9371846792941266337816) (lf 1171471) (lf 1171471)) (node (lf 16443187381) (lf 1126015366369067090) (lf 16443187381) (lf 16443187381)) (node (lf 5973401625) (lf 765702103988781092) (lf 5973401625) (lf 5973401625)) (lf 114852675792889672658288700)) (node (node (lf 84628054252200188107210760) (lf 6862963501421172195358) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124085) (lf 7231871351402665394188) (lf 4094124085) (lf 4094124085)) (node (lf 14967070927) (lf 9002920928561263624234) (lf 14967070927) (lf 14967070927)) (lf 3260709)) (node (node (lf 1319057) (lf 8043681238323460374586) (lf 1319057) (lf 1319057)) (node (lf 5302198343) (lf 747675608167006222) (lf 5302198343) (lf 5302198343)) (lf 15906726091) (lf 3228021)) (node (node (lf 130303739125901) (lf 1125988427059118094) (lf 130303739125901) (lf 130303739125901)) (node (lf 999913480378728590) (lf 7748515298953851863062) (lf 999913480378728590) (lf 999913480378728590)) (lf 139104664576213) (lf 7379409277394614468624))))) (node (node (node (node (node (lf 1597587) (lf 6862963493724590800912) (lf 1597587) (lf 1597587)) (node (lf 130304812884133) (lf 945844442500841494) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436448785) (lf 82470754631702) (lf 5436448785) (lf 5436448785)) (lf 136905641074869)) (node (node (lf 5301854223) (lf 8043744270026546003992) (lf 5301854223) (lf 5301854223)) (node (lf 1098981675520925860) (lf 630578719320277000) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384969) (lf 909817289648947236) (lf 14564384969) (lf 14564384969)) (lf 139105067180253)) (node (node (lf 972878685320454294) (lf 8043564129339985739806) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094009373) (lf 747674511339733004) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 9003074050948594499626) (lf 14967038111) (lf 14967038111)) (lf 3244331)) (node (node (lf 160532187676709) (lf 8855419042361449857082) (lf 160532187676709) (lf 160532187676709)) (node (lf 40136939708425) (lf 7453250295785603809294) (lf 40136939708425) (lf 40136939708425)) (lf 1126029664986939562) (lf 3408249))) (node (node (node (lf 1188989886728962057) (lf 7527172381168909221904) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 105015105904807) (lf 1107974029354909722) (lf 105015105904807) (lf 105015105904807)) (node (lf 185823505596499) (lf 7231871359099246788634) (lf 185823505596499) (lf 185823505596499)) (lf 140204444672215)) (node (node (lf 79724190736521) (lf 9297870667660967264284) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577388695) (lf 6272640657369000624136) (lf 16577388695) (lf 16577388695)) (node (lf 104576584825608357357895706) (lf 765703203500408870) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1153061709118619870)) (node (node (lf 120409073901723) (lf 9150422816960100646942) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228243487) (lf 1107962482066505740) (lf 4228243487) (lf 4228243487)) (node (lf 1826977) (lf 1062957271581818948) (lf 1826977) (lf 1826977)) (lf 3178821)) (node (node (lf 22542605918217) (lf 725162012505718792) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478226456770) (lf 909805197436993550) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 139104396091621) (lf 3383707))) (node (node (node (lf 614415) (lf 6862891440528599253016) (lf 614415) (lf 614415)) (node (lf 11879702701) (lf 141298385141798) (lf 11879702701) (lf 11879702701)) (node (lf 134704470319301) (lf 7748515301152875118618) (lf 134704470319301) (lf 134704470319301)) (lf 16712114393)) (node (node (lf 5704687641) (lf 6863008536317934354460) (lf 5704687641) (lf 5704687641)) (node (lf 12416622761) (lf 7748542312855034740744) (lf 12416622761) (lf 12416622761)) (node (lf 9224362949183415074970) (lf 909818391576526886) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3482023)) (node (node (lf 990895282853224602) (lf 9372080983420424912926) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 96718788214909369626001440) (lf 1125976880844750860) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2007269) (lf 1099008059235991622) (lf 2007269) (lf 2007269)) (lf 3227987)) (node (node (lf 11342749833) (lf 738678858970333196) (lf 11342749833) (lf 11342749833)) (node (lf 121509793849485) (lf 6272586621870053474326) (lf 121509793849485) (lf 121509793849485)) (lf 69826572574799) (lf 954870334929666092))) (node (node (node (lf 112710479126669) (lf 7379508360984463310872) (lf 112710479126669) (lf 112710479126669)) (node (lf 16308986039) (lf 115459526115398) (lf 16308986039) (lf 16308986039)) (node (lf 135804250415255) (lf 9002956948562189631514) (lf 135804250415255) (lf 135804250415255)) (lf 138004481663163)) (node (node (lf 100615985504407) (lf 8043699236229295472668) (lf 100615985504407) (lf 100615985504407)) (node (lf 103916399583387) (lf 675616917301673996) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353229) (lf 9002893906963499352106) (lf 16980353229) (lf 16980353229)) (lf 3375389)) (node (node (lf 8191210140627843104918) (lf 7822347324439237607470) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 178125984563269) (lf 9002704740385986658318) (lf 178125984563269) (lf 178125984563269)) (node (lf 16711983273) (lf 1108000964973805650) (lf 16711983273) (lf 16711983273)) (lf 3260781)) (node (node (lf 59926403964965) (lf 738678859104550926) (lf 59926403964965) (lf 59926403964965)) (node (lf 43435743043599) (lf 7748380190965030502422) (lf 43435743043599) (lf 43435743043599)) (lf 16577880275) (lf 6420169578360718196752)))) (node (node (node (node (lf 13221568645) (lf 9297933711458680799248) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488486564) (lf 1125988427595989014) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448521) (lf 7748542320551616135190) (lf 14027448521) (lf 14027448521)) (lf 134705544077493)) (node (node (lf 113811198828687) (lf 6420178592157042720796) (lf 113811198828687) (lf 113811198828687)) (node (lf 11437512784544570728486) (lf 5682272789415183171592) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16711885013) (lf 1098968476817080356) (lf 16711885013) (lf 16711885013)) (lf 139104664395965)) (node (node (lf 32437673631771) (lf 7379508364282998194206) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107357) (lf 7748398199865981878284) (lf 12685107357) (lf 12685107357)) (node (lf 778333) (lf 909834881834991684) (lf 778333) (lf 778333)) (lf 3424567)) (node (node (lf 99517145063557) (lf 9298239979323086733370) (lf 99517145063557) (lf 99517145063557)) (node (lf 14027399365) (lf 882783596988366862) (lf 14027399365) (lf 14027399365)) (lf 62129722466349) (lf 3506553))) (node (node (node (lf 110512261177481) (lf 9150485859658302554128) (lf 110512261177481) (lf 110512261177481)) (node (lf 7010555477762724118670) (lf 882795697723179044) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8929188018558074372242) (lf 747682207921127450) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140204310192311)) (node (node (lf 6493974569610265067656) (lf 8043537106642709839900) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 9076653869361651826838) (lf 9076545756577952743432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 7748515307749944885286) (lf 122610245066955) (lf 122610245066955)) (lf 1153061708849987774)) (node (node (lf 981886983818403986) (lf 7600977379558972555294) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819325087) (lf 9002920912068589207564) (lf 12819325087) (lf 12819325087)) (node (lf 1777873) (lf 1126007667170328644) (lf 1777873) (lf 1777873)) (lf 3293509)) (node (node (lf 97318121824421) (lf 765700456466169864) (lf 97318121824421) (lf 97318121824421)) (node (lf 1053962173398212802) (lf 9002956941965119864846) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 132507057627309) (lf 981891930814890000))) (node (node (node (lf 1155085) (lf 6862900447727854010392) (lf 1155085) (lf 1155085)) (node (lf 11879686313) (lf 909820594022334506) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269854716114) (lf 945840589646643226) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 69827377979483)) (node (node (lf 151738242203672) (lf 7527109337371195686940) (lf 151738242203672) (lf 151738242203672)) (node (lf 16711622825) (lf 9003074032256896827400) (lf 16711622825) (lf 16711622825)) (node (lf 8389369947) (lf 9002956955159259398182) (lf 8389369947) (lf 8389369947)) (lf 3375377)) (node (node (lf 34636696870935) (lf 7822320299542938452008) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564833) (lf 6272568603073497448462) (lf 1564833) (lf 1564833)) (node (lf 15906676933) (lf 137447141654598) (lf 15906676933) (lf 15906676933)) (lf 3359067)) (node (node (lf 32438747504683) (lf 882794047046451212) (lf 32438747504683) (lf 32438747504683)) (node (lf 130306155323533) (lf 7748326147769501958166) (lf 130306155323533) (lf 130306155323533)) (lf 62129856946257) (lf 981891933230809140))) (node (node (node (lf 112711552835717) (lf 7379535382582227583000) (lf 112711552835717) (lf 112711552835717)) (node (lf 133053390700724) (lf 135250735710278) (lf 133053390700724) (lf 133053390700724)) (node (lf 1108007568621101266) (lf 1098962979259269146) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 9372081034554964132026)) (node (node (lf 963870386017198226) (lf 9150566931048665137180) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16845889723) (lf 7748326142271943819276) (lf 16845889723) (lf 16845889723)) (node (lf 6376087631) (lf 1062942977796128810) (lf 6376087631) (lf 6376087631)) (lf 3359007)) (node (node (lf 270367) (lf 8043618184630142189620) (lf 270367) (lf 270367)) (node (lf 125907840344261) (lf 7453223274187839537166) (lf 125907840344261) (lf 125907840344261)) (lf 16711753897) (lf 3408241)) (node (node (lf 97318390292645) (lf 1157532865903755278) (lf 97318390292645) (lf 97318390292645)) (node (lf 61029271330831) (lf 7231889371298733047830) (lf 61029271330831) (lf 61029271330831)) (lf 1990867) (lf 7526974222785304559632)))) (node (node (node (node (lf 882795696314450053) (lf 7379508356586416799760) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 8707709976289488437388) (lf 882794047985975322) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948557) (lf 9003074039953478221846) (lf 16174948557) (lf 16174948557)) (lf 9298262528114529304756)) (node (node (lf 927837191354318991) (lf 7379409283991684235292) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16577405111) (lf 693629114103578632) (lf 16577405111) (lf 16577405111)) (node (lf 16711884953) (lf 9002920925262728740900) (lf 16711884953) (lf 16711884953)) (lf 9445872513899808129212)) (node (node (lf 3959676955) (lf 8043600158137004769310) (lf 3959676955) (lf 3959676955)) (node (lf 16980091061) (lf 8707745985290935238668) (lf 16980091061) (lf 16980091061)) (node (lf 1056861) (lf 1107993268392083524) (lf 1056861) (lf 1056861)) (lf 3350935)) (node (node (lf 1026919682631049348) (lf 9371909876321398472788) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14564270217) (lf 9002893891570336563214) (lf 14564270217) (lf 14564270217)) (lf 1639371844329504812) (lf 3244411))) (node (node (node (lf 900812294652502148) (lf 9298077826646756917264) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 855780697969049742) (lf 765703206922960934) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327135158341) (lf 7231889373497756303386) (lf 64327135158341) (lf 64327135158341)) (lf 1144050111280234678)) (node (node (lf 10403111059) (lf 9297933718055750565916) (lf 10403111059) (lf 10403111059)) (node (lf 8120639541) (lf 882780298453483528) (lf 8120639541) (lf 8120639541)) (node (lf 138003407855819) (lf 909818389160575014) (lf 138003407855819) (lf 138003407855819)) (lf 1056881)) (node (node (lf 4093878299) (lf 8043735266125826129950) (lf 4093878299) (lf 4093878299)) (node (lf 17114325175) (lf 945832894944395276) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 111058056986694) (lf 1925349) (lf 1925349)) (lf 3424585)) (node (node (lf 97318121824393) (lf 945844441561317384) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928551710733) (lf 9076861011850404134926) (lf 59928551710733) (lf 59928551710733)) (lf 139104127393965) (lf 878304192388087836))) (node (node (node (lf 5167620109) (lf 6715371531134182948888) (lf 5167620109) (lf 5167620109)) (node (lf 16174686377) (lf 1107978977626996778) (lf 16174686377) (lf 16174686377)) (node (lf 1761367) (lf 1107970178647900186) (lf 1761367) (lf 1761367)) (lf 1702428837122097210)) (node (node (lf 47830836387863) (lf 8855274910680699322396) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638576050203) (lf 7748272099076415275020) (lf 34638576050203) (lf 34638576050203)) (node (lf 8389369885) (lf 9003074048749571244070) (lf 8389369885) (lf 8389369885)) (lf 3522833)) (node (node (lf 86440483642843358226989070) (lf 8043618180232095678508) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1515697) (lf 8707538820807587446798) (lf 1515697) (lf 1515697)) (node (lf 15369543845) (lf 9002956974950468698186) (lf 15369543845) (lf 15369543845)) (lf 3375457)) (node (node (lf 129205167038635) (lf 945844441829752844) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132676) (lf 9224065673668950442006) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16175177905) (lf 981891933633462330))) (node (node (node (lf 918828891648401540) (lf 7896107267041817853976) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482805) (lf 1098989370558283850) (lf 1482805) (lf 1482805)) (node (lf 1108007568621101206) (lf 747687705479266340) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 68727732084845)) (node (node (lf 1677910025) (lf 6862945487022662680606) (lf 1677910025) (lf 1677910025)) (node (lf 16845856923) (lf 7453223273088327909388) (lf 16845856923) (lf 16845856923)) (node (lf 6375989279) (lf 1125993373518839850) (lf 6375989279) (lf 6375989279)) (lf 3522847)) (node (node (lf 1319071) (lf 9298113875234985246772) (lf 1319071) (lf 1319071)) (node (lf 8412634141899923931268) (lf 9002749776382260445198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136354744303784) (lf 3539313)) (node (node (lf 95119232770189) (lf 1062938032275816462) (lf 95119232770189) (lf 95119232770189)) (node (lf 122059751022794) (lf 9002776802378071228438) (lf 122059751022794) (lf 122059751022794)) (lf 1675407239156768820) (lf 9371648630159615164432)))) (node (node (node (node (lf 40134926016521) (lf 7527109330774125920272) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049777679) (lf 1157540563290570778) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948497) (lf 7453223280784909303834) (lf 16174948497) (lf 16174948497)) (lf 8523800631)) (node (node (lf 82208726765350394861289480) (lf 7895918118056491204636) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12819292311) (lf 693629116787933192) (lf 12819292311) (lf 12819292311)) (node (lf 67626072694859) (lf 7231889380094826070054) (lf 67626072694859) (lf 67626072694859)) (lf 115457138711704186634616894)) (node (node (lf 102815008792731) (lf 7822257243650597011486) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341807) (lf 945832893065248780) (lf 4228341807) (lf 4228341807)) (node (lf 1827037) (lf 9002920942854914785348) (lf 1827037) (lf 1827037)) (lf 3473729)) (node (node (lf 11678318759) (lf 88520082333708) (lf 11678318759) (lf 11678318759)) (node (lf 120410416455883) (lf 78072708120590) (lf 120410416455883) (lf 120410416455883)) (lf 132507057873069) (lf 3473789))) (node (node (node (lf 352269) (lf 9371927853336512643088) (lf 352269) (lf 352269)) (node (lf 3288702993) (lf 141298384814118) (lf 3288702993) (lf 3288702993)) (node (lf 119311307530437) (lf 9002776804577094483994) (lf 119311307530437) (lf 119311307530437)) (lf 13872528070710125068344)) (node (node (lf 14161240211) (lf 7527055294175667142684) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 1062924286098456584) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675210) (lf 1098969576328708134) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105585)) (node (node (lf 103914386186381) (lf 9298140884738121613342) (lf 103914386186381) (lf 103914386186381)) (node (lf 516157) (lf 9003074034455920082956) (lf 516157) (lf 516157)) (node (lf 1925315) (lf 115456103563334) (lf 1925315) (lf 1925315)) (lf 3440975)) (node (node (lf 97318121808009) (lf 1125988426656464904) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724082829) (lf 9076897040647423164430) (lf 114912724082829) (lf 114912724082829)) (lf 9298240007368015970476) (lf 963877533244899358))) (node (node (node (lf 42334217707533) (lf 7895981166252251250712) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308953269) (lf 945863684692525124) (lf 16308953269) (lf 16308953269)) (node (lf 65426781003799) (lf 909811794506760218) (lf 65426781003799) (lf 65426781003799)) (lf 139105067163867)) (node (node (lf 1252047977422454807) (lf 7527172387765978988572) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 11585104751533025091610) (lf 675616914617319436) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832853149) (lf 882798990151155754) (lf 14832853149) (lf 14832853149)) (lf 3293461)) (node (node (lf 105014032031887) (lf 7822347323339725979692) (lf 105014032031887) (lf 105014032031887)) (node (lf 1614019) (lf 7231817309306648477710) (lf 1614019) (lf 1614019)) (node (lf 974919) (lf 1098989367538335818) (lf 974919) (lf 974919)) (lf 3490145)) (node (node (lf 128655344107691) (lf 1107974028415385612) (lf 128655344107691) (lf 128655344107691)) (node (lf 1695823) (lf 9224110709665224228886) (lf 1695823) (lf 1695823)) (lf 16846332147) (lf 981902379597906006))) (node (node (node (lf 2080514063) (lf 9298077831044803428376) (lf 2080514063) (lf 2080514063)) (node (lf 12685058213) (lf 1126029660020228204) (lf 12685058213) (lf 12685058213)) (node (lf 5973385241) (lf 882795691616272420) (lf 5973385241) (lf 5973385241)) (lf 114852675792889672121417788)) (node (node (lf 101715094462601) (lf 8043555122140730982430) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094124077) (lf 747674508655378444) (lf 4094124077) (lf 4094124077)) (node (lf 17114587355) (lf 9076707904856236048426) (lf 17114587355) (lf 17114587355)) (lf 3309861)) (node (node (lf 1351717) (lf 8043699252721969889338) (lf 1351717) (lf 1351717)) (node (lf 5839069255) (lf 7453232281387094294542) (lf 5839069255) (lf 5839069255)) (lf 15906726059) (lf 3277173)) (node (node (lf 97318390243469) (lf 738678859641421846) (lf 97318390243469) (lf 97318390243469)) (node (lf 122059751022734) (lf 882787997719232534) (lf 122059751022734) (lf 122059751022734)) (lf 134706483601589) (lf 7526983229984559317008))))) (node (node (node (node (node (lf 13020315780) (lf 7527046280379342618640) (lf 13020315780) (lf 13020315780)) (node (lf 130303739076749) (lf 1062938032812687382) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416017) (lf 1098960780235685910) (lf 5436416017) (lf 5436416017)) (lf 139104664461525)) (node (node (lf 43433863667727) (lf 9372080980121890029592) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 8707493781512778776584) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 945846087204782116) (lf 16711885015) (lf 16711885015)) (lf 139105067180221)) (node (node (lf 972878685320454280) (lf 8855220868584682405918) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107741) (lf 9002758782482003574796) (lf 8389107741) (lf 8389107741)) (node (lf 17114587343) (lf 1098971775352291370) (lf 17114587343) (lf 17114587343)) (lf 3391789)) (node (node (lf 99517413531813) (lf 9150566947541339553850) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453641) (lf 765690009360875534) (lf 44535120453641) (lf 44535120453641)) (lf 1941613) (lf 3424633))) (node (node (node (lf 84122371432581) (lf 7822320286348798918672) (lf 84122371432581) (lf 84122371432581)) (node (lf 96218744414351) (lf 1125988427864424474) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953392339) (lf 747682205236772890) (lf 120410953392339) (lf 120410953392339)) (lf 140204444672183)) (node (node (lf 114908697059469) (lf 9371657643955939688476) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015642742935) (lf 747672309632122888) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733439179) (lf 9076563787469136674854) (lf 121510733439179) (lf 121510733439179)) (lf 1153061709118619838)) (node (node (lf 837756402579759250) (lf 9297996769550045495326) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8523341855) (lf 1125976880844423180) (lf 8523341855) (lf 8523341855)) (node (lf 1810649) (lf 9003074065242245660740) (lf 1810649) (lf 1810649)) (lf 3195205)) (node (node (lf 26940786647049) (lf 725164211529007112) (lf 26940786647049) (lf 26940786647049)) (node (lf 981897982156300482) (lf 9002920913168100835342) (lf 981897982156300482) (lf 981897982156300482)) (lf 132507057823917) (lf 3506559))) (node (node (node (lf 352283) (lf 7379400274593406222360) (lf 352283) (lf 352283)) (node (lf 11879702697) (lf 1107976778603741222) (lf 11879702697) (lf 11879702697)) (node (lf 134704738771141) (lf 882790196742488090) (lf 134704738771141) (lf 134704738771141)) (lf 16712114361)) (node (node (lf 5704687645) (lf 7379517370382741323804) (lf 5704687645) (lf 5704687645)) (node (lf 12416622745) (lf 8707773004689676255240) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956382669815962) (lf 9076707902657212792870) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3514795)) (node (node (lf 990895282853224588) (lf 7379508369780556333096) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564861) (lf 9076897039547911536652) (lf 1564861) (lf 1564861)) (node (lf 1876165) (lf 1108015258624950342) (lf 1876165) (lf 1876165)) (lf 3277139)) (node (node (lf 11879653513) (lf 1157515273583230988) (lf 11879653513) (lf 11879653513)) (node (lf 130305886871693) (lf 7231817313704694988822) (lf 130305886871693) (lf 130305886871693)) (lf 69826572574767) (lf 981891932693938220))) (node (node (node (lf 112711552868493) (lf 9297969744653746339864) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308953235) (lf 10805428294) (lf 16308953235) (lf 16308953235)) (node (lf 135804653068499) (lf 9076743924857162055706) (lf 135804653068499) (lf 135804653068499)) (lf 9372081034555501134042)) (node (node (lf 118209782210711) (lf 9298077833243826683932) (lf 118209782210711) (lf 118209782210711)) (node (lf 138001394393259) (lf 9076473701182937939980) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832738461) (lf 9076680883258471776298) (lf 14832738461) (lf 14832738461)) (lf 3391773)) (node (node (lf 8191210140627843104910) (lf 8043708253324154880046) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178126521434181) (lf 6125057700878335901710) (lf 178126521434181) (lf 178126521434181)) (node (lf 16712081609) (lf 1099008059236008044) (lf 16712081609) (lf 16712081609)) (lf 3309933)) (node (node (lf 59926403964941) (lf 747686058359308302) (lf 59926403964941) (lf 59926403964941)) (node (lf 52232104534031) (lf 747680008897871894) (lf 52232104534031) (lf 52232104534031)) (lf 2023667) (lf 6641530507245635469328)))) (node (node (node (node (lf 11074117765) (lf 9371720687753653223440) (lf 11074117765) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 738678859909857306) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174948559) (lf 909809595483504662) (lf 16174948559) (lf 16174948559)) (lf 9298276040563618513108)) (node (node (lf 95668115996815) (lf 6641539521041959993372) (lf 95668115996815) (lf 95668115996815)) (node (lf 11437512784544570728470) (lf 7453160220494521352200) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14564368537) (lf 1107975676206039076) (lf 14564368537) (lf 14564368537)) (lf 9445872513900345131228)) (node (node (lf 50029859676187) (lf 7822230222052832739358) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091067) (lf 765688909849247756) (lf 16980091067) (lf 16980091067)) (node (lf 778329) (lf 945863679390826564) (lf 778329) (lf 778329)) (lf 3506487)) (node (node (lf 1026919682631073957) (lf 9371927886321861476428) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14564270277) (lf 7453367389375915655182) (lf 14564270277) (lf 14564270277)) (lf 68726792233005) (lf 3539321))) (node (node (node (lf 756688309946753156) (lf 9298059812248247402512) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 855780697969082534) (lf 90170758578212) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 8929206032956583854226) (lf 9002758790178584969242) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1144050661371822294)) (node (node (lf 7674638256168252850316) (lf 6862963500321660567580) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655861) (lf 765686708141637640) (lf 3825655861) (lf 3825655861)) (node (lf 138003676356819) (lf 882796793812254758) (lf 138003676356819) (lf 138003676356819)) (lf 1056895)) (node (node (lf 981886983952621714) (lf 8043699237328807100446) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325179) (lf 9076707888363561631756) (lf 17114325179) (lf 17114325179)) (node (lf 1777825) (lf 9076897070334237114436) (lf 1777825) (lf 1777825)) (lf 3342661)) (node (node (lf 101716168335525) (lf 882794046778015752) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 9076743918260092289038) (lf 1679437) (lf 1679437)) (lf 139104127590605) (lf 963877532842246168))) (node (node (node (lf 1946296333) (lf 7379409281792660979736) (lf 1946296333) (lf 1946296333)) (node (lf 11879686289) (lf 945849391041364010) (lf 11879686289) (lf 11879686289)) (node (lf 1098997070630109380) (lf 1062934181703106586) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 69827377979451)) (node (node (lf 151738242203676) (lf 7822257242551085383708) (lf 151738242203676) (lf 151738242203676)) (node (lf 16711622809) (lf 1107960283043577864) (lf 16711622809) (lf 16711622809)) (node (lf 6241869853) (lf 9076743931454231822374) (lf 6241869853) (lf 6241869853)) (lf 3440913)) (node (node (lf 34636696870927) (lf 7527055302971760164908) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548473) (lf 7231799294908138962958) (lf 1548473) (lf 1548473)) (node (lf 15906676901) (lf 1108019656671526982) (lf 15906676901) (lf 15906676901)) (lf 3440987)) (node (node (lf 1342104577880981547) (lf 1157532865769537548) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 121509793800333) (lf 8707556839604143472662) (lf 121509793800333) (lf 121509793800333)) (lf 111225898279995991998988336) (lf 963877534855512118))) (node (node (node (lf 112711552966797) (lf 8043618169236979400728) (lf 112711552966797) (lf 112711552966797)) (node (lf 133053122248850) (lf 141303753916486) (lf 133053122248850) (lf 133053122248850)) (node (lf 999917878962176150) (lf 1107970178648227866) (lf 999917878962176150) (lf 999917878962176150)) (lf 9298289549712696230074)) (node (node (lf 963870386419859607) (lf 9298140883638609985564) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 138001528610987) (lf 693631315811188748) (lf 138001528610987) (lf 138001528610987)) (node (lf 8523604059) (lf 93465870909482) (lf 8523604059) (lf 8523604059)) (lf 3408159)) (node (node (lf 270365) (lf 7822347327737772490804) (lf 270365) (lf 270365)) (node (lf 125908377247941) (lf 7748371179367729233934) (lf 125908377247941) (lf 125908377247941)) (lf 136355549839560) (lf 3457393)) (node (node (lf 97318390292621) (lf 88520216068110) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465358) (lf 765694404723032086) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2007157) (lf 7600761199080276983824)))) (node (node (node (node (lf 1122313) (lf 7822230214356251344912) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 88521021374490) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 1107967979624972310) (lf 14027432081) (lf 14027432081)) (lf 2023543)) (node (node (lf 113261375897743) (lf 7526983236581629083676) (lf 113261375897743) (lf 113261375897743)) (node (lf 101717107859607) (lf 7453178234893030866952) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 945846089083928612) (lf 1794139) (lf 1794139)) (lf 9445872510601273245884)) (node (node (lf 6107160603) (lf 7379535385880762466334) (lf 6107160603) (lf 6107160603)) (node (lf 12684992669) (lf 882782500161093644) (lf 12684992669) (lf 12684992669)) (node (lf 1056857) (lf 7748542345840383574084) (lf 1056857) (lf 1056857)) (lf 3375425)) (node (node (lf 1368103) (lf 9298239996915272777818) (lf 1368103) (lf 1368103)) (node (lf 972891882211803272) (lf 909805195021041678) (lf 972891882211803272) (lf 972891882211803272)) (lf 13429788193594314162220) (lf 3375485))) (node (node (node (lf 900812294652559497) (lf 8043708236831480463376) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 855780147877691534) (lf 1157518573862993958) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5704933445) (lf 765696603746287642) (lf 5704933445) (lf 5704933445)) (lf 2039929)) (node (node (lf 1237139) (lf 9371720694350722990108) (lf 1237139) (lf 1237139)) (node (lf 3825541145) (lf 7453367386077380771848) (lf 3825541145) (lf 3825541145)) (node (lf 120410684874907) (lf 945847186716409894) (lf 120410684874907) (lf 120410684874907)) (lf 2105599)) (node (node (lf 6241361947) (lf 8043744273325080887326) (lf 6241361947) (lf 6241361947)) (node (lf 12819226783) (lf 9002956940865608237068) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 1098989367538040902) (lf 1990885) (lf 1990885)) (lf 3457357)) (node (node (lf 11879653543) (lf 88519813742600) (lf 11879653543) (lf 11879653543)) (node (lf 59928551661581) (lf 1098956382189502478) (lf 59928551661581) (lf 59928551661581)) (lf 9298240007368016167116) (lf 981891931620196380))) (node (node (node (lf 5167751181) (lf 7379454317788934766616) (lf 5167751181) (lf 5167751181)) (node (lf 16174686353) (lf 1125993376136511530) (lf 16174686353) (lf 16174686353)) (node (lf 52232641470535) (lf 1125984577425817626) (lf 52232641470535) (lf 52232641470535)) (lf 1702429936633724986)) (node (node (lf 47832447000599) (lf 9150422815860589019164) (lf 47832447000599) (lf 47832447000599)) (node (lf 67624193450011) (lf 9002650696090946486284) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832853205) (lf 1098969576329035814) (lf 14832853205) (lf 14832853205)) (lf 3178773)) (node (node (lf 86441664369572614550798350) (lf 7822338316140471222316) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 9002686725987477143566) (lf 1515681) (lf 1515681)) (node (lf 974959) (lf 1062960570116702282) (lf 974959) (lf 974959)) (lf 3408225)) (node (node (lf 129205167055019) (lf 1157540562351046668) (lf 129205167055019) (lf 129205167055019)) (node (lf 8117504253868195217548) (lf 738672806958759958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16174948529) (lf 963883583041880142))) (node (node (node (lf 918828892453732493) (lf 8043681219631762702360) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7852171301) (lf 1062964971585765458) (lf 7852171301) (lf 7852171301)) (node (lf 1108007568553951382) (lf 7231889378995314442276) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 68727329366109)) (node (node (lf 3825410071) (lf 7379454321087469649950) (lf 3825410071) (lf 3825410071)) (node (lf 138001260044443) (lf 738667312084975628) (lf 138001260044443) (lf 138001260044443)) (node (lf 8523603999) (lf 7748542331546732412970) (lf 8523603999) (lf 8523603999)) (lf 3178789)) (node (node (lf 1319069) (lf 8043618185729653817398) (lf 1319069) (lf 1319069)) (node (lf 8412670170696942895236) (lf 6272640660667535507470) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 136355549610152) (lf 3178869)) (node (node (lf 130303739125925) (lf 1098966829294845966) (lf 130303739125925) (lf 130303739125925)) (node (lf 999913480378728590) (lf 882787995034877974) (lf 999913480378728590) (lf 999913480378728590)) (lf 1675405039931916340) (lf 6346391609265000529936)))) (node (node (node (node (lf 40134926082057) (lf 8043618164838932889616) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318524510375) (lf 1062938033081122842) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 7748371185964799000602) (lf 1728595) (lf 1728595)) (lf 140204444672243)) (node (node (lf 82209907429036952849072140) (lf 8043492070646436053020) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16577454263) (lf 9076491713382424199176) (lf 16577454263) (lf 16577454263)) (node (lf 50033349713947) (lf 765703200816054310) (lf 50033349713947) (lf 50033349713947)) (lf 115457138711704186097745982)) (node (node (lf 102814874558611) (lf 7896044219945569435678) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341791) (lf 1062926485121712140) (lf 4228341791) (lf 4228341791)) (node (lf 1827033) (lf 9224281871739832057924) (lf 1827033) (lf 1827033)) (lf 3506497)) (node (node (lf 12215189671) (lf 137449759055994) (lf 12215189671) (lf 12215189671)) (node (lf 129206509478091) (lf 1098956382189174798) (lf 129206509478091) (lf 129206509478091)) (lf 139104127639757) (lf 3506557))) (node (node (node (lf 614413) (lf 9372080975723843518480) (lf 614413) (lf 614413)) (node (lf 3288670225) (lf 909818394999078950) (lf 3288670225) (lf 3288670225)) (node (lf 134704738771155) (lf 9076563780872066908186) (lf 134704738771155) (lf 134704738771155)) (lf 16712130805)) (node (node (lf 1728659) (lf 7600842270470639566876) (lf 1728659) (lf 1728659)) (node (lf 12416639145) (lf 74774173237256) (lf 12416639145) (lf 12416639145)) (node (lf 8191345281055680184474) (lf 1107976775717666854) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3318163)) (node (node (lf 121506572230797) (lf 9371927861033094037534) (lf 121506572230797) (lf 121506572230797)) (node (lf 516153) (lf 9076861010750892507148) (lf 516153) (lf 516153)) (node (lf 1990851) (lf 1108000964973576262) (lf 1990851) (lf 1990851)) (lf 3539279)) (node (node (lf 11879653541) (lf 725157614727577612) (lf 11879653541) (lf 11879653541)) (node (lf 121509793849541) (lf 9224480000436622770190) (lf 121509793849541) (lf 121509793849541)) (lf 9298226494919463764140) (lf 981891931754414110))) (node (node (node (lf 42334217805837) (lf 9371720692151699734552) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550840467) (lf 107762944950340) (lf 12550840467) (lf 12550840467)) (node (lf 65426780905495) (lf 9002920919765170602010) (lf 65426780905495) (lf 65426780905495)) (lf 139105067032763)) (node (node (lf 1252047979033067543) (lf 7896107269240841109532) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685107371) (lf 7453160222693544607756) (lf 12685107371) (lf 12685107371)) (node (lf 14832804045) (lf 7453367404769078444074) (lf 14832804045) (lf 14832804045)) (lf 3326229)) (node (node (lf 122606218076303) (lf 9298122878036193493036) (lf 122606218076303) (lf 122606218076303)) (node (lf 1663171) (lf 693632412638461966) (lf 1663171) (lf 1663171)) (node (lf 974887) (lf 1107996566927294538) (lf 974887) (lf 974887)) (lf 3514795)) (node (node (lf 128655344124075) (lf 1125988426924900364) (lf 128655344124075) (lf 128655344124075)) (node (lf 44535523139655) (lf 6272640665065582018582) (lf 44535523139655) (lf 44535523139655)) (lf 16443662547) (lf 7379382255796850196496))) (node (node (node (lf 25840603766799) (lf 9371864807339775852568) (lf 25840603766799) (lf 25840603766799)) (node (lf 16443220149) (lf 141303753916526) (lf 16443220149) (lf 16443220149)) (node (lf 5973286937) (lf 7453367401470543560740) (lf 5973286937) (lf 5973286937)) (lf 114852675792886373586534460)) (node (node (lf 119307280507017) (lf 9371720695450234617886) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124061) (lf 7453232280287582666764) (lf 4094124061) (lf 4094124061)) (node (lf 14967070879) (lf 945849387618811946) (lf 14967070879) (lf 14967070879)) (lf 3326245)) (node (node (lf 29140078370853) (lf 9371864826031473524794) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762757857351) (lf 747675610851360782) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 16846250187) (lf 3309941)) (node (node (lf 130304007577765) (lf 765700457405693974) (lf 130304007577765) (lf 130304007577765)) (node (lf 122059683872910) (lf 9002893895968383074326) (lf 122059683872910) (lf 122059683872910)) (lf 139104933028069) (lf 8043492064049366286352))))))
set_option maxRecDepth 524288 in
private def p25112 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4238ac6b11c491a7e1628da88c7b1acc31e463b8d6618ea09dc16f02751a76357869c82e71abc34f409d82e6027231cc6b30c71028e0b980a2813f05cc04f45d38d6a174a07dc17101f519ee358867a8cff1ac433f467d8d6219f22e7c6b50b9d1c4e39187128e131c8c38446f38ebe1bca36fc7150dbd1b763a986dc8e6f1dc439b47358f121cd2386c7890e191d363d2874c8ec71dac3be46db8ed61b6a3b0c7830ec51b2e3c986ca8eb71e443bb451b8ec2146a3acc75b0a351d5e3ac851a8eab1d5c28d471f8eaa146a1a2c71f06891c7638e834482db0d746be415782da055a0aac16d02a902860b980a080d301a471a46ed89f61bb235bc6b71c651ae635c8e2e9b93004470b4dc786c2389a1bbc01306ed36de1ae8e229b6b0c2c6e44d8f86ba38826b6c1731c251e6e35a879a94ff0d746e34a6f858a373a35ec00f1b1d1aee1ae8db4816705ec05940ad82f602b2058c17b01610dd61ae8374815f05ec057414382ee050a0a0c17702810ea61af83a882d305d40b4416582ea05922ecc6bd0bb10dce1ae837286f30d741bc442d86c210b2215c361085510a61b0842886e30d741b8442f86c210ba218c36108610e961af83a4875b0d7c1d6410782f2041a081c179020504160bc8104874f0d7c1d343ab86be0eaa34bc6b90d2d1ab635b86ac8c931aec324416782ea059a355c6b70d551aa635b86a88d4f1adc35346a58d6e1a9234ac6b90d291a4e35c86928d231ae4348468f8d721a3a534c35d1c091e1e26e87868e031e243804721868a146c6db87208e2f1c5c1a24a45868a1c8c3904a3d82b202421ffc0a500e90fe605a8159025d08de1ff852107f108c6118834b046d1c6e534871b147a29a438d8a4494d329fc5374a3d94d2156c51e4a6f94d2155c5374a7f8ab2157453f4a459ada15645224e3b8afa07ec0ee4e39844e068271bc2270a8209940d04961896e0eb232bc6571b221092418c0b502b203c2408c9550c9e25823fec8111062021c3fe48139c6e1ffc04388129c6f020404189048bf717ec30385409c6b0c5c0a34e3389fa1ab26e2c50308d91bb62058dc48d9b055c37687a50d9a1b9404f8343027538c620984d90a65174635a85d09c5f182c27086929c5b1ae416486030c91051e0bb81469b9307446e44e2b849e0842714c35b04f2082a713c5e7017e10c2712c3070cf9381600685471c09388e2a683749c4315341bc4e1f8a3a14841ec4e1d890a140420685329c37004c0034e19844e077a4bfc97f06cd0ae615c81aa9c2f0f0c0394e158ee61b4e3af86d29c27090c204809e9c23176c707c5450a81262e113809691e317842a048db8aa21502407c80f11e2236c08c88a6901f203c494810f13151bd61b583da8d931b2437a4d958a9616e245bcd950ba5203e089810d127d1fd645b87f500be203a45bc05b00ba22da6fcc42708950dde2aa83768e371aec35b82a31bf11c0e3b887028e171c6c1a2426184c20652371c6e30f121b3a373c7a50e151b460b7810f09e21b9c09d46c58d8a1b42706c7a50dd9382e2a986109c1337941b34e078aa6064a702c39106e9380e1b48e019bca060a6ffc22703391b5636486d49bfb02fc003498f86ca25fe6f281808edf1b143b745c192fe19444c745bd8b8214d42de4dfb801208526fcc5e70c6137de00780069beb00240034df18016001a1c5cdf1071537ce0be82849be30d8c2294def838a06426f6c06d000d37ae05a80068f37090c20485d28f331e6c3cc4de986d21cbc6f3c6c10309379637e872d8ea61cb26f1c1870ae1378605d80069bbf365c3c24ddd85e209aa6edc5eb05ea02ec1394dd982b204a26ebc1b10339375613b81849ba712742114dd18d6e141c2994dcf849a061c0e4414582ee051208fc11f000d1b0e28d86c30eb1373628d869d0f461d523c3c31302ee04840a246c38d861e1c31d4dcb82ee0c34194835a9b9309141084dc186ba103427d8dc71b8214cc1ce848b06f1273e4e689cf06b5148e291852506b5371e26b84d906f137161ce83f68e331c641a24dc384e217b42f0844c9b8310341fb4dbf873a0f626dec35d06ed36ee0db82ac9b73179c1384db78d921d823aec6c30f0d1b9e28d86e70f361d5a383c79b0e0d1b1e363875d0a351ce63af87388f471e943d146e18f261b826dac54706ed36ce2bc85be9b630bb414d85eb04e5271e2bc85ba938b271c4e2835a9b5f09341888187041536b62bc8dab8a8615026d4c311049a0d6a080c1790201058e0ba8162946f15e42a0484b82ea05e44254a35946a28dc1ad439f873e15026d3c4250dff1bfc3704da58a9a15026d1c175065a058a6d0c5810a81367e2c185409b3b0d7c0034d9b86be160c1d64d998b023662388c7a50e21366617981de8d431abc3504d978f361b9a6cac3450ede1dc438e4d938d621ad42c94d918e8a1e563c187949b1f07d40384d8d8aa615026c5c5e70a811d262f386328d7f108c3a485f90d7e1dfa6c4c00907b5361e00680068dff1e4c3a146c18d821bfa6c2c5eb0a81360e1af801107860de26c0c7250e811b5e3c886d69aff1d4c3a447478ed61d1a6bec011000d35ee09980ce8def1e4437b47258f221c926bcc0a5012535de05f82729aeb0dac1ea4d73816e001a6b8c0090a7a001a6b7c56f0ae20e440e447338f261cca382c7830e0935b62b0855b14d1) (q (ReplayFast.packedGroup 6 0x3dee2088f7a9f470b1415e819e9f43003c10381949f3f0b841ad46e382b20fe405a8477824e13740a34213816e03c4074848908da17b413783091aed083e1078351042503ee12184090ba1028615d848101f61b8c050447388ee147c2394f9d86ba0d7c272868107a918e615d86389f37128421142618a7608160d0819f04de09cc1958247058a09fc1ad42038a6e09820ffc20503fe0d6a0fec1fd04060d6a7ccc4211b0336041b34f97866a140c31686ac8d730c5435c42a7854e06827cac45b08413e4e21d8367019a3e4636f872e9f1f13ec1fe4f8d8362002c2a48e7903263b2c7c5c19f06620af44eb4f898aaa064a7c3c2c1033d3e1626d86949f0706340ce4f81844a0d6a7bfc1b30586067a7bec1f503b6077476a8f669e0713947814f7b8492022c0574f79886a3c727bbc1f503ee0f6a7bac4fd0cc61aa27b9c58306620ca40ef4f7186723d3a7b7c66b0ce2177434b4f039e061a547b6c30f03b93dae19a86a88f23004c2aa879107563a9424584fb09ae10342994e3189f238c27b4c5051d393d9e00781f51d9a3d747b381949d6b3ad433d4f678612091c1ad4f6589ce051a7b1c72706cd3d8627181469ebf002c0e081929ebb07d40078ecd058a06527adc48308e9059e28281669eb3002c0d88f549eaf137c2994f5583220c440c94f538a0e1aaa7a8c38506c93d3e28386ac9e9b03d40124f4b89f614042184f3f9e7e38627a4c4b51cc53d1e0dd819c9c6312147184f458afa1502173c2e703b93d0e26c83d69e7b067479e81de9e8307ec71d8077061a048c0a24f3f833a3cf60ed83291e770afc79a4f3983be3cd40ed4f378b06077279ac24d06160d6a799c43b06cd3cc60d985749e5f108c796c6df0e953c960bd81791e493cae4e48ed713813c960058f249daf05d40bc8ed69e5305d40bb8f2785e2049a792c1b1005d3c8e0bd81751e413c7678e83689e43089c0474f1f875e0da278ecd8108453c6e0bd8175011d3c662f6842c9e2f120c78ac5010a653c4e2f582709e230cb427f812502c93c3e140826c9e1b17ac1374f0b814a00241ff80731e130c5c0a24f078afe0eaa749c483084e11c228cc5130a2e146432783211d250b6626a87991b2e1c1c33e813b05b207aa15ac2b50be218e2782c503066a18b43544ea987823aa2781c3190b6a1a52780c485092603b277fc49502093bf672686969df715240c74ef9896a0eaa734c3d11cd13b560ed832b03b93abe26c84df085d3a8e0dc8299033d1c6e38d8ea293af1c6c4eb4e578e36395a718c71b1c61387638d8e1c8e471c6c3914dc18e36370234fc71b0d3d372e38d8dca8a671c6c299435b8e360d6a2c9c3131d5d16462c9859103c20ebc76a4ef79db624f277ac10f11b13bce1b48ef18e5a1dfa777cd7f0efd3bb670984229bc7378c1064e019c020d9a6e6c4f7064e37323b8c4350ee13bae2f48da09dd3178c6d04ee791ca24bc086897c91fb02f425c812891f7222c47e811311f53b9605280309dc7160417b81dc9dc304ec6b68edf8d8a1baa76ec01303213b6e4c4810d11dd3b6605d812e9daf0a8407443ff80120ffa76ac1dd07560b4c24b86548caf1a6432b4ed38dee0612489c4b70755035e48f891301ae2132768c64d12513b3e1e183a89d9b07d400781909d97002c0d881909d9309dc0c14ec78e521c140e74ec583f60f5a761c72b093a1d1c2114ec18a96150275fc72506cd3af60d181e103013aee2be8daa9d7315f40fd81da9d6f02fc2184eb58f321d5270ac79b1c2a35b2030c12700c2023a759c2f103bd3ac62b08a349d5f02ec0a24ead8af60f1c1d44eab88b6373a754c57b07513a9e26b84c29d4b004c1ba4ea386b60a440dc819e9d43092c2ec4e9f846208cc123819e9d3b0cdc0b349ed93d627b42994e9b8bd212e405e842e9d33025c048824901653a5e28383f49d2b03a424481069d2719ec3cc87189d2311742104e8f8366067a746c5490a813a2e25c80bd1cc53a260d78291033d3a1e1b08dfc93af0c44122835a93ab275c4ea835a943b287450d835a9d0b10d42fc4afb876a0ec457d4e338bd609f47194e83891e0412740c2510bb139fe3ae863c9cfb19e426687209cf70a041374e7983660672727c3911c9d39de1d883689ceb19bc33483350d6d39ce3388667061e1a5a738c2c30c9139be05f82709cdb01cc1228317041939ae2a8844506f13996732842e9cd300441ba4e67888a10b4732c00106f1398e2f484309cc306e40ce429783720a5c0cf4e5f881e176272ec3b11b9d396e0db819c9cb310e46894e57825205dc09f85329cab19242bb4e5388721082726c5dd1c1d19b62af8e4c8cd719b429d866a9ca306940c04e4f801a1aea726c55d1c97155c65d4e498bd6390a723c5730ade0b34722c4870c91390e1ae85470a81390605280329c7f0a1c71ec1a3033d38d60ac808e9c670b8c1384e2f8aaa1dda714c4170161389e32c85409c4b06b40ce43cf879e0de2711c33302d138861d8843706d1385e21c8dd50842384e6bf86fc9c0b1774341866e9b9f10dc3b84da9854206826c6c5eb016e0a841394d7d8542376a3d2c35d0bba236a3c9c43508411e462aa83788f130a043c1c5eb05ea1df605d82708eef004c0ca4771884236041b4476b8bba36323afc5eb016e09ca3a9c76f0eb11b360b786cc8e470c4471446d1899e) (ReplayFast.packedGroup 6 0x25344f68a1510ee3c845008a490096296c25b8a5d14b211bc22d8874804b05e40ba80f9109e05dc4238fa51032042c0078001004a283c09481270d9a21cc21b8a33096e0bc4518804b14551b360ba8177025214bc295844b096e28c40258f29145500960bc817501f2213c0bb88471f4a20640858009000214bc2958025134e04a409386cd10e6112c25b89b300963ca44d646cd886e26d425b82f11366012c4d6402582f205d407c884f02ee211c40c810b00fa00044368129024e1c9c26880c710ca09644348323004a0c1411e813b0dca1bac70686c502ae144404f402582f205d407c884f10ca2064007825910d20c8c0008177108e042c03e834d10b6061403686f910e21b2c20280250d9a068c27b887b0de63dd2393c3670e4e1cbc36586df004a033411f830302fe216c036887109a6101409d8edf013d21b60bc817501f2213c0bb88471f4a2064085807d001e000c297817b06a614ac1ac89e310da21e443983670896114c393872f0bbe1b2c36f8025019a068c0d2817f1422216c2a28f210a8215cc2ce820c90f305ec0ba817901f2213c0bb8847021601f44f1808f012200041a9834d0866134421d80c7086e288c4328a1b0bbe10bc12c8869064622ac09d8307060a21e442d865f03a20be2455c17902ea213c1a686e51c1a055c27b887b0cc63d4a436c17902ea213c0bb8847000221b418f82ff115610cc268843b086e04ec5118a1b0dca177c78c8e0d0e2209cc0ab82dd09ee192c782887a915714bc295817910e60d9c39786df019a09d46e1487782f205dc423817501d603a46fc8873018e0964432486182f205d44278177108e049c436810d1429215e0bc8175109e05dc423812910ee043c50a40f9903200247d2800101f226bc07a8a011dae1c3e51c856114b1055638789aa81f320640bd81770002003c004885701f2030406183670e5e1b040c281e100ee055400c88ab135605ec0ba817710c2268c0488f21135a011c02589a713660e74094486182ea05dc43048ab80022064007800902aa006438748618082010c4d38f2713591c3e2ad89b68de70d5c1a985e704de0a14145c5450c7e15d207cc0011032003c0048155047e006415b835702ea05dc1a6889505161c3c4d286f301aa03e415688df0c2e18a403e88e3013a18ec3ae86ce8e1f0a2c76b82a51356157c4dd46f382ee05d444a852f0a4a05ec4d280d511be01f44d18f21135a011c02589a713663e9c094428b82ee05d444a817901d2231c06989a482ab215c1ab817502ee0d640bc8fb3112a22ac0e4819710c2066407488c701a60ac4191828b0e1e1bcc03e89e11c7227fc023815491771784137486182ee05d444a817b011e22ec03f89a301ea3b5c4f0485786ae05ec0ba817706b205e44d480f5003227f40748857112a22ac0e48199011e218445d485782f205d44d480f513fa03a400c835702f60d640608857128e24340e48199011e258c430c07f13c9215e0bc817501d20d5c0bb83591dae09640e48127129223dc0868a0e90333e941ab817b02ea05dc1a98359069a273443088190ff622544e088f701823ecc486818d13892066000817502ee20641698127022a270a40cc86102f605dc4d087eb1036215c060881904b220524d0c9c910c227047d289cd06ae05ec1a98359069a05e44ed89a11e4a00dc4e28fb31f5206647d549db832e28b443049c182f605e40d18019006e2682430c17702f2218442347319d7e1cc2430c9c910ae05e44348fad032e00042928ed71e560a8c4ee89c11d2621824e0c17910ea117c4e8486182f605e44e4885710d21f7c0ba884f1f5e21840cc80371f4a2734439843b018e276c00a485793920a1c71e800102f205d414380e91382215c4e48fa5139a3ec40d8818d134203d401288650d96031c7b14fb1800205e40ba828701d227047d289cd06ae05ec1a98359069a27147d987df109e3eb406c88751bf221cc06381830df21ccc03e8fb1137d3ece06180c11c013ec60bd817501220f741bf89d090af05d40bc88f701a6215a7d7c17b02ea3eba4edc9db050221926fcc52f0a5637e27d6c17902ea213c0008177025221dc08789c293933eb44e44faf842e01fc04789be9f5b15844e84fab82f205dc4238175112a000407488c701a627027d4c17702ea22540bd8fa90fd53e96000835702f605d40bb835902f2004c006801113423e943f58895108e03d400c89c1115603a40e481991f53023c7d688ba9f4b003400889a1069a0d641ab8353002627147d481a3034a3e944e44fa9801a00444d08fa901ea3eaa7d6c07f137d3eae000817902ea00444e080e91e560a942af89dc9f5300340088013000214bc292835702f605d40bb835902f21f7c42b884f03923b5c4e0807d021626fc4e1808f1e4204a40cc89cb10d2012c06c89d310ea3e9e25b846e9f4b00441a68359032e000c29785250a6205e42a385730aea067c51682a313ba39c42f0854113b21764356857910f61a644ef4a2d800203d4795494d80020d5c0ba817706a60d641a68179129a004c00889c5039226844e481a5115623dc42b810b01ea03044e189c1128e049c4e7c25901d12536000852f06ae05d40bb83530a560d641a68179139e28e44d7800f145a07240d288ab11ee215c08580f501862854500894d025237e4075405182f605dc02880550fd5))) (q (ReplayFast.packedGroup 6 0xdfa4fec3ab08160eb24fdc5790bba1a0433749ed8d260c3c13e8e6e93c313641ec49db800237624e6c43706ce27263958747121927161788f3693830d7c05e8961096e26be29d8430935b019c04749ab845208841ad43cf80220f3a4d2c0bb134309c415e827292c70f0c1d3411f83f638ec1ae83d10022047c03c494d8afe39ca4a4c329032a3cec7034947881617a475785e91cc63c5c21746bb887a1aea486c43708450dde1ae837691e31b6c37d48c78846364432a46cd9d5213ec1d540518a561494366841f00a212fc25e817702ea220617a88798176049a430c17b02ee0d4c298852b06b20f5442dc07710f20832306c00100e50996117808e80a318340bd817700a2372447b82648c1b01440bd81771b92099401e88dd118d0146306885b073a0994478890d10c214bc29888f700120e5c4408050921b05ec0bb807311ef15644ec48f184ca00f446ec17b02ea15842ac8a431e422942440c3850ab226da43cc17b02ee003c039460d8a6214941fe885a84cb215c132860d118d195e1438e8e8c1b05ec0ba8f2110f1099642b885b073a0e8c1af86cd0a5e05ec0ba817706a614c41ac8497009a372403b80730002003c00482651e4629641cb8a671496083401280470a8621a42a084bb024e179c76b8a7105a629b4501847188ba195a132c17b02ee3724366841f0a5e14ac42d839d00e6112c004800110ae14940bc82650c1a268c4788ed70342278415180f513f211c422e888084cb215c021804110b60e740bb817b00e6003c000807707460d7c366841f02ea0d4c1ac88f103422374093887704ca36ac10648f18a4a216c1ce817702f601cc007800100ee0e8c1af86cd083e0d5c0ba83530a560d641a6823303a2049c26085eb1e2609cc2a082850c120a8c73a48e391c600e402089c291c726fc01d89e290f3292c01e89d090b721e40bd817706a60d642bd85830742205442d807700e6003c106485b90b6272c02189be80a30144012487986be21e446fc54511e12376292852b14263664260487990f205ec0ba8091118f231c4df80410086270c43b89ca918f00ec01e803913c621dc4f4487b8ac21574523487987520ebc366817b02ea05dc24b8dc910f6024443c487b82f605dc6e488150d9a125c43d8a61115710dc78e487b8a561b3429785250a62125c7bc89ed008221dc50a487990f23de4529804313ed21e629785250a6214ac4f68043149121ce33a86be90b700f401c89e8905f156c53348258a6214ac72185410a860f6a40ac17b02ea0242366c6cd105e05ec0ba8815008200ec43c89be902b1b3440a882f02f605d443888250072213c790885b096e21ca42dc8150d9a21c401c884f02f605d44178f210ac22902412c85b14c901460bd817700a2209402788dc90f33c844e4484f93e612dc4f146cd902a0d7c36680091bfa213c41789f30082286c43bc0bb1e5121b633a843b04ee17e2366c6cd109e20540bd81771b9214bc29285310a5627b452e8041096e2852366c84f10ee14bc40a817b02ee37242988397105e1b3435e804d10da27cc5198a77136a01041c28a1b004a12ec039807114f60ebc0f08365131e1ca40d187610b2a16642e586750ae6151453c486d909e21dc297881502f605dc6e48531072e20bc36686bd009a12d4436804113ca27d44d189fb070a00940398071075e07841b2898f0e52068c3b085950b32172c33a85730a8a27da436c4b7096a14bc0bd81771b9214c41cb804d141e287c513886d004a01cc03883af03c20d944c7872903461d842ca85990b9619d42b98545144521de40a89ef14ca010442dc4b7142d213e40a882f02f605d478d8227109e216a43ac8570ac21564521485b82f605dc6e4804d0a5e14c40398009072e009442d886594b221862ac8a5e90b705541c2885794ce156c51d484782f605d40bb800110ad20be40a817b02ea05dc423882f10c2011c01e887110b62192439c561142121c61ab835306b20d344ea84b713852196297817b02ee0d4c29883591b92219410683c700e600241cb802510da285425b8a5c90db21a425b8a65070a26d2434ca17070a269a430c847105e2054297817b02ee0d4c2988359149e12dc509803b13963724524886110ca08341e3807300120e5c374802490cb05ec0ba8177109e01da430c4b7142600ec4e5817b02ee05d442dc00f10af01cc427c39d0121211e40a80410086284c25b8a4e905f20544f989e9096e011c4f14815904e2054416c82d009601144f4482d949a010c4f84815904e20b453989f10082205450c482d904e012402289e3102a27ca414c38500491bce37c86f2904f05ec0ba80911033149429883f4902b02f479447fb8fd629340238a188fd701243efc04b14251c9e31f86108df3012c01e89d28de7272c01f8a4c8dd70d5c1a98359069a3ac452546e994960e144d6460d8a5e1494298852b13da10dc4f940d5942e157451240258a5e05ec0ba81770a5605e40008fa51032003c01287eb0fbe1fec06180c1104e205422986050c1618342f7882d105e0aec240830709aa03546fc882b021e04ec73f86e881ab05ec0ba87fb02f21f7c0bb87eb01d620a406a89fd14023ecc0d185748d9b05ec29583c71e8103e6183867a804b20640048fa5000214bc292817b02ea05dc298852b02f203e4423884f00fa042c012885710c2) (q (ReplayFast.packedGroup 6 0x54409a813682a31f540ba892102ee0c9c373880e826f05442048243026e1c820a8c24302a1054e12182bb060e13440a8c15302a20d14369885289a30c1c26a84090486120415d87210a36053c36a88528573145c147817910de05dc469817b103e05d449086a10a5e0d5c0b583530a561a6c15c82b705620acc4a5897712da15a418e8985101e102427b84d10d2e19242b68edb0c2e25ec26a847f1b9913460bc886f02ee234c0ba892102d617bc302860313063b6c268847d1d69145e14787d502ea2484350817706a614ac35786b1133e203c76d865b1df90ae6147893b0d360ae40bc886f02ee234c0bd881f02ea2484350816b06a614ac1ac83450e321c2c36987f10f321c044bd89051296006406189830a2e1a5c76d856709aa1c540d5898502fa10242c580a312aa013410a4905851e24ec34d82b9120924ee0ba892102ee0c9c191880f063a25da34dc177051e234c0ba892106a614ac181830712da1a6c76d490582f221bc0bb88d302f6207c0b583450fe215b44bd47f18da623b228bc5ef0c023b6c26a867a857305ec40f823f0486252c2b48984851f1a840bd817502d605dc3ba828f021a0bfc3ff82b90a1e145c289847d08f611fc2408935126e24ac49d82db067e203c2f887a7148a08fc12188f90ad624e23d3c175056e15b447c45f18a5e0d5c0ba87a90f421a7430b86490bde18042f8433f8a4a0d3431286ac85b705d40bb831b0642245418e880e857305d4147810d02f61ffc17f877506ae05ac0bb835305b623e400c823f056e0cfc4078d9112721ad4204878f0636245418e893b0266028c06086cf12221d74380863d057217bc6f9478f856e08fc00c83450da6230a19fc775056e05ec0ba810d0ffe08fc00c82ff02d614c41ac86af06420d1409986d3014610243c742db82ea0a3c086817b0ffe1dd4350816b02ee0d4c29587f105b60cfc15882bb0566245449d89110ad224e4204831d101e189c30b8629126e13cc34e87a70d8e204434dc6030d2d189e0ba8177021a0c74407817b0ffe102417f852f02d638b47388811127a19ac2f78a830cf61e743cf876f0d8e1a6c07d431d8a4a0d3431386ac85b70a3c08681750f7e05dc16d831d06360c844828915101e36260cc8dc30a4a0d641a68d889b870d4c29586951b571b9c34b4d898d5a1aac11785e30e23160433742db851e04340bd81750ffe14c41ac82db04861e3a16dc28f021a1fc40bd81750ffe0bfc3ba816b068a1b4c476892b05b615b449d45f18cf624f216dc28f021a05d42f889110eea05ec3ff816b0fe20bfc1a286d311da24ac2b589390e2e1c4452287a106a614ac16d86970c16030c49a45f1851e03043ba42db851e0bfc08686a102ea05dc1a98359102224f438a867b0be2162c48888fb030e08340e582da91db006c20388c38266028a3f8c1750d6a1acc49c856912751e3e2ec8938851f1dd40bb83530a560a3c47786970f1e180c30088c3018a23a23c7c177051e23bc3ba88ed057612043c747b78c321a723c7c17711da1acc29583530d2a1a5c2ee85ef02ea227c18f817b0fe21edc0b5853106b2151431e85d90f1e23ac1218a4505fa0bec45988c30dce19c42c08de28dcf14941a6865b1c221ab2147c17502ee227c18f817b0fe21dd42988301051e23b415d84811b121b9c339866b09020aec358852502d60d34522878f0c76185c3564d8982ee05d43508525069a29f46c486a9101e05d40bb889f09ee1ac40bd87f102d63644475824308122914390878f0cee18f26c8c53106b217626c4c6b102ee05ec3f8816b0a62185c31d878f148a1b9e11e824311663a04475462d8bce02fc139862d1b8d0a3e3398775051e19ac3508a7d02ee05ec3f881750dce23ac2c4858b1dce22cc46489bd00360064470856d115923260bd85310a5605e4464856d0722362401748c982f60d4c1ac8179006e00c40e28dfa8dcf05dc0bd87f102f215a42b388ad006e00644de428f8a4a0d3435683010d6205d40bb889f063e05ec3f8877502d614c41ac86170c4e232406982b10bb223ac12187170dce0a3a350c525069a192c35586a094f705ec0ba87f90486248a46bc17502ee249408788d6931305d40bb8a7a908b05d40bb8179108a043c4264853826635b2424c8ed021a24ea408c10d09aa24f23bac17502ee05e4429810d10911b0e35982bb09021b0a350c52b06a6192c34a817b02ea05dc298880f19062d9c40f8d910d4208f412188111d022612350c17711a614ac1a9864b0d2a262426a830702ea248427b832702f221bc0bd881f0d5e05ac6d58a450f521a843ba89850c32261c2b3897b080e11fc390477582d629143ba817b01f6207a6d5c175124213dc0bc886f02f6207c357816b056e0aec4a589870ad22614204856d0ba225ec3b9847f0d8d36460ba8177101e14ac1a9864b0d2a320c5b3853106b217642e18984990705d40bb86530c9e3bda5b3c17502ee193453dcef5124d29e60bd817706a60d6410a801100e50ed650c89c3076a287a53bc2bd0559031e063836894e313647024a6796d615845b34a61887210dc6414a5d89ba3c2252cc0b7017614240b2834706920ccc196828504d9294e05d82e104e1293616f81dc948f13e42374a3980de3d92516c24f0165112622384490a6528ae1e083aa9403176c76049ff8bc615e433847318e62) (ReplayFast.packedGroup 6 0x19444a040fb82ea05dc095834d01f605cc6c889331e9e05442f1867302a619ba0b9c17502ee04ac1a9852b1ede054e2bf85810ff503ee050817502ee04ac1a985310a560d641a683dd01f605447b785d9144216044a185c9120e205411941518a620d642ec817506a614ac3e08dab128103ee1ee80a102ea05dc0958525069a19cc3358a210d5a178c337857f01f62862062c17502ee14c41ac80c50bb22282062c17502ee227c449812b014214941a680c5114a1944513866b026b1ab42f1866f0afe16043ef8a1881f70fa440a89e281f3085c04740c582ea05dc09580a114421ecc1a9852b0d2a1a5c37385c3114d02860628177026a028408c817b02ea044c3f08d911142102412186b50f6605e442086a10a5e0d5c1a985310a5603e434b88a5099a0c0407d880f0cd60c8453e8a810b12171444b889902a211f423d847f0902226c44e889511460dac32485630c420e7c1ea415182ea05e40bb88410a5e05ac38f87210f460ac415d869d1122228c30b8e7081f705dc09a80a1023205d408980fb111e14ac1a98697114a0c0426680c502f61f846c888a10812090c35a817910821a84292816b0a620d641a686ad0d5605442f1866f0eaa1d642bf85810f321b1433e85890b16225c47d83d9041a01340c380a30032222207dc0a102ea04d408c811302ee14ac1a98697114a0c0426680c502f61f846c888a10812090c35a8179108214940b5834d056603ec356861702a21d5c390875d06360ad4448831d114505460bb817502f2210423d8481113a0cfc45140fb826a028408c817502ee044c29583530d2e364445086a1101e19ac2e18a8081f303140bb8135014204640bd817502261f846c888a10812090c35a817910821a840b585ef01f2229426683010cf61e7c363847d08f6120444d889d1146181419f888f101e0acc28c40f98bde03140bb8135014204640bd817502261f846c888a108121ad40bc884102d603e4301860b1146226c15d8481099239fc3ab40f98a560d4c34a80c502ee04d4050811902f605d408987e11b22228412186b502f22104350816b0a620d641a6888f05f60acc07c880f1ede0c842bf8581068a291436987a902e6171c446823300f635b402683d90422225c02e88fa81f305dc0ba852b06a61a542ee817b0fc210243d98179108214940b5834d0d5a196c30b85410bf617fc44d88a309921b0a062c135014204640bb817502261ecc0bc88410a4a0d4c295834d09d613bc276889d101e226435686ab0c5620642bf85410cde1a5c30386091136031444740a182f605d4298835901421fe407c84090bb2248a07cc53106b2176409a884501f2235c240816b02ea05dc0508893099e054c0a8880f09de1b1c3b9817b0ff2248c2e180fa82a304d442280f911ae05d40bb80a11126133c292816b069a054435686170d8506ae36a88c282a304d40ba80a1108a13ac276891f123605d40bb88930f7214941a9852b069a1ab4355862b103215fc33785410d2e18240a7414d9c221a5c33740f982a605d4050813502ee05340a880f909d613bc48f833f101d054e0ba80a10f721a840bb83530a561abc358899f101e36ac493415182ea02840bb8135108a1a8423e847b08fe247448f8917067e203c0a8856714f605d4491833f029a05ec3fc852506a614c42958359069a05e42b688f500320adc05186cf0da61c043b981a9035617440cb817d0b8e1714480891b045e0fd42c18f371ede0eac10a89bd00da00ba0a8c17502f61fe40bb88930a6214ac026805b0dea24620a6c17502f61fe409bc409080e248c2b3891681f304d40ba81770142224c267817b0ff221140b586c70a361e7c36a80f9124615a42b388f5122e08fc47640f9826a05d40bb80a11126133c0bd87f9108a1a841a9852b0b96090c07c85ef0d2e262438a85890b16246447d8137123a05340a7c0c1121505360ba817b0ff20d5c1a9814d009a028c00c8285030e23d20a6c3530a6214ac1ac821507b615240c3836b0ae504de0ba81770186224a07cc17502ee224c1a9852b01f2249c34b860101862472050c135108a05dc1a9852b021e028434b813711ae180430188cf018a230209bc177026a043c6c884f102ea04dc40786af0a560d4c05086970bde1a547b7857f108a0aec24085350c6e05ec0bb87e911aa10240b585310a5615bc31e878d0d8e132c26488cd1aea233a050c17b02ee04d408787e91b222354204824302ea04dc40786af014213c442286a102d6262433584cd14fa162c2c488af119a053446b82bb09021c8436386790f1a18f20a6c17b02ee1fa446489bd00360064465856d115104de0bb8135021e14c41ac81370bb2235209bc0a1026a043c2928177069a1ab43558617029a235c0a784cd11b2196c09b414f826a21140bd8177021e1fa420484f102d61b0a0a6c525069a1ab40bd8177021e1fa420482430d6a13c4422817502d60d4c2958179063a0cfc46280ef11a2034c1588a0708f618fc34b8a0b1cfa262209bc1770f6a0d4c29584cd0992236446785fb0d2d02860bd8177026a043c3f487b5108a05d41a08327029e05341928323101e22e44628d91063a235446b8409014200646c488a8826b0a3c2988359026a17644c2413582f20a3c43782b9130e120415d851702ee234c0bd881f02ea24840b583530a56054c76d86950d2e)))) (q (q (ReplayFast.packedGroup 6 0x3162f383610a8102862bd83c7075500760bb814d02f603140f081750256028450f801d1426079406a8a0e818b00741a9835901f2083406380a102ea05dc095817b0a56031434a8a2701f60c6c0b986510c9a208a0b9c8210ca620fa09ac5310a560d7c1ae83d481f702840ba81770256289c29583530d2a031c50f817b103e20ec3278675107a288c2f0855305023c3c18e8610818b00740ba8177025603140b987fb018e05ec3d68525069a15fc07d86ac818b03e40a6801d06a60d6410680c702ea05dc09580a1018a003c297817b02ee14c43fd8dc9142a0ad443483971035031606284f10c9603e40a6801d06a60d64106804d018e02840ba8177025614ac0e78a190afe3dbc09a84cf05fe04ec252874d0dc904d650c835f063e13c4325828f026a05ec0bb83530a5613346d587f2851f05ec0bb83530a560c0417d87f30fce0a0434b41cf814205d40bb812b003a1f7a07cc14d009a031c050817502ee04ac00e8a13018a05ec402880b0fc613c407c84cf05fe04ec32586e50e9a012c252414d818e02840ba8177025600745098a1f02f60d4c298852b06b2270c10881e7029a0f641da8806829b05d40bb812b0142031c00e835906a6084450f8a131386079c0bd8805101603e432587e305fe133c06284f1063e0e6409ac4a50ea21c4c16e40f982f60d4c2958695144e194440640c7814205d40bb812b003a031c3f58a19075e05ec0bb83530a560d641a683ab074e15fc34a8a271ea6216c5098a1f02f605dc1a983591386084402d81e70fea22cc32688b4818f05d40bb812b0142287c00e8a1302f6031c0f081e503ce283c4e180d5801e01c2063c0a102ea05dc095801d142605340ba81770256028450f801d142603140bd835306b20354108804d1b92285406389a7064a13c4147839900f603e450b8f510e521c143b081cf0b32165409a8d6d0daa1d42192c0a102ea05dc09580c7134e287c0bd801d06b20d4c06a82111b9228540268a130a5e14c40218a1710d20e5c7a888e10e521d842cc859509aa3b8417f897a818f00741ac835301aa084410680c700da0ad60bd8179038a00ba06ac17502ee04ac050801d142603540bd8177009a3724038800903a50a3e02189e283a72854297853110d200961cb802481f305ec0ba80f8826b133432884a4818f02840ba81770256007450980c701ab00f44e140c782f605dc1a9835910b5007600e81d302ea05dc09580a101aa0ad40bd83530a56078403b89c3018e016447288cd026a192c328869511cd04d60ba8177025602840f08a270b020772063c17502ee04ac05081d302f6035415a881d1066031c0bd83530a56192c32886951069031e0ba81770256028406a82b503a605ec3d58a1f03c201dc4e181e9141e04d41a9852b018d00760ba81770256028406a8a1902f6007450786bd007e270a063ca270b021c443b58696803b04d40ba81770256028450f80d5056a0d4c295828f02fa074c09a817502ee04ac05080d5056a00743888a27018e285453c895912b619444a940c7814205d40bb812b026a00743888a2703a6287c06a8a19056a031c19285990b821934327897c864b04d400e8711063714941a686aa8573151431f856e856f151431f8570818f1d9c3b4872d0d8239dc0c2843304ea151430a401d83a605d40bb812b0142287c06a82b502f60d4c29581790ce61a542cc87670ed21cb436082b7142a0d940c081850702068c01b89a7003a031c3f642b78b021e920e9c52b01aa14c41ea82b70aa205dc1ec801102f601c40ba812b01420d7409a854103a628842ab855b144a284415181a0856f05dc298852b01aa0f641ea801102f601c40f081750256028450f86bd141e04d415a8353051f1a5c5118711144e19d42cc876902a31b046ea413582ea05dc09580a101aa28645108135144214c41ac85d9143e14941ab83530a560d342f185db0bca1a5451386ab1446287433a849d132e170c4cc40d5818a05d40bb812b0142287c1a985310a560d641a6835f1b36160c79b83ab03c20ebc2ec8a2102a21a5c511828f01aa185c2f18a271ea619d42cc87650ec60adc2e1898d0ca6265a15bc67502d605dc0bc88f31336266444384cf0b9a13c436180c30be503560ba81770256028406a428f82ea05dc09580a1143e19bc51386750b321da436085410a92375450741519442160c1af8e0f0bb604d62ab8a24818b05440628135051e0d7c29583531b550a3e2958353026a1a5c062815102ea05dc09580a10a62053450982b5051e1b9a15aca19143e05ec0bb83af076a0ec403b86bd14f22852147cf9d0f7505360258a18826b03140a8817502ee04ac0508525069a04d207dc5e306a614ac0a640c582a203ec050817502ee04ac1a9852b1ede28842bf8581018a24a42e382b5120103160ba81770256028407d815114420d4c2958f6f0b0203140bd8359069a0bfc14784cf056e200415c823300f63b840268059042223fa15cca1302ea0d4c1ac89090432073450888ff1cf2083215bc5c314410ad61ac834d104e08ca147ca2102ea170c49f4151814205d40bb812b0a4a0d345138151042b1aac0a9c1530ca2193c49f41539da224820a8c17502ee04ac0508a270a560d4c34a8525069a24f449386530d56251207dc0a102ea05dc09583530a6214ac1ac80fb0d2a289c2ec89231272) (q (ReplayFast.packedGroup 6 0x64089817502f205dc08c8841057612040bd87e10d6600742c3816b0ca613bc190809d114a1334180867d0f3e1e843638a45080a102411e8897114216b447d409d80320c8400f80a301f2044c0ba817902ee046442082bb02f61f84359801d0b0e05ac04e84cb112e16a42da88a111f60bf4192409d803a03e400f80190226046400d832109de194c051817502f205dc42084810d6605ac38f87a30f6d006e0bb817b02ea1f842028409112e16a4450401981461acc00f80f9003a161c0bd817502d605dc4228481013a17bc4fd8115021e133c3fc831b101e13bc00c801b080e053c07786c7068608f43cf867f11f616ac4c44019803e05d40bb80f9003a02744fd8115021e0c6c40784ef02f61fe426785ef0146211424086b302d6006420286c70f1a035a00cc01f01f20454087817502ee007404e854b13f61ee418d880f09de133c051884509021acc2c38919003203bc2cd80c11216030c2a085fd123903be0ba817b0ff205ac4918a7b081204da00cc175122e05ec3fc84810d66006407788f4822b03e408d801e81af186431c409d803e03e408b80f9003e211400e852f02f605d40bb852b0ff2224c06b880f013a054c20284091232248c2d685a911f619ac02c89df01860f44229891c81af05d406b88f502f61fe4051801f01f20074292834d022a1014204891912461ab4355859b0b52085208ac84502ea05ec3fc8019047e05dc44984cf0f721204359858702d60d4c29581ab0f42146c24d871513121a4c32c8dac81af05d43dc817b0ff203e400e8177022a29ec11e88fb0b5a246420280d70139045600f817502ee224c267817b0ff2028c07c884509021acc00e858702d6045440784ef029e03bc48b409d81f2007c0ba8177101e054c2778893099e028c42284810d6600742c3816b06a614ac363879f0e2a262404e869282a70d4c295864b0d262d9a077c17502f61fe40b5856b01dd053e00d8407026f06ac28d411582ea1ee406b801c81df0c7c49140d78a4a0d341b240a3803e03e400e858702f605d40bc8115021e044c3fc884d124a028c2b68569122e248c53d879b0fe21dca051c01f01f204540878175022624940bc884d11ea028c061891d0c0a053a051c0f9003e0454089817902ea043c426817b0ff2006411f89250f7200742c3852f06ae05dc3248137051e028c026805900b623ec48c85b50b4620944c4861f0c4618842f1815301ae03bc506428f82ea05ec3fc852f026e05e44268019047e14ac36786d30e6a1dcc06185d3123a248c2b3891708fe0e2a09cc5250a620ff208ac0f9003e045408dc17502ee045c4494115803e046c07c409d8af217ac338401f82ee007c46980f902ea045444f401f81f200742c3817b02ea0c9c08687ff02720ac400f82d7051e0b7440887150f3a1b14159813300820272159c0f9064e04340ba817b0ffe1dd409c82b1003e00742c382d7051e204416e87150f3e1fc4495879d0ede006447c856b0f360bea147c0f9064e1dd408681390562007c16d828f090205d40bb8321101e0b540bd87ff05fe00742c3852502d614c415982fb08120b6447d85b5125e016c269831d0ee61b4c39c86c7013e0ee41f3807b07320fec498431d82f605d43ff84090ba50b66204805903d61c1c3b685d2856705d43df817b0ffe14940bb834d0b5216942d5892f00ee1aac356805b1dd2272a158c17b02ea03e4193810d0ffe00740bb86b50d620bec49e85a90b5624bc03b805b133904e60bd817501f20c9c08687ff003a14940bb834d047a090c47d82fb0b3a16ac09c86ab0d5a08562f1866e827305ec0ba80f9064e04343ff824305f600740bb823d11f616b4497805b0b560b742d3859d0f7e1dd41ab83530cd6054c4ef82070182150448885e10509007e0ba80f9064e043417f877502d605dc1a9852b003e143c289847b08fa120423f8937126a0a3c495833f0f4e203c52285f10c96320c3008692803f05d407c8327021a1dd400e858702ee04e415882bb056624541478911063a203c10a82dd102219ac64187150f3e1e5c3d182d909e624dc314801f0c4e0bea16cc17b02ea03e4193810d0ffe05ac36384090d3a0bec30b801e842b007429783530a5638b430189ff0d2504e60bd817501f20c9c08687ff05fe1dd400e858702d605dc38e8719068a1dbc3f882d90f1e04e410a87211022134c77385a9064a0bea10ac0f9064e04340ba88f9125600742c382150b9e15ac17d421580f605d407c8327021a149429883ed07fa24c209cc16b064e0bfc38c82d9148a1e8438e86c502f605d407c810d0ffe00742c3852502ee0d3409c809f0a1a016402d88fb1dce16d416e867d0c96085216cc17b02ea03e4193810d0ffe0bfc00e858702ee10142048ee705f616a42d682dd11f6016416c41398e3a1c843628139013d0d9635581cf0d590c9e07c817502162482192c243081222da18fc4090ea61e6a17dc17502ee23ac0868938803f05d40bb80f90a4a0d34354880f0eea05ec0bc85690ace00dc18f82fb0032007c415431f82ea05dc456810d11f10bee4de89bb0d3226da147c0f9051e261a16ec0f902ea05dc77b428f82ea05dc42441cf8bc636b20b9c35f0bd636b20a6c5790b5e389a095c66f0cd6178c7a740fb8cb2390a07cc17502ee04ac06aca210ab2285a063c17b02ea24c441b807f12cd) (ReplayFast.packedGroup 6 0x13440ce4479817e0c74217848308a6147423a412388f20d440db82f9033a048c268c245049201da23cc39f1b960d6c1858077016214a429084c2880f0b7c268821f06b5082623c851101b2159c1b184070b0e3ab405084fb094e09dc1fe852d0822103c22989731c2a205a100c20904020d6a28cc4fb1e82134e20883fc880f101c2b344d185be076c0f7835a881314d414781db033a06840dc8f731e69101e29b8535017e085413784c9053609dc27484d10812101c17c82e7096e244c20584310a020ff2204c2e308120ebc1b4872f0e561b043b184d31ba9134629b84c909a21264283c5590aba2ee2274cb9b0aba2ed2269c86d03ca2e2a266c9f90aba27ba264c0bf0b15100e750857681b303641fbcb99077315645d5438b86d20df639587471f290dee29a83af0756125c21186bf0e82163c76940f78e5a35fc28c40d98a22159c1b1844f01ee11e429b813704ee150c29b837b172e2e6c5a883b11b9e03641c1437b84ee150c28d86c11baa07841bd837d07710dee28d86df019e04c4066855d1b9e10841d784d30e8201dc392875b06ce17dc1bd8403071625bc274841107ed03de28885670a6e04dc1b1844f01ee11e65cf8559176d03de2a1853704ee03dc1c183b906fa03645a844058a6a0eb44fe850708090366151856304da25a46d180d9121d0ee65cd845b16a90e0e1c18b5108ba2e821c1c55d08b62d621bec2770a6e146c22d837d0dbe1b044e680cf1baa04440f284cd169103de13b8543073214d46e7842112e20ebc3a0847307561b5c392875b0992185c52380cf019a0d9c2fb8b9b16aa11e426980f7070618ec1dc87370f15162e151826e8b1306ec01a4569854618ca2b3cb6b0ab22dca08ac2a102290f9e1f383688ac70a8c05d826e8a371d2c397851988420df41b34517817e09ba203c5370a6a101c25a83ad13fa141e28383fc8a270bcc71d45118a1a1584287c55b173914365bf855916f513de26b84df075513ce3a084f18e4a13241b444ef88762e7a276c463085913ae21d8bbc89a30bcc10a44cd88a22d32265c4b505fa251c1d6445185e21df2227c4510a4e113a264c2770dee1d6c263cdd50b1e3a12262c7630df5126e1d88f78893314d45d18b9b0cea17e43bf877b0f021cb43b087950d820da42c8858d0309101605085370a6a10141d54481870a0694700414d83f205321e2c3c50a6511fe29584c1003111f677785f688f710ec5d6440986a20c2c18680a38a7214d41d480a300ed101e25a82fd014210161e2894c87db0ea41d683af092e3c721f3c497075e0eaa1dac0cf1baa04c40f08078873f0ca47cf42b580160ad21c5c1710d850dae2f689ec86cb154c4a4434586563d9a1a1cf3d03410d063c883a88237102c08d433f87821b3219ec22503390c9e10f8e24864b002477243218aa2399a00ec48100390c7e2bd8a2a863b17b475b431b871e1aea101c00104050c0605b8ed685ff152479842fd8afe3be217dc2f11db10b9e1b0896085bb160c1d540ef816e03ba057c54f015d0276197809c85b70c5c51c42d98a9e3e8216bcf251f190b562a68e68856702fc78c42b1859e3bfa147c58303bd090e2f68d76847b155475242158bda39ba034c4e300d107ae1af8d9e8357067c0d081af035a3e020b5c2cb0209054e18c814f89c21a520a6c58105cd04de15081371f46045209bc2a1016e0454139812b86120a1208dc5290a5a10341ba83730aa2113208cc2df1355045605b826e821f131c28e84c481f30aac0d040ef8bce0a9413740d78bc2184a061c4db0d2502be00782070321028e20880b11bea02ba04ec663003f13f4355401d857618ea00dc07b07f90066292817502ee0d3400e80f9013a203c00c86ab0d5a15e410a401982ea05dc07c809d101e007c00c811902260074061801b0932144428680a302f2210415d817b0fc21ecc359858702d60c6c2bc8659029a150444b85b111f601dc02e89d307723cdc39d89cb05aa035a061c64b0635006e0ba817701f2027440780a3003e0064089817902322104240817b0fc21acc00e85870a4a05ac1a680c3067a045400d88a50cfa1e7c36384050812100444b88a11132166c09586aa8037007405186b301f2007c00c8113023205d40bc817710821204061833d013a203c08a810f0e120b541a0817b0fc2161c0b5801b0eb21dbc0778897023623ec2d5879b1141046e02e81ea81df161c0ba81770b5203bc450411582ea05dc3d983530a56133426584c9114a225c44d859f029a17ec34940ef82ee05ec0ba879b0fc1030e0ba817701f2027440780a3003e006408981790232210424087b30d660074292834d018603bc47d82fd021e133426588a5112e0534355410f8f42161c0ba816b02ee146c33e801b114903be0bb817b02ea1f840b580ef0a36101420488970b5a2282077c17502ee03ba061c0a301f2007c00c811302ea05e40bb811910820aec0bd87e10d6600740b580d711f6030c077c4cd099622942da8896818703e40bb8175003e006408c816b01461acc089817b0fc205e442082bb01ae23ec04e880f0f660074292834d018622942d085b11c4e1aaa06bc2fd047a2912061c0a301f2007c00c811302ea05e40bb811910820aec240817b0fc21acc00e858702d60c0433e8a450f3e090c11e86c7114223ec20285ad112d027605180f9003e))) (q (ReplayFast.packedGroup 6 0x116c5ed45f39542012454844eb8be213ac78545f18a3a14a41fa45e384ee10ec06685b59f220da20a2c5cd005d028e2da80a3017e051467580bf0176011c62641458b6a028c05f8d3d0ab6051465b45b5814616d405f80bb0ab2318c0238cfe8b6b028c0a280bf0ab2158466540a38a8a028a2d8c2a31c71133e01081e1013201d21dac4390756125c21187410dae1bdc182c00104ee0ed2051c5470b62028c6888547017631042ad8cab028a011c66e40a3814602fc2a3844f0a8616c405d8537086e0e0c52c830518a635242ad8cbd028a011c678430584ee10dc02685350b6a1084486849707560ebc1b4872f0e561b7c3608763019e03346ea85f7099e0c14088813b0c36377c00e45b584ee10dc3a086d70b6a13c4067890f0216313a2d8c0a30b6202ec2a385610ab232bc62381450ba7011c67145cf854616aa2d8c4090a6e296405d85590ac2150c2d88c6919a6011c0a28d028b63156405f8547089e02ec05b84370a361b7c36085b10ba605142e782771baa033c48781e5021630ea2e7cc6d008e341a0a2cf23028916c621b85590ac22f9c66b84f389e63e52051c0bf0146321c2d2c0bf0ac7156464b44dd814a35e423d809081471514051447b866e0592204c4370705028e0518c8b0176306c2ad855718e2323c1518e39008e31e21c1c53507d9028e2a380a30ab23202051c54714c2028a0a2c2270811028e05b855917b63e543a087250ab21584000836707020e1463a8aa303763902032c0a300ca02ec2a38b8f00922d72051c04d0a8a028a032c5450176013400080a300ca05142e78fa308f60a141e18313062201e20a2c0bf028a013405180010a6a13742f880bb016e02fc29b8535089e2e345ca8b91169e11ec21c827708b6077476a897104c60bcc2398563090e16941c144dd817e02dc0a2804d0146000429a81e10be213720a2c04d0146151c5b440658bc614d402680a3017600040a2834f00c9051629a80bf009a028c05d8001028a16c423d85f19d9e0f0c08d8f8f0755178e05f80b7009a028c53381e10a8e13765c68b9517222d3c22d8e16828b013405180bb000214d40a280658ace019403c83c3171a15845bc4145809a028c0a2854d03f611ee5ae80471701051629a806f050a11ec6e4817b049e051223dc285009a028c4f58b5d028a011c0f78b80828b14dc29a820d0bc60d6c23d826c80df051403784dc8bc70834174835a80cb051403284dd89ba0eaa2e6c101020a124c01945c78906112a2d8c53503f229322c7c51d0a4e11ba2b3c07100ea139c0a2456388de291c28083ac8a470d6c291852f08dd13be1e9853289d7102c1ea44e98a6e14d4174827308f70cc40ef4383875a0ea427c84d9098103660388e2900f1028e06c80a30a2104de1e383831d59028e09b80a309de11ec2ae84ea8147150c051412382ee05ec03840a384ea14d4051858f0ab2048c5db414d8612090a091c0a30a6e04dc05f84e9029a048c15185b08247158c025812289d3028c2ac8b73174a2ec45dd8e7709333bc443640a3826e02fc13a85350ace028c5cf89ef09961262051c55d026e028c5de847b8546090c18485cc814715742b38137017e14d47d1828506a20d4c18983110612132c0518243075e0a8c1b48bbf0e561d8c43684e886f7120c229413788f6150c1bd82750a6a04dc2c7cb6b173e2e5c5cd8e770e5e1cac3608763030a17e40f081e50cea2e0c5d183b985e6077209bc37b0a6e04dc1dc8bad174e2ecc28c8b5687730dec29b81370b8e163c1dc45d18546066a2c7c537026e09d42e8858f16a6012c5a645d384ea096c07b819f0dfa068c0c145d18a6e04dc13a85cf029a163c5aa8b5316b61274439458f8ab23e5407b87410dfa1dfc39281850bf20da42c78bb08b9f14d412f8fa303ba0c4414245c796de2db45b88b4b0a330ec4755437b8a860dea1c1c4fb0a3214a41fe437b86f62dd45cf8bad04ea14dc2e581370a362d5c2ae86df0d82116c1c180cf030a373c142813103c20ebc1aa80a286f709d42e78b6b17322e6c24c8b6b04ea14dc2e5837b029b05342e345cf8b9614dc09b855d0b9a0e0e29b835106260c4418480a304e60ebc1518baf0706373a2e6cfa30509172e7d18001050a096c1a883130622067c03c807103760ef405845c99f2a0e146c045c7850a0bcc148827289a3102411284d08b8b19d432a449997462e6c33a84990bf22e0c3c081e51bcd170e22a86328b830cc44eb437b97060dec0f28de88b6b000413a85350dee1c940c2836903c20ebc1d585a98f0e01e206cc5110b5203622d8c537033e06840db856504660ce431845af86520d6a1e2c3bd078916ae0dd819e8b5311ec29b84c909d61574277447b886e11ea2cec3290b39169e32f830f0d2516967a986308b430eb44fe8f148b3b0cac0d0459b8a3a147c22945998a5214b4229459584ee2e7a2c8c2c10209082621682090861163619b81688b170924058420989ae114a091cb830aba2e2206cc51101b214dc0918b9f0aba13245de41238a86082428880d90246159a2b1cb970aba2ea2268c14d06b6087c72d447986721aaa203c4db0d1d048e1b18537017e04dc13782910992133413b8479024613641d783d51c0614b4209841503463952091c537017e09bc14d8291042a14e429a80070012101c091878305c612a438d8145036e) (q (ReplayFast.packedGroup 6 0x7600e874e876b151c1da462b8c5602f405c8bca8c57316405a8c0c8c4f150c313401d8eba0072313c54519a918862a28d048353150c0d446098a86151460a46078a86316a301c5430a8a35622dac3b70b6a35ea029c01b00a5050e2b0854502862d922b1c5451aa9014e2a28c5e803702fc2a4801b00a6158a02ac5431665006e02a8053003600f402382ba8c0315145e945c38ab22cd202ac05300aa170c2a380bf017600ec62245f38a1205922e1c0550c410e0e2a1854518d506a62a28d6281ef1514632405581ee06a405f805300aa1bf41c140558dba1cb413b8054870702ec2a1803b0306318202ac43b019e01541b441a9817e006c02982bb161a01040d442bb817602fc57641a995aa17ec2b08b0081ef03dc02980bf0a8a00ec2e141438bf630ba07bc053003602fc2a28b3680a702ec2a380530036156407b803b188d03de2a38b1681e722c44ab84e70285014e029803d01e5015e05b80bb178a2d242fd8bc280a715642b0805701e6151421b851b0dbe1b040d4862b007203dc13b8dd500a6033a0d4c05701e615242a284370a361b042ac8561007600e407b85f3030707a46ea40f7816e18245fa40f38aba15642b0801b0c4e10dc300851b01ee09dc36f86c10efe033c06685f90bee06140c184d5060e007415d823b0f0a1e2c6cb8703027606a41c281111399015e2ac845b01e615146e783b70c5610dc07b86fd00ae375430340f388b615642b0801b0002189c2a1843707063e541ee87410e620e041c286010c0613c40798a870b122c0a18bc31703b918e661285fb16b918ae2a185491931189e2a48af68c43006c2a38559162d187e2a18b028c3710e47ca460996ae17ec5f446078a86359a300c545168117fe58385fb15ad17f621a80f68b971cbc1f3c3e71219170e05d8c6489a7158461144d18ab2311a00dc0bf0035131e05b8bfa80371524263801b0ac5131e05d817d0036097c02084098ab2318a202c56118e9044e08980ce803702dc00d43b58a8a150c693406f8b86108200dc53500de15541e18ecf075613ec20f80010236006c032406f8a9201ba051c0bb178d01be032806f076a028c20243b58ab22ff2051c06500f601bc20f85350ab2157426385a514be34ac2a185450b963a8c692844f1a52134421c8277076a34b478180a2880b1584037840500863272202c55d00de102437e8d7f1f2a10e402184048813010c63b8ce7080a0a8c71e8ec8880b1514672438b814a01c2037c5490a6a0e2c1d583a909f6019403d84d300dd0e2e032807b06c60ebc1e38545016e02ec1c58a6106d21cac3a384091f2a24343768bc1094210145ee438b817602dc29a843706d21cbc395804100861b043b1838b179e2f145e9886d1baa18845ea45fb9e4614d41138f3f1c7117ce5ed80b5184116962b08559195d131e2ac854719010aae018802f0702068c4c741218556067a037c001024201d4039831700dd0ffe2ac8b92864b322c2ad8c70860b09dc21c83fe824300041d5812100e5028e33a897480cb019412f8545064a028c05d80b7017e151c18244819c263b221ffc0cd11e23b22182c4c70b4a0ffc18280491882314c5e480f50bc6150c1d88c4e860b2ad45608a950902127c48687410dae1bdc3928f1f0609169664284eb8092306a263cd31009231321ffcabb180234dc68680f504ee10e42f180cd0db61b742a186fb0efe131c6994325814602ec05b84eb0649097e03280a3017602dc1ff832504be151405f80b7017616921b6c3851e65097e05b80bb00ca028c1ff83250a8a02ec05b836d04be17cc05d80b70c1117ce2f9854706fa186c30345f38a8e150c2fe4481886e10e455c425f817602dc12f8a8f1796304413b84390902151c5fc4481870a12047008be3034637fc0238bf087c70e14168c43505a1097e12f861b06fa151c68e437d870a10dc168c37d06cd097e22d80bb0a6a2b2454b89b304ee10e430180471f2a03cc55887430e821b8436b86f70eb6033c7648dd50bee042c0d181e10c6e03840ee81db050e097c168811886db02ec05b85f306da0f8c26ec04917810f8e26e83e30092308226ec45b0bfe151c2fd436d97b2307464a845b01ea10e421087430e821b8436b80dd0216032a192c4dd0a3a148428f8f0b064a0db42a183d4864b0294000832487ff15141ff80a3017602dc05f84eb0b4b1694300861f0c4e01245e646278a8e150c07a80bb017e01246308c65188a0ec42f146239baa18860f083b88c3f3554606827701ea187c2a38d168c3f0e147c94601817602fc5628049153113ae05180bb016e02fc2a184ea87ff150c2a283ff07ba028c05d80b7017e13ac2a380bb016e17f430086098ab2303c0248bd08c031804304861b81ea180a304cd1d0c0f01246244603887209dc7ca8f2d0199180622d85ff870a10dc39845fd8bfa2a3c0248a8c8bfb17f455b8049152517f622d85fd1536397454b45fd886e012456484f3158d0ffe2a283ff014602ec2a38c7f0bf7012460c44eb814a0004275811b0be20fd4785851f06da0c96192816b82d600ca1ffc543014614dc52c85fd06c629841ee80bb016e0ffc2fd85f287ff029404783ff081617c41ea43ff814a000473683fe8bfb0d8c53083dd017602dc2ff85fb0bf917fe05d800103f638ec75c82df0116159a2fec4eb0be517ee1c287310ab2) (ReplayFast.packedGroup 6 0x89400c826d02c63e8c1ad827f0626113c08684a1093e15646b0467b8c3a02ec33d857d0dda312c62b8651189d1bb60d5861d00821bb42d880491a6a156c65a46ed80922e5a373c4a1093e34ea086c93513060434474467b800a014c6c581aa8c3b19ec0d5c1ab0b06187437286ed0ab201246af461d8356160c05d855d0aae3144133c0491a6906ae0d580530c3a00142a082671c7219f402086e5817619cc2ac8c548cfb2e84279c559177106ae029841f016e11cc05d800506c606ac087855d0aae15046028c511a6a10dc2f0845d093e113c4c843ed894234ea0d5c6e50356157427941ab8aba1b941f684370c3a107c05b80bb00a6302c7cd87410dee1c941b483af05ba13ec33e81ab17ad1b961f684370c3a107c05d805308ba373c21083af0e820b7437b84fb0aba1b9433e81ab18351b9621b841f1b9e10843a083ed075e0b7427d86f70176014c00280410a8219f40d582671c722daa30ec0bb0c3a160c37a80bb0dc9187605d861d0dce1bd62af856118aa1bb60248d388dcf02ec30e86e58cda30c40248cc68c3b187437285610ab6352a372c55f0c3b187465f855919b1187605b83ed083e014c002854104d2077c7b883630bc2113c133843708e618742ae8be08c3b11744bc861d13291b6e34085b68b5302841e382070b520b6236ac5030d491b4e2ee8dac84071a0410189fa87db10dc1f646cf8d021852366c0f501bd1b1e1d98b028d8706cc0c846bb9aae012c68146b38ab630ea358c49f19911abe0d08e9f068e0d242ce833904da18c431f82848d5309dc43946a18a061aaa34ec51b0ab6157c6af451b8a36331234dc55b0abe342233fcca50aae329a2fec55f0ab635922cac5950bfa31ba33ec05303d6099c134819f1d7a3cda33dc05308fd19e62b6819e8cef156c6ae4673817631ba331c0bb186105f605b817c88ff179c0f541ab800a18040f581ab04d211fa32fce790cb30d341ac82328cab14a4290841309820e9a0d8cf250361194e025804516ed1946710849d139118f62ed863c8c9b0ebc1d3463d8c7e184a28cc0050176146231dc0bb18b918e60fa81948c57176c31f862e8c4716040ef4621800206cc0cf825b032506ae0d581ea8c0f18fc0ca81538c26054c30846018afe36122ffc5eb1b4106c67ac8dd703623b2c0cf8193048a0cc47d1835a8bfb157c61645b59cf206cc0c98f8b032116562ad85571861158e7d189d68a37155c66342038cce0cbc35641ab84ce080c0f981aa8a333ba461d44f3816e02ec5e444ef8ab634f226ec55b180905f605d8bd080a705f4029801b0a9202fc64344a5879a13ba0bec053017e02ec25284dd02fa006c032803b1639137600d8c4c894b02ec05f80530036010462644238a862c7a066c0f501990aee2a1862081ef150c07b41438a86050a029c54900a5097e25d83aa81ef15145d9405381ee014c2a180650176006c627803b163d050e2a28d4481ef02ec029854300360104627405380a6012c029804901ee006c05140f780a63884397872b0d821d1c024890d093a02ec00d853518ae152421183b9094a306a029c05301ee152405d801b1896019401d8b1a81ef006c02980bb008a010462540f381763142029c54900a5028e05d8c3680a702ec05184370b0e107c1b1801b00a617bc22780f700ca083c0a18c1b18f22bcc09983b703ce03ca0a1c437003614d415d86fd1baa060c0f28b0a81ef006c03dc041008630da029c0a3086e01ec032801b04be006c29a82bb0dfa050c0f28181034603dc2ab855b00a6067c15184c7807a2c9203dc07b0176131a252c1e11ba9028e2a480a3094a17bc21b801b0082019426e85fb064a09dc2da8afd09e3156c59044dd96d616542da8ad2894b02ec21b801b0a6a306c15d84a50dfa188c62b40a38176006c2a280f718a601042ad80a2898f006c2a28c5300822e7a252c43705761dfc4364457814a01ca211c54518a50f9e2ab8c8e85771cb46bf83e684bf151464640a38036014c2fd80a28287151467840f78a8a3522051c545173d014e2a28cbc803b02fc263401b8a92006c024801b01761564022803f00ca2bba00dc01b003a014c01d854304be2ca2029c01b0176181a00ec01b003a02dc05d805309ba2f6202bc4390845014e029804900a602ec05f801d183e116c2a38e5d1831014e05f801d0036324422d80bb183a151c63f8dcf076e097c57a401d8a8e006c029801d00ae012405b80a280af02dc5fc401d803a01240258561008a015a00ec0f70036007405f80b7181a10d413b85b504be2b7a00ec62b086a09dc27887410aba17f428d842308421dfc36f845710da17e42fb80cd0cee007425240f781ee012405d80b70c0103de00d80b70a8a3042029c14300a6006c07b80bb0092012c61a40f799be011c31e40538286014c1d880f70c9e02fc05d8049009630e207bc519017e02ec02480f680a7050c00d8053017e13cc67b80470c75014e2b180bb0c9a014a0a1c5ff02860aea12fc04104bd0aee05d80490ac2011431c4143828617fc1d8864f0092011401f80650575193e22d8770828717fc02480450176050a31dc0bf0c75193622d801b1b9e0edc020864c8ac7006c05f85628c9b01942a28b2c8c7b02ec621463b817631622ffc01b0ac2156405f80bb18ba17fc6a98d1b09e710d427945ff8076010412f85450bfd))))) (q (q (q (ReplayFast.packedGroup 6 0xd8c298852b1eee0d8c00a8d9c826b0d8c0ba817706a614c42958359069a01b410883d70b6604d41ce801904ca0d5c1a98359069a01bc10b80bd13aa00f4527421780320d4c1a68216826b0d4c1ac806d0422168c295853106c60f5c1ab817b02ea0d3409a806f075a024415a8713096a27cc01c89d48e27149429580bf09810ad6084884f007221c209ac2b506b20d4c036820b031204d42988363042216b42d9852f072e15ca15ac52b0a620d8c0368d9d07ad099609482178c020be209ac06d06b20d4c15a820a80db1c4c10b8207026a01b46fe82648cb30064297852502ea0d4c298834d103d0996132800700de27cc0218a4e84cb05ec0ba8359069a099210bc3630e26081c430806d03c20ebc0bd81751e4a19646ce808f108e01bc10b801905a602fc5328a4f136a3b1c7a846598cb2205240fc2f90176395a40ace790e2701b440a83af06a60d6410683c70b6616b4389481586c614c4295839907aa0f5c0fd83990a4a14c41fa8815105909a6297852502ea0d4c298852b069a17ac2f684bd003209a472b82f8903b1584517471383c228c41558a3113660d8c2978531072e298c1c28713131d0aae0bd81790555206e2f3826e90330cbc17c48178bc239ea408c4df0899203e2a3857481af0a042a980d68f3317b405f832d0f3120363fc8104829b0a8c0a684c8901713f418e48078546200234bc6910d2e12a427087a8900b11d41044801833e091c0d041b5836a088c0ce46b78d223e143dd86948d5b1ab435b850306391ffe16385168ff31224247842c8317094c0594187830e062c30a47f58a9237ba3f9c48309c214ca3f8c33106560d241a382850bc209ca3f6c3150d25128e1718f1287db128c62583ed1a61128e3f68d41094631323f6c49f093a315a3f5c32905591fa62aa81908fcf150c2ba47e39e7206723efc1f503b106f60f681bd03210d962f0828106c91d462a4875081b71b8406d47d58626051a3e0c3131ec11eee221878c8b5f0af42d742058bc2001410245c188723cbc6bd43b9857a0ee42e08d988f73178413847b78a8e0e342b947b58f6a127c2508d1e8f6b348c2518d168f67160c1af8e190bf638da3d6c58305d208940ef437b86f61ea23d5c0131f111ac63588cd11856128c66146b18d62128424e8c288d631ac461947a98bda02fc21745c789ee171a3d3c58303b51e9613c82950a2d063e1408553031d1e8e05f846b0f430a94078479f8bce0a8c31a479d848629dc10a40e19b4e038218bc317024d1e6e3cd8cad087232c23cdc43b086e33323ccc33304e51e5e0f9827d03ba14d429d8195000209c22f9c08f0be6024a28bc5ed0a2d1e462f382728f1f0bc40ec436586ca09c23c6c5df085d1e2e08380e88f0f177c222842c8b8f120c2d044d789ae109c2e3478589ae120c27c85328eeb1dd46de47818ab2327a3bfc9fd1ba20eb23bec2bd058618423bac3791c6210ba3b9cdbd06ea120c7ab477187860dd23b7c1e5161d172e21a85ca8edb106c516476b80d63d9232ac40d0ca9018600080608c030d7c30044cb8afe132a3a7c5490e9d1c9e2a28726899f1584267463b8a8a18ea3b4c3611dd513262f284c8877316041dc433f8af60cfa190c5df06411d9e0048e408ecb155c55f46678d02199a3aec3db074d1d6620c8e808eaf15646b547558ab2357a3a9c55918e916d62a485b4821b16040864751838a002c0c9474f800616d23a5c55b1a69172e3a585ca8e4f176c393474d8d0236ca394c0b718011c8622c8f988b5300042d4467b8aba33f2339cd390a33155c69a410d9e46089c70c8dff03b60bbc0dc8f3480df1ca4390867b00de014c2ae85590ce6043428c425f8afe097a390c67b0e421ce42ab80f28e7302ec62a47218cf61ca4390806f00a60014774804b01451c8605d8c4a8cf7012433d8721008e1ce239dc55919891ce6037857f0b021cde2ac8cf88cf701bc39085810afe19ea39ac5571a711cc600285fe8e530014029860100dd1c860378053000a361238fccbb02e3155c65f416f82de05c4065471d855208ac0d0471b807e2c2a38cc55b1a851c5620a870a88f3068431886330a0611e2389c1a30ae51c462ba870b84aa1762384c55919b51c1e2bd8e108e0b156465247038ab2335a380ccef0ab6327a372c55b19dd18ee2ed863f0c1d04de09b80a08b9f19b465f84cf8ab6157c6a5417d8af61762086c04b0c7501be03784cf017615742b0855902fa0df43728c2d0b9e2a72037c4cf021a02ec61b806f0096312a037c4cf017602dc5e4810d186e10dc029800518a2155c2ad8c55184e179c1518621033e150460d81a3037615ec54a8c4f01ea0794182818118a61bf431f8d7f00dd133e267810d016e15742b08559008e2fcc1be8d09194a173c55944cf821a133c33dc0470c3b012467444cf821a02dc02980050cf615042bd861d0e02133c0238cf4899f10dc7cd87430e821b2c37b872506d21c0c2ad8047075e014c0008c9f19da0a8c0cf83b70c4206ec0d18b0b18f22abc0c080f5099d1c0e0238cee8e03011c5f746fb98121bd62ab8c048cf704342f3861d808e06ae679855719dd04360d5861d017619ec08685610ab218ec61685b10ddb01145b1410d8cf610dc00280530356179c30e80bb016e150408685610ab20124662410d883e043c2f38363054616c40d081d7043e) (q (ReplayFast.packedGroup 6 0x6606385250a5612fc292853107ea0064179805d0a5e14940bd817506b20d3408b8095045e11bc2f380250f3e198472141178082011c4f440c78bce00941ae852506a614c41a681170272208c17c8d8b03d6075c78d83fb0dd6289c50d8a19018e278a09cc11706a60d34028801905f2006401287a9088a04e41ae831d017e179c29883591b163d140ea85d902aa09643148777004a0d5c1ac8d6e82ab179c012835d06ae0d4c1378e1b050904e6012835d06ae0d4c15184c91b160a140eb819a826b0f042bd85b6822f151c01241098c52183a03fc7f706ae05d41a98359069a28fc5088a3514860fa40a5821b12050096012817502ee02ec40a40598af6150c1af8d8a804b009402c806d9386238c01e808314250166012805910ca04d402687e503a6048a012c07f06be01644328135075e1fdc01d8047008204243f2812300da20a401289e91346160c07a85e313ee3844266402590ca00ec03f81090fca016409a812300da20a41e380470fee0174297835702f605d42988359069a05e41cb80250dd2176479081c90aee04e431f82ad02aa045c07a82b50512069442a413980a2219402c83af0fee14bc29584530f5204e44d889b90c9e26d209cc86500b20ebc3fb80f50c1a178c535411790ca26ec3068a6c8213011c01d89cb13b214ac298805907b601fc2a1847f0aae277203fc10900a201fc0b988650a5614c402c83d700da14bc09c85ef08a60ebc3fb817502f210ec07a85e31106214408b8a0e82e7269c02489b2827304e4028807e827314ac3fd81730a6201641eb8865026a200c1ea88090271083624e88aa82e7178409cca750092288a084c5310a5601641eb87e510c901fe02c852f0a4a05ec0ba81770a6214ac1eb807f1cae0004038408182ea05dc32f407f873a085a02cc8650212020402c807f04be04e401e8a12827300ec04041098a4601fa040c65900fe01642bf83a901020d64036817b02ee01dc1a9820d02e60162040c083027101fe08484710102270c3f7807f03a50206238805906ae05d40bb835306b20d3404082ab11fa09a440f408188e205ec0bb8217010201dc37c42ab82ea05dc47e82aa88e304240268051007e1bcc4108a18821300ec08484710ff5168e1b085a28b67152c3a64471821205ec0bb808308e21af44714471810611c402089be88e30164041858102f605dc03b81fb0fde0784001804113e227944fa83b11c9a16ca02dc00b0fe90166292817b02ea05dc295882b00b2016c08484710102130c00c86c300ee074404786eb808201244f846c38092274a32cc8f713a111c6415805908e2148e02882dc88e319644e5405b905620940ba81770a46016c02c84710d85148e02c86c31056020443b847193861fbc3f281d2810305ec0bb8081139501662388059007e00ec50c405988e220ac292853106b20d3443b8217104e27a4119805888e320ac412817502ee1c3c02dc8770176016c094849714ae293c3fb805d0a4a0d5c1a98359069a1aac528847114aa1bac291879e8e1f20ac387882d02f605d479088dd149520b6387882b01061baa387c04d11c51b0e4158a4910ee1c3c361482b807a05d40bb882b00a2011c32f89c29057072c32cc0510cb120a64d4860d145d2096169805100311f9e31b87e690470064292817502ee14ac43c84c0904305d40bb82dd025202f40378a72903f01bc4ea40c78a4a14ac20f849d097a031a387c17b02ea3c8438748138af616fa404c54b1e891fbe0bd81770fdd1f9600487e500fd200e00181228ffb15e41ae8da48fef0174501855914111fbe03987e5826a048a036c17b02ee003c35e806c80b702f425b805a8fc30e041bb46c3942a01044f540838106072c46e43018bd60bcc139408382f605d47908856804b013429785310022009202ec083016e0c0451d805d0d85020e3f080b700b901fe0bd8177001201ca02dc17502ee04a202cc3fb02f605d40bb805b0ffa01fc4a78059117901fe03f808312591f86180887a8d87157c536460d8a5e14c4306406d82f605dc091806d00e518361cb8828810f15243614081842e01da02fc3c11b6d01760ba81791025016e0bd81750c1a016c02e805f0fee021c401405d82f605d40bb87e5010e1f8202dc17502ee0174040805b111518363f7805b0c191fbe0bd81771012017c3f7481d85463a3a40ac051025118862a48620842f209c10b465f817604a20cdc1b30335085e10b865f10e9204e15280e88c1b05d40bb88bf00fe22622d1c5e91b5909a60bd81770c19085e10b835906a6082c0bd817704d201ca063c17b02ea204c063426986b20d4c105800304d201442d14713800615022d1c35906a608341058dad0cb10aae292817502ee14ac094812705ee12f210bc13506a60d64106820b07a2296c0258a48826b0ebc298852b06c604d47bb85a3042e02dc0f0835f05561c4c1ac8357039201bc000817702f2378405f89b5146629045028a1b01ea0694425810b10851c4e037800102f605d47908de1017e27cc0208a1a855701bc000817b02ea0aac51980bd141e1c4c790804113c91c4e40e8a28842f04d42d1835f02ea05dc10b8051003204a40e8817b02ea001c004808f11c516ce4fb8dd5087637941b44217842e168e09a8363073b14c42958ec507a9085e1af8ded042d0ad646e8a3a84cb15844174217826a) (ReplayFast.packedGroup 6 0x183c2bc85b706c21b3c16488410c8a167441f857307261894002800306220d2c10583d300ce0d0401783650d4619a41a68494907f210434085790a9616dc2ee860f0c8a0d8400280030d9e0b242b6824d1b5e0f4c1e68067068218940188365107e12522cec5790b6e21142b98117049a36bc0e483410b3a1a8c334484586ba104c1cb4843867205ca312c4871086199c3128dc49087136427c8108908316cc2bc854b0d0216e420a85dd0c1e210431d86450406136408448418af2152c34085b90bba183c36782c90baa0d9427e866905da18b21b2c66713f61a8c1b24495892a0ac407884ff021120fe2bc86810bba20fc27e82590cd120fe12c89fa901302fc15280c708d6027432d46ad89920a8c404465b8bda18d2261c4f908ea149c26142a985e23acc34f81dc85330aa414c80e28c5b09ec13f80e28c1712e474d878305ea376c305866b066a18b435643a58afe12d41d2405f8782153402f848b06f103ee32d80fa907b1794218483b9dda37522d4c00f0b52001a0bcc54f1c7605e475c483797c220d62ac8be687670ecc7bc48338176179c178828e905f02942f9482d86da3794764482b85960402040c1c507220202341c6810d060f62414c6811b2911ee048847b012511262a8844880d30d840348006904f0ccc07144e589ca167c34a476b86261daa412c0130569208e05c85ed0542202413748218a4214b4237481f82aa0dd240ac3bb02111b3e2ee854b0d9d095631f8535057215d412a81c88ccf17742bc86669027145c404c7fb04850b9e25685210a3a0b9c1d3857b07b51d7625685210a3a1b0c18e857b0a021d72401c4450f19098619f826107e23aa23ffc6330c620cbc35047fb8612167440087fa8d5310e4354407380e6297403a47fb9f46038a3fbc2a31bb51fd66de82b9082a09823f9c3f107511fbe284808d0b191fa66c183c30fcb14d41d447e3859e0fe418681468fc302f425885ac8b1302dc2c4408b8822022a3d1c71d1002038a3d0c22b054d0f1e1e388128e930a8c3a4479f81c607f43c8c1bf03211e1615681ad01c51dfe13c81728e9f13fc3a784c1021e023426c83a88e9f13fc74e46118bd61d3a1a6c309069912462488648873f14041cf44e18c7e176c31e84e10c211dde2a483430a8105ee194819503260afc0bd40d586ba0e440068e4f01aa001a3bac80d091e16443ff477387a229a23a7c2f3051f09c414782728e9b004c2aa8777032209d40d180cd1e9a10cc3f047238bca10bc21684a708c20422387c4b707860eec1df843d0212162c28285091381162e0978129061a3d92045c08b0b151be60508ead09f60f1c008805f0a9a046c6c7848b14fe0422147c2bd051e3cdc7b9817284bb096412e8e7486ef00d474183768de73a7407846eb825216d409642f78a862cfa034ce9b09723b8c17b80690259093e29b84b7086214dc29a84b706de10ba056c24f01591ba625a842e8db310b425381548d870c741b787a88d6b09cc135853b022e077234fc0bb04e226940b9450b8bd6376c1ab845086770cec28544d585da19c419a8272860f1354183813a8ccb0d1c1a882328cbf1a4418c8f6c8cb3110432f8e650a76196232fc5350cb30eac2f8460d8a6e10ba2e3c4850211006600c88168b6b0cb40b4450b8a160592167c9db1bd5020e20b808283cf1254167864883c7079c0f18ced03d22c2a0f3cc8915e6079c63c41e383ca078c58f45af881636fa2d6c5e508ce10c22d0c3090656038a2c4c2a10a8a17840e982050a81158e21e81088a6714d472345318822062a11ac351068e08d40ec452f881a0422295cbe117d611645f242418d6a090438b45259c120612075c55b162d014607580f1091e014206dc0cd01ea036c36c41258f4611ac06381250639148e00d8540899b012c01e8afe899713fc282831c897f160435544a585e209ca18bc2e5062d11c61c683748893177c22283c5878a10b21fdc27304de16741b2c30901c5006600c8364840b006410243c580321dd21dcc0190ac50e7e00c8772873b00643f9436f8032171a1adc0190efd0d6600c85a086af00641dc435380321e121a6c0190b5d0d1600c87e2868700643a743418032129215ac0190b690aae00c8f7c84d30064265426580320f12100c0190401098600c84488233006408c41fd803207f210bc019073d07fe00c81fe83af00644d541d3803209820cdc0191e7105ee00c8f3482f300641a2417780320d0a0bac019068105ce00c89d682ab006470e413980321c8a091c0191b81045e00c869e8213006429940e380320d6a06ac5ab0b12038c1608e82818f0a943c8408380ce28b2040c0130fd2152411e85ad0ae501fe05b87a080a30b04083401980a2020400c406d8aaa3b7202ece3d004100960068d9c80330064012817702f6372402e40198032017403684cd00820352036c0250022020c10b812280bb01740364019818e0064012835706a604e403f810902aa0a12084c535017e179c3c38445085e199432e8109048501fe29280c70032045c298813907ea1604264807e82ab00640128139018e149408b853107ea160410b8013010e01fe132807e8273009404ac5e71c8501fe0bd817506b20d34117809500fe279a08bc4b50f523c1c012836f0c01006600c80d480bb011c01d88e30106272a00cc0250bce031c00c857f1c85))) (q (ReplayFast.packedGroup 6 0xdc054832d1c8a39c4104c48d056500a629c801b000e00341a982a307c214dc1ca8029041211d426582f78a020242168c2f705a22b6c56e8ae707f62b82168c3df16322c941688b3887bf15742ab8b2085ef2d042ac8b228417155c5a0405584160fbc02a84230a8603dc1ef83e115c60f8c54385ab0546157417b43df8a860f7a1fdc4350e410fbe1f782f70a86157458f43ef8d5a082e30f854304150f7e2a38b1487af006c29c8df0876b18b419143838bd609cc7cb866a857702fc34b83150945097e00082f50f06097c25d876b025906a63d480bd042a1f040964143817a09a207bc1430c0606a402280f68353050c30183d70c4e17ec02582ba8287050c1ef83fb01ee006c29c85fb057606a42008df5007a0fba0d4c3fb01ee050c1f086090bf60aec1da837d008e06a406f8382880315142a18acc87f7010c15d804107aa0e0a1f7c5430a8a2cf21f0c2a106a50f7e2b0862687af15840a143d5803614dc29a84e905510e7e0f4876e85730ae4137402d805a1db21cdc2c50b410e2619b808902d2058c27f812c870f0b1c0834299857e0a621bbc48508dd04461a5811086a7200400d853707f63e8c137432389463c3414880e2860f006c6c181571d9e13dc245825b87e604220e8c43f08c210a200dc5470035040600e810082ef011c01e8aea8227155c39c411184a617ca032c3071d9100761658f868037007400d40538902015a00dc05300363444029801b0ab632aa00ec0530a920074640801d00a60f5400e854500a634a408880cf034601940cf4111803a02ec0298c46803b0074029801b0176310200ec54900a6006c63e835302221514029801d05460c8c20f8545089e096c029804706ee14d40bb811303c2098c0ee4113887209dc6ea823f12a21bf40e886dd022625aa1bbc0b717d90076029801c86a70444029801d0222067c1a98565034615140298377016e2ffa1bbc053003614dc76484390dfa35fc21084550aae18cc68a43538a92014c00d8c7c82231524029801b18fa1514029804100ca067c2d581a306a617ec08880cf017e0dda088c04719c9033e13b8ec90dfa1b746bf843900ae04440674377808e33821a9ca8b172a03d405f8305172101960208064865b0664201406584b60192191c5571a5d01962a285430a92014c00d8d13171a019413b80bf0bf6083c2278d0f03c610e44a843078dfa35fc7294303865a023a16cc5750e2a15ba16ac4a70211007e31f862b0c660cd400f42b98ff609ca157c09f038606fc0714299848e06640e44249848a09242b3428d84460a643d14283801a0dda127c2bf0f0909062f687748117022c717423f887220ea11ec5eb09a908ee05e870e8133155404c423986be16a2103c0bb1bb906f62a284e0836317a43744125816e04920d3c0bb0949060626c85ae82df001429141358a9a04d20abc0110ee104ee00581bc82630b7c3cb410b801606c206fc0bd049d037626d85a6818f02dc06340cb8c7e176c2a2860f062a18f2064c6330a0618c204fc2830d161c9a04cc2d507a2081c05782d90ad6271c045c06d0026363c11e86b90ad616f2042c3750fea0ae431f85210e16203a03ec55919c501764108352809f156462e40238c6a18c42c788210a0a121c08440178e86116c3708017029203d406e40218b063b3a00bc023010a005c3a1845b07ae0e0400d80011b7a10cc07a87410dae032c3a186e108b6037c06e810b050e1564365805d013201f404880bb16c5005e04280230e861ccc22d80d10e821bdc36b87450ec21b8436580170036107c00083dd02360dfc1c08389070e15646de839f086603d406580cd01be0374098810b06060a1c0cf81a1034620ac045802100fa013c04f877105aa01c40f0818101921af471c8b7281930fd435d84fb1b261b44442409f81762bba042c02308b601bc2ac87430dc21b2c07a80df01ba0a1c0cf81a3004201f45c98e3919c6011c05d8c468047008c03785a480471d0c399845b0e821b5c370801b0002008c1bf83810ab215846de843301ea032c06e810b017630b2011c45b0e861b84365801b07ba1564042803f00920e6c02283df07c2158407a80df01ba0c8c0ab86ef0de238346cb86c501920e047a68023047e027a064c0f50e821b5c0008dbd06ea10cc06580cd02de0abc18183070276145438b80c901222dfa064c23901ea1d0436b87450ec21d0c36580170132105c041802101661d3411d81a704820b542cb8c72810b15642b0845b0e861b8436580f501be037427a808501920fbc1c384010045032619187410dae1cf439f870d0d92055c08580c9055e157414643d781ea1b2c3708f4d1c7e037a1eac0bf1a410f4e20b83d907aa018c6de4365866e0cc4074434d8e2215ba1a0c48508360422177c55d15b9082e2b08b1e840714ac1018cbf08b6333a101c45d08be32da0f8cc2d0ab2309a001c0030da5061e195817280cf149c29683d68007177434086cf0a96183c16488410622000c12880e305da1774340863b000a15e473a82728007177434086cf0a96183c164884100ce0d741af85790b6e000c0c381ff015e15cc20983d709b229c4197866680cf0c442bc81f101c60bbc33488430c45000e34085790a9616dc2ee860f0c8a18ec1ae835f10821b3c164859d107e15cc1c9800304020f5c28e84d90405000e2ee854b0d02) (q (ReplayFast.packedGroup 6 0x13da039c01100e5030e1e080c28223091c088424986a2092226dc51d09b5017e2a6805e880f0aec20342b1844a0ac2191cdb10645090605f8240897702ec313430f896e0c3a1dfc3bf09751ae62c186c283a317940e846ab8af220a202ec42700b913a600d84e88c0f152430343018cea0c02154c1a705520cc475946a39966155c6574697817e12ac34b87a889b7136c1ce87a88d1f02f4347469789c61baa347c4ab0f751a2e05e816c80d302f4034466b80920ada333c55b01e50ade05d802c85170a2c3ac82b6859f0b3c27187e28cc31584372444b89be112a32cc2f50f0605643718313110114961c085248c7b15843a5462f8aba357a315c047005902162a28391001a0212312c55b0ac234421ddc35d0775099e312856104ce0dd4016850b00961b92313ce8b0972182c3c18ddb05ea0e0c15e82850d0e0aea312c56106ea1d2a028c05108591236246862e84cf158413345c18a9a0dc2133c3750ab6099a214c2770b810d6e2f484b50afe000400d82fd075a0d6c1df842902aa36f2311c56109dd187e67f855919d501ae6f5806b059d0dd612f83750b4d097e05d825e877702d46c3425f86be097c003435b8776137c1e084b506b5140e281894c86eb15841ba46038ab6157c695430787861fcc18343758ada011c372412380220f0c76783ab0a8e048c1ba45c38d020a122b6c60100361842268c29304dd05ce0068e86810705cc0ef402d89a2170c01686230106151c2f382a308f2187c230c641029b0a8c297819f000215b411040838b8600b4311814d08c100b60168082894b0ac435a41b78aba31ba041c04f0c061564376402d8b86134423080d51bfe38e40dc81b7044e0a6c15080e3033617cc16f853b03b207e4188802d01061294138462389a211842c08e488c3f176c31f847888c3013c02584608c1b157454a45fb8aba314a268c4d10bf6175c2a585c28c13088c72d45c78aba171a179c5eb05e5180e2ff8c548bf717ec204c4091899053605f82a3029a090c2dd82e90c86038c15881b70ba117ee2eb86ad0b8513462688c4082d702dc2f582a102d636322ebc5fb0bad17fe2ab8c508bf7155c2ae8c508baf31542e3c55918dd0c0673b8ef10bf10bce17983008b87169c0f844bf872212fa2ddc5e70ffe09ca2dbc5e7018e0a943ff45af86c2179475d45a984ea03ba291c46b0a45169e2b0855b18a10d5e1ab83008b3b0d742a68f448b2f1e543bd43578e620d5a2c7ca951bea2baa1abc5eb05e70bcc1ab82708ad70c0400d85fe8ad3175c2b7456581d23da4076439b9d1207fc0c740f9824203e407780c7036e0e6a2b1c63f0bb60a8c2c48569019220841bb834c876b36c41da454b80de14be2f382a3057114ae31687b8897f003401a80ff044103ee1ae85db0c7e384412a880f06920afc16280c90c621c9c07d86aa855f032425f409f813e0abc07185d5056d148e404831c8a2b0e141b3404f809e312a25fc631065e198425f881889fb166c753417b8a2e05ec10a44a986be1c1a1edc4a90f7505ae3fd826e806305ac018435b8bd20f6c1ec8445087a15fc1ad894c89ef36ec07144f589fa18d2270c4f90b8d135665c848b8ab2334a082c52d020911f62ac8aaa88c330ec2ac8c3688231794217836f1079040e3fc8102880f1a3c20384410f510fc6230891286e7179439184ad085d0d6619786aa861f02f44d78912829f0c3c0a74321881e3aa209ac551088a0c840aa837080f3004403c40c38a9a15ec09a831f018616ea039c44106e60d6423e8073083610443f2837486b310f4220831d06b2258c0aa853506e90dce25b80df063a207c4b141b586e60de420681b486330e341b8425b87e2096a10ec30702d9030e18c80c28437122c10e821b1941122e5be8219170912162458485056512ee2538659074d1296000801b06e9128e26f8562892b0c7415984b10ac512062f680bf051d11f621e82d484230c44108446f888a177c21444618a7610ba22fcd4d1a8619d46a4444d82aa055a211c0111b39105e0078d9c8807042427b872288031eb407143fb982203d456443ef888218341e7c441079d0e961f78441074a14bc1ba43ef877e20521f1c44500050f5e18a825c87131b3437f8e5286a709cc184826e85ab12b416a432d8086011c5b042ef8f22038a0d6c1ad035e038a130c0b70542074a02fc3c100be0c7c1bc8a7f04c21132168cc07086a300a0f3c64903ce121c07642219b7a20441ba420b817e09a20dac01b0a6e14d410583f5036a1b64217420b803614dc7a541b589ee122c08440e5844208a40b985a103b90156072808e80533d1c1a98291003614dc01482710546082c0da821705360ac402a804715e2155c577420b80520d4c10583530546010c56c855d15a50ac610f82df01c5082e00d853704e20a8c148829b0416038c10b82df15d20104568420b843e01565878557162100a62a285390036001c00680550b0e0f5c1a98291050a0c4c29a829b02e609640ee827505460f84332802904160e04168420b833201542c3820b006e1644158852d0659082e29c801b000e003402a85870a6a3dec0548389065a049c31b8e710a4e0f6c1d4820b07de0f8c17743ef95e2012459743e387c6170c58e43e388ba0f7c2ae8b1287bf10d423e87928417082c5a3402980360d4c0cc82a305220f8429b880d0052) (ReplayFast.packedGroup 6 0x1e2978007033b1564080c55d1a11001e003852f0b2103fe304808881c315646a94007810a0094297865508e614bc32a8007037616ac148821300960ea2003c04b000d02260e982d9040901de2ac86ce800f1954297860907be0674115831f007a038414382b9033e14fc0dc800701c60054170813d04d604b4093831102be022403b84d90979038622d81010a5e0e7c070819f01fe21ac0d1806507f50386148821701c2038a18fc55d1825067629781a1033a3984143821705361c1c27b81a307520c7c070c13d025a049c24b814901c10f7e297816d07510e7e1cf8b2e87531b4401e839f8aae2caa18fcc13182211640324213814a00240a2420f814a002401741e78aba1d5a012c52f0049009e2ab8cf2804b009c01281e70aae33bc0238c5083cf31540238cf2804b16441af802703ce11cc26080250aba319c0238d00804b05b4042835f004a15ec18f88df092e15742ac8c6f168610a46b4402582da0094042820f0ab20e7a0f3c609004e367414b83a90f42038c15083e10b1216ac0d082b903ce005429d83bd07be0d340508ead0e9e0fcc10943df9e0211c21d4c2970c12009c0b680250542068415c822b0a76038c1d483f3011a084a013c6e9004214bc013847306be182437f81d3089e1b7c6a48c051a7a352c688843504ee11744b883df1f460a1430c83470d4e265236fc0270a5e1bec1c9835f0c12074c29787110af6155c6798d151a9e10dc13b85cb0dbe00f40668b251bea2b0a388c1d30a5e155c6798d511a8e34546a781e5098b13146ea41d391be0b640e9470f9a7e1c362ab8d3c8dff05b437486ff19de1c2e01e8b208dff14bc374816d0aae131c67940218042322a16cc29b05221c1a013c52f1b3a0a840ac802705b11ba629785910a5e19541af86e90983156426086fe8dd305b42ac86e88b2315642c84707842e14aa37fc52f0dd31574684803d16851b3e2ae8c16892312442b9439f82021b3c6848d0315662fcc22c839f01ea2172367c6cf08b61ba401e80f51676079442e46cf807a2b9232ac2a10b560b62260cdf509810f9e2a883e6888f176c22345918aba3592260c55d1a562b3c1be8c16888f135c00f43938aae34fa054c5571a2900de29683930152164401b43e7888e0dc21d6c52d0c820e3c1a643a9875a0ea426c84c109fe0f9a070c45b01c1170e0978dcb025111c632a839687cf14841f98e98864b1564192855908e21ab41f3446d85e202ec2f38db9034e269414f846c8a0b0bc405d82a11b52067c11286b48a031fc413544eb8b0217ac17980050d9d0c5618a85c288e30214010832488db09fc31681d703de1e3a010c085190e008463e806f0a0100860428021190a11b40228b6a88db32140258c7909d60b76113846d0a763aca010c0850a0a02143d98b6b05ba008425980411835008604287b3004211c4579458b81763672282cc790a0202ec0238c1a8a0314bc1f344ed8a420592235c0b908d512ae134857f060e0d6a08dc58302450086008802102360ff2238c08500722daa16ec2dd078600e457943f9810a0c92030c3611ae602fc2f682f108a205644d283f9024e12ac3ea831303ae01821a2c349068911b611381a708a21e3c14d81171bfd0ef61de87f287970f2c2384405826a030a1dcc58306be38421a2c355052603fa17bc5831d66271417887ad05420ee413542a7852e160c1538344810b156404280bb18420bdc0208b7285ef156417b855d193616c4202440f854238e2190c5e10551030e754833f01860c841fe42f7810a02fc042840f0ab232040378c9680d70d84003806b05ed118e2ef843f09d90fc63d48f5b06390b9e25b842f0862120c23a850105cd0dbe1b7843085ef0d8425b81590b160b3c1f8406b86c212dc03589da827f16b4132406b80d604fc18783a708c6096a07fc62d1175009e07480f101fe009c17b846c881f156463d840f0096324a24ac467092911ae235883c80bb017423a850502510bf61e082fc8c8b1544296838f0c8a0d32332c0bd096e200a042c6650a5e02122fac81b0bea16ea207c40f010a19942f382a30a8e390c300857b08c3158c23084788d7b1af413946658ab2157464d45b781760a5c15085890b6e0684400866504660a14175826a8b6f02ec16cc2970542056474a8830810b1564202400d8a8e00341c88a69010a0b6432082208a6718fc3ff412b8b6e03bc06386430c7e04aa207c40f0ab231ec0238c20881f01cc05f86c5096e1bb43d4831d100606a4220823b05c2051c1d381290a020ff40aa85b5081e148c299413587820efc09a46f185e238ea2fac2750c6e17d236ac2950da904d609a8ea88ddf0a9441846ed896e1ea418e8483088206d611d86ea80e70f0c0088073036a1fa2375c25b074d1ba6544803d15651b1e57d86c68dbb012c01f8af8899b133465046d986aa08ba36ac27b04dd18562f68545088609fc30a46d38222067231cc00f0c711b46025803d165d1b3e00d85408d9702fc2f681028d930d6c7a446a58daa202c35246c5896e1b0a262c4c510d9124624885708d7b09bc1a9828506920be227ec31d09fa0aca1ebc29105360c8c1eb80e288ef0bc417d813108ed0e0e05f85ed09763a2c6d682bb8f1212e417a82bb07051aee2c285408d2f003c00c42af8a760aba1d2c43d0749181e2ed86068c4f147434b44f7857e)))) (q (q (ReplayFast.packedGroup 6 0x10c01580f305a103e660080f91a7103ce079802b0202179c15181a7052d04060228d3881e700ac0228518805700ac07983f6803b02dc00e40f3805603cc021855d020215646b282b919fd04062f5857f02de18442978d0081e700ac079870d00860d7c080801b1a7e33ac2c18d8a820334fc67585e70546206c2dd828f015b0b2405640f38056097c2b6832d19d500ae04d806f0a5e03cc01580430a0d03ce015809b00de03cc297850681e7026c037852f0056026c08d81010082067403781b705ee03cc22c8c1682371564015410181a2116c2ac80410b8e0404079c06f0f5a160c75989c501e6087c0f08497096610940b48741062e1bdc0718185052209d410340f38b063acc17d87ef1b3500ae04d806f0a5e00aa056c7ad0b06066a015c16b013601bc08d80f30056302415080ad039620040d0823306561402056c06f003a33ca015c11b013603cc0568557180a011c628858b0542072c03788010342067c1198365005616da056c11b013603cc2ab8c05015a33ba00ec2a1033e36a43d685050d6a159400e82b081e7010c07941378af6350a079c13719e6160c0208c55138a0aa40f085e101e6353a09bc0d106c6117402084730072155c6778c511642160c15481370bc2197c22f844f086e264a08dc09b008601bc3088cf300de184418f409b8236026c1ff82a703d20b8c14bc041005907a608d809b07fe026c08d82a703d20a5c15cc2a30bce1eb42c1816f0b76206c13982c903370ac40cd85d083d3097c2b681e8854f026c08d818a83d3010c0208c348237046c14b811b01360a9c33e8043033906e602180391621046e1ae811b0bce0a8c75d856b03d1046e04d811b054e13cc02281b8854f157404d411b8236157433e855900722d0a04dc09b171a05ac15c82a7052d0ae6151835d0fee15ac5af80471705026e15c809b052f0a8c2f386ae8137026c14b809b008a1cd215cc09b059a041c18382a78546179c2a3859d08c10a5e0228d34820f0114051409b81360b3408382b900b20a8c2f381e98a8e1182083c5e70b0620cc72180411881026e04d8107008633ba083c5570187010c679409b8e1e0b3404d80a8815b1eb405b82a1052e0a9a04dc35f0b06237c06a811b0186197c08384730626352c602845f157e2c846a1845d013607a441c80ad12bd041e05b81068627046c2ab80391649041e15082f7020d0a5e14b84a5033d0b8e05d852e859b0b341718307808a3432171c5eb1c86160402182d1808a33a2166c57f0bd6390c2b682b980863372157c441096a1b2428183a4851b02f46ce426d8c7e177c30780cb0d6d098e24c836c847f15645c341078342159400e81070a3e122437942278bbe0dbc3c642058aa211146c141f9803607aa06fc3c3096e037c05e830f07de11344b141e7802211220f1c06904d200b20b5cb9d0aae2e820a6c3610bbe383a086c57b06c2177c76040ff8cf633a2064c55d0ab235a2051c1b90ce501f62728e6a80bf0e8418c82d480af0c946494007800e043402b861f00be015c0fc8d3d0a5e0e4a02bc0570176006c002807d0042001c2f580c9014633bc2ab8cf30e3a201c1518d8b040a067c13681a30c5a033c67840c980ae017e02f800680af015c0f3800680af14bc03e81ab019201f4010862b000e18241918db10bd60ae414880e30626096413a816b0a5e04b424b86fb00ae1d0437b818503ca012c69940578a5e109422e805701fd032629780070bd615fc15c81e307ad01f60fc801b000a001c2f58a37000e07e40a6806f00fa17ac00d819d0ac60322102c2a30342067c17182af059a0a320a6c00703f2017e00d860100bd032615180b7003600041d6814d04421d24064837683f314bc0fc819c83cf15e40f341f9800e07e4297804b037107e62bf81e78a5e17ac30483d70571078e12f822302d61b4a010c0850041062e2ac855d1a55055e1688bf682a3156468341138aba356a088c1cd0f8903ce0a885ca80430c9464540078042001c05d80b7044e38e46ff8e6104c60a6c08881d901c607e40dd818a80bf02ec31540218042187c0238007004202ec2044027864a3202010c021000e02ec01385b100be00b4024867280bf001c01080270b6202ec1024027800e02ec010802d009200840138007017600b40238ce8804f009c00380bb0042074a013c021000e02ec315873680431ecc00380bb00de00840138cdd008e3102013c0bb00de15642e98c468043001c00d839f00420c1c0ab853b075203cc0898047004d00861cf81e7000e000402f802103c608fc079ccef008e03ca11fc00100be006c1ef84a1008e155c11f8cf30ac633c21efc0bb15d600f461b439f800e02ec00d839f060e055c29d83a90b8e011c0ce439f817615641cf8c3b00762c3a1cfc0bb008e00f457741e7800e02ec0f38cf5008e315a0f3c00700360e7c18381570a76079c1d4c2a30cf211e21cfc5591a1600f45a2431f8aae1574677418b844e17cc298818b09da262a16ec55d187d0b660ce81aa84d7155c59240a981523442115c71d0c123a8c06580e2800f001c012c40f05ba089c71c8dff1cc20a6c088819b01c614ec16f827106220762010c0850041001e2978025000e06aa012c025000e012c33940ff81fe353a003c52f000e067210bc5591a11001e01280070c5508160dc81d3809200b20dcc55d0ea9) (q (ReplayFast.packedGroup 6 0x5661df84b7085e10f40da41418016008209fc8030f0e1544222826d0016065c07d863b071a1a24270413b8d1e12dc09d81d10dd504ee25b80bd03a204fa099c1c50ea20e440d082c9101d04b62c182ab0036105a083c0bd096e08ec21540eb8ac213c206ccb0b007630da040c0b704f21342005c081001606342a480d78bd6368400283568163003c0db408b8a9206fc0c882510921016e176829d0ebd002e02d82810aa61784005808b03ee15f438981948117016c140800b0116000430384ce8117063c14085530bc2205c3dc82e905be038c3be8647029e035a02dc00b0102016c2be81f7027605e40ac40818016152417d405b8102002c04581f500b5022e045800b010202c408785610ea20fb413e8691028215842ad813318a102c61ea80d88103002c04080eb01620562075c0b1032e041c0f980eb025a04ec75981ed066e1634071877f0526081a075c51d09fe051c075412d8a7604b42674081801602c404081598ac20c1a040c131032e0bc408386e302ba020406184ce81030bc405d81310a76069c4d28081055904ce2b0855b1642117c09988ee82770bc40ee40d981b20aac29d821c825b0bc40838451034e031c711851d09fe1f5407540818102075c3c740d982760bc40838131025a14ec75981dd066e1dfc7af80e28163003c0fa8131016214d41ea84e903b607f412482f6816304c40fa800f055618e47ae8ecd0a7608742b3825301c60ba43ef82290662036405882730a52164a096c2f1034e269441340eb85e2027e05d812c811b14b41c682208103179c0f681d5011a038a005c66100160634007858b008e169a005c08102b2027c0c6800b1b3a01bc07540818102056604f81c300260864267800101de0a9413e8043007a15840bb8ad3106205642328386843300f42ad821881d700f407541c3838602ec1774219962e2a24590837d15c9070e6ce818d85461982094c5611a2504962a482790386064a073c04b052d027e2b0808b09dd023614f8272811717b4172826b0626023404582f1020e26943cc84cb01c607b43c781d7024a05a2046c2f5097206a2045c5ed04d60c4c17280bf0ac2022c04f86c5096e15ec18e87a90eba06a435b8f610252039c2da82e70466063404686e4831b02fc2f68316811b1ea412080bf0bda0ac475783a7011a00f45918b27163e2c8456e8a850cea086407a8862813f022c146826b031a0a0410a82eb099e1e9404f4297807a2c6a0c6c26b031a133a119c5490465049609284ce82b31b8c0ac89ce851b152414b408b84d6004c14682af04d6133c2aa801302f609e42f680bf078a110417181ff01160f2424a84a281cf12dc3d4831d017e17b403580e7102e0ac42cc8eaf07fa0e9a18bc817050218a4705418d8a9217b418987a505c6085c07181ff001606342ea85710ae619041cb852908260dac2de431384fa294a0c6c18d037e294c0714307860e169a186c5ed03d502062aa808084d709ac2d3418f83da06fc0c742f784f2038a135c56105ee00ec2a482e51642012458d847f04d50c1e01d84f085f711fc26742f785ee1acc17b856105ca00ec58542f785ca0bbe2b08176843b003c1ea82f102623d740d387df043a0cc407142e5801e3a1a0bec17d0ae50b8e05f85ed053e0a9a168c00f0a9205ec13c879e859b0aec26184fc85771ea42cd83f08573135c246845285630dec18e42af8aaa0a5a153c2eb04e50a8e025863c852f17b41b086ba8103020414b42338016071402d87511eaa08cc71582c70b990516047815902890a5e00581c500b60e447aa8e2b00650a0e1f18282851717a417e835b055e06c2141c5dd088a11247358dbd01720d6c70f841313c20f64341846f0a4e183c31f847484d329bc14541758af60f040ba423f8026112211ac00104d1019e033844a846706447aa8e2b005d087e1b085e51d1908760f68191048e07620fec5490c7107ce0f982e5046906de0fe8190834306840db421783fe0bba0f4cdf5163d072e13787eb04e106de0e28391050506862aa81c5097d067e2af8d5083370d8c363418b817e0aea00fc5db003d02a60c580a882df1a3430a416b8af21b6a08dc6dd0999041e05d8476816b0874091407780ee1bea035c0b500d504062ed86d481f314a426d40f386c20e0a003c007003903861928c7480f315f42a6801107a238ec0fd837900f216fc271830d0d25030e2f382a8815b0d842ef88da80570fe400ec02100561ab400e809b8a0e05aa03dc52d090a0f641f3401d808600ac356810700f60074015809b0d8a160c10b409b8082175a03dc55d003b0114015807b003a146407c401d8236007203dc02b013603cc04d80d1020203841b1802b015a01ec25b80c3063a1ea42418627017e132415185bb0c0a114a03dc07b015b02fc35c8481096e010462a84c9054602b42dd4101805612ec1058296803b00740218100803b02fc00e852f1811046e41186f48203208c5f740e18056026c07080f38d5a34e2070c02b01c2010c3568cf281c3010435c84b70b0617b47218c40813700ac30b80a30136010c18f409b8bda160c15480410bfd00ae04d802b17561564015809b173100ae079809b00560114070409b820205bc08d809b0056012c2ae806f09e6179c1518273009208fc178802c82df026c037852f02d6046e02281018136152c01580a281e7) (ReplayFast.packedGroup 6 0x1564582407f81c607bc0ea4055817a12c40af812e80631c0c65e402b880a15ec1e083bf0fe60cfc084838f03b5008e2f3829f03e500266fa800906be14f429c8361021600ac00582ab004607040b3820f00fd008e015800b06c2042c1af8083004611cc10180310a1a08dc1af80750fad00c60418361021600ac0058023040611cc08c80050a7e14f41af803106720cdc195810f00aa13ec08b87dc80ab020c1b0810b0056002c011820308e620dc0528119023a1f3c01883370f7a034c3d7810f06be04141fa4031806235e2011c1190106015405280e5011e057401140e580aa029408c811d005614fc1af8339021e18d40e285f102aa1d9a02ac02b0a7214f415580550056002c1b0810b01ca14341af823706be01d43e440e586be0d84085802b001614e429e82ab01ca143208cc5390056071405841178ce204bc358410f8a7214f401582ab021d00c61af8237014a17c4004808f0a120fd4296840b081a3c2c71a8030821f0d840858009014a35e40488337045e092451e819481d30d7c2868237046201d43e480e5808a086c662407581ca01d465a40e587d60f9466240ab86c20d740e1402386c214fc052882f011e047419d802280ab0d840858230805700bc02a80e9005602ac08780a5023a17cc07280a5023a0d84085822f06a2091410e40e5800a14fc29e80e5023209c2087c0eb06be00b429e8561021e0ca4198829f03be1a6a087c36104ce0d7c1f6810f02c61efc26e814b0a1d02ae02a8561005e00ac055805501d60d7c30e802c815714fc002827306a6002417480aa805703a402a802f06c20d741af83490056051413d82c7057a099c0b1844f021e15841f687bf0f621f443ed80d302ad00ae1a78355069201541af802f005a0d84002853f04de09c414a82bf058608640158267021e0be408b815302b61584373415b8f9a1f0c0bf87c682a70d842fe411784ce0d8429f853903f6054c2fe835d0c060d841ae844f06be043c2b083ed086e1f6a074c02f000a14fc04180e9052605141374083800a14fc29e811704e609c414e815b010607720adc117018e056c02a4117805e045c0198054822f002417482df0157038c05581ef0acd01561af802f005a0d8408580550082143202ac117005e00240c9834b030e0684107824900a9068605280090341061e08b8193005e001429f826f038e0d541a880a506be1d9c10e81871af2023c284840d07e9087605280090acd01560528055105d064e002853f032609bc10cc21905820afc1074219865200246e580e306160e2a0c9c0a5061205142d0830301c5051616382c5041d045e1af802f005a01241af802f005a001429f827104e60d840858117018e146a08bc36102160af4020850d014a045c08ec3310666023a08bc35f06c2042c29e882f01ca18ac65040718e7632d2017c35f06c2042c29f853d055200bc038807f8326143203ac3e9197501c629f853d055200ce0758660805f00bc1af8009014a35e4047850900e201fc1aa802f014a023c0ae8d790a1214fc002835f001209c40a28117006601d203fc02f014a023c0ae80050a7e002403f8271134a038c09e8311071501fe01780a5011e35e4284835f001201c608e84570067102c1fa402f8a7e14f415483610216086436c853f043214f4154836102160024017822d01c60b8409e869f071500be29f853d05520d840858009048e02ac122802f006601d403885cd0926139c03f823082b703ac34d407f882604240ad853f0a7a0aa41b0810b06be28f40aa807f099e19fc025851a84330cc40f9410b8a72042c003408b8a92022c248824b1f05084e296864905fd082614081b30c4239e477d86971b6a1ee2103c81703660a6c1cd41bd8bb61c9c0de8a530f061a5204dc09b0d5a144207cc5ed017e11143c38803071a183c07c84e083fb3914104864883e702ec15341e983e607a42a4801c83e707cc1058b970ed2012c5c141f7904a00720f9c1e90d5a141a091c57f046a048c14541e984ce14320dcc43300061e6a06cc17701b102062f5805b010207fa0c9c0430ca632820b3c2c70596064a07ec32702623a2420040ed83722e22074c349016e0a4c07e80ed02ce03a20edc3c1087a17020eac7a702323cda012c007004a00720e8c5e903a2166421741d18bd210bc731859b0739070e22784730f36080c3ec40b98172118a012c0bf004906de2ac8cb6836b0b542d641a186a209342b3419586aa091c109418f88760c020b0c5a5195505060958cbb0aba336201ccafd00722dea095c5590b9d03de1b9843f080503ae0a0856101d60a8c07b81950256133c254806f0202156c1af800b032e350c7088df503ca095455f8381034a10dc4bf412b832a156c133800b032e05840d285cf1a9204ac18280f5180905860378197036a063a07bc2a302821584075813701ee065209bc0bf0c4503de0db86230bc2156c13380f703ca010c02381a1099e394437e8b9d0e5a058207bc5ef0ab60d7c07b81370a8106de31180470ab606d462881370d8906d60f2855b04ce35242628d4c834301341af858f0d8a35c455f418f809a0d7c0c780590b9d06562ad870a831f07a455e41618a8a0d8c02c826d086610fc221844704b619341b440eb81d61584023866681d703ac31240f186a609cc078883102c20be2075c16d007a03aa0c6c57b0d89))) (q (q (ReplayFast.packedGroup 6 0x40b6401b800e31c2006c47d154d00164128006800300142b0800d056e00040248728801b001400d82fb00b9001605b800100ea20da000c075000a000405f8ccb00ea001400080bf036d001609b8001800201d4002800d00e1005e2ac8049185900361cc866a8003003400085e100ba006c0f580490c79003605d802d000b00042f081f900b90006000806f001a04a40378001001a002c02e80bb017e006c00284390c06179c23f8ebb004e00b406b82770f6a012435f8d190cea347a006c00100de01d4351806f00ea02ec612805d003601e2000c017001a02fc00d8001011a01d402e801b006a015c65f807988fe041a02bc0751c9500d603a805d003601242ae80710076160c23f80b51611003600b8049006a002c00b807500ba02fc002805704ce1a742f38677019e069403c803b15962cc43b9800c80f3128435485610ab63aec6a140658a2601e201ac05d0b060254267401780ca00d405d80ab0e72186c00b8a9f01aa158433140ab80ba02ec00d847f0059019605d8c6d0ab2314a01ac0bb0bf602ac22e80bf0036000406a83911c9e04cc110848f006a068c2af806501c102ae05d860d08ba02ec21c83891ca60a243a080170dae033413b802d00ba02ec61380fd1835017605f800100ba00cc0558ca5015600cc3c040ab817600cc02381f080eb02fc310800680bb0ad4003405380b20292015c02b00ba32f2015c02b19560e6421b8107184e000c6608dd30e82014c638817901f1014e3928f3307021d6c21b827700a617dc0d187e680bb1c7c03a8c2700ba041a03ac6f1193e012c2548cb480ab309c0018cc0805701d40158cb70df201c402a8c27023e03e2015c02b00be01c403c80f880eb0d7403a4061808a01c202ec4a90149015620f86f9020d00e603080391956028465c8055197500e602f8073006200e40384055817e002455380f501a217b4081805d00e200e40258049076232f464f8c2703c6114417881a708da330413f827b00aa1e747b58cbf0d32075c3cc887f135a0762050c0a1196a32ec02c8170814332ec2ab8cbf0b5e03e201cc5ef007203e2035c523014900e6172803880c32f84291871e807317b405f8031009201146138b7b08a20bc40d38061001209d44d2828717c22a9c1428347027a1e740938039029232ac21d80da80bb0174638806b025a327a035c05d18e2011c0218c2716f612dc06f806b014217b418982bb00460b42050ccbb027605c202ec0ab193e011c0218c2716f602f425b814301be01ac0578009014233046558be10a762a9c65c8cbb01ea10bc218810303ca120c2628cbd088604ec12d8cbf0d4a01741d3869905b6217a055c583015e309c02080ab16f614dc00d83bd041632ec3618073090212b425383590aae32fc07b82b906e502be05e84b71226050c06f80a1044e0ebc6608cab197200c421d8ef310d902ae0248cb5008e0c3464f409f95fa020601f8070807302f42f2868b15fa00e401f8159196901d665d81cf0255019e025871a800717ac3fe800280b710d47798e848007150c2bc81170f06376c15e850b04be17ac17a805b013e0c54334833500ea0204188813904a20a140b58067000502062df85b9082a3d0a03acddb0af20bd42f58783057a016c18a8669066a097417a80c70f06376c15e82010af2045c02d80070a16097c2f580bb04ce06e403a822f0a56113c0048d8b01a61f2c08887d280eb099c15e857906a20a1434085b30d5619a41e6824b04ae3a5c500809301d1016e057800b0a16097c02d87f70235016e2bc80bb1c661e0c6ed82bd0bd6016c6d881ff035a046202dc05b0f12002c2f580aa80b715e408b8789089e02ec71987831bb60af4285825f0bd60bd46be805b010219640718075048e0466389819080eb002c28681b9046e01d44b2895d1302073433f40af817638cc3c18ddb057a003c08c80af00b6085a057c0af0f1202ec719800b0bd6376c1278db1015702ac6d64119801e02ec71987831bb60af40118216813f15e43c18ddb057a17ac17a80bb13f619bc11e86850d0e0a142a7809f028e003c10b409f85ea027a08bc5eb05ea02ec30584b903a219ba087c00b050903ee1068cc10a1603e60258c9e8197004c18d85e51c86155405f827d078a038c10b8441037e064412881ed0f6e04240da85ad095e1612056c05f0956048a03ecf7f0ae101ee3c5847480bf017c03e80a480bf02fc11f84450f520acc03d864b0a5e007430485890112017c261407d817e08fc0b9855101f618fc07c405f826a191402f407b8bbe154422280cb00fa043c05680bf100610b40f3823f09f2045c26184750d1e1214243807b06e2183c2cf8e42822f08ac00e40ad817e02b433283bf021e01f42ef8551088a200c216823f074212b41d1801d06e20d0423d410f80fa0984056405f8aa2111402f80ac80fb01f4065810b8e123302065c07d0216032c02281e88217032c08581f700e1042e22281b1040a0d6a065c0cb00223a1a065c4450bbe15441418001100610b41ed80cb071a1382065c5510506000440184ab088a3a6c01683db07c60dc41e981810126032c083c04900e1032e11183b480fb099c2b084451c9e067c2a884450c7604fc06280cb000201f2082c0b7068903962ac8cca81a7327c64e8aa517be172465140a5899e0502015c2fd0055023e083830e8107) (ReplayFast.packedGroup 6 0xd8c2f7859b0b320c741f882b1073a137c2718433000201743568241004219d42fc887d0182239a010c0451952002c0c18020803f011401e8151007e014401e803b06c6011403f8427003e12d425b844705b9007e022804f0972157400f8cfc80ff014401e803b009a01fc022873680ff000402285591876050c0d4814f0aba3424393825900f1014601e805100fe00f405e800106c2151404f80f70cba384204fc045033901fe01e804500a218ec0ce40518076011461e87a9008a12dc01f8cfa800301fc02886ad0142000404f862e80ff01fc075800100b3012c0384001821a0004356807f01d6028402c80708143012c03f400180fe028405280010096028a050c0510ab215742f683611686150c2a0857b007e028a000c18d0472000203ec04500fa329203fc067008a01fc652809f8ab2014203fc051008a1ab40ce407d8d5a3422028c05100cf03ac03e405181421ab405b8051031a028a028c0b70142019c35680510002043433940018012000401386ad0bda168c022809f01fa0aec148829b094e080403f85a30fda037410a4001803a17b42d180450542000407e405180ce0284356810304720264411809e80031ab42f685a3008a0454150805101e202e4082827f048600043cc82f8816f028435680ab8096026e02281aa80cf028402280670135027e2d182cc813b132c78883f08137026c0c686ad0145026e02280d8807300e4021809a812b011c613408d850a0442043c0271609020e00782b481030044043407f8a860f1a03ec0450cc101a6105810a80a3132c234805080af132c0b24045800601a400185610ab601140048049807e2c82022c0030bda0d840cb8ebb0ac2156c0528523180a13ac032800b07f22afc0d286cb01ea011402f80571a92117c13b885910ce07241a8810e808b000c2f68361032e3aec1cc85610ab602946a1800b07f2011404d8625009200fc1d8802d1642178c2368d48808b01140018069804a18f2030c63d000501063128002804b000c0cb80530006002c010806106ea010403e807f004a020469e8481010600ec590806500d1020e26780028103000c1ba8d4d09421aa46a483b9099d01fe38c800280fb0184001802500f901060308025173a0184001804100fb314441984ce80d30b7c174807e80cb0a5432180d680c3158400140258ab6000a00bc09d065e1a8475b40038006009400b405b817e119c27a40358a4214b407c40038006005c1938e890262038c11282e9067a06240ec402f88321762012c2b50005005e0128002802300442a481b309221d641098e808023152403e8f7f0eb20bfa001c035005e0044001805b00e2005c190850b0afa042c0b08651091500d602d8035020e00b201ac061005e0064032810b0bc2004402d807105e211442ce803504fe03840eb808d0f1d018602d80610a19019602d80710a16074a017c02f002300440328cca805f00bc00b40658ab2000a00bc00300b6005c038402f810200bc0418002805f00bc001802700ca05e40fa8ee30216156402d8071195e194466940658ea6000a017c05b00e2074c28580030ab2016c0388031021600bc034803f00c901a621a8ec30a2900be034805b00e2042c24e8031005e025424d83b315520024581409580b601c40e980030aba0bc40b080950776031c5564095906a000a017c10b0062016c038849d005e15f40b0835d016d00be2be800300b601c41d98559009200bc016406980b601c401880030ab2012401f802d013e10d432785c900d215f4017cb05155600bc1ea8094813f016c038810b000600fc2ac806580b601c424e803100062c142d280650d52334a046c27503c2061437e8d7f1ba602942198e4f04d1006600980188103016c040407b8762012407d8c268007016c038807b002232dc02d8071004e32ac0838c2701f60ec465c802b00061274085401180b601c400880450a19004600880390022016c04f407b807e2bf2034c3b1033600245544011814a156400885a50bda0d8475d8cd30bda016c0388049185a114413a8069021600fc58280450a1a11b40c780308023016c2f680a50b3a01bc2a3855900e200fc5828011079e04243f081d280b7023402d820b021602ac2c1835f014a033c6c58547043e38442408161092e0fe401882d3022e156403d8cb8822f334c03dc5c50b2e21b2000c00100f5044600081ca82070004103410180021a5a07ec0010d7903c600080f081f3000440240f7800209b2044c001011103a600085c280a3000402840e5800217d206fc0010201036e000842281af00042dd40d380020ed2068c0010a5d033e0008410819b000419140bf800216b200cc001003102f6000878c817700046fb40af8002367202dc05b011a32dc02d808d01c902ae2a1805b011a02bc665835f0b0602aa05bc54d012902d600085df087e184c243842c815f150c18640ab8aae362c667408d81fa009202dc08d00b501f60d7807c811b107c07e800680b70004179810b01560bc4169808d0b060d7c46f803100b619d404a854309a9016e21a88c7092e12841d58595184e0ebc327805b0b522f0a055c001051e179c052408d82c2151c04640959b160292046c47f0149022e0d9808a80f3176c29940758a6a05f2037c547075901760c584ba802300441e5405780be101a01ac001134100260008008804f)) (q (ReplayFast.packedGroup 6 0x5c005800700e2002408580010016001c0018c9f04be0252004c001002e002c00380710012014c65c40098002002c0038017001e32ac00480710002002c0038003193e006c0f28587196e0d7c21b84c5008e00c461388df014a037c0de825504ea1492007c0010016001c00b80128017008400880e700020044005800f010601c465b8cab003201ec65c40198056127424f8054801f00440058019001e01c200cc04b0041003e00780990032007a008c00b000600740118011193d008e00e8011003a002c080804c803b0004011800b0039008e0058027004a00a42a4802d197e179c011831300ca038c0df80b100160052016c54900063a2406881b319e63a3c14d80b1098d00a630b8003005210cc0168e89086e39640d9854902ea360c3d5806d01160842016c00b087200c2014c66d001200a4016861700ed00b622e8e910e861b843b286570d990096012835f000630dc05d817680530a847474027804a002c2bf825f0bd61ddc6134025808e00860058003193e034416c401f81a2020200eccb701a21c3a00dc0010035005e075800d80061982004c00d0006002401980158006013464f400d8002005a001c0250006156c0308049004e00040068003099e01040128061002a030c0e940158006156c2c0857d1a8619446a6400d8c46000a002c0050ac2000c2ac8ca5001a00142ac8561007a021a006c001000a15842ac8ccb000a15842ac8caf003a003400285610ab215741c2843706ce1cac3a387630842115400a8043008e336428686ef185900560028561002a0a9407785e704ea18cc31b863f0bee00c200ec0050ac215645f38001000a15842ac8ccb000a1584006837d02c100160008007103a00040028007068615642ae803d01762d0a002c0010ac2000c2ac8cff000a00042ae85590ac2000c00680070366338c684837d02422fca002c001000900362b080030ab20074652801d0ac2003400e85590ac200f40048b04803b00042ac855d000e0b5c40e8ace802f0b5c0034015800619fa009c0db00e1004608182088003004412185170ff600e42b0803900020114038855900963292000c0390ac20044000801f19a6004c01880690c9619d405280e50072007c00882430bda01a432580170002334c0098031014a196c22a86310c82016c0228ca505a61de43bd87330f2a00f42e28b05092e01cc1328caf074e0f741bf838500122aaa009c0110486082c03c80a48023019c01c8011008a1c1401c80110042004c004801c802700e4008847d007200b40108013010a004400080290ab2029466980150416042c02381f104c600c4021813b0a1900b6010803900221692014c0390ac200e400880450e0a004402c40218bda00e4009801100be00a42b0802080530d1c1a4829d053e0232010c0110a8e008408580ad00e203cc0e940218022151c00080450c96008401480c50b0a00b401c855903e2011c01f402d877e00040378547018a0a543f0809b011e12dc08481690c5203a41c68568805300440524021802201aa009c0110a920084009812502f600a406580a48053004401440218a920044010800f02f609f41688029853e0292010c0110016005400fc559007100762ac8015807200046698caf003e2c12008c001008a208c356829b0522004400e860901c6008410a80cd013a00a402f8545029a00dc0b780b50b0a02bc12d80150122025c0538199072e01d2014c6ad004217b414d82910022007430480e314a600e404281fd009e00bc01481a3037615742ac8051015100a600e86090d5a208c2f6807f003a18243568823005200d401d802c806b14d42f680010d8600d403182d480430a6c14886ad0022007430480e30072011413f804f00420672027c6ad052207f4008801d0c120a6c41185ed0002151c06a809280431ab4148829b0022007430480e304fe07f401c8085005e00840544029801200a2010c001104617b435680350bb20aec01c8057009e15dc004839500520b540104057834606ec2ae855900a303244168ace805f1ab414881fd002200743048823000200bc0dd805c80730144409803880a300e43568051007200041488011003a182402b8009037600dc0fe802f007a00a2031c5d9090a15da01bc1bb01aa002414d82910c12038c4118001008a15140a6862d02de034c01b80b50b0a1d74084405780720a6c1488011003a182407188230002011403e805f0a8a0534044862d02de034c02b80b50b0a02bc12d80150122029c03182d5074d01f601c829100220074304829b104617b400081fd00fa151c049ce43004e00bc14c8093016617cc04dc001008a1bb407985848127151c000838d0ade397c20e809280ff00d4027c0010bb2013c2bb407d80720a44008801d0c12208c02e853500fa1b1405580a280fb014402385d680bb07f42f68001005e0a6402e8035069901762428397081a106c049402f892200bc2ba40118002152416b81b3041212440fe801105fe01b420c804e80a300e4356809a809f12141cb4039808a1c040758039009b00f457e403981d600e201fc61700f9008600f80010096044a00fc03d003e008425b8561007e011407f86ad00e1008601d80450041007e01d8045003e00862ae8c3f0d5a134a00fc7a90aba01340228361003e0b3c23580ec803f0edc21983690e561d8c39786c1003e) (ReplayFast.packedGroup 1 0xa00040058017000e005400180eb001a000e000800b000e000c64f804b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25112 : (runProg 6 (evenMask 217) (s25112,get4 s25112 0) p25112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h10 h50 h51 h57 h67 h74 h89 h99 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s25112 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1137,Z6254,Z1137,Z1137⟩,⟨(R u48 Z2039 48),(R Z7362 u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2984⟩,⟨⟨Z309,Z5036,Z309,Z309⟩,⟨(R u89 Z1342 89),(R Z6698 u119 119),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2261 48),(R Z7527 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3189⟩,⟨⟨(R Z612 u74 74),Z5224,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1523 32),Z6964,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2432 112),Z7671,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3510⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5725,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1818,Z7108,Z1818,Z1818⟩,(R u113 Z2725 113),Z3849⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4857,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1177,(R Z6334 u119 119),Z1177,Z1177⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7407 u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3028⟩,⟨⟨Z378,Z5069,Z378,Z378⟩,⟨(R u89 Z1400 89),Z6798,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2314,Z7570,Z2314,Z2314⟩,Z3236⟩,⟨⟨Z651,Z5263,Z651,Z651⟩,⟨(R u32 Z1576 32),(R (R Z7005 u99 99) u119 119),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2474 112),(R Z7750 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3619⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5954,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1905,(R Z7143 u99 99),Z1905,Z1905⟩,Z2769,Z3879⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4904,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u32 Z1219 32),Z6422,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2167,(R Z7444 u99 99),Z2167,Z2167⟩,(R u116 Z3086 116)⟩,⟨⟨(R u10 Z471 10),Z5116,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u96 Z1445 96),(R Z6853 u99 99),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2344,(R Z7604 u99 99),Z2344,Z2344⟩,Z3328⟩,⟨⟨(R Z718 u74 74),Z5308,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1629 32),(R Z7031 u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z7781 u99 99),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3697⟩,⟨⟨Z1029,Z6038,Z1029,Z1029⟩,⟨Z1956,Z7293,Z1956,Z1956⟩,Z2786,Z4240⟩⟩,⟨⟨⟨Z284,Z4969,Z284,Z284⟩,⟨(R u89 Z1290 89),Z6558,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2218,Z7469,Z2218,Z2218⟩,Z3146⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5152,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1498 89),Z6925,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2386 112),Z7645,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3424⟩,⟨⟨Z767,Z5501,Z767,Z767⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7075,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7814 u119 119),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3764⟩,⟨⟨Z1095,Z6106,Z1095,Z1095⟩,⟨Z1988,(R Z7323 u99 99),Z1988,Z1988⟩,(R u113 (R u89 Z2928 89) 113),Z4751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4805,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1141,(R Z6278 u119 119),Z1141,Z1141⟩,⟨(R u48 Z2050 48),(R Z7368 u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2990⟩,⟨⟨Z334,Z5057,Z334,Z334⟩,⟨Z1380,(R Z6727 u119 119),Z1380,Z1380⟩,⟨(R u112 Z2275 112),(R Z7534 u99 99),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3201⟩,⟨⟨Z618,Z5234,Z618,Z618⟩,⟨(R u96 Z1546 96),Z6969,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2436 112),(R Z7683 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3534⟩,⟨⟨Z921,Z5745,Z921,Z921⟩,⟨Z1827,Z7116,Z1827,Z1827⟩,Z2748,Z3861⟩⟩,⟨⟨⟨Z180,Z4862,Z180,Z180⟩,⟨Z1188,Z6350,Z1188,Z1188⟩,⟨Z2130,Z7415,Z2130,Z2130⟩,Z3035⟩,⟨⟨Z386,Z5077,Z386,Z386⟩,⟨Z1404,Z6813,Z1404,Z1404⟩,⟨Z2327,Z7577,Z2327,Z2327⟩,Z3260⟩,⟨⟨(R Z666 u69 69),Z5267,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1599 96),Z7011,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2478 112),(R Z7763 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3635⟩,⟨⟨(R Z1014 u52 52),Z5974,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1920 u69 69),Z7150,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2774,Z3886⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4916,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u96 Z1235 96),Z6454,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2179,Z7450,Z2179,Z2179⟩,Z3101⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z5133,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u96 Z1452 96),Z6860,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2349 48),Z7611,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3339⟩,⟨⟨Z724,Z5363,Z724,Z724⟩,⟨(R u96 Z1644 96),Z7053,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R (R Z7791 u99 99) u119 119),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3704⟩,⟨⟨Z1036,Z6050,Z1036,Z1036⟩,⟨Z1962,(R Z7298 u99 99),Z1962,Z1962⟩,Z2807,Z4392⟩⟩,⟨⟨⟨Z290,Z4992,Z290,Z290⟩,⟨(R u89 Z1299 89),(R (R Z6588 u99 99) u119 119),(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨Z2228,(R Z7479 u119 119),Z2228,Z2228⟩,Z3153⟩,⟨⟨(R Z559 u67 67),Z5173,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u89 Z1503 89),Z6934,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2401,(R Z7652 u99 99),Z2401,Z2401⟩,Z3454⟩,⟨⟨Z775,Z5591,Z775,Z775⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7085,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u116 Z2672 116),(R Z7849 u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3817⟩,⟨⟨Z1114,Z6122,Z1114,Z1114⟩,⟨Z1993,Z7329,Z1993,Z1993⟩,(R u113 Z2936 113),Z4757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4817,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1145,Z6298,Z1145,Z1145⟩,⟨(R u112 Z2065 112),Z7374,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2994⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5061,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u89 Z1388 89),Z6779,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2285 112),Z7539,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3206⟩,⟨⟨(R u5 Z627 5),Z5242,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u96 Z1556 96),Z6980,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2458 48),(R (R Z7737 u99 99) u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3589⟩,⟨⟨(R Z932 u81 81),Z5838,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u116 Z1860 116),Z7130,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R Z2755 u50 50) u53 53),Z3866⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4868,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1197 u119 119),Z6370,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z2135,Z7421,Z2135,Z2135⟩,(R Z3047 u115 115)⟩,⟨⟨Z404,Z5095,Z404,Z404⟩,⟨(R u32 Z1419 32),Z6821,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2334,Z7594,Z2334,Z2334⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z671,Z5287,Z671,Z671⟩,⟨(R u96 Z1603 96),Z7015,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2485 112),(R Z7769 u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3642⟩,⟨⟨Z1018,(R Z5994 u99 99),Z1018,Z1018⟩,⟨Z1930,(R Z7163 u119 119),Z1930,Z1930⟩,Z2778,Z4104⟩⟩,⟨⟨⟨(R u5 Z251 5),Z4930,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R u96 Z1242 96),(R Z6478 u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2187 u74 74),(R (R Z7457 u99 99) u119 119),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3115⟩,⟨⟨Z512,Z5142,Z512,Z512⟩,⟨Z1463,Z6889,Z1463,Z1463⟩,⟨(R u48 Z2361 48),Z7617,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3395⟩,⟨⟨Z739,Z5436,Z739,Z739⟩,⟨(R u96 Z1649 96),(R Z7059 u99 99),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2556 113),(R Z7796 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3741⟩,⟨⟨Z1070,(R Z6066 u99 99),Z1070,Z1070⟩,⟨Z1969,(R Z7303 u119 119),Z1969,Z1969⟩,(R Z2865 u52 52),Z4496⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5012,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u89 (R Z1305 u81 81) 89),(R Z6598 u99 99),(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2238,(R Z7492 u99 99),Z2238,Z2238⟩,Z3157⟩,⟨⟨(R Z564 u67 67),Z5186,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u89 Z1509 89),Z6944,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u48 Z2405 48),(R Z7657 u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3464⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5632,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1759,Z7090,Z1759,Z1759⟩,(R u116 (R Z2676 u115 115) 116),Z3830⟩,⟨⟨Z1125,Z6138,Z1125,Z1125⟩,⟨Z2007,Z7335,Z2007,Z2007⟩,Z2959,Z4763⟩⟩⟩,⟨⟨⟨⟨Z158,Z4839,Z158,Z158⟩,⟨Z1161,Z6318,Z1161,Z1161⟩,⟨(R u112 Z2073 112),Z7401,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u51 Z3004 51)⟩,⟨⟨Z353,Z5065,Z353,Z353⟩,⟨Z1395,Z6786,Z1395,Z1395⟩,⟨Z2310,(R Z7557 u119 119),Z2310,Z2310⟩,Z3222⟩,⟨⟨Z634,Z5259,Z634,Z634⟩,⟨(R u96 Z1560 96),Z6999,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2467 48),Z7743,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3615⟩,⟨⟨Z967,Z5868,Z967,Z967⟩,⟨Z1871,(R Z7138 u99 99),Z1871,Z1871⟩,(R (R Z2759 u50 50) u53 53),Z3874⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4892,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1201,Z6410,Z1201,Z1201⟩,⟨(R u10 Z2146 10),Z7427,(R u10 Z2146 10),(R u10 Z2146 10)⟩,Z3075⟩,⟨⟨(R u65 Z447 65),Z5104,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1431 32),Z6845,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2340,(R Z7600 u99 99),Z2340,Z2340⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z680,Z5303,Z680,Z680⟩,⟨(R u96 Z1607 96),Z7020,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2509 113),(R Z7774 u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3677⟩,⟨⟨(R u116 Z1024 116),Z6018,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1948,(R Z7168 u119 119),Z1948,Z1948⟩,Z2782,Z4212⟩⟩,⟨⟨⟨Z261,Z4950,Z261,Z261⟩,⟨(R u89 Z1281 89),(R Z6534 u99 99),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2203,Z7461,Z2203,Z2203⟩,Z3132⟩,⟨⟨Z531,Z5146,Z531,Z531⟩,⟨Z1486,Z6899,Z1486,Z1486⟩,⟨(R u112 Z2376 112),(R Z7628 u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3413⟩,⟨⟨Z761,Z5476,Z761,Z761⟩,⟨(R u96 Z1655 96),Z7066,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u51 (R u49 Z2587 49) 51),Z7809,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3760⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z6086 u119 119),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1974,Z7312,Z1974,Z1974⟩,(R Z2890 u119 119),Z4652⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5019,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u89 Z1335 89),Z6642,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2242,(R Z7503 u99 99),Z2242,Z2242⟩,Z3176⟩,⟨⟨(R u10 Z569 10),Z5203,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1516,Z6959,Z1516,Z1516⟩,⟨(R u112 Z2428 112),(R Z7663 u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3489⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5687,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1763,Z7097,Z1763,Z1763⟩,(R u113 Z2712 113),Z3843⟩,⟨⟨Z1129,Z6162,Z1129,Z1129⟩,⟨(R (R Z2026 u99 99) u119 119),Z7354,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,(R (R Z2971 u50 50) u57 57),Z4773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1138,(R Z6258 u99 99),Z1138,Z1138⟩,⟨(R u48 Z2041 48),(R Z7363 u99 99),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2985⟩,⟨⟨Z310,Z5037,Z310,Z310⟩,⟨Z1351,Z6710,Z1351,Z1351⟩,⟨(R u112 Z2269 112),Z7528,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3190⟩,⟨⟨(R Z613 u74 74),Z5227,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1531 32),Z6966,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2433 112),(R Z7678 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3512⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5733,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1819,(R Z7109 u99 99),Z1819,Z1819⟩,(R u113 Z2726 113),Z3854⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4858,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1180,Z6338,Z1180,Z1180⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7411,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3029⟩,⟨⟨Z379,Z5070,Z379,Z379⟩,⟨(R u89 Z1401 89),(R Z6802 u119 119),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2315,Z7571,Z2315,Z2315⟩,Z3253⟩,⟨⟨Z654,Z5264,Z654,Z654⟩,⟨(R u32 Z1578 32),(R Z7006 u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2475 112),Z7753,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3620⟩,⟨⟨Z989,Z5958,Z989,Z989⟩,⟨Z1911,(R Z7144 u99 99),Z1911,Z1911⟩,Z2770,Z3880⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z4905,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u32 Z1221 32),(R Z6434 u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2168,Z7445,Z2168,Z2168⟩,(R u116 Z3087 116)⟩,⟨⟨(R u10 Z472 10),Z5122,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1446 96),(R Z6854 u99 99),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2345,Z7605,Z2345,Z2345⟩,Z3333⟩,⟨⟨(R Z719 u74 74),Z5309,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1633 32),(R Z7032 u119 119),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R (R Z7787 u99 99) u119 119),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3699⟩,⟨⟨(R u116 Z1030 116),Z6042,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1957,Z7294,Z1957,Z1957⟩,(R u51 Z2792 51),Z4296⟩⟩,⟨⟨⟨Z286,Z4977,Z286,Z286⟩,⟨(R u89 Z1292 89),(R Z6570 u99 99),(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2219,(R Z7470 u119 119),Z2219,Z2219⟩,Z3147⟩,⟨⟨Z541,Z5154,Z541,Z541⟩,⟨(R u89 Z1499 89),Z6927,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2387 112),(R Z7648 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3434⟩,⟨⟨Z771,Z5511,Z771,Z771⟩,⟨Z1712,(R Z7078 u119 119),Z1712,Z1712⟩,⟨(R u116 Z2668 116),Z7824,(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3813⟩,⟨⟨Z1101,Z6110,Z1101,Z1101⟩,⟨Z1989,Z7324,Z1989,Z1989⟩,(R u113 Z2930 113),Z4753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4808,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1142,Z6282,Z1142,Z1142⟩,⟨(R u112 Z2058 112),(R Z7369 u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2991⟩,⟨⟨Z336,Z5058,Z336,Z336⟩,⟨(R Z1381 u25 25),Z6738,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2279 112),(R (R Z7535 u99 99) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3202⟩,⟨⟨(R u5 Z620 5),Z5236,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1547 96),(R Z6973 u99 99),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2437 112),(R Z7684 u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3572⟩,⟨⟨Z922,Z5746,Z922,Z922⟩,⟨(R Z1844 u52 52),Z7117,(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z2749,Z3862⟩⟩,⟨⟨⟨Z181,Z4863,Z181,Z181⟩,⟨Z1191,Z6354,Z1191,Z1191⟩,⟨Z2131,Z7416,Z2131,Z2131⟩,Z3037⟩,⟨⟨Z391,Z5078,Z391,Z391⟩,⟨Z1406,(R Z6814 u119 119),Z1406,Z1406⟩,⟨Z2328,(R Z7588 u99 99),Z2328,Z2328⟩,(R Z3261 u119 119)⟩,⟨⟨(R Z668 u69 69),Z5272,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1600 96),(R Z7012 u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2480 112),(R Z7764 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3637⟩,⟨⟨(R Z1015 u52 52),Z5978,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1922 u69 69),(R Z7154 u119 119),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2775,Z4016⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z4921,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨(R u96 Z1236 96),(R Z6458 u99 99),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2184 u74 74),(R Z7453 u99 99),(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3105⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z5138,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u96 Z1456 96),Z6862,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2350 48),(R Z7614 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3352⟩,⟨⟨Z735,Z5368,Z735,Z735⟩,⟨(R u96 Z1645 96),Z7054,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2553 113),(R (R Z7792 u99 99) u119 119),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3706⟩,⟨⟨Z1042,Z6054,Z1042,Z1042⟩,⟨Z1963,Z7299,Z1963,Z1963⟩,Z2840,Z4396⟩⟩,⟨⟨⟨Z291,Z4996,Z291,Z291⟩,⟨(R u89 (R Z1301 u81 81) 89),(R Z6590 u99 99),(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2231,Z7480,Z2231,Z2231⟩,Z3154⟩,⟨⟨(R Z560 u67 67),Z5183,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u89 Z1504 89),(R Z6937 u99 99),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2402 48),(R Z7653 u99 99),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3455⟩,⟨⟨Z777,Z5601,Z777,Z777⟩,⟨Z1749,(R Z7086 u99 99),Z1749,Z1749⟩,⟨(R u116 Z2673 116),(R Z7851 u119 119),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3823⟩,⟨⟨Z1119,Z6130,Z1119,Z1119⟩,⟨Z1996,Z7330,Z1996,Z1996⟩,(R u113 (R u89 Z2937 89) 113),Z4758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4821,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1146,Z6302,Z1146,Z1146⟩,⟨(R u112 Z2067 112),Z7375,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2996⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5062,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u89 Z1389 89),Z6783,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2286 112),(R Z7542 u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3207⟩,⟨⟨Z628,Z5247,Z628,Z628⟩,⟨(R u96 Z1557 96),(R Z6992 u99 99),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2461 48),(R Z7738 u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3596⟩,⟨⟨(R Z933 u81 81),Z5841,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u116 Z1863 116),(R Z7133 u119 119),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R (R Z2756 u50 50) u53 53),Z3868⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4871,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1198 u119 119),Z6374,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z2136,Z7422,Z2136,Z2136⟩,(R Z3049 u115 115)⟩,⟨⟨Z405,Z5097,Z405,Z405⟩,⟨(R u32 Z1425 32),(R Z6825 u119 119),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2336,Z7595,Z2336,Z2336⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u10 Z676 10),Z5288,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1604 96),Z7017,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2487 112),(R Z7771 u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3644⟩,⟨⟨(R u116 Z1019 116),Z5998,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1931,Z7164,Z1931,Z1931⟩,Z2779,Z4124⟩⟩,⟨⟨⟨(R u5 Z255 5),Z4932,(R u5 Z255 5),(R u5 Z255 5)⟩,⟨(R u96 Z1244 96),Z6482,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2188 u74 74),(R Z7458 u99 99),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3121⟩,⟨⟨Z518,Z5143,Z518,Z518⟩,⟨Z1466,(R Z6892 u99 99),Z1466,Z1466⟩,⟨(R u48 Z2363 48),(R Z7623 u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3397⟩,⟨⟨Z740,Z5455,Z740,Z740⟩,⟨(R u96 Z1650 96),Z7060,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2557 113),(R Z7799 u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3756⟩,⟨⟨Z1072,Z6070,Z1072,Z1072⟩,⟨Z1970,Z7304,Z1970,Z1970⟩,(R Z2866 u52 52),Z4528⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5014,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u89 (R Z1306 u81 81) 89),Z6602,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R Z2239 u99 99),Z7496,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3158⟩,⟨⟨Z565,Z5192,Z565,Z565⟩,⟨(R u89 Z1510 89),(R Z6950 u99 99),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2407 48),(R Z7658 u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3465⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5634,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1760,(R Z7091 u119 119),Z1760,Z1760⟩,(R u116 (R Z2677 u115 115) 116),Z3831⟩,⟨⟨Z1126,Z6142,Z1126,Z1126⟩,⟨Z2018,(R Z7339 u119 119),Z2018,Z2018⟩,(R (R Z2967 u50 50) u57 57),Z4766⟩⟩⟩,⟨⟨⟨⟨Z159,Z4849,Z159,Z159⟩,⟨Z1164,Z6322,Z1164,Z1164⟩,⟨(R u112 Z2074 112),(R Z7402 u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u51 Z3007 51)⟩,⟨⟨Z354,Z5066,Z354,Z354⟩,⟨(R u89 Z1397 89),Z6788,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2311,(R Z7562 u119 119),Z2311,Z2311⟩,Z3228⟩,⟨⟨(R u5 Z638 5),Z5260,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u32 Z1573 32),(R Z7001 u99 99),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2471 48),(R Z7744 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3616⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5871,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u5 Z1875 5),(R Z7140 u99 99),(R u5 Z1875 5),(R u5 Z1875 5)⟩,Z2763,Z3875⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4896,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u32 Z1212 32),(R Z6414 u99 99),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u10 Z2156 10),(R Z7430 u119 119),(R u10 Z2156 10),(R u10 Z2156 10)⟩,(R Z3077 u52 52)⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5105,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u32 Z1432 32),(R Z6848 u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2341,(R (R Z7601 u99 99) u119 119),Z2341,Z2341⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z695,Z5304,Z695,Z695⟩,⟨(R u96 Z1608 96),(R Z7027 u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2515 113),(R Z7775 u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3679⟩,⟨⟨(R u116 Z1025 116),Z6022,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1951,(R Z7169 u119 119),Z1951,Z1951⟩,Z2783,Z4220⟩⟩,⟨⟨⟨Z262,Z4956,Z262,Z262⟩,⟨(R u89 Z1283 89),Z6538,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2204,Z7463,Z2204,Z2204⟩,Z3133⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5147,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1488 u25 25),Z6922,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2377 112),(R Z7629 u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3417⟩,⟨⟨Z763,Z5479,Z763,Z763⟩,⟨(R u96 Z1658 96),Z7067,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7810,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3761⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z6090,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1976,(R Z7316 u119 119),Z1976,Z1976⟩,(R u113 Z2921 113),Z4656⟩⟩,⟨⟨⟨Z300,Z5020,Z300,Z300⟩,⟨(R u89 Z1337 89),Z6650,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2249 48),(R Z7508 u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3181⟩,⟨⟨Z590,Z5211,Z590,Z590⟩,⟨(R u32 Z1520 32),Z6961,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2429 112),Z7664,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3493⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5712,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u51 Z1771 51),(R Z7098 u99 99),(R u51 Z1771 51),(R u51 Z1771 51)⟩,(R u113 Z2713 113),Z3845⟩,⟨⟨Z1131,Z6166,Z1131,Z1131⟩,⟨(R Z2027 u119 119),Z7355,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2978,Z4774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4802,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1139,Z6266,Z1139,Z1139⟩,⟨(R u48 Z2045 48),(R (R Z7366 u99 99) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2988⟩,⟨⟨(R u5 Z315 5),Z5042,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R Z1359 u74 74),(R Z6722 u99 99),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2273 112),(R Z7531 u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3192⟩,⟨⟨(R Z614 u74 74),Z5230,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1533 32),(R Z6967 u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2434 112),Z7679,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3521⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5743,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1822,Z7110,Z1822,Z1822⟩,(R Z2731 u119 119),Z3859⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4859,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1185,Z6342,Z1185,Z1185⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7413,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3031⟩,⟨⟨Z380,Z5071,Z380,Z380⟩,⟨(R u89 Z1402 89),Z6806,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2319,(R Z7574 u119 119),Z2319,Z2319⟩,(R Z3258 u119 119)⟩,⟨⟨Z660,Z5265,Z660,Z660⟩,⟨(R u32 Z1580 32),(R Z7007 u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2476 112),(R Z7759 u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3632⟩,⟨⟨Z992,Z5966,Z992,Z992⟩,⟨Z1918,(R Z7148 u119 119),Z1918,Z1918⟩,Z2771,Z3881⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4910,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u96 Z1229 96),(R Z6436 u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2170,Z7446,Z2170,Z2170⟩,(R u116 Z3092 116)⟩,⟨⟨(R u10 Z475 10),Z5127,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1450 96),Z6856,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2346,(R Z7608 u119 119),Z2346,Z2346⟩,Z3335⟩,⟨⟨(R Z720 u74 74),Z5312,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1642 32),(R Z7033 u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7788 u99 99),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3701⟩,⟨⟨(R u116 Z1031 116),Z6046,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1959,Z7295,Z1959,Z1959⟩,Z2795,Z4344⟩⟩,⟨⟨⟨Z288,Z4981,Z288,Z288⟩,⟨(R u89 Z1293 89),(R Z6574 u99 99),(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2225,Z7471,Z2225,Z2225⟩,Z3151⟩,⟨⟨Z544,Z5160,Z544,Z544⟩,⟨Z1500,(R Z6928 u119 119),Z1500,Z1500⟩,⟨(R u112 Z2388 112),Z7649,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3451⟩,⟨⟨Z773,Z5559,Z773,Z773⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7079,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u116 Z2669 116),(R Z7828 u119 119),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3814⟩,⟨⟨Z1102,Z6114,Z1102,Z1102⟩,⟨Z1990,Z7325,Z1990,Z1990⟩,(R u113 Z2933 113),Z4754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4811,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1143,Z6290,Z1143,Z1143⟩,⟨(R u112 Z2061 112),Z7370,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2992⟩,⟨⟨Z346,Z5059,Z346,Z346⟩,⟨(R Z1382 u25 25),Z6764,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u112 Z2280 112),(R Z7536 u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3203⟩,⟨⟨Z621,Z5237,Z621,Z621⟩,⟨(R u96 Z1548 96),Z6975,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2456 48),(R Z7733 u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3575⟩,⟨⟨Z923,Z5748,Z923,Z923⟩,⟨(R u116 Z1856 116),(R Z7128 u99 99),(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2750,Z3863⟩⟩,⟨⟨⟨Z186,Z4865,Z186,Z186⟩,⟨Z1195,Z6362,Z1195,Z1195⟩,⟨Z2133,(R Z7419 u119 119),Z2133,Z2133⟩,Z3044⟩,⟨⟨Z400,Z5083,Z400,Z400⟩,⟨Z1411,Z6816,Z1411,Z1411⟩,⟨Z2332,Z7590,Z2332,Z2332⟩,(R Z3262 u119 119)⟩,⟨⟨(R Z669 u69 69),Z5277,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1601 96),Z7013,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2481 112),(R Z7765 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3639⟩,⟨⟨Z1016,Z5982,Z1016,Z1016⟩,⟨(R Z1923 u69 69),Z7155,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2776,Z4032⟩⟩,⟨⟨⟨Z247,Z4926,Z247,Z247⟩,⟨(R u96 Z1238 96),Z6462,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2185 u74 74),(R Z7454 u99 99),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3108⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z5139,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u96 Z1457 96),Z6875,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2351 48),Z7615,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3392⟩,⟨⟨Z736,Z5375,Z736,Z736⟩,⟨(R u96 Z1646 96),Z7056,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2554 113),(R (R Z7793 u99 99) u119 119),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3733⟩,⟨⟨Z1044,Z6062,Z1044,Z1044⟩,⟨Z1966,Z7300,Z1966,Z1966⟩,Z2843,Z4452⟩⟩,⟨⟨⟨Z292,Z5002,Z292,Z292⟩,⟨(R u89 (R Z1302 u81 81) 89),(R Z6594 u99 99),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R Z2236 u99 99),(R Z7483 u119 119),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3155⟩,⟨⟨(R Z562 u67 67),Z5184,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u89 Z1505 89),Z6939,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2403 48),(R Z7655 u99 99),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3460⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5603,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1750,Z7087,Z1750,Z1750⟩,(R u116 Z2674 116),Z3827⟩,⟨⟨Z1122,Z6132,Z1122,Z1122⟩,⟨Z1997,Z7333,Z1997,Z1997⟩,(R u113 (R u89 Z2939 89) 113),Z4759⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4828,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1147,Z6310,Z1147,Z1147⟩,⟨(R u112 Z2070 112),Z7389,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2997⟩,⟨⟨(R Z351 u67 67),Z5063,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u89 Z1390 89),(R Z6784 u99 99),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2287 112),Z7543,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3208⟩,⟨⟨(R u5 Z632 5),Z5253,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1558 96),Z6996,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2463 48),(R Z7739 u99 99),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3613⟩,⟨⟨(R Z934 u81 81),Z5842,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u116 Z1864 116),Z7134,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R (R Z2757 u50 50) u53 53),Z3869⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4874,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1199 u119 119),Z6402,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2144,Z7424,Z2144,Z2144⟩,(R Z3051 u115 115)⟩,⟨⟨(R u65 Z443 65),Z5100,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1426 32),(R Z6839 u99 99),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2338,(R Z7597 u99 99),Z2338,Z2338⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u10 Z677 10),Z5293,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u96 Z1605 96),(R Z7018 u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2507 113),(R (R Z7772 u99 99) u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3654⟩,⟨⟨Z1021,Z6002,Z1021,Z1021⟩,⟨Z1934,Z7165,Z1934,Z1934⟩,Z2780,Z4148⟩⟩,⟨⟨⟨(R u5 Z256 5),Z4940,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R u96 Z1245 96),Z6486,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2189,(R Z7459 u99 99),Z2189,Z2189⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z519,Z5144,Z519,Z519⟩,⟨Z1480,Z6894,Z1480,Z1480⟩,⟨(R u48 Z2364 48),Z7624,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3399⟩,⟨⟨Z745,Z5459,Z745,Z745⟩,⟨(R u96 Z1652 96),Z7063,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2558 113),Z7800,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3758⟩,⟨⟨Z1077,Z6074,Z1077,Z1077⟩,⟨Z1971,Z7306,Z1971,Z1971⟩,(R u116 Z2879 116),Z4536⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5015,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1307,Z6618,Z1307,Z1307⟩,⟨(R Z2240 u99 99),(R Z7497 u119 119),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3163⟩,⟨⟨(R u10 Z567 10),Z5197,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u89 Z1511 89),Z6951,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2410 48),(R Z7659 u99 99),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3467⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5636,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1761,Z7092,Z1761,Z1761⟩,(R u116 (R Z2678 u115 115) 116),Z3832⟩,⟨⟨Z1127,Z6150,Z1127,Z1127⟩,⟨(R (R Z2024 u99 99) u119 119),Z7340,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,(R (R Z2968 u50 50) u57 57),Z4767⟩⟩⟩,⟨⟨⟨⟨Z160,Z4850,Z160,Z160⟩,⟨Z1167,Z6324,Z1167,Z1167⟩,⟨(R u112 Z2076 112),Z7403,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u51 Z3017 51)⟩,⟨⟨Z374,Z5067,Z374,Z374⟩,⟨(R u89 Z1398 89),(R Z6789 u119 119),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2312,Z7568,Z2312,Z2312⟩,Z3234⟩,⟨⟨Z647,Z5261,Z647,Z647⟩,⟨(R u32 Z1574 32),(R Z7002 u99 99),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2472 112),Z7745,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3617⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5879,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1899,(R (R Z7141 u99 99) u119 119),Z1899,Z1899⟩,Z2764,Z3877⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z4897,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨(R u32 Z1215 32),(R Z6416 u99 99),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2164,Z7431,Z2164,Z2164⟩,(R Z3078 u52 52)⟩,⟨⟨(R u65 Z450 65),Z5106,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1440 96),(R Z6851 u99 99),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2342,(R Z7602 u99 99),Z2342,Z2342⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z705,Z5305,Z705,Z705⟩,⟨(R u32 Z1627 32),Z7028,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2516 113),(R (R Z7778 u99 99) u119 119),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3683⟩,⟨⟨Z1027,Z6026,Z1027,Z1027⟩,⟨Z1954,Z7170,Z1954,Z1954⟩,Z2784,Z4232⟩⟩,⟨⟨⟨Z263,Z4960,Z263,Z263⟩,⟨(R u89 Z1284 89),Z6542,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2205,(R Z7464 u119 119),Z2205,Z2205⟩,Z3139⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5148,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1489 u25 25),(R Z6923 u99 99),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2378 112),(R Z7643 u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3418⟩,⟨⟨Z764,Z5481,Z764,Z764⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7072,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7812 u119 119),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3762⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z6094,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1977,Z7319,Z1977,Z1977⟩,(R u113 Z2924 113),Z4676⟩⟩,⟨⟨⟨(R u5 Z302 5),Z5027,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u89 Z1338 89),Z6686,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2255 48),(R Z7522 u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3182⟩,⟨⟨Z599,Z5217,Z599,Z599⟩,⟨(R u32 Z1521 32),(R Z6962 u99 99),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2430 112),Z7665,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3495⟩,⟨⟨Z883,Z5720,Z883,Z883⟩,⟨(R u51 Z1773 51),Z7099,(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u113 Z2714 113),Z3847⟩,⟨⟨Z1133,Z6238,Z1133,Z1133⟩,⟨(R (R Z2028 u99 99) u119 119),(R Z7358 u119 119),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,Z2982,Z4775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z4804,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z1140,Z6274,Z1140,Z1140⟩,⟨(R u48 Z2048 48),(R Z7367 u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2989⟩,⟨⟨Z320,Z5056,Z320,Z320⟩,⟨Z1360,Z6726,Z1360,Z1360⟩,⟨(R u112 Z2274 112),(R Z7532 u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3193⟩,⟨⟨(R Z617 u74 74),Z5231,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1535 32),Z6968,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2435 112),(R Z7682 u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3528⟩,⟨⟨Z920,Z5744,Z920,Z920⟩,⟨Z1825,(R Z7114 u119 119),Z1825,Z1825⟩,Z2734,Z3860⟩⟩,⟨⟨⟨Z178,Z4861,Z178,Z178⟩,⟨Z1186,Z6346,Z1186,Z1186⟩,⟨Z2110,(R Z7414 u99 99),Z2110,Z2110⟩,Z3032⟩,⟨⟨Z383,Z5072,Z383,Z383⟩,⟨Z1403,(R Z6809 u99 99),Z1403,Z1403⟩,⟨Z2326,Z7576,Z2326,Z2326⟩,(R Z3259 u119 119)⟩,⟨⟨(R Z665 u69 69),Z5266,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1582 32),(R Z7008 u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2477 112),Z7760,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3633⟩,⟨⟨Z1001,Z5970,Z1001,Z1001⟩,⟨(R Z1919 u69 69),Z7149,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2773,Z3885⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z4911,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨(R u96 Z1232 96),Z6442,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2176,(R Z7449 u119 119),Z2176,Z2176⟩,(R u116 Z3093 116)⟩,⟨⟨(R u10 Z478 10),Z5128,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u96 Z1451 96),Z6858,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2347,Z7610,Z2347,Z2347⟩,Z3337⟩,⟨⟨(R Z723 u74 74),Z5342,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1643 96),Z7034,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7789 u99 99),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3703⟩,⟨⟨(R u116 Z1034 116),Z6048,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1960,Z7297,Z1960,Z1960⟩,Z2796,Z4352⟩⟩,⟨⟨⟨Z289,Z4989,Z289,Z289⟩,⟨(R u89 Z1296 89),(R (R Z6586 u99 99) u119 119),(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨Z2227,Z7472,Z2227,Z2227⟩,Z3152⟩,⟨⟨Z557,Z5163,Z557,Z557⟩,⟨Z1501,Z6930,Z1501,Z1501⟩,⟨(R u112 Z2389 112),Z7650,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3452⟩,⟨⟨Z774,Z5561,Z774,Z774⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7082,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u116 Z2671 116),(R Z7843 u119 119),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3816⟩,⟨⟨Z1105,Z6118,Z1105,Z1105⟩,⟨Z1992,(R Z7328 u119 119),Z1992,Z1992⟩,(R u113 (R u89 Z2934 89) 113),Z4755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4812,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1144,Z6294,Z1144,Z1144⟩,⟨(R u112 Z2064 112),(R Z7373 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2993⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5060,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1383 u25 25),Z6771,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u112 Z2281 112),(R Z7537 u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3205⟩,⟨⟨Z622,Z5240,Z622,Z622⟩,⟨(R u96 Z1549 96),(R Z6978 u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2457 48),(R Z7734 u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3578⟩,⟨⟨(R Z931 u81 81),Z5810,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u116 Z1858 116),Z7129,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2754,Z3864⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4866,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z1196 u119 119),(R Z6366 u99 99),(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z2134,Z7420,Z2134,Z2134⟩,(R Z3046 u115 115)⟩,⟨⟨Z403,Z5091,Z403,Z403⟩,⟨(R u32 Z1414 32),(R Z6820 u99 99),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2333,(R Z7593 u119 119),Z2333,Z2333⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z670 u69 69),Z5280,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1602 96),Z7014,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2483 112),Z7766,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3641⟩,⟨⟨Z1017,Z5990,Z1017,Z1017⟩,⟨Z1924,Z7156,Z1924,Z1924⟩,Z2777,Z4100⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4927,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u96 Z1241 96),Z6466,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2186 u74 74),(R Z7456 u99 99),(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3109⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z5141,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u96 Z1458 96),(R Z6879 u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2352 48),Z7616,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3394⟩,⟨⟨Z738,Z5422,Z738,Z738⟩,⟨(R u96 Z1648 96),Z7058,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2555 113),(R Z7794 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3737⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6064,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1968,Z7302,Z1968,Z1968⟩,Z2864,Z4492⟩⟩,⟨⟨⟨Z293,Z5007,Z293,Z293⟩,⟨(R u89 (R Z1304 u81 81) 89),(R Z6596 u99 99),(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R Z2237 u99 99),(R Z7484 u119 119),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3156⟩,⟨⟨(R Z563 u67 67),Z5185,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1507,(R Z6942 u119 119),Z1507,Z1507⟩,⟨(R u48 Z2404 48),(R (R Z7656 u99 99) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3462⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5625,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1755,Z7088,Z1755,Z1755⟩,(R u116 (R Z2675 u115 115) 116),Z3829⟩,⟨⟨Z1124,(R Z6134 u99 99),Z1124,Z1124⟩,⟨Z2001,(R Z7334 u99 99),Z2001,Z2001⟩,Z2946,Z4760⟩⟩⟩,⟨⟨⟨⟨Z141,Z4831,Z141,Z141⟩,⟨Z1148,(R Z6314 u99 99),Z1148,Z1148⟩,⟨(R u112 Z2071 112),(R Z7393 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2999⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5064,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1394,Z6785,Z1394,Z1394⟩,⟨Z2295,(R Z7548 u119 119),Z2295,Z2295⟩,Z3210⟩,⟨⟨(R u5 Z633 5),Z5258,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1559 96),(R Z6997 u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2466 48),Z7741,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3614⟩,⟨⟨Z936,Z5864,Z936,Z936⟩,⟨(R Z1866 u99 99),(R Z7137 u99 99),(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R Z2758 u53 53),Z3873⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4878,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1200 u119 119),Z6404,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u10 Z2145 10),(R Z7425 u99 99),(R u10 Z2145 10),(R u10 Z2145 10)⟩,Z3052⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z5101,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u32 Z1430 32),Z6840,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2339,(R Z7598 u99 99),Z2339,Z2339⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u10 Z678 10),Z5298,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u96 Z1606 96),Z7019,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2508 113),(R Z7773 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3675⟩,⟨⟨(R u116 Z1022 116),(R Z6014 u119 119),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1943,(R Z7167 u119 119),Z1943,Z1943⟩,Z2781,Z4172⟩⟩,⟨⟨⟨(R u5 Z257 5),Z4942,(R u5 Z257 5),(R u5 Z257 5)⟩,⟨(R u96 Z1247 96),Z6490,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2200,(R Z7460 u99 99),Z2200,Z2200⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z522,Z5145,Z522,Z522⟩,⟨Z1482,Z6898,Z1482,Z1482⟩,⟨(R u112 Z2375 112),(R Z7627 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3412⟩,⟨⟨Z748,Z5474,Z748,Z748⟩,⟨(R u96 Z1653 96),Z7065,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7808 u119 119),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3759⟩,⟨⟨Z1083,Z6076,Z1083,Z1083⟩,⟨Z1972,(R Z7311 u99 99),Z1972,Z1972⟩,(R u116 Z2885 116),Z4628⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5016,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u10 Z1327 10),Z6634,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R Z2241 u99 99),Z7502,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3175⟩,⟨⟨(R u10 Z568 10),Z5198,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨Z1512,(R Z6955 u119 119),Z1512,Z1512⟩,⟨(R u48 Z2411 48),Z7660,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3488⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5658,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1762,Z7095,Z1762,Z1762⟩,(R u116 (R Z2679 u115 115) 116),Z3842⟩,⟨⟨Z1128,Z6158,Z1128,Z1128⟩,⟨(R Z2025 u99 99),(R Z7353 u99 99),(R Z2025 u99 99),(R Z2025 u99 99)⟩,(R (R Z2970 u50 50) u57 57),Z4769⟩⟩⟩,⟨⟨⟨⟨Z161,Z4854,Z161,Z161⟩,⟨Z1175,Z6330,Z1175,Z1175⟩,⟨Z2083,Z7404,Z2083,Z2083⟩,Z3026⟩,⟨⟨Z377,Z5068,Z377,Z377⟩,⟨(R u89 Z1399 89),Z6791,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2313,(R Z7569 u99 99),Z2313,Z2313⟩,Z3235⟩,⟨⟨Z650,Z5262,Z650,Z650⟩,⟨(R u32 Z1575 32),(R Z7004 u99 99),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2473 112),Z7747,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3618⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5951,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1900,(R Z7142 u99 99),Z1900,Z1900⟩,Z2768,Z3878⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4903,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u32 Z1218 32),Z6418,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2165,Z7432,Z2165,Z2165⟩,(R u116 Z3080 116)⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5107,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u96 Z1444 96),(R (R Z6852 u99 99) u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2343,(R Z7603 u99 99),Z2343,Z2343⟩,Z3326⟩,⟨⟨Z706,Z5306,Z706,Z706⟩,⟨(R u32 Z1628 32),Z7029,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2518 113),(R Z7780 u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3688⟩,⟨⟨(R u116 Z1028 116),Z6030,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1955,Z7172,Z1955,Z1955⟩,Z2785,Z4236⟩⟩,⟨⟨⟨Z267,Z4965,Z267,Z267⟩,⟨(R u89 Z1286 89),(R Z6554 u119 119),(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2209,Z7465,Z2209,Z2209⟩,Z3141⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5151,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1497 89),Z6924,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2385 112),Z7644,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3420⟩,⟨⟨Z765,Z5497,Z765,Z765⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7073 u99 99),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7813 u119 119),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3763⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z6098,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1978,Z7320,Z1978,Z1978⟩,(R u113 Z2927 113),Z4741⟩⟩,⟨⟨⟨Z308,Z5028,Z308,Z308⟩,⟨(R u89 Z1340 89),(R Z6696 u119 119),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2260 48),Z7523,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3184⟩,⟨⟨Z600,Z5221,Z600,Z600⟩,⟨(R u32 Z1522 32),Z6963,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2431 112),(R Z7669 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3496⟩,⟨⟨Z894,Z5724,Z894,Z894⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7103 u119 119),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u113 Z2724 113),Z3848⟩,⟨⟨Z1134,Z6246,Z1134,Z1134⟩,⟨(R (R Z2029 u99 99) u119 119),Z7359,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,Z2983,Z4779⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25112 ok25112)
