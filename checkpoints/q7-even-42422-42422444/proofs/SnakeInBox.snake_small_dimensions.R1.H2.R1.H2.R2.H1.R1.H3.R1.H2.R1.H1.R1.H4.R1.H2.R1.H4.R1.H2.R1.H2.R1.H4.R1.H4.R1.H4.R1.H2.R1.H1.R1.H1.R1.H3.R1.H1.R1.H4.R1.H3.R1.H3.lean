import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s27436 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 7896125292435443646508) (lf 1204357) (lf 1204357)) (node (lf 11879702697) (lf 141300532330566) (lf 11879702697) (lf 11879702697)) (node (lf 120410819158163) (lf 9076689878363098628116) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153060609204125884) (lf 8560235103986494619698) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 113260302041231) (lf 9298122885732774887482) (lf 113260302041231) (lf 113260302041231)) (node (lf 855785096552530086) (lf 6125012663782550487052) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14564384981) (lf 107759522054166) (lf 14564384981) (lf 14564384981)) (lf 3457353)) (node (node (lf 50031738724379) (lf 9372081032898448162936) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292319) (lf 7305604285601620901902) (lf 12819292319) (lf 12819292319)) (node (lf 761937) (lf 9002893898167406329882) (lf 761937) (lf 761937)) (lf 9371657641756916432920)) (node (node (lf 3489988645) (lf 141300532297750) (lf 3489988645) (lf 3489988645)) (node (lf 15638012103) (lf 693635708220522516) (lf 15638012103) (lf 15638012103)) (node (lf 68727597867093) (lf 9076743930354720194596) (lf 68727597867093) (lf 68727597867093)) (lf 8855401011470265925660))) (node (node (node (lf 581655) (lf 9372080991117006307372) (lf 581655) (lf 581655)) (node (lf 102816485367955) (lf 1157552661676752978) (lf 102816485367955) (lf 102816485367955)) (node (lf 134704738771155) (lf 1107966880113344532) (lf 134704738771155) (lf 134704738771155)) (node (lf 1056895) (lf 107760327409732) (lf 1056895) (lf 1056895))) (node (node (lf 14161240211) (lf 9372081006510169096264) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 747674508923813900) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694811) (lf 8187887638) (lf 67626072694811) (lf 67626072694811)) (lf 3457393)) (node (node (lf 981886983952621714) (lf 1157532865769537548) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515697) (lf 7305658328797149446158) (lf 1515697) (lf 1515697)) (node (lf 1777825) (lf 8560235090792355086362) (lf 1777825) (lf 1777825)) (lf 9372026936926361485336)) (node (node (lf 12215238823) (lf 141297579540506) (lf 12215238823) (lf 12215238823)) (node (lf 51132458639373) (lf 7231817312605183361044) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135043461982617780) (lf 9002893904764476096550) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 8043591150937750011934))) (node (node (node (lf 109962438312080) (lf 9372026952319524274228) (lf 109962438312080) (lf 109962438312080)) (node (lf 134702591025331) (lf 135250735743094) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 747687700647411734) (lf 1761367) (lf 1761367)) (node (lf 3408145) (lf 9076743949046417866822) (lf 3408145) (lf 3408145))) (node (node (lf 117108525670547) (lf 9372081008709192351820) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819325083) (lf 7748524300655548481548) (lf 12819325083) (lf 12819325083)) (node (lf 8389369933) (lf 7231862351899992031258) (lf 8389369933) (lf 8389369933)) (lf 3539325)) (node (node (lf 8117288054694580748428) (lf 1157533965415399438) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 117111747289221) (lf 801718807185211406) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835670185) (lf 7305658340891777351716) (lf 136904835670185) (lf 136904835670185)) (lf 6862963500321660567580)) (node (node (lf 12416524453) (lf 882796797234806822) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929432590) (lf 9002749779680795328532) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136356019486902) (lf 8560235097389424853030) (lf 136356019486902) (lf 136356019486902)) (lf 8043699237328807100446))) (node (node (node (lf 112711552835717) (lf 9372026953419035902006) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 7305577262904345001996) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 91266847391766) (lf 135804653068487) (lf 135804653068487)) (node (lf 3424553) (lf 8188182602) (lf 3424553) (lf 3424553))) (node (node (lf 47830836387863) (lf 8855419057754612645974) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058221) (lf 693632409685639182) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 9076545766473557393434) (lf 6376054863) (lf 6376054863)) (lf 9371765723749927010320)) (node (node (lf 122606218076303) (lf 88520618754068) (lf 122606218076303) (lf 122606218076303)) (node (lf 14362984647) (lf 1044913185855455246) (lf 14362984647) (lf 14362984647)) (node (lf 62129856700463) (lf 9076680879959936892964) (lf 62129856700463) (lf 62129856700463)) (lf 8043618171436002656284)) (node (node (lf 1433647) (lf 97865192521778) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 8560090972305744085012) (lf 16174948559) (lf 16174948559)) (node (lf 9445854497302006923448) (lf 8560172053591711318066) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 9371864816135868874792)))) (node (node (node (node (lf 1351813) (lf 9371873825534146887724) (lf 1351813) (lf 1351813)) (node (lf 11879686289) (lf 1098987171535028294) (lf 11879686289) (lf 11879686289)) (node (lf 119860996235410) (lf 81371243036692) (lf 119860996235410) (lf 119860996235410)) (node (lf 69827243728991) (lf 945853786470629426) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 10035244966473436872716) (lf 9298140900131284402234) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1107989974287311014) (lf 8559982881516640485388) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368585) (lf 108856617779222) (lf 14564368585) (lf 14564368585)) (lf 3391829)) (node (node (lf 49481915809819) (lf 17247977505) (lf 49481915809819) (lf 49481915809819)) (node (lf 17114325151) (lf 9076491716680959082510) (lf 17114325151) (lf 17114325151)) (node (lf 106390194915959185433296928) (lf 7748524308352129875994) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 7527082313574408159256)) (node (node (lf 99517413499013) (lf 141301337702422) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638012101) (lf 882786895388655636) (lf 15638012101) (lf 15638012101)) (node (lf 68177774944340) (lf 1107975676474867748) (lf 68177774944340) (lf 68177774944340)) (lf 9371927859933582409756))) (node (node (node (lf 13490069637) (lf 9372026949020989390894) (lf 13490069637) (lf 13490069637)) (node (lf 100067639189650) (lf 141302814326888) (lf 100067639189650) (lf 100067639189650)) (node (lf 134704470319301) (lf 738675003700232214) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105599) (lf 945863682075279428) (lf 2105599) (lf 2105599))) (node (node (lf 29139004497941) (lf 9371900864724097204300) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416524441) (lf 9076545758776975998988) (lf 12416524441) (lf 12416524441)) (node (lf 122610245066907) (lf 115456908869654) (lf 122610245066907) (lf 122610245066907)) (lf 3375481)) (node (node (lf 51129237069845) (lf 141296640311308) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105521) (lf 747675610851360782) (lf 2105521) (lf 2105521)) (node (lf 1908841) (lf 945840592331096090) (lf 1908841) (lf 1908841)) (lf 6715326497336932417564)) (node (node (lf 10920940896786848227366) (lf 88521021702170) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 990906280989720716) (lf 8559982885914686996500) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 66528440148023) (lf 7748524314949199642662) (lf 66528440148023) (lf 66528440148023)) (lf 9371765731446508404766))) (node (node (node (lf 42334217707533) (lf 9371846809433940754486) (lf 42334217707533) (lf 42334217707533)) (node (lf 99517816152213) (lf 6051171644292049518604) (lf 99517816152213) (lf 99517816152213)) (node (lf 47834326425623) (lf 90164919828502) (lf 47834326425623) (lf 47834326425623)) (node (lf 3522833) (lf 9076897071433748742214) (lf 3522833) (lf 3522833))) (node (node (lf 117110136316053) (lf 9298122896727891165262) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124077) (lf 76974001831948) (lf 4094124077) (lf 4094124077)) (node (lf 14832853197) (lf 8560027925209495666714) (lf 14832853197) (lf 14832853197)) (lf 3506559)) (node (node (lf 17044242358287) (lf 1157552657113350158) (lf 17044242358287) (lf 17044242358287)) (node (lf 116561655931012) (lf 8560172033800502018062) (lf 116561655931012) (lf 116561655931012)) (node (lf 136355079848104) (lf 9002758795676143108132) (lf 136355079848104) (lf 136355079848104)) (lf 9297933718055750565916)) (node (node (lf 1433773) (lf 91270270238758) (lf 1433773) (lf 1433773)) (node (lf 122059751022734) (lf 7231871355800711905300) (lf 122059751022734) (lf 122059751022734)) (node (lf 66528440393833) (lf 945847189400862758) (lf 66528440393833) (lf 66528440393833)) (lf 8043744273325080887326))) (node (node (node (lf 918828891648401540) (lf 8043699252721969889338) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 65425170161715) (lf 9002677717688710758412) (lf 65425170161715) (lf 65425170161715)) (node (lf 1108004270019068102) (lf 882803388063301654) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3359023) (lf 1098993765987549266) (lf 3359023) (lf 3359023))) (node (node (lf 3691241495) (lf 9298239994716249522262) (lf 3691241495) (lf 3691241495)) (node (lf 16980091053) (lf 882783596853772302) (lf 16980091053) (lf 16980091053)) (node (lf 14967070935) (lf 801725401033752602) (lf 14967070935) (lf 14967070935)) (lf 9371909838938003128336)) (node (node (lf 1318945) (lf 1157559254585868308) (lf 1318945) (lf 1318945)) (node (lf 57729796874309) (lf 78073513459726) (lf 57729796874309) (lf 57729796874309)) (node (lf 61580100878382) (lf 891802893555384356) (lf 61580100878382) (lf 61580100878382)) (lf 9371783744745506291740)) (node (node (lf 11879702671) (lf 141299190448178) (lf 11879702671) (lf 11879702671)) (node (lf 14027432081) (lf 801722105720094740) (lf 14027432081) (lf 14027432081)) (node (lf 68727731871803) (lf 7748524321546269409330) (lf 68727731871803) (lf 68727731871803)) (lf 9150566937645734903848)))) (node (node (node (node (lf 13221601413) (lf 9371909854331165917228) (lf 13221601413) (lf 13221601413)) (node (lf 16174686353) (lf 141301337702474) (lf 16174686353) (lf 16174686353)) (node (lf 46734814781461) (lf 8560235087493820203028) (lf 46734814781461) (lf 46734814781461)) (node (lf 115457138711704186634747966) (lf 9002902928456405270596) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 9731956877) (lf 9372026955618059157562) (lf 9731956877) (lf 9731956877)) (node (lf 3825639449) (lf 7305649320498383061004) (lf 3825639449) (lf 3825639449)) (node (lf 14564270233) (lf 1098987168514752534) (lf 14564270233) (lf 14564270233)) (lf 3359067)) (node (node (lf 120407060603027) (lf 1157506477490077708) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564861) (lf 7305649321597894688782) (lf 1564861) (lf 1564861)) (node (lf 2105567) (lf 9076689881661633511450) (lf 2105567) (lf 2105567)) (lf 7822338305145354944536)) (node (node (lf 1368103) (lf 10805526550) (lf 1368103) (lf 1368103)) (node (lf 6040420427) (lf 1044916484389912596) (lf 6040420427) (lf 6040420427)) (node (lf 139104933028053) (lf 7748434242956652068902) (lf 139104933028053) (lf 139104933028053)) (lf 6862945487022662680606))) (node (node (node (lf 11342651537) (lf 7822338320538517733428) (lf 11342651537) (lf 11342651537)) (node (lf 29140480991253) (lf 141302814425192) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307415701) (lf 891797393312530454) (lf 119311307415701) (lf 119311307415701)) (node (lf 3416479) (lf 1107993268660912196) (lf 3416479) (lf 3416479))) (node (node (lf 28589181566997) (lf 8855419052257054507084) (lf 28589181566997) (lf 28589181566997)) (node (lf 67623924949019) (lf 801717704452358156) (lf 67623924949019) (lf 67623924949019)) (node (lf 122060556427418) (lf 134148204118038) (lf 122060556427418) (lf 122060556427418)) (lf 3473785)) (node (node (lf 51131384569877) (lf 1157506477624295438) (lf 51131384569877) (lf 51131384569877)) (node (lf 46734412161093) (lf 7231925395697705566222) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500509225) (lf 1044919784133427226) (lf 66527500509225) (lf 66527500509225)) (lf 7822131141761518780444)) (node (node (lf 11342766245) (lf 141297579933722) (lf 11342766245) (lf 11342766245)) (node (lf 990906280989720716) (lf 6125057704176870785044) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 65978684325942) (lf 9076689888258703278118) (lf 65978684325942) (lf 65978684325942)) (lf 7822257243650597011486))) (node (node (node (lf 41784394874893) (lf 9371864823832450269238) (lf 41784394874893) (lf 41784394874893)) (node (lf 134702591025317) (lf 7748272099076415275020) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 1107975676205760534) (lf 65426780905495) (lf 65426780905495)) (node (lf 3490073) (lf 115456103563338) (lf 3490073) (lf 3490073))) (node (node (lf 117110136283269) (lf 9371927887421373104206) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389107765) (lf 6124985643284297842702) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 738675009471676442) (lf 16980353237) (lf 16980353237)) (lf 6862891436130552741904)) (node (node (lf 52228882915343) (lf 88520216494094) (lf 52228882915343) (lf 52228882915343)) (node (lf 5302198343) (lf 882783600478027790) (lf 5302198343) (lf 5302198343)) (node (lf 7583932461) (lf 801730898591891492) (lf 7583932461) (lf 7583932461)) (lf 8043591149838238384156)) (node (node (lf 1417261) (lf 1157552658723962918) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 8560036929110215540756) (lf 5436448841) (lf 5436448841)) (node (lf 113643749955258445145505848) (lf 1107976775717994534) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 9371927861033094037534))) (node (node (node (lf 1171471) (lf 8043708259921224646714) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 747674506507763724) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401673) (lf 1044932977064558614) (lf 5973401673) (lf 5973401673)) (lf 3375425)) (node (node (lf 84628054252200188107210772) (lf 9298239996915272777818) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341883) (lf 1044913185855029262) (lf 8523341883) (lf 8523341883)) (node (lf 14967038159) (lf 9002812833374113513498) (lf 14967038159) (lf 14967038159)) (lf 5829873772398985314328)) (node (node (lf 270353) (lf 141298250317846) (lf 270353) (lf 270353)) (node (lf 114912455614661) (lf 9076842997451894620174) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584161873) (lf 945846087204814884) (lf 7584161873) (lf 7584161873)) (lf 7822338307344378200092)) (node (node (lf 105015105872015) (lf 1157533969039278148) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 8560172037099036901396) (lf 1728595) (lf 1728595)) (node (lf 69277487677498) (lf 9076689894855773044786) (lf 69277487677498) (lf 69277487677498)) (lf 7527082324569524437036)))) (node (node (node (node (lf 188431) (lf 9150666019036560490540) (lf 188431) (lf 188431)) (node (lf 3892740147) (lf 141303753916490) (lf 3892740147) (lf 3892740147)) (node (lf 64327672045589) (lf 945837293796212756) (lf 64327672045589) (lf 64327672045589)) (node (lf 140754603131102) (lf 1044942872669405252) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 10403094675) (lf 8855419050058031251528) (lf 10403094675) (lf 10403094675)) (node (lf 8120639513) (lf 9076536751577721241612) (lf 8120639513) (lf 8120639513)) (node (lf 52232909905995) (lf 127550328750102) (lf 52232909905995) (lf 52232909905995)) (lf 3473761)) (node (node (lf 837756402579759250) (lf 1157509776025010188) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2105535) (lf 9076536752677232869390) (lf 2105535) (lf 2105535)) (node (lf 2105565) (lf 84669777920026) (lf 2105565) (lf 2105565)) (lf 9371864807339775852568)) (node (node (lf 100617059377319) (lf 801729254693158938) (lf 100617059377319) (lf 100617059377319)) (node (lf 5167996997) (lf 81372047917076) (lf 5167996997) (lf 5167996997)) (node (lf 138555110105300) (lf 882796791396335654) (lf 138555110105300) (lf 138555110105300)) (lf 8043555122140730982430))) (node (node (node (lf 92369178460292) (lf 8855392017465150701620) (lf 92369178460292) (lf 92369178460292)) (node (lf 64324987297813) (lf 10805526638) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 84669777526806) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3547567) (lf 108859839037510) (lf 3547567) (lf 3547567))) (node (node (lf 86321931657363) (lf 9298239989218691383372) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685107379) (lf 801717707673583628) (lf 12685107379) (lf 12685107379)) (node (lf 8389369947) (lf 134148606820374) (lf 8389369947) (lf 8389369947)) (lf 3391869)) (node (node (lf 85837127663781805736230924) (lf 801729253887852558) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5637767237) (lf 8560090969007209201678) (lf 5637767237) (lf 5637767237)) (node (lf 65977744687144) (lf 1098962979661971482) (lf 65977744687144) (lf 65977744687144)) (lf 9150296715071022415900)) (node (node (lf 12416524455) (lf 1157559255659610148) (lf 12416524455) (lf 12416524455)) (node (lf 43435743043599) (lf 738671707715567636) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905775308983) (lf 91266847686694) (lf 136905775308983) (lf 136905775308983)) (lf 9150422816960100646942))) (node (node (node (lf 112710479126669) (lf 8855401025763917086774) (lf 112710479126669) (lf 112710479126669)) (node (lf 6936804533563976614036) (lf 666609712141336588) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 891803990382395414) (lf 135804250415303) (lf 135804250415303)) (node (lf 3440925) (lf 127550731649098) (lf 3440925) (lf 3440925))) (node (node (lf 7822230220957683957892) (lf 9371927890719907987540) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685107381) (lf 7748299121773691174926) (lf 12685107381) (lf 12685107381)) (node (lf 16980353181) (lf 747682205505208346) (lf 16980353181) (lf 16980353181)) (lf 8043492064049366286352)) (node (node (lf 52231030431767) (lf 1157515274120101908) (lf 52231030431767) (lf 52231030431767)) (node (lf 118211393167559) (lf 9002902898769591320590) (lf 118211393167559) (lf 118211393167559)) (node (lf 7516815404) (lf 7748515306650433257508) (lf 7516815404) (lf 7516815404)) (lf 7896026204447548293148)) (node (node (lf 12684992677) (lf 91270270631974) (lf 12684992677) (lf 12684992677)) (node (lf 7583965201) (lf 747678910191550484) (lf 7583965201) (lf 7583965201)) (node (lf 136905775456473) (lf 1107976775986495526) (lf 136905775456473) (lf 136905775456473)) (lf 9371765736944066543656))) (node (node (node (lf 5301854223) (lf 8043735281518988918842) (lf 5301854223) (lf 5301854223)) (node (lf 105015642841255) (lf 945832893064855564) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385241) (lf 891820483057057814) (lf 5973385241) (lf 5973385241)) (lf 3506497)) (node (node (lf 972878685320454292) (lf 9372081016405773746266) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819325111) (lf 78073513033742) (lf 12819325111) (lf 12819325111)) (node (lf 14966972575) (lf 882790194326568986) (lf 14966972575) (lf 14966972575)) (lf 9371648634557661675544)) (node (node (lf 1319057) (lf 107762944606230) (lf 1319057) (lf 1319057)) (node (lf 128107132035271) (lf 78073513754638) (lf 128107132035271) (lf 128107132035271)) (node (lf 140753663492272) (lf 90168141365284) (lf 140753663492272) (lf 140753663492272)) (lf 9298077833243826683932)) (node (node (lf 3288670225) (lf 141300398407748) (lf 3288670225) (lf 3288670225)) (node (lf 6040485971) (lf 7748524305053594992660) (lf 6040485971) (lf 6040485971)) (node (lf 8389615677) (lf 97863917453362) (lf 8389615677) (lf 8389615677)) (lf 9371765739143089799212))))) (node (node (node (node (node (lf 1196164) (lf 8043699245025388494892) (lf 1196164) (lf 1196164)) (node (lf 11879702673) (lf 1157540566243360838) (lf 11879702673) (lf 11879702673)) (node (lf 119861130461395) (lf 891794098267668500) (lf 119861130461395) (lf 119861130461395)) (node (lf 140754468700348) (lf 945853785665323058) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 113261375783055) (lf 9371909862027747311674) (lf 113261375783055) (lf 113261375783055)) (node (lf 9076653869361651925158) (lf 7305604284502109274124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384969) (lf 1098986069003108374) (lf 14564384969) (lf 14564384969)) (lf 3490121)) (node (node (lf 50031738740763) (lf 141300398063649) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325175) (lf 693632412906897422) (lf 17114325175) (lf 17114325175)) (node (lf 729169) (lf 9076680874462378754074) (lf 729169) (lf 729169)) (lf 7527028270378879615000)) (node (node (lf 3490021413) (lf 10805133334) (lf 3490021413) (lf 3490021413)) (node (lf 128107132035269) (lf 738671705165316116) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727597867061) (lf 945846089889234980) (lf 68727597867061) (lf 68727597867061)) (lf 8855419025868775440412))) (node (node (node (lf 581671) (lf 9371864819434403758126) (lf 581671) (lf 581671)) (node (lf 102816619585683) (lf 141301337931858) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510330785989) (lf 81372048637972) (lf 121510330785989) (lf 121510330785989)) (node (lf 1056893) (lf 8560235113882099269700) (lf 1056893) (lf 1056893))) (node (node (lf 14161436819) (lf 8043735291414593568844) (lf 14161436819) (lf 14161436819)) (node (lf 12416622761) (lf 7748380185467472363532) (lf 12416622761) (lf 12416622761)) (node (lf 67626072629275) (lf 1044950569250865174) (lf 67626072629275) (lf 67626072629275)) (lf 3482023)) (node (node (lf 1286173) (lf 945844441829752844) (lf 1286173) (lf 1286173)) (node (lf 1515681) (lf 747675608435441678) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 945840591525789722) (lf 2105553) (lf 2105553)) (lf 9372080980121890029592)) (node (node (lf 1384489) (lf 945844442769276954) (lf 1384489) (lf 1384489)) (node (lf 5167947789) (lf 7305604288900155785236) (lf 5167947789) (lf 5167947789)) (node (lf 2023543) (lf 9076680881059448520742) (lf 2023543) (lf 2023543)) (lf 6863008537417445982238))) (node (node (node (lf 1155085) (lf 9372080995515052818484) (lf 1155085) (lf 1155085)) (node (lf 103915996995749) (lf 141303753949302) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106587159) (lf 801730896981164054) (lf 48934106587159) (lf 48934106587159)) (node (lf 3440913) (lf 945864781586907206) (lf 3440913) (lf 3440913))) (node (node (lf 117110136283283) (lf 8043744299713359953998) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824091) (lf 891789699415851020) (lf 12550824091) (lf 12550824091)) (node (lf 6241755165) (lf 7305649328194964455450) (lf 6241755165) (lf 6241755165)) (lf 3359103)) (node (node (lf 8117414157133615939732) (lf 88520216100878) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 116561924391109) (lf 7305793436785970806798) (lf 116561924391109) (lf 116561924391109)) (node (lf 136355549880520) (lf 747687703063347236) (lf 136355549880520) (lf 136355549880520)) (lf 7527046286976412385308)) (node (node (lf 15637749925) (lf 882796795087323174) (lf 15637749925) (lf 15637749925)) (node (lf 114912858267791) (lf 9076536755975767752724) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144050661371592886) (lf 945847188595556390) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 8855355976573503766558))) (node (node (node (lf 112711552966797) (lf 9372062982216054931510) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772796967) (lf 666609715630997516) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 1098969576328445974) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3457321) (lf 134148606820426) (lf 3457321) (lf 3457321))) (node (node (lf 3691192343) (lf 9298140915524447191126) (lf 3691192343) (lf 3691192343)) (node (lf 12685058205) (lf 738668406630432782) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 747682208726433818) (lf 8523604055) (lf 8523604055)) (lf 8043618164838932889616)) (node (node (lf 999903581619609754) (lf 1157540562887917588) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1646665) (lf 78072708153358) (lf 1646665) (lf 1646665)) (node (lf 69826438094895) (lf 882795695105933348) (lf 69826438094895) (lf 69826438094895)) (lf 8855274910680699322396)) (node (node (lf 61026049777679) (lf 141299190153266) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448465) (lf 801722104914788372) (lf 14027448465) (lf 14027448465)) (node (lf 9445854496202495295672) (lf 882803390882021426) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 7896134297435675148328)))) (node (node (node (node (lf 1613957) (lf 8043735273822407524396) (lf 1613957) (lf 1613957)) (node (lf 16174686381) (lf 1157560357452955718) (lf 16174686381) (lf 16174686381)) (node (lf 119861130453138) (lf 1098959680724090900) (lf 119861130453138) (lf 119861130453138)) (node (lf 69827243663455) (lf 891820483325509700) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 82209907429036952849072140) (lf 9371927876426256826426) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1107989974220161190) (lf 9076491715581447454732) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711885013) (lf 945864778902454294) (lf 16711885013) (lf 16711885013)) (lf 3424597)) (node (node (lf 87421711769747) (lf 10805583994) (lf 87421711769747) (lf 87421711769747)) (node (lf 516153) (lf 693632416128122894) (lf 516153) (lf 516153)) (node (lf 1827037) (lf 8560181047596826542106) (lf 1827037) (lf 1827037)) (lf 7527091320773662916632)) (node (node (lf 94569275629700) (lf 141302814277654) (lf 94569275629700) (lf 94569275629700)) (node (lf 8560262142083443769540) (lf 891794094777614356) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68177774944308) (lf 7231925408891845099558) (lf 68177774944308) (lf 68177774944308)) (lf 9298239962830412316700))) (node (node (node (lf 11342651525) (lf 9372080992216517935150) (lf 11342651525) (lf 11342651525)) (node (lf 102266662445202) (lf 1157559260223012968) (lf 102266662445202) (lf 102266662445202)) (node (lf 117112149942421) (lf 747682203089190934) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105597) (lf 1044942873877610564) (lf 2105597) (lf 2105597))) (node (node (lf 46731190542357) (lf 8855401037858544992332) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622825) (lf 747674512145039372) (lf 16711622825) (lf 16711622825)) (node (lf 122060556427474) (lf 127550731649046) (lf 122060556427474) (lf 122060556427474)) (lf 3408249)) (node (node (lf 33537051025421) (lf 1157559254048997388) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105505) (lf 9002758783581515202574) (lf 2105505) (lf 2105505)) (node (lf 66528037642313) (lf 1044919783328120858) (lf 66528037642313) (lf 66528037642313)) (lf 6862900449926877265948)) (node (node (lf 10920940896786848227364) (lf 1098966830100152346) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 114362968211596) (lf 693635713857699860) (lf 114362968211596) (lf 114362968211596)) (node (lf 69826975031351) (lf 8560181054193896308774) (lf 69826975031351) (lf 69826975031351)) (lf 7379535385880762466334))) (node (node (node (lf 42334217805837) (lf 7896125297933001785398) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573477) (lf 6124958620587021942796) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426781003799) (lf 945846087204503574) (lf 65426781003799) (lf 65426781003799)) (node (lf 3408153) (lf 1098987168917782598) (lf 3408153) (lf 3408153))) (node (node (lf 99516339626117) (lf 9371909873022863589454) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094124061) (lf 666610811652964366) (lf 4094124061) (lf 4094124061)) (node (lf 16980353243) (lf 738675008666370074) (lf 16980353243) (lf 16980353243)) (lf 3539327)) (node (node (lf 34636696870935) (lf 141296774529038) (lf 34636696870935) (lf 34636696870935)) (node (lf 116561924366468) (lf 882783599672721422) (lf 116561924366468) (lf 116561924366468)) (node (lf 1117024664621220008) (lf 9076545771971115532324) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 9371720694350722990108)) (node (node (lf 1532077) (lf 141298384846886) (lf 1532077) (lf 1532077)) (node (lf 999913480378695822) (lf 7305658332095684329492) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 66528305946681) (lf 9076843010646034153510) (lf 66528305946681) (lf 66528305946681)) (lf 8855419026968287068190))) (node (node (node (lf 918828892453732493) (lf 9298077849736501100602) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 30239992635415) (lf 666609718852222988) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568621101254) (lf 891810587452260374) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3391797) (lf 127551537004648) (lf 3391797) (lf 3391797))) (node (node (lf 5838725143) (lf 9372026971011221946454) (lf 5838725143) (lf 5838725143)) (node (lf 16980091037) (lf 891790796242731022) (lf 16980091037) (lf 16980091037)) (node (lf 14967070927) (lf 7748434236359582302234) (lf 14967070927) (lf 14967070927)) (lf 9298239956233342550032)) (node (node (lf 270367) (lf 1157560354097512468) (lf 270367) (lf 270367)) (node (lf 57730333745221) (lf 945833994456023054) (lf 57730333745221) (lf 57730333745221)) (node (lf 69276682272814) (lf 9002902910864219226148) (lf 69276682272814) (lf 69276682272814)) (lf 7527172387765978988572)) (node (node (lf 12819226791) (lf 1157559256599134258) (lf 12819226791) (lf 12819226791)) (node (lf 16174948553) (lf 7305793440084505690132) (lf 16174948553) (lf 16174948553)) (node (lf 69827243499579) (lf 8560181060790966075442) (lf 69827243499579) (lf 69827243499579)) (lf 9298239969427482083368)))) (node (node (node (node (lf 11074183301) (lf 8855419034664868462636) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 141302814277706) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 945837292990906388) (lf 64327135158293) (lf 64327135158293)) (node (lf 115457138711704186634616894) (lf 9076689904751377694788) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11879456911) (lf 9372080998813587701818) (lf 11879456911) (lf 11879456911)) (node (lf 8120639541) (lf 738667309669056524) (lf 8120639541) (lf 8120639541)) (node (lf 16711884953) (lf 1107994367903711254) (lf 16711884953) (lf 16711884953)) (lf 3375457)) (node (node (lf 120409073885339) (lf 88520081457164) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564857) (lf 738668409180684302) (lf 1564857) (lf 1564857)) (node (lf 1826977) (lf 891797396802551834) (lf 1826977) (lf 1826977)) (lf 8043699234030272217112)) (node (node (lf 30239724216359) (lf 17247977494) (lf 30239724216359) (lf 30239724216359)) (node (lf 6040436811) (lf 81371242610708) (lf 6040436811) (lf 6040436811)) (node (lf 139104933028021) (lf 8560090982201348735014) (lf 139104933028021) (lf 139104933028021)) (lf 8043537107742221467678))) (node (node (node (lf 13490135185) (lf 8855355988668131672116) (lf 13490135185) (lf 13490135185)) (node (lf 64324987412517) (lf 141303619682414) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206597) (lf 84667361607702) (lf 134705007206597) (lf 134705007206597)) (node (lf 3449251) (lf 945864778902487110) (lf 3449251) (lf 3449251))) (node (node (lf 46181367611413) (lf 9298140910026889052236) (lf 46181367611413) (lf 46181367611413)) (node (lf 11585104751533025091634) (lf 7748434228663000907788) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 120960977617050) (lf 135247849963542) (lf 120960977617050) (lf 120960977617050)) (lf 3506553)) (node (node (lf 85837127537679366701088780) (lf 141296773808142) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 46184589230149) (lf 7305712371992677990414) (lf 46184589230149) (lf 46184589230149)) (node (lf 65978214719560) (lf 1107970178648227866) (lf 65978214719560) (lf 65978214719560)) (lf 7895918118056491204636)) (node (node (lf 128104447402149) (lf 141298250629156) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695823) (lf 6567779561946705330196) (lf 1695823) (lf 1695823)) (node (lf 69277219209270) (lf 891803993872318502) (lf 69277219209270) (lf 69277219209270)) (lf 7896044219945569435678))) (node (node (node (lf 95117487743109) (lf 7896134305132256542774) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915996881045) (lf 8559928838321111941132) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215052822) (lf 90168141053974) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3522841) (lf 1098993765584617546) (lf 3522841) (lf 3522841))) (node (node (lf 6641530511650192507012) (lf 9298239990318203011150) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094009373) (lf 7231790287708884205582) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 6567788572444494970906) (lf 14832803997) (lf 14832803997)) (lf 8043483056850111528976)) (node (node (lf 52231030431771) (lf 141296774627342) (lf 52231030431771) (lf 52231030431771)) (node (lf 5839069255) (lf 891790796511559694) (lf 5839069255) (lf 5839069255)) (node (lf 8389238829) (lf 801730901813116964) (lf 8389238829) (lf 8389238829)) (lf 9297969746852769595420)) (node (node (lf 3020201997) (lf 141298385141798) (lf 3020201997) (lf 3020201997)) (node (lf 7583965261) (lf 747678909386244116) (lf 7583965261) (lf 7583965261)) (node (lf 113643749955257345633878072) (lf 91267653287974) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 9298239963929923944478))) (node (node (node (lf 25840603766799) (lf 8855364999165921312826) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107957927) (lf 801717702841516044) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901719) (lf 97863917256726) (lf 8120901719) (lf 8120901719)) (lf 3408193)) (node (node (lf 10330573028833030774806) (lf 9372026973210245202010) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4228309023) (lf 78072707727374) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 9076599809669085937690) (lf 17114587351) (lf 17114587351)) (lf 6862891440528599253016)) (node (node (lf 1319071) (lf 91270269943830) (lf 1319071) (lf 1319071)) (node (lf 119310502125765) (lf 1044913187063660558) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584161841) (lf 1044925280483360804) (lf 7584161841) (lf 7584161841)) (lf 7896125283639350624284)) (node (node (lf 855780697969049742) (lf 141300398112836) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 50033618231379) (lf 882786898207604756) (lf 50033618231379) (lf 50033618231379)) (node (lf 2072701) (lf 891810590942085170) (lf 2072701) (lf 2072701)) (lf 7822230229749414133804)))) (node (node (node (node (lf 319503) (lf 9298239971626505338924) (lf 319503) (lf 319503)) (node (lf 3892756531) (lf 10805526602) (lf 3892756531) (lf 3892756531)) (node (lf 64327135043605) (lf 1044916484793237524) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153061708849987774) (lf 107759522103364) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12013707411) (lf 9150666034429723279432) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 6567788564747913576460) (lf 12416639157) (lf 12416639157)) (node (lf 67626341195859) (lf 7382581270) (lf 67626341195859) (lf 67626341195859)) (lf 3490145)) (node (node (lf 981871590655615122) (lf 747686058225090572) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1548465) (lf 738668412401909774) (lf 1548465) (lf 1548465)) (node (lf 1810593) (lf 1098962979258974234) (lf 1810593) (lf 1810593)) (lf 8855419023669752184856)) (node (node (lf 100067236446375) (lf 882794047985975322) (lf 100067236446375) (lf 100067236446375)) (node (lf 42336231399437) (lf 6051225691885624573972) (lf 42336231399437) (lf 42336231399437)) (node (lf 138555110105268) (lf 7748515307749944885286) (lf 138555110105268) (lf 138555110105268)) (lf 9371720695450234617886))) (node (node (node (lf 109961364504708) (lf 9298113875234985246772) (lf 109961364504708) (lf 109961364504708)) (node (lf 93091568025198314593337364) (lf 17247977582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117540287063797563540) (lf 1098962979258581014) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3358983) (lf 8560235114981610897478) (lf 3358983) (lf 3358983))) (node (node (lf 99516071190675) (lf 9372026965513663807564) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916399648923) (lf 882782497745174540) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869853) (lf 135248118464534) (lf 6241869853) (lf 6241869853)) (lf 3416479)) (node (node (lf 86322065875085) (lf 882794047180668942) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747322053) (lf 801718806379905038) (lf 117111747322053) (lf 117111747322053)) (node (lf 136905372803273) (lf 1107970178916728858) (lf 136905372803273) (lf 136905372803273)) (lf 9297870667660967264284)) (node (node (lf 128105521160359) (lf 141298251022372) (lf 128105521160359) (lf 128105521160359)) (node (lf 61029271330891) (lf 7748371182666264117268) (lf 61029271330891) (lf 61029271330891)) (node (lf 140204310192311) (lf 1098969576328740902) (lf 140204310192311) (lf 140204310192311)) (lf 9297996769550045495326))) (node (node (node (lf 112711552868493) (lf 9298122883533751631926) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424759972) (lf 6051198665889813790732) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631495) (lf 91264431472662) (lf 122609976631495) (lf 122609976631495)) (node (lf 3473693) (lf 127551536955466) (lf 3473693) (lf 3473693))) (node (node (lf 7822230220957885309060) (lf 9298239993616737894484) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685107373) (lf 666610817558544398) (lf 12685107373) (lf 12685107373)) (node (lf 6376087639) (lf 7748380193164053757978) (lf 6376087639) (lf 6376087639)) (lf 9371657637358869921808)) (node (node (lf 86441664369572614550798358) (lf 1157522970701611028) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117661570236615) (lf 9076689875064563744782) (lf 117661570236615) (lf 117661570236615)) (node (lf 8322121772) (lf 8560172045895129923620) (lf 8322121772) (lf 8322121772)) (lf 8043600157037493141532)) (node (node (lf 11611185293) (lf 141298385240102) (lf 11611185293) (lf 11611185293)) (node (lf 4132435506966810918928) (lf 7305712375291212873748) (lf 4132435506966810918928) (lf 4132435506966810918928)) (node (lf 136905775456441) (lf 7305793456577180106802) (lf 136905775456441) (lf 136905775456441)) (lf 8043618178033072422952))) (node (node (node (lf 113810124972175) (lf 8855392020763685584954) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802505322675) (lf 1107962482066112524) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901705) (lf 107757106135062) (lf 8120901705) (lf 8120901705)) (lf 3522881)) (node (node (lf 1269787) (lf 9298276037806919712880) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 6051225688587089690638) (lf 12819325103) (lf 12819325103)) (node (lf 17114587295) (lf 7748515301152875118618) (lf 17114587295) (lf 17114587295)) (lf 6862900447727854010392)) (node (node (lf 1351717) (lf 108856349040662) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 9076897040647423164430) (lf 14027399367) (lf 14027399367)) (node (lf 140753663295664) (lf 8560235096289913225252) (lf 140753663295664) (lf 140753663295664)) (lf 9371864809538799108124)) (node (node (lf 7583703081) (lf 1157559257807093828) (lf 7583703081) (lf 7583703081)) (node (lf 6040502355) (lf 8560181044298291658772) (lf 6040502355) (lf 6040502355)) (node (lf 8389566557) (lf 1098976173398507570) (lf 8389566557) (lf 8389566557)) (lf 8043618180232095678508))))) (node (node (node (node (node (lf 1155205) (lf 9298077842039919706156) (lf 1155205) (lf 1155205)) (node (lf 16174686383) (lf 1157552660871446598) (lf 16174686383) (lf 16174686383)) (node (lf 981902380739747986) (lf 945837291111792660) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2089087) (lf 9002956961756329164850) (lf 2089087) (lf 2089087))) (node (node (lf 113261375897743) (lf 8855419042361449857082) (lf 113261375897743) (lf 113261375897743)) (node (lf 1107989974287311026) (lf 693631313395269644) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16711885015) (lf 1107993268392067094) (lf 16711885015) (lf 16711885015)) (lf 3539273)) (node (node (lf 49480036745243) (lf 17247584289) (lf 49480036745243) (lf 49480036745243)) (node (lf 12819226783) (lf 7748326143371455447054) (lf 12819226783) (lf 12819226783)) (node (lf 1056857) (lf 882790197547794458) (lf 1056857) (lf 1056857)) (lf 7527046284777389129752)) (node (node (lf 99517413531813) (lf 17247584278) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 747678904554274836) (lf 14027399365) (lf 14027399365)) (node (lf 66528305913909) (lf 1107975676206366756) (lf 66528305913909) (lf 66528305913909)) (lf 9150566931048665137180))) (node (node (node (lf 1179981587828359182) (lf 7896134300734210031662) (lf 1179981587828359182) (lf 1179981587828359182)) (node (lf 837769598330101906) (lf 1157560358258262098) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 134705007206611) (lf 1098959681127088148) (lf 134705007206611) (lf 134705007206611)) (node (lf 1056889) (lf 945863681269973060) (lf 1056889) (lf 1056889))) (node (node (lf 945853788618653843) (lf 8855392030659290234956) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12416622745) (lf 747674511339733004) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357961242) (lf 115456103563286) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3506545)) (node (node (lf 15944730714125) (lf 1157540562351046668) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105529) (lf 7748380186566983991310) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 9002956948562189631514) (lf 1712289) (lf 1712289)) (lf 6346391615862070296604)) (node (node (lf 57727112241189) (lf 1157540563290570778) (lf 57727112241189) (lf 57727112241189)) (node (lf 121509793800333) (lf 693635711441780756) (lf 121509793800333) (lf 121509793800333)) (node (lf 69827109511255) (lf 882796794617561126) (lf 69827109511255) (lf 69827109511255)) (lf 7527091324072197799966))) (node (node (node (lf 24740957921293) (lf 8043618185729653817398) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915996995733) (lf 5460875833932270125068) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232641470487) (lf 882795691481792534) (lf 52232641470487) (lf 52232641470487)) (node (lf 3457297) (lf 1044943973389238342) (lf 3457297) (lf 3457297))) (node (node (lf 99516339658901) (lf 8855401038958056620110) (lf 99516339658901) (lf 99516339658901)) (node (lf 855787295844221082) (lf 891789700221157388) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8389369885) (lf 738675006250450970) (lf 8389369885) (lf 8389369885)) (lf 3383707)) (node (node (lf 8117414157133615939724) (lf 141296774234126) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 954875284611965060) (lf 882783597256802318) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 136355549880488) (lf 7748380198661611896868) (lf 136355549880488) (lf 136355549880488)) (lf 8043555121041219354652)) (node (node (lf 15637815465) (lf 891803996489564198) (lf 15637815465) (lf 15637815465)) (node (lf 122609439662223) (lf 738671710936793108) (lf 122609439662223) (lf 122609439662223)) (node (lf 139654554370230) (lf 9002956955159259398182) (lf 139654554370230) (lf 139654554370230)) (lf 9371864810638310735902))) (node (node (node (lf 774704907479523460) (lf 9372080996614564446262) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 65424767508531) (lf 7748299120674179547148) (lf 65424767508531) (lf 65424767508531)) (node (lf 999917878962176198) (lf 1107976775717404694) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3506473) (lf 135248118464586) (lf 3506473) (lf 3506473))) (node (node (lf 5838675991) (lf 9371927891819419615318) (lf 5838675991) (lf 5838675991)) (node (lf 16980091061) (lf 747675606019391502) (lf 16980091061) (lf 16980091061)) (node (lf 8523604047) (lf 7231925402294775332890) (lf 8523604047) (lf 8523604047)) (lf 9371864802941729341456)) (node (node (lf 8191210140627843104910) (lf 1157552657516003348) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 44535120453701) (lf 1098956382189207566) (lf 44535120453701) (lf 44535120453701)) (node (lf 69276749652046) (lf 891802891139465252) (lf 69276749652046) (lf 69276749652046)) (lf 9150422815860589019164)) (node (node (lf 11142112670088899641358) (lf 1157540564901183538) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027432137) (lf 9002812830075578630164) (lf 14027432137) (lf 14027432137)) (node (lf 69827377979483) (lf 882803391687327794) (lf 69827377979483) (lf 69827377979483)) (lf 9371873823335123632168)))) (node (node (node (node (lf 10000375941) (lf 9371900847131911159852) (lf 10000375941) (lf 10000375941)) (node (lf 11879653521) (lf 141300532723782) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 1107966880113049620) (lf 1744981) (lf 1744981)) (node (lf 69827243663423) (lf 7748524331441874059332) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 10035389090458612408334) (lf 9150666026733141884986) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 3825655833) (lf 6125057699778824273932) (lf 3825655833) (lf 3825655833)) (node (lf 14564368537) (lf 1044943972181000214) (lf 14564368537) (lf 14564368537)) (lf 3359063)) (node (node (lf 102815008792731) (lf 725157614727577612) (lf 102815008792731) (lf 102815008792731)) (node (lf 516145) (lf 6125057700878335901710) (lf 516145) (lf 516145)) (node (lf 1827033) (lf 891797395997245466) (lf 1827033) (lf 1827033)) (lf 9371765728147973521432)) (node (node (lf 98967322140804) (lf 141303619682326) (lf 98967322140804) (lf 98967322140804)) (node (lf 49483258363979) (lf 81368826691604) (lf 49483258363979) (lf 49483258363979)) (node (lf 65978550091828) (lf 7305712385186817523750) (lf 65978550091828) (lf 65978550091828)) (lf 9372026939125384740892))) (node (node (node (lf 13490135173) (lf 9371765743541136310324) (lf 13490135173) (lf 13490135173)) (node (lf 102266796662930) (lf 1157560359734657128) (lf 102266796662930) (lf 102266796662930)) (node (lf 134704470319253) (lf 801725399422943254) (lf 134704470319253) (lf 134704470319253)) (node (lf 2105593) (lf 107760327704644) (lf 2105593) (lf 2105593))) (node (node (lf 46732801155093) (lf 9298122895628379537484) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622809) (lf 7231925394598193938444) (lf 16711622809) (lf 16711622809)) (node (lf 999920078253867162) (lf 1108013059601661974) (lf 999920078253867162) (lf 999920078253867162)) (lf 3424633)) (node (node (lf 51129237069837) (lf 1157560353560641548) (lf 51129237069837) (lf 51129237069837)) (node (lf 9445588753034933305504) (lf 9076545759876487626766) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 66528037642281) (lf 9003056027753991962650) (lf 66528037642281) (lf 66528037642281)) (lf 7379409283991684235292)) (node (node (lf 97318121824421) (lf 1157559254988521498) (lf 97318121824421) (lf 97318121824421)) (node (lf 120960239378572) (lf 9076491719979493965844) (lf 120960239378572) (lf 120960239378572)) (node (lf 69277286588502) (lf 891803993067012134) (lf 69277286588502) (lf 69277286588502)) (lf 7527109338470707314718))) (node (node (node (lf 41783321034765) (lf 8043699250522946633782) (lf 41783321034765) (lf 41783321034765)) (node (lf 134702322573461) (lf 6567680478356856487948) (lf 134702322573461) (lf 134702322573461)) (node (lf 52232641372183) (lf 90167335747606) (lf 52232641372183) (lf 52232641372183)) (node (lf 3424537) (lf 1107994368172539974) (lf 3424537) (lf 3424537))) (node (node (lf 117108525670533) (lf 8855419053356566134862) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389107771) (lf 5682263785514463297550) (lf 8389107771) (lf 8389107771)) (node (lf 14832853149) (lf 9002749782979330211866) (lf 14832853149) (lf 14832853149)) (lf 9371630615761105649680)) (node (node (lf 52228882915351) (lf 1157559254183215118) (lf 52228882915351) (lf 52228882915351)) (node (lf 1630279) (lf 9002893891570336563214) (lf 1630279) (lf 1630279)) (node (lf 8389533773) (lf 747687706284572708) (lf 8389533773) (lf 8389533773)) (lf 7527082315773431414812)) (node (node (lf 1532079) (lf 945847192018108454) (lf 1532079) (lf 1532079)) (node (lf 5436465225) (lf 747678906970325012) (lf 5436465225) (lf 5436465225)) (node (lf 113643749955258445950943288) (lf 1044926381203193894) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 9150566932148176764958))) (node (node (node (lf 918828892453707908) (lf 9371864826031473524794) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424633258023) (lf 693631310174011404) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951430) (lf 97861501337622) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3424565) (lf 1108019656671527022) (lf 3424565) (lf 3424565))) (node (node (lf 47832447049751) (lf 9372081014206750490710) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341815) (lf 78070291808270) (lf 4228341815) (lf 4228341815)) (node (lf 17114587355) (lf 8560090975604278968346) (lf 17114587355) (lf 17114587355)) (lf 9372026932528314974224)) (node (node (lf 270365) (lf 141297177280532) (lf 270365) (lf 270365)) (node (lf 12101532535098593321030) (lf 945833995261329422) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1974385) (lf 9076689887159191650340) (lf 1974385) (lf 1974385)) (lf 8043681221830785957916)) (node (node (lf 11745419407) (lf 1157560356110778418) (lf 11745419407) (lf 11745419407)) (node (lf 14027399313) (lf 882786895791685652) (lf 14027399313) (lf 14027399313)) (node (lf 69277555056730) (lf 891810590136778802) (lf 69277555056730) (lf 69277555056730)) (lf 9372026945722454507560)))) (node (node (node (node (lf 13221666949) (lf 9150566939844758159404) (lf 13221666949) (lf 13221666949)) (node (lf 32439284441139) (lf 17247879242) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972254741) (lf 9002956945263654748180) (lf 48933972254741) (lf 48933972254741)) (node (lf 115457138711704186097745982) (lf 891820486546735172) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 14026940559) (lf 9371864833728054919240) (lf 14026940559) (lf 14026940559)) (node (lf 3825541145) (lf 7748371178268217606156) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 108859839004694) (lf 1794139) (lf 1794139)) (lf 3408225)) (node (node (lf 102815008776339) (lf 141296639590412) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564849) (lf 7748371179367729233934) (lf 1564849) (lf 1564849)) (node (lf 1810649) (lf 945840589646675994) (lf 1810649) (lf 1810649)) (lf 8855355973274968883224)) (node (node (lf 3691323431) (lf 738678859909857306) (lf 3691323431) (lf 3691323431)) (node (lf 1679437) (lf 1098959680723664916) (lf 1679437) (lf 1679437)) (node (lf 136905641074869) (lf 9076599816266155704358) (lf 136905641074869) (lf 136905641074869)) (lf 6862963501421172195358))) (node (node (node (lf 13490266257) (lf 9371864822732938641460) (lf 13490266257) (lf 13490266257)) (node (lf 64324987412501) (lf 135250735710318) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330671253) (lf 945840589646282774) (lf 121510330671253) (lf 121510330671253)) (node (lf 3482023) (lf 1098987168514785350) (lf 3482023) (lf 3482023))) (node (node (lf 46182978224149) (lf 9371927886321861476428) (lf 46182978224149) (lf 46182978224149)) (node (lf 11585104751533025091610) (lf 8560090967907697573900) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 122060489244826) (lf 8188182550) (lf 122060489244826) (lf 122060489244826)) (lf 3539321)) (node (node (lf 85837127663781805736280084) (lf 725164211931660302) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5100863557) (lf 801718803963985934) (lf 5100863557) (lf 5100863557)) (node (lf 65978214719528) (lf 84670583521306) (lf 65978214719528) (lf 65978214719528)) (lf 8043492070646436053020)) (node (node (lf 11879653543) (lf 1157552658589745188) (lf 11879653543) (lf 11879653543)) (node (lf 61028331806795) (lf 7231862348601457147924) (lf 61028331806795) (lf 61028331806795)) (node (lf 140204444672215) (lf 945847186716442662) (lf 140204444672215) (lf 140204444672215)) (lf 8043618172535514284062))) (node (node (node (lf 112709673787525) (lf 9150512902146787754038) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702859460773) (lf 9076437672385918910476) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441748167) (lf 801731996492808214) (lf 119311441748167) (lf 119311441748167)) (node (lf 3375389) (lf 1108000964973576266) (lf 3375389) (lf 3375389))) (node (node (lf 7822230220957885309074) (lf 9372062995410194464846) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8389107757) (lf 7305577264003856629774) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 7231871359099246788634) (lf 16980353229) (lf 16980353229)) (lf 9371648630159615164432)) (node (node (lf 34636696838159) (lf 141297176461332) (lf 34636696838159) (lf 34636696838159)) (node (lf 5839118407) (lf 7748524301755060109326) (lf 5839118407) (lf 5839118407)) (node (lf 8322416716) (lf 7305793448880598712356) (lf 8322416716) (lf 8322416716)) (lf 6863008536317934354460)) (node (node (lf 11879686309) (lf 1157559255793827878) (lf 11879686309) (lf 11879686309)) (node (lf 7583965257) (lf 9002758786880050085908) (lf 7583965257) (lf 7583965257)) (node (lf 136905775554793) (lf 9076897053841562697766) (lf 136905775554793) (lf 136905775554793)) (lf 9372026940224896368670))) (node (node (node (lf 43432789811215) (lf 9298086856935755857978) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802102669491) (lf 891789696731103244) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973401625) (lf 1107983372787269654) (lf 5973401625) (lf 5973401625)) (lf 3440961)) (node (node (lf 10330573028833030774804) (lf 9298276025712291807322) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8523341879) (lf 1098956382188781582) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 801725404254978074) (lf 14967038111) (lf 14967038111)) (lf 8043483061248158040088)) (node (node (lf 1319069) (lf 141298384551958) (lf 1319069) (lf 1319069)) (node (lf 128106595147973) (lf 1098956382189502478) (lf 128106595147973) (lf 128106595147973)) (node (lf 111225898279995991730552880) (lf 90167336058916) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 8043699236229295472668)) (node (node (lf 3288703017) (lf 1157540566109143108) (lf 3288703017) (lf 3288703017)) (node (lf 49483795300435) (lf 882786899012911124) (lf 49483795300435) (lf 49483795300435)) (node (lf 8389615733) (lf 945853783786209330) (lf 8389615733) (lf 8389615733)) (lf 8855247897879028072492)))) (node (node (node (node (lf 581647) (lf 9372026947921477763116) (lf 581647) (lf 581647)) (node (lf 102816619602099) (lf 17247977546) (lf 102816619602099) (lf 102816619602099)) (node (lf 102762974726248130400518164) (lf 9076843000750429503508) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140754602934462) (lf 1098986069003157572) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 14161191059) (lf 9298239987019668127816) (lf 14161191059) (lf 14161191059)) (node (lf 12416639145) (lf 7231871351402665394188) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694859) (lf 134148203823126) (lf 67626072694859) (lf 67626072694859)) (lf 3514795)) (node (node (lf 981886983952629915) (lf 1157522970164740108) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548449) (lf 6567788565847425204238) (lf 1548449) (lf 1548449)) (node (lf 1777873) (lf 1107970178647932954) (lf 1777873) (lf 1777873)) (lf 9371927857734559154200)) (node (node (lf 11678318759) (lf 1157532866709061658) (lf 11678318759) (lf 11678318759)) (node (lf 5167996941) (lf 6125012668180596998164) (lf 5167996941) (lf 5167996941)) (node (lf 136355885252788) (lf 8560172046994641551398) (lf 136355885252788) (lf 136355885252788)) (lf 6715425577628246376478))) (node (node (node (lf 109962438246532) (lf 8855419039062914973748) (lf 109962438246532) (lf 109962438246532)) (node (lf 93091568025198314593222676) (lf 1157560360539963508) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406036) (lf 1107970178647539734) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3383707) (lf 945864780781600838) (lf 3383707) (lf 3383707))) (node (node (lf 117108257235091) (lf 9298276018015710412876) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685107355) (lf 7748515293456293724172) (lf 12685107355) (lf 12685107355)) (node (lf 8389369941) (lf 6125057707475405668378) (lf 8389369941) (lf 8389369941)) (lf 3473789)) (node (node (lf 121506572230805) (lf 1157532865903755278) (lf 121506572230805) (lf 121506572230805)) (node (lf 112713432342661) (lf 9002812826777043746830) (lf 112713432342661) (lf 112713432342661)) (node (lf 136905372803241) (lf 6567788577942053109796) (lf 136905372803241) (lf 136905372803241)) (lf 9371657643955939688476)) (node (node (lf 15637749927) (lf 1157522971909570598) (lf 15637749927) (lf 15637749927)) (node (lf 61028197556239) (lf 8560027921910960783380) (lf 61028197556239) (lf 61028197556239)) (node (lf 139654621749462) (lf 1107976775717699622) (lf 139654621749462) (lf 139654621749462)) (lf 9371783745845017919518))) (node (node (node (lf 95118293049477) (lf 9371909859828724056118) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759956) (lf 6124985642184786214924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068499) (lf 945847186716147734) (lf 135804653068499) (lf 135804653068499)) (node (lf 3490077) (lf 134148204118090) (lf 3490077) (lf 3490077))) (node (node (lf 2080579607) (lf 9372026969911710318676) (lf 2080579607) (lf 2080579607)) (node (lf 12685107357) (lf 9076464695083194810382) (lf 12685107357) (lf 12685107357)) (node (lf 8523604059) (lf 747682207921127450) (lf 8523604059) (lf 8523604059)) (lf 9371720687753653223440)) (node (node (lf 86441664369572614550798350) (lf 1157532866306408468) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 13826064583) (lf 891790799732785166) (lf 13826064583) (lf 13826064583)) (node (lf 69826572574799) (lf 882795694300626980) (lf 69826572574799) (lf 69826572574799)) (lf 9371765730346996776988)) (node (node (lf 12684992653) (lf 1157533967831318578) (lf 12684992653) (lf 12684992653)) (node (lf 14027448525) (lf 801722102498869268) (lf 14027448525) (lf 14027448525)) (node (lf 136905641238713) (lf 882803388466102322) (lf 136905641238713) (lf 136905641238713)) (lf 8043681228427855724584))) (node (node (node (lf 113811198713999) (lf 8043744288718243676218) (lf 113811198713999) (lf 113811198713999)) (node (lf 135801968418983) (lf 76974001405964) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973286937) (lf 945863679390810134) (lf 5973286937) (lf 5973286937)) (lf 3547567)) (node (node (lf 32437673631771) (lf 9372063014101892137072) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325087) (lf 6567734522651896659982) (lf 12819325087) (lf 12819325087)) (node (lf 778329) (lf 8560172040397571784730) (lf 778329) (lf 778329)) (lf 7526983234382605828120)) (node (node (lf 29140078370853) (lf 108862456250390) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906183) (lf 1098956382592204814) (lf 128107668906183) (lf 128107668906183)) (node (lf 1153054011328954544) (lf 945846089083928612) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 8043735265026314502172)) (node (node (lf 7583703057) (lf 1157560357318737988) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 891794097462362132) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389566525) (lf 1107983372787466290) (lf 8389566525) (lf 8389566525)) (lf 9371846803936382615596))))) (node (node (node (node (node (lf 1220741) (lf 9371864818334892130348) (lf 1220741) (lf 1220741)) (node (lf 11879686313) (lf 141300532625478) (lf 11879686313) (lf 11879686313)) (node (lf 117661972979858) (lf 1044916484390338580) (lf 117661972979858) (lf 117661972979858)) (node (lf 69827243729007) (lf 9076743938051301589042) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1187857) (lf 9150566947541339553850) (lf 1187857) (lf 1187857)) (node (lf 1107986675685277862) (lf 7748326142271943819276) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14564384921) (lf 107760327360534) (lf 14564384921) (lf 14564384921)) (lf 3359055)) (node (node (lf 49481915793435) (lf 141302814277665) (lf 49481915793435) (lf 49481915793435)) (node (lf 17114325167) (lf 693632415322816526) (lf 17114325167) (lf 17114325167)) (node (lf 729121) (lf 891797393581326362) (lf 729121) (lf 729121)) (lf 9371720692151699734552)) (node (node (lf 95119098552453) (lf 115459526115350) (lf 95119098552453) (lf 95119098552453)) (node (lf 14564270277) (lf 801722100888027156) (lf 14564270277) (lf 14564270277)) (node (lf 68727329169461) (lf 90168141660196) (lf 68727329169461) (lf 68727329169461)) (lf 9298140883638609985564))) (node (node (node (lf 11342585989) (lf 9371909855430677545006) (lf 11342585989) (lf 11342585989)) (node (lf 102266796671155) (lf 141301338030162) (lf 102266796671155) (lf 102266796671155)) (node (lf 121510330785941) (lf 1107966880381845524) (lf 121510330785941) (lf 121510330785941)) (node (lf 1056881) (lf 9076743947946906239044) (lf 1056881) (lf 1056881))) (node (node (lf 1220629) (lf 9298113888429124780108) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 9002758782482003574796) (lf 16711622837) (lf 16711622837)) (node (lf 121510733439131) (lf 1098993765584617494) (lf 121510733439131) (lf 121510733439131)) (lf 3539313)) (node (node (lf 33537051025429) (lf 1157552656979132428) (lf 33537051025429) (lf 33537051025429)) (node (lf 1450145) (lf 8560036925811680657422) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 9076743924857162055706) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 6641539521041959993372)) (node (node (lf 10920724719606218145828) (lf 1157552657918656538) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 120960239378628) (lf 7748326146669990330388) (lf 120960239378628) (lf 120960239378628)) (node (lf 69827109511223) (lf 891803990651093030) (lf 69827109511223) (lf 69827109511223)) (lf 8043600158137004769310))) (node (node (node (lf 42333143965709) (lf 9371783759039157452854) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702859460787) (lf 639588114377064460) (lf 134702859460787) (lf 134702859460787)) (node (lf 65426781003847) (lf 891802890870751254) (lf 65426781003847) (lf 65426781003847)) (node (lf 3490065) (lf 108859839332422) (lf 3490065) (lf 3490065))) (node (node (lf 117108525703317) (lf 9150548944137946316878) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094124085) (lf 945832893065281548) (lf 4094124085) (lf 4094124085)) (node (lf 14832853205) (lf 7748371185964799000602) (lf 14832853205) (lf 14832853205)) (lf 3408255)) (node (node (lf 8117414157133615890572) (lf 1157540562485264398) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 112163609419908) (lf 7748515294555805351950) (lf 112163609419908) (lf 112163609419908)) (node (lf 131957033337000) (lf 747687705479266340) (lf 131957033337000) (lf 131957033337000)) (lf 8855211860285916020764)) (node (node (lf 8560118009301034123428) (lf 1157533967026012198) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122059751022790) (lf 6567788569145960087572) (lf 122059751022790) (lf 122059751022790)) (node (lf 2039929) (lf 9076743931454231822374) (lf 2039929) (lf 2039929)) (lf 8043735266125826129950))) (node (node (node (lf 918820095555379332) (lf 8043681238323460374586) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 34638307680295) (lf 8559955859918876213260) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568621101266) (lf 91267652698134) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3522857) (lf 1098993765584846930) (lf 3522857) (lf 3522857))) (node (node (lf 47832447000599) (lf 9150666042126304673878) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992669) (lf 801718802353143822) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 7305712378589747757082) (lf 8523603999) (lf 8523603999)) (lf 9371900831738748370960)) (node (node (lf 999903581619609742) (lf 141297177182228) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 57729259987013) (lf 1107963581578166286) (lf 57729259987013) (lf 57729259987013)) (node (lf 69276749652014) (lf 7748524313849688014884) (lf 69276749652014) (lf 69276749652014)) (lf 9297996768450533867548)) (node (node (lf 11879702695) (lf 1157552659529269298) (lf 11879702695) (lf 11879702695)) (node (lf 16174948557) (lf 9076599806370551054356) (lf 16174948557) (lf 16174948557)) (node (lf 69827377979451) (lf 891810587720859698) (lf 69827377979451) (lf 69827377979451)) (lf 8855419032465845207080)))) (node (node (node (node (lf 11074117765) (lf 8043744281021662281772) (lf 11074117765) (lf 11074117765)) (node (lf 16174686377) (lf 115459526115402) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158341) (lf 81372048343060) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975227999) (lf 891820485741428804) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10035389090458612408332) (lf 9298239979323086733370) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 8120639543) (lf 6567779557548658819084) (lf 8120639543) (lf 8120639543)) (node (lf 16711885001) (lf 108859033698326) (lf 16711885001) (lf 16711885001)) (lf 3539287)) (node (node (lf 102814874558611) (lf 1157503178955145228) (lf 102814874558611) (lf 102814874558611)) (node (lf 96718788214909369626001440) (lf 7231862345302922264590) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827025) (lf 9002902905366661087258) (lf 1827025) (lf 1827025)) (lf 8043618169236979400728)) (node (node (lf 98967590576260) (lf 141303753916438) (lf 98967590576260) (lf 98967590576260)) (node (lf 5235114059) (lf 945837291111366676) (lf 5235114059) (lf 5235114059)) (node (lf 68177573347380) (lf 801731998103519270) (lf 68177573347380) (lf 68177573347380)) (lf 9372080982320913285148))) (node (node (node (lf 13490266245) (lf 8043618184630142189620) (lf 13490266245) (lf 13490266245)) (node (lf 1482805) (lf 127554154348648) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 882790193923571734) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105585) (lf 1098986069406154820) (lf 2105585) (lf 2105585))) (node (node (lf 46732801187861) (lf 9371909871923351961676) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 7305712370893166362636) (lf 1531963) (lf 1531963)) (node (lf 999920078253867162) (lf 127551536955414) (lf 999920078253867162) (lf 999920078253867162)) (lf 3449251)) (node (node (lf 51129237020685) (lf 141296640409612) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613893) (lf 747675611656667150) (lf 1613893) (lf 1613893)) (node (lf 62129453998121) (lf 9076843004048964386842) (lf 62129453998121) (lf 62129453998121)) (lf 7526983236581629083676)) (node (node (lf 101716168335525) (lf 88521021800474) (lf 101716168335525) (lf 101716168335525)) (node (lf 120960037978252) (lf 693635714663006228) (lf 120960037978252) (lf 120960037978252)) (node (lf 69277286588470) (lf 9002902911963730853926) (lf 69277286588470) (lf 69277286588470)) (lf 7600896314765679738910))) (node (node (node (lf 41784394776589) (lf 8855355989767643299894) (lf 41784394776589) (lf 41784394776589)) (node (lf 101716973625493) (lf 7305550241306580729868) (lf 101716973625493) (lf 101716973625493)) (node (lf 65427317907479) (lf 1098968476816801814) (lf 65427317907479) (lf 65427317907479)) (node (lf 3473689) (lf 1044950569250865226) (lf 3473689) (lf 3473689))) (node (node (lf 117110136348821) (lf 9298140911126400680014) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074909) (lf 6051198666989325418510) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 9076536759274302636058) (lf 14832804045) (lf 14832804045)) (lf 5829873768000938803216)) (node (node (lf 34636696870927) (lf 1157560353694859278) (lf 34636696870927) (lf 34636696870927)) (node (lf 47834058006599) (lf 9076680867865308987406) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389533741) (lf 7305712384087305895972) (lf 8389533741) (lf 8389533741)) (lf 7822230220953321111580)) (node (node (lf 12483674284) (lf 1157540564095877158) (lf 12483674284) (lf 12483674284)) (node (lf 7583965263) (lf 7748380189865518874644) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955258445950812216) (lf 1098969576329035814) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 9298140884738121613342))) (node (node (node (lf 7527046286980976582788) (lf 7896134307331279798330) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 65424633258007) (lf 738667307118805004) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973401685) (lf 945853783786012694) (lf 5973401685) (lf 5973401685)) (lf 3359035)) (node (node (lf 1253401) (lf 9150666044325327929434) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 945833992576483342) (lf 4228341791) (lf 4228341791)) (node (lf 14967070879) (lf 801725403449671706) (lf 14967070879) (lf 14967070879)) (lf 9372080975723843518480)) (node (node (lf 270361) (lf 88521021014038) (lf 270361) (lf 270361)) (node (lf 12101532535098593321028) (lf 1044913186258354190) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7584211049) (lf 891802894360690724) (lf 7584211049) (lf 7584211049)) (lf 9371846795140289593372)) (node (node (lf 12819226767) (lf 141299190546482) (lf 12819226767) (lf 12819226767)) (node (lf 16174948497) (lf 7748515297854340235284) (lf 16174948497) (lf 16174948497)) (node (lf 68177976049722) (lf 9002902918560800620594) (lf 68177976049722) (lf 68177976049722)) (lf 9372080988917983051816)))) (node (node (node (node (lf 13221798021) (lf 9298140892434703007788) (lf 13221798021) (lf 13221798021)) (node (lf 3624304691) (lf 141303619682378) (lf 3624304691) (lf 3624304691)) (node (lf 51132995510293) (lf 9076743921558627172372) (lf 51132995510293) (lf 51132995510293)) (node (lf 115457138711701987074490430) (lf 945863679390859332) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 7674638256168252850316) (lf 9371873840927309676616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639529) (lf 9002749775282748817420) (lf 8120639529) (lf 8120639529)) (node (lf 51133398278219) (lf 115454224449558) (lf 51133398278219) (lf 51133398278219)) (lf 3440993)) (node (node (lf 120407194820755) (lf 725164211797442572) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564833) (lf 738668411596603406) (lf 1564833) (lf 1564833)) (node (lf 1810641) (lf 1044919782925221914) (lf 1810641) (lf 1810641)) (lf 9298077831044803428376)) (node (node (lf 29689901285415) (lf 747686059164614682) (lf 29689901285415) (lf 29689901285415)) (node (lf 5436448843) (lf 1107966880112623636) (lf 5436448843) (lf 5436448843)) (node (lf 139104664330421) (lf 7305793449980110340134) (lf 139104664330421) (lf 139104664330421)) (lf 7527046288075924013086))) (node (node (node (lf 13490266265) (lf 7822347327737772490804) (lf 13490266265) (lf 13490266265)) (node (lf 31339638464533) (lf 141303753916526) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 1044919782924828694) (lf 134704470204565) (lf 134704470204565)) (node (lf 3514795) (lf 1107994367903744070) (lf 3514795) (lf 3514795))) (node (node (lf 46182978256917) (lf 9150666036628746534988) (lf 46182978256917) (lf 46182978256917)) (node (lf 11585104750433446281242) (lf 9002812825677532119052) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6241869901) (lf 1108019656671526934) (lf 6241869901) (lf 6241869901)) (lf 3375485)) (node (node (lf 85837127663781805736280076) (lf 1157515273717448718) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5637734469) (lf 7748434229762512535566) (lf 5637734469) (lf 5637734469)) (node (lf 61579698176040) (lf 9076897047244492931098) (lf 61579698176040) (lf 61579698176040)) (lf 8855148809891132719132)) (node (node (lf 128104984289447) (lf 141298250924068) (lf 128104984289447) (lf 128104984289447)) (node (lf 61028197556295) (lf 7305649324896429572116) (lf 61028197556295) (lf 61028197556295)) (node (lf 140204444672183) (lf 1044926379994988582) (lf 140204444672183) (lf 140204444672183)) (lf 8855274911780210950174))) (node (node (node (lf 95118293082253) (lf 9371900852629469298742) (lf 95118293082253) (lf 95118293082253)) (node (lf 134702322458773) (lf 639588121087950860) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415315) (lf 882796790993436694) (lf 135804250415315) (lf 135804250415315)) (node (lf 3391773) (lf 115456908869706) (lf 3391773) (lf 3391773))) (node (node (lf 7822230218758660702340) (lf 9372081009808703979598) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8389107741) (lf 666610815142625294) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 7305658335394219212826) (lf 14832738461) (lf 14832738461)) (lf 6862900443329807499280)) (node (node (lf 52228882882575) (lf 725164212334313492) (lf 52228882882575) (lf 52228882882575)) (node (lf 47284235075655) (lf 891790798927478798) (lf 47284235075655) (lf 47284235075655)) (node (lf 8322416684) (lf 882795691884707876) (lf 8322416684) (lf 8322416684)) (lf 7527091322972686172188)) (node (node (lf 11879686285) (lf 1157560355305472038) (lf 11879686285) (lf 11879686285)) (node (lf 5436416017) (lf 9076545763175022510100) (lf 5436416017) (lf 5436416017)) (node (lf 136905775554745) (lf 1098969576731738150) (lf 136905775554745) (lf 136905775554745)) (lf 9372080983420424912926))) (node (node (node (lf 43433863553039) (lf 9371873833230728282170) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802102669479) (lf 76970780180492) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901717) (lf 97864722563094) (lf 8120901717) (lf 8120901717)) (lf 3473729)) (node (node (lf 12416393365) (lf 9372063002007264231514) (lf 12416393365) (lf 12416393365)) (node (lf 8523341855) (lf 1107963581577740302) (lf 8523341855) (lf 8523341855)) (node (lf 17114587343) (lf 7305793443383040573466) (lf 17114587343) (lf 17114587343)) (lf 8855139800492854706200)) (node (node (lf 1319065) (lf 141299189956630) (lf 1319065) (lf 1319065)) (node (lf 13490512069) (lf 1107963581578461198) (lf 13490512069) (lf 13490512069)) (node (lf 140753663492304) (lf 1107975676206071844) (lf 140753663492304) (lf 140753663492304)) (lf 8855355975473992138780)) (node (node (lf 3288702993) (lf 1157552660737228868) (lf 3288702993) (lf 3288702993)) (node (lf 5772050515) (lf 891794095046443028) (lf 5772050515) (lf 5772050515)) (node (lf 8389615709) (lf 1044932977064755250) (lf 8389615709) (lf 8389615709)) (lf 9371756731943835041836)))) (node (node (node (node (lf 319511) (lf 9372062976718496792620) (lf 319511) (lf 319511)) (node (lf 100617462112403) (lf 1044950573076250706) (lf 100617462112403) (lf 100617462112403)) (node (lf 119311307530437) (lf 1044916485598543892) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105473) (lf 1107993268392116292) (lf 2105473) (lf 2105473))) (node (node (lf 12013756563) (lf 9372026963314640552008) (lf 12013756563) (lf 12013756563)) (node (lf 12416639129) (lf 7305658327697637818380) (lf 12416639129) (lf 12416639129)) (node (lf 50033349713947) (lf 135247849668630) (lf 50033349713947) (lf 50033349713947)) (lf 3539297)) (node (node (lf 981886983818403986) (lf 882794047046451212) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2105533) (lf 7231871352502177021966) (lf 2105533) (lf 2105533)) (node (lf 2105561) (lf 84670583226394) (lf 2105561) (lf 2105561)) (lf 9298239960631389061144)) (node (node (lf 12215189671) (lf 88521021407258) (lf 12215189671) (lf 12215189671)) (node (lf 5436448781) (lf 6567734525950431543316) (lf 5436448781) (lf 5436448781)) (node (lf 138554908508340) (lf 882796793812254758) (lf 138554908508340) (lf 138554908508340)) (lf 6862999530218191224862))) (node (node (node (lf 109962438312068) (lf 9298140896832749518900) (lf 109962438312068) (lf 109962438312068)) (node (lf 101716973740197) (lf 141303619731572) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834291348) (lf 84670582833174) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3375377) (lf 9002956972751445442630) (lf 3375377) (lf 3375377))) (node (node (lf 99516339626131) (lf 9372062994310682837068) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819325107) (lf 882782500966400012) (lf 12819325107) (lf 12819325107)) (node (lf 6241820701) (lf 6567779565245240213530) (lf 6241820701) (lf 6241820701)) (lf 3506557)) (node (node (lf 121508719730843) (lf 891801246435426318) (lf 121508719730843) (lf 121508719730843)) (node (lf 117111478853765) (lf 9076599803072016171022) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789159081) (lf 7231871364596804927524) (lf 132506789159081) (lf 132506789159081)) (lf 8043537106642709839900)) (node (node (lf 11879653541) (lf 882796790993436705) (lf 11879653541) (lf 11879653541)) (node (lf 61028197523471) (lf 738671710131486740) (lf 61028197523471) (lf 61028197523471)) (node (lf 139654621749430) (lf 91267652993062) (lf 139654621749430) (lf 139654621749430)) (lf 8043681222930297585694))) (node (node (node (lf 112710479093893) (lf 8855419040162426601526) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424645268) (lf 6567707499954620760076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164807) (lf 1044926379994693654) (lf 135804116164807) (lf 135804116164807)) (node (lf 3359007) (lf 135247849963594) (lf 3359007) (lf 3359007))) (node (node (lf 30238650343447) (lf 9372081013107238862932) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091067) (lf 666610818363850766) (lf 16980091067) (lf 16980091067)) (node (lf 6376087583) (lf 9002758790178584969242) (lf 6376087583) (lf 6376087583)) (lf 7822230214356251344912)) (node (node (lf 105014032031887) (lf 1157533965818052628) (lf 105014032031887) (lf 105014032031887)) (node (lf 14362935495) (lf 945833992576909326) (lf 14362935495) (lf 14362935495)) (node (lf 69826572574767) (lf 9002893903664964468772) (lf 69826572574767) (lf 69826572574767)) (lf 7527109337371195686940)) (node (node (lf 846773498580074636) (lf 97861501337633) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448521) (lf 7748434233061047418900) (lf 14027448521) (lf 14027448521)) (node (lf 9445854497302812229816) (lf 7748515314347014651954) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 9371846801737359360040))) (node (node (node (lf 95668115996815) (lf 8855401027962940342330) (lf 95668115996815) (lf 95668115996815)) (node (lf 135802505322663) (lf 6051225687487578062860) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 1044942872669356054) (lf 8120901657) (lf 8120901657)) (lf 3424585)) (node (node (lf 50029859676187) (lf 9372081028500401651824) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292335) (lf 7231817309306648477710) (lf 12819292335) (lf 12819292335)) (node (lf 761945) (lf 882790196742488090) (lf 761945) (lf 761945)) (lf 8043492068447412797464)) (node (node (lf 2953117733) (lf 108860308766742) (lf 2953117733) (lf 2953117733)) (node (lf 14564270279) (lf 1107963581846962190) (lf 14564270279) (lf 14564270279)) (node (lf 2007157) (lf 9002956954059747770404) (lf 2007157) (lf 2007157)) (lf 9371900838335818137628)) (node (node (lf 11879702701) (lf 141300398506052) (lf 11879702701) (lf 11879702701)) (node (lf 118211795902611) (lf 9002902902068126203924) (lf 118211795902611) (lf 118211795902611)) (node (lf 114852675792889672658288700) (lf 97864722759730) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 7822338316140471222316))))))
set_option maxRecDepth 524288 in
private def p27436 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c3432086430c8a18c431986350cae193433b86991d6603ca063c6290c5a218c3158865018e160c41680610e1a0a643178861021e2124295847b07aa148c28c8329063e0ec40ef832f02f606141b787d90d0a07ec0d586390ccd031e314862d10c6018438682990c5e218408788490a5611ec1ea862b10ca187c29185190ba6153435888510c6a1a041b787f9065e0ec2030c0610c5218bc430862d10c6043c424852b08f618ac432861f06520c7c42b8f170f52029c06480c7105a1d7416882930ba6059435581df0c6205ec4904f1780c218a431688630c5621942c1882d01921ea242bc6290c5e21843158eb110c91fe602186290c5e21843168863021e2124295847b07aa187c14c85d30d5a18cc0b2816f0c861d7402b86e103fa023a0b2c0430c5218bc430862d10c6043c424852b08f618ac43281650a9a1b8402d88508f53147c195832501f10186314862f10c2043c315886500c20d2475e8eb080c318a442b85190a4618a431588650c5e218408788490a9a21441d880430c5a218c295851f06560c942a787f900b6018403186e10eba1ea414c82930e1a20b400180bb01f13c56316862b0b313c4604e885d801a000a0b2c62b0c52219416b84c50c5e21841ec81fd02e218b4431861f065605923d4c62b0c52219416b84c50c5e21841ec81fd02e218b4431861f0656160423b81658ba61aac35686310c66195c3218697026e022c28480fb02a201c40b287a8821f18a431788610c56219478986290c5e2184316886310ba14b43ec80350dc200dc386802f1e323c5c29185191e220ec419d8f15021e1fe4022875d1e370894001410f8c5218bc430862d10c614b43ec862b06520c7c0ef810f030a168278ac62b0c522194316886310ae1604317886106520c7c495854f0b421fe40c281de9e2318a4317886107b218b4431847f02de18ac4328043011e190432186450c6218cc31a86570c9a19dc34c80f31d661d740318eb09d6718ac31488650c3e14441958319098a0b5c2848137061e056407d8eb290bb18a431688630c5e218431588650a46147c28c854f0a9a1fe44288f1d1e363c541d8804300b6018c370875d02e207f426282d71e1a19043188657026e04e40538f11087611cc42e83ff1d853c76314862d1e32218a78dc6290c5a218c42b84770c5621942c0861f0ba61ac431a86630d5a18cc321862f10c21534428854f0ff2148c28c8329063e3c5c78683b103be0e240bd8a2b035616840c287d89e1b010c02d86e102e23c3278cc29705321f6401b870c9e2f07ec0fe87d9006a1b8278ac6290c5e2184315886506763c4e2a688509e2303ec314862d10c618bc430862b10ca187c291851f0a320cac18f80a7087e050c2bf875d0ba60494356854f0a9a18cc3fc88510c860ec402d86e11e1f07f4786c3d9011d3c2e2518a109e131aac783c6bb0d71043e315862910ca18b443188570b02043a329c6390ca53c16017800292d725ac2e489649e07131409c4f01813e000a77fcecb0d55211e0038002844b1464195831f108d043e49586290a320cac18f8225021e1d74423c14701320512087c6290a220cac18c810f108e3bfc4d680fd1d653bfe314851f06560c9418f809f0132097407c8969105a02a4386410f821e26b4092896901363bea112c003044a26b449586290a320c7c19581450eba04940038968844b18a4192831f1dfe25a400180091372097c416823113d60b0c1124eff8c5218bc430862b10ca0ca418f854f0ff23bf675a81de821f18a428f851906560c9408780a101321d7407c843d12d21c3405588569df70c7c18c82c49df328341db8a3a9def0e6c1c84ef58142000a779c23903053bc631484f70a4d3bbe312847309b61422776cee10271059618c851102c93bae08780029dcf142430986c30d252486335823c858f0a4c31282c70bd63b9a48fc91f12420cb22bec62f0af93ba626384c90695034e04c80d28ce719cc18745698ade15a2773c6131dbf3b7c1874ee58c721a7a771c6330d593b8628486570d761a5234dc17509ae018c0a246378c6e1a6c2844edf8ce21b0e36286c29b07360c24f8d789dbb1aec3354edb8a82178a76cc5410b313b5e0c282e104b53b56170820706593b4e1278ed1835e0632222c2d71d99110e22284430a113b3e362866e8c2f188430b4ecd8c46131418781390ce63b2e35d86569d9310ac2044ec783b60192762c09b00051a36362868c8d0f1b14343482984ae063a411c62f0c5618a441588290a9a208a761c5230a323b06001800b1d7f00141d84ebd86520c7c00b801103bd3aee1d983929d730ee41c94eb78016000a75ac013000525de13889769d67058c3d44eb18a9e1fe2757c40f07f13ab600a800281a30344755c0c30005041e09281069d5311041fd4ea786ea150a752c1a503013a8e3168629064a0c6414085be9d430e741c84757824a1d5a74fc0ad12d13a7609280b69d3709ac4c74e99813a000a74bc26d04353a5611982189d2708d410c4e91872a0e42747c5a911a93a36316862b0496166a745c3b707253a2600880029d0f0e641c84e858c5a18a422f85bc9d0702440414e818c5a18a42de845f1ce939fe0e9839d1cfb04940284e7b800a000a73cc4650b7939de2a8855311e139d600f8023130139ce01d8091075939c613e85be9cdf0ca41928199038d) (q (ReplayFast.packedGroup 6 0x6c49940899e4a18a4316862f11fa02e4390829908fe05bc0218329064a01c4002809101e61bb401c803b0c9a0e0431981c70c86076c04481f710393c9e051825c9e4b39d44ba4f2382de03d40478f218c9a1abc32140b9800a000c19583250a3e03e431586290c5e23fc31688fd0a32144418c8099013a02f405d80b902c623742d0878d0faa16044d680ff095e23ca770cee1026d3c7e14c85cf01ea3c763598efb8d3a19424f5c099000504e616b8138916b0274203480793d627541928319131a0a0440347df8c5e18a43ef852b11691f7e31786290fbe227a76ec6350c891dee362865e8e1b147c288809d08c9130600a834a82671dec315862d0b42093412b8007014e0adc314851106560ca418f8319088a074400181df013222a405d804300ce058c3868f0302d613042a68efb0e461e3c46f8479053203d4261864d1dba04ca260c62f0c5618a447f88dd0f1a1c84260847705ae0a6478bc0f50d7604e277dc2b70c5618a42a6878f01fa3bec4494f038c5e18ac31487d70a9a1f52776c1b103193a7e31686290b7a3a6e22083f693db001c76248958a3e14442338894917f0c9418c8280912b1c64317862d0c5222523bdc2b71e32030c416844486a70d4c19b44458c5e18ac31484450ef623fa45ac5310fd922be4fe839914311f7e29687de912b1f142a688fd104716a447547c58c5a18ac31489010b5223b23bdc55110411116317862908891c664f68e9b13ad11162a6855310390ade22280031046029c38c88950afe19bc02182b70a5218b431488bf0c56230430f851f0a220cac18c8099013a058c3e2816b11521dec26282d70272195c31886ab0ba6173423985a308ce22ba454c62d0c56030405f85a0904711143158003056e2254316851f0a32208c051859910da10ea411c895104620d618f832504b23c6238cc8230c52111431688bf064a0c7c14c8293051e1c6441a8061000602ec10f8258912b111444a8ec5116a208c314862b118218b445f851f0a320c9418f825f0f5210f441a8719115226e62c18e9e916b22542228f12912b18b431488bf0c5623044118325063e096c41a8583112a068c4dc862f1176153c0bf48958c5a18bc2a282b690db0e241a348638c5e18b40de8544900f09ac03047e183da0672222c8230c5218ac460862f11760ca418f8005088918e631c86488dcb160c05489688cdf0ca441186290c56230431788bb063e11160ef8806856f208c194831f1e2e077c00280030c5a18a445f862f11760adc3f0852d120e07ec14b831f0652208c78b81df008618ac460851106560c6400086e50cde029c04c89a71316058c3e2814b088a1dec02b80b9007119be3168629117e18bc45d82b70fc214b44f38823136a0c9418f896504b219ba372c0010c5a18a445f862f11760adc3f0852d10463c5c18f832903be1464288832b0632026c04f8143134e262c0b1886d00cd0ade4118f17063e0ca40ef86290c5a22fc31788bb0a220cac18c800500060adc44a852b0dca269c43189e701361ea44c58163007621b63e2809102922522431c6e50c5a18a445f862f11763c5c4118329064a0adc44a852b120e0f5423d831f03be001400180430c56230430f851106560c64109886304b202ec05380c3017e00ec454877b1316058c04884bf05ae3bb43e281571291218e411831f06523c5c0ef804310c618b431488bf0c5e22ec15b88950a5628ac48389b508f60014001862b1182187c41a85a105a20a4c11885d312ca1aac06086310ef6195c78146e5904618b431488bf0c5e22ec78b8329064a0adc44a852b136a0c7c0ef80050006026404f896504b2279c337c23110690ade18f83291046077c00286290006010c431862d117e18ac460862f1176187c28c832b064a0c6401a80370dca019c38c817103fa0f64047847f053218fc321863d0c6619bc32686ad01ea173c05385a3028603ec04f8eeb02220964142886d116a20d403082cd042a17a415b48238c5218ac460862f1176201c0ed88229e3318b4315859a9e27028c0014edd8d5e1962411c17b0c5a18a445f862b118218bc45d851906560c7c411852b0a5a22543f080350dca3c4c0b88f17030a20d41688f19028e1dec14980370e3211fc05480f5047a3b743254f198c5a18a445f82930c562304168862f117614b43f0852b112a029c11e866b0c62192c01b871908fe03d278bc6290c5e22ec315880711813c4e314862d117e18bc45d88230a5a1f8431588c10b0620d40c288078a9e201a786c62f0c5a06cc2a24eb384da0182411c62d104618bc0e185449d63085c2d483f6904718a431788bb0c5623042a788070392208c5148a130ac20e3a490c0a10879218e3168629117e18ac4608325063e15fc2c18581106a22a412f80a7019e03243bd871902da131416b813908fe0a6442bc0f50d77195c35d864a90a318d4350484990da17a445a482d86520c7c0018189103f00140ef47f98c5e18b42a280370a851f66317862d145626e43aec1c30a951c36317862d0c5618a448088fd103e153402d88be8dc318b431485be8c83174c1b786b10d461a020b2c00f0005043e1948325038e031e004800280c318bc315862910ca218475886290c5e218431588651e2618a4316886300c21c3414c816f021e212423d862f10c20f54063804300c6016c3ae86e103fa) (ReplayFast.packedGroup 6 0x29c42081350cb218cc336823d02f6077c44843a98c5e18a428c851106560c641d441338c5218bc28c851106560c6409983a981f6058c3ea80ff096223ca099c6290c5a18bc47e84770c5623fc2c082d7098a05b404485230a3e146419583250c961c8407c80a7026a1964319868b083a0cbc1d482b702660e8c495464b88ee05b414c80ab0c951ae628f851106ba1192344c16d0c97215c09a41a785ae13142ff8f090b9d02e60d386290c5e022418f83290172077c40e81d312e102e632580b90c621a2431586290c5e23fc26280890c5a23f429185190d720ec4197833b11ba160423b87df08391ae605c8631113e002431786290c5623fc31688fd0a3e1464192831f0d7215fc2c18841135a029c4dcc43d1e2609724d6c6290c5e18ac47f862d11fa1ae42c18841017218c444f80091d56255235cc0b90c621ae432b862b0c5218bc47f82d7098a187c2ff89ad0c5618a431788ff05ae13140b68089063e0c6409b892b01f63a341628f2b123926b615b839d1309227e15b862b0c5218bc47f862d11fa23742c08477113e1a2432b84c502da04e41d1841c913f18bc31487df815626b2325c0090c5618a431788ff011218b447e85230a32227c32588dd0b020d241d882b7066211144fd85a1030a1f7a48ac445056d192e314862f0c961f7c48a8841015226b6390832b064a029c28f80f88fbf18bc314862d11fa1f7c2a5898a922b02242918519030a2246222866b875a19ba325c00902f602e4318866b0c5618a431788ff05ae18b447e823d1082192c0d881c312aa030c087464b8c5e18b401f87df0a9603244b2423d8b060a4c11e40b98c5218bc0b6862d11fa192c05c872108fe0a6407940b98c5218bc05c88410a3e0cac19280f9017702ec423463d8a3e0cac19280bd01f102e6314862d0c5e23f432580b90e42147c195832501f218ac314862f11fe18b447e8583045e263400385a1047702f400141a78112245205cc29302da11fc05480f0811318ac314862f11fe18b447e804301721c840b7847f0532069c42080891e6a022400286290c5e3bfc3ea80b90e4205bc28c832b063e26b40a180fb1dd608ec00188910d6e0444177863d11e6197c26f815a935b022431586290c5e23fc31688fd034e21042c18005000622a44c6423b8c5618a431788ff0c5a23f40d388410b060b44002861f1dd6000c448811111e612e42f485fe811318ac314862f11fe18b447e81a71082160c0028eff0faa02e4390829908fe010c30f83250632037c0308089050a168c2e786ab0c62195c411878d047604ec00180a10b3626e2411c16f098a02a409c423b8c5218b431788fd01721c8414c847f0c3e18ac47f81a71082160c77f87d501be0184192831901120a142d185cf0d5618c435c866b05a2001428c832b063e050c053823b000622a406089ad11ba12f42ff82b11e590226317862901721c8477f87d501c223ac00280890a3e14447a18f1308cd069e314862f1d8a001405c8721034e02247a18f291d1a000c051821f1e5e208c0304f29834e0014314862f1dfe1f5405c87211e8a000c10f8f2913193d160d38ec5000a18a4317862b11fe18b447e851f0a32160446e8f13087925ae4b589689e8718b43148e709d8b069c0028ec49e833c940014f3f8c9e3c7e35186628c6b001478f41a79e7e00140448325063e067c0d3857f0c6a096478fc1db03153c5e0b78f168c6b18a4316862f11fa02e4390847f02de187c1928319014e3c7a0d3c6290c5e3cfc3f68089032218b447e80b90e420a6423f816f064a0c7c12e825b014e05ec07a864f03b618d440e866303ea069a79fc3251e7e022418f81b104b53cfe79f80a7034608bc314862f1dfe1f5431688fd01721c8423f816f0c3e0c9418c857f04ae3d0406f80611e3f0a142d18f1e9e8306044b84f3f81120c9418f81b104b1208e314862d0c5e23f428f8511131e119c4114f3d8c5a18ac21485989e771abc3264eff9dfe39ec798c51106560c6404f81629dff0c9418c8f31050a39ec314862f0632144419581631e7203ec2d1862d11fa02e4390829908fe05bc021862b11fe187c79980a10f1a26e426282d70afe04dc77f85ce9e7300344f54f318c5218b42df8f30937318ac314862f11fe18b447e851f0a320c9418f825d087a26e2798c0611e6239ea79ac78d098a02a409c86bb01e119d633a830e9e6318a4316862f11fa147c288832b06323cc42d488eb08ce02840b14f318c5218bc05c87210a3e144479a80a1131e119c7984f358a220cac18c81629e671464195831f0216050a796c2c511213cae158889081130014314862f01721c84288832b064a0c7c18c808900063cac7998f351e6e3cb412e4f378c5e18b431586290a3e144419283191d1a0a042cc806101ce23ac1ff86e108cd3cd6795862f0c5a18ac31488410b3618ac314862f11fe18b447e85830a320cac18f8f349e6718a431780b90e42022400280031e5618ac47f862d11fa1464195831f1e5e21042c18f331e6b25a440380a9013e050c3c64f3381720224314862f0e4200140018f2b1e5e3c62798c0e711d53cbe31786290a220cac192831f06320964796c21f013e01840b180df0fa93cae31786290a220cac19283190132026c0b182810faa3ca606f80609e4b0c9418f825b0136097a4dcc8dd13722102044c9750112))) (q (ReplayFast.packedGroup 6 0x146418f802b047a192c0a3878f0cc61c8c14c847f0ba61ab435786430b9a05b4044862b0c520ca418f86ef007207f41ec81c30899198e3fc810e8c97043c31586290c961fe4391464b8086043c294857f0c5618a431689010112187c0b7829908fe174c35686af0c86192c78786ee8c9718b4087823d0c5e173601a854482b711ac476402d8c5a056a015c10f0a521bb42bf862b0c5218b448080890c5e187c1958519063e00040028f19028e1e3c0b6802d1142152c1ea847b0056009c39186ef053207f42e986ad0d5e190c0478045105a2082016c62b0c520c7c3768519065600140a3878f02da002408785290afe18b448080890c3e0ca401680290e461bbc14c847f03fa0f642e986ad0d5e190c226c08f008a077c4104443867e3c521b2c62d0c5216f211ec62d021e056e3178542821f0c7c37685190656043c0a3814301f615fc31586290c5a2404044861f0a3e1444192800500063bac0508f330222027c44987d711f203e42d482ef02d6137c39185a3053211fc2e785990d5210ec362832f0cbe19040ad88a101c20ddc3f6410f888618a431587d510861e3c376862d12020224291851f0a321f7c14c847f021e14ac29688a10fde0e2c0178035047a1bbc02181fd07b23c8c05588df0876000c192831f01460194097c18504b1043e31586290fbe110c3c786ed0656144418c89650b9a02ac46f810f000a000c050840102c6269c47c80ff0fad043e331862b0c5218b448087df08fe0a643c7816d0afe187c2e986b30d3a194407986ad0d5e1a5c37684430b9a27dc4b287d51086148c28f8511064a0c7c11e864b124e0e2c50280a1025e22841b28509089a043c47681b108d639c412c46638c5618a431689010afe1f7c14c847f0c3e174c35886a30cc61bb422185cd13ee1f5442180890a461464192831f0fde07ec0d5817b04b2028c73d8927103b0e8c1d888c08fbf18ac31486ed09870cac28f83250985173631586290a3e146421d878d11bd110e314862b0dda15fc31689010112187c195851f064a0cbc22188a10c820a64261c0f90e45110e314862b0f1e18ac314862d1202110c227c29705321fbc01b872288870ddc79e86ed0afe18ac314862d1202022430f851f0a221734391847f088614b43f780350dde07f41ec881d0b9e168c23188ed089e230419d88df0156258c3ef895e889f05b42618047011e1924322867d0d461a7c3278509089e03ca40ec08907b207f431586290c5a240423f816d0d5a1acc357869d0c86194404780f5008e02ac460833b11bd110e31586290c5a24042e6872308fe0ddc79e816d0dda15fc044861f0a3e14444b28a210ba602ac35686b311be1abc34e833b0d2e194446080f307a6130c22187ed88ca23b22e6c3771e7a05b42bf862b0c5218b448080890c3e00cc01b86ef0fde07f41ec852d144228143ef85cd0d5a1664357833b0c862304023808e8fbf18ac314851f0a22168c223846311d919061ea852b08f619023eac62d0c561f46117859a8f8b3bd40a147bd8c5618a4044855111811e364b289f7082228823b4ca211316112447646ed8c5618b43764721881a0ce232bc8650b86195a376c59b01a216622d4c62b0c5218b4480851f0a220c9418c8467050a23b403085a901da263a355c1ed010908f628c8523047a2242345c0890c5618a42a780450f1d1a260058377068d195e31586290f8a195c476466f9d3e19b620685988753026475a423d87520ca418f823d0cd7026477e465d8d3a197211ec3a90a46147c28c851106560c9411e8e8d0cd622fc03086e10d12000c050866d01f2119c33783b10d1606141bb803e8d1718b431585a106760d7a344c1891e3119b605088948cd708f4316862b0b3606140e4c1c90339195e073898e87530ea40e589150a4614641d6441d883a1e243b481030e79107620e87bd01fe222a1d4c51106560c640b183a88c97249c4d3812512c918ce19d83b08c630c9407c803a883b040407e87d08753148c28c83ad056e146418f832b028a022431586290a9a1074781878f01fa224a1cfc56f011108f6194831f03bd02e61bb803a81130c7c0448519065618a431780b90f1a051c0038f1a826718b431580cb019a168205cc0890a461464335863102da18ac314862f11fe131416b813311ba0ea41cf8137047a1c8431688fd08fe0a6434480a9108202e4044852306560ca418f804700961bb440e809703be00240c280030fc23cda318c62b0c5218bc47f84c505ae04cc46e83a9047a1c8431688fd08fe0a6434480a91082029c28f8519064a0c7c21e843f04ba11160058f12873f0e7c314862f0c5623fc26282d7026623741d4823d0e4218b447e847f05321a24053851f0a3215fc21f83250152210418f800b13710e7e32b86310d561a54314862f0266237411e87210c5623fc26282d7075218b447e847f05321a2405488410112187c291851906520c9418f83190ba6173c1d682b7088a077c0c287ed0a620cdc1cf892b123e3a34214891d1d6224921cfc0890c5e18a409988dd0752146429183ad056e107418f8329088a077c00485a30c5a23f411e872108fe02e431588ff098a05b430f851f0a220e7c00185090142113c23388ea883b26841ce8918847b0ea431586290c5e23fc16b84c502da022431688fd0a46147c28c832b06520c9418f80f90192) (q (ReplayFast.packedGroup 6 0x1bc009817b00520d34015862b0c5218b448080890c3e0ca418c88a107aa14ac23d836d0fb21a0c34e86a501da252408786ef007a07f40d8857513a2078c226410f81da18ac31488a100de004c19585230652025c0ad810f00260d241a3805b01a2063a087c0890c5618a431689010a5600ac28f851913ee10e408788de82b701bc098c0131d31043e044862b0c5218b4480852b081e3a6451040ed8c5e18b43ae406f82f600a4015862b0c5218b448080890c5e0cac291851f0a320ca4192831f00de1bbc04b8009021e228429587d902621d74076413186920d1c21e805b00063c9c0c7410f805618ac314862d120202241bb8381006a03b43f7852d145501be014802b0c5618a4316890101120cac28f8519063e01bc0a3878f021e0ddc1c0843f01da237c5158969125602bc296804510861fbc0c28820821f0cac00480870a3e18c2037c08907b207f40b88029069a18ac314862d1202010c04786490c8a19f4351869f0d0a193c03788a10a5611ec1b6406f805200ac31586290c5a2404044861f0656147c28c851106320ddc1c0843f11be11dc03780ed129a28ac4fd852d082e1fbc28480370e460a6408780f281db18ac314862d120200ac28f8519087e237c03784130b8627d44fb85c91d0a27f2037c96912ba25ac2078e8512c5015e23f83d903fa05c4295808f06de192433e8684805318ac314862d1202022419585230a3e1464288831f063200a4294852b0a5a22843f781fb071600dc01a802f0e461bbc0b7829908fe0f6402b808f1e46191c3248645014e1a7433e86a30cf21a7c32780f302ce1f5c07088ed08ca03b43e280a7005618ac3148325063e1e3c05580a911be210c19d825f030a01ba076c62b0c52144418c832b02ce1f5c053861f0a320c7c487814702aa055c3c7830f0262142202bc6290c5602243168901005214ac450852d0fde00d437780370e4600bc291851f0a520e2c1958519063e010c02b80ed014e051c3c78045015220840c2884281db010c31586290c5a24040158f1b0f1e1a2c02388211182061419d884302b6237c2c2896880af010c04486290c5618b448080290a56228429687ef006a1bbc01b8723005e148c28f8529071600ac1948325038e015c03b80ed1e82056e06b822501b503b6315862906762304023878f0182000a03bc02b0c5618a43168901064a0c7c4b5896904be25647a188430466256a02bc02b0c5618a41958519064a0c7c053814704be1e3c0548842805318ac314862d120203b422780ed03f6056c1c483cb0c5218ac01486ef02e2015c34e8647011a023c0d486a70cfa199c35086a30d62194431689010c3e01dc3f7803703861c8c23f80f50ba6029c20c41a98086022431586290c3e148c28c85750b9a20744f84077808618ac31485230a320ca418f81ab02f60ec40ef88c10092208202bc6290c5600a437780ed02b607ec31689010cca01dc0c881bd0fde0a5c0d4402981da056c1c481fb005618ac314862d12020cac29183290052025c01a803300861fbc391829702de11fc281864111be1ef441080570f1e000c055850101ea0b3c32888430d3a3c94332817b03551906015851f0a3210fc74c84388a0718ac314862d120211fc021802b0a3e146402d8059000620843c782d30a02237c21f809d0871140605584bf1e2d0f2e015862b0c5218b448080890656148c28f85190652140c28083d907a61bbc4608097006a00cc02d805900861fbc39188210f1e0a5c1698f170156192a0adc0ed03f6022431586290c3e148c2888949140a17340ad8575079e0f2a0adc5230a3e03b41c5800b0c5618a435086a302b6190439146a992ca097c11c88428c830cac28f83250d5203e20adc64f0d62241c502862b0c5218b4480861f0a3e144414c847f0ba203cc2d1845102b507ee044862b0c5207ec0fe87ef006a1bba2e6c62b0c52148c28883bf07970f2c46b45c3805618ac314851f0a320cbc20d85cc80ef148c2888329063201da20cc02b0c5618a431689010a3e1464192831f04be10fc421858511bd03b63158629114200ac19585110632059c3eb86ad0e4603b451589490832262a076c6290c561ab439188a10c5e18b42a581bd038603b42e188470c5618a43168901053200ac044861f0a3e1464192831f04be210c376864112d20cbc05685cc8b8718a431586ad0e46144418c832b02ce1f5c450802b0faa1f62076c62b0c52144418c832b02ce1f5c0158f250b86210c07686ed0fab25c420c893681db00ac28f8511100e2634051846501d91bb631586290a220c6419581670fae08e44aa89310833055c20c46ad8c5618a428883190656059c3eb862f0c5a147c19280f9000e1aa42a581bd0b86000a076c62d0c5618a4192831911da03b443285bd0511170e3168629064a0c6404e809b0e1a0a042e185a88d5318ac314851106320cac0b387d71292262c331c14913d6269a20cc16b0c5618a4316890108f6022429583d50056187c28f85190a220a6407088ed08d6168c2e886ad0d621acc35786a30d3a1a5c34086510a120dbc07a8419065e192e05385cd887e237a03bc3cb03e601da226c1f3105501de315862911ae022441585610c5618a446b882b00ee252a11ec69d0c8d022e0fe83d90115043e0b381570fad00ae08785290dda15fc31586290c5a2404317861f0656) (ReplayFast.packedGroup 6 0xef41df8a008ddb271c13889808d63111c51346ad940e111c51146a987722852351c05303bd1a863508f0b13491a86250849d13411a7628c851109621a5e05084aa8d1718bc315808911e2179c44246858c5e18ac04485e511a51a0e31586291192232c2f288c28ac318ac31485610a02220c2f288808d03127c461467f8c0e17c2333c4a30725158631586290ac221f2331c4a107f51946317862d113223bc29887e68c8f008c323464d86320c94141862b1476274c51b89e9144609b4223806110b617941fd464b8c961944505464b8c9a192a2afc62f0c52157c412465f90a6169c46346578c5e18b447385a710b11946501844b130119362238451131118fe31f89750e3209bc4de45038c5e18b431585028c972894224898e8c93008c4eb4647804225d2322c6071d651906130821a8c7f1c6413689768c63286450086290a3e14444c2846b08a2209a2e6c02313a5170e135821a8ad7181c2b545a988a2262a2bac5110a3e11ac31786291476290c5068ef9132611442afc8cb0abe23122b1ca3d144a3cf44fe456191c6179c472450391f61fac298889c8a0317ac2f480288987113c46885e7119d113e315862910e221dc2f28874889b0e644ce44198046276a1f6c36706690f563fd85e7102d0f4e1ce892e8797158c2b0808886df128c1c8436d916622c42a78802867f05b4055829501e9033606682e701d9096e10480968477159c29685ae83f70bac30141c787ca132429341a98c4e15d20a3c3ed012d044631582a70b26177a076c175028d036e051840a81ab002c43640bb81b6000406a402b853e00aa03bc50b0a1e0eb2039c48309e20f7c29340338a7614f401e403180260632016c09d085a1022015c48701f100a6314862b005a1c8c3d486290c5600b43918029005618b4480832b0a220c6400380bb0006210c05e809b0132237c0b18585100e07b40ce803100fd00b601480710c5618a431689010112187c1958511063205bc14c847f00e603d4328864d0d3a1abc3598643005a001c001809d013602640b187d70b52168c2e8852b0a5a22843f781fb006a1bbc1ec808c805b00b4015803312d2000c004841880e700b4015862b0c520cac28f8519063e029c21f8077028e01ca03bc005005201c4315862901120cac28c831f0122000c377807702e207f41ec808d0f1e18fc0a18eeb1e66044436280fb11261f5c47c865f05de137c0ae4077805a00ac31586290a3e146421f88df006602ac26140338c5618a4015851f005a146421f88df0c5a2404192831f12d225742c2840f10863c9c4b1402d80660e240168033805201c4015862b0c5218b4480808906561464192831f0066237c23b80770a5614b445087ef006a00bc01b81fb00061bbc391817107b2023414c86450d46193c07a80a7015a02ac421878f04ba027c0a1407780ee18ac3148a0501da259400a81c7000503b6314862b0066237c3168901005628ac2c28843064a0c7c053841301da097451080171e2500ce03b81a9006608ec0768017000508ee03b81a91d5a00ce502862b0c5200cc4b281c7813a1c343b44033805628ac31586290a3e1464192831f014e10f40518032835300a4038802b0c5618a431689010112147c28c852b0a5a22843f7833b067e00d40fd80371182000c377872307a605c414c847f011a1924322867d0d461a7c32780f5014e10f41ff840111da23e425b8eee821f0eb41a240778016000c005807706ee00ac28f85190146026c21e834880ef022431586290c5a24041bb88a10a5600ac28f85190476005c1a4800300ee0ea44904077811218ac314862d12022284295831f06320b144d389e70c5618a444982b1146101ce46f80ab0f1d00ce12e89e7046a210a014c62b0c5218b44808089005201cc019806f129214ac1bb88a080df18bc3168ea6806700ac039894d00661064003806f005601cc4a680331d321062037c073127a00ac4a6862b0c52147c28c806f128d01ce014810f0702043c0198029005618ac314862d1202022428f851906520c9418f807304be03b4421852d0fde071c1bb803700ee10fc39180ad11bd01ce0878033005218ac314862d120202241958511063206a429687ef006a00dc377872302ce1f5c03980751056235c73783590cad08ee0158a2b136a18ac3148325063e096c4f38233108506a631586290656144418c800702ce262c33187d6821f00cc014834d0c5618a43168901011222841ea852b08f60db434086a30c9e00b448380ed014e043c391829901e9043e314862b021e210c01980890c5a2404450852b005a03b448383d508f600a41a6836d0cfe1abc34b861f0656144418c80c9018a059c4c588df0f1e1f5c0ab84bf0a11043e044862b0c5218b448088a10a5600b401980ed000e029c483802b14560f5423d8029069a0db434086a30c9e0a4c2c280f511be08ec39140ed805628ac4da862b0c520c9418f86a880df10e420788de806701bc053817b0c5618a43168901011203b40fd810f006a00cc3f787230a5a0a5c0ad816f08fe3cfc07a410f81da00a41bb83cb03f601bc00980a70c5618a4316890101121bbc087852d0fde00dc391829908fe3c8c021862b0c52148c28c8f1b07621e3c02388c082b70a5c0d5410f805203b41c0894900de18ac314832b0a220c640b3898b0fae05241d489a681db)))) (q (q (ReplayFast.packedGroup 6 0xe54206834a90b30e641c74857890a177a42ac233042d214e15782610459210e1bb835e9083008c6854829802e0744414882d8346062a415c2610346067a414c3950aa20d1c1b18536904f17242c648258c8e06c412a819d033e0bfc19648218012062a40ec1b1033d203e0d8819c900f06c40c547f987321fbe24f83908fdb094476847eb87660e3a3f4c235042d094e129818e8fcf06b40ce47e5801e1f8e1d2834a8fbf0c040b347dd804231323ecc22f0b391f5e1cc841106711f5613081a08f8b19e43dec3930d271104349478f893e3aec1ae476986ee0d123aec1a303391c8e1ae86ef86c60cd2376c231042d1b160f081a08d630d8c1d9835c8d5f10441fb46ad8c6e1b22354c02118a91a7e6cb869b8042315a34cc5f30ada155234ac01706951a4e1d983608d230e6419c4685813e08aa341c017031d04ee04c813b023d1a061ce838e8cfb0064593467b845e060a33cc49f07f519de21b84c0858f0bc416341a78c46069a338c16d1d990cfe23c833e8caf195c044413982da04e2334c2a31da918563168eda8ba718942e945d18c4a174209bc16d026d04d60b681348c27188430946118c4218522e7c6210c2105c631285ce811f05c404740f582de03d2078c16f01e103ce0b780f28bff188c2ff40258d8a0092330c6c50d21142634f85088cbf1a64284464d8d2a142231dc6930a110c3e33c830e82bb19dc18740258c760092066c16b02b902360b8808c80bb017406641fb8c5607ea12dc17904b5051e0bc81468c97005c1a44649802620a2045c1710115191e0048eec8c8b003c763463f85463b5a318c0131da5050e0ba8142812f05e404b414182ea05020a2c1750289059e0b9816682c705cc0b1457b8c5e15ea2bcc62f0af115de317857681f305dc07c45e38c5a178a2f0c62d0bc1177e31685de8c3b18a430e461b8c52186a30cc6290c31180e31586028c0318ac300402b82ee00aa173c2e70d35173635786608abf0c3c2848ee50cf512be338830e88330c3c33e867a8797024403f432b893a0e4a141c32b10c6106414183cb1d02271a20cc32b10c6191a141c32b10c6106428884af0a460f1c28f8282895f0f2c051862d065618bc2a28f050a850a0e23582830b99113e362866885070c6419282830c9218fc2278061076e181c50e4463843627921e5c4af079510665068a071416181c505832506320a24376806087970f2c5068a071416181c28f851108c6280c3148519140212ac24e864b11c90f2e288862d0c52147c73c832b10c6147c28884630a3212ac29183c70832144429183c70eba17341e5855e8b5307b42bac1bd03391066326841906320c9414186ef0aea0edc50c864513c515d628f851108c6192c34143cb80461bba195c575079639d44e3862d0c52148c2888a0d0e460f1c7a185bf13ba098419589410b5228022bac3cb0c5a18a428f85111cf21c8a1e5ce750a4614441e58575078e197c751863106570cac288831903da1aac0ce808302c602843d4465f8c5e14642888f4313a627444ed89cb0ade0edc3b48685058612c446646318042007449945ab8562086a2d4c6a9043614041c94575879612be31686290a3e144473c43cb879639d44ed84af0f1e00744a9455f8a4614441e38a1d1df218c2257ce750796276c2918511078e147c5218a1d095e3be4051855f045a11ac4c9857508a220940cc86ac895f0f2c52185a91cea276c2918511078e147c23185ab0fae1ac42578631089e066416186ac8c63144428c84ad0a3e118c50e8a270d621a044d845ab8a3e14442318523078e07b450e86b11df212ba2d4c3cb1475158624a8392889f16ac31686290cbd0e7e303839e879715841e58e750a4614441e387c50b521ef43c787d7089e1a7431847bd8b5239d41e585610a4614441e387c5063e0c6416280a10f1e1f5c318c631003a2522318c6310c5a18a404488d50a5a14ac3f28f05112d16a673a83cb0ac2148c28883c70f8a147c051855f08d61ef43eb87690faa15bc2d48a2c8faf1aa41db89448fab18ac31488c910de179c46547c58c5a18a4291851f13a2275c4e58607076e022446a85c90a56275444b8f3d0715158673a89d30f8a1e3c2b047c58796028c73a89d30a46147c28883c7142a11ac20584950f7a3ae44a547bd83da020c0ce87a9804e000a2afc0a30a3e146428882c3096211ac20543cb9cea148c28f85190a22118c1e5855e8c63181c318478f864a0c6414284c287970f1c25586ef0c960f2a318c01d129d0f2e2918511078e1a0c35483cb076e251450c81ed0c0e18c2377c5190a2212ac28f84630dde272c1db86828ac300744a5455f8a321444255851f08c618bc3158a230abe28542b0849d03962384471854f101d130e0f681a0889f113c28084c28ed30224317862b0ed1130e315862909851da643985e711a51d7619283190586027c3ae4723940e282c5028a0d0e46181c044475d851208b22d5c62d0c5216ac74780608b5716942d588548e4715bc503470d8b9216c2356c62f0c5a18ac314886f118a232c46388c90fc614b42f38a308cbf197c465455f8d5a28da257c55f095e28ea358ca0d0d62290a377c70d13ad194631686508d531bbc3548a068e3314b451846518ca21fa429587dc895f18ac31485190a22232c46486830bce12bc161886e8e1b271c22389ce8ddf) (q (ReplayFast.packedGroup 6 0xcbc50a8585142615bc024857f066e22fc299858103460e2a2c2c06f13e6261478689b30c5e18b42a183630a8a068c315817f03020cd419b822f0aa2154c20685a111f6161450b405f8a46146402f83ac8d73222407e87868ca3027c0904609858612c420445b1813a3b22298c54f114914be2a787f286db18bc315836c8a070ca4192831f06320e741cc891e896f127c1fc438b9426285c4f9862f0c5a18ac291851f0a3223ec28185c9071628647428a110872103c46d447b881a0cca226c52f02fd0fd6044854d00510f4622583fa85a728dc7428a2280930a0c1b1804905a623d450e42d3943a0e5402e88d307a5087613084c2825f09bc2d84113872a1a2402e410d801206c401f40cd8012201a02eca1d073227fa024c3630c5a18ac40a8089009217942fa805d019a043408983910b32285a089c62f0a4614641d388b1011218b4314840d138e16f445585a5067227f2086c10f02260434206832f1e7a04bc22083f507222842097c0890c5e18b431488e10b4a16f41fc85628227146428884ab1e7a04361c88a16819b18bc31685230a3223bc45b869d1d81031674483a680bb012440a80890bce18bc316855300ba22340e5881880bb01242a988150112179431785190a22017407d84b10d16072c409405d86c620541ca804911ae17d4044862d0c56017427280cd073203143e88a16819b02244c589f2818b14a41b18815072a01242a988d70112017430488af019a17d4316862b0a3e14641cc88ad142e060c74289b30b320ea421d405d86c60e5402488d7019a043423d83d10bee187c326805d1d960312086c90307322412066c44d134103161b18815011201242f285f70bf203142fa85290c5a18ac0668399115a285c2cc89c706bd0336044862f0c5a18ac31489f313f60e742cc8137138e16f43c085a5115d03161ca862f0f06235c09b83a3073a27ca02ec0490bee11ec30f83d10c6e14c42a983950bea205404485e506c618bc28f85190a22031402e84ab11ae22bc2d2846711c101760248553102a02242f2862f0a32028406681131026102402e8002819b0e5402485f5102a02242f285e706c618bc316862b0d16235c45785a510fe271c2cc887b066227ea062c6b30a3214442d1817105320a3c14980c5117a12aa062c62f064a0c7c328868b10261c6c42f883d018a08740974049902a02241b1862f0c5a18ac314861f0a32144447d847b009212ac478850109ba1a8444780fb0aaa155c1ca83d1096e235c37582d30f1604343e980cd0b790b4e0b682d300963b82066c61f0a4614440b582f70c761dec066807107921ae2375c62f0c561444044862d11f6147c45785a508ce23a2024c8150dd60d8c28188bd00911bae317862b063e0c6405080a30d3a0b144788501111d0126315862f0112148c28c8329063e000c73d80270012077c1d689290dd6206c02488b891ef001477a48bd9d0a0a0a40ac97506c614ac45e856f0a9e15341418815146e0d741d9838d0bca24941af48f58fd60d7240ac2830a32144474284ab05063a1431686291446127440a88f7039626e22d6c6070b5922f64ba852b06c618b431585230a3214444e7856f0aa222f41d3810f13a212ac47a89d3893a288a4e8c40d0a461464315862d117a0e9c79e85891465273e2b7855b072a0e6446b89f892eb15bc50a410f92ea043a4dac325063226d414249cb847206024e3c5190a220ff425549bd8002146418f83191dd60b1404d8142937318b431588f50bce221a4dac51f0a22028c233492d83a205fa494c9290c0e24b24d6c40f07ed269e207833711fe0fd24d2c39b071d268e783864c930b261400f89ca933b12741fd410f8a461464005810e931f0e042a1498d944a181c513498b8bca0e4a456ca1314020d9c4f948018c5e22ac31588ad0a9e20024c4c2a10bc1260600b834692ef08142bd497580220d224b8c56f0ab125ae05084088fab07843ea496985fe0a124b2c36306bd257e04d8bce92bb17fc783867292b70e64390495984c2067a483c1c30702241c0c5835d041623124aac02118e520b60e8882c92a70b840ff832c924b11042d64923924a248c196494f934a268c196494b8b9214e24a4c1c31041065e1368196928f17242c54945873a0e645564941881e2f5249ec39d07322a7249bc20b0af524ce0108c6082bf057c144493187720e3a493c01f18f1248626783ac923b06cc0ce46119dbe184248cc24b04511f1624f87c4922b11041b043e999ae02645e5425b87d2096a487c41b0d21241e0e183810a8d24061fb88ff86c611041af48fd814608b247cc02118b923ce206869090ef0e2443b48ed8542177a145c0a304550a1e1458313050d1c861c884950e421022475c26f0435239e1cc88ca91c70274213840891bf10a41a548dd815203d2466c8cd0811235e005834691ab002c1a5434580160d12469c011068d234621488cf880e2336000834a919721641d987229193008462248c7876e0e3a462c3e10af5230e2f98556917f15bc29b413b855e04ea450c41307ed227e24f8392913b09bc42a4025804a18ea44cc34b081a0fe244bcce710aa343a44ac7eb06c1224e00f8c4691231034445c00b06ee0d22441c37106b922061ba835c90ef002c1a44357876e0d5a43ac38106b921ce1c0835e90df0dd41af486d9a8221960108c4090c7) (ReplayFast.packedGroup 6 0x15c03085230a320eb40188325063e031403d818900063bd47988a2704ba118c52180d188960fda062c031125d01ee004838b073a144418c81630062147c192831f00063bd47988a2704ba118c2338a430896200203ac5110632058c02b80610a4614641d684c501f600c4194831f03be01d42ff86bf0cba04dc03d822f006226ec044c1d3030501ee78c8031147d01d63178325063e15fc2c1825f00ea1fd42a9883280eb15342a787f080c3131409180fb00620ca418f80a7075204d40ef865d0d7e17fc2c0806101a2001c06940618a4614641d6838b0c5e130428185310ffd015e26281230a220c640b180fb005200c402181370caa196c32e86871dba1afc2ff857f0b02160c79c85110632058c0b38283069a18bc2918519064a0c7c02b8061074e0044032807b06ba0cec03a825d013e3a2203ac52f10710186038862f0a3e1464192831f00da01ac008800f00f610fc12f8837107213941e7855d0781015e288831902c6059c317851f0a320c9418f805700c2000c008800f087e097c418854d10710186288831902ce0004048806680af010c038862f0a3e1464192831f00b6018479880a100ae097421e808b1071018629185190189015e28f8519064a0c7c79880a104ba10f436f40298a220c64014807500c2059c0b1805705ae055202bc5230a320adc1d6810f00e20e9c197801100860224014854f00620e2c314861f02ae018c37c800302b205bc23f811701420f6402b808b0f12038431c8a27093214220abc6290e963ccc74441558a46146415b83ad021e03ec03883a70022010c014808900620a0c09184c5026e196c32e8edd0d7e022c2ff857f0b02055402d807b122a0db20aac6290a3e14643738ef50879043e2918519056e3ce41d640758a46146415b83a7075a00441418377021e18f400140618a46146415b83ad00860224014854f006218a430f81a700ea018438086f90e0e05ac16b84c5026e016c32d865d1d961b3476e86bf03fa0f6404585ff02aa055c18785cb0c99018600c806082b31d2c02d86d481c3131425e876f06761dfa030c075034e148c28c82b7075a010c04480290a9e18a4030879b0e7a016c16b84c50db604dc0458edd0cb5018623f829902de148c28c82b7075a010c04480290c3e037c070806106da016c19981fd07b2022c3218edd1dc605642d9817082b317f42fd815d02b2197a199c47f0532148c28c82b7074e0eb4008804300520a0c31486e90daa0b5c2628003026e26d432c85a31d0a3b8c0b883330b020fda1b6c5230a320adc1d383ad0022010c04480290a9e00c4314851f0e96204416b84c5026e197435f85ff0afe16042c1880d0fee000c1ff80c3087901d62918519056e0e9c19783ad00860224014854f050618b4315862900c601643cd87070dba038402b88110ffa0d6419d85991012020440680750b0225320d3c5230a320adc1d383ad0022010c04480290a9e18a430f831f01f6069c0a182e700b21e6c38386dd000605ac0a4814b053207f404580bf047a1fdc168830e834f148c28c82b7074e00c40d38f3d06da0e5c2e48a3e872f0a0c2918519056e0e9c037803114610db61418e850062290a0d3c0fb0052146428884ad06da069c2c083330716148c28c82b7074e0a0c314878f093e0cec46c436d87160fd4141851f0a22168c2338894834f146407d8511095a00a4018838b0c52069c24f8332834f1e2438e829908fe069a199c031144d0b4e24e8500856f0fd415b42978c5e18ac14b8803102e1534409429783a218bc3158e7706d900c6316862f0062150c1c0828280630a0c14b8e85072e01241f8838b0c5a18ac01882d30ac628f41cc847b0b310b4e1cb839f00620a5c1cb8049071618b43158a331e7a16644fc840d07320cca018c5f500520a0c14b8e85072e00c42b786070aaa0e5434488ae80630a0c14b839700920fc428c851105a6172429c89470b12068c117840d006227a40518609045500c611782350466259c01889b6872f0a0c14b8e85145a0f6c51585f5072e00a21edc283052e3a14516838b0a46146479e83a713ee0e6415b83978c0e28a214bc77b052e2884002838b093a0a0c28083f9072e0e541cc840d098227da1cbca2105060e2c28083f9072a10341a5878c852f0f6c14b83968a0319b41c643db800a1dea1cbc39707b6288a231c62d0c5619ba1edc38b05060fe420683fb08820d841d9838d072a0e641a589f8872f274c1c542978ef60e2c317862b0a3e0c9414b849d0a021a842b78f390112258c2f2888f058600144f28eeb01f21e2c10c80a90e3d0a5e3bd85190a2212ac00282970ade000c044868b131a0abc37082610446118a14bc0490ef6146428884ab000a0e2c141862f0c5a18ac30f856f01121a2c47788f10c0e182c30685f90bea17dc1fc8477000614dc4de829707f61e0c0b8844102da1acc35a83610c6e10641d9839703f20f6a3bdc38b0ef61e042918519075a0e2c1c88503073a0fe42068f15098224ac20989108f030ca4192831f06323a84491477b8a4614641d6838b0c5e18ac1948325063e0c6424e8a2112460e7415b85e5117215bc51146eb872619b61d98ea906c11616135821687170a0c29185190a220e2c4f9837700161a241ae810f075a0f240488e890c7a00ea1c5c38b142e16145098049066e18ac316866c8717))) (q (q (ReplayFast.packedGroup 6 0xb840c6431987ba0f2216dc3af0a2e0eaa16ac1d90c8a003c171818e858f16fc2e284850bc50ade27b861c852f10342ce4293890601d2112c29d0449059e18084f502cd0a0e17e8166844b081c16d805e8413106c19b41bb82f205dc00481ba838f05cc0ba82c3023106ee0d88038834f05e40b9818983da01fa0b5c3eb0aed057600883770d120d241af835d074a0f7424084f100c5056610486a282af092c11341558b7223b209ac4850bc104ce27f85050a0e179c178895c822f0aac30a41158526160c0b8411385d2180a087c247044d042e24980f881a713242678408818306ec13b819e801b00344a940bf801a209203ac00d038d01ce006807280df00343344063801a149a02fc00d0659017635c87ce80af03fc3b340318a6e20b42ac400d806200344c9404988260fe2014c4e705ee3b9a006c0750052148c28c83a7050601bc0188a3100920034317862d147615bc1bb889a805300c4141862f0c5a00a42a1806f06c60cd44ff402980620a0c34489ff1462012419a400d801a002c02b802905063a14314862d0b7a11040188a3f13fe26b45134057805200c4141862f0c5a290c51f85c9131e28c2014c62d0c561664206803113fe017419c400d801a00a401882830c5a18ac2918519064a0c6400180571d0a3bd404e80a3050a290c4d885a50b4e044c02f85991e7a0ffc1d3884a80bf00c44f7838b12da0c9418f8a3f04ba08d4749839102061e7202bc0630006017c02b800d00621a7451380bf1e72027c08e896d13de0abc2318e93147d02fe018838b1362127c754836480c70a0c001838b0062147c28883250632119c1b083b300c60a1404f89b1113e289a031c2830a22147c2338361076600a41c580310c56289c521844b0b4e216c32b854d071d017e02b85230a320eb4001800d005200c4141838b064a0c641e9892f0d3a017c4d8806300f6127c5138e85013a028c521828512da169c3ab407b8eea1f0407e886880c700c44d8869d07160c7c18c82c50146289c24f81cb052d017e001803101420264513807b12d90166392879902021e5202bc03107161464288831f00ae26c40a18145096201640318003013a22a40608a27147e130424f805d13fe103c45140598a32144402b84b1063e050c01889b100b2000c018838b0c56027405f809b1152289c0c789ef147e127c4dd8233107d016602c85190a22015c258831f028600c44d8838b0a9e000c04e88a90182289c51f849f0b02202a02cc5190a22015c258831f028600c44d88031071618bc315805911e2000c24f809d144d0166018838b0c5e000c04e80bf1152289c51f849f0b0620f202bc05700be153c2a981d1001a000c04c851f064a03e4112862f01a601643e180dd0e29034e00180990a3e0c9407c82830a46146403480b9074d017e01880030142289c04c896d044a017c031807b80620a0c1c586890fae27fa02fc51f064a0034001809901f201d411282830a46146402f83a700b202e203ac03102260a0a02fc79701ba1c1202bc0290062000c315851f0a320c9418f80990142027c4b68a2713de015c2318a3f04ba10f411a84131075015e513862b0a3e1444192831908ce290c142844b0b4e216a006c5110632058c02b80750216000c0188519063e017c03d805d001a034a03dc519063e005400880ec80eb01d4288831902c601ec070c0991d5901ee03a800b00ea0a0c288831902ce147c19280f906ee148c28c8e7300f50316048803a80f70a0c344807580ea015c288831902c600c431585230a3e146419283a700f6000c04c80a101f225b421d805d0e2e02ac453407b8a4614641d380570a220c640b180310c56147c192805d13fe003407c896d0e2e02ac19c400d806218ac00683a9026624bc4dd81d3100901d602b80310c56148c28c8075074e01743bc407580ae18bc315878b0a220c640b1802900620a0c192831f00de01d408b81151e62026405087870ece01ec4848a31144e13742d184630ae60b1c12e875280eb18bc315878b00063b0c75e87790aa21d2202bc5110632058c01480310c5e015c16882d505ae01d4062800301c23b0c0878ebd0e8615343a3410f8062043c02e811f0e861d340998189058620d202bc5110632058c014803100ae01d40018ec3018a03842bf803105060e2c087813500de00442218a3107a601243b5413581f600c4317851f0a3201744ff87770eea153c26e84b90e8617fc35b8661094a0fc4099896d087610443b8413386520c7c006866a821f00c4141862d0c56146428884ab1d0a3cf4521805d0b3216944e3877281c3000c28c831f0266034e00280ec818b00c451f85830b0201d40018031071602dc348896d002a27fa03ac5110632058c192831f1e62026408580a1144e01ec231825d00e901ee4f78a270a3e14441928319050a119c521826f08961d6203ac51f0a3210f451f85810b061d3a02bc5110632058c28f832500ae03e4030c00713d5015e26285110632058c07d8031071618bc31685230a320ca418f8057075a01842c085ff0d7e197409a8137015602bc1ce87150e12153c38281df030a151438c870280c3144418c816300ae01842918519075a0e2c28f807500f6031400b8f190a0610fc41886e50e2103162918519075a00c41c58ef507a63c6428f8519147e10f42c1883080f701d4288831902c6) (ReplayFast.packedGroup 6 0x1072022c17300f603f40bc86d905960234191816902ea0c74088879303f20a540b8841d022a1f2c31383d901be0bb43d385970f9a14b40228f23011e029c05486430f423b8c2e685d302b615fc0bd825e808b0a540fc817302ea0c741938043008a049402c80f503be193c0bd8f1f02b5037e14a81f9061e037c11e81f682e3023414a817902e603f436c81f9059605a429283270c420bc406f830f024a08f404783d90a2104460b9807b01fa05e436c808d00ba05a40ba831d0a3605c4159830b051a0a6414887a70f9a1e8431787cb07b2165c20e81110b4616e43e484e30c261b2431b83d50983164c300411182e605d407e8597083a05e436c83d90596148419181690222178447683d50f9e14a42bf8a410bfe1af435f88510c6e183c26045978a260c5c2db861a856705cc0ba82b305e210742c1c513062e187229fc31d0a36180a159c07b01fa05e40b986d90a4a0c9c15981fd0a2315ec3e542b380f603f40b8817902e61b64165808d00ba14840b484190cea0c3c3608f3b047a10e43df85110f420acc3e681170afe164c1ea852b8bfe1f3a159c07b01fa05cc28887a1011a05e436c816902e20b2c33a8f3b061e08f421c87bf08ee1f2c2578ecf08321b0418e851b056618042cb84bd0f8d14460b4807b01fa05c416586751e76237404644bd815603d2159c07b059603f402e817302ea0f543e785ff0b06153c2bf87a100b218fc10982b288ef1494193853f0af910e61eb82ef81ea07de092808e82e305cc31386250f9618bc3e640df83f2144407a407b8a360c740ba807b0c061e1a03dc17302ea1cd4177808d059a037c3c2829908fe188c0ba81790da605cc39a805d0a2605a42928327062e01ec30d841d09ce05c4294857d0f0607f42b7861082e305cc0ba873509ce188c0bc86d302d204543c181fd07b210642af86b50bf6174a08ac525064e15ea03dc62302ea05e436981690a4a168c03d85290ba21ad420c81f703fa1d1449b878280f7168c02e862302ea05e4369852102e605a4292851b064e15f451787830ade07f4295852d0a9a153c20c876d0e7e01ec3a286cb0d6a173c0b88477022a10742bf877d0ea218fc19d8439014608b42dd80da81bf0b34311817302ea1cd417781790da6023402e8521064605a4292832701be107432c857d0bc2178c51787830b4615fc2b781fd0b9e1b1c3658f07083217fc14884bd0ea216543be465982ea05cc32c87830a9a153c03d87450cb705e4292851b02ee196c2a083891d7e00e232dc179063a0c9c0bb80410076070c40f465982f205dc317853b0081037e28983170c3605cc0ba8735011a01742db875b01be264202ec513062e187402e46578d1e194c079463d82f205cc36b81fd0f6d18b60b981750f7203fc3b2405782e605d402b461782e605d40bb86f301fe1bea237c08b024a03c21eac0fd098a1f3a046c17302ea05dc37f80fd0de9017628d831d0c0605e40b981750a4a107402e862d0dc6023423781f703fa0f5449b888488df05d43b0851b063a180c44484c505ae05cc3da84e705ee05dc38781790dc618840b48525064e11bc20c86cb0d6a185c2d1863d110a15f42948657110e14ec43383d708fa157a32bc51b063a180c44481770e1e11fc2fa85d28c7b05a420c86a702ee1c3c0bc86e30a420c8c1ec84c10abe14a423f85e1110d11be0b987b509ce0bdc0bb870f02f21b8c3108521064605a414a828d05320a443ed8845110e20bc317888507b218f42f0860d0b4616e443c861710fa11bc356463d8a5215040d488670d4a11f431b462f8a4a0c9c29e857c811b146c18e860302e605d420e805d0c5a1d8444484c50f6a139c0bb870f02f21b8c310851302d21494193857b110a07f41ec855d10e20f1c1e480710c5e197c76e808c8c5f11d423e887d06b2219a02ec17302ea17ac2f3805c8c5b05cc0ba85e500af015c3dd462b82f205d418e832703be00440334629933e0e7448b40bd817a03e230fc29b051118561a4836306ad16062c08bc10822357a2c0c40f08262ed223bc4770b0205c227ac4f502c5183615385950bc510ce217843300c5182e1af83df06c1182617082588bf30b0c124822a8bef103406c45cb89f6186a2d3c24b0b3d16960f781e900bd162600887e28aef1664153859e8ae7027c2b1c22b053608b2112c2f9031e08940c6453988be0d82298c3750a8d14be0e9817e8a4f092c0c6452388220fe20e3c09f038d147e11882188a3317d42ad45119e7619d2283c2d70bfd0f8e0e88182812f0f8c04b450385460a6c0cf44e58232133407644c183fa0f640d4446d853211fc0798f21011911a6236850d08d112b625083f8894b06840cf8229045a0bec10082a3048e017a23dc48909020d7a231c5c50b7e11642f144438a16145c1e4443f83e201fc18081a087570d641d58981099e192a1fac44907ed0fae1f08576879f06c4004891d028f0634066819f05fe0a6c006410d80120f3c01c814702190f6e265860287a70c0c30e43cf853e067a101c1eb00bd025e101807d012d0f061a783fa875f123c245864a875701cc278864b0902018a149c4e905250e961cd8334873f17d42c74397934617fa1c5c49d07f10db6004890686cb134c07641c18382062a199c00903820632196c1db001e18d4151818e865300240d8831e864b133c031431f8316)) (q (ReplayFast.packedGroup 6 0x7f600f8c3e83f70b0c34241f99646007c57641f78672163c2a98182835b008457641ab893a0e641c683c1066906a61b38336830b12747434171855e3a520b4c23302a9056e0108ae482ab0ac410c4153803e2baa0a8c01f15dd053e0108ae2821b06c408640f187ba03c20a6c09f0bf1052e0f5819c8273079c3f340c5800a0312045c47f011502f624680bc8267005421b8348825b0a7c07c412b85861942094c30109e9049e18485ca823b06ec1e74117891e045a08ac48502a9044e051840682170ab4085411189aa044a081c4d903f504060cf81a1035e06b410140ff855203e207ec2e901eb134430140f187be0d1a06fc429080e02ae000834881530c541908280811f0ae42d2408d896a142c259408b8532174202cc45f0815011630385b2805305cc0ba811d005226bc0b98175023a00a402c80450a260c7428d83170c06023430e808b116617ac460408d8a260c5c435861d011721242f285e710d101ee2ea854280bb17542a2405982e605d408e8029135e146c29283a700b205d41d6801102f201940e88173023a00a43228995063a180c02e8999030608bc118859f086e255a02ec51b063a180c29283a700b205d41d6801102f201940e88173023a00a43228995133e19ec191831d064e0c5c2cf828b081a0e2c4a7405982ea149428d83ad074e00440bc806503a205cc08e8029008a26ac28c89ae80af09b410b4047893a0e42022c99f02f205d41ca8629073201ac322862b1335010e32a8ecf056900a602281750052010c081817902e6040436781150e6e0f640fe862702ee1bc402e831d0a4a146c02386010e7612e41668583083a0bc42a6872f00ae11e423e87310e5a0cec1d3405782e605dc0ba86f10a4205a431d855f0d860a3414c86130e521ce42d188ec808f01140ba80290086040c0bc817302021b3c08a873707b207f431381770de201740b4857f0a7e1cec25c82cd0bfe1afc31b847908ea11fc39887330e72165407a8727083a0a440994045805205d40b98513062e137430e841c808705e40b98525064e011436b804307b215ec3db40438a4a0c9c2bd80290c2e010c316847f02d205cc0ba80450e5612ec0468583083a1374284829902f21b5c31e86530c720bba021c08d02e6011401481750116010c02c84db09ba1ecc07a841c808705cc02281750e5600a430b8521064611e423a847d0f621ecc3d580f5083a01ec31e8043008e17842f1860d0b7216443cf87a300ae0b44054829105ea19c2023c07b0c7a05cc3db808b02f21b5c28985250a52023c11e86a5035215743d78359078d010e0b981790dae05d439585250a36010c02386330f5901ee292832700f5022e0b981790dae149419383d907ae1edc3d5807b8a7615f202cc02902e605d4022872b097605e436b861702d2149419386370c9a142435f86651d9618e432980590f6e15f4317853b0f221eac0fc829508710166014817302ea011439584bb02f21b5c30b805d0a420c8c18e85250a3615b40fe807b0afe18042f180570a5215342a787ad00b2022c3d880ab0f3e0a444118439008618cc3d540ab82e605e436b80ab0086023a055c31d0a4a146c19381df0762061419d8546811705cc0ba872b063a0c9c055858702721e7c02181df02f606143c88295035501ee0b981750e560c7428d85070f7618042c885930f621e7c14884bc808b146c18e860302f205d401480ff0da204543b183d903fa05cc2c1841d0c42011426f861700ba05a402b84b91472153c2a6856f0e821d7c517865b0c5a0a6423f855f0c6e17f435985d2808b05e40ba802901fe1b4430b8173061a0bdc0a7814b05e610743aa81150b2e1d8c31683d908d900a60228525064e00a42bd8884805305dc022870f0052221c23f8299011a05d43b081790dc605cc3da816903fa0f64045807b024e04ac791408b82ee1c3c0bc86e302e61ed40a7814b08d901ee03d83d903fa157c1878129025a08f477d808b029203c203dc1fd02a605440a6830f047a3bec2374029811a01140bb870f02ea1d840bc86e302e61ed402e8521064605a418e851b022201ec14a828d05221f6c422882f0c5e165c442841d07b2139c06f86010bbe045c35c85a310ce131423e802881bf05dc38781750ec205cc3da81690afe16542c988790d7212fc23c8396811b0174485407b808a056c088807b02ee1c3c0ba876102f21b8c0b987b500ba14841918169063a146c193830f0ce619d411e8efb01be3c1c2e6886701fa1f6c19f8879011a18042f186b90a5214ec0d5888502f60f642a7808f0ff6010c0ef40fd808a056c088807b02f21b8c02e862f01fa0f64442415b82e61ed40ba82f705e610742cb8844822305d4022876102e61ed418e851b059e0b5c41784c10d7103f60bb870f02ea1d840bc86e302e61ed42908169061e19cc77d8f0701be219c08b808d10f212fc23c80ab0abe053407840df9df608f423e8438811b15fc2c886b9098a17fa03dc1790dc607e40fe87db0c5e2212022c05d02f205cc0b48175011a01ec07e82cb0db2011427e850509fe11e423a847d08fe1f1c3e487bf0f9a037c07a841d0222056c20c81f903fa1e4c23b87ca82b714840b9829505221e4c3d08595022d0446290832302e61b2c36086130b46177c2bf85910a5503d628983170b6a186a06fc17302ea0bb417887a70b2e) (ReplayFast.packedGroup 6 0x7c6ca4559987a09ac67041938ab215bc0518605014214a44738dfd18da006459a8dff0c0e159c2b281e1076602141ae8361024e04a41b1816b098622fc43081931b1d1b164738d508ab315bc30286e10ab21b6c47386dd19420ac42d586071d2e09842b386c518b51b7600088eb04de0ac410b822f031e07440ed897107462b2236dc0a10db60984137826d103a30aa36dc56f014200043f48217045e063c0c681d1034625c42ab8535073217cc2e3859b1a3515662b78605014214a400086e90db60e6434885550ab20cd4206841b0be607441b18d3703821b741af46e98ade18144738c9f0032007c5b38e651b7a1b9610e85aa8dc3028437086e50c2e18cc1cc869104de1554206841b042e17cc666822f0b3d1b9637286e91892314c25186f1856219fa374c01911d60abc1588d791a9a2c6c1cc81ed0ab21b9e0e881ce8dcb3a5c15886e3803e314a370c8e71aed181622f86048dbf306404c8d288dbb04d42cc40bf9ba239b451a87ed017d1b6605380fb0db2225205fc0cd101e07fc05f46db9a3a028472a46d988be029236bcd810142333a36acc8b013a2e2a369cc310142322a368c01b16651936326809b013e2e022c1c1250b051b3e639809f18711b36619809f18d91aee00d8c5a8d5b31b40518c96898b2e0c04c8c28859730e40508ca4853308d420d8e93016e02d435683390b1a163c16584c505320e8c07986bb026d1b2e22f835e8d93084c052444d8746074c22646c785b209720f1c1e30ad11b0e36180a101462bf2361cb05013e2cda360c35f022e170235fc01f19b51af611c86bc8d631ac445f46bd88363a7235ccd230132304a35bc1250eed165e00f85968d6b0f141e180628d6711841e283608d5b0dac20a83368d4f2e8c2e8c2310ba11a961de83928763079c0f583b08c0b0d7c30283608d1f1a3c673809b17451a8e00c8b34822b045443946a1803e363a34ecdef01362ffa347c099013e2f6a345c49f0a011a1e5db80991985116600f8da686ff11641bf4685803e335a33ac261045e085a339c01f1b5d188620889010c4119c65fb80991a0d19be2e18d428cdb0064589466b82520212334c1a3117d1686206856f117e14d40c083310b8e08bc2aa85f30b4119961d181d312e1198600f8db68cbf331404c8bb88cbb006456b460586c60ecc29985650b8e18142de465b8b820ade18182b68cb309bc022465588b20d7a328c6510146026c60246519bea02745ee464f97ca37ec04c83990fde33c231fcc4b0146310a2dac5b5014618fa326cb87013230b2150c2a10bc5190e67680a11c0116562ca80a1014630b231fc5b5013a2e1a31ec63d0136027c5d2463d99d202645ee46398c6e02840518ce88c6f37d404f8d148c67312c0508c288c5f028463e45d18ba2085a316c0a7014918a672880a11a31189e313809d0132336a313cbcf01422e72311cc070132345a310c411066d186e72780a11a2d185e6b880a11989172e2e580a1013230420b7cca3014230da0b6cc97014230ca058c16d02de02c2045c08b1e3a03ca2fcc4950805164e2fc809d0b25184e1a883348c232e3404e8c968c1f183c04e80991a29183e60280a11749183624f839306aa19e2300cb8d013230ca2ffcb83013a312a2fecbbd013a35ea2fdc0a101322eea2fccb810bd703ec05085928bcf103c25b45e58042316a2e9c01d1625174641584fc8b9f2ee404e8d708b9b007c5e645cb9752027469045bb804230ca2dbc39907d916d6637809b171d165e4af8d908b2b30d404f8c6e8b272e3c04c8c348b2329e40518a728b0f13e40b1453b8a76026c04c8cea8b070e8c0e980508adb103c1fa455f83a63bca2a9c3a3067111b625082b108d915461188a688a9f0e8c1f6454d81f602922a5c01d15c114fe00e8acc8a772f7c04f8ba68a5b381404f8d248a5700846374521804230d2288c02118c5141e1018ca883ef106c0fb4505803231f227fc01918d113f6118818089eb30bc04f8c6889cf024401c406581220192271c02318c503be07780870075137e1588e9289bb06944e5444d889a0cd226bc1b9033913460108c68898308d405a40ff80423122062c0910002031407f803c88fb11f401c44bf804232a225ec021171d12d604884b509de020225dc27d09851136226855883ef08e40fb44b980422e4a25ac0911d060204182c30502c512ce1b3817f07da154429b449180422ba223ec0f9092200f2232c50b0a2a1192034c06500d2135c0a1430d88be21ca08ac875037a06740cf8115061911e61d9887488ef2d942078b5e88eb0a9c2f1446f8a06017a236c5f50bdd10e624a8e86883b0084146441987021e3a1eccb59081e2d521ebc2f900bd0bee17c82fa87ab1724097437f86fe0d7a1e9c1e10eba06021e7c26f042d0f061cc88c685f70bec0d043b180be09dc0dc819e872f0084573438d96062c1c1db8b00867f0edc333433b837a067a193c23316e90c361ac830d06b223142a5430f88aa0df41af4307860e1872186c2050a950c2e30285be85df028c17742f784660bc217ac02115dd0bce0108af485e306040d18959042d0bbe13e822885db06f401f42e9829e2c42168c2ab0bc50b3e1bd835c859b08c42c242b584e20112159c0a304510aa622a835e852b16f41e985c085230e641c6428d813a2b2a11ece9b12ca0cda101c2330b09))))) (q (q (q (ReplayFast.packedGroup 6 0x239c0be860104de112c2ff80450de5188e59784778032319a0bec17d08ee188c36b8c9f0dba399223bc17d0c461b5c6de8e5f08ee08f2311c6230cea140624e85008c47309c04c8d3a82fb05f431186d70e451c9e0d285a08e47007c387471f86b20d82311c6230a02127400f86f1987e02645cc4623803e18020bec6230dae1bc46df823d05621b5c05f840d081e36ec0be871d8e2208bc10c417d881a36e46db856f0b4205f40aa46f1847a1bc423bc4770dff00042e74477881e1b5c1f886ff193a398c2d5801904c2130c23b46ff881a1b5c05f87191cb6128415885ef05e202fa378c40f081a1b5c7308e5d09420ac40aa85ef845e167c2f985ee8daf127c28046238dfe1bc411e85ff017e000420786d70e32173c3114719881a15bc2d082f102fb08bc0be87019186167a37fc501093a1bfc3488501093a1c0405f840f0e3e1c741ac8719073225c42d0817d05e11c7e1cc87228e3b309404c8d388e3334c404c8c1e8e0334d404c8c228a030e6428043598dde17541ac865b8cb616f237fcce301322f62378cbcd01323362377c5d500f6152410788c48dc3315404d8b848d17302404d8df88cd72e4c04d8c728cbf026c04f8b9c8bf717ec04f87008bf72eb404d8cf28b9b171c3ec44c580323132129c26f0b5507fe25086f08293076412940bf817e1bfc0ff814885a72f1c04c8cd283ff07fc310800103920e643fc84c501320b4c5ec44c585a6338a0ffc5551b7215543108bcd03fe103c6dd864903a2076c55083a312e21bbc6db41ff8c422f3404c8cd9095a36fa018c56f006105260a481ff0bf602fc3fc81491ae907fe0a480bf08221a446ba4149829207fc62484c507321a2c05f4149829207fc473865e829302fc0ff866b0ff217346bc8b13056212840a481088cd707fc07d871d03da130c370866b06c11b8605f86ff0e321c7c25080fb078a0d6437085cd0e4a0ac433f8d768e4b130c3f0827f02c600d40c4471f89423aa41af471d8dfe239c6a1471981f635346bc84c30f1e1b8409483590d551c462ea859c8dff007c38880bf0c4218041cc81910a02127461f80990dfd1c5e61f809f18ed1c5600d8aec8e23007c05f87078ff21c1c387c7091942128425682b102aa11b420685ef045e32742f9859e8e1331b404d8b8c8e0f104425b8705895a328214bc2570baa0a5a380c09917cd1bee37d809b013e2eba37dcbe9013233d2379cd1f0132303a36bcd1b0132302a33acd1d013230322ffcc09013234622fec1db031d17ee5df8099199517365dc809b1aa107fe31080be8367006c58940bf8b9a06cc05f85fb0dde00040ff45fb8b9a06cc05f80011af635142e7c381037a06742a3803d07de25da2e6c191036617ea2dac5d5031e03f62ce80fd0b3511be1bc857a8583017c2d282c1039d07fe50f81ff1b810af615e81dd039d07fe194880f036203340cf818d03fe0bfc23741b38366027405f80010b6a17fc4838b908b6b06cc04e80a3017e00042da8bb3120e2f822dac8e70b6a06cc04e80010b9e25840a385cc8b6b06cc04e80bf000217f400f867517a106ce0d985b5059606cc2da86d70002028466589a9028e1bca36bc1b3017e16d40508d2a8b6b1b5c2da86ef8002241a18fc18d063e097236bc1b3017e3964735866187320dba321c4410089185e11a839e836706cc05180a1017e000430b8cbf120e190a30bc1b3017e000430b83990cc2241c050816f112a110422f83ff1a5e09bc09787e9042e171c3ec8d2c8cc302fc0d9861707320284319861b0dae09bc3f48217199a08bc3488335081a0d8c2ce835f19a216b62e384410b59186e22f86ee8c2f0284000861b0c2e05b44cf801f028e33620d9c0bf0b6a239c0008661120e32620a3c91d0366051a362c5030019198600089070cc2006429a8b60856f17042de82b706c116d605188e70d8a312400c8b131af216ac130826b0986350a14cc01916bd02fe14c80bf0aaa17ea2cbc5970b6917ee2fd801f0c0b239c64b45fb91ce36d205fc299017e17ec66385cf07320e442518d82853302fc14c86fb0c0a028c04e80010cea2f8a302c0a3000215bc30281b1031a067c0ce850312d11bee04e86fb07321c042c98703803e189a380c39109461bfe5ec801f17311bee2e68b8c8533027405f8bb90732028404e8b9b0722128c5e242219a46027c70140bf844202fc37d82990aab00040e4c1b10392062a29ac1ed101d0a6614c80011b6a370c1cc86910ade25c4206841b0aaa074429a8dc485331bfc000801f02da0b2c1cc86910ade0a644b8840d0aaa329c0e885358be6062c2cc81a30b8e14d237fc01f0b291bee05f88e71ae104d62cf8599054e04d20a8c01b02a11be6625801f1a891bd600f8c968d93312c00c8b14844302fc11088e71ca108862b786c9017e239c6b88df5192e00645af8a0f1cae088456383a30aaa0ce42f985f5081a169c72942218002076c196818f0442090c2d281ce8d9302fc07d80a70d911bce00f8cdc8327007c64d40bf817e064c05188e71bf118a665a801916f102fe05f819311ce18a2377c6ef06bd1b6622f86e0817f064c36c80bf11ce326a05fc0bf04de16ac4738e60817f00046c28e5f121e007c05f46e18732225236cc19301461b6464d80a30db235d400f8db9000219d60d8818d0cea067a36cc3990db11b7615885c28db7) (q (ReplayFast.packedGroup 6 0x7246b2466b89c6039e2088231016a0fdc07386ec8cbb09bc32e420f87ce083a316c1a10b7e1704279830689c7087427181850c01052e0a5805e89c70084271457b8a92083e107857a89c700cc10e85ef0d1e138c3438033043a18b42aa83e88c5b00cc10e801f0bdf30c404c8b8a89c700cc10e801f07d2087401985ef0066087431e86710c5a127433584e307f2103437487190d391ba60bd800101821c4414b822f05ca040c30182590306135404c81d103a601b4541469d9a1602645fd466b881e1a422f7c5ef04de112c022862d9a1a02645fe45ef9a22026460044e39a1e02645ff421d8e0e008410e43d9803e325210ec21d00661fe471c421d843a16841ec821d0942148c33543d987b2128475784e3043a0ac42d0821b003a09842618af489c7138c1ecc2b109420f62271c4a11d5e087401084e28b43128422483fa87b316841fc42978baa166210ec62d094218f4019821d07b22f6c6a78ded052e37ac2b78eaf07f237bc206864904ae07443804297806631ac1e88df11d5e0fe414b8dee87b30874316863d0562128407d83f1014a1a741ec84ad0b4310342f7821887b300cc25082b107b212b420785a08d3b00cc25082b11d5e0fe420682190bde1a722d0cd6b14121684724421d806618f410e87f91bcd087615884a1043a1ba4256840d0bde0bc2374c0330dd2170c3fc8da6843b05a4250821d07f11ba63fc8c8887b319fc1e88c8e843b0ac401983f107b232442e1821b043a36ba36fcb33003231aa34ec69d1b5e170c64846cf96221b0e00c8c4687b30f6400c8c908c5b18f407d83f10c590d4e1a983f68c9b007457c463d842600cc31e864d0d8618f410980210cd51b0e31e809b00661fe45fb463d8d9e1b0c20882130dae084c010863c8daf008436646cf88221b0c25b83f708921c12361c09f00661b0c3eb8d068d87104401984b7095a38e2356c02318cd1a8e00f8db28d430084688466b8e1219ac1db889e8d1b1b3c345c3b7065519d62508e388c9b1934010868e8cbf31940108db08cbb112c0224651803e36fa327c6070bd918f61c5871682af112c15a409784f6055a01ec19d012e00f231bc4f30c31186e24e85228bff112c33145cf893e0f422d0c0010272052408086310dbd165e10d80e902111566207823c8a5b1a342294501893a1ef44ce4299893e36fa110c9890b3905f604f8c2a82db1044068403382da00cc0be83f10146239c35086ac82fb00cc47385010dea36d205fc239073d00ce0be80a302da02fc01988e718da03ec00c8221166905f605f88e702da05f43108df5192e088c14c43a389e61872111c4c30fc207b411181a309cd07be35186ac82db02fc0be8231006605540b6821711ce32841358dbe8217098432140338066028c05083f102fa02fc0f786390b2a0e6400c86c319ea33bc1d18cd302160cd4679836304e2190c1af43a381460284110c4c30fc207b414e81a304420a1417d84e68443117c35985ce83df00cc050817d017e08c40b681ef0442069c10b42219856015c61e41ef8066042c0be41a784de1562085c0a30142029c05f817b0002117c1b0835f06c60cdc19a840d08360e541d183990806346c54284eb09621334265806d0b3e15dc30440338a0200cc0be80bf021618dc1cc8221034e07bc348841b0a5a0cd4393836306ba0d7c2208597013e34a46908359056a349a2cbce010dde382415a8e06834f1404085803300321b0c05f81ed09861f840d181a70446139e49681ce834f140408580330c6e006436180bf09861f8414e81a3034e33ac273828506220c5449682c089cf08840be80bf09ce08bc11c852d0d2210342d087111c01139e0c080be83df336c04f8d9082171404019801902da05f405380bf046213f40c182170432068c0e881d304c209ac13782af15462c946e381cf0d6607bc30e85bf02160004273416f8fc2068c27e416d817e17440be40338a0205b41cc80bf02fa165411880010b2e0b2c62e801b0d222bbc20d8ca709fa060c10c83350e4e068c0e882af06c605bc0e7835d0a92151c03e80328b2f140405f817d0ba21652280c62102fb05f428083f10c3514060be85ff0b2e18f428087f90bfe05f405f868b0c9e026c6078bcd09420f4411e8c0d081e302c331872708821c7c603464f817e05f428085ff0ff218f43458d8f1bfe128411e83d1134e193c36d86630e4e110438f8df68c7b14043fc817d0e1117fe280817d0bfe186e47386508bff05f43fc87090bfe026c60784a107a2303413e84c30cb917fe0be87f90e1237fc25083d11bfa1a8c3fc8dff01f61acc33184410b9f1c941af42d38cbe0b4a280c17d0a7618f428086fa82fb17fc30d817d013a239c60782b111d605f404e88e70c3617fc6078c090dba2f3400086e90b9e301a0bec61b0bfe05f44738e570dba36d42d5801904c2130c5af461b8bfe05f430786d70d720e6437f86750c361bca37fc26f066a23fc02246f382fa17fc381817d0d72183c05f86f301321bfc2e5869105e21c641198d248de705f435c860f017e1bfc2e5869105e21c641198c148dbf09fc02f46d78dbe02740508bae8d731ae404e80a1175519d633a809d01422eb233acd270132305a2ffc17d11ce18420bec5ff02fa1bcc13786d70896198c4d686751cc51bce2ff87f90e1d19d6225823d042e04bc20685cc8bff) (ReplayFast.packedGroup 6 0xa4160429380520ec2144c0290d69071e0148432820300a40804179805216920bbc029052505d601484a482e700a41d5415d80520572006c029001901d6014807480e700a403940bd80523bc2037c02900dd018e014806280bf00a402f40b986760bb414f80bc80d700a4263843b08be182c3178360805300a4162817900d605cc00c8475031224fa014c02902f205dc05c40e580020d02071c00108020d2a06ec45f108500a61d3802880cf10b4126859e805305d4014806700d605e40b984348053071c0ba806b02f205cc06e81890052007c4cb4029838e00a40ba80dd02f205cc0c485130a3612c418e852501c6144c28d84b100d605dc00f89cd053219e4072871281c705e40b9818900d60c8c18b80a30816007c23a80e313b2117c2518289109914960ba81c701ba05e40b981890d2e01aa18ec06b07361a5a06ec06b01ba0e6c39340dd80d61c9c289851b096201ac0b98177063a18ac49a84a30f820374389431d8c8a01aa0e3c1c700510b16010806a80530b1418e82af00510c7618e85248d2f007c4e4452580d605e40b9801f13920624393431d82ea0e6418e4435803e246c0c48434863b038c18e806b003205e40b98189043624e2071c06b02e605dc071431d86460c5c140806b02e605dc18e80e381c603a437e431d80d605cc0bb87a501ba1c2a0bac06b063a1492014c51302e605d428d80290d2e046218ec06b02f205cc0c48728858b144c18e851b062e0b1425880288e5b02744234729803224ea322c01912a118ae00c806a886b0064486406b80d6260c21a839912f101ae4c18435072a05e40ba806b0c560e74322406b886a0e540bc817500d60e7448944358e52260a033c43500cd191632289128e530e444c88495094612744b7898701421ca2292c01f138111d623a85248e570e544c0406782f205d400280668e5305cc0ba811a86830d0420447278032250a292c9c5004225ca23ac023003e25f221ac32f074f149428d83a6886310c421a8062875f0ebc08b837508ea1bca392c6070ac910f6267843c835f06bc0cf446789e2119a347c3af0bc1121e125859c85fb028c17e868e81f3121c07c472384fa1c7e0cf820103411b7615282b2890f121c24684068193123406444858b7e1b7424284748ceb1c7c68386751c651c7e38e8e430946342238ec49f093a344a38cc39b06dd091617c8288811f16940f68281011e026c122822a8e1f076c0e741bf83aa06fc0c5422584960892384c2e301d91c1e212840887af0a6c1eb40c9819203e2382cb0516be128c5b647038e061c1424f84a11c411c1671484a31c2d1c0e6828cfb093a33e2380c6ff19a2331c24e8cc48dff360c25184a11ae11bce00b818c85330a646e48cdb094636d214cc2990942127466c42998532338a378c0a308111bbe1f089768dd3132425846dd84fa171230fc8fd0c3e0a2a351c69d1b3636842098bc88d3b1a744a08bce8d3b106c2088dc48d1f0c04116458783b2090c0c78001045515f603f858701050fbe1f7857c828b13640a246738586073a112c22504550a9e2cf8599091e0a9c2f046518852101a31ec34906960a4c204462f89d6018a2cbc1a3030111661538548864b0d241a384810649061e12b818c829318bc617410d86420432075c013029102e600580b88183008422c87f90b2e039c0608213030e0064075418783da130c3f08003053a0a1418882fb0602073c0c4818702b103ae5b385ff16d1030600c859701f6039c060863d16d1030607d83f1011a165c073867309421944060866308820d841af860b16c60f240b5856f09f203ac3e5467381f618f2328c0c10b2e03ec073801916c218f635987e10d0e000c0b180270311165e3fc86510dba165c5e684110959116600c84588b9f0e6c562445988b21fe45a984c304c216ac71c44598ff21162075c0eb07f5165e073884688cb001c0048bb6852b39ec54f411d87a238da060c021023a0a5406083f1083321d44398381037a13c42a4848508cd0a5608e82950032112c33185a916b90a5608e80c1003216a45ad411d818204742258663003e173c6df411d803e37646de849f0562165a060c11d0832030208ec0c1052a11942f3869d023a103420887110d1e35bc12b8c02823b12b408e446588ca179c3394295818218f42f382950d3b392c15881bd0c82067a31ec63d0ce61196232840d003e36cc347c2b10e39119625686a2852b17541f884b7081a1c4414b82e50c06142c23282948c7b05a43514357838600240c641b786b221d2060c357081a103c31e86511436398c2ea8711052e030431682e504fe017c0db819d040a017231ec357081e104420680e70562170c38e8dbb1c6a302c42e803d90ea0e040de800700790d5e1fb8441095a21cc71c411d823a35ba198c44706530edc1fb835706620e3a0bec17d18a906ee6b985a91625052e19481bb036203340ea814a89c7344404f8df0843b1f5c6d340e78066087427180e7192a19c437840e789c6039c31e8033004237ca073c02101cd15562e3854881cf138c01980e71ade007c2aa8db281cf00cc271821d1a2602640738c028cd7008c62a44e38cd6138c338c41106a519ae3358033030a3222335c4e308220fd4335863d006606146f3466b89c619ac20883f48cd719ac00f86708d0f09fc0f881a08ce300cc00081851b4e))) (q (q (ReplayFast.packedGroup 6 0x4bc11782310466171c5d28d1b085a1672104c2090c1d0f4e1e9856a8ed3132c25847678eaa3362127c24f06651d960db81148ec70084614448d803a2bea244c3bd10b100ee2468489007518ee31d8ada8ec30edc4d2475f803e32123aecd95003e31d23adc45505111cfe39f8d988c3313dc30c47598e2a316a3abc01f18691d5600f8c32860b25c418288be8ea70ecc195475186f6018a150c5bd0542171207ac2df01e901ce21488d100e60d0a036c01100d90f7e1ef80bc8e9f0054215876889f301fc27c83c68e9b028c23d474b8912120c08944cf80020d1a18dc4cf06351d260058ef485cb044430182e50d051d1e6018ba305622f6a3a2c42908051b1e34181c10d8d1d0e0e98a628b133b6409a438580160e1404a803a880304d426a84cb0d410f76008842911be0f74200834887bb108c2c4437186e20d141ee88828af70dd42bd474186ea03921d5c6a107560392388c37702650c5600c8c8683bf0bfc17c83150622077c0e7467b8cf61c422adc3990ab5177638885dd048910f6126822a88670d2421e8346840f081c219473f9b4a12746cd473d80be05e4049857c8373181c0dc45c9803229ca1b2c0cf06c9115e00f8a74828b09340a24421888e198a12dc40f06a505060a084cd0e0d08b6116822883bb07740f9405b80b6096a106c315041903be2e485ae809b000402680ef01650dce210845708050aa61b982a88e770064645420d841a15f239ccd8f0e2b007c38a465586e6195239bc01918d91cd639a8e09094637d239ac49f094237fa358c21704c215a60d0819f03c2068c358856887d70ddc3c7416b82d60fac1ae47338032323a398c01918f11cbe24f86a48e57321c1e88e308e53007c6174727803e31ea38fc099013a33ea2a1c01f09e90b9e1958bf482bb006458f410182ba040205dc0d701760264173420f8a92083c2a1457b8af6150a1f3c3990d220cd42068363052d08b61f3822c8993132403b84b089e30054215834888e3002c42183770a6213c41ae40c9801603220d3c1a708e1023e17f808e890b09f4242428386ee0a0a0a2c437028909fe04c827e8d4310a446641c9801607220f3c09f03cd13ae27586e8837f00240df45878572161a2e0c009039116fe16f83da8a8b13242a244f38b8213cc2df41c780020c9203dc347038e01ec2ea850f0af518ee1188b168aa3132427584ab01421ba2270c26d04de3182045c26b04da022a1f7c6a11879084610883ee8683007c53d4081810215441a08a8e869f13841a743a7874e18ec6d884491b8d18ee22584511b5111c6615826d18790f3600f8c3c869f11c41a783cd0a5b14b431d469980463422342c01f19150a5e14b869900f5137e33c84a900c50bbe177827d0d09109e274846b0a2a12c213fc4a7084e10120aec27f04ee017a061c241048e017a040c2130aa208d41198a5a80d3031c62d80090102315c0738c5d1dea30ac04e806918ce318404884a30d4a2b92040c0c302ba316426f864b18b61a541ca801d15ca1f941c2871f18561fac040471f98ba137c62d86950e270e543f740c3813a002477a80c30012222c62c801d15ca1c2e048806983b601a226fc009018710340ed868318ce030c62d838b170a317477a8429014630ac63184df18a9184e1cd85f78c260e3a1c3c0910af9082e1b388be82c3082c02e408181220e1c040816100c514ce2e38532860b0d8c395412381020c14041405180a20ce409185f68de71bcc5ca8c830822329a379c6f3171e106c63e46fd989e310c11a8b828de7104c2078b888dbb2ce400c8c708d970c0402f46c592aa37b22c5c2330b15154654b8551156d0ace34282b28d6b10a4204448792322624243469784521a1647e83e785b20bec38f83e68cf3102c204864588b6108c03140bf882602fa1f3c50300bd071e1a4807b07ce071a233c35f08ce0d72072c429068603941a4428390860a0c1ae463d849a08a2317c4e9096101a616a80688c57028c014454b8042152a0d7c273035d1696000858188be11ee205840706c2182c27584c708f6018a160c2d90581151627583dd00c511be2a4846f0a8913c627882ec8903002c192c87310ee1a2443a8481099e13c419280628acf0dd4365453181e2220a05cc389001621dc05c800281f303e4246812d0db914960198002858b21bc4408375050713c414141458b3e005404d822b01b20b7c775814481931bcc01f80c90c95061e0098186850700541a3834907ba0b120b9c35d06be0f740b9411b82360a0c08f451b8736232a289ce67046635f227dc4a711c5136664f84a588be3222249c4eb079111d600f8b8a88771a1461844359d4e14c4155885710dd00a6014891888670aac02f4431885a22d2200c3e500c50ab624982ad0bbd0c5e00b819d033e1bcc0c582ff062d0c6e20f806283e70c6c18881f3039d0f5e24783df00c50ec664e8c49046631b21d5c3e507590e9e62c8c65088e31721c1c5811ab235fc20d8bba868308e452f4225813a0054215822486130d8430584eb00c50bae27d83090c39079e161822c83af075c0f381ce837315bc2b341b5836a06e402f414389b20bac0a1432587ba0e0c1a343238852089218ec3b90655089618e8406805300a4112431d805218f2047c029011d0c5e01486c485db00a419242c5805210c2160c02907ad051e0148146853f) (ReplayFast.packedGroup 6 0x34241e08d228477045401f823b05de3394165858104290b2e660871f0ba22e8211dc03f022a0174165823b0962123426e85b707a51236246809d09d512364ad805c8597045401f805d091a12c427883c100420b2a278c09d014613ae27583e70d4d13ae1f38ce6896313ac28c448d807e160424685a90a95123661880190b522c0211dc2ef007d045602e811519f6239c2904115822a0fbc02e8d03007e00cc699848916120624261812908f5045608a848d042a33f46608d05007e12c46728cff0ad2181c13080ef047616cc68084fd08821552258c03f1a0a028c3a685490d2d123602e8115007e123410484b109e2256c04e85930eb616dc1378c3089e3342c1e984dc831306243d487e0891b3324668848d1986153c010872114fd12362468cbf006630a423d84410cb2332a246cc290c72028c34b82610e9a11040228cca87a733b42e885ca871b1234661434589e2343a0bac0211a1d045608a8521022a05d410ac21519ed0bc61db83d2842b00846174175822a0d1401f83ef00ba05d42588215073224c40de85750fc207841c6856b160d0856348840d19ce0bc41188ba3013a339c6868409080e1254220867f05e2085402244b180ba23cc3b841759a260e6449884b0822b00fc20c803f022a30f400c85a91611045601f8345041204546828c2f02ea33941378cff008a085c22082310aab10c45d0417581461d340ba85498882082c67f44b1837a1f8458543df872610942fc4379803a2c221b9c01d160d0d166608cc70a32183c02e420b84c201120fbc06306f20ab201fc05d03ee338c105803f08e2335c3458cdc807f07dc615834503ee00fc10580dd19b5082e02e81f70416239c66a43458042335a0fec56f19dd07de0fb856c828b026c42e814483ef07dc0fe805d10860ddc220835d07660e3c1fb8395081a0d120fec1fd0ad90aa628a850d09620dca0fec75703fa07dc01f845f0b4a069c154835f06c20a841ef84231dd2100a0fec1fd03ed14ee0108c3e8a331d8c66141fd890215b20fbc72903ee01740fe849d01ce3bdc00f875489e3008461d41f78e5201740fb84f11a4216dc4738d0889bb16ec2db8e7b15110f9e019858083ef017401f84f1198e07dc67583e709ba34920fbcd2904260e641f38d250a3207dc0e9853b1cf62a1a278c03f0ada13ae36c805c89bb080c61a447f9602006461843cd91e619ea0b9ce91069500fe01f817308e2082a01fc03f0799022e23f808a807f15b402e8173007e07f41bb876c8857002c102c04710c60e2a099c38b01a7103443b403f840a05cc099803f08e21a4c0118896807f08140b9803f02661d5c0698371108206940118ba31396343a1b8c42b0ede16c2069c0d3003e30dc61d84dd1701034e051874f085616c4069811308b612c2099c1730266008c2388d08826705cc102803f034e0dc202bc0a3087500fe34c8481026600fc692805719d500fe1c484f1001621dc20684eb0aaa068c01f85488aab008c27e8ba289d733c45cf8239139616340d18554826713ac675826d071204cc3b346e98852039406f834309d21ba234cc481088a1a623a0c0210b2913ae214887686eb0dd42148741110213ac1a146398042330a317c26101dd10ee21486510d6a10043174371804610ea0d3c3710a8905ce0b9805d034e18e469d849d01ce148c77b8bad10ba2a2a31cc1a700ba18e467184470a02335a31cc1a700ba082431c8447133a112c618476d8eda0d7a3b9c8730edb11044ce4447888e26720d3c76d19b6017465e877519a6069c3b986ed0c4d069e3ba81a719a51dd605187739cf616ec54047718de21dbe21381128edb0174473856c8ecf1bb45d345218a4234223a3c39b0671164e3ad8217043608c43a380210b251d6e673802118591d5673d8a6c8e4318cc73d469384da09c461646398046344a307c03312b516ee1cd87208adb008c00f8c308a63103424a86f0855b1d6c1af420b99ae0084615403f855a00fa02bc23300ad0826473805c840b007c61441738e52335205dc173130101763b385c10b7611c46628cf90176017468d8c330416341c2b6820880bb16ec67c805d1a2e1134542819d800a149202ec767037a067402e85d5040a11ba230c27d0459082e2ac82088177331468e80bb1a321d9c2978a8508c2341c105801d1a2e16a458144618412039c42e8621174902ee68c80bb1a3d0bb60ce819f03c209842b58693008902ee3b386070176345c11dc1a3033a067c0f08261047502ee3b38209067609840228441088e21cc683403784ae19240998037017503de005837701ed091600080f786be14c423082ec8177005c21b80bb0d29035e003824d0c7a10f406b80f70489082610485bb8b76341a104c20919f2210c3b3820919f218e468b8d150882117c1b88c331a3a346c30783d519d1183e68e80a30d2e098438645458e8a2344154854506c10dc622f845b08aa10a4200837100c508263b385c10eaa33a46628d150c1e0d7c1b1876d1a3630cc44e8d1d041216023b6c767086217445d2460f8c1e33123adc75b06b91dae144835a8eab34543b380a30b02347434b82610e9a11043b646399a2a1dac67486390eaa33643b7857f02291dbe2c08d1d0e9a110468d817504c21db668c80451a3d1dae3b58cc50eaa170466c476b9a2a21cc307c45f1a3a30cc220826f042e)) (q (ReplayFast.packedGroup 6 0x171413b85e3034e0f9c5a8431588be14e430583270b7a0d7c24785c504ee178c0d385810142170401f83b30cce0f9c18a432789ee0f22016c3c5061a00b4200832707aa069c4738b3087ab0c9c59f8b41167a0f5459d43278b820c9a1eac5690c0e18ba193c327034e0f5458d8b510066113473d8a5687ab0f540d38b4f006616ec21ace7b14a90f560d383d515c62ba45798665006639ec52343d584de23ac10b82b1007e028423d84410cb2211c31d4327864e2c6c17b8b7c864f0c9c58c82f716f50c9e1ea832711d6068426b82b1050a00fc47b81de87ab2b8c17b8af4864f078419383b306c211041ea865916e90c9e137856b042e0c9c58b4401805a0f141868b7302062dc40d882ed16dd00b6016801911ce11c4634402d878a0c34473802d003210d420081c9190d10d60e48c84880307240d882ed190103761de856f0e4900b600c8401034e31142e88b8901ba00b2200c47119060bdc62243fd801e3bd21e2c3c511ce0f862388b1e878b0064473837d88e2315a097c26f025e173410b4365887200b2186c36d0a520c3208dc50b02350b962148400841b0804106428f883e19120c3c4d505c903e605180f8806f00dc0c3427f813618f20fbc2e306c907a604d843c81170a3c04541718142134a031c06318ce36946a681710db237620b8c26f042e08c43968bd880c7040c031803f094611e41c940638142018c0aec31908f604f622a81f680c73bd42d2813d1882351c6a58d4904de01143f4844117620d841af860b00c504f677a85a5014204f46308c6518c608cc74a82af030606040e881a3039e07a423d85ad08dd04f677a85a502ba21cc22a81f7027a22746d1890f17ad04f625380a1027a05c408f415d9dea16946ea8dcf04de011410b844104620d841af860b17aa018e1e2837d04fe018a081c30d02ba0f8436e83fd08be137c220843515e232ac6568103077a1f542b5443580322dc432c8b6e87fb0d84305849307660ff401f866709bd0ff6050840a87c30c341f040738ace01ca190c4350af6231419085de861b12040ae823b088600fc1fe8b1d165e2ca415884a30cfe0c345964443814216041fe8b1d15ca2cbc5868b2d165209bc0228217088208c41198ad108622caa1fec019088631820aec15d07c2028c34b82610e9a160422084df020600645b8804516dd040e65580451959032e05182c303f63c04095811907fa040c17180cb026a097a0aec481014616040ae40cf858607ec0f380cf04171f7c08c415d8476082c01f862309463a1c0ae420b90e6110423b8b2f165a082c594447788ee079c2208261003231940228c608417082c0f3415d82ba315a08dc0a3094e046c37844e79636006462944df995e00645b944d389be129c33c431981420c62221cae50912315a1f0c67d18bd046e269811a8633129c38340739102116c221831907920f84039843483c70ef40f144dd8786220a267c01f189100ee000803a8963069429740f181e213e2246c0010229121624f8115822a0fe223fc01f1721031673d8ab4807700ec062440798d6028c645434786c60d1a1f9c0331bb907de22d81f687df008c03543cb803e31f21c6c023124d071600f8c9e82c307140b0407b871201ea1bcc01f18d901ee005807a86e30dc410b4373846213f40ca821686e306540c0412189ca04821a3c40d01550d161de838e863b2bc457b870d15e90c6e73d8a4e81bb12543528c8080b32e2c5cb80dd00b101ae00f8c8880b3016422f837f00d6101a180ce7b14c90bc6208840f18150b4601188928527008c3424239803e31a201dc091007505ce1b1894a82a7006c0a94115881a05ca033c4110e8d015e0518067005a16fc21e403f807e045402b848d004e08e2087c27d0342067c31681eb05260734087822705a21214286861c804f1a1c3f081ed004d025604a8003099e0c6c05540bd8542110c05e42398a9611fa0fec62d07e6176413e8461033e000404d81170865015e01f805d00ae084c0fe848d053a0c74109829d05e107f61a980570426045401f848d053a0e3411c83010a9607f2180c43b013a0dca14ec7e1098607b414e828506020f2c0ef423986f234420fecc31113a343a02bc05d06a6123402b8cf519e6339c6768cef03fa0edc3924057891a045401f805d00ae08e4178831d9a2234ec693831d16110bc62a58c3105e2342211cc7e1098607b413c80278afa009c01a8091012a0d1c490834880af00fc2468771081a017408a80a306a60dc402b869704c212c41a2823907dd12c66678cc31852332466684510e191236238811486e717441b943f38baa18b21bac44913390d4e08a80b9007d0c6e03b831a85e31c741e8423985e20d4c11c8021104e342a1b9c53f17450d4e5d18baf1756114402242f198622e0461c8c3f04720bc210ac375034d045602e811507e20d4c38186eb04290d4e1a98115007e0fcc07383730d0e1f840f687a90af90dce02e832906e50fce08a805d041212c21a9c115091a01741a98d3b00ba0d5624e839306aa26721a9c4470a750ca61db832906a60fcc1c9448d822a01742468cf709631c74743448d822a017410485011a090f4e1de832a859719fc15784e6847706f42ba838110ea1bbc2a34115807e045411d8cfb059634841e98d0906ce007458287e10cd2348a1e9c23b041233ea165c05d0eca) (ReplayFast.packedGroup 6 0x14c03180bd051637e46368ddd04e205c41908dfe82e303bc6fc40bd80c6014c145817110ea0ecc05e8c69134a29ca0b8c06300aa014c00f8c4318e212c4539406380aa014c03140bd803e0152031c28b1cf6007c0198c6880ab014c016806300aa06e46c74063805a0a2c029805500c608ec189406386fa364c69e8d8b089a2a6a02ac02d0516014c73d837d0066362a029c05500a6018c00f828b00121494642408180121c2a031c05300aa018c0b8801f193e239c642406380a601540318c51195a06942978a7b1e2213f45cb4063803e014e02a802d00a614d4187828b1b45014e029808102e214a402a80631b79014e016805503da1f8426181b909ae068c130828505f610fc0e781d100a63bd401f821b056205fc6c4408180aa00b41be828b0102372a042c5bb155102066d18d4b0066113473d8aa880ab01541b68085017a01540b8826d042e3a5c0408ca107620ac40ae835281033a5c13682170422065c0ae88750e5a0ecc340808084233a5c47b819791ce065a042c0bd005a01540b880850a6a0ab2042c055017a00b40b8808504c2130c15641b983da130c26b81df050902f600f805506da02f20d3c00f0bf902f6137808580aa085c0b880550a5208ec3968063064d015602a8085017a0a2c136821b0012031c77a8033032f321c1588c2e817b0154042826d0436085c15780bd0462049c3968b90817b314c2d5872d185202f437e4127834a065c0bf810383c21b9a042c01f00ab00b41be8103005a3184633860718be15bc0dc81e10aca0ecc0428083024e084402a8c4102622e141ff8c63034e0c3c62b43ff8bea08d44a3405598c215bc303828b18ae00cc3328c5b000629c41cc805511750df629a829c864f0df46a1410382060c3c1ff826f005a0a741438db902d6102c21883271b6d0ffe307810382060a2c137816b081617041438d9d085a367c193c56f10c1040e137802d07fe0a74081857f034e0c9c3768bc88207040c10b43ff805a0274756847b053a11046d286591b3d0c3e0048524851700b41bb8eb71116108c20f83ff0ed505c6016830f09ba05c414543218c8621ca145c215005a0c3c1904103820608c4145432189ba0c8444044319b72181c6df442d9b3e181c6d2440b8c6e18641b0431391ce362a156cc5711ce316a05ec0a1017907e60de82ec82bb02840ae802c817b0c6403ec47b08b6115405e802c808301f402041ef8836154a077cab11bee19946a840bd8ea20ab2039c3130c3900b6039802d085a07e2039c01901de00b403980bd193d01ce00c802d0d7600b400c81ef01de01cc64c83170176069c0d18363129632721f3c8bf193503be0f7836d01dd090e004862a81df006c07741419cf629da077c0ef005a10b46cc83e71b7903be01680ef081607bc0d782b304f2090a077c02d028210b46dc8c5b1b6e363c6dd8dbf0c0e09bc0774141805a10b46dc8c5b1b1e36fc303826f11d6011410b82b1088208bc2d7805d0b8e02840a0859a885b17040f7440b8032316a202c22f03f50c5670d80451c4107be0f7802d03f207bc01680190d7507be0f7802d069a0bbc3a6831516ce006426c431583de1d34051822d04c21104016831516c601145b4431583de1d34051822d04c2110401680191936011465041ef83de0c540168b34862b00640f7802d18d907be18a81ef005a2c4a0f7c31503de00b457641ef862a07bc2d2802d16ce09bc10b8231000e2b5a18ac315003200b46244315803600640168c5b03de00b40008847062910065c28c2b07c308c40aa43d5803e321a166c5d115a507be01681ef0006027439c875900322c8c58982cd15ad0df61188bcc863b006c5a241ef83de00b418e41ef805a0fc400181ef013a00b41f8837d0ba218421bec0190ba22b5a18ec66d18910c562e88b8c861b00cc63d428b846a3522081cbb104662f5205ec45f0ace151432a860b017a0d82016c02d020611c44738ae884e73a1c0228495088223cc20240cf814612a406742218ae6097a0a0c5f308161254327407380e621ba016c01b0059040e00f802c81eb17d42ad402d861a00b405183150b021d34116845513120c74081824b090e0a2c07a859a82070c5401680a30b020c3418e81a70e9a0884081837d07c205ac116816704e6098422080cb1cf600fc0a083d487c33214659848915ed0f5616d83e10c522e6464383d514f90f8602288e719010df6186831502d6040c18e81a7005a028c2c082210e9a08b40b3827304c211040658e7b007e050416d801906fa2d3c5bb8add14aa0f562b783990d6d0df616d837d07aa011452b856f073a1ada1eac8e716950df656f804515b50c7618a802d014608b41398279063a090e09c805f04860ae4145414d85860534095858709c90c7618a802d014608b4130874d08821604186810307aa00fc1be831d07c232ec65984a30d490f863868cb1008a32e21bec103062a00b4051822d04c21d3422085810032239c1be43d5862a00b4186874d014608b40b3858104e6032a1bec445169e1c345a64221885a10c422a827f049a088218ac31506f90f161ce836e862b00b40518e7b06290df61be801907c10c9e69f81a71a910c5618a80190b7629c218ac5bb149509de16181e703be187a016c3c5061a00b42c0853901420ecc2e0803f062a199c22f835f0a72182c19385bd091e)))) (q (q (ReplayFast.packedGroup 6 0xcc065404188e201040318059099d018e02c802d00ba010403c8063006639ec030807d015e03e43108c0710e611040db82f107ed03e63108c0c815f069427e80ae80fb0184136807d01f221cc3768441181e011460440f984da1bb4603407d9d2e0abc093406380b21c9c020c063005a016402e8061008201f46cc8d43064e00cc73d8089154101f603080f900c201f401986211cf630346048a630eca1994603407d80c201f2020c05d00c201046cc862117990106030804101f3032c3108bb88083168c020806100fa00cc3108e7b180e02be604866514c501f62e88bec80c701640158db51ae200ac70b80331cf62b1c03e8e5080b311c40848033018e0164084811700c601840198e7b025a02bc1cd804701f20ce2096c373003e146c52c4059821200cc06381090066045c73d806300c200cc0c8851b00b1045e084802d04110426031802b079614041ea4105873a011a031c10500c6042408b8129025a21cc43a844107660cac3578bd8825b2f4430d8dcc825300cc4234117805600cc73d8aa31b820e6c3f58874821300cc73d8109108e08f42088a5d015a2f62084c02b006639ec5518003001211346a2410580c604140158d9b1b4a04243b98d9c821336940158d9b1b3e15bc4ce876d08820d8c29982b6820b018c6d1802b1b36315c225899d1b49018e473806281f310445e240af8fae296a056c49d1ded018e031802d0b8200fc07c876506fe17040828d5b00c235746b1816b176a15a42b786b1093a0e2c09680af015a267437b871b08821334184410580c21d940828bf118fe08c400c8b490b2e1f82082c0610a022fd411886b11c5903e6031802d0b8200fc07c8d5d1ac60f4c14e8b0e81f3170414e80610ba22b4c5f983bd05cd018e01580630b8200cc73d80f90a362a5207cc063005600cc73d88470ba2021628d8a6480c700b42e0803f0056356401585d100c22fba02acacf00322e0a016c47101f200b40318085005a03e46ee80e701f6041402a8b34820b00b439b80f9805a021407c80c10066000c003823d08222e3207cc0f9005a1c9a07cc085005a041406080f9010a04140608033005a316c0a08c9b047605c2082c02d1b3238841588e1b04763864320856881f3316c2e08c48819736642e08d56817b15646dd408588e200b40158e17005a00ac6fa80851b6a00ac72b82b10b86325a042c02d0056394401985c11ae239ec563807d805608ec3328e4e80f300ac37a402d88e200b202ac0030fc2130c0c4802f02520d7a016c02b005a0154016802b0f8a377a016c7c5005901660158a9515460dcc180402d805a239c0158d9b1c520ac402c402d805a03ec1be86b30d0e058c03c8033031101e611d802b1c463894015856904c216ac71440738b82362a02cc5c318f9015639a8e8680a70e4c03c8108808300ac20c402d91ce1f140158505168d00ae016802b08be1acc29c85a50b020d7c77a809d0146015432d8053008208542e0805906190106247804080c70de46c74059803e00cc6cc4055805a00ac2c080a3013a117c1af85a50a721acc32d848f00a60154020c041022e176c18f4055805a00ac22f835f0d6614e432d83d707660f7a029c02d00561604051853908be1acc32d835f091e02741eb805310e60102029c5d7084a100c265859f04b2182418882d90c3a073c2e281ed0501010615080730bc500ae0428053005a00ac44583770846107c07c8289070a0a3c1ad402b80a60154020802b00b207146de405980aa0db402980a31cf600ac13b803f008202141a68063003e314402c8e7f14f5018e6a58aa91cfe2f5a02ac08500a63c4c3a680a300aa010473d800900c6032c03e875f00a63c4c004803f014639ec1a68341003e314402c86bd196d02164f6805280fb36f40428da280ab014c02080a31cf6090c3a680630196015400f8c51195a12c453d4055807e368c6de8aa90e323762020c0530146031c02980a3005a1d3402a813d008200fc03e80bd11ce27b4267801f0282160c5c640bd80fa014c3a68055005a04f4020803f11ce028c73d89ed00562a846a185831799010616181fb02ba13ec020822080fb014c3a680550882028c73d8875005609dc1d9803f00fa02f463d8271062902f633383d480fb2a743408d9880ab014c05180bd0322032c01f844100fa39ec08280551aea35e415a8c4880ab007c02a8a6e820b014c0518105003e065e0a08c9b02e3199464c413f848208a2082c66100a6028c73d801f195e12c453e40bd80fa014c0518e7b00c609dc01f80bd1a86353438c8a8c817b014c0518e7b017a36dc074cdb90cca2a8205ec66100a6028c73d851b155501f603e8053014611ec0c880a30882032c05e803e81970b0c30f857305fa032a05ec01f18f6321c64084a30c0e011442985f080fb014c3a6805313da028c73d844100c636646d28c571b3e09dc54e8bc9008a00fc09284a301d20412031c0a3005a0acc3f0818900fa09e40da81290083028c25382bb027e047a01ec01f194100ae1c0887510e6028c0168e7b056606f42ba803d0056010202ac39b067214c41c84053805a014c02a85350eba0a2c016805500a614d41438063017a0db400480c707e60b6c0df85790a4a31a46f18de104e225142b7884e817b0c3c6c54063805a04c41fe808080ab014c02a8c750db60df4016405580aa) (q (ReplayFast.packedGroup 6 0x3cc01f87030e56024c70d82cb1c3d03e601680ae81e701546ae40b388e202be06a80e70166027c04680f30e0612ec23480af1c2a382c63c8e0f01f2384a057c0d501ce03cc0b180ae81e70354059809f000212ec0798675024e045408e40f98896181c07c41278002045464440f381aa02cc25d809f007e03cc250848d024d02ce06a80e70166067405980d501ce04b40b58d5502de2fac04c86e5007d05ae06a80e702d606cc1ba8c80836701cc0738021067e00fc04c816f171105ae03980d501ce05bc5f68c7b0132112438183fa825b02cc0b580d481670354000812d0166379c1028df2816702cc06a812d036606d424e81b90562086411980fb0a9a06ec1e880270002392421b8713069506ee0008c91086e0d2c1ca836e837300fc0b7809917fa1f840d180b917f60e2c1a388be836b02cc09680d502de2fdc64480990cea0f440138e36836703540b78c03013219d464a83d1004e3932096c0d5025a06cc39a848d01fd06ce09680d501e61284246812d01e6008407d8c9b03fe009c64f40f3825a03cc010849f1d1632d2096c0b301aa04b40d986d706ea1a320d9c1b301a904b6096842b007e0264010816f173104b6010816f0c0102ce06a812d01660264623867507a2009c6b6416b81ce05aa0d9c0210e2d06762688dda8313395c0208e0882e3380c19f8df482d702bc70a41278842049a06ac84701a9058e0108c7b0d16320209fc4bf1c8504f60598d6681ab01bc01680d480df01bc0f684c30fc2135c13c820d00be0ae411582e1039d035609680d5027e05bc09e413f897a2fe209ec52b1bd1035606a813d09722ff209ec0d5025a05bc36240d5825a07b406a84c30fc209840d1817f03a2073c157821b027a2f6a06ac05502c6035424e87e1034605bc0b580210a5e1f5c09f416b98d6045c2978c691d1229ca06ac05502de03546f9416380aa05bc07f8de6827f376c7448aae827b00845c341278042327a002c091000a11f207fc02118d903ce0108ca081ab008463b40398122001401c40af8042321a031cb9114b219945c44059885e0d0a02ac0550056018c02c8b1100561b0a02cc0550056018c6b7813d00b200ac03180a31d6e355473d8a9100de359438c803e80b300ac02c405580aa1be402a813d025a1b24037803f1ae21bfc2388e871ab1015602a812d007e1c0405787c5027d02be02a812d007e0fac01f8d79189217fc07b8d76812707b43f084c30f1e09e401a857c80ab049c0b580930366015406a801902c5024e0b5813d024e0b0c04f812d015e1b8c0b8822b048e079c2b980f304f605e406180930ea6020a079c0ff01aa055c079417187060e2a057c0af1771049e096816b02e235340938d4282e304f404f806f08c2139c0b88e7b03122a6428d8d60831312741e883d315c505c65dc8d571aee05b4624416b827a027c75b41638fae2c3a07cc0f9065505062508106827b04f40a0807300561b3a0a0c073027a00ac0a08cc302c63504015889282c701cc0158d4f0dca35ba0aec00b0645050609e80730056028473d8a911d6e35542dd8d64827f2ee42918d56827b00b4096c0731ade01cc6b28073176e359c21587d71aa9049e0c28d3e81ff2e0c0ab8bc281e71f5c6b040d58fae3112057c6211aad01ce3ee806380c602ba038c4a90415018e07f806300e20cfc01f407180e201cc037c1ed03ce07ec339827900de1f82038c7dd016601c405080ff007e0cfc0314071815e01c41e080d480e30354038807281df114432c407180e206ec73d854f1525035606a88c901de02bc013807281ab035446483b7016603cc3a4803f003a199c58d40f3853a01ca06ac0d51aae174c0778c491af2354401f82b1004e19ba06acd511aae35e46bb80ef007e0ac447580d481df1d24059c0b31afa35d46c3818501e502ce07980ef004202cc6254117876e0a42059c0f3108e0ca405940f381e61f72084c001090903e61d988e505d61aaa079c8c901e6008407c86331ae21bfc74540f98002314c1028c4881e7008475b8c4481df00840738c4a81ab0cfc62440cb85c60462059c671177102be00e814e80fb104c30b407b80160e2406a807b041e176421940798bc60b1c286830680e7008c432406784ea04fa031c02118a501664368893004621b2025c7c5007d01061098058805b00b4020806300e6363c03380c7009501ce2e0804a80cf007c366404b805601040318df50096039c2388ddc809701040318e7b005637d4423800317ba002c6ee841100ce363c0258df71d3621ca025c02b0082018c6fa8d511bfe104455889df13c2069419b833907f20da41b583a109361424752817f003e194c11b804b01e602ca033c063008208ec6fb804100c637e4001800b1bba39ec29480ee80c711c40178041005a019c03180e70a85019e020802f00f201cc11c839b008e211c0338be880f301cc73d8aad1572211c24e852314bd01ce0158ddf1cf600ac28d8ab2805f11c40208063005e01e4073807280f3031c017c063005e010407385011bc900be016803f00c6010403c800300c239ec03e87e1034600bc1ae83b306562ae42978d5280f339ec02080791662146c526407d9b162a6c0338bc680f3010427f851b0b91018e020802b1bbe0104015851b033a2aca020c47100b2018c03c80c7008101e6019872680c70164020817b018e) (ReplayFast.packedGroup 6 0xc464c403d807a005400f80e1027d05360a682c502d903260e18389019105b603183ee829b0b1400a83d9007a0384010813f890a30fa093c2bf0455046e0118e428233008c1ec411386de049a087c28305a104360118e388217008c71a40f98056062206ec32f1279036e00b86c6819f00ac23340cb813e0532062c07301f1030e0868044818301546a240b982f60302013c0270089024e14e804480ab024c022405388260e2a022c04500aa014c58a802b05d101c6625802b188d01561f8804500e6014c5888b15162e015405c8b0f162601c479c851b149101c6022807081730114029807308e22c42038c7c515f5014e02980450989014e029804513da015202cc0551899011602980b905de01c402980b900b201145798af715f2079c08580c280b302e40388045007e01645798aed067e2be202cc02b15d5011605c804500e2014c01080a300562d0c5a985bb0635011602280c500e2014c05c802b15d62be457b8af3076e15ac0f086670d0200fc5238059058607ec78882bd044103160388aec808b0cbc03880b900a60314010802b008a2d6a062c0cb004202e401f807100a6028c0158b5b16ae2d7406284a316b217d432740cb80e202e4010802b16a501c600e807080b3028c0158319027a1ad432884a908d614743a583ad00b1031601580c48187014c06d84a90226131c05182c303ce07ec06780cb04f21f7c061811903ae1c22065c0a30586079c0fd85730fbe032c12f40c58d6a109c328407180e2006409f4071817200ac00c8c8f0032037406280530172028c015807103ce3254130827281bb02e400c80dd0172014c0228071818a02e401f801900563254251810e808b028c16181e703f6046c2b9826104f20114038811e808b00ac171805f03ae07dc3848113044a110470780451c2904fe05c80dd80a6028c01584611925031600c80b90056322205cc0c501ba2bbc01080dd018a2d545af80b900a6146c528813f02d7027c73d413f96be1c1474340dd803a031400c8c8b0172031400c8604818b05ac02980dd027e02e40b680c5088e2be20b6c0dd027e2bb20b5c0dd027e2bac06e813f15da140457c413f8172039c0298461027e037405c80e702d62dfc056843482d7112c09f80dd0172014c0b683d1135a127c24e8b7d007e2b7c0b1c24d03f504fe06e80b901ce014c2308b6716d2112c5b1816d008a26b456b826104fe2d92087c6a5191d037600e80b9021e08ec00c80dc821f02e400c80dd021e239c05c410f8172039c0cb40dd991e122464440c581ce118457b40b98172031406e84908173031405c801d05e902e600580b9018a014c780810f007e00743068b6708422da206ec01d018b031409f8b4302c6014c06e810e82c72d745ad8b5516a612741e88aea827f03140298471168e04fc3b28053168e04fc5a58b5103f22d3a09fcb511696053c5a7860715d20f4422584a10b662bfc130809f0459037613e81fc818b031409f80b90e610316062810f00a5031609f80c51c2a383c70583d31c19031609f80c51c8638f471d8e3301ba3902062c13f00a6002c780803f0032031209fc23b00a604fc0a7c27d033e068439181eb039a089c28180c308c60e8c360413f80a611c409f8e291c4a385c71382ed077a1a940d1856b0e0605fc0f081d10ce504fe00c8c81190e0f4c63d40c5818a3222029c13f0182053c02940c180a604fc1cb8053027e058c06081710ba205ac01f88f70e5a2b5c522876115b505ae2e8816b083a39ea0b5c5d100420a340b982b10436098419d819f02d6068c259417392b62da20b8c72d059905ae5b78b610ec2294a060c13f02d603040b8813f00a605cc5af8b6b076e269452885d11e722b620b9c5d100c22b7c56b868b15b5030609f8053072e05c409f8053007e03045b58b5f0e0a3a2a060c0c10c1a2bb20b8c05302c604fc2484163827e058c0b5c39700a5058e0298163027e00840b583b715e505ae0058021071e0e541a58171086e05aa0b8c2f705e505ae2e88aca82c704fc0d68052827f0074029c053005a1b3a029c02d0dbe04fc396802d00a6174456a413f805a014c5ae85d115aa01842e88ad516a600fc5aa8063168603045754063800e0812029c02d00c61cb40b1813f00a623dc0508eb702d605c42dd8ac282e33adc0b583bd0ba22694530416b8ba22faa029c03f0562128c02941638ba22fda031c02d0e7600b4031816307a600b43994163805a04fe00c8c94827b0044191412d834605ca06ac5ef01aa1b52093c0e1007d03fe02a8bbe818b1cbc647406380323222013c09300c6028407f829d004e1a1c1f881ed00420e1c2c840639d6e018c07f8127073207b401383ed0aea0312093c02709a103fe031802700420e744638c7280c703fc013c09300c6028401f86e50126018c050829d004e07b4010868719420e1c09340278126018c05080270539018e0108e7b00e63adc0f687e10aea211c0d184fd00c62e4a093ca7d196a1d84643411d876e15aa07cc0551ad103560848c8881670edc34040af890a00fa049c09301aa02bc04d8223016502be0168093015e03e408e81711bd1047607c86e5015d03e6049813d01aa00fc08e8099024e05bc07c412782de17aa08ec7411bd103e60108bf8816701546be40af827e024e06a80e7015e02cc0f687e1034603e404d809f0976))) (q (q (ReplayFast.packedGroup 6 0x25ac551808b0b6e0a5c6e0408b9b8a1a7409d8e9480d700b40bd809300d6017a03bc5e51b4d01ae016817b0126197c0bd809300d601dc0458bcb18b222746d78225086e0e9c097407780ee24cc2f28021044a319c3458c5c80ef02440588021170a319c118851f023a060c157810280d705ec049807700d602465e9823109c2085a035c06b1796022e11883cf18b101ae04580b100d6270c4df8bc9046213f410b8219030607d41328269059212bc227801d1b4a079408e406b8042024462e8c6711ee01aa058cbcd04620f3c62d407782f6024c05380771b5a36e46cf8dd30c260e640d5836f154a1ae442e407782f6024c03b80b11b4e365c6d4809d0b760a52058c17b012602c43968d9a816305ec04983c118b603bc6df407782f6024c04580768123008462d876114e1022e0108c5b18b20cc462b4087926636b203bcdb30cba3162035c0ef0801017e3548d8c80a70084633404f893a064a007c05f005a04c4029800f07dd00f604880f11d05003e0278077004600f40ed8949001e39145ae81e31c8d003e0d3822f001e007c00181550da62bac1e98c8e807b013c01e81a704aa03ac0354077809e00f402f80eb0046069c12a86d100d706fc19681db053e0202027c02300d6013c011838d08ae0e6c0118391067205fc00f8495081a322c20480a10251013e011806b009e008c22b801f020a3252027c0d5007a005c011808b0d0a0e7400b803d11be10a477a807706920f941e38123010e00d441081d1009d022e560832311be02841ca8a8306de2b1201ec03d00a7017c016404383860d5c1c48459019100f601180eb08ea02d401e800f00a6010c72980db02363872021c05f016a014c01e80430116039c0b2408b883637d411a839f1cad010e02f80b500a600f4045804301b601f471040438086385a045c1db1bea37742098683045e0e7c6ff4053816a017c029802301161f5c058408b80be00f401180530086022a029c90f016a00f405b82350216036c029410b801e010c00f80031c5205540a4404383b6017c0758042816f017c05a8023016e104c06d838b1bc9036e075805f007a076c021c1910d06036c196825d05aa02440ee403d80be010c08580b5007a010c011810d0836043c07380c6821f154c563410d80be043a021c03d008602d402f802301621f5c045c02d1c21010e021803d004602d4086801f0116243c63e410d80be007c05b89450fae1fbc27a80c6808700f401180b500be03ac0a6810d121e2af201ec043007a017c085c023022500f60118043007a02d4085810d803e104c11a804911421fa42c684db04da098c23984c10cae114a085c05f005a38ca01ec02300be00f4021c0430046017c00f802d192102c60168e3e8087042c05a80230086007c086808b882608d402488a1073a1fa42c6849709320e3c13681950c4a11cc05884c10a5a0d3c04585710a6d043602f802d0d09010e05a80230216005c08684850085043602f802d1581042e011805f016a02dc209838b005a37ca05bc02d1bd1010e209838b046a01243f48e93092e099c05b858f05ae010c09b40b5824e02d4015810a816b04340a88153024e00ac00f8727016a32220a9c00f1dea06b2086c02b024e042c093815300ba054411a802b02aa04320a9c151024e054c3f4826b14ee07bc63d4127824e06840b981ad0056008c7088e4b0cc2343a093c15102e608d40158023024d06b60ed805f01d6064434180db065a097404081dc834305cc015812882e702840634153802e3bd20a8c02b07e2008c00f8407018d02d611a841b0fd2163419b8367011602d20a6ca5f15661f5c55640cb83460c1204bc02317ed017e065824b06ae032c1258009037e05cc0c781d901fa017c0cb82bf012e1782076c50b09de03b408f40cb829a032c0d0815301d6020473d80e702a105360d080cb0012149409440cb829a032a0d0c00902a603ac0d0814d0102006c00f871515c22bbc2428ae88343054c06581a10e0603ac0a983cb07f2007c37941a1819611c4094c0230251032e0df80cb0b0e067e16181e70ae61b2a0cec1cb044d047e161809f023d033e2da8541019d065e28a848b0c06169a029c05307a9064e250805c8313008c601417f88220e2c2e7833882e708fc199417180462fe20b6c2ab038e0ddc122868e82a7028c063414d801e0b0c2c3832d03ce1c3c0a282ff00bd04fe0518e7a8263008c00f80eb171500c61b1803081d704c40754127803e049a094c01f07b229d464483c51861049e1ec8155186103ae07581290492026c0934129802a04a41e5802d07520054094813f1bca339463485a11bb504fe09483a9002a04fc011826b19ee16ac70a413f804631e2094c129027e0a4a0a2c1d5031608040e7413f8026046e0738002822700b471a410f805a382a075c0eb037e093c02f40f9842600b201ec02d1bcd0056112803d002903560118152802b035400a871107dd035600a8145023619dc1ca811301f1005606a810f002a029c4f6801f194231b464e80031d2a0ac430040d5821e046c4f680a7002a00b409f8003013200fc0a6833f1c7e37a410180d4829b39a42838e08827f380c65285130b09046e00a8003013202ba07cc0f90235043e087803d807a0a4c031c9ed005900f60a6803d002a0384031805d09420fe420686950c960e541b18193003e) (ReplayFast.packedGroup 6 0x4400680a304263174007863e8023004c006801f0022028c04d8bcf00ba01dc6cd83770d12222c1ca840d003201ac01d8aa3024a013202ec00d003e0044051811a80270044051809f001a1afa008c01f001a004404f80130096008400f800d0022039c04f8001015e365a008c01f0022003404f80a30002161c1258527031e0a64046819d00ba03f40098197040e09ec1818989019e14f423483a70042238419588e50aba36b202ec011001a00041258527003e039c6d280b102da03c2008c01f001a004402e80e701362f2404f8cd5009212846d2405d80ba0004006801f090a004a02ec09f00f614a402e807502ea027c0a78039001e00fa03ac05d013e34dc225802107ee2244687405d80f6026c04f802100ba02e46888075174502e605c8413013e01241fb844b009e34ea05cc09b013e028c1098bad017209c416980bb00a9017604d809f042603245d180c10df611044ce805c8193104c02483f70882030404f80a30ce9030604f8245056e0ebc01f407b8136027c064807b1752104c698838b00b901ee06480c104260004192807b0bf6138c20983f480f7026c051807a8193027c00080c88183027c00080c1019334b419281748183112c450809b013e00045d4832500422e8a006c0a3000201540d780c10316063410f819b001a07c408140c18362015205cc44b0e19010601580411b2101b603680919a8202446c6406d83b60ff405c8d970d060cb41128db304ba03a4171839500d902e61cc80b781d236ca056c0c100563502054cd9101ce362a03ac41301a101961578219045e191a02dc4450852089401580a900b6037c3288745119e028402f80c50b82061c03284c90b32150431a405b81b202a402d8445085208940158075015a142c28784e901ca017c0628187075a162431a4075890601d437440ad80b60332054c429032221dc032c07500b610a421d86e90002237c03287450aa202e425a82a702220f6c2df81f280cb1ba402d843b0002237c2148225026a0b940a186030152044416f806503e5016e02d80758142057202dc2250852111406482a9005601d4220845d07ba035c2cc85b901b20e5402d84c3015a031401f805f00460dbc00f84a4815b0324214802b001e02dc05680e986de335a02dc02b01921ba4154807508ba036419e842907ba035c2cf8577088a089402d80e304b2003c05b810b022e00743338cd681c70b8416c81f281b310a446a40d78dd202a43b486a0815305dc26a83aa80eb0aa43748429088a08943288745119e00042a88ee9017201d425a84ed00b602a430185bf03b902a62bb859f0b8a02a414082ff05820c443878258819b00ac23540c982ba032407c802b01461704013805f1add032607c80538056014a02dc045019a06c43f6805a817b2f2c1188d8c8173028426480e2815b002c30a8932811f0e6c73e40779b9200a408e836e80cf0e642fb4063811e073a01cc039005a00462888daf005637140318cdf1e02004400580ad1b4100462888daf00c6337c780802b1b8a027c014801110ba36843eb8bd480c7318c075802b0052019c4f6806280cf00a42228dc50a220fac6d740639b8a1a8c25b40398a2236ba014c1270027004c05c8d98802701dc064823d0026103c6dd8411179a10340f4824d04fe17742ce401380262f342088123047a369a009c0391a86039c0098063081e36ec01480c880c7048c0318da680730324033805d1b6e05ac07440058072001205cc5e51b4e00ac07b888b1b6a36f420680d118b5019e62d80b9047a00b406b8dbd18b602f4073806701f610342088bcd000e09340f4827f01b20be416e80190e7a01aa06bc5a3017a00b40738c5b01a2103420880d71799049e05b8db4824706a46db4031872a00c208ec3991b69046e0108da8822f045c6d383bd1b59045e1df83b91b71044e02f886c80730a941518038821f170402a41038b82011205dc0bb025a0c5a035c06b163e2c8c1cc838f066a0ecc1b1835106ba2c82035c06b02062c9407b888b165a10340688ae4821b042c02280230205042e00785c1020700ac03540c38362052c004818d01860a6c0f6819a8123084c04840f980560462078c0211b6503be0e98a9e81d700846d740db8042363206ac05f01890326016807680b7016c23e40b98042369a05bc02b00ed014e0298db2816b01540138045014601ba058c0fd0d05025607c8c5880d7056c590405f82f601ac02f8055004e02e401587e1034600d4058852f155d00d605c87e102f6015434380b5016207b43a4800b0afa00d404a40b5817205ec01380b102f6015401587e1037a1cb40b78beb02f60154015816f17f6113453040b182f602e402a81ed0d0e23dc1c3405f805a024402f40ad9b76375c0568aa6812300b4043408b805601046da408780ee021c035808b012202c46d48db3020a2a7c0088204816302446d9817b016236bc11985f502d221541cf858b007e098420685c712d6125418585ec816305ec1128bcb04620f840c1803f03a6028409e8a9e8123014c34588f902f60cfc3a4803e811701ac34f808b1b66061434f83991b6605ec6d480b11b56199404840b19b521a7c1cc8db3016236bc348836f08362f2c313884681630e646d9817b079a074c048ca9f06de23dc01f408b80a606ac0bd833f007e1d841cc8691022e0cd4206849506c6)) (q (ReplayFast.packedGroup 6 0xbe00e824d04ae0242010c0e1002e36a400e8677072a00a43f78cd6803b00a400e8a9f073a00a400b8da9008e004a00ec039002e36a401480111b2e007466b8f390fae2f2a00ec5e70051005e014802b003a008402d8017153e04fc0364017804200bc00b8002805f008400e802b005e08945e5402f803a0fc4056802100b6157c01c4021805600746cb8021005e00ec09f805e8077004c014802b01de03d41b28038805f0084015801d00522f2c02f813f153e03bc017808f19ad00be00e802b153e022411781fb01790086015801d005e350200ec0430072016c024803d0d36010c01c803b03f6091c161801903ce015c014801d0042003403580dd0002077c0bc83ed033e187c62f81610ce501260b9803b805e00ec01f80490051010e0158029005e21b401d803d008600fc024c33f0025010e2bf82c303ce07ec00c822f003a01ac021825f07c6018a021c029076e0b8c2b0811e807b00ac0178112807700a40068aa5006a009c6cf40018002048201bc00100dd00d600085ba8067000402840318002211a017c001018d0096000822a802b00146cb401380a6000475b8dc9002a2f646d280130ce236ca009cda51b9200545ec8411002500566d28015005e00943098028804b00b46d940159b9200546e4802519c500be0068aaa804b00a43068024802b00540b18038804f000475b4025804a36ca009c02b0025005620783f104b60052012c02b1b9208f4000802b1b9210444238bd8803300042b140159b66004e11e8dc880070004001401180023a22006c0011cf50016014802b1b361cfc3754001802200ec014800d000200440174001804a0fc40028011002a00040878daa800300040088015004a0fc40878db2800300ec0088001003200e2000c015002236b401280e71b2e004c1f8800d000200c44368037014a009c117825504a20864157814500660744414829f00520d140354033804a15bc00089710aae0e542f48898804f00040134031802200cc009401980220054012801308da01f41f440058002001419280110062006400a80431a8100660088018800b0014010801100620094073800d005a365a018c02507e200040a38054802700941f88005001a00c4009801f0151004e0098001064a00940068877081a00546f3838b1be5004e009800d002a00b46f54031802600941f88005001a000402a8147009e00846f54013804a0fc4002800d000200f4027803500aa004c00a8ded1be2112c1fb840d015600c41a54035809e004401a8004807b004401283f1001a043c054403b804a0fc40874025800a007c012800500320084015800d007636342e08d4e80770274050802b000a00ec5e58ba3176e004c6008253180500ee015803d0076365c02d8039014200ac66b8e93056236ca01ec03b014200ac6d98029073203a201dc09d005617040624035801a036a019c00d010d009608780250022022c087801102360012013c18f031a07440654025821e0014006801f1b21004e0008147027201240c5818f0382004c188825505b2073c0cc82c700f213cc30e401580420012008c01f000b0044002800f002a170462b4015802a00440008025004e051c0338c98804f0054008800f00ce00a2012c0150022003c1b3802500520e9401d40258b82004200ac04f1912001463c80e70daa0044007897b12fe323c1cc8489071e1a441da83bb082e1054012401382720402008c013000a003400a801300220034073803300e21b541188371012a024c0068034802b00b463c4013801a009c039834d002200340118086802300140068c6901ce004400980270cd5004e006800518d2039c63680110002003c62a814707320fb46384005800a003400983f1014a005401e8c5b009a015201ec03d00260fc402a800d000a0134052403d8026003400283f1014a00540848c2a8027004c0028059001a017c039803d014a3174026c631029500f602c8013001a017c039805d00b2004c006805f00e6001400e803d185a30ac61c8ae100ca07b4059870f14d900f602c8013003a0894006805f00e60014026833f021a319c112803c809b3184579803d8102030a009c02300b1001602c80fb007a00140118012800b0164050803d0132015400e8aef000a030a01ec059007a0134039800f00bb0724014404d809a016201ec03d0002081465a403d80b2000401e82050c9900f602c803d03da10ac356403d80b20d340008205016600f453e40598002013c64480590da6081464a4059809e00346448c6b0212322c36a805b19223a4c1588c94809f0034016404d80460062024c1d9020100ee0348a708033003402f40139856028462e401198de00ac63540058c8e06c4002400d801a00ec0738049071a0034024809f0ada012400980110076006464a80d30959004e024800d0022004c0118c8c8027004c00681a500760044000804f081a02ac1b1804d090a0f9a027c03b0022027c000804d07f212140278ca0809300ec02487c5009b004c0bd809f007d0126008803b01ce027c6508c7b009e22441fc403b8022084c00c8407014616546548c9706de0e54344839918f90066011800d802200340518c5d01ce315c04f800118b60a6408a40138032003c00680290032003c008800d0026084c370817d093e012401c824b034e319c0828a708033004404d80588027) (ReplayFast.packedGroup 5 0x5002a00b400880270002001400983ca8003005c009802700120004002800f1aae38840068abb0062001c05f852f03a638740d281831c3208bc0018025001600fa00bc031002e001c0098027000a003c00480f30a02004401380050026003c71581a5030208bc006802503f62afc157803f0e06041a00bc0070026009c004801710e6110445087731c5d005e0048005001e00040258003800600140078191058607ec0f38019048e05e43398159010601fc1ac815e800300140138013063a001400780170012006c00680610001006e01f87c50011005e004801707860b3a00bc0110012009c002800f0026145c305850f0956005c01f801b168a0dec3c74017803a04aa000c00503220b0c0fd801701c60f240008361003b059c0f34017800a064416181fb01c603b40004013800a008c00988e7002200140188007003e325c00280230c42004a004c009002500560118013804e003400a801300221a1400240138026005c24e87d71dee00c453040178232001200ac38d000900460028023002200540158027001a31e401a8a74802b0014011802b00273224008c01f0009002e1578140800f00440058007000a003c07f8c0700262f7404b8005181e003c439800d08821d0c3318183080a00fa009c00b042600240168bf68023002c0088c048017004400380050016304400981708017008400280070016005400b801d00462fac0998bfa80430054003800b000a00743b98c1d02ae2e4200ec017000a307c5fa84810311005e00b8c270662300c006851b14d5005e24e8ef70d160034530877314cd00560038c1b184600543b98bfc802b002c61084471845002e00280230022001c0058c1117f2004e240800d010a2fba005c005000e11fc00981330026002c3b98bea8017004c24e8ef700161dcc009c011000e307c60c8009180612045fa8559036e3092008c027005600245f58bf7005600d4005c00d14c100260118004800f001400780ff034a007c002800f01fe00342978a58800b000c0048007000a011401b805500560352003c005008a01540538037000600ac05a805f08c90016002800700520d540094007802e23e4002c029000e00540028013073200a40238017005200740058011073a2a8a005c013002e007401480070082002c780836f19b500760038005003a005c08e401d919600a200ac471000f001c0138014800f001c5e58017043a36a2003c0290042365c1cc8029016e001c01780211b2e3ce454f8029073600746a080ef0065007601780211b2e00a479c8a9f0736007432481d10065))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27436 : (runProg 6 (evenMask 217) (s27436,get4 s27436 0) p27436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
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
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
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
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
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
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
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
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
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
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h69 h75 h85 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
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
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u168 := (R Z3691 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s27436 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z5475,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1232 96),(R Z6572 u101 101),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2116,Z7263,Z2116,Z2116⟩,⟨(R Z3207 u125 125),Z7712,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5741,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R Z1407 u75 75),Z6933,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u112 Z2269 112),(R (R Z7358 u75 75) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3656⟩,⟨⟨Z628,Z5872,Z628,Z628⟩,⟨(R u96 Z1604 96),Z7073,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2462 48),Z7450,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z4936⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z6260 u75 75),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u68 Z1854 68),(R Z7173 u75 75),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2958,Z7550,Z2958,Z2958⟩,Z5179⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5508,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1286,Z6632,Z1286,Z1286⟩,⟨Z2165,(R Z7288 u119 119),Z2165,Z2165⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7747 u101 101) u125 125),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u65 Z450 65),Z5788,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1446 96),(R Z6963 u101 101),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2314,(R (R (R Z7376 u75 75) u101 101) u125 125),Z2314,Z2314⟩,Z3829⟩,⟨⟨(R Z670 u69 69),Z6064,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1652 96),Z7098,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2483 112),Z7468,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z5053⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6320 u101 101),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1942,Z7192,Z1942,Z1942⟩,⟨(R Z2998 u114 114),Z7594,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z5242⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5649,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1337,(R Z6710 u125 125),Z1337,Z1337⟩,⟨Z2189,(R Z7307 u75 75),Z2189,Z2189⟩,⟨Z3393,Z7780,Z3393,Z3393⟩⟩,⟨⟨Z492,Z5816,Z492,Z492⟩,⟨(R u85 Z1506 85),Z7002,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2362 48),Z7401,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3879⟩,⟨⟨Z719,Z6136,Z719,Z719⟩,⟨Z1756,(R Z7127 u125 125),Z1756,Z1756⟩,⟨Z2674,Z7492,Z2674,Z2674⟩,Z5091⟩,⟨⟨(R u68 Z1029 68),Z6410,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2002,Z7212,Z2002,Z2002⟩,⟨(R (R Z3049 u115 115) u121 121),Z7612,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z5280⟩⟩,⟨⟨⟨Z292,Z5704,Z292,Z292⟩,⟨Z1360,Z6908,Z1360,Z1360⟩,⟨Z2232,(R (R Z7328 u75 75) u119 119),Z2232,Z2232⟩,⟨Z3510,(R (R (R Z7814 u101 101) u119 119) u125 125),Z3510,Z3510⟩⟩,⟨⟨Z519,Z5853,Z519,Z519⟩,⟨(R u96 Z1556 96),(R Z7053 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2406 48),Z7421,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z4848⟩,⟨⟨Z765,(R Z6202 u101 101),Z765,Z765⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7146 u101 101),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2797,Z7529,Z2797,Z2797⟩,Z5143⟩,⟨⟨Z1148,(R Z6503 u101 101),Z1148,Z1148⟩,⟨(R u112 Z2064 112),Z7242,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3103,Z7691,Z3103,Z3103⟩,Z5389⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5487,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z1241 96),Z6590,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z7268 u101 101) u119 119),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3223,(R Z7717 u125 125),Z3223,Z3223⟩⟩,⟨⟨(R Z374 u4 4),Z5745,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R Z1411 u75 75),Z6940,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2279 112),(R (R Z7362 u75 75) u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3708⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z5950 u125 125),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1608 96),Z7080,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2471 48),Z7454,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4982⟩,⟨⟨Z926,(R Z6268 u75 75),Z926,Z926⟩,⟨(R u68 Z1860 68),(R Z7178 u75 75),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7566 u125 125),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z5186⟩⟩,⟨⟨⟨(R u68 Z180 68),Z5583,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R (R Z1304 u81 81) u121 121),(R Z6660 u119 119),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2170,(R Z7293 u75 75),Z2170,Z2170⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7753 u125 125),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z471,Z5801,Z471,Z471⟩,⟨(R u96 Z1456 96),Z6969,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2334,(R (R Z7382 u75 75) u125 125),Z2334,Z2334⟩,Z3858⟩,⟨⟨Z678,(R Z6088 u119 119),Z678,Z678⟩,⟨(R u96 Z1656 96),(R Z7103 u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2628,(R Z7473 u125 125),Z2628,Z2628⟩,Z5061⟩,⟨⟨(R Z1014 u4 4),(R Z6334 u119 119),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R Z1972 u101 101),Z7196,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z3009,Z7598,Z3009,Z3009⟩,Z5257⟩⟩,⟨⟨⟨Z263,Z5671,Z263,Z263⟩,⟨Z1341,Z6887,Z1341,Z1341⟩,⟨Z2204,(R (R Z7312 u75 75) u101 101),Z2204,Z2204⟩,⟨Z3399,Z7794,Z3399,Z3399⟩⟩,⟨⟨Z501,Z5826,Z501,Z501⟩,⟨(R u32 Z1521 32),(R (R Z7015 u101 101) u125 125),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2376 112),Z7405,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3885⟩,⟨⟨Z735,Z6148,Z735,Z735⟩,⟨(R (R Z1762 u97 97) u114 114),Z7131,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7498,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z5100⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),(R Z6418 u101 101),(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,⟨(R (R Z2027 u101 101) u119 119),Z7217,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z3054,(R Z7617 u125 125),Z3054,Z3054⟩,Z5298⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5720,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1373,Z6914,Z1373,Z1373⟩,⟨(R Z2239 u75 75),(R Z7343 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3536,(R Z7831 u125 125),Z3536,Z3536⟩⟩,⟨⟨(R u3 Z529 3),Z5858,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1560 96),(R Z7058 u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2428 112),(R Z7436 u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z4893⟩,⟨⟨Z777,Z6224,Z777,Z777⟩,⟨Z1830,(R (R Z7151 u101 101) u125 125),Z1830,Z1830⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7535 u119 119),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z5147⟩,⟨⟨(R u85 Z1177 85),(R Z6520 u119 119),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2071 112),(R Z7247 u125 125),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3115,Z7698,Z3115,Z3115⟩,Z5409⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5498,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1247 96),(R Z6604 u101 101),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2145,Z7272,Z2145,Z2145⟩,⟨Z3233,Z7738,Z3233,Z3233⟩⟩,⟨⟨(R u68 Z380 68),Z5749,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 Z1425 32),Z6950,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2286 112),(R Z7367 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3733⟩,⟨⟨Z651,Z6036,Z651,Z651⟩,⟨(R u96 Z1643 96),Z7086,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2475 112),Z7459,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z5022⟩,⟨⟨Z936,(R (R Z6290 u75 75) u125 125),Z936,Z936⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7182 u75 75),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2984,Z7581,Z2984,Z2984⟩,Z5197⟩⟩,⟨⟨⟨(R u68 Z184 68),Z5618,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1315,(R Z6672 u125 125),Z1315,Z1315⟩,⟨Z2177,(R Z7298 u75 75),Z2177,Z2177⟩,⟨Z3331,(R Z7768 u125 125),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5807,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1485,(R Z6984 u101 101),Z1485,Z1485⟩,⟨(R (R Z2345 u101 101) u125 125),(R (R Z7392 u75 75) u119 119),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,Z3862⟩,⟨⟨Z690,Z6104,Z690,Z690⟩,⟨Z1723,Z7118,Z1723,Z1723⟩,⟨Z2648,(R Z7478 u125 125),Z2648,Z2648⟩,Z5066⟩,⟨⟨(R u68 Z1018 68),(R Z6348 u125 125),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R Z1976 u118 118),Z7202,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7603,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5261⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5679,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1348,Z6894,Z1348,Z1348⟩,⟨Z2209,(R Z7318 u75 75),Z2209,Z2209⟩,⟨Z3437,(R (R Z7799 u101 101) u119 119),Z3437,Z3437⟩⟩,⟨⟨Z505,Z5831,Z505,Z505⟩,⟨(R u32 Z1532 32),Z7040,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2386 112),(R Z7410 u125 125),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z4757⟩,⟨⟨Z739,(R Z6166 u125 125),Z739,Z739⟩,⟨(R u3 Z1772 3),(R Z7136 u125 125),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u54 Z2750 54),(R Z7514 u101 101),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z5122⟩,⟨⟨Z1095,Z6428,Z1095,Z1095⟩,⟨(R u48 Z2041 48),Z7221,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3077,(R Z7628 u119 119),Z3077,Z3077⟩,Z5306⟩⟩,⟨⟨⟨Z300,Z5727,Z300,Z300⟩,⟨Z1380,(R Z6919 u75 75),Z1380,Z1380⟩,⟨(R u48 Z2247 48),(R Z7347 u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3614⟩,⟨⟨Z588,Z5864,Z588,Z588⟩,⟨(R u32 Z1576 32),(R Z7062 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2432 112),Z7441,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z4904⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6240 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1845,Z7161,Z1845,Z1845⟩,⟨(R u54 Z2852 54),(R Z7539 u101 101),(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z5158⟩,⟨⟨Z1191,Z6536,Z1191,Z1191⟩,⟨Z2083,Z7251,Z2083,Z2083⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7703,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,Z5434⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5503,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6624 u101 101),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2155,(R Z7277 u125 125),Z2155,Z2155⟩,⟨(R (R Z3258 u119 119) u125 125),(R Z7742 u101 101),(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨(R u65 Z437 65),Z5779,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1432 32),Z6957,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2306,(R (R Z7371 u75 75) u101 101),Z2306,Z2306⟩,Z3761⟩,⟨⟨(R Z665 u69 69),Z6044,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1647 96),Z7093,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2479 112),(R (R Z7464 u101 101) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z5028⟩,⟨⟨Z967,Z6306,Z967,Z967⟩,⟨(R u54 Z1930 54),(R (R Z7187 u75 75) u125 125),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7589 u101 101),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z5217⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z5634,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨Z1327,(R (R Z6698 u119 119) u125 125),Z1327,Z1327⟩,⟨Z2183,(R (R Z7303 u75 75) u119 119),Z2183,Z2183⟩,⟨Z3339,(R (R Z7775 u101 101) u125 125),Z3339,Z3339⟩⟩,⟨⟨Z486,Z5812,Z486,Z486⟩,⟨(R u85 Z1497 85),(R Z6991 u125 125),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2351 48),(R (R Z7396 u75 75) u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3874⟩,⟨⟨Z697,Z6126,Z697,Z697⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z7122,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7487 u125 125),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z5070⟩,⟨⟨(R u68 Z1023 68),Z6392,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1990,(R Z7207 u101 101),Z1990,Z1990⟩,⟨Z3035,(R (R Z7608 u101 101) u119 119),Z3035,Z3035⟩,Z5265⟩⟩,⟨⟨⟨Z288,Z5694,Z288,Z288⟩,⟨Z1354,(R Z6901 u75 75),Z1354,Z1354⟩,⟨Z2223,(R Z7323 u75 75),Z2223,Z2223⟩,⟨Z3454,(R (R Z7804 u101 101) u119 119),Z3454,Z3454⟩⟩,⟨⟨Z510,Z5846,Z510,Z510⟩,⟨(R u96 Z1546 96),Z7046,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2390 112),(R Z7415 u101 101),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z4779⟩,⟨⟨Z743,Z6180,Z743,Z743⟩,⟨Z1796,Z7142,Z1796,Z1796⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z7524,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z5132⟩,⟨⟨(R u85 Z1126 85),(R Z6446 u125 125),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2050 48),(R Z7226 u125 125),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3086,(R Z7632 u125 125),Z3086,Z3086⟩,Z5362⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5733,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1397,(R Z6925 u75 75),Z1397,Z1397⟩,⟨(R u48 Z2255 48),(R Z7353 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3618⟩,⟨⟨(R Z614 u75 75),Z5868,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1599 96),(R (R Z7067 u75 75) u125 125),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2436 112),(R Z7445 u101 101),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z4920⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6254 u75 75),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1850,(R (R Z7169 u119 119) u125 125),Z1850,Z1850⟩,⟨(R (R Z2888 u118 118) u119 119),(R (R Z7545 u101 101) u125 125),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,Z5163⟩,⟨⟨(R u32 Z1218 32),(R Z6556 u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7258,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u54 Z3167 54),(R (R Z7708 u101 101) u119 119),(R u54 Z3167 54),(R u54 Z3167 54)⟩,Z5453⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z5476,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R u96 Z1235 96),Z6576,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7264 u125 125),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z3208 u118 118) u125 125),(R Z7714 u119 119),(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5742,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1408,Z6937,Z1408,Z1408⟩,⟨(R u112 Z2273 112),(R Z7359 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3658⟩,⟨⟨Z634,Z5914,Z634,Z634⟩,⟨(R u96 Z1605 96),(R Z7074 u101 101),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2465 48),Z7451,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z4943⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R Z6262 u75 75) u101 101),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1856,(R Z7174 u75 75),Z1856,Z1856⟩,⟨Z2959,(R Z7551 u125 125),Z2959,Z2959⟩,Z5183⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5558,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1292,(R Z6640 u119 119),Z1292,Z1292⟩,⟨Z2167,(R (R Z7289 u119 119) u125 125),Z2167,Z2167⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7748,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u65 Z452 65),Z5797,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1450 96),Z6964,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2315,(R Z7377 u75 75),Z2315,Z2315⟩,Z3830⟩,⟨⟨Z671,Z6074,Z671,Z671⟩,⟨(R u96 Z1653 96),(R Z7099 u101 101),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),(R Z7470 u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z5056⟩,⟨⟨Z989,Z6322,Z989,Z989⟩,⟨(R u54 Z1943 54),Z7193,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2999,Z7595,Z2999,Z2999⟩,Z5247⟩⟩,⟨⟨⟨Z247,Z5652,Z247,Z247⟩,⟨Z1338,(R Z6712 u125 125),Z1338,Z1338⟩,⟨Z2193,(R Z7309 u75 75),Z2193,Z2193⟩,⟨Z3394,(R Z7781 u125 125),Z3394,Z3394⟩⟩,⟨⟨Z495,Z5823,Z495,Z495⟩,⟨(R u85 Z1509 85),(R Z7005 u119 119),(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u48 Z2363 48),Z7402,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3880⟩,⟨⟨Z720,(R Z6138 u101 101),Z720,Z720⟩,⟨(R (R Z1759 u97 97) u114 114),Z7128,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7493 u101 101),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z5093⟩,⟨⟨(R u68 Z1031 68),Z6411,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z2010,Z7213,Z2010,Z2010⟩,⟨(R Z3050 u115 115),(R Z7614 u119 119),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z5281⟩⟩,⟨⟨⟨Z293,Z5706,Z293,Z293⟩,⟨Z1362,(R Z6909 u101 101),Z1362,Z1362⟩,⟨Z2236,(R Z7329 u75 75),Z2236,Z2236⟩,⟨Z3512,(R (R Z7816 u101 101) u125 125),Z3512,Z3512⟩⟩,⟨⟨(R u3 Z520 3),Z5855,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1557 96),(R Z7054 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2407 48),(R Z7422 u125 125),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z4854⟩,⟨⟨(R Z773 u75 75),Z6208,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1818,(R (R Z7148 u101 101) u119 119),Z1818,Z1818⟩,⟨Z2807,(R Z7530 u125 125),Z2807,Z2807⟩,Z5144⟩,⟨⟨Z1167,(R Z6504 u101 101),Z1167,Z1167⟩,⟨(R u112 Z2065 112),(R Z7244 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3104,(R Z7693 u119 119),Z3104,Z3104⟩,Z5391⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5489,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 Z1242 96),Z6596,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7269 u101 101),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3225,(R Z7733 u101 101),Z3225,Z3225⟩⟩,⟨⟨Z377,Z5746,Z377,Z377⟩,⟨(R Z1412 u75 75),Z6944,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u112 Z2280 112),(R Z7363 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3710⟩,⟨⟨Z645,(R Z5951 u125 125),Z645,Z645⟩,⟨(R u32 Z1628 32),(R Z7081 u125 125),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2472 112),Z7455,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4993⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z6272 u75 75),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1865,(R Z7179 u75 75),Z1865,Z1865⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7578,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z5188⟩⟩,⟨⟨⟨(R u68 Z181 68),Z5586,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R (R Z1305 u81 81) u121 121),Z6664,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2171,(R Z7294 u75 75),Z2171,Z2171⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7758 u125 125),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z472,Z5803,Z472,Z472⟩,⟨(R u96 Z1457 96),(R Z6970 u125 125),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2342 u101 101) u125 125),(R (R Z7384 u75 75) u119 119),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,Z3859⟩,⟨⟨Z679,Z6092,Z679,Z679⟩,⟨(R u96 Z1657 96),Z7104,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2645,(R Z7475 u119 119),Z2645,Z2645⟩,Z5062⟩,⟨⟨(R Z1015 u4 4),Z6338,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R Z1973 u101 101) u118 118),(R Z7198 u119 119),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨Z3018,Z7599,Z3018,Z3018⟩,Z5258⟩⟩,⟨⟨⟨Z267,Z5674,Z267,Z267⟩,⟨Z1342,Z6888,Z1342,Z1342⟩,⟨Z2205,(R Z7313 u75 75),Z2205,Z2205⟩,⟨Z3433,(R Z7795 u125 125),Z3433,Z3433⟩⟩,⟨⟨Z502,Z5827,Z502,Z502⟩,⟨(R u32 Z1522 32),(R Z7037 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2377 112),(R Z7407 u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3886⟩,⟨⟨Z736,(R Z6156 u119 119),Z736,Z736⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z7133 u119 119),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R Z2679 u115 115),Z7499,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z5101⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),(R Z6420 u101 101),(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨(R Z2028 u119 119),Z7218,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3068,Z7621,Z3068,Z3068⟩,Z5303⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5723,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1374,(R Z6916 u125 125),Z1374,Z1374⟩,⟨(R Z2240 u75 75),(R Z7344 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3564,(R (R Z7839 u119 119) u125 125),Z3564,Z3564⟩⟩,⟨⟨(R u3 Z530 3),Z5859,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1561 96),(R Z7059 u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2429 112),Z7437,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4899⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6228,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1832,(R Z7154 u119 119),Z1832,Z1832⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7536,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z5148⟩,⟨⟨(R u85 Z1185 85),Z6524,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2073 112),Z7248,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3121,Z7699,Z3121,Z3121⟩,Z5413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5499,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1254,(R Z6608 u101 101),Z1254,Z1254⟩,⟨Z2146,(R Z7274 u119 119),Z2146,Z2146⟩,⟨Z3234,Z7739,Z3234,Z3234⟩⟩,⟨⟨(R u68 Z385 68),Z5752,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u32 Z1426 32),(R Z6951 u101 101),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2287 112),(R Z7368 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3758⟩,⟨⟨Z654,(R Z6038 u75 75),Z654,Z654⟩,⟨(R u96 Z1644 96),(R Z7087 u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2476 112),(R Z7460 u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z5024⟩,⟨⟨Z941,(R (R Z6292 u75 75) u125 125),Z941,Z941⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z7184 u75 75) u119 119),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2985,Z7582,Z2985,Z2985⟩,Z5203⟩⟩,⟨⟨⟨(R u68 Z185 68),Z5621,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1316,(R Z6692 u119 119),Z1316,Z1316⟩,⟨Z2179,(R (R Z7299 u75 75) u101 101),Z2179,Z2179⟩,⟨Z3333,(R Z7769 u101 101),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5809,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R Z1488 u21 21),Z6985,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R (R Z2346 u101 101) u125 125),(R (R Z7393 u75 75) u119 119),(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,Z3863⟩,⟨⟨Z693,(R Z6108 u75 75),Z693,Z693⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z7119,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7484 u119 119),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z5067⟩,⟨⟨Z1019,(R Z6372 u101 101),Z1019,Z1019⟩,⟨Z1977,Z7204,Z1977,Z1977⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7604 u125 125),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z5262⟩⟩,⟨⟨⟨Z285,Z5681,Z285,Z285⟩,⟨Z1350,Z6895,Z1350,Z1350⟩,⟨Z2214,(R (R Z7319 u75 75) u125 125),Z2214,Z2214⟩,⟨Z3439,(R Z7800 u101 101),Z3439,Z3439⟩⟩,⟨⟨Z506,Z5833,Z506,Z506⟩,⟨(R u32 Z1533 32),Z7043,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2387 112),Z7412,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z4763⟩,⟨⟨Z740,(R Z6168 u125 125),Z740,Z740⟩,⟨(R u3 Z1774 3),(R Z7137 u101 101),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u54 Z2754 54),(R Z7521 u125 125),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z5125⟩,⟨⟨(R u54 Z1114 54),(R Z6436 u119 119),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u48 Z2044 48),(R Z7223 u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3078,(R (R Z7629 u119 119) u125 125),Z3078,Z3078⟩,Z5308⟩⟩,⟨⟨⟨Z308,Z5728,Z308,Z308⟩,⟨Z1388,(R Z6921 u75 75),Z1388,Z1388⟩,⟨(R u48 Z2248 48),(R (R Z7349 u75 75) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3615⟩,⟨⟨(R Z590 u4 4),Z5865,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1578 32),(R (R Z7064 u75 75) u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2433 112),Z7442,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z4910⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6242 u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1846,(R Z7162 u125 125),Z1846,Z1846⟩,⟨(R u54 Z2853 54),(R Z7540 u101 101),(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z5159⟩,⟨⟨(R Z1199 u119 119),(R Z6540 u101 101),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2084,(R Z7253 u119 119),Z2084,Z2084⟩,⟨Z3158,(R Z7704 u125 125),Z3158,Z3158⟩,Z5436⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5504,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R Z6626 u101 101) u125 125),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2156,(R Z7279 u119 119),Z2156,Z2156⟩,⟨(R Z3260 u125 125),(R (R Z7744 u101 101) u119 119),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u65 Z440 65),Z5783,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 Z1440 96),Z6960,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2307,(R (R (R Z7373 u75 75) u101 101) u119 119),Z2307,Z2307⟩,Z3762⟩,⟨⟨(R Z666 u69 69),Z6050,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1649 96),(R Z7094 u125 125),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2480 112),(R Z7465 u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z5047⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6310,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1931,Z7188,Z1931,Z1931⟩,⟨(R (R Z2994 u114 114) u121 121),Z7590,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z5221⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z5636,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨Z1330,(R (R Z6700 u119 119) u125 125),Z1330,Z1330⟩,⟨Z2184,(R Z7304 u75 75),Z2184,Z2184⟩,⟨Z3340,Z7776,Z3340,Z3340⟩⟩,⟨⟨Z488,Z5813,Z488,Z488⟩,⟨Z1498,(R Z6993 u101 101),Z1498,Z1498⟩,⟨(R u48 Z2352 48),(R (R Z7397 u75 75) u125 125),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3875⟩,⟨⟨Z702,Z6130,Z702,Z702⟩,⟨Z1749,(R Z7124 u119 119),Z1749,Z1749⟩,⟨Z2671,(R Z7488 u125 125),Z2671,Z2671⟩,Z5071⟩,⟨⟨Z1024,(R Z6400 u125 125),Z1024,Z1024⟩,⟨Z1991,Z7208,Z1991,Z1991⟩,⟨Z3044,(R Z7609 u101 101),Z3044,Z3044⟩,Z5266⟩⟩,⟨⟨⟨Z289,Z5696,Z289,Z289⟩,⟨Z1355,Z6903,Z1355,Z1355⟩,⟨Z2226,(R (R Z7324 u75 75) u101 101),Z2226,Z2226⟩,⟨Z3455,(R (R Z7807 u101 101) u125 125),Z3455,Z3455⟩⟩,⟨⟨Z511,Z5848,Z511,Z511⟩,⟨(R u96 Z1547 96),(R Z7049 u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2402 48),Z7416,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z4783⟩,⟨⟨Z747,Z6192,Z747,Z747⟩,⟨(R (R Z1812 u97 97) u115 115),Z7143,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z7525,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z5133⟩,⟨⟨(R u85 Z1127 85),(R Z6448 u125 125),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2053 u168 168),Z7239,(R Z2053 u168 168),(R Z2053 u168 168)⟩,⟨Z3087,Z7688,Z3087,Z3087⟩,Z5368⟩⟩,⟨⟨⟨Z335,Z5734,Z335,Z335⟩,⟨Z1399,(R Z6930 u75 75),Z1399,Z1399⟩,⟨(R u48 Z2259 48),(R (R Z7354 u75 75) u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3619⟩,⟨⟨Z618,Z5869,Z618,Z618⟩,⟨(R u96 Z1600 96),Z7068,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2437 112),Z7446,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z4926⟩,⟨⟨Z883,(R Z6257 u75 75),Z883,Z883⟩,⟨(R u68 Z1851 68),Z7170,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2890 u118 118) u119 119),Z7546,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z5164⟩,⟨⟨(R u32 Z1219 32),Z6560,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7259,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u54 Z3175 54),(R Z7709 u101 101),(R u54 Z3175 54),(R u54 Z3175 54)⟩,Z5459⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5479,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u96 Z1236 96),Z6580,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2131 u97 97),(R Z7265 u101 101),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3211,Z7715,Z3211,Z3211⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5743,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1409 u75 75),(R Z6938 u101 101),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u112 Z2274 112),(R Z7360 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3660⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),(R Z5922 u101 101),(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1606 96),Z7075,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2466 48),(R Z7452 u125 125),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z4957⟩,⟨⟨Z920,(R (R Z6264 u75 75) u101 101),Z920,Z920⟩,⟨(R u68 Z1857 68),(R Z7175 u75 75),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2962,(R Z7562 u119 119),Z2962,Z2962⟩,Z5184⟩⟩,⟨⟨⟨(R (R u3 Z113 3) u4 4),Z5560,(R (R u3 Z113 3) u4 4),(R (R u3 Z113 3) u4 4)⟩,⟨(R Z1301 u81 81),Z6648,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2168,(R Z7291 u125 125),Z2168,Z2168⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7750 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z455 u75 75),Z5798,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R u96 Z1451 96),(R Z6967 u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2318,(R (R Z7379 u75 75) u119 119),Z2318,Z2318⟩,Z3831⟩,⟨⟨Z676,Z6076,Z676,Z676⟩,⟨(R u96 Z1654 96),Z7100,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),Z7471,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z5058⟩,⟨⟨Z993,Z6324,Z993,Z993⟩,⟨Z1968,(R Z7194 u101 101),Z1968,Z1968⟩,⟨Z3005,(R Z7596 u125 125),Z3005,Z3005⟩,Z5249⟩⟩,⟨⟨⟨Z261,Z5658,Z261,Z261⟩,⟨Z1339,Z6884,Z1339,Z1339⟩,⟨Z2202,(R Z7310 u75 75),Z2202,Z2202⟩,⟨Z3395,(R Z7786 u125 125),Z3395,Z3395⟩⟩,⟨⟨Z497,Z5824,Z497,Z497⟩,⟨(R Z1515 u125 125),(R Z7008 u125 125),(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u48 Z2364 48),(R Z7403 u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3881⟩,⟨⟨Z721,(R Z6140 u101 101),Z721,Z721⟩,⟨(R Z1760 u97 97),(R Z7129 u101 101),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7494,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z5097⟩,⟨⟨(R u68 Z1034 68),Z6414,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z2021,(R Z7214 u125 125),Z2021,Z2021⟩,⟨(R (R Z3051 u115 115) u121 121),Z7615,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z5284⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5707,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1364,Z6910,Z1364,Z1364⟩,⟨(R Z2237 u75 75),(R Z7330 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3514,(R (R Z7817 u101 101) u125 125),Z3514,Z3514⟩⟩,⟨⟨(R u3 Z521 3),Z5856,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u96 Z1558 96),(R Z7055 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2409 48),Z7434,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z4875⟩,⟨⟨Z774,Z6212,Z774,Z774⟩,⟨Z1819,(R Z7149 u101 101),Z1819,Z1819⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z7531 u101 101),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z5145⟩,⟨⟨(R Z1169 u21 21),Z6508,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u112 Z2067 112),Z7245,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3108,(R Z7696 u125 125),Z3108,Z3108⟩,Z5396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5493,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1244 96),(R Z6600 u125 125),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2136,(R Z7270 u101 101),Z2136,Z2136⟩,⟨Z3226,Z7734,Z3226,Z3226⟩⟩,⟨⟨(R Z378 u4 4),Z5747,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1419 32),Z6946,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2281 112),(R Z7364 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3716⟩,⟨⟨Z647,Z6030,Z647,Z647⟩,⟨(R u32 Z1629 32),Z7082,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2473 112),(R Z7457 u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z5001⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z6284 u75 75),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R Z7180 u75 75) u101 101),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7579,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5189⟩⟩,⟨⟨⟨(R u68 Z182 68),Z5597,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R (R Z1306 u81 81) u121 121),Z6668,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2172,(R Z7296 u75 75),Z2172,Z2172⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7765 u119 119) u125 125),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z475,Z5805,Z475,Z475⟩,⟨(R u96 Z1458 96),Z6982,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2343 u101 101),(R Z7386 u75 75),(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3860⟩,⟨⟨Z680,Z6096,Z680,Z680⟩,⟨(R u96 Z1658 96),Z7105,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2646,Z7476,Z2646,Z2646⟩,Z5063⟩,⟨⟨Z1016,Z6340,Z1016,Z1016⟩,⟨(R (R Z1974 u101 101) u118 118),Z7200,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7601 u119 119),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5259⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5675,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1343,Z6890,Z1343,Z1343⟩,⟨Z2207,(R (R Z7316 u75 75) u119 119),Z2207,Z2207⟩,⟨Z3434,(R Z7796 u125 125),Z3434,Z3434⟩⟩,⟨⟨Z503,Z5828,Z503,Z503⟩,⟨(R u32 Z1523 32),Z7038,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2378 112),Z7408,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z4750⟩,⟨⟨Z737,Z6160,Z737,Z737⟩,⟨Z1765,Z7134,Z1765,Z1765⟩,⟨(R u54 Z2748 54),(R Z7500 u125 125),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z5118⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),Z6422,(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,⟨(R u48 Z2035 48),(R Z7219 u101 101),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3074,(R Z7622 u125 125),Z3074,Z3074⟩,Z5304⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5724,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1375,(R Z6917 u75 75),Z1375,Z1375⟩,⟨(R Z2241 u75 75),(R (R Z7345 u75 75) u101 101),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3566,(R Z7849 u119 119),Z3566,Z3566⟩⟩,⟨⟨Z531,Z5862,Z531,Z531⟩,⟨(R u32 Z1573 32),(R (R Z7060 u75 75) u101 101),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2430 112),Z7438,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z4900⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6232 u125 125),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1843 u4 4),(R Z7157 u125 125),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2840,Z7537,Z2840,Z2840⟩,Z5152⟩,⟨⟨(R u85 Z1186 85),Z6528,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2074 112),(R Z7249 u101 101),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z7701 u119 119),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,Z5414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5500,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1255,(R (R Z6616 u101 101) u119 119),Z1255,Z1255⟩,⟨Z2151,Z7275,Z2151,Z2151⟩,⟨Z3235,(R Z7740 u125 125),Z3235,Z3235⟩⟩,⟨⟨(R u68 Z386 68),Z5760,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u32 Z1430 32),Z6952,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2295,(R (R Z7369 u75 75) u125 125),Z2295,Z2295⟩,Z3759⟩,⟨⟨Z656,(R Z6040 u75 75),Z656,Z656⟩,⟨(R u96 Z1645 96),Z7088,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2477 112),(R Z7461 u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z5025⟩,⟨⟨(R u3 Z944 3),Z6294,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1924,(R Z7185 u75 75),Z1924,Z1924⟩,⟨Z2988,Z7586,Z2988,Z2988⟩,Z5211⟩⟩,⟨⟨⟨(R u68 Z186 68),Z5624,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1317,(R Z6694 u119 119),Z1317,Z1317⟩,⟨Z2180,(R Z7300 u75 75),Z2180,Z2180⟩,⟨Z3335,(R Z7773 u101 101),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5810,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R Z1490 u21 21),Z6986,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R (R Z2347 u101 101) u125 125),(R (R (R Z7394 u75 75) u119 119) u125 125),(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,Z3864⟩,⟨⟨Z694,Z6110,Z694,Z694⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z7120 u101 101),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z7485 u119 119) u125 125),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z5068⟩,⟨⟨(R u68 Z1021 68),Z6380,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1980,Z7205,Z1980,Z1980⟩,⟨Z3031,(R Z7605 u101 101),Z3031,Z3031⟩,Z5263⟩⟩,⟨⟨⟨Z286,Z5684,Z286,Z286⟩,⟨Z1351,Z6899,Z1351,Z1351⟩,⟨Z2217,(R Z7321 u75 75),Z2217,Z2217⟩,⟨Z3451,(R Z7801 u101 101),Z3451,Z3451⟩⟩,⟨⟨Z508,Z5836,Z508,Z508⟩,⟨(R u32 Z1534 32),Z7044,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2388 112),Z7413,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z4767⟩,⟨⟨Z741,(R Z6172 u75 75),Z741,Z741⟩,⟨(R u3 Z1783 3),Z7138,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z7522,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z5127⟩,⟨⟨(R u85 Z1122 85),Z6440,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2047 48),Z7224,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3080,Z7630,Z3080,Z3080⟩,Z5309⟩⟩,⟨⟨⟨Z309,Z5730,Z309,Z309⟩,⟨Z1390,(R Z6923 u75 75),Z1390,Z1390⟩,⟨(R u48 Z2249 48),(R Z7351 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3616⟩,⟨⟨(R Z591 u4 4),Z5866,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1579 32),(R Z7065 u75 75),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2434 112),(R Z7443 u125 125),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4916⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6244 u75 75),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1847,(R Z7167 u119 119),Z1847,Z1847⟩,⟨Z2865,(R (R Z7542 u101 101) u119 119),Z2865,Z2865⟩,Z5160⟩,⟨⟨(R u32 Z1212 32),Z6544,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7256 u125 125),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u54 Z3163 54),(R Z7705 u101 101),(R u54 Z3163 54),(R u54 Z3163 54)⟩,Z5439⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5505,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1281,(R (R Z6628 u101 101) u125 125),Z1281,Z1281⟩,⟨Z2162,Z7281,Z2162,Z2162⟩,⟨(R (R Z3261 u119 119) u125 125),(R Z7745 u101 101),(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨(R u65 Z441 65),Z5784,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1444 96),Z6961,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2312,(R (R Z7374 u75 75) u101 101),Z2312,Z2312⟩,Z3763⟩,⟨⟨(R Z668 u69 69),Z6060,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1650 96),Z7096,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2481 112),(R Z7466 u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z5050⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6312,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u54 Z1934 54),Z7189,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7591,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z5235⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z5643,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,⟨Z1333,Z6704,Z1333,Z1333⟩,⟨Z2185,(R Z7305 u75 75),Z2185,Z2185⟩,⟨Z3341,(R Z7778 u119 119),Z3341,Z3341⟩⟩,⟨⟨Z489,Z5814,Z489,Z489⟩,⟨(R u85 Z1500 85),Z6994,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2360 48),Z7398,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3877⟩,⟨⟨Z704,Z6132,Z704,Z704⟩,⟨Z1751,Z7125,Z1751,Z1751⟩,⟨Z2672,Z7490,Z2672,Z2672⟩,Z5072⟩,⟨⟨(R u68 Z1025 68),Z6408,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1993,Z7209,Z1993,Z1993⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7610 u101 101),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z5267⟩⟩,⟨⟨⟨Z290,Z5697,Z290,Z290⟩,⟨Z1356,Z6904,Z1356,Z1356⟩,⟨Z2227,(R Z7325 u75 75),Z2227,Z2227⟩,⟨Z3456,(R (R Z7812 u101 101) u119 119),Z3456,Z3456⟩⟩,⟨⟨(R u3 Z517 3),Z5849,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u96 Z1548 96),Z7051,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2404 48),(R Z7419 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z4812⟩,⟨⟨Z748,Z6196,Z748,Z748⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7144 u125 125),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2795,(R Z7527 u119 119),Z2795,Z2795⟩,Z5137⟩,⟨⟨(R u85 Z1129 85),Z6500,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u112 Z2058 112),(R Z7240 u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3093,(R Z7689 u101 101),Z3093,Z3093⟩,Z5377⟩⟩,⟨⟨⟨Z336,Z5738,Z336,Z336⟩,⟨Z1401,(R (R Z6931 u75 75) u125 125),Z1401,Z1401⟩,⟨(R u48 Z2260 48),(R Z7355 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3620⟩,⟨⟨Z621,Z5870,Z621,Z621⟩,⟨(R u96 Z1601 96),Z7071,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2457 48),Z7447,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z4928⟩,⟨⟨Z894,(R Z6258 u75 75),Z894,Z894⟩,⟨Z1852,(R Z7171 u125 125),Z1852,Z1852⟩,⟨(R Z2892 u118 118),(R Z7548 u119 119),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z5173⟩,⟨⟨(R u32 Z1221 32),Z6564,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,(R Z7261 u119 119),Z2110,Z2110⟩,⟨(R u54 Z3176 54),(R Z7710 u101 101),(R u54 Z3176 54),(R u54 Z3176 54)⟩,Z5472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5480,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z1238 96),(R Z6588 u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7266 u101 101),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3222,Z7716,Z3222,Z3222⟩⟩,⟨⟨Z353,Z5744,Z353,Z353⟩,⟨(R Z1410 u75 75),Z6939,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R u112 Z2275 112),(R (R Z7361 u75 75) u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3680⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5930,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1607 96),(R Z7078 u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2467 48),(R Z7453 u101 101),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z4965⟩,⟨⟨Z921,(R Z6266 u75 75),Z921,Z921⟩,⟨(R u68 Z1859 68),(R Z7177 u75 75),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2965,(R (R Z7563 u119 119) u125 125),Z2965,Z2965⟩,Z5185⟩⟩,⟨⟨⟨(R u68 Z179 68),Z5576,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R (R Z1302 u81 81) u121 121),(R Z6652 u125 125),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2169,(R Z7292 u125 125),Z2169,Z2169⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7752,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z459,Z5800,Z459,Z459⟩,⟨(R u96 Z1452 96),Z6968,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2328,(R Z7380 u75 75),Z2328,Z2328⟩,Z3832⟩,⟨⟨Z677,Z6080,Z677,Z677⟩,⟨(R u96 Z1655 96),Z7101,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),Z7472,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z5060⟩,⟨⟨(R Z1010 u4 4),Z6328,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R (R Z1971 u101 101) u118 118),Z7195,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z3006,(R Z7597 u101 101),Z3006,Z3006⟩,Z5253⟩⟩,⟨⟨⟨Z262,Z5662,Z262,Z262⟩,⟨Z1340,(R Z6885 u75 75),Z1340,Z1340⟩,⟨Z2203,(R Z7311 u75 75),Z2203,Z2203⟩,⟨Z3397,(R (R Z7793 u119 119) u125 125),Z3397,Z3397⟩⟩,⟨⟨Z498,Z5825,Z498,Z498⟩,⟨(R u32 Z1520 32),(R Z7009 u101 101),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2375 112),Z7404,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3882⟩,⟨⟨Z723,Z6144,Z723,Z723⟩,⟨(R (R Z1761 u97 97) u114 114),Z7130,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7497 u119 119),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z5098⟩,⟨⟨Z1037,Z6416,Z1037,Z1037⟩,⟨(R (R Z2024 u101 101) u119 119),Z7216,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z3052,Z7616,Z3052,Z3052⟩,Z5293⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5712,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1371,Z6911,Z1371,Z1371⟩,⟨(R Z2238 u75 75),(R (R Z7331 u75 75) u125 125),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3515,(R Z7827 u119 119),Z3515,Z3515⟩⟩,⟨⟨Z522,Z5857,Z522,Z522⟩,⟨(R u96 Z1559 96),(R Z7057 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2411 48),Z7435,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z4888⟩,⟨⟨(R Z775 u75 75),(R Z6220 u119 119),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1821,(R Z7150 u101 101),Z1821,Z1821⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7532,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z5146⟩,⟨⟨(R u85 Z1175 85),Z6512,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2070 112),Z7246,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3109,(R Z7697 u101 101),Z3109,Z3109⟩,Z5408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5494,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1245 96),(R Z6602 u101 101),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2144,(R (R Z7271 u101 101) u125 125),Z2144,Z2144⟩,⟨Z3228,(R Z7737 u119 119),Z3228,Z3228⟩⟩,⟨⟨(R Z379 u4 4),Z5748,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1420 32),Z6948,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2285 112),(R (R Z7366 u75 75) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3724⟩,⟨⟨Z650,Z6032,Z650,Z650⟩,⟨(R u32 Z1642 32),Z7085,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2474 112),Z7458,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z5007⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6288 u75 75),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7181 u75 75),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7580 u101 101),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5192⟩⟩,⟨⟨⟨(R u68 Z183 68),Z5603,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1307,(R Z6670 u125 125),Z1307,Z1307⟩,⟨Z2176,(R Z7297 u75 75),Z2176,Z2176⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7767 u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z478,Z5806,Z478,Z478⟩,⟨Z1466,Z6983,Z1466,Z1466⟩,⟨(R Z2344 u125 125),(R (R Z7387 u75 75) u125 125),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3861⟩,⟨⟨Z689,(R Z6100 u125 125),Z689,Z689⟩,⟨Z1712,(R Z7106 u125 125),Z1712,Z1712⟩,⟨Z2647,Z7477,Z2647,Z2647⟩,Z5064⟩,⟨⟨Z1017,(R Z6346 u125 125),Z1017,Z1017⟩,⟨(R (R Z1975 u101 101) u118 118),(R Z7201 u125 125),(R (R Z1975 u101 101) u118 118),(R (R Z1975 u101 101) u118 118)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7602,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5260⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5676,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1347,Z6892,Z1347,Z1347⟩,⟨Z2208,(R Z7317 u75 75),Z2208,Z2208⟩,⟨Z3436,(R Z7797 u101 101),Z3436,Z3436⟩⟩,⟨⟨Z504,Z5830,Z504,Z504⟩,⟨(R u32 Z1531 32),Z7039,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2385 112),Z7409,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z4751⟩,⟨⟨Z738,Z6164,Z738,Z738⟩,⟨Z1770,Z7135,Z1770,Z1770⟩,⟨(R u54 Z2749 54),Z7513,(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z5120⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z6424,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u48 Z2038 48),Z7220,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3075,(R Z7627 u119 119),Z3075,Z3075⟩,Z5305⟩⟩,⟨⟨⟨Z299,Z5726,Z299,Z299⟩,⟨Z1376,(R Z6918 u75 75),Z1376,Z1376⟩,⟨(R u48 Z2243 48),(R Z7346 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3589⟩,⟨⟨Z565,Z5863,Z565,Z565⟩,⟨(R u32 Z1575 32),(R Z7061 u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2431 112),(R Z7440 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4903⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6234 u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1844 u4 4),(R Z7159 u119 119),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u54 Z2841 54),(R Z7538 u125 125),(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z5156⟩,⟨⟨(R u85 Z1188 85),(R Z6532 u125 125),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2076 112),Z7250,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7702,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,Z5417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5501,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z6620 u101 101),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2154,Z7276,Z2154,Z2154⟩,⟨Z3236,(R Z7741 u101 101),Z3236,Z3236⟩⟩,⟨⟨Z403,Z5767,Z403,Z403⟩,⟨(R u32 Z1431 32),Z6956,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2300,(R (R Z7370 u75 75) u101 101),Z2300,Z2300⟩,Z3760⟩,⟨⟨Z657,Z6042,Z657,Z657⟩,⟨(R u96 Z1646 96),(R Z7091 u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2478 112),(R Z7462 u101 101),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z5027⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z6298,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u54 Z1927 54),(R Z7186 u75 75),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2991,Z7588,Z2991,Z2991⟩,Z5213⟩⟩,⟨⟨⟨(R u68 Z187 68),Z5625,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1321,(R Z6696 u119 119),Z1321,Z1321⟩,⟨Z2182,(R Z7301 u75 75),Z2182,Z2182⟩,⟨Z3337,(R Z7774 u101 101),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5811,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R Z1491 u21 21),Z6989,(R Z1491 u21 21),(R Z1491 u21 21)⟩,⟨(R u48 Z2350 48),(R Z7395 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3873⟩,⟨⟨Z695,Z6116,Z695,Z695⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z7121,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7486,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z5069⟩,⟨⟨Z1022,(R Z6388 u119 119),Z1022,Z1022⟩,⟨Z1989,Z7206,Z1989,Z1989⟩,⟨Z3032,(R Z7606 u101 101),Z3032,Z3032⟩,Z5264⟩⟩,⟨⟨⟨Z287,Z5692,Z287,Z287⟩,⟨Z1353,(R Z6900 u125 125),Z1353,Z1353⟩,⟨Z2218,(R Z7322 u75 75),Z2218,Z2218⟩,⟨Z3452,(R (R Z7802 u101 101) u125 125),Z3452,Z3452⟩⟩,⟨⟨Z509,Z5837,Z509,Z509⟩,⟨(R u32 Z1535 32),(R Z7045 u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2389 112),Z7414,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z4773⟩,⟨⟨Z742,Z6174,Z742,Z742⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z7141 u119 119),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z7523 u101 101),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z5129⟩,⟨⟨(R u85 Z1124 85),Z6444,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2048 48),Z7225,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3082,(R Z7631 u125 125),Z3082,Z3082⟩,Z5312⟩⟩,⟨⟨⟨Z310,Z5731,Z310,Z310⟩,⟨Z1395,(R (R Z6924 u75 75) u101 101),Z1395,Z1395⟩,⟨(R u48 Z2254 48),(R (R Z7352 u75 75) u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3617⟩,⟨⟨(R u68 Z605 68),Z5867,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u32 Z1582 32),(R Z7066 u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2435 112),Z7444,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z4917⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6252 u75 75),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u68 Z1848 68),(R Z7168 u119 119),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z7544 u101 101),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z5161⟩,⟨⟨(R u32 Z1215 32),Z6548,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7257 u101 101),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u54 Z3166 54),(R Z7706 u101 101),(R u54 Z3166 54),(R u54 Z3166 54)⟩,Z5442⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5507,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1283,Z6630,Z1283,Z1283⟩,⟨Z2164,(R Z7282 u125 125),Z2164,Z2164⟩,⟨Z3264,(R Z7746 u101 101),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z449 65),Z5785,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1445 96),Z6962,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2313,(R (R Z7375 u75 75) u101 101),Z2313,Z2313⟩,Z3764⟩,⟨⟨(R Z669 u69 69),Z6062,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1651 96),Z7097,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2482 112),(R (R Z7467 u101 101) u125 125),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z5052⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6318 u101 101),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u54 Z1940 54),Z7191,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7593 u119 119),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z5236⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z5645,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨Z1335,(R Z6708 u125 125),Z1335,Z1335⟩,⟨Z2188,(R (R Z7306 u75 75) u125 125),Z2188,Z2188⟩,⟨Z3392,Z7779,Z3392,Z3392⟩⟩,⟨⟨Z491,Z5815,Z491,Z491⟩,⟨(R u85 Z1503 85),(R Z7000 u125 125),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2361 48),Z7400,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3878⟩,⟨⟨Z707,Z6134,Z707,Z707⟩,⟨Z1753,Z7126,Z1753,Z1753⟩,⟨Z2673,Z7491,Z2673,Z2673⟩,Z5083⟩,⟨⟨(R u68 Z1027 68),Z6409,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1996,(R Z7211 u119 119),Z1996,Z1996⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7611 u101 101) u125 125),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z5272⟩⟩,⟨⟨⟨Z291,Z5698,Z291,Z291⟩,⟨Z1359,Z6906,Z1359,Z1359⟩,⟨Z2229,(R Z7326 u75 75),Z2229,Z2229⟩,⟨Z3460,(R (R Z7813 u101 101) u119 119),Z3460,Z3460⟩⟩,⟨⟨Z518,Z5852,Z518,Z518⟩,⟨(R u96 Z1549 96),(R Z7052 u125 125),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2405 48),Z7420,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z4831⟩,⟨⟨Z764,Z6200,Z764,Z764⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7145 u101 101),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2796,Z7528,Z2796,Z2796⟩,Z5139⟩,⟨⟨(R Z1147 u118 118),(R Z6501 u101 101),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2061 112),Z7241,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3101,Z7690,Z3101,Z3101⟩,Z5381⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5739,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1404,Z6932,Z1404,Z1404⟩,⟨(R u48 Z2261 48),(R Z7356 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3654⟩,⟨⟨Z622,Z5871,Z622,Z622⟩,⟨(R u96 Z1603 96),Z7072,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2461 48),(R Z7449 u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z4932⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z6259 u75 75),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u68 Z1853 68),(R Z7172 u125 125),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2946,Z7549,Z2946,Z2946⟩,Z5177⟩,⟨⟨(R u96 Z1229 96),(R Z6568 u125 125),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2113,Z7262,Z2113,Z2113⟩,⟨Z3181,(R (R Z7711 u101 101) u125 125),Z3181,Z3181⟩,Z5474⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27436 ok27436)
