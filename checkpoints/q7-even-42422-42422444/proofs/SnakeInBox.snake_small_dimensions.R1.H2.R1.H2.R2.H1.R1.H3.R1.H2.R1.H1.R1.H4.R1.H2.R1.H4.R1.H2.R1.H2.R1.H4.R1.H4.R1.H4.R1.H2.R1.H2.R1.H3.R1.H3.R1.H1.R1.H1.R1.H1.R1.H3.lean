import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s24685 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 9372026932528314974224) (lf 1597579) (lf 1597579)) (node (lf 12416639157) (lf 141304022384690) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003847) (lf 13288128554) (lf 65426781003847) (lf 65426781003847)) (lf 113643749955257345633878072)) (node (node (lf 44531361898509) (lf 9372080991117006307372) (lf 44531361898509) (lf 44531361898509)) (node (lf 2105533) (lf 747672307753074696) (lf 2105533) (lf 2105533)) (node (lf 6241755165) (lf 16375513138) (lf 6241755165) (lf 6241755165)) (lf 2105593)) (node (node (lf 1826975) (lf 9150503904843137646664) (lf 1826975) (lf 1826975)) (node (lf 8560262142083443769480) (lf 1125976880844259340) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 9224480033421971603530) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 1433647) (lf 891801246032773128) (lf 1433647) (lf 1433647)) (node (lf 999913480378728590) (lf 127552879132686) (lf 999913480378728590) (lf 999913480378728590)) (lf 8255348851) (lf 3482023))) (node (node (node (lf 900812294652559497) (lf 9372026939125384740892) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16845873339) (lf 13288874054) (lf 16845873339) (lf 16845873339)) (node (lf 5973401685) (lf 1062977062656868394) (lf 5973401685) (lf 5973401685)) (lf 69827243499579)) (node (node (lf 14295670941) (lf 9371864822732938641460) (lf 14295670941) (lf 14295670941)) (node (lf 178125984563269) (lf 9127215112) (lf 178125984563269) (lf 178125984563269)) (node (lf 8523604047) (lf 9224281871739832057924) (lf 8523604047) (lf 8523604047)) (lf 3326217)) (node (node (lf 12081004712) (lf 9372081006510169096264) (lf 12081004712) (lf 12081004712)) (node (lf 8634058124478159274122) (lf 9076897039547911536652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621465768) (lf 137454792163436) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3293511)) (node (node (lf 3288670225) (lf 1157540562351046668) (lf 3288670225) (lf 3288670225)) (node (lf 16174948557) (lf 882796790993535014) (lf 16174948557) (lf 16174948557)) (lf 2007157) (lf 3244411))) (node (node (node (lf 95117487743115) (lf 7379535391378320605224) (lf 95117487743115) (lf 95117487743115)) (node (lf 16980091053) (lf 14094180434) (lf 16980091053) (lf 16980091053)) (node (lf 14564270233) (lf 13153894450) (lf 14564270233) (lf 14564270233)) (lf 68727329366077)) (node (node (lf 10330573028833030774792) (lf 9371927874227233570870) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 963883583378350274) (lf 9002956938666584981512) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 729169) (lf 111063962566726) (lf 729169) (lf 729169)) (lf 3391773)) (node (node (lf 57727112241161) (lf 9372062995410194464846) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793849541) (lf 891790796242960398) (lf 121509793849541) (lf 121509793849541)) (lf 68727060930667) (lf 3424597)) (node (node (lf 3959873587) (lf 1157559254183215118) (lf 3959873587) (lf 3959873587)) (node (lf 12470512453668972429395) (lf 8560199068592405823526) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 1135043461982863572) (lf 900827138327379996))) (node (node (node (lf 43433863553039) (lf 9298140890235679752232) (lf 43433863553039) (lf 43433863553039)) (node (lf 17114325175) (lf 17248977012) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356811) (lf 1098989367538040882) (lf 138003676356811) (lf 138003676356811)) (lf 69827243728959)) (node (node (lf 119859250970780) (lf 9371873833230728282170) (lf 119859250970780) (lf 119859250970780)) (node (lf 119310502125765) (lf 91268860657676) (lf 119310502125765) (lf 119310502125765)) (node (lf 942187) (lf 9224471024023693590598) (lf 942187) (lf 942187)) (lf 3162411)) (node (node (lf 32438747504683) (lf 9372063002007264231514) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898083468) (lf 7748524301755060109326) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1080994218401956012) (lf 3260771)) (node (node (lf 1499191) (lf 141302814277674) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 409642) (lf 121510330785989) (lf 121510330785989)) (lf 136905775308983) (lf 1144046259834699888)))) (node (node (node (node (lf 40133852274697) (lf 9371864807339775852568) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416622761) (lf 1157540566109143108) (lf 12416622761) (lf 12416622761)) (node (lf 14564384967) (lf 945866977925742634) (lf 14564384967) (lf 14564384967)) (lf 9445854497302812229816)) (node (node (lf 97316511015053) (lf 8855337970971087274030) (lf 97316511015053) (lf 97316511015053)) (node (lf 1450145) (lf 891787497708011528) (lf 1450145) (lf 1450145)) (node (lf 16980353243) (lf 1126034055449444402) (lf 16980353243) (lf 16980353243)) (lf 3252619)) (node (node (lf 12819095695) (lf 9150512912042392404040) (lf 12819095695) (lf 12819095695)) (node (lf 12175328519692063703115) (lf 8560181039900245147660) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 66527500509225) (lf 9076843034835289964626) (lf 66527500509225) (lf 66527500509225)) (lf 3473729)) (node (node (lf 97318524477583) (lf 1044923633363648520) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465225) (lf 134149948997646) (lf 5436465225) (lf 5436465225)) (lf 7986896979) (lf 3277173))) (node (node (node (lf 1171595) (lf 7600959365160463040542) (lf 1171595) (lf 1171595)) (node (lf 8389107771) (lf 1157562556476244038) (lf 8389107771) (lf 8389107771)) (node (lf 8120901717) (lf 15838576682) (lf 8120901717) (lf 8120901717)) (lf 140204578660539)) (node (node (lf 14228553884) (lf 9372062981116543303732) (lf 14228553884) (lf 14228553884)) (node (lf 954875284611965122) (lf 7453367386077380771848) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070927) (lf 9002956971651933814852) (lf 14967070927) (lf 14967070927)) (lf 3326221)) (node (node (lf 1368103) (lf 9150566957436944203852) (lf 1368103) (lf 1368103)) (node (lf 59928551710789) (lf 91268994875406) (lf 59928551710789) (lf 59928551710789)) (lf 1925227) (lf 3162443)) (node (node (lf 11879702697) (lf 10805673996) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 1062940778772709414) (lf 16174948497) (lf 16174948497)) (lf 68727597867093) (lf 3416479))) (node (node (node (lf 95118293082253) (lf 9297996775047603634216) (lf 95118293082253) (lf 95118293082253)) (node (lf 8523341883) (lf 1157560358258262098) (lf 8523341883) (lf 8523341883)) (node (lf 52232909905995) (lf 909835981346619442) (lf 52232909905995) (lf 52232909905995)) (lf 114852675792889672121417788)) (node (node (lf 10671595659) (lf 8043681238323460374586) (lf 10671595659) (lf 10671595659)) (node (lf 1646665) (lf 9224470989938833129480) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 8707809067571555745862) (lf 1827033) (lf 1827033)) (lf 3522845)) (node (node (lf 12416524455) (lf 9298276022413756923988) (lf 12416524455) (lf 12416524455)) (node (lf 121509793849485) (lf 1062927584633176078) (lf 121509793849485) (lf 121509793849485)) (lf 68726792233005) (lf 3473755)) (node (node (lf 1482805) (lf 141298384584742) (lf 1482805) (lf 1482805)) (node (lf 133605361377491) (lf 115459861659686) (lf 133605361377491) (lf 133605361377491)) (lf 1135043461982617780) (lf 1135014318951071772))) (node (node (node (lf 87420906365067) (lf 9372080988917983051816) (lf 87420906365067) (lf 87420906365067)) (node (lf 516153) (lf 1157562559563251828) (lf 516153) (lf 516153)) (node (lf 16846119123) (lf 1062964968028782642) (lf 16846119123) (lf 16846119123)) (lf 140204578889919)) (node (node (lf 1279072875734892573) (lf 9298122885732774887482) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 128107668906183) (lf 891789696731267084) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892547) (lf 9002956974950468698186) (lf 1892547) (lf 1892547)) (lf 3326251)) (node (node (lf 1342130966965370923) (lf 9372081028500401651824) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 43435743043599) (lf 9002902898769591320590) (lf 43435743043599) (lf 43435743043599)) (lf 62129722695761) (lf 3211625)) (node (node (lf 12416639143) (lf 141303619682346) (lf 12416639143) (lf 12416639143)) (node (lf 16443416787) (lf 891820483057057834) (lf 16443416787) (lf 16443416787)) (lf 9372063017957968232630) (lf 9371648630159615164432)))) (node (node (node (node (lf 9740205152083657228297) (lf 9372080980121890029592) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 16711622825) (lf 13154656324) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164807) (lf 1107996566926999594) (lf 135804116164807) (lf 135804116164807)) (lf 69827377979507)) (node (node (lf 7674566190327676371080) (lf 9150512897748741242926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1614019) (lf 9127149576) (lf 1614019) (lf 1614019)) (node (lf 14832738461) (lf 8560181070686570725444) (lf 14832738461) (lf 14832738461)) (lf 3449251)) (node (node (lf 270365) (lf 9298122893429356281928) (lf 270365) (lf 270365)) (node (lf 120410416455883) (lf 7748542315054057996300) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361843598065704) (lf 134154512400466) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3195205)) (node (node (lf 96768768655502) (lf 1157559253780561928) (lf 96768768655502) (lf 96768768655502)) (node (lf 7583965261) (lf 91262820892710) (lf 7583965261) (lf 7583965261)) (lf 7718199347) (lf 3277175))) (node (node (node (lf 24740957921293) (lf 9372026940224896368670) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389107741) (lf 1157554860163170378) (lf 8389107741) (lf 8389107741)) (node (lf 14564384981) (lf 1108019656671526954) (lf 14564384981) (lf 14564384981)) (lf 9372081034554964132026)) (node (node (lf 12215107736) (lf 9297996782744185028662) (lf 12215107736) (lf 12215107736)) (node (lf 1630279) (lf 108860778528776) (lf 1630279) (lf 1630279)) (node (lf 17114587351) (lf 9003074065242245660740) (lf 17114587351) (lf 17114587351)) (lf 3440913)) (node (node (lf 100617059377319) (lf 9298276018015710412876) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928820162573) (lf 909805195020812302) (lf 59928820162573) (lf 59928820162573)) (lf 8255266891) (lf 3293515)) (node (node (lf 11879686289) (lf 141296773971982) (lf 11879686289) (lf 11879686289)) (node (lf 63227757764691) (lf 7305793449980110340134) (lf 63227757764691) (lf 63227757764691)) (lf 13724936103172250681428) (lf 3383707))) (node (node (node (lf 774704907479523466) (lf 7896107275837910876200) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8523341871) (lf 1157559260223012968) (lf 8523341871) (lf 8523341871)) (node (lf 121510733439179) (lf 13288128562) (lf 121510733439179) (lf 121510733439179)) (lf 139105067245757)) (node (node (lf 14698127499) (lf 9371846811632964010042) (lf 14698127499) (lf 14698127499)) (node (lf 40136939708425) (lf 78074720927756) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810641) (lf 9224317901636362715206) (lf 1810641) (lf 1810641)) (lf 3211559)) (node (node (lf 128105521160359) (lf 9150666042126304673878) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306960629957) (lf 1125977980355887118) (lf 130306960629957) (lf 130306960629957)) (lf 13429788191944845393964) (lf 3440993)) (node (node (lf 11363716799950966136882) (lf 17248337958) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1089990970954113218) (lf 137450094542886) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 66528440148023) (lf 927848737299611694))) (node (node (node (lf 113810124955787) (lf 7527172396562072010796) (lf 113810124955787) (lf 113810124955787)) (node (lf 1564861) (lf 76974940848136) (lf 1564861) (lf 1564861)) (node (lf 6241869909) (lf 1126015363751493682) (lf 6241869909) (lf 6241869909)) (lf 1153061708849987774)) (node (node (lf 1810589) (lf 9298140900131284402234) (lf 1810589) (lf 1810589)) (node (lf 128107668906181) (lf 891789696731332620) (lf 128107668906181) (lf 128107668906181)) (node (lf 133056612319426) (lf 9224416983027188301898) (lf 133056612319426) (lf 133056612319426)) (lf 3277107)) (node (node (lf 59926403964941) (lf 141301337702433) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858300615) (lf 111060204470286) (lf 114912858300615) (lf 114912858300615)) (lf 111225898279994892218925104) (lf 3244397)) (node (node (lf 135802505322663) (lf 141301337702450) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206597) (lf 1062957271447273514) (lf 134705007206597) (lf 134705007206597)) (lf 2039929) (lf 7379481334988652527632)))) (node (node (node (node (lf 92369178460297) (lf 8855401011470265925660) (lf 92369178460297) (lf 92369178460297)) (node (lf 34638576115755) (lf 1157536168196784198) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967038151) (lf 14093533226) (lf 14967038151) (lf 14967038151)) (lf 68727732068411)) (node (node (lf 679987) (lf 9372080992216517935150) (lf 679987) (lf 679987)) (node (lf 1613893) (lf 909801896485994504) (lf 1613893) (lf 1613893)) (node (lf 8523604059) (lf 9224263857341322543172) (lf 8523604059) (lf 8523604059)) (lf 3383707)) (node (node (lf 1319069) (lf 9371927884122838220872) (lf 1319069) (lf 1319069)) (node (lf 120410282221707) (lf 9002956940865608237068) (lf 120410282221707) (lf 120410282221707)) (node (lf 136905372803241) (lf 9224471030620763357266) (lf 136905372803241) (lf 136905372803241)) (lf 3162439)) (node (node (lf 3288719377) (lf 1157532865769537548) (lf 3288719377) (lf 3288719377)) (node (lf 14027448521) (lf 1044926379994726438) (lf 14027448521) (lf 14027448521)) (lf 16846348531) (lf 3473785))) (node (node (node (lf 1207006483456327693) (lf 7600842277067709333544) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 16980091067) (lf 1157562556744679498) (lf 16980091067) (lf 16980091067)) (node (lf 14564368585) (lf 909834881834975282) (lf 14564368585) (lf 14564368585)) (lf 68727732084845)) (node (node (lf 14362787998) (lf 9371864823832450269238) (lf 14362787998) (lf 14362787998)) (node (lf 179226167279687) (lf 9224281838754483224584) (lf 179226167279687) (lf 179226167279687)) (node (lf 778329) (lf 9076897070334237114436) (lf 778329) (lf 778329)) (lf 3473689)) (node (node (lf 126456052433063) (lf 9371927887421373104206) (lf 126456052433063) (lf 126456052433063)) (node (lf 100344827939109294114897932) (lf 9529802766) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15906726091) (lf 3457359)) (node (node (lf 16174686353) (lf 1044923633766301710) (lf 16174686353) (lf 16174686353)) (node (lf 7718215763) (lf 7748524314949199642662) (lf 7718215763) (lf 7718215763)) (lf 139104664576213) (lf 3539327))) (node (node (node (lf 918828892453732493) (lf 9150512894450206359592) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819325087) (lf 1157559260491448428) (lf 12819325087) (lf 12819325087)) (node (lf 16846135515) (lf 945866977925742642) (lf 16846135515) (lf 16846135515)) (lf 9445872513899808129212)) (node (node (lf 14698373279) (lf 9298077849736501100602) (lf 14698373279) (lf 14698373279)) (node (lf 57729259970569) (lf 7305658327697637818380) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777825) (lf 9224434995226674561094) (lf 1777825) (lf 1777825)) (lf 3424553)) (node (node (lf 12416524425) (lf 9150666044325327929434) (lf 12416524425) (lf 12416524425)) (node (lf 8117504253868195217548) (lf 107761669537806) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057627309) (lf 3539297)) (node (node (lf 16443187381) (lf 141300398063658) (lf 16443187381) (lf 16443187381)) (node (lf 12544200349672429731908) (lf 111055640870954) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 13798732086116386258998) (lf 1144026468625399884))) (node (node (node (lf 927837190414786698) (lf 9298077842039919706156) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 2105535) (lf 7231763262812585050120) (lf 2105535) (lf 2105535)) (node (lf 6241820749) (lf 1126027458379579442) (lf 6241820749) (lf 6241820749)) (lf 1056889)) (node (node (lf 1288081174635479071) (lf 9298276008120105762874) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 8560262142083443769540) (lf 1062926485121548300) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781959) (lf 135253487173706) (lf 16577781959) (lf 16577781959)) (lf 3359035)) (node (node (lf 12684992653) (lf 141303619682337) (lf 12684992653) (lf 12684992653)) (node (lf 122609439694991) (lf 115458251046926) (lf 122609439694991) (lf 122609439694991)) (lf 1153054011597390000) (lf 3375473)) (node (node (lf 8120639543) (lf 1318962) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834406084) (lf 909835981346619434) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 66528306077785) (lf 7527109330774125920272))))) (node (node (node (node (node (lf 1589386) (lf 9372062961325334003728) (lf 1589386) (lf 1589386)) (node (lf 12416639145) (lf 891820489163980868) (lf 12416639145) (lf 12416639145)) (node (lf 12618104422856315822162) (lf 1098987168514752554) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 136905775554793)) (node (node (lf 44531361898505) (lf 9371765740242601426990) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515697) (lf 7748380183268449107976) (lf 1515697) (lf 1515697)) (node (lf 8389369885) (lf 16509747250) (lf 8389369885) (lf 8389369885)) (lf 2105585)) (node (node (lf 12819095695) (lf 9298077857433082495048) (lf 12819095695) (lf 12819095695)) (node (lf 8560262142083443753096) (lf 7305793435686459179020) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 8707908153360427843666) (lf 66528037642313) (lf 66528037642313)) (lf 3375425)) (node (node (lf 26941189349415) (lf 1157533965012746248) (lf 26941189349415) (lf 26941189349415)) (node (lf 999913480378695822) (lf 9076842997451894620174) (lf 999913480378695822) (lf 999913480378695822)) (lf 7852679251) (lf 3506545))) (node (node (node (lf 9597722763) (lf 9372062967922403770396) (lf 9597722763) (lf 9597722763)) (node (lf 16845889723) (lf 17248600134) (lf 16845889723) (lf 16845889723)) (node (lf 5973401673) (lf 15570108458) (lf 5973401673) (lf 5973401673)) (lf 114248065300118170422165562)) (node (node (lf 12080873624) (lf 9298086853637220974644) (lf 12080873624) (lf 12080873624)) (node (lf 178126521434181) (lf 1098953083654127624) (lf 178126521434181) (lf 178126521434181)) (node (lf 6375989279) (lf 8560235113882099269700) (lf 6375989279) (lf 6375989279)) (lf 3178765)) (node (node (lf 1409192) (lf 9371900864724097204300) (lf 1409192) (lf 1409192)) (node (lf 1679437) (lf 747675606287958030) (lf 1679437) (lf 1679437)) (node (lf 1080992019110232232) (lf 135256305746036) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3457353)) (node (node (lf 7583703081) (lf 1157552656979132428) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 891803990382493734) (lf 14027432081) (lf 14027432081)) (lf 68727597867123) (lf 3277179))) (node (node (node (lf 112709673787531) (lf 8043618178033072422952) (lf 112709673787531) (lf 112709673787531)) (node (lf 1564735) (lf 14093918290) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 1098986069003108402) (lf 16711884953) (lf 16711884953)) (lf 114852675792889672658419804)) (node (node (lf 1253513) (lf 9372026953419035902006) (lf 1253513) (lf 1253513)) (node (lf 1035941177416278210) (lf 9076743914961557405704) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 663585) (lf 9002920943954426413126) (lf 663585) (lf 663585)) (lf 3440925)) (node (node (lf 89464347826477860678582280) (lf 9372081009808703979598) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 130305886871749) (lf 909805195020877838) (lf 130305886871749) (lf 130305886871749)) (lf 68727060930637) (lf 3539285)) (node (node (lf 7717969971) (lf 1107974028549603342) (lf 7717969971) (lf 7717969971)) (node (lf 120410953392339) (lf 111061815083046) (lf 120410953392339) (lf 120410953392339)) (lf 1135043461982863540) (lf 954870333855924252))) (node (node (node (lf 43433863667727) (lf 9371927866530652176424) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819226783) (lf 17248993398) (lf 12819226783) (lf 12819226783)) (node (lf 16846151899) (lf 1107996566926999602) (lf 16846151899) (lf 16846151899)) (lf 14093889002893577470046)) (node (node (lf 119859250954378) (lf 8855392020763685584954) (lf 119859250954378) (lf 119859250954378)) (node (lf 128106595147973) (lf 9002758782482003574796) (lf 128106595147973) (lf 128106595147973)) (node (lf 23757471850) (lf 8560235117180634153034) (lf 23757471850) (lf 23757471850)) (lf 3195179)) (node (node (lf 10994736881380318609451) (lf 9372081016405773746266) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1695823) (lf 8560181040999756775438) (lf 1695823) (lf 1695823)) (lf 1135037413930401964) (lf 3309923)) (node (node (lf 31339772796967) (lf 141303082745898) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832804051) (lf 134148203626538) (lf 14832804051) (lf 14832804051)) (lf 140204310323415) (lf 1135043458626453624)))) (node (node (node (node (lf 40134926016521) (lf 8855419023669752184856) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416622745) (lf 1044942876494856260) (lf 12416622745) (lf 12416622745)) (node (lf 16577667287) (lf 1044946171204288554) (lf 16577667287) (lf 16577667287)) (lf 9445854497302006923448)) (node (node (lf 114908697059469) (lf 9150485876150976970798) (lf 114908697059469) (lf 114908697059469)) (node (lf 2105521) (lf 909801896485928968) (lf 2105521) (lf 2105521)) (node (lf 14832804045) (lf 1126035154961088562) (lf 14832804045) (lf 14832804045)) (lf 3318163)) (node (node (lf 14966579343) (lf 8043744296414825070664) (lf 14966579343) (lf 14966579343)) (node (lf 1486246156383649867) (lf 108861046964236) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1621361844068098120) (lf 9224416987425234813010) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3522881)) (node (node (lf 105015105872015) (lf 1157552656710696968) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965263) (lf 135249460641806) (lf 7583965263) (lf 7583965263)) (lf 7986896947) (lf 3162487))) (node (node (node (lf 13624270987) (lf 8855419026968287068190) (lf 13624270987) (lf 13624270987)) (node (lf 8389107765) (lf 945866977925742625) (lf 8389107765) (lf 8389107765)) (node (lf 5973385241) (lf 16375513130) (lf 5973385241) (lf 5973385241)) (lf 9372081034555501134042)) (node (node (lf 12282224793) (lf 9372080995515052818484) (lf 12282224793) (lf 12282224793)) (node (lf 112163609419970) (lf 7748515291257270468616) (lf 112163609419970) (lf 112163609419970)) (node (lf 17114587355) (lf 9076743947946906239044) (lf 17114587355) (lf 17114587355)) (lf 3211535)) (node (node (lf 161631296618535) (lf 9298140910026889052236) (lf 161631296618535) (lf 161631296618535)) (node (lf 42336231399437) (lf 78068681359374) (lf 42336231399437) (lf 42336231399437)) (lf 8255283307) (lf 3195211)) (node (node (lf 11879702673) (lf 17248124940) (lf 11879702673) (lf 11879702673)) (node (lf 8855378520966094717072) (lf 11140481062) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 68727597867061) (lf 3441021))) (node (node (node (lf 112710479126669) (lf 9371783751342576058408) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228309039) (lf 1157562557281550418) (lf 4228309039) (lf 4228309039)) (node (lf 67626341195859) (lf 945864778902454322) (lf 67626341195859) (lf 67626341195859)) (lf 114852675792886373586534460)) (node (node (lf 12550660253) (lf 8855337977568157040698) (lf 12550660253) (lf 12550660253)) (node (lf 44535120453701) (lf 639588116256112652) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827025) (lf 115462009143366) (lf 1827025) (lf 1827025)) (lf 3359007)) (node (node (lf 11342766217) (lf 9372081013107238862932) (lf 11342766217) (lf 11342766217)) (node (lf 130305886871693) (lf 9529868302) (lf 130305886871693) (lf 130305886871693)) (lf 13429788193594314408012) (lf 3318163)) (node (node (lf 64325255864371) (lf 1157532867514368038) (lf 64325255864371) (lf 64325255864371)) (node (lf 981902380739748034) (lf 9224317884044176670758) (lf 981902380739748034) (lf 981902380739748034)) (lf 2023543) (lf 1135014319756378152))) (node (node (node (lf 96216999387275) (lf 7527055302971760164908) (lf 96216999387275) (lf 96216999387275)) (node (lf 499745) (lf 630578717978099720) (lf 499745) (lf 499745)) (node (lf 16846119115) (lf 14093533234) (lf 16846119115) (lf 16846119115)) (lf 140204578693311)) (node (node (lf 10478164998020239958028) (lf 9371909862027747311674) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 128106595147913) (lf 945832893065019404) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990891) (lf 9076743951245441122378) (lf 1990891) (lf 1990891)) (lf 3391789)) (node (node (lf 1417261) (lf 9372081032898448162936) (lf 1417261) (lf 1417261)) (node (lf 52232104501263) (lf 9076689875064563744782) (lf 52232104501263) (lf 52232104501263)) (lf 62129722695729) (lf 3309929)) (node (node (lf 135802102669479) (lf 141303753916458) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 909834881834975274) (lf 134704738771141) (lf 134704738771141)) (lf 9150697582724241866934) (lf 7379409277394614468624)))) (node (node (node (node (lf 110511187435657) (lf 9371720694350722990108) (lf 110511187435657) (lf 110511187435657)) (node (lf 16711622809) (lf 17248583748) (lf 16711622809) (lf 16711622809)) (node (lf 14430134471) (lf 1126010965704917034) (lf 14430134471) (lf 14430134471)) (lf 69827377979483)) (node (node (lf 7674638256168252850316) (lf 9298086850338686091310) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1630403) (lf 1125974681820938248) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 108864805060676) (lf 1826911) (lf 1826911)) (lf 3482023)) (node (node (lf 270361) (lf 9371909869724328706120) (lf 270361) (lf 270361)) (node (lf 129206509478091) (lf 111060070252556) (lf 129206509478091) (lf 129206509478091)) (node (lf 136904835915945) (lf 135254024044626) (lf 136904835915945) (lf 136904835915945)) (lf 3227973)) (node (node (lf 104465417232526) (lf 1157560353292206088) (lf 104465417232526) (lf 104465417232526)) (node (lf 7583965257) (lf 882796790993469478) (lf 7583965257) (lf 7583965257)) (lf 16577896691) (lf 3408249))) (node (node (node (lf 42333143965709) (lf 9372062969021915398174) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685107381) (lf 17248632906) (lf 12685107381) (lf 12685107381)) (node (lf 14564384969) (lf 1126034055449444394) (lf 14564384969) (lf 14564384969)) (lf 9298289549712696230074)) (node (node (lf 14362591384) (lf 9371783759039157452854) (lf 14362591384) (lf 14362591384)) (node (lf 47834058006599) (lf 7748542312855034740744) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587343) (lf 134153572876356) (lf 17114587343) (lf 17114587343)) (lf 3457297)) (node (node (lf 100067236446375) (lf 9372062994310682837068) (lf 100067236446375) (lf 100067236446375)) (node (lf 59929625468997) (lf 945833992576647182) (lf 59929625468997) (lf 59929625468997)) (lf 8255266859) (lf 3342667)) (node (node (lf 16174686381) (lf 882794047180668942) (lf 16174686381) (lf 16174686381)) (node (lf 5839167571) (lf 7453367402570055188518) (lf 5839167571) (lf 5839167571)) (lf 13724936103172250681396) (lf 3408255))) (node (node (node (lf 918820095555379338) (lf 9371846801737359360040) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8523341855) (lf 1157560359734657128) (lf 8523341855) (lf 8523341855)) (node (lf 138003542139091) (lf 1098987168514752562) (lf 138003542139091) (lf 138003542139091)) (lf 139105067180221)) (node (node (lf 14698373277) (lf 8043699252721969889338) (lf 14698373277) (lf 14698373277)) (node (lf 57729259986953) (lf 747674506776330252) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105565) (lf 127556637229126) (lf 2105565) (lf 2105565)) (lf 3260711)) (node (node (lf 128104447402121) (lf 9372026971011221946454) (lf 128104447402121) (lf 128104447402121)) (node (lf 121509793800333) (lf 7305793436785970806798) (lf 121509793800333) (lf 121509793800333)) (lf 139104127639725) (lf 3473761)) (node (node (lf 1387172460931514421) (lf 1157559255793827878) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1744981) (lf 9224480013630762303526) (lf 1744981) (lf 1744981)) (lf 13798732086666477846614) (lf 1144021519950659638))) (node (node (node (lf 113811198828687) (lf 7600977387255553949740) (lf 113811198828687) (lf 113811198828687)) (node (lf 1564857) (lf 9002641686692668473352) (lf 1564857) (lf 1564857)) (node (lf 6241869901) (lf 1062977062656868402) (lf 6241869901) (lf 6241869901)) (lf 2105473)) (node (node (lf 14832607389) (lf 9150666026733141884986) (lf 14832607389) (lf 14832607389)) (node (lf 119310502109321) (lf 909804095509250060) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 129755928952906) (lf 16577798375) (lf 16577798375)) (lf 3326259)) (node (node (lf 11068532865974057410572) (lf 141302814277665) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114912858300559) (lf 9224281842053018107918) (lf 114912858300559) (lf 114912858300559)) (lf 132507057856721) (lf 3309933)) (node (node (lf 16577454263) (lf 141302814277682) (lf 16577454263) (lf 16577454263)) (node (lf 14832804037) (lf 13153894442) (lf 14832804037) (lf 14832804037)) (lf 66528440393833) (lf 7600842263873569800208)))) (node (node (node (node (lf 109961364504713) (lf 8855419025868775440412) (lf 109961364504713) (lf 109961364504713)) (node (lf 67624193450035) (lf 1044943976006484038) (lf 67624193450035) (lf 67624193450035)) (node (lf 16577716439) (lf 1098993765584617514) (lf 16577716439) (lf 16577716439)) (lf 68727731871803)) (node (node (lf 12147990681) (lf 9371765743541136310324) (lf 12147990681) (lf 12147990681)) (node (lf 46734412161093) (lf 945830694041829384) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087583) (lf 7748542345840383574084) (lf 6376087583) (lf 6376087583)) (lf 3178761)) (node (node (lf 1319065) (lf 9372026963314640552008) (lf 1319065) (lf 1319065)) (node (lf 8634058124478226456770) (lf 9224317869750525509644) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132506789159081) (lf 9224480037820018114642) (lf 132506789159081) (lf 132506789159081)) (lf 3211591)) (node (node (lf 7583703087) (lf 1157533965281181708) (lf 7583703087) (lf 7583703087)) (node (lf 16174948559) (lf 1062940778772643878) (lf 16174948559) (lf 16174948559)) (lf 16577880275) (lf 3506553))) (node (node (node (lf 1207006484530069517) (lf 8855220874082240544808) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12685058221) (lf 1157552661676752978) (lf 12685058221) (lf 12685058221)) (node (lf 16711885013) (lf 945863679390810162) (lf 16711885013) (lf 16711885013)) (lf 68727732019293)) (node (node (lf 1253401) (lf 9371900852629469298742) (lf 1253401) (lf 1253401)) (node (lf 179226167328839) (lf 8560235080896750436360) (lf 179226167328839) (lf 179226167328839)) (node (lf 778273) (lf 9224471022924181962820) (lf 778273) (lf 778273)) (lf 3490073)) (node (node (lf 1384489) (lf 9150666037728258162766) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 1107963581577904142) (lf 114912724082885) (lf 114912724082885)) (lf 16846250187) (lf 3277139)) (node (node (lf 32439284441139) (lf 1157552657113350158) (lf 32439284441139) (lf 32439284441139)) (node (lf 63228026216531) (lf 108862791794726) (lf 63228026216531) (lf 63228026216531)) (lf 134706483601589) (lf 963877532305375248))) (node (node (node (lf 1171471) (lf 9298086847040151207976) (lf 1171471) (lf 1171471)) (node (lf 17114325179) (lf 1157560360003092588) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066955) (lf 1044946171204288562) (lf 122610245066955) (lf 122610245066955)) (lf 9445872510601273245884)) (node (node (lf 14698373259) (lf 9371864826031473524794) (lf 14698373259) (lf 14698373259)) (node (lf 99135754527527676485877768) (lf 7453232280287582666764) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105553) (lf 134153707094086) (lf 2105553) (lf 2105553)) (lf 3457321)) (node (node (lf 15637881001) (lf 9298239996915272777818) (lf 15637881001) (lf 15637881001)) (node (lf 8707800064226900869260) (lf 9076680867865308987406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104127393965) (lf 3162467)) (node (node (lf 1548469) (lf 141300532297770) (lf 1548469) (lf 1548469)) (node (lf 12544308438262711230546) (lf 115454224252970) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 140204444672231) (lf 1135020368882270286))) (node (node (node (lf 927837191354310794) (lf 9371864818334892130348) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1548473) (lf 7305550239107557474312) (lf 1548473) (lf 1548473)) (node (lf 8389369941) (lf 15838576690) (lf 8389369941) (lf 8389369941)) (lf 1056881)) (node (node (lf 10551960982613844549646) (lf 9372062984415078187066) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 7969930299079227113608) (lf 9395650572) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 137452510462026) (lf 16577781927) (lf 16577781927)) (lf 3391803)) (node (node (lf 15906349229) (lf 1157502079175065608) (lf 15906349229) (lf 15906349229)) (node (lf 999913480378728646) (lf 9002956941965119864846) (lf 999913480378728646) (lf 999913480378728646)) (lf 1153054011328954544) (lf 3408241)) (node (node (lf 8120639541) (lf 2105394) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 945864778902454314) (lf 1761367) (lf 1761367)) (lf 113643749955258445950943288) (lf 9297996761853464100880))))) (node (node (node (node (node (lf 1122313) (lf 9372080975723843518480) (lf 1122313) (lf 1122313)) (node (lf 12416639129) (lf 1157533969039278148) (lf 12416639129) (lf 12416639129)) (node (lf 12618104422856315822150) (lf 1107994367903711274) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 136905775554777)) (node (node (lf 82209907429036952849055752) (lf 9297996778346138517550) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1515681) (lf 91268592222216) (lf 1515681) (lf 1515681)) (node (lf 14832853205) (lf 16778215474) (lf 14832853205) (lf 14832853205)) (lf 3187075)) (node (node (lf 14966579343) (lf 9371864833728054919240) (lf 14966579343) (lf 14966579343)) (node (lf 1663051) (lf 107761535320076) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 127557442535506) (lf 66528037642281) (lf 66528037642281)) (lf 3408193)) (node (node (lf 25841409253391) (lf 1157536164036034568) (lf 25841409253391) (lf 25841409253391)) (node (lf 999912930287337614) (lf 129751902421006) (lf 999912930287337614) (lf 999912930287337614)) (lf 7852679219) (lf 3539313))) (node (node (node (lf 1155211) (lf 9372080982320913285148) (lf 1155211) (lf 1155211)) (node (lf 137451705696443) (lf 1157559257941311558) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901719) (lf 1099005860212703274) (lf 8120901719) (lf 8120901719)) (lf 139105067229403)) (node (node (lf 14228357272) (lf 8855419039062914973748) (lf 14228357272) (lf 14228357272)) (node (lf 178126521466949) (lf 1107960283043086344) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523603999) (lf 8707809066472044118084) (lf 8523603999) (lf 8523603999)) (lf 3244301)) (node (node (lf 1474728) (lf 8855401037858544992332) (lf 1474728) (lf 1474728)) (node (lf 59928820162635) (lf 7453232281387094294542) (lf 59928820162635) (lf 59928820162635)) (node (lf 1117020816129196200) (lf 137455463252086) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3490121)) (node (node (lf 7583703057) (lf 1157554856002420748) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 909818389160411174) (lf 16174948553) (lf 16174948553)) (lf 66528306159669) (lf 3375485))) (node (node (node (lf 112710479093899) (lf 8855274917277769089064) (lf 112710479093899) (lf 112710479093899)) (node (lf 4228341815) (lf 17248698450) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 1107993268392067122) (lf 1794139) (lf 1794139)) (lf 114852675792889672658419772)) (node (node (lf 1515673) (lf 9372062982216054931510) (lf 1515673) (lf 1515673)) (node (lf 1035945575462789314) (lf 134149546344456) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 106390194915959185433296928) (lf 9076707920249398837318) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473693)) (node (node (lf 10920940896786848227336) (lf 9298239993616737894484) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 112713566560397) (lf 945833992576712718) (lf 112713566560397) (lf 112713566560397)) (lf 68727060930605) (lf 3359063)) (node (node (lf 7718002739) (lf 1157560353694859278) (lf 7718002739) (lf 7718002739)) (node (lf 133605092925651) (lf 8560235097389424853030) (lf 133605092925651) (lf 133605092925651)) (lf 1117027414004367540) (lf 963877533110681628))) (node (node (node (lf 1216014782356914191) (lf 9372026945722454507560) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 17114325167) (lf 17249026170) (lf 17114325167) (lf 17114325167)) (node (lf 138003407855819) (lf 1126010965704917042) (lf 138003407855819) (lf 138003407855819)) (lf 14093889002893577273406)) (node (node (lf 119859250970762) (lf 8043744288718243676218) (lf 119859250970762) (lf 119859250970762)) (node (lf 110514274869385) (lf 9224119711366920847372) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925351) (lf 8707809069770579001418) (lf 1925351) (lf 1925351)) (lf 3244331)) (node (node (lf 1342130966160048171) (lf 9298276037806919712880) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 44535523139655) (lf 8707754993589701623822) (lf 44535523139655) (lf 44535523139655)) (lf 1135039063399170220) (lf 3342691)) (node (node (lf 65424767508531) (lf 344097) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704470319301) (lf 135247849472042) (lf 134704470319301) (lf 134704470319301)) (lf 9372063017957968363734) (lf 1144050657881211000)))) (node (node (node (node (lf 1188989886728896521) (lf 9372026936926361485336) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16711622837) (lf 1157552660737228868) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068499) (lf 1062960569982205994) (lf 135804653068499) (lf 135804653068499)) (lf 9445854496202495295672)) (node (node (lf 114908697059465) (lf 9371864819434403758126) (lf 114908697059465) (lf 114908697059465)) (node (lf 2105505) (lf 945830694041763848) (lf 2105505) (lf 2105505)) (node (lf 16980353237) (lf 7453376426261984362564) (lf 16980353237) (lf 16980353237)) (lf 3350935)) (node (node (lf 14966841503) (lf 8855401035659521736776) (lf 14966841503) (lf 14966841503)) (node (lf 1486246157188956235) (lf 9002902897670079692812) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1621361844068098088) (lf 129756465823826) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3547567)) (node (node (lf 855780697969049742) (lf 9127075848) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465169) (lf 9076897040647423164430) (lf 5436465169) (lf 5436465169)) (lf 8255332435) (lf 3211639))) (node (node (node (lf 1663115) (lf 9150666011339979096094) (lf 1663115) (lf 1663115)) (node (lf 4094009373) (lf 1157540566511796298) (lf 4094009373) (lf 4094009373)) (node (lf 8120901705) (lf 16509747242) (lf 8120901705) (lf 8120901705)) (lf 9372081034555501134010)) (node (node (lf 14429708441) (lf 7379535399074901999670) (lf 14429708441) (lf 14429708441)) (node (lf 116561655931074) (lf 107761266884616) (lf 116561655931074) (lf 116561655931074)) (node (lf 14967070879) (lf 9224317900536851087428) (lf 14967070879) (lf 14967070879)) (lf 3244303)) (node (node (lf 161631833489447) (lf 9150666036628746534988) (lf 161631833489447) (lf 161631833489447)) (node (lf 59929625469003) (lf 882783596853936142) (lf 59929625469003) (lf 59929625469003)) (lf 7315742795) (lf 3244363)) (node (node (lf 16174686383) (lf 1157559254048997388) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 1107976775717503014) (lf 1728595) (lf 1728595)) (lf 66528305913909) (lf 3506557))) (node (node (node (lf 112711552868493) (lf 7527172394363048755240) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228309023) (lf 1157554862176436328) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694859) (lf 1044943972181000242) (lf 67626072694859) (lf 67626072694859)) (lf 139105067245805)) (node (node (lf 14698143901) (lf 9150485882748046737466) (lf 14698143901) (lf 14698143901)) (node (lf 48933166964805) (lf 7305550241306580729868) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105567) (lf 9002956972751445442630) (lf 2105567) (lf 2105567)) (lf 3408159)) (node (node (lf 15637749927) (lf 9298140915524447191126) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323589) (lf 1098956382189010958) (lf 130306155323589) (lf 130306155323589)) (lf 13429788193594314407980) (lf 3375457)) (node (node (lf 64325524299827) (lf 1157540564095877158) (lf 64325524299827) (lf 64325524299827)) (node (lf 1089988771796639938) (lf 127554489745446) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 69827109511255) (lf 963877534184423468))) (node (node (node (lf 113809185431691) (lf 9371765739143089799212) (lf 113809185431691) (lf 113809185431691)) (node (lf 466993) (lf 7305541231908302716936) (lf 466993) (lf 466993)) (node (lf 9224371956933029675210) (lf 1098993765584617522) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445881521099733975230)) (node (node (lf 10478164998020239958028) (lf 8855419042361449857082) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 128107132035269) (lf 9395585036) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925315) (lf 9224317903835385970762) (lf 1925315) (lf 1925315)) (lf 3457325)) (node (node (lf 59926672416811) (lf 141300398063649) (lf 59926672416811) (lf 59926672416811)) (node (lf 12322848423588720623630) (lf 7748542316153569624078) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 13577380161132188794928) (lf 3342697)) (node (node (lf 16577405111) (lf 141300398063666) (lf 16577405111) (lf 16577405111)) (node (lf 14564368581) (lf 945863679390810154) (lf 14564368581) (lf 14564368581)) (lf 9372063017957162926262) (lf 7527046280379342618640)))) (node (node (node (node (lf 110512261177481) (lf 9371765730346996776988) (lf 110512261177481) (lf 110512261177481)) (node (lf 1531963) (lf 1157559257807093828) (lf 1531963) (lf 1531963)) (node (lf 16577650899) (lf 1044950569250865194) (lf 16577650899) (lf 16577650899)) (lf 69827377979451)) (node (node (lf 7674638256168252850312) (lf 9371873826633658515502) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1663171) (lf 882780298319118344) (lf 1663171) (lf 1663171)) (node (lf 6376087639) (lf 9002902928456405270596) (lf 6376087639) (lf 6376087639)) (lf 3514795)) (node (node (lf 270353) (lf 9150566955237920948296) (lf 270353) (lf 270353)) (node (lf 113813212455051) (lf 8560235083095773691916) (lf 113813212455051) (lf 113813212455051)) (node (lf 128108608430249) (lf 137453047332946) (lf 128108608430249) (lf 128108608430249)) (lf 3293509)) (node (node (lf 855780697969049742) (lf 141296639754252) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965201) (lf 891803990382428198) (lf 7583965201) (lf 7583965201)) (lf 16846332147) (lf 3424633))) (node (node (node (lf 42334217707533) (lf 9372080983420424912926) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685107373) (lf 1157559258209747018) (lf 12685107373) (lf 12685107373)) (node (lf 16711885015) (lf 1126035154961088554) (lf 16711885015) (lf 16711885015)) (lf 9372076526007534436538)) (node (node (lf 117659959279768) (lf 9371846809433940754486) (lf 117659959279768) (lf 117659959279768)) (node (lf 1468220762757857351) (lf 111059801817096) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14966972575) (lf 135253084520516) (lf 14966972575) (lf 14966972575)) (lf 3408153)) (node (node (lf 126455515512999) (lf 9372081008709192351820) (lf 126455515512999) (lf 126455515512999)) (node (lf 59928551661581) (lf 1044913185855193102) (lf 59928551661581) (lf 59928551661581)) (lf 7181262891) (lf 3490125)) (node (node (lf 11879653521) (lf 1157532865903755278) (lf 11879653521) (lf 11879653521)) (node (lf 63228026200147) (lf 7748515307749944885286) (lf 63228026200147) (lf 63228026200147)) (lf 13724918087124272185396) (lf 3473791))) (node (node (node (lf 918828891648401546) (lf 9371864816135868874792) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819325111) (lf 1157562558757945448) (lf 12819325111) (lf 12819325111)) (node (lf 14832853203) (lf 1107994367903711282) (lf 14832853203) (lf 14832853203)) (lf 139104664527037)) (node (node (lf 12550660235) (lf 8855355991966666555450) (lf 12550660235) (lf 12550660235)) (node (lf 57729796874309) (lf 747674507313201164) (lf 57729796874309) (lf 57729796874309)) (node (lf 1777873) (lf 129755660517446) (lf 1777873) (lf 1777873)) (lf 3309863)) (node (node (lf 11879653513) (lf 9372062999808240975958) (lf 11879653513) (lf 11879653513)) (node (lf 130305886822541) (lf 7453367389375915655182) (lf 130305886822541) (lf 130305886822541)) (lf 130307900154029) (lf 3490145)) (node (node (lf 1515701) (lf 10804936746) (lf 1515701) (lf 1515701)) (node (lf 64327135158341) (lf 107756703334442) (lf 64327135158341) (lf 64327135158341)) (lf 13798732086666477846582) (lf 1135017070347386952))) (node (node (node (lf 783713206245908618) (lf 8043699245025388494892) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1564849) (lf 639585916695986184) (lf 1564849) (lf 1564849)) (node (lf 8389369947) (lf 15570108466) (lf 8389369947) (lf 8389369947)) (lf 1056895)) (node (node (lf 1302559) (lf 9298239979323086733370) (lf 1302559) (lf 1302559)) (node (lf 128106595131529) (lf 945832893065084940) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 9224434997425697816650) (lf 15638257863) (lf 15638257863)) (lf 3391797)) (node (node (lf 11879686285) (lf 141303082745889) (lf 11879686285) (lf 11879686285)) (node (lf 122609439695047) (lf 8560235084195285319694) (lf 122609439695047) (lf 122609439695047)) (lf 132507057856689) (lf 3342701)) (node (node (lf 16577388711) (lf 141303082745906) (lf 16577388711) (lf 16577388711)) (node (lf 16443482325) (lf 1107993268392067114) (lf 16443482325) (lf 16443482325)) (lf 66528440295513) (lf 7527082309176361648144)))) (node (node (node (node (lf 109962438246537) (lf 9150666010240467468316) (lf 109962438246537) (lf 109962438246537)) (node (lf 67623924949035) (lf 1157552660871446598) (lf 67623924949035) (lf 67623924949035)) (node (lf 16577650887) (lf 1108000964973576234) (lf 16577650887) (lf 16577650887)) (lf 69827243696219)) (node (node (lf 14295474329) (lf 9297996781644673400884) (lf 14295474329) (lf 14295474329)) (node (lf 1459212463857270853) (lf 1044909887320375304) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054863) (lf 8707773037675025088580) (lf 6376054863) (lf 6376054863)) (lf 3211529)) (node (node (lf 1319057) (lf 9298276015816687157320) (lf 1319057) (lf 1319057)) (node (lf 8634004080183119200394) (lf 127552744914956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835670185) (lf 9076897090125446414440) (lf 136904835670185) (lf 136904835670185)) (lf 3227975)) (node (node (lf 3288702993) (lf 1157536164304470028) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 11140415526) (lf 14027448465) (lf 14027448465)) (lf 16846315731) (lf 3187075))) (node (node (node (lf 1207006484530167821) (lf 9150368779262130241576) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16980091061) (lf 1157554860700041298) (lf 16980091061) (lf 16980091061)) (node (lf 14564368537) (lf 1044942872669356082) (lf 14564368537) (lf 14564368537)) (lf 68727732019261)) (node (node (lf 1261056277933719577) (lf 9371909859828724056118) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 118211393167559) (lf 8707809033486695284744) (lf 118211393167559) (lf 118211393167559)) (node (lf 761945) (lf 7748542346939895201862) (lf 761945) (lf 761945)) (lf 3522841)) (node (node (lf 57727649128487) (lf 9298239990318203011150) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323595) (lf 1125977980355821582) (lf 130306155323595) (lf 130306155323595)) (lf 137454793089226) (lf 3293523)) (node (node (lf 3691421747) (lf 1157554856136638478) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 9076689888258703278118) (lf 6107619411) (lf 6107619411)) (lf 136905641074869) (lf 1135014318145765392))) (node (node (node (lf 25840603766799) (lf 8855401018067335692328) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819292335) (lf 1157562559026380908) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356819) (lf 1062960569982206002) (lf 138003676356819) (lf 138003676356819)) (lf 2089087)) (node (node (lf 102265185861770) (lf 8043708259921224646714) (lf 102265185861770) (lf 102265185861770)) (node (lf 99135754527527676485861384) (lf 7748380185467472363532) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1712289) (lf 137452242026566) (lf 1712289) (lf 1712289)) (lf 3506473)) (node (node (lf 15637749897) (lf 9372026973210245202010) (lf 15637749897) (lf 15637749897)) (node (lf 8707854109071898132620) (lf 9224254820455253835790) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1135039063399416012) (lf 3195235)) (node (node (lf 16443220149) (lf 141300800765994) (lf 16443220149) (lf 16443220149)) (node (lf 12544308438262711230532) (lf 127550328553514) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 140204444672215) (lf 1135024766928781398))) (node (node (node (lf 1187857) (lf 9298086849239174463532) (lf 1187857) (lf 1187857)) (node (lf 1548465) (lf 7748272096877392019464) (lf 1548465) (lf 1548465)) (node (lf 6241820701) (lf 1099008059235991602) (lf 6241820701) (lf 6241820701)) (lf 2105599)) (node (node (lf 1302671) (lf 9372080998813587701818) (lf 1302671) (lf 1302671)) (node (lf 8560226109437932765320) (lf 1098955282677383180) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 9076897073632771997770) (lf 15503777959) (lf 15503777959)) (lf 3473723)) (node (node (lf 15906218125) (lf 882794046778015752) (lf 15906218125) (lf 15906218125)) (node (lf 8191291231262545068174) (lf 9076743918260092289038) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1990771) (lf 3441009)) (node (node (lf 8120639529) (lf 141303619682354) (lf 8120639529) (lf 8120639529)) (node (lf 65426915254343) (lf 1044943972181000234) (lf 65426915254343) (lf 65426915254343)) (lf 113643749955258445950812216) (lf 7600959357463881646096))))) (node (node (node (node (node (lf 22541666230281) (lf 9371765728147973521432) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622839) (lf 1157536168062566468) (lf 16711622839) (lf 16711622839)) (node (lf 14564384979) (lf 1126008766681628714) (lf 14564384979) (lf 14564384979)) (lf 136905641238745)) (node (node (lf 79724190736521) (lf 7600959373956556062766) (lf 79724190736521) (lf 79724190736521)) (node (lf 2105529) (lf 74770146476040) (lf 2105529) (lf 2105529)) (node (lf 14832853197) (lf 1108019656671526962) (lf 14832853197) (lf 14832853197)) (lf 3219847)) (node (node (lf 14966841503) (lf 8855365006862502707272) (lf 14966841503) (lf 14966841503)) (node (lf 50033081294923) (lf 7748524300655548481548) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129453998121) (lf 9003056058540317540434) (lf 62129453998121) (lf 62129453998121)) (lf 3440961)) (node (node (lf 11142112670088899641358) (lf 1157540562082611208) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436465229) (lf 9224434964440348983310) (lf 5436465229) (lf 5436465229)) (lf 8255365235) (lf 3178869))) (node (node (node (lf 13624254603) (lf 7379481342685233922078) (lf 13624254603) (lf 13624254603)) (node (lf 4094124061) (lf 1157560357452955718) (lf 4094124061) (lf 4094124061)) (node (lf 5973385289) (lf 1108013059601661994) (lf 5973385289) (lf 5973385289)) (lf 139105067163867)) (node (node (lf 14228553880) (lf 9372026952319524274228) (lf 14228553880) (lf 14228553880)) (node (lf 117111747322053) (lf 1125974681821003784) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 115461874925636) (lf 14967070935) (lf 14967070935)) (lf 3293453)) (node (node (lf 1474732) (lf 8855419052257054507084) (lf 1474732) (lf 1474732)) (node (lf 51132458688581) (lf 7748380186566983991310) (lf 51132458688581) (lf 51132458688581)) (node (lf 1117024664621220008) (lf 9224480056511715786868) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3539273)) (node (node (lf 11879702701) (lf 9395511308) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 1044926379994791974) (lf 14027399313) (lf 14027399313)) (lf 68727329415253) (lf 3391869))) (node (node (node (lf 112711552835723) (lf 9150422822457658785832) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228341807) (lf 1157559258746617938) (lf 4228341807) (lf 4228341807)) (node (lf 51133398278219) (lf 1126007667169984562) (lf 51133398278219) (lf 51133398278219)) (lf 114852675792889672658288700)) (node (node (lf 1777817) (lf 9372080996614564446262) (lf 1777817) (lf 1777817)) (node (lf 1035945575865442498) (lf 137448081276936) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1827037) (lf 9224281872839343685702) (lf 1827037) (lf 1827037)) (lf 3490077)) (node (node (lf 11879653543) (lf 9372026969911710318676) (lf 11879653543) (lf 11879653543)) (node (lf 130306960629963) (lf 1044913185855258638) (lf 130306960629963) (lf 130306960629963)) (lf 62129722466349) (lf 3473751)) (node (node (lf 11289920815357227335731) (lf 91270269976614) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 133605361361107) (lf 8707809049979369701414) (lf 133605361361107) (lf 133605361361107)) (lf 1135041812513849524) (lf 981891931620196380))) (node (node (node (lf 1216014783430656015) (lf 9372062974519473537064) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 17114325151) (lf 1157560360539963508) (lf 17114325151) (lf 17114325151)) (node (lf 14698569931) (lf 1044950569250865202) (lf 14698569931) (lf 14698569931)) (lf 140204578889951)) (node (node (lf 1286173) (lf 8855401027962940342330) (lf 1286173) (lf 1286173)) (node (lf 128107132035271) (lf 76969169731596) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990887) (lf 115462277578826) (lf 1990887) (lf 1990887)) (lf 3309867)) (node (node (lf 1342130966965354539) (lf 9372063014101892137072) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 52232104534087) (lf 108861181181966) (lf 52232104534087) (lf 52232104534087)) (lf 1974385) (lf 3178857)) (node (node (lf 65424633258023) (lf 2105386) (lf 65424633258023) (lf 65424633258023)) (node (lf 14295916741) (lf 137447141163050) (lf 14295916741) (lf 14295916741)) (lf 9372063017957968363702) (lf 1144052856904466556)))) (node (node (node (node (lf 1188989886728962057) (lf 9372062965723380514840) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12416524441) (lf 1157554859760517188) (lf 12416524441) (lf 12416524441)) (node (lf 14967038163) (lf 13556596778) (lf 14967038163) (lf 14967038163)) (lf 2056315)) (node (node (lf 6493974569610265067656) (lf 8855364992568851546158) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 9445588753034933305504) (lf 1044909887320309768) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353229) (lf 7748524331441874059332) (lf 16980353229) (lf 16980353229)) (lf 3416479)) (node (node (lf 270367) (lf 9150548940839411433544) (lf 270367) (lf 270367)) (node (lf 1486246157188972619) (lf 9076689873965052117004) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1621357445551554600) (lf 9003074072938827055186) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3178821)) (node (node (lf 104465417232550) (lf 17248092168) (lf 104465417232550) (lf 104465417232550)) (node (lf 5436448841) (lf 9224470993237368012814) (lf 5436448841) (lf 5436448841)) (lf 8255332403) (lf 3252619))) (node (node (node (lf 1155085) (lf 9298239963929923944478) (lf 1155085) (lf 1155085)) (node (lf 8389107757) (lf 1157552661139882058) (lf 8389107757) (lf 8389107757)) (node (lf 8120901657) (lf 16778215466) (lf 8120901657) (lf 8120901657)) (lf 9372081034555501002938)) (node (node (lf 14429905049) (lf 8043618185729653817398) (lf 14429905049) (lf 14429905049)) (node (lf 116561924366530) (lf 7748524298456525225992) (lf 116561924366530) (lf 116561924366530)) (node (lf 14967038159) (lf 127556503011396) (lf 14967038159) (lf 14967038159)) (lf 3408145)) (node (node (lf 161631833538599) (lf 9372026965513663807564) (lf 161631833538599) (lf 161631833538599)) (node (lf 59928551710733) (lf 891790796242894862) (lf 59928551710733) (lf 59928551710733)) (lf 7315742763) (lf 3260747)) (node (node (lf 11879686313) (lf 1157560353560641548) (lf 11879686313) (lf 11879686313)) (node (lf 50033618231379) (lf 1125991174495420454) (lf 50033618231379) (lf 50033618231379)) (lf 68727329169461) (lf 3359103))) (node (node (node (lf 112711552966797) (lf 7600959370658021179432) (lf 112711552966797) (lf 112711552966797)) (node (lf 8523341879) (lf 17248878696) (lf 8523341879) (lf 8523341879)) (node (lf 12765696389844770185298) (lf 1062958370958917682) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 139105067245789)) (node (node (lf 12550643851) (lf 9298059835337991585850) (lf 12550643851) (lf 12550643851)) (node (lf 57729259987013) (lf 7748272099076415275020) (lf 57729259987013) (lf 57729259987013)) (node (lf 1826977) (lf 9076743949046417866822) (lf 1826977) (lf 1826977)) (lf 3162407)) (node (node (lf 128104984289447) (lf 9371927891819419615318) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912724033677) (lf 1107963581577969678) (lf 114912724033677) (lf 114912724033677)) (lf 13429734148749316948012) (lf 3408225)) (node (node (lf 11363716799950966136882) (lf 1157554857747251238) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1089990970819895490) (lf 134151559610406) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 69827109511223) (lf 1135014320024813612))) (node (node (node (lf 113810124972175) (lf 9297996777246626889772) (lf 113810124972175) (lf 113810124972175)) (node (lf 96718788214909369626001440) (lf 7748263089678137262088) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810525) (lf 1108000964973576242) (lf 1810525) (lf 1810525)) (lf 1153061709118423230)) (node (node (lf 1286285) (lf 9150566947541339553850) (lf 1286285) (lf 1286285)) (node (lf 114912455598217) (lf 882782497342373900) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990851) (lf 127556905664586) (lf 1990851) (lf 1990851)) (lf 3457327)) (node (node (lf 59927477723179) (lf 141300800765985) (lf 59927477723179) (lf 59927477723179)) (node (lf 12322848423588720590862) (lf 8707773007988211138574) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 13577380161131920359472) (lf 3178861)) (node (node (lf 12819292327) (lf 141300800766002) (lf 12819292327) (lf 12819292327)) (node (lf 16443449557) (lf 1044942872669356074) (lf 16443449557) (lf 16443449557)) (lf 9372058511608756486326) (lf 9371720687753653223440)))) (node (node (node (node (lf 110512261243017) (lf 9371864809538799108124) (lf 110512261243017) (lf 110512261243017)) (node (lf 33539064487979) (lf 1157560357318737988) (lf 33539064487979) (lf 33539064487979)) (node (lf 135804653068487) (lf 1062964968028782634) (lf 135804653068487) (lf 135804653068487)) (lf 68727732068443)) (node (node (lf 7674638256168252833928) (lf 9150666020136072118318) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1728707) (lf 891787497708077064) (lf 1728707) (lf 1728707)) (node (lf 6376087631) (lf 9076689904751377694788) (lf 6376087631) (lf 6376087631)) (lf 3547567)) (node (node (lf 1319071) (lf 9298140907827865796680) (lf 1319071) (lf 1319071)) (node (lf 129207314784459) (lf 115458116829196) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803273) (lf 9076897078030818508882) (lf 136905372803273) (lf 136905372803273)) (lf 3342661)) (node (node (lf 104465350049934) (lf 882794047046451212) (lf 104465350049934) (lf 104465350049934)) (node (lf 14027448525) (lf 945847186716180518) (lf 14027448525) (lf 14027448525)) (lf 16443662547) (lf 3449251))) (node (node (node (lf 42334217805837) (lf 7379481348182792060968) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685107357) (lf 1157560357721391178) (lf 12685107357) (lf 12685107357)) (node (lf 14564384921) (lf 891820483057057842) (lf 14564384921) (lf 14564384921)) (lf 2072701)) (node (node (lf 14362787992) (lf 9298077847537477845046) (lf 14362787992) (lf 14362787992)) (node (lf 179225630408775) (lf 9002920909869565952008) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587295) (lf 137452107808836) (lf 17114587295) (lf 17114587295)) (lf 3424537)) (node (node (lf 126456052383911) (lf 9298140911126400680014) (lf 126456052383911) (lf 126456052383911)) (node (lf 59929625468941) (lf 1062927584633110542) (lf 59929625468941) (lf 59929625468941)) (lf 16846266603) (lf 3359055)) (node (node (lf 16174686377) (lf 1157540562485264398) (lf 16174686377) (lf 16174686377)) (node (lf 6107603027) (lf 107763280150566) (lf 6107603027) (lf 6107603027)) (lf 13724936101522781667380) (lf 3506559))) (node (node (node (lf 918828892453707914) (lf 8855364989270316662824) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12819325103) (lf 17248911468) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139083) (lf 1126008766681628722) (lf 138003542139083) (lf 138003542139083)) (lf 9445872513900345000124)) (node (node (lf 14698143883) (lf 9150503897146556252218) (lf 14698143883) (lf 14698143883)) (node (lf 57730333745221) (lf 7231871351402665394188) (lf 57730333745221) (lf 57730333745221)) (node (lf 2105561) (lf 9076861042636729712710) (lf 2105561) (lf 2105561)) (lf 3326247)) (node (node (lf 15637815465) (lf 9372081014206750490710) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132676) (lf 7748515294555805351950) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104396091565) (lf 3514795)) (node (node (lf 16443187381) (lf 17247387690) (lf 16443187381) (lf 16443187381)) (node (lf 64327672045637) (lf 108856349179946) (lf 64327672045637) (lf 64327672045637)) (lf 13798705064518622036022) (lf 1144024269602144328))) (node (node (node (lf 927828394321764490) (lf 9150503889449974857772) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1564833) (lf 639585917232857096) (lf 1564833) (lf 1564833)) (node (lf 6241869853) (lf 1099005860212703282) (lf 6241869853) (lf 6241869853)) (lf 1056893)) (node (node (lf 1288081172622204942) (lf 9372026955618059157562) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 128107132035209) (lf 1044912086343630860) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257831) (lf 134153975529546) (lf 15638257831) (lf 15638257831)) (lf 3424565)) (node (node (lf 15906250925) (lf 2105377) (lf 15906250925) (lf 15906250925)) (node (lf 113813078204559) (lf 8707809036785230168078) (lf 113813078204559) (lf 113813078204559)) (lf 1153054011597586608) (lf 3285391)) (node (node (lf 1107989974287311014) (lf 409633) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16443416773) (lf 1126007667169984554) (lf 16443416773) (lf 16443416773)) (lf 66528440295481) (lf 9371765723749927010320)))) (node (node (node (node (lf 109962438312073) (lf 9298239962830412316700) (lf 109962438312073) (lf 109962438312073)) (node (lf 11585104751533025091634) (lf 1157554859894734918) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9076798002144061571270) (lf 1126015363751493674) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 69827243696187)) (node (node (lf 14295670937) (lf 7527172400960118521908) (lf 14295670937) (lf 14295670937)) (node (lf 1459212463857270853) (lf 1062924286098292744) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054815) (lf 111063828348996) (lf 6376054815) (lf 6376054815)) (lf 3293449)) (node (node (lf 12148121769) (lf 9372062992111659581512) (lf 12148121769) (lf 12148121769)) (node (lf 8634058123378647646346) (lf 134149814779916) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1117024664621465800) (lf 134156257230956) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3260743)) (node (node (lf 7583703085) (lf 945844441829752844) (lf 7583703085) (lf 7583703085)) (node (lf 14027432137) (lf 1107976775717437478) (lf 14027432137) (lf 14027432137)) (lf 1126035163149394130) (lf 3219847))) (node (node (node (lf 86321394720907) (lf 9371765736944066543656) (lf 86321394720907) (lf 86321394720907)) (node (lf 12684992669) (lf 14093533217) (lf 12684992669) (lf 12684992669)) (node (lf 16711885001) (lf 1062957271447273522) (lf 16711885001) (lf 16711885001)) (lf 68727329366109)) (node (node (lf 10330573028833030774792) (lf 9298140897932261146678) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 127008023060679) (lf 115457848393736) (lf 127008023060679) (lf 127008023060679)) (node (lf 761937) (lf 8560199086184591867974) (lf 761937) (lf 761937)) (lf 3375389)) (node (node (lf 57728185999399) (lf 9298276019115222040654) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912724082829) (lf 882783596854001678) (lf 114912724082829) (lf 114912724082829)) (lf 1941613) (lf 3391829)) (node (node (lf 3959857203) (lf 17248141326) (lf 3959857203) (lf 3959857203)) (node (lf 7718264915) (lf 7748542329347709157414) (lf 7718264915) (lf 7718264915)) (lf 139104664330421) (lf 878296495806578716))) (node (node (node (lf 43432789811215) (lf 9150548923247225389096) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819292319) (lf 16375513121) (lf 12819292319) (lf 12819292319)) (node (lf 14967070931) (lf 13556596786) (lf 14967070931) (lf 14967070931)) (lf 69827243728991)) (node (node (lf 119857371906186) (lf 9298086856935755857978) (lf 119857371906186) (lf 119857371906186)) (node (lf 114912455614661) (lf 8707610877302113878028) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445732885817342951584) (lf 9076897071433748742214) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522857)) (node (node (lf 8560118009301034123400) (lf 9298276025712291807322) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8707854107422429315212) (lf 7453376396575170412558) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1135039063399415980) (lf 3228003)) (node (node (lf 2007221) (lf 141301337702442) (lf 2007221) (lf 2007221)) (node (lf 14564368595) (lf 129749620244522) (lf 14564368595) (lf 14564368595)) (lf 140204444672183) (lf 1135039060579942512))) (node (node (node (lf 9346855575561) (lf 9372026947921477763116) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548449) (lf 78074452492296) (lf 1548449) (lf 1548449)) (node (lf 8389369933) (lf 1126029657402867762) (lf 8389369933) (lf 8389369933)) (lf 2105597)) (node (node (lf 1564831) (lf 8855355999663247949896) (lf 1564831) (lf 1564831)) (node (lf 8560262138234951729288) (lf 1107962482066341900) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1108013067185733798) (lf 9224471026222716846154) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3506491)) (node (node (lf 1062952877965025420) (lf 1157532865501102088) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 936862535504150670) (lf 9224317870850037137422) (lf 936862535504150670) (lf 936862535504150670)) (lf 7986913395) (lf 3457393)) (node (node (lf 8120639513) (lf 141303753916466) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907539) (lf 1062958370958917674) (lf 65427317907539) (lf 65427317907539)) (lf 113643749955258445145505848) (lf 9371864802941729341456))))))
set_option maxRecDepth 524288 in
private def p24685 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7f433f847f0aba157c0e8853f0ce6136c146828b0f2a1e6434886930efa1b6c2b88145072a00143fb8715809a025a383c5a9085211ec30083db1b7a1e4a2aac5550ddb165c6b546458e961c522aac67d0d0619fc23f855f043619f434088c50cfe231c1ffc5ab14c1086e08f889a83a311fc33e8681118a1a0c461867f0a0a20fc0e883ff0b2e086c2af43ff83a219f434188c30d02231428188b50a0a20fc280847f0cfe231c3e984db09ae0a2c143855f023e226c2d5855502be0c0427e84f11bda16741ff45558cfa1a04462867f118e1a0c4618505107e11fc2af811f113616ac0a5888287ff37d445941d183a219f434188c30d02231428188b50a0a20fc23f853f0cfe231c339855f0aba047c44d85ab04560ffc14c82a7117610a423d864b0f561a443a083dc87ff19f434088c50d06230c28188b50a0a20fc28084db09ae134c1fc8303002e029a0e8c67d0d06230c34088c50a0a20fc23f853f0cfe157c2ae83230aaa074410dc6810cfe047c2e141d18cfa1a0446286831186140c45a8505107e136c28084d70606005c403842f03fe00543fb81a5022a00142d0867f118e19cc2be83ff0b76226c11580c10d6a1adc34786910dea1e9c38381d10c961914137848308ea086c40a88c101a622ca1ffc67d0d02231421781ff0d06230c1ca81150b42140c33f88c70ce622ec23d80c10d6a1adc35d868f0d221a5439f87510f360f741ed84c50bfa0a841ff85d90e1e1e743c545558d0619fc23f855d0abe19f44618681118a140c45a8505107e0a9c08f85c888ff14fc33e8681118a19fc46386730dda226c09385ab045607ec2aa81d311721bdc23f86910f56192a376cdf90dda14dc29c84e50cfa1a044628683118619fc46384db050209e411288b31bea16a445d8a551b96159408f883f0a4214144f94a558cfa09e4140822511661a044628683118622d428f850313e727cc4f0821d14a937e62758dd68ddb14dc017853f0cfa1a044628683118619fc463828104f205f44368127033e08bc0b986ed044a1a4c45986c51bea16a445d809f0142201c40a81131bef120c0764df594d227a410e89fc9be718040768da30f2537c61508def89c61c3c3ce875a910719f43e9800313a619f41458279005227a44e0818d030a220a6f6c28104f237ae2ce82249bbf16746ef49298d061a04494854312b137a601480e49bcf28f46f2c09913e9378e0778de181fa037a6b2c32b1ac91a6e3ce869a9bbf19fc33e8ddd88d218aa6edc4131ba5376601480029baf1a0433f8dd583be170a24ac67d0966137a23bc477092a37022ffc4250cf207e412585d104de17fc6e187069ba70a4c1634dc19b8203b2067c0cf0005374637a81d2846f046411b8255051d34be0d3817e90530094001431185220e642548d2f1052137c1888439055d265e4cb8999051d372e153848b06b134be2428487055d221e2718d2f02c920a61cc8dcb09bd209e414806100be209a414c82900ba221a6e7c29105591ebe3d7826e8dff1b1c10f86950dfd37362c985e69b970b841be4dc98526000a2f6c53d09e117a62f484e70bd9371e01280509b8b1a5c3ac4dc38d221e526e0c4c50d821ea43a74dbf88e2125421083af098a0f643a78dbd8f521cfa3aac6950eaa131239ac7570e691ebe38187b10f5d36ee21f860a9b7314dc2b14db78a3a18326dac5370ac136ce07681d30d861e5c37b4db18b3213c26d7c53709e12756247865a9393275c4ea828e938f271c4e4828e9b5b07546d5c1490249367e1488d9e9b530c2c6b1cd6302cd1aae355879f0e5535de2718d770255369e38e86ad8f1e1ab237cc7b10df1369633b848304de03b43828da38f521b02384c67b0ade09bc3bf87810e11368633b867b0a99367e1f383ce9b3b1ea43bd4d9b8f1e1e823a2c7b10e8936663bc87378f621cda6cbc6e10edf1e743b74d959ac60c326c9c1df024d211e1458279031d211626d828d0516013404948418d061a0442388410a0621126b9c59b1ae536061678d808e431d2c39046e587f602e2344c6890dc936460c2816892a3030c05246e98d061a044a8468d8d1a1ba26c7c6e905421a3438b4d8d861e362e6b181689b13357415b46d78d1a1b5a6c3c79f0d55361620980b89afb0da46be4d838d061a0428f8521059204ec6c0c2b702561c843a586d49aff0b2416782ab142d2546283850912a135f62968d679ace138a6bdc78f0e5935d6341867f1ae91cf63a5873c8e77138c3b087770e7535e62718d778da21e7c3ae4d75868615726b9c6810cfa352a6b8c6830d02136c26b84f505f6149a6b7c79d0d4535b6296868b8d160c32696cd2d0e5935ae340867f07d21702378c7770de135a601180789acf1d8c6b0830e9a831d7c6a04d65861a355e6ab82a09ac71b9c6b0c74b0e611a2e39884e30d161d8a6afc2bb1abb34f43954d5b8652356618682a51aaf1ca46aac79d0e1d354e340867d082217926a8c023010e01e26a7cd4114c5353653181e713f501c603880029a9710542f24d498dc61a1c368812a9a8f13b46a2c0230005350e19482a49a8315fc2714d3f8eba34f63cf871a8dcb1b940b34d3b89c634bc0b44d398f1e1b9269bc6891a6b1d7c2714d3389da13ac20983d09a63138c697c6e51a5b1e3c3af4d2b8dc634a63cf86d0948f291c2c8858313f9291e523858513e1) (q (ReplayFast.packedGroup 6 0x5340e7c687139d06f6340867d0cfe24d40e487990d0624bc14382790a82073c2e184e70afa164c290851f029a07dc0e884e30592072433f86810b920f4c3ad86850e1e0a740de83f713d9073e33e8683125e19fc49a85410d0224cc0fd822b0b5607243cc86730da2073c37a86f70d1e1a443c987ab0c0217ec25e842d0c8e24142c384e3024a14542ff46d18f321a0433e89330cfe24d42d58683125e150436885ff09c6291c2c58d7314cd1b46143827909ee13cc4e98a670d0f07dc0f381d08bff1d74343871b0da21d6c342870f0d0219f4499867f126a16ac4bc822b0f321a0c49784db051a0a2c290851f027605740a682c9012e274c3ff812b025a069415085ff142a0ae41718a248f330a041ff828b0cfa1a0c497867f126a29342a2817f10f51e562718d2d06150ffe340867d12661a0c497867f050209e42b283ff0aba139429b811f0a422154112850513e6236a1ffc67f0cfa1a04499893511420ffc391c6830d0219fc2e184eb0ab91a5636087a90d6903ae08884830462192c3d686950d8e03aa38ac6930efd1b6602080028d630a2c1408003023e0074020817e84db039c0b58545006201644d2421b930625fc167898a83a319f434188c31ad622d41c98681118a140c33f88c703a221b42a28673033e15c43be86910d6e1e5440381ff022610b405e41d18cfa1a0c4618681118a35ac45a850303a219fc463821b0b56226c13688b90a86293434bc6830d021b62136c67d0d0223143ca880703fe044c6b588b5085a1a0c46187150d2e01343fb81a5117a09b234bc7150cfa1a04462867f118e086c2d5889b0f2a201c0ff8683118635ac45a8503085a0e4c0e884db09a60d8414c811f05ba20fc39381a3028a1a5c36f421b8cfa1a044628795100e07fc10d8683118635ac45a8503085a0e4c0e8867f118e19cc26d84d314b218042a1879911721a4c391871505ba1ac414c83608e2b19f43ca88071ad622d400280090e2a1fda3cac7d30cfa1a0c4618681118a35ac45a8503085a19fc46386730f2a027c44d8815845607ec30087930d1e37423cac7d30cfa1a04462867f118e16ac04f889a84371f4c33e868311861a044628d6b116a140c1c9867f118e19cc2d0821b0a3e139c2e1879510da067c2a2822f0ae21dec34787a70c96120c05088148f2b086c340867f0d0635ac28f84e70b861b6608f85268d6300bc33e868311861a044628d6b116a140c21683930ce607fc30087950d221b6408986b1102a01243fb81a501091b66017867d0d06230c34088c51ad622d4281842d0cfe231c33986d91ae2150c3fb804d1171086e2d0867d0d06230c34088c51ad622d4281842d03a219fc46384db09a629342a2854310da22e445d8361005e013402787f7102a086c6b848bb87ee1f4e33e8d6b0fa60ab433e88bb09a6136c0e8867d0cfe231c34188c31ad622d46e588b906c20d5c0138dbc9b97150c14d8a0e9ad719f434188c30cfe231c6b588b90a86074452b4d6b83a219f43e984db09a637e433e868311861a044628d6b107e14140fe81d10cfe231c3e9867309b6134c45d85a9085211ec30087930d1e1cfc1ee82991be535ae6b581d11bf6296426d84d31bfa0a9c6e583609bfb0744340867f0b82165c6f34dcb83a2136c26982a706ae009c6e54dfb83a219f434088c50cfe231c3e984db09a616a445d8df9854e37ca6b5c1d10cfa1f4c26d84d31ad637ce1ab83611bdb009c0014dcb8cfa36f63e980029ae319fc33e88c70462120c08a8681118a19cc6f94d6b8cfe19f446382a711761a0446285a90d06230c2a2886d023e17245304a55805a000a460c085117b1ac434886b7017d086e0fe81fb043620fa459c0470005220e08f852084db00bc02687f7022a09b23c5c2b908ff0a8c15fcd550e3109b61ca808483a3074423f853f0cfa1a044628683118619fc463867309ae134c2af855d057e09b425e84c1085210b421788bb116a201c15383f90b42027440a82310c961e9c061868f0e2a1dec3fb81a50ae109b633f867d0d022314463826d0b5216ac45d889b013e028440388150226120c118878b0d1e1b04074478b8cfa1a0446281ff02261c1e35a80bc84db074429f867d0d02231434188c30cfe231c33984db051a0a2c38388150222120c11886d90c9609b40fe81ff0f4e1eb441f88070d1e1a543bd86c70ae203b41c98395005e22d43fb8017012d1c1e341867f08fe15742af81d10a7e19f434088c5118619cc38386010f261e543cd868f0d221a543d3877d0d761e2c40381130182001438a87f7034a0e542b8478b8cfe19f44638673013a026c45d889b08f608ac325470783fe07ec403809b11351b6611884830c02192c3c985558f521e9a261cd3102cd0afe33e8681118a155441f81fd075a1a0c33f847f0aba157c0e888c70ce61c1c45d878b057e18042d5889b09861b6438a87f7000e027c403471589b60a3414587148db31a0c340898b07ce35c429044c38cfa1a0c46181a30d0223140fe81d10a7e19cc00281450db21b6c34886930efa1ae42b884c307260e5406088b50fee004c40342bf8ce619fc33e88c70d0223140e883ad0aaa20fc0fe870711761a0c46181a308fe157429f87d309b6135c2608425085a15c445e88b50efa0f14153869109e21b6415f8145000a0bea3c5c67d0d06230c0d18681118a) (ReplayFast.packedGroup 6 0x16be341868102ba14822b8c6830d0219fc2e084eb0abd12e6341867d0972140c39144b98d0619f4375891a89471a0c340867f0a3e13942af449b89b6134c215ca5506b1108635b87970ea10116340867d0fca01c440484db09a60114001802d06b2011c0218dc687bb1a4c35940458d0219f43f284db09a6000c022826b805a0d62038c80907a61a0433e84db051a0a2c1488355055a09ac0388113022a203c4018013012d01c6340867d04d60a441e982ad10120d5403884b9098210842158955101e19f4340868312ce19cc26d84d7051a0a2c06180af015a025c18081d11066200c280824d034a15c407c877907b31ec436540718d0219f4135868312ce20241a18299052211ec33984db099a190c1ec807107ba1312038c80905220d0c13586810cfa136c266807112c2112c41984a306f62502225c0d7000501c6340867d09b6133424b849b128220cc038837c87bb0e2c1ca894110060df4036800287b311ec340867d0ce6134c266874d0e9e1d4434c868f0d221b2c360873f0f4e1adc1ee83d90c9216bc1d6860f115211b44b0861b089623ec07488230196026c419880f01f209a405e46438d0219f411882291046033c47d4429898a1d3434c86cb01f109ae1e9880906aa0d0c14c832308f61a0433f86730b5210a41ee873f0e821a3c348874f0f56192c321826b046208bc2dd8673144a28d44d68531107e0c2c342c7290d0a1a8c01e483f86ca0d9c262480987a6202440bc291055d2026115867f0d0615940b986810cfa15742728a610b5216bc45488171012284a40bc6830d02220a40ac0c310212026340867d09b6135c14c829b05f2247a34ac0c10d2a03b23c6c79f0f19201e06480b08fff07842ec471b819202ca115c67f04561a042ddc1df0b9113be340867f09de1702115c1730d0619fc33e83e9045613b43f087e70aba150c6f3422b9bae0ffc38d822b0b761f660a581248bf71a0433e85fa845708ac1ff871b0e0e375c2dd80c30162028c06480028e0f1a0433e828704f207dc2c984f90bf710742f2422b87fe1a0433f84db09ae17ec17c822b0b263752115c3ff0e3608ac1f484d7099a0a1c13c841f03ee1a1e06180b68bf70fa41ff871b02e61a0433f84d7099a0a1c13c870703be04942e1815d0296164c0fb841f0bf6073c0e8868714a635fc51346878d061a0433e868687ff0a441ff471b82e61c6c3e987d90a821c1c26b84db05f61a0433f81df0b92170c1f485930bf5150610d82d90a8117ee26684d7083e19f42fd89130fef287c51e840114b51f6638d87d309ae136c17d817312fe281450682d30bf61c1c50747d389ae136c17d86830d0219fc28f84e71ba917ee341867f0cfa24842a1891a8a2b1a0c33f867d0a2a17ec4b441cf93ea296c1438279039d1c6e383871a8f33077c09247238a12219238dc28b05020a4c0ef8127105205fa383c1df0e451bd650b8329146d1bae28288528da31a0433f809d01361722357c67f0cfa1a044b5868312d2136c26b83031242140c004898a8d0f17fc2a189670ba2254a2ffc6810cfe19f44b585d112ad17ee2a388808a2b1a0c33e85148a830b4450e45158a86152443f43ff87ee0aba136c1f50bd1092e17a82aa84571a0c34084f702a614820decd3f09c505ce11581df037a1a0433e89330d0624bc0b988550a0a293a0dec67d0d0224cc33f893514c216a4491822b037a1a0c497817310aa068c0fe802f07fe0a2c1438279097a1484279818f111a295c32080a103ee205c0e8811104963692115c12502e706f4017867d0d0224cc33f89350d0624bc339822b120a10b41c9850302e621ec08f88a10b5620520b9c19f0a8a08bc0b985711b3a1baa115c1bd005e19f433f89350d0624bc1158005002a1ffc08a81a5072a0214357868f0dd609b4450811f10f61514117817284db19f41158017101200543ff8681126619fc49a85ab04d908ae0de867d0d0224cc33f8935045616ac2d488a11246047c05084db051a0a2c02c805700460252115c1bd005e1a0433e89330cfe24d426d828d051608ac3ff80950046145440b8057090608c408f88a103f604446d94515837a0ffc33e867f126a1a0c49780490a8108ae1ff867d0cfe24d4341892f0456047c43d854503be2962115c67d022a06f40178681126619fc49a88a1045607ec0e986f70d221b0c0778df7102d09b6340867d126610bc0fd867f126a08ac08a81d30dea1a3c38341bd8d0219f44998683125e06f42818505120a215428a87ff04da04542fd811f11421a0433e893303f619fc49a822b0d0624bc28288550a0624143ec81d30dea1a3c35a85ff000a005c4048601885e03022ffc50109b6135c18182af07ee29822fdc26d0cfa1a0c49783ff0cfe24d42a0c87b0a8a364c52c426d8cfa1a044998683125e06f428189050a0a215428a87ff07fe19fc49a85ab0b522284491811f10f609b405088168a2b136c146828b002a025a0dec3ff0d0219f4499867f126a1a0c49781bd114215042fd811f0a2a21ec40b854514b202842d489228bf70ffc145828102fe048a2a0c67d037a077c45045158cfa06f4450879907fe19fc49a8683125e136c146828b023e057443d809704da1ffa25ec6830d0213dc0a68520837b1e641ff86810cfa24cc33f89350d060a1c13c81c90b5606f452c85c313ea139c2c9852114b6))) (q (ReplayFast.packedGroup 6 0x19fc33e87e705360c6449a41958d061a0427a851e8287166c6a9403f851609e433e867f09b60a3401f8095100a13341c18193093500fe33e867f008a1a044b5803f0a0624842828869002a20140a58194817f0684001403f8cfe19f4340896b017e08ac05f81a3009619f433f803f100a045400282dd0eae0dac3c2870d0dbe1aec340896b028621a400b860110210dae02286730add050e0a1812903290b7633e867f007e201405f82dd03460014340896b0dba0654094815310d207f40a1403f817e001433f867d0d0225ac14684db0516024c00a801310d220440fe867d0cfe128c49a868112d610bc01787e7000600fc0208825110212041b544a38cfe19f43f383188097001433f867d0d0225ac022828d09b60a2c26084bf072a0e44402893501260054009804d009600bc4348811110220940fe836b845a1a5216ec0bf0346011433f867d0ce60a3426d84d7099a0a2c17c82dd0ade0e541c58391100a250c49a8093068a0df216ec0050cfe19f43bf8781102a1ae44b9867f0cfa1a044b581ff0c01068e022867f0cfa068c0d28869002a201205fc67f0cfa02fc40a419589b613341458279032902fe33f867d0fce02ec251867f0cfa1a044b5867303fe24842168005022602fc02283930d7a1c3439382db0eb2136c26689bb05ba13141b5838312850b76022867f0cfa24841c980050d0225ac216811303fe02fc35e870d0e4e0b7405d87e7051a136c145801b0006024c0218027126a0c9c51744a38036000c26d828b051a024c33f867d0086010449a84a30a2a295a0cac383032a126e33f867d1286192444c442b8d0219f427985e48633010c001422b83fa07fc43480171021020633f867d0fce10ac11580811052126a040c5bb08560204115867f0cfa1f9c02286810ce6135c26984cd05321a641fb894b0ae2170415685950b260bd418c841f12c6255c1d787f712e228ec2b48dbe8b77020433f867d0fce136c26b85bb0602248403883f7055916ee040867d0cfe08ac3f3868109ae134c26687d30d320fdc4a585c10b2a164c20f89570632258c1d78a44863311b418c800288571a3c115867f0cfa1f9c26d84d30b760fdc21545bb8d0219fc2dd46918cfe19f43f380028d1f08ac33f867d0fce22ca325c4f309e116be26d84cd0701020604085a9852620a22a0c413016507e6341867f03f205ca24fc29305ca0aaa24dc4db09a60d641b08539049902060408dc881d3120c118864b01d21eb4135c7570d8d0936341867f0abd00ce341867f02e6159428a8032819f0114340867d11f614144254081805a0202019c67d05160a044d2817f00661fa401b87ee806700cc01a881281031a0433f84db09a608ac1ac83f70b750116341867d09b60a3414587e10d260204410824d019e1b441158045000600a4135809304d30b9400d40458d26134c33e8683019e08ac33f89690fc2136c00181a1005a09ac1ae83f7008a251a067c6930cfa1a0c040882104d219fc4b487e10006033c0d080d111ee29644ae861b14d214dc318424d84d21a4c24d824d1359126e24f86930cfa1a0c33f87e10d02077c2e483f70935093633e868309b60a2c1468693012e2004134824c893f1a4c146867d0d0608ac13489ad09b60a2c04b8801049b09344c842698cfa1a0c04088210cfe25a434089670b5216ac2d7424d80fe270433e868300521f8400141f98aca14544d241d38e1e0a920d0c53f09b6134c1458281005a05fc1ae851502e503ee04f80208103020434786c10cfa1a0c33f89690462120c07bc11101d1020e08880ec810319f434181110d02259c35a8081101a10bc0ff80bc81031a4c33e868309b60a3414580811002030c04b40818cfa1a0434189670342254c212874f0d9a19fc4b4848302221a4c33980f704d207e40e880ab018620c424f84c501f6020c040897a81ef1e4c33e86830d02259c0d08953084a1d3c366867f12d2120c08886930ce6150406185fd0ba207440558831093e131434880f7010625ea0d0c67d0d06074c45387050cfe25a411881110d261a044b3867309b60a3414580ad015e20c40e881f9049a09bc0618097100206840ce8865023e21fa348c74f0d9a19fc33e868312d2120c08886930d02259c33984db051a0a2c2e881d1015620c424f84c501ee016c04080931001074e33e86810d06259c0fd867f12d216ac11884830222074c37b86910d8603a2359c6b90f021b6a34ac1130d291a8e340867d1b991a66340867f07ca1a5e2cb85c08d271a0c33e87e11051192603089be8c87044c46045af928e028445345418cfe19f434189690d02259c2d485ab128e027c453426b89b6134c13544ef94460b3c527421b8056000a038c541043628141698a0c808b1a0433f867d09b6135c26683d3101201c402285a909de0bec2d785c90b821f4c2b885930b2e047c20f84b9143a28344c58a5314760b4420089128b5f135c26d82fb1322285451282d10cfa1f5c341867f0006190c2d7855f023e1a5c25c8a508b5f19f414082790c9113be02285a900e220241e986830cfe19f426d84d7050209e42d782f909de294450a8a2509720b3c3eb80030c86047c2af86498a6e08946fa88d08c87136c26980a9024e013c13544ef89b6134c27785710186006c4228087085516be341867f09b6134c2d784e509d2157c00180470855) (q (ReplayFast.packedGroup 6 0x1bde39c87810e8d16ee34185bb0dee142428289068def1a0c340893b0a0e2422375c14102591ba623383208dbf19fc33e84650c551b7615d85d70e3e1b6e3bb87908da31ddc3d146cd8d061a0441c88910a0a223a2dcc5b914c5190e34086428b771a0c34085ba8d771aec4f546958d021a5442046cb827635da35ec6bd144519266988d908c87190c324883d0a0620da363c9d1030a279a35dc9df0802276a2d6c6810b5a1aea361cd3d0dc51b061948d6c8b73288c2008a448b5b1a042dc86e90b591af61b48a328d7716e4487850510a111de340867d008a2584282886283a311dc215867f03a211dc30a88be8d731a0c33f804512b6185447646b78cfe19f4489890b0c262442260c67f0cfa130421588eb0c2623a235acd290e211ace6f782a4898319fc33e84c111c91abe69b87a08c871a0c34086428d2b14144664693813229122dcc6830b711a4604c89fa8d1f1c8415d45b990ba1ba448644b98d0219f402284b90b72141c48f46498a0a141c4454643912e20ec28488888c4303f405c461f8ec2138a30dca010132292a300cd79025917fe29a867f0cfa225444986150c2636322ddc85710b2140c42745b98d0219f425c886680b7016c27480028b5f03f403d45ad8a06217a2b7c9cd03ce27c228aca6714921a6450b44c1929a18544a744bf8eca138a251c75d09c5126e1fd82ba8903161c2c789fe88ef19fc0e888af0c2622c2215c6210c36001a210c61f0c32001a19cc2af1272185449b431986461a2a17fc32306190abe33f867d11ba238430988de84db19fc0b988d90c26234a0a2c5351b51016e02d802d1465016e4f384e50d0619fc17f802500b6009415789e70a6a139c27286830cfe0a2c140816b02fe1574191814506161cb4398878f0e961d7c3738165030a27446eb8338828b05ac13682af13ce14d41b4831914ca288c0c284f914c605144fd405b8abe016c16e836b89b60c14269835d05b621ca02dc02509b60c1426984e50d0619fc2af835d05160abc02d82790326279c18c82db05ba0614435433994c213ec6a7431986d2274427e8a2285ff0c1401485ae85fb0b3c15042dd935605c452b42db93560cbc52b42c79b2a05a2157c029137d0a364e8814b131d09b627384e50cfe19f431680db0c5508ae49589270a8a21d20fec4e31a7e0ada0fcc8270ff9073e2dc84f0834706c404941a1895619c20cac4b1083d05160f3821d025e34ac0b1414385fa135417f40ed873e121c26f40d58cf615ba064c3a7012502fe0cd856c817b16fc2468656810306c40bf405f886612bc1cc84de80bb0a6c1c783388097156c1574047822208b401880ec807f165c14b83e9079d00560ff842f098a108405e40138b3218b2003c00700521a42004c4f90285001e01f867f0cfa1a044b587e7008a0a3426d828b002602544028015000e24840ca8503137601fc41489a2800f001c05d8015007e020433f867d0d0225ac34182c90012011c27a82e30a4204ec02589c1136a003c35087010e2e0a8415183230b5a0f5445589b7023e104c05f85150aca073a025c683008e1a0401f84f50a420b8c1648007017619fc33e87e70006005426d828b051a004c04a880500fe009409d80810cfe19f4340896b133226b400786a10e021c5c15082a3064616b40fc811f1155011e00480070cfe19f43f38003002a136c145828d00260254402868112d6011426b82870606057c43481250246141404f89bb055e01fc02389a28013001c33f867d0fce000c00a804509b60a2c1468013012a20141ca8115007e0204340896b0ce6135c25e830300960af44ab842500ba032406a80ab01ae209447e85e912c6089c004807f08ed017625e80070cfe19f43f38003002a136c145828d0026025440280810d0225ac0228835017207d4004807f00ba22640988869024a048c282809f1346011c157404b897a00fc27e80070cfa19fc26d828b051a004c04a880501021a044b587e712860b1c056841d106a017c004c9c1137617cc4e240078cfe19f43f38003002a136c145828d00260254402803f10220024003892110d2012c0a686af03420af424d8131100e05120d0c4db05160a3404a871b028b009405280a3054e047c019404b8cfa19fc26d828b051a004c04a8805022a1a044b5842f03fe02f435d87570f0600540038869008a0e540d28673050e057c280856e802b004c01f8015097a012c060c2e30329012e00a804b0826012c33f867d050e09e405f89930bfe07dc46340bf8b3610aa025c97f0102264433f867d09ae134c4c383f907aa252a00ac081132219fc33e868112d601141458287131614142f988691326057c20e826c802719fc33e868112d6011400281a10346012c00a801310d2204428281fd028a044c21786b30181012e0d0804b0346001433f867d0d0225ac0228673100a0454115850510d2005c40881ff085e030432186bb0eae1e0c2b6802f0cfe19f43f380be828b07f40a2422b807e06841758a4e8343001401f82b10cfe19f4340896b008a19cc49083930a0610b416d87250eae1e0c0d08805034a15ba0d0c03f032a19fc33e89210fce0a3426d828b012608ac16e81a0845700fc33f867d0fce136c266822b00060b04013838085bb0c6415541a1808a19fc33e868112d6140c04084d709a628341fc81a1129508ae209803e8343) (ReplayFast.packedGroup 6 0xa941db830c897705c4197870b088a0c32127c18502c906ee3ad87631a6a1da469c84e30c8a128c3c687670c1e12ec0f285f30ba619740dd84e509ce18ac385863702d616cc0e4812683771f5c0dd879c83cb336c17e8cb2837705bc2eb85d303c219d41278665027204dc3d987b9030204ec37d81690a1a087c2a281e503761e442d98a5e8f3b05942a7879d0302140c3e98138909f046408e8dc71351212e3db866490130ca404c8c408f4710044048c928ad3030c00f424586460c1c40b83d30781090e40284e3052200443ad87631a6a1da469c8d610d4e128c3c687670c1e044c121830d088a112422384bb048a1394273870b02d6049c091813b0ad217cc04c8c808ad3174c288865d059218ac155823d0f4509162518d3d0ad205ac0b78123029609142f98cdb158a203e16982b88ad334d43b48d3909461d9c0b3854f0aa21e741148503048912ee69a87691a72183c2ca84bb09ca15a4385c1670aa2085438544bb897615a60b58d92848b34d469c84a30f1a175c2e981e1049e199409c87b303021bec0b48099043d090e14888410489044e20088291bb22c2c5b38171065e203c0b2401189c6358427e801110960a4c69a87691a72128c3c68767108a0c341858449088e0d8c16182c9022613f42718d610c1e128c3c680111096211418583630586374c1868447089234d43b487d70ece12ec0b5817102de1c0c33c85f50bee0b242198833024e048c0ee813b028e052c28783030ad2136c26e828f0b52090c4d3826e90970fec6e983630616211619783290b522c12008c011108a13f4149875b0ec634d43b48d3909c63584251878d0ece0914186830b0892111c1b182c30592044e3ce81710e0617cc089479d8fae36840b281670a9e15440c082470ad208a409a813b0a2217cc2fa85f714be09ba122c32f0f3e044e4148b1e80232114307884109c613f430f86f11a6a1da469c8d6109461e343b3869d061a0c2c3eb8449088e0d8c25d82c302d605bc38182c905ca049c09186790bea17dc0e4813b0a1e15a442581690f3a09141378115022600444c6484b8302058409c81e10bb2071c12889f704dd12ee69a87690fae34e4251878d02ca059c0c0813903c202642a882290975211627e875b0ec6138c6b084a30ece0fec6e9836306160cbc3cf88450b522c7a422c4fd07f6374c1b1830b10830c8c1ff483d82d620f441fc13b024520f6191854705560b24287479f8646205c15583d305921e7a41dc5f30b6920e61b48d5f06151f663ec814b03ba04d409b883784ba0a3a41ac2c90571209611088249067075c6d5483187460252412c223051d208e22180a69043076c0934815842a059a409c14702690d4e1a98816902301fc01d480f80760184185480d85a20ae23cec09909751c0e2eb81e1026e04ec288850d0592151c3ce82c2897717642eb8675049217dc10f86f90df61c0c3d984bb0cc91ffe32e87fe90130ca415283af0619201604c8c7490071a9c373480185860b2415047f786c60b0a327c5950c9e18ca3f7c0250fd30a4400147e78be61f96251878d0bad1f8611a817e8faf15ac0b6854e8f6f1d543db47d383c2175a3d4c3850e5a060410a81688f3f17cc2d885430a151e761b1830a8f2f0ad43c7c30b05920c8c1554789804a03bc0714787865e0c2a3c0c09917551dde1b482ba8e9703bc05444c58ada1c54262401582260052074c11101d11c3602d8d828dd300b437440bf8cf602fa025c2910095017623c805c8e031a046db46658cea1992331c6750cc517f633c85fc810b045404246478cee191a2b6c67b0ad91b2638686c88de71c0437946a98e021aa2350c7010d411a9e3a586a68d3f1d2c34f47398f021ce2377c7810ddd1d063cb87408df71ea437d47718eee1e223b4c78f0ee11a963c786a48ecf1e7c3b4469d8f3e1a723b1c79d0f0d1d4e3ce876689c71d8c27144c58ea613123a7c74f09891d363a684c48f630a446a240f9821e03e20d0c67d034102f633f80bc8f4f1a046dd41a3823a068a064c11d019117ee02d85fa8f4719fc4ea4097823a025a048c11d0121023e08e808e812b047404a42ab85220aaa049c11d01250c7614a831c8af71a0c2bd45798d0615e22bbc6830aed0f3614b83cc87970a5c1e547a18a6a0c32154c29105510b1614982c485830a4c16042c385260b0a1e7c297079d0c6e14a831a86430a54190431f852a0c7a3c9c5391ae9196e33f865a8c1b1a0430646718cfa19c2305c6810c15182634086088cdf19f4337466d8cfa19b232cc67f0cb1195e33f865684970a4412546a380b61a8a385c6370c6509be13784c51b8a1c2a381c70304dd1e46137870d0e151e1607e80768eff008c04380548b5f14c4299852b18190e1601485ae86ff0dfc1c28c8b0b22346a1c2c58d0b1e31ba1bfc5890b16161c6384197870a132c1bf4191832209d40cb476586520a823b0cd4d13a11d7e51b840114591d6e3ad84e28ebb166c6a543d1852e0f423acc4451acd0afe15f82b88eaf357418747518b1a163c4f841d38e321e740e94747859e11fe23f82b68e7f0afc15043398a6228ca009c67f0cfa004a157c2af08560ce2398c09913dd0ce633f867d06711cb607e8de88e4f016c6b94725859e1c8e1ea82a28e3f0b3c14e471b93b6278416789d88e1f1a0433f891d0c262452382c5f30bad)))) (q (q (ReplayFast.packedGroup 6 0x34e40b0816711bb05c446dc6cb163905860b0801108d2111c365886717022c741fd8185065e1ffc5e648b988d234ca459c46910cd20fe0b5883e914f06bc0bf48998652229a44ac883117122462df83ce907b111444c483788d22252365c2971051111e14b8dd8822702240af4011822600443658d05088e11245e447038476069c1474447829a111a365c011022634d469c816502d61c0c3658bc88e0700440898d351a7205940b584e30c8a1c0c65388ed157e1e3e0a581228e0705c458b84e30e4234d46bd870319961e3c3d88b788e0734d46bd84a30ece20f4185836302d61e3427e8dd307f61c0c6c98d108beb18d4316848911710cb64d0899f051d09166cc80d48023044c2248011048a0cb469a84e31a7219140b2816b024605340ae8bb711662a12196c01104860a4c223814d1a6205940b8882915c1079611d8a11176e085c09b81a703c9091629f85f50486100469a84e31a7235ec390873d02ca05a43c7879702d60854196824502461e840a684450e5a0642121ca2114462eec27b814d042e048c0928137034e08ec0f2c201106d004629f87810486004469a8d391af605940b4816b02e20854448853f100a090c00884e30c8a128c3b38123024e04ec0a581df03ca32cc55685f305a614420f2c329059e0794457c5f30a2122466498b0b06521e2422287a08b7f16542df8632901305ac365c6cb02451d961ea85b68b6717cc2d944498d96111e091816b110d05be197832915ad044e29f818102de044c10b844719962f240c28b790892329c27186450eca0b241688abf02ba007404388088893111c0b78ccb1a6a35ec1488448892734d42718d7b0e421e3a223c1810226085c0b784470802124c04c840109c61c8415d8363070a2d2a369c6db0da50cb610b8b290bee2edc1948d3509c635ec322832c9013048c092823b0101124e0c2836910721e441978bb70fde2b82223cbbb030a111c2fb8b66842f13dc10b411382de044c2498808908b030c053480989c619146828ccb115e329a3d1c16b02cd124e148816f0226332c69a8d7b089320a46ec8b1716f20cbc0ddc3690615044e089818109c61c843d181bb0f02061422382b905760d8c1c28b81059e2d62223c4e30c8a34d46bd8493192506ee69a8d7b100a20243d084450892111c0dd47a389c6191469a8d7b0f46044e29f82430f02061429f82430f020a441828d3509c6128c3908d2902261f5c15c82c9055a0aac24587ef00060d7401483a311ba2106061801a8faf37645b341139af634e435281128f53100415c45f7852237620b7c18102de13d410b853f0bea17dc0c287a88f5f0e6c16147a98a7e17d427a8d3509c634e46bd8645108a0c2c3d08363088a0b0c16487650f522d622fbc4f511222eda2fac293060a18c43dc82e3095e0ab4155848b0bb30e5c1ae87b10701124e194832d90ca1e8210bc14d026905be0c088411a0a34d42718d391af61da4322816f179206145bc8217194e1e441b1876505920b641618abf09ca139c6a884bb162d085e420816f179206145bc8d350ed235ec69c8181042e1e84185844506c6237c27284e709761c2c4748b16842f0cbc3d88b1682df21045218d05147e060427e8135027605bc1948217194d05be27e81810272078409a813b09461e343b38d350ed235ec30787a106161f5c24b83630586374c16483fb0a221ffc2ec85f702de0944192c7af0cc9085e3ad876309461d9c69a8d39148a290c51f8a4106460cb4192879f107a205c1558d1102ce10e41f882c905be091c26f85110a1e124c2fb85f5033609bc10b8c6a908300443c088db108123b616c876491d735ec18648e99ad23544044816b0246049c472c20902bd0046008880491b7139c27281850526376469a8d391af61da425d88da908306144208891052623866ec8b589083061442088df852634d42518d7b1a520c2c1b182c305ca376446ecb8114fe050409681e7169521060c2829309461d6c3b38763108237645c0879f1711236e4148ad091a7075409241d783ae0492463c3a3034523160b8803a91870574175852290af05c4408473390ae1cca460c4451b3d22fe1e98d42917b0bd46e748918652224245dc6330c5a09840d042398c6a18ac11c865a917308f432d48b5840e1822459c2d10ec922be16787648f1f0da43c782b691570ca4454cd3509c635ec32288a7861a225e222889691430f9c6e7489b87f60ae244cc59d112f0f3c1e982a4912b104c43348918f22200627183630c8a2002446c469079d222e1b18dda9113104c162488387c60f3a440c3691afa0aec436c3fb10d921fe2ce83ce90f70f9c40b48758ede1d6a439c4690b3a367a22ec45308ba137a436c44510cd21a6319865b04e219c2433c59d07a1143669a84e31af619142864865876e0a92431c08900a1054627b81508d1f138c1b4868e82a305440f481368e0713f42f9870290bf1c8415c47ff8946138c69a878d1ac234e43b4830d02ca059c2a884450302085431b81390ffe18ba42ec2a100762166354871690af1a340b2485585ca373a318c4f505c60b0a317c63109d618ba3dcc4f50f71214e222830e90a334ac0b247d3830a04ba3dcc2e305891ece0de82b88f3b0f4c40b479186521e5237dcdef0ec9197604c8ad48baf0a4427845d39a6a061469c81648a13175c284812c8a1b) (q (ReplayFast.packedGroup 6 0x35546b0868d05fe281c51a85bb0ae31a0c33f85650ae20c8c1e9829c85ff14cc00281810d0619fc0b2816902d610ac17f85649123298c30786810cfe19f414082790be6247448f8615044a2332446c29514a91c1616781fc8dbf167436f469388260f420a2c58f13f900ee14a8692800b051429c803b000a0a4c349c05b09e117ee2bf87048673160c1ea83c0828b23dc26d84cd06720e040a280231b9200120a2c4db06720d8c3498a1313ce28cc341867f09a626ac1ac832b0aca05ac0a2821d13f50ce6349800500b6136c26b8339026a236c161433986721b1c448433993ce28cc19c803b000a17ec531858711be1a0c33f84e3097e358434687a1111a059247ec16b0ac9237e5318587085634ea446c16b11191e8e14984db051620a404946db9bde0a8a349c27911be23dc2c387a3000a0a4c01d805b09e214dc14082250a521a0433f867d09a6133451989e713f6087434988fb11f2184c477846d1bb60d8c36d46938be6298434c869291ef0014149803b00b613c429b8a6491bf298c01d85fb00091e8e00280c1149d1b6e2718d61097e1a34341867f0f2a0c3c191842b0f4615922eac5d50db6187a46ec41d1ba5236e0a584bd060522fe02d88888077001401d8a33112b0a4c52a403b89b60c14266803b0702001402d89fb1bb61a4a01dc30500760d8c341867f09d61574191857d13ce220629a87948ffb128c3b385108077001402d82c30cfe1a0c275855d09b60a2c01d87fd06aa0b9404b88808ffb136c26b84d3060635441ac403b8d0619fc275855f0aba136c26980c102fa0d62002c4db099a00ec1bd800514461ff44e885ff11230e144df45ff8d7a17fa440c02900f11ff625e80048d9b362418545ff8d8e1c322ddc16b02c9001601d8a33149e16ec26d84cd00760dec02d8881137e1af43fe8005026a1b1c3664005800a00ec35e89e709b613341bd889114ca17fc0a586c69123279c29a829100b614dc278857d08920a32440c0291101223619185648ffb26fc5278a2309b6135c1458301131e025415582d306aa1ff403f89aa91031fa42dd484f829604d23dac6110c26359a3c9c3230f29190e341867f0a6e15742af832302d6190c0b24665945e28641678a068c8719fc33e86e71a72358469a87a10afa1114315461d9af6184469a45bb8076279c5098a331446293c16785bb054214d433f867d0e2619146bd84e30f4215f4222861714ca14dc31546178c2e187400345bb8d0619fc191832b0aca05f44d544b985160a1c14082791346266c167899680e314e4013834b063900ee440884f0f2614e4182829500b61a0c33f855f0aba05ac191834b09e215f403884d709b60be44f38a131446293c4d582cf0542190c25c85bb0e26191425082510d4a138c01d8533071a0184332836d0e721ed2038c28b02d60a1c09d811f111a01c40af81291356284c14682a10e221c4c34e86a5001e00f405d80e701452236002813b0d0219f45098a23149e0a3416782a10e2234f46948767057204b428883fb03c217442f48a628e3734d42718d390c8a05944ec871b054122063c9805b0d061a0426d84d70a3e14840ae82fa909f1e4c427485190a204aa427c84f06c6284c5118a4f0e7f0b3c39f82b6909f1a0c33f83230a72157241ec53906391ffe103860a8f7308fc0bf479f8322064c0d481368d130b846e745bf936626d426f44bb8b3a223223ac07b00ee06ac04b43e180fa00ea0f2c14b02650586344871c802305840f284f509ca00442ce8d3509c634e46bd87690e4212ec3cf41e587c205842808011075a183c0f28d3508ea112422386cb15a111260c2844883cb16fc280859d075a183c0f288df08ea11a41e78713117d16fe0a68217026e16fc09143e182c21404008853f060a0f8427187211a6a0eb430784750f3f111c365879e88eb1da46bd8d3902e20cbc185847506191e7e568888116151c2e28e85c48c6305c42614475892e05942a8854f08ea066c1c5844f01aa1c543a445d983ce04b22dfc25d034e111c0c941e594262edc0a6812303ca04921f0c2970c621ee417184af055a0aac1f085d882c30584008883d1a6a34e4272859d1af61da425d875b0ec6138c322870b02ce05a40b58127024607242df879f06160c34222836303022bec3ff8c4111da2a840a58d51175606145a547ff95f623dc27e8c5106d21ec45a5479f8eb61d8c25187670f3d16fe0b08011107a34d469c870b02ce05ac0918127041207240b484e50b3a35ec3b484bb0c3e1bc43ad876309461d9c271864500b614fc0e387ff03ce0c3422283cf07a60a942df8891028e213c412489191ee2eda2dfc59d0c6616fc44a479f86520c8c3cf8c408e1708540b08011107a34d469c84e50b3a35ec3b484bb0eb61d8c25187670a7e1ffc18684450c661c2c0b58127112222523ffc32911ba1ffa41ec4e50b3a34d469c8d7b0ed212ec46d416182c234d46bd8329061a138c322883d002123de1e783d307ca20ec5e78b1f030a1ec45c447ff8d962c120b0c7ff02c123061fd83d307991e7e3cf881707ca32023ffcd351a7200444608469088e1b2c4338b59160a0fec0b8832f02ca1ffc474c185176d23063ad876309461d9c69a8d7b0022167446e88c10619237e3658ae091bb0c8c197879f102e0f943658b1e82c30584698801111ba05920b0c0111a6a) (ReplayFast.packedGroup 6 0x10a217fc3d901f10b5e33f86810d0601744b287df0592036c295850100b60b5c17f84f10afa165c3ad876f0a960c8c15586f50be628d41948a1485ff13ac33f868300ba1f7c02d84f10c1e001429e42d78cfe1a0c3ef852b0c1e0b2402d86810cfa136c26b84d3099a00242cd85e509e2067c47a842108561d6c4ad876f058e152c6e7894505361994502832f1afa12e46a385be833f0a0413c822480bb01740028a570a0618e42a1819f0c2a184c530860f050209e4112860f000a1a0426d84d3099a235c35b83570d3211b20cfc60f000a136c26984cd050209e40b9835714c21a64112846d0b9d036e0028a5680bb036c281860f05920014340867f09b6134c266857100ba151c49883571b9e067c236895f089a29120cfc3d309b6134c002867f0d0224c41ab82990a621a640cf85150eb61d8c2d88a60833f183c02d86810cfe19f414082790b360bfc2f2405d8d0219fc28187e301b614c4164800500b619f42d685bb00ba296c004859b143e13c42f282cf07f6283c1558d47064620e44de405d8592140c06d85bb005e16b42b8819f0d0219fc33e896b0a620e4c00284db09a6161c32f861f0ada1dc43c1805d12620d5c6e7869907a616c452c405d8e6a00144ba867300ba16c452c8699141e0b5c19387548b770014340867f09b6134c1ae89a512620cac1558a0e8ae300142b88a568b5b183c00286810cfe134c2668a3d08da11344af45718d0219fc298860f000a016c33e84db09a615c4498855106ae1da414c8dcf1a6a15f430b851512be0b1c2f2457186460ca4276c2ab142509363b1875a81b7140c30782c90a02001402d86810cfe136c269828104f2036c3328a0706ae0a4c16c8985058a0934498829b12920bfe163895f0856089447c424d800a28c430786810cfe151431c854310ee28d40b9861312520b1c35885c881b7001451882c901b609340028a310a56140c164861f0ee2373c1e985b107ee28d2126c58d0b021aea06dc639146a004e1fb8dce800b0bfc44689ef111a0bfc1268a39000a16743af400585fe22341268a390a6e016c2eb82ff111a093451c853701b6004c00286650e6215c2126c4ed111a036c17f8a2f0b0e160451b824d146913b644682ff0d2a27720b4c21d02d105162c0814488ef362c18542ff8e1e00140c0847713b614d417f864314510bfe23b89db05fe036c50e85810b0e28941268a2688ef11dc06d801309da293c15982d3131e001400982c9029616ec00f80af0b5913b600281810d0619fc4f384ed0abe15740b583230e3513b6002828b04f2064c2768dd88027004c06d8a4e8e6715fc2714731851609e40c9861b8046372206dc4bd08ed004e06d87310026223404c87271459004e06d861b0e621ccc00988430b1e1c9c3ae484381321c9c525475d81320bfc4ef4733911a19fc33e828104f208942cc862b08d202644308a2c8e630a0413c8731044a22341458287050209e44f7884913911cc630d80db111a001402d86810cfa0a2c143828104f2004c5008731031e04c42f389ef139215f417f47318026223402d86810cfa134c26680cf0eba11b230dc0db000a016c340867d051609e427585e703ea063a126c88d000a016c340867f0cfa0a2c14082790b261a8c2f285c1049a14dc0c78131044a0b1c0678a64858f134c26683c308d90936340867f0b26170c446800503021a0c26984cd0dda09342ae83230e62047c30d844508da004c10a8733013227bc29a82c68e6722343998a2c8c3719fc2c9867d050209e43158225019e186a398c8ad13bd036e398884301b62124456c09913ad22466f7829c8e3714d438d476d8dae1db206dc0db14c9210e06d8a650e62210c430c9df109300140c085350c851cce29b800503021a0c33f867d0b2a09342ae862b02d60c8c22289df0f4214d439948438cfa19fc29b859d1bb91cc644680db147214dc3988ddf14591cc644687308ebf026451640db93ce036c14c85150d291c6e399830a8d7728b434c8a3481b71c6c06d40cf8d76033a38dc4d709b6140417c870f800a0a4c1458279000600a40c94477908e0012067c0cf085611da35dc6830d0219fc35d842b0c2623d447c850510911aee33f86b90d6e1414430861510851ade340867f12be185447745158b0214522e7c6810cfa258421588fa8b77016c1458279026e063a06dc5bb0b02036c17f89e68ae32234341867f09b6134c1ac855c81b715c42dd8293111a1a0433f867d146e17cc48e891f0c2a1c3c46680db000516ee44685bb146a299c2c382ff13d116ee376860f111a134c266828104f211b42dd82250b9d16ee307828104f20894215867f0cfa16ea2e7c67f0cfa232448c8615122d16ee4688613119d15c62b8888d0c1e0014340867f0cfa0a0413c85bb0b021adc4ee89eb0a6217cc48e891f0c2a08942e746b78ae216ec2c08695911a0bfc51945bb8532223430784d709a613342dd851505fe28d434c846d083e1a5435b45158b0e163428a42ff8a66138c25f8d610d1a0bfa34ac75f143116ee30784d709a613344f4869908da107c35d86b68ae3223428080050302224453185870b7627744ec89e90a621d6c6aa857102d605f44ca832b0e35173e0c086830d0219f41458287050209e446688d11196128c2e786951a5204bc4568131138d16ee299888d000a06043ad84e3097e))) (q (ReplayFast.packedGroup 6 0x136c269800501820d5c519802f071e074419486f51396079c4f6402f8c1e067a004c00514ae00dc00483ad021e161c0198009149e00bc51985310d0219fc53086990b2e170450983d30652224201ac141025500ce31c8581006e0024527802f075a28cc298810f0be6128c30f87670ee214442d9813b03920492004c009000a278c0048a330a62277c2c6844d006e28cc02d83c107a61a2c1918329102e2762004ca330012185c2158531045634d469c816700ba002400284db09a60d7401b849f04da0a2c04b828102fe049c40b8035014200ca01ac281000a136c269835d0856183c13c8613044a0014341867f0ff623d401a8253134909b6140842b088a183c13c822504d908ae0048a33000a19fc26d84d305160a041ab805d06ce05fc0b9861305ba21e20a2c005147a0ca4504405d8b5200da004ca330a62183c01b805b09a6133402e846d0012051411585871a6a35ec17f422b946600dc149800514b60cbc41489ae828b00dc0048a330a621204345405d946614c4002867f09b6134c0a2835700ba0c340b9861d12550176519814500ba036a0a2c145064621ec1964145800a0a2c14080db028a08ac3f7817e828b293c216836b054e05121b5c02f146614c401b805b0cfe0b0c48b836306d5051651985310d161a0433f8144885b293c0178a330a621a0433f867d02e62464153868b028b15f42e08144865b0c8c06d879d14660a2c143828104f20cbc21687ef065910b65198531006e016c2c683c18e760f041fd8dd306c6359a214cd9b1a72059c2a48622806f00dc252812909b61334145827906f6063c1c24037894a04a451984db099a0df401b84b9085210b44ed442982520a2c13c818d000a1a0c33f80f90e1a223c4498a1f0a8a10a225cc6bd137d129601b84bd13a110b62ff89b088531c6c2a1888e806f00dc5274421843a34ea1ecc0290f090e4e10e858f0c910e3e33f817312561854136422b8d0619fc115436b8c221e521b3c28b050e0a0413c8367065e265c1948367800a283c19589a486cb0cac3ca4327800a379217fc88b061d0b5e01280ef00ad0b1e43a8550856b1da42a7429b805a119c18f42538a8e151446c422d87d20f320ffc09f016507ee002828b050205fc1b589ab02e2279a088c28b050200140bf89e705ba1fb4030886a821f298c0048a4481070da43664037821e036c519802f000a136c269803706ba288c1458281000a05fc29686810cfe19cc4d582db13ce25dc088817102e60d941b3887903f621da01bc4db099a0dec08780371466036c017808283f718e431f85f30bf21edc331408383f6288c041852d0d0219fc0ff85470a8621f449f850510b6047c45182b70b4a06f20ffc52d00b61a0c340867f0cfa24ec49e85f30c72168c5318a651a6a128c2cc8d7b1a7a17941fd879683f7288c296811101070da4041411180b61a0433e8795061615f42bf872b14c634f42f283fb0569043e0878a60806f28cc06d810f005e298426d84d3000a0d5c26b850105f2017434186810cfe23fc4818901022216ac2828871006e227a088c6830cfe23fc2a28902821f375c14082790b2616542cb822509a6133423684cd09ae107c2dc84c114c900de08f884c805f136c01b84cd06f600bc1648501000a134c51184ef14ae28cc4f38a1313f60b4c296898f05560c8c1ae810f14c6162c008410f800a295c296805b0d0219f414582790b3217942f383fb107226fc6a88087031e04c400e402f805e299201bc111148a28cc06d8037059207ec08787950f220c8c27641fb8b2227ea088c2c9117d043e02d87f681f31b1c4df40838f6226fa02ec329142500de2968a32805f0b2400286830d0219fc26d84d3099a183c02e804501b614ac01b86150c26184431d863d0c7203e4017808306ae249c236810f0d161a5c51a410f8d06136c269800506ae1d6c6aa84cd124e11b4022805b0d0219f41e983c7058e179449285cd054a285a041cdcf07ee1a2c51a402f808a0014341868109b6134c4ac88f3125a034c06c835d103a20b40178253094a020c17f86be81f300dc02e80450c2a183c341868101f2067c47940f985920174191803701b60aac295804501f2128408780450f6a281a087c0db0a020b2419182ab06520cd433285a9133903e606d82c9064600dc1558111085a0e3c31d86730e9e03e46d1810e822325b4194896e821f134c30784cd0592017406d8045006e184c31d863d021e11b431c850100b61a0433f81110652199451a85970b820b1c162411189a61334236804500b61a0c340867f0cfa281c50a832f0b2e170404182c70bca20642e686f4821f0c8c341881b0556020c19a832f140d03e606d80370c7610b4339838f0e9a0f643aa83230c72017402286130c1e0b2434184d3099a043c088846d0d720aac06586f51056198407c4111806e017402286130d06044406580d31056094c07c41118646036c01b863900ba011430986150c1e0b2434186810cfe1ae415586f50b9a239c1e482c70b82238c14d8a14821f1e6c307800500b6134c26685cb0bfa07fc0fd810f08da0a5c2cd85ec821f1a0c405809b114900de06d852b00ba011430786830d0219fc33984d3099a259421682d708da256c30b842b09321d6c47a876f0a9615341c78473006e207c065810f105d00de088822d006e3702087c10f04a6) (q (ReplayFast.packedGroup 6 0x14d459b46bd96de14bc59845fb8da617ea35dc40707be0f3235cc40707991ade16788ae848b0b443c540f988ca091407c83208d6302645a446a1883a0b121dbc3290d420edc34543b387660a8a351c5310a6a2cf2350c52d06521aca34cc32305ad1a5e5a1832916911a56475871286930d2401d44298a6a11220d2c52f0851045608a81a4802314b400844a58522129216dc2df05b5126624c831c8d23160c3b245b38afe16ca33cc57f1075005633c80148a97080c2a545b9868616e211bc52d046d03a633b80e88c9f13cc327464389e6190a2d2c4830b49184e29c861289bf009c26f42458a7609120e5c17103950c2e29a830a8d0713d44614681852e1ba230bc43b0c2d19fe27e8dd286f712cc1bd456b89ea15aa26dc4fd0589084e15784da839b10fc0e641458426051225cc291097107ee21a81fa897b096c25e4183891e060a115c22b0a2119f616c82a28ce7090424686588cdf0a4c27e84f08cdb13ec0fa8138831b069c0c6466582fa048a331c19b01a904c60d4825d026206320e0cd29038204ba330c59b082a0f42262c28904ee064a0d2c1a5072a13121a5c539004e0d2c18f40858b1634d2019c0330109197e0ae81228c9f180c28f46438c0614822d6c52b0b5909ae13580f68c7f045c08c80e08c7b10e401d463b890e193a269c61109a5187616787b28c2f08342de860c87e306c404b43eb87d60fc401d461386860c7a308c2c50732374a2ffc59309e117e62cc85370c6917be18f8397064117b629b85950c9a18ca2f0c48706b9173e17282c48b9b0f4c05445bf87aa20ea252c4871b9e0e7c25242538a7608e207cc3970b3a03e42ce886704a60f3a2ddc3df080e0f2a2dcc19f09520c7a2a0c117023615022d8c6030b8516b631c8581058d16ae3d085351ac5169611886468b470b6416789808ae3081409b456f8412080409b42ad85b217cc15182ad0a2115b60be81268ad70bac16141a38032007c1d381a28a9b0cac42e454b840204922a4c1a5072a03521bdc293052a0e6c1bd4439887210c41624547898e13441c0454582f605dc00442bd82ea05e400440bd847a02f2156c6450ed5017614982bd00ba0aac24582ac8a870e943d7857a8a2b13f41408dd308660c0a145c1ad05160e94140404b80961722282c4fb1b61140e0f7813889df0e74254838289db13dc09b44df869605f402a44db829613dc10b81250f1e135e09b825d04020012269c303058913365a584c198be0da462844bd895618a433644b9887e10ec15644a5894e00ec21984310559017602e84af055a10c401d4499902e0c7c1558439095212141cc803a80bf129c02f448186560a82239c1270412048a22ec159024910b616c82a0885701fc00643a5874a15ea1eec23d04f10f060a5823a872331341688c3c871f122c01d423b824608ec092436b883a02da1b3c14d02450d7e1cb838086b70d7c268835a865b179c2f784350c190c9e259866e862f1a8438b431385a20a82188c4fd02710bfe232886680bf10cc02f42dd890e0d6216dc34105c200ea11ac1af046a0022157c11d0236052c00c428f89f22372146c55f0ac208f4247865685170e6c0d6857a850f1c843b5428189fa0b0a13cc4e504df158c2af826d874215ea129c43104a312bc01d424588ca0c7a11bc329061508ae6948d3d0572174409641fb8bc222d20e8c4150b360f320e6c2110e01072e2978164833f0d0c41e41838482156c32c4173828214443b6812c82db10cc22080b682c705c4462880302c90516221860c8223119443f410f86aa0aaa07cc48709160f3a076c05700a606c404a4005800a1c0a06dc0050fb1033e002845c81830014412405f800a03b202ec00500bd016e0028310808b001411b403b800a137a004c28f000b1a4400480050a761b7c52240058d220012003c32306c60c72002c007000a29142cb8a6114ae001c522859b13ce29944fd821d050209e411286810cfe18e447c803b14c617cc527403b850209e40038a45044a166c33f8287097a07dc3b088b0800f001452b8a65000e18e46eb8a60800f279c53289fb043a0a0413c8225007614ac02e80070d5e188a003c67f14ca0874437868111f21a0c47a800712ee14ac02e8673088a126402288d908e60e4402d80cf0ad612fc08f868d0b8622740b18a610396073412885f904dd016e33f868311ea001c4bb805b0d02293c29084bd023e211c4e885c3113a22140c18a61039607341288708808b2994295805d06460b1a01dc009000a1a0c33f84db09ae05ac01d89fb13ce087416e816d0246011447a825306260c5c1a282af11e2284c24b80c1025212f43c7828d149e0c0c16c88ce818319fc34188f507160024182828b050e211c44286c701f235440af836d0a020912022c0090d0615142a4804511aa184c18b86b8807700ec004405d94ca12043938750806f052c09b4009806e0a4c0018029006e28cc00285a90f460b6c14584db099a09e41c08193137e001426d84d306ba0024519811103f500ce1ee86c4801300140048a5d006e0c9c51e88b91bbd00be226868a8013036c01b800901821a0c02d86810a3e0b24519802f0a62298450985810df500be06d86ed006e002425e87070d46136c269800501820d5c3078a330cfe1334236802f089a051452481730ade184c45b402f806e002425e87070d46) (ReplayFast.packedGroup 6 0x1341f843c5824604941558dcf0ab2148c29384f3087616f41068608820b00a408284748787103c22f83d0853f14dc282428989f21792142c52b09c509fe3a187b684ef160431141f9832604e20b0c53508ed054e0b5816082630cac3d0411d85a20a7a08dc5990bd50466296878680c7018c4fc41178b463642031c7f10a82288403183c30fe1018e48687f10a82133c142811d022e046426e82770236037c016802906fa02cc05883fb082a07dc0a9801b026213dc26281f90fd6018c3744131822e04643f880df02360a140588277016610540fb8029051204c40c981348263045c08c87f101be047408d8541121a0a140588277016610540fb815300360fec48783c5005a133c26e802906fa18fc13f8225052e04c426c81f90fd636bc03186bc89b3046c08b87f10166243c1e282970c7e09fc13b82251b5e15044868285016210540fb815309ba136414485790a3e00fc304415389b2047426e811b02a60bea486c90d0fe1243e13f82770c7e37ac1e7490d8232046c1f380a492170f9c0e8490986860aaa2ebc4f70bad209e0fb80b48fe3026452046898b3236ba0fcc68903f2280a3f5c4d909ba0c043448063138626e44d9858b0c3905ce2f981728d1307e450582d312f9168e69587d28787045c08c811b01660f0c05241538032054c17c4063823a045c03141f98b4626241688a1a80c7209c0fc87f100c61faa0fcc11d022e07e21a9c3ed06a61a2401d43ed87da0fcc01d4907842224160d7815e8e2f12e40e682e30e2e0492471c8f90272098c004402182aa238c0104903859e1e2a480c32b1ab123fe0ab88e291f7049411a812691f304dc0d48138917714dc45d48f7886e02e247ac1b5012d23ce08f85c691e308f432b48ef85660dba246c0d100050ea61d4848c91d709740fb48df82aa048a438c25f10e108fe11f8009035e237a473c1af0f71238e0d8812291bf06c400c48dd89fa0aba409c41511651c0e06180a284030804381478d8312204a284c78d1a5234f42c8840103ce14243d4479d8f3a059246dc69f0c8a003c15180bb07a6029a0d1c0c30345236627a84f08c7b18f41c148d7881e0f4246ac3a90af512360dc8092835b09740d68008848315842ae8241091a195a128c4e709ca0c7c1e783d1091610c4128405f80be373a411c8230b890c36195830c91a30ca45cd48cf84be07da466c201040e170a3d7c22504b2037a02fc81700be0f3a1c7cdcf055610c41c742e785ce1ebc28f48cb81322e42464c1851791230e0c28be0909312d41c1484786ee1d82028c0ef00a120ae2c98846822b19ec08a45bf8afe16fa0b1c52f02c51ede3db8cf28ff70a543fd47e3852a212233bc82b0fc503e629d80f8894b129440b40eb8cee03aa448c4fb1121212e297884a8f6f14b43db47658b221d922dcc5390b711ed601687b48ec300b43b042e989ea0ba2350c4f90d4122662968898917f03bc06e48b98b2a14dc33748b7835e09040bf48b58c9a18aa458c15d024922b614a821a8b63164c2d848a58c9a36e2451c1e70fa5227e29a8cc08f6b14ec3da47618a761d8244ec4f31b6113b60a684ec912704940938149057922460f8818b0271149629281b70af1135e27b84d68c4714ac311488f911e331c29a8c06911f14cc2988bf8911719342ae48858a62321243fc1b5012909e6273864d0bda18b413c8275034121f629a8be090c3170c22e886090f314d45df4877830a2de243ac535183121c610181f690df099c338486b8b2a36ba40cc64d103217b2433c64d0b8d218621d860a90bb0cac56f485b827604b242cc859181214c460f48598a6614d4676485199e614c4690484b8a6614d467a484783be0fd442346758cea212a416c53b06410abe157882c909b164c42348498a7636c2423c6030b8920f60ef883d1b25210e1b1828e907b04940b5813b10a120ee30185e49063180c09385c50ce719cc2e1482f983e163c5ed482d8782213c0a5878f026e04940d3825d0ade0022415c58b0b1e349226bc217029a049426b8122904b0e7c28a481f97ca161c5f3481d96a216045a6481b8ade001240cc62b1017096c338480385920b023fdc53b0b3a13c23fbcc6f0afe31b23f6cbaf0b0e2eb23f1cc830b0e321206dc78f109e069c06d47df8a5a356a3ecc265064d1e766cb854e8e8714b43ce46c98d921d0a3dbc53518511ed6235831e8f63163462b47a3856a0a923cec52f181d1d5e1b487570eed1e6e31b85b68e831d041ed47979a72072a3b7c1710edd1e4642c803c89370d8c24d476b8ed61d6a357c6af0c451e1619a82fc8edf14bc0b3476d82be04823b5cd5505f91d962c2858f1a311d8623583208ebf0604336475d83aa04823aac5910b0631da3a8cc7b0a5e2f823a7c2d1056d1d365a2858f16fd1cee2c6859116a11cd62c1859116990ad615a87128e6314ac686472799aa14bc60044db85920fec26d405781de0292028c0511062015a38bc20d0c191c3e6f7867c8e1b1a8c5b9853316611c265a586c581322de235ec6bd0a5a1b12311c6390c451c1e0cb83aa8e0709540044349867e0d22380c25504ae0c422a3c4d10a8e145237dc52d05a21bea374c6e916e1094619085ef04a11bd612b81388ddb07d409b46e98a6a2ce236fc3fb0eb20f42204c09916950ba6174840905891b4e242848b063d1b1e29a830e8d8b))))) (q (q (q (ReplayFast.packedGroup 6 0x170445285370abe0e8412d8293052e06542748867074202e40598443029e22d424385b8829f083413085df0a2e053c3384195886a0a0c45a85dd03290a0e24384a7007509e6000807b00ee06ac47a40eb887e0be2018c03101d5096e452825b116a121c32685370b2a18b42af83a10ffe170212dc8a50a6e19342af83a10b2a1704433825b090e12ac01d86070c0a09e4278425b914a14dc326855f074208342ca85ed0466096c0048575050612f440c428389920a0a3ffc46301a600ec22180a48b73118c01d44bd8bb613c213cc537097a09e20a7c463041a132445a85ed04c2199c10087ff03ee15d40a7852285eb117c01d40fb85ea22f4458815d01f5046e350841d09ea07d433686ed01721474131811a83d707c40f58008873314ec232831a833f0d0c0cf85b9073124fe2cd83d08733205c155839907d924f60b5865e9277077c05443c5830a3524127438f89fa04d21bac15d05ea0f12193c0ef1b8d046e147841d09f2046c19385e886e32cac16dc099166500861ba837107da008416d881685c70b8c1c7443b8c9a0aac452843b0ab917366b78d55007a0a9407385cc80df0a4c14a806f06f91bd627482550de923560dc88d49273026465142838cce0a0c305457b813232a2141c2830af524de5718add086e2b9249ac33b0075219e2ca8866920f16343ad48b58b2a14dc45a48f983be364c3cc89070b8919e647c81390ade23d2311c0ef0145093601580f8833b15fc126867880670674019441789f2105a20dc399074e01da205c5930c0617ac205841b00750e3e16282c30c460e3a499c3fb07a60f2a498c0c30161168e29885a2924304cc49080048b9f173c2de82c2925f05343cc492d89ce1512142c581050924ae0c585029253095412f80dc924f23d413180dc810714b404148638046218a24dc38509361882492c15702451e4e1b48793102d104627c841107a20f346e986110952121421c803a87bb002426283dd024d0806119820091b312a41cb803a907710fc304438f895e0e3a3fec29311b108d612a8127024a080c11a475389e620ea2a8c33502e21542367c369056d1abe14a8dec870f14ac2c086ae86270cd418943338afe17cc3fe42fd89fa04da134c1e70dd5042e2c585851a2d010e107815e80430aac6e7839707d9005615380c304d200841d1804301260fb420c80c30c7a006c085808d07d9003616786d50d9e1c8434f86450ea60adc15c800f05fa14441c3849d001a0ccc00a44218b1e1082181c2c50c7a02cc063830282db05b4269491d882a0bfa35cc91d0d720f7c48e485b83c2216a26ec07509ba01ea491c50303de248613180b0923b030c48e491f866a1aca48ec01f00320e9c17c491b87a612ea48cc58f0b0a33fa06bc0d70c79245e2c785851a4d05ce0f38172922b11146ac46bd91661af425d46318a5e18c2489c3fb0c792006400879492230264673490f8a5a0ca43b540838652020a398c41d03ea02dc0a285ea88f31cc468a442f86461ed2003c7210c8a0adc00382a0822b0b3c487400d8daa1b3c390869f0c8a1d4c15b82b9001a003c15082a30a22143c24e842f08f204523c2c78514dd243e16c8aae834b08740d248ef993a14bc5f5485f8132329a3d5c58f0b0a32ea22ac455110516d612685b4857f0b3c15f82fc886f0fa425d438989c60b4c42f4047886e0292019c047006200ca18fc53b063d0c961c483248f4f09c413e8192834f34bc0d3827103251d0625483808cf7160c2c88aa2845b165c116451b836e146c1d245178a2e1e9a178c2f11b9d185620983ca89430e7c01d43f187460fc2192c49d11dd092633d82490c2a128419245c78c8e1d043d541cd8a3a073430585930b8d10362cd840d07a12436306815f035e364a464cb2711922e5a47ac23304ae0022017c58d005d168e2c685a28c2713f42a2c135026e0494091825d0a8912660cf861300b624221a2c34509311b4e2c481bd0f5113761ce88f486ef09442f7841306ee0dd41e586d309b9105e20b8dd291f703f405848e3952a0b3c54b489388c618ca1c8c391152a2a5c1678a9c87230e44428c2d305b230da425c3ed1b9d206e04c8c1c8fe302645f247eb872e01523dbc0991979115e1f98816863f115c18f4097812e02c23d6c26b0f59025e06180968f0f03f406e4743982e02645ef405f87ce017a225c2970b3607d420a80b908960f4236cc4fd0cfe1844254803a8083030c0d1804100311af61e983fb12050ba627a8ddb0d26104c17484a90c22115401d463f82361f642f4463d818602ca311c3970bcb0bb415545bd895e0aac1cb838e87cb165c1f2805e8b5f0a5c2ce8dae85d70a4c32f815d0db20076175801c8b4711346b34579909616bc428852d18250ab604c8bd880bf017c1e6406382820ab202fc06300bd1516031881a871f018c1c743ed80c60fb20d6c06303590d4e031835284a3018c128420180c608022a0c06311f51376031863c89b3018c471423f80c608fa26bc0631125133e03184d681b7018c06d40f980c603e21a4c06306910fae03183ea857b018c15e44c580c61512252c06309490176031805c846b018c11a42db80c60b6a24cc063093100160318004819f018c06740c180c6030202dc06300b5125603184948077018c01d400980c6002223bc2df06760aaa23ac343102d10ee0d983a487e3) (q (ReplayFast.packedGroup 6 0xb9a247c48f0cb105a629981688823166c20846078b22226a1d4c3a90f3110e627e8438835306a4303406f873a01ba0e6c211039910ee29b843a8c2b13f4162c413040a0b12174c53117a10a9e2c7881e840b104c153887a82030ba42cd841309ea18446ed8741070218540808d850166081404e81f704aa0382493c4fd175524961498dd8922f0cac216430b9aae0c2a48acd3d03c2060424d491184562a623d0c7110f42128a1dcc4e10771243629a8bf2920702645fd48f598321fde04c8be0877f326c04c8c388383128c0e08d3a877b128c6b38d3d077a0aea1dcc50d07720efc6ac462b97b20bde04c8c08811b167435d808d08a6033a046c08d05ee2102085c10b0fed032e31580cb0c65190e29a864291d3161467e47fd8b2a1ff2471c58917c9216e1fd82c910b5228e4398b748bf7079c2fd88a291b321cc60a48d78b0a306a463c64d0b6122fe04c8b6c917b026466548af818203fc2ea48a98b16307242dc56910b61a1a452c32910ca1b0232dc583190117b62f680cb1169114e2ce8452891318b4244865a913716242c18c869107160c62946838a5a1a0a437c58315f921a604c8a9890cf14bc25f4853813231423dec09917ad17ae16987bc86f30d8c033434989f21f8a190c5eb0abd0c7e013853b063e0c74190846106910c7e013837905ea0d2418f48518b0a2dea41ac583188512c6258825290472b3c19a8b76848b0fec1e9824490330fdc005480d882608b2401c445079a359c1e9836310061b6a2eec58b03ce1772405c3e900151ffe1e78d7b10a5114e22988828fcf0da43a747e1889a0aca3e6c5830567138c322873d0e46359c15983388f430ee415143cb881e0f2a376c1410c011ad61488dae8d2b11343604683865206ea1f0c32b07c1190e19588a88ad7079c300404b83be364c1fb804a895713ec376449f880220321d4c1df0026005c2e042eb8b26077c1fb884d11f1005624f885505220054001406d80da1ea2143c40105a6203c036c287115d00760ae856b05d61a0c00e806d0751096e12d84ab001215d4321467d82761e6222ec4e700bd00d633e86b5006910861e984450c290eee0ea845c876b10042104083859e020a1d8c2f30f990a7627083b505720ec41dd869505390ed638c871d1aaa35ec14e83b50f411f7610e84c28def2e04677836919a5192604c8bc8884702645b0432588460c922dac3e90b62107a202c21d0b690c9624e82b3064a1bdc20245b58b1e19222b8c90317b9122e1ea85b486e736d405e42418a72090217ac3730ae10a9e245839f054e0b8417a83ca8917121c24583ca8cb3060c32c823d024d1f4e3e98b168fb70f9c1e547d5835e1f823e9cb7900fe2afa3e7c34f055508e611c80cb10d11f36177803a8f970d0449a47c9894e12bc18d47c7869a1f1a364c6c901ed1f1e17782aa819f167401d80cf11ad1f16349841309ce374a3e1c1d1082a0f4c48a893e84a300b423382508a4b164429247c1866a1f0215ac335056918e660f863918350ad615a82a088b71ad4216445188b611421a3c347067a00ea3c8c79105411f066c781ca8f7f2f5459f818517411ef60a0850e8943249400442c38586374c20c84a08f772f543d6c09917d91e765ee8a87006a2e423c9c09917a91d4e0c2803489af051c0a48008840f051c0a484d703ba00220fdc1fb040e20ec16244db8666136c21046518b2a19442e1473188021dda2f5c6370d2106ae28885f1113617aa064c36300d706041c2401f803e006403581ab0191192629986488db314cc0f3821d022d19c61fd883481f300b407c465587ce1e4a31dc02d08d60392314c2d10e45181e10488f4809b01344634605966e08745a445df970e33641b48cf48bbb35e43e945d5804a22fa2e7c2d90855171e2f9857f0ba916f627e82c30b7a0b122e0c3f7014d16e6329855e8ae30de401d4551841e15c2292c5830b1a322228fc5851a1d145e2c2858b19bd12f62998535194101260d880490f7112de5ac88e917e51146228803a84570b4c0a08767045512ae12d815b02ae002224ac1f5017110e624284390db111be13a8926888713ec39842498452092221ac52f0f39109e1f78822884315fc3f3440b89e6102a1d7c53308410e5e108890c805f14c4017438d90a2238a082c4cb020902f605e81268343132c0d0437b85ca173a1aac52f0aa101be25a806e85f3164c3a942e38b16245a085c59102150a2e24388d8850712dc437425b83ba19542d8410f821e0d540be86650ada146c6da80bc84670a2c1c740bd8246205c15580bd0a361592117c4f505c50836292851e8373026460c416380fe0cd40b141a189aa07cc20f40478862011a0cac0991575053e4888c5e81d708c42d284830f5903a613282570c59036604d80b0819712c440540338a2613c2018c39711b2125445a400584ae0012005c8670016047c3cc400b8b2a19342e08537114a157c1d0814f01b212dc133800b0c6618ec01d86050341002e0a788a504b60a5c06c8267096e14dc326855f06f616542e083a1052606541488867041a14fc2d0860f046618a40048575036e06e4075886f0c0a00ec065846f0062002c3e387c30f7e1f243e083af084e08bc2e3400b81d21f543ed87cf0f961ef41c6800b006500c63e687dd0f7600c43e240d98a6e19342ca862d01b222d20a7c5950c9a) (ReplayFast.packedGroup 6 0x5ce1698172928314d455a493f90ea339a3a4c74918311ad62cb86b504fd226e49f8531113524fe55c8533151524d6256846c90032c4c29a8aec8f3716442c28b1887a316741e883cf01960f4c3cd43b3859e0ecc15c47598eb22002493c5910b0a32a2477c3d312a10d961b4836488431084477401f8186007a32dc65b18d514b62968c5e921f163c6764499805a12623ffcbdb07aa2f8a23fc2d10e9e11fc0de871d07a615f43ff490d98b2163463248c1988e163461d452598c2160463244958a4a12522c4c58918d514ae4608be70a562f7a260c3630ec2130236fc88d18bd0586182841117ce2b9c226807f02c20c3a1dec36907790c0e14b83028bdf0da436f868e86c300b423587610f6a14ec2f78383098e1abc1b048d78b9a1ca224bc45f092d233604c8c0910ea124a460c5330a5e31fa45dc34310f522a629484eb0bb9224e2c88585158121462c88850910b16442c28d1090fb16442c58b7c90cb039c070411b88820c0200bc01702350c0e29b8505060510f63a5843d0c4521761a187b4909f164445448438b22235a41cc099191d05b604c8b068237046c0b6482d86561732153c2a70b1630d2216cdef0859200e04c8c5e81c7116406080e28dd71bac6734801921a2faa3d8c53519f11d9643e8c5e8eb314d464f43eb8a6e1654005864d11260faa185c2d106151d564878d04808b0d8c3ac804485671ccc1598645077a0c1c432431d8c9a165446680c1117500ae00583ef07ea0c74230802a8e9314bc686473983de02e2355ca89085a2ff2208c88508222f622cbc8010b2d041625481048d4702645f342fb852a0bea344c5910b1a2f9a291c6a30a45181e4298cca8aa316443d844958eca31c42c08c6c808b039402280de851b159c146423389fa08cc0db8542816f07d427d8495016e154426c45ff87aa247a286c2cf0a191776168850d894634f415c88c10db5141e195883889f313dc2d744dd86d206143e842fb8a7217fa106c2fb041906f60de874e85170e8c14583d885eb369c033402b80560bd44164497881e1f6a143c141050d07f616981fc889f00b43f4431d8a7200ac17a8347063905b627c86a1083a07d40b644358fde17dc5674377830213720b0c6ab00cd00760b08c5f002a0ddc0b082930006181c2278c41105200a429a801d15f610d45a38185092e20f43aa4435865600bc24b8b4b0b120cac29a8435190a31ec0e28c82892f14d42384435830a05c43e084350a0e0f12238c32b0a190dde0b0829310522eac14984fd01860dda227cbe102c302640b0836f80b6339a0b0c0150132058216ac1df124d071614984f90d11058649a805b10ba213c149801d000616a40e2836f06560b546858029043a2dd40c286d902c2210c68442d58526016c001853505aa163c08b802916fd0b56195853500b60b546988881043a0ebc1b18d9103020e145bc436f963600a42028ace838b0a4c02d8003003a14d440181c500522dd408b81850a6a016c14985dd1a6234240e584f90d12340a0e2c60f0526016c001853505aa00a45bc8117838a070c08b42d5865614d4158875b0d1622046aa849705420a9421482d508e2113c3a4873906dd24d604c805b183123a62c785911959217642e884f00b623a42c88ca691d3026447449059bb22d6a474c05b052610a46ec8b5690bb026402d8bec865f0cbc017484f91ba20ee04c805b179120de195802e901b02645da480380b62c5a1b5c0f101c1005e35084ab03ea005c1b5452d8a5a31ea375c52d1a19181e02d8c6a8217181c085416f8132342202dc92500b503ce0b7885c81c703cc071445b88b61baa2f6c32b1be10ba61748bc2882314d42998c6486ef213c0a5801f0005016e02d8467005a34cc1bb41018142239a02dc10100b62dc2181c8b308d217b2080c10108220c0c02d8cf88fdb23a4631430380b60c0c41b8c5f0b2e1774607430380b60c0c5e145978b2e33ea3e7c58b0afe3182351c83b0a41165e2998c0e89670b7c3e7445d897611a406087ec884314b429a8bf0858b165c1f488f880b7104441b880d058a161c02d86a308422d62209c1e70dd9016e41b805a851304944828126845b12cc144405b88220b1402d8885188219dc210405b845a0b1402d8cb5196e1b645f9422d882608b440085870843104c21084e710050b1622e82c49007200c1e849278152239e09288e7024d222629a853117ed200629a8531185d1fb604e80e08e8332042c08c848d272f8c2c08be68cb3163c2c28b8e8b0f0b8c2c3405b80b61d04182830289b70cac400420589fa04e409a81e10276136a02dc8370822016c5d787ed124e14c44448421040a2e8202dc65900b6139c17484130d260f3422283d300be1d6c6b38d5506c60b0416482a3176d016e49a84131112376c02d87da926b0ba432c8421176d046608c832f0396018446246158b1616145c646118b16161468e44b389660e02181c4fd1bb6104c3088381096a1854181489b8a6a2a4a2c3c5870b0215fc6454587990e161c644483198fe160463e442189c619144448ddb05920d8c15184211acd010602081228f8b04ec1994741860a040626781008cb3162c2c78bd2803b0a4c00e80028607184418144f58b2620c2245c58309150146012805088df09cc23744438236110a1bbc3770f890a9e30782a685d70ea417542e789ea))) (q (ReplayFast.packedGroup 6 0x113c0948015016602b417682b1009a01b42148bdd17b62f945f1835d039a019c296406d809a04a400a80b3015a0bb462d8c6318c2316416d82871532019e3e380c302e604ec0aa806d01260b2400d404d802a04a405980ad05da0134048836908522f6c5738a8717ca01fc398871d0d5a230c0334091802a013409482b115322bcc5ec807f030a0b6c2048091032213040cb87f285b714b416d42ed8252005405982b105da067e016819f06750bb63b2810f08520732087c10f17b10b6e2248bd8816716542288478815b0bb400a8375015a0b6c1e5844f117e14d4059809916fa0cbe0f38601027605ce0d18122816702641a040ad86ea0bb409480ad09320cbc214884b02e60eec04c8ceb19d202cc2fd4173909602646758ce902e62aca197c0ad09320dd417680150252103c17b8369065e0eec04c8c1d1836079c2f986dd01670fec06180b3119e1a1a197c099183a306c0b98a8c815b0cbc0568448865f113c19743758d8a0e0c1ba8499013224fc224438386ea12644664375802a0ac419d845f0d890cee3da833b06ea0e0c3b0445f84fe117a176c0150252123c07284910d89039621f846b0f6a00b417683430ec212bc25a80e501be088c473809b104d0cbe179832e892301340948191119a1244204809101320614158819719ce0da43e987f2892309fc224448f8d8a005427987e30b321ad422484f30d6a0cba23cc3f7075223e222fc44904fe124c607445187ee004c3cc81df0e1510ce33d8a9a881f026446c434194fa0d045be43cb8132228a1bac599098e1184333825286bb23d45ee434182e62dea197c49305ed0bce04c86ea81a7210c06942f1813224fa154c09910ea302208cc73518d5034e5ed858317c5033626284a0816b09c40ed881c815b1d2404c8750802b1fbc00a8447002a0f9c02d8dcf055221ec1cf80ad0602242c17780a708661f6c05280d3019a034405a888d00be165c0f08445039215f4191868b0b2e128c30f8d2912221bc447481c7043a303a056c01507ce21ec6e7839f111a0bc41ae84910152076c17980a5015a1784070822504ea05fc091813b00be016c2bc857d0646242c1978cc11a6a128c3ca86a51a7235ec69484cd0bb22dac5878c050232335a197c01507ce373c446805f0afa0b24179857907f61eca154c01507ce373c43d839f05520dd41f3832e8553005443d8341081e0aa21d8c6930b1e161461942f3914221ec1cf82f285e321ec1a8834d092e0bc21bac3510762117c1e5432f86ba12444a842f390f617843ed42ef80b6046c45042a987ce0aa445087db05e61142154c2ef06760aa207dc9190a4902f64868591121d010e06280a6802b010c00a80bc808703ec02142419a2a163c63541ff81322f720b0c58d0b2231fa086cb7b0b022dfa05ec10d017a0cbc08680bd02c2012c31587bd092a0a440ff84931bb22cca0ffc7bd092a0a446ec8099039b124c59540bd80960d0c4848817017a09040bb83a482c3058429985350a3905861488dd902c1060e084893082c3012c24a818312a607fa087c449168504360e6810d06ea043c1488dd9183202645958bd9099a2a1c461816088130d342f241cd821a0734197c411013221620e6c10d052207346ec8ce711162de20ffcced11162dfa0e6c10d052237640c1c0991696222c62f410d887e012c29c834312120bb440b80bd04821f24262851b021a07fc092404b87ee364c009879907fe077c02581830399010e3a18043115a04a42478495065e2ddc23c8448865f1024456832e8813026429542ed92860aac40b82ed07d902d606e80e50142026c25280b4808717dc3a18579008633944458b76808715e4021809918b9010e44586b0802b113c148822f002a10246ec85970252010c24a87f71832254e4a5840516f11fde3fb8099129711245a544098b2e0a446ec8129045e0054021849508122dfc2248c1e88131a8c04c844916a10cbe04c8449169103ee09482910a7e03ec247832f043614fc094848f065e12544a5840916662d1410e86310d5e2b3a4a5c94b16fd253e10e876e891f0ea42478042929b083c311432f852225341978291129e37645b88099099a168a4a7c2911bb2252a197c291065e25366ec849516662d145bf821d0c6210d2197c2911bb2252c04c8b43065e16a4565494b81322d42488cc4918c6244462d48f597b62f945438be3050e2f5a381c8e70e0523a66808cf118ca09a455c40439b261e642da81af008523063068bdc90970264671479d8252230c3ce480986820aac40b83f307610d061a0833b0762212a306c099182912e625c860c8f7b1ef45fd45c98132322228ecced05d70264632424b81322f8a07dc2eb11e90136125865f009a03ea247c3f700261e641ff81df0a3a123c2e442eb85d60dfc40442eb82520bac24a8809830a14bc40485d280a3048c0ab80509117061441e8495085120be0b5813b07891f8629887e08bff160c2ff40e384f6038a079c29901e5207e47488c08517135414547ed8a6e222a3e7c7cf0fd9207621f85408d131a2441742a7854e207a32cc6591039170614b80028b6b077c2e0443f82b6234a218c4310b69073621f81cc92930d8c38247e18b1a1f8222bc3d50fbd0d461a88456928f072c6cb8354928b06140b4474f86d2359a17ac74f00fe0bd24a1c33b06820bc61f682f10075) (q (ReplayFast.packedGroup 6 0x1e402480930392077c0ea844901d204ec0918177098a0304334863501b218741fd81f3065a17a427481450c2e029624680a481b3026406c8b7481d31d6c3b184a30ece34f42e585370a7e18046bb81e103c606040748705059e187424e85110a1e0fec2f884250ace0e2c05f85e90ef21df433487451b86131420183210bf9024e01881250276049c0b583c50ada14fc251875b09c618046bb8d3d0ece35540f0818101d21c14167861d093a144428788db07f617c41c580bf0bd21de43348737098a0db41dd848114e1012603c8027002a024c0ea8449009204ec0918177098a030404c8b5701b307cc06c4093802a049409d804880f31664013853700620a1c03c81c903be07543ad8763012604ec0918177098a0304334862d0c6e05d430e814107f6026454681f30d0d05d661286911829024e30081e10c1a18741fd86871856306454883d50e1d01e614381250276024a013c0790e4e01e40138d930f3204ec0b581df12060f1425f868d16ce20540d44079804e00c40cf87990276077c03c81750125068624d8b8282eb364c0b5879902760f1404c8601094635dc0f08d3d0302126c5bc40e989362e02049c60103c2308c27182cf0c3a236c1fd8687152101e63cc813b002a012630084a31aee245403c4027804e024c013803101d2128c3ad8d290ec601240ba8099199e33244468011197905d600a8bfd18062fec0ba8c0504d216fc54481c90186188a013c027033f223417941558f9a0f54183871e80d7309c59d81551821009e01880e90946009c0cf84a31a520264682870506c6344c0f3806b025d067e00a8045195e1424653415797ea2fb42848bee804f067c00a802701d322f40748031115a08bc04c8ce70eaa3432074c0e90126055a0bacae918062ffc5fd85ff17d1055e0cf80e9180211241168b5e82332ce460783690d061c1461040e9802a0d8407485990062046409d81250246075415e81750cd203042fa84e503e60cb208cc03104fe03a430081e10232055c0ba88de82af0eec2cc8157024e076c0048669065a139406085f482af166415e81790cd20cb4272815704b224c20abc4890c69046613f801502ae35da074c03101d2005413f81a11aee04641dd8156834309fc25f868d0276048c0b5827f0d8a093c607860d02ab0da438241198062005413f8599025235dc30081e102ae05cc0aa8119001205fc3348127065a139411185f482af1b140c281a08233076c381828881d3005421084bf0d1a01e409d812302d6005409484b7084205945f94079825212dc6bb4045813232aa018c43f008a16546c9879903be057408c81570a6e193400584c50b860fbc1fa80e90a26146443587ed00020fc4018807882af0464022879902ae077c21f80c1035300a407e87870baa239a08cc0450f32055c6c981df0b2a10fc00a81190a6e1934005817d098a170c2d883f50a26146443587ed052a0d64265843101820c7431682670171046600a83610231037e3cc815702ba077c21f80de834302640364119808a1e640ae81570276364c0b581df087e005406f811880db01b4604411984fe04641e2856b1715046613f856b1859037e2ca84f3109a180c1f78651001219a417c85e703420832002c43f04ae20740d480050245011602288bc8093005441c4045823206e40228049045e026468981e7115a24fc67384bf0c021aa40e0813b005203f40c081230cca01d40b583e1162d01260dc80991a263434456801119cd011608c81b9087e166427987e3009214dc2788001013224fc67384a31a7a03f40e0818100ea0e1424d88ff0089012627987e304fe08bc69a8d7b0132343467383290df608dc01480fd0d162afc1b18077088a197c02480de81b300a43c380fd01b10a1e00a87ac8233223408c422f802a217a0cfc01506c104660cf8119120610a42114119802a04640cf8197037208bc2148b5916f214d45c482b3171508be29b81290322227426e86c4833f0bdc17880e588922dc2013c27f004e0a1c072842916b22e245c582b316f1046613f8015004e0a1c07284290d89039669a8d7b01322fb45998683182d02ce21f82bd00a101b65f68c170df62a32013c27f181e112445f4015802a21cc013806d002901360268883189501362c885851999009e0cf8119025200540598027009a22b401082c105521d441724027802a067c013853b052204a444e80e4809b04640268c50833f17dc08c819f045e1d9400e82e5894634a44a5879d165508be117819e85b70b6c5a1419f823201345eb8c4908522d0208cc5f7033e005408c80210ec10b0601082a906f62154172880909ce0fcc160846109610aa623b853b08ea0d0c1f684610635046615482ed0232026449f819f003a0cec2248a7c8677104c00a84491145046615481190f6202642248b7c85530464176819f003a0aa440d81e701322a343768c1485db08bc0cf409381320bb2013c02701250bb65fd852f1991067e02688bc82330464148821b0232005409480b30692067a143cc01045b10a45b341cd838a332a08cc291002a02642cc8129016601346658dd90d420a3c20e871705be08b2036c129016601b2056cc7d0b0631a2049c53b068901361488dd9009902464288118809b005409480b3009a01b6442865a809b1fbc026406782ea22bc15e404d8252005405980ad1696) (ReplayFast.packedGroup 6 0x2a846a284cd169606140388c7b0a6e199444e813b1b0231d2038c32901061c6c49e8c7480b3317c02d829709c211fc6a284cc809b013462f40338c8a358405f401b800e162c2c28d23000e00ac00a82970b0a32cc019812919ee01c419183291a3e14dc0be856d0cca22746da88d5036e146c02c88e50136006a038c4e10f8500ce2c2858b09c200cc6188117088e2e32019ccf700662c7a013c3e9004e01c2026c4e100670cac3e1402b800e01340d480070066013432d81df0f32364c2be84e117c203a40158b4a809b00cc14a800709c216442c28d1103be013442780e9043621f2026c007006616442c28d1103be1e646c9857d09c230640748b79005700ac0268427063d01360d7853b052a13c40bf88b70faa19442ed862c8067037c00381a901be01340ef87991b26001c2708129006600740e2807917c2186c0748b4a8067037c0198c5081bf001c0aa80070b2201346c981df0f3200cc094814501be16442708ccb1832186c0748b78828b001c2c880330399037e03c801d199501e60d7817f116e09ec2d8815e809b00cc003804d01a6196c2708117124a0242019c0070066054c6c9817d01be01e40958c5f17c231ac63d8c7506520b3c14e407981be054c0198d9302fa077c00384e10b2201e4673815701d220f40c0859109c234346828b7906520b3c36683631aa22afc0e1845a81bf054c0198d9302fa0ac4003801501be05540d4407d90de2bd2019c145000e00cc03e8be118be31ac63a8afb059e071e195829c80fb04ac019c0331b2605ac0ef8145000e13842c8807902ae03a46738d05162e2de4167832b0a9a1cfc03e836307b1055e2c88c188067051400380d30cb6005401984e10b2216143cd8ce91a0e0cac08b81c3057e024422d80fd07f618f44494145802a001c1588153028a055c0d4c589190505d64718bda82af00541588153028a001c0aac58b0b22344a0a9c0070cb62214003414583be231c06f4033924e20d461d4007800e03e401941418ff60bfc1fd84650a76167420685e30076094c2fc8347042a0e641b1839b0576054c2b0413197fe0ca4355412f82ba05ca08cc3e9127502fe1958897026100360a0800d0ea502362148904806700cc046800700b6227c22482970fad0236003859d00b60a5c0948119017e02346d740bf800e0a5c13f8dd9017d0466019800708a6167414b8015087e009c08c85290eb209fc44e86bb019e12ec45986090ae60f4c1fd878b05920b44293815d128104660038033002a046409f800708d216742ee861f0ee2112414b8537113a009c09783d1039222c46ec8a7e827f112414b88e0825f001c14b8cf71bb222cc1fd86cb1712141c58f4119800e111c05fc033000e12ec36583d3017e11245c2891f15a102fe00a844916b100ce003805b1802001c02d859d052e02fc6d781290066023640984fe8067001c00a8bf30066111c45983fb09760f4c36586e91002303c3bb832b03a500ce00a8007017e1674019865f02ba05f40468172817f001c02d80bf180209fc00a84e31ac22fcc2238118817f09fc003859d00b6005427186451ac202fc5fc8bff11322fa205fc27f002a001c2ce8033011a09fc59c85ef181d00ce5f985dd1521009e2ce829707d200fc6c9879903be23cc2e286270065001e013800718d5018e2e6875a804f009c0978007028a24940ab815500c6112409f8a7680c7071409480bf09c611243228b4d169e0f5403182a5168e0c8c0ba87b506562d0a0abc2931bb21d44271864508922d24452888d16850516013812f000e05140aac88d0ec905162d4888d15ce11c45ec413f912a0072013c007004e314209ec17d02ad009e0a2813f025e001c094813d0a6a10a423881a902aa009c57d41a9887e05d457d80ef0ada05f443181db03430024060819f820617520bacacb02fa197c0284145828a04fa0abc087064d05160978305000e14b41db8c7a827f04fc446814482ab128c27184491a7a19141d98b46828b001c5f08b430eca112209fc8ad000e317a09ec00717c104be003812b802a3102074c125105e049a003c007124a03a404c8b7908523062074c099111a339a06ccc0908922db205fc5370ffa0362049c2bd024501e600a8ca680e3077c42288f88093083c0f688fa8063128c69484e30e421a3c42d86ce800f001c45e40278ada05f433280ef064e0754431808702bd001e1178049004e00c40dc80991a0a0b3c29b893f115a21dc0388007027605040b98abe800f04ac36a802d000d01c603884df09de0d2a024c027006204a402480d900f2024c05f81d50946112469480991a0a1c1430e836307f603a40f3822b0bb204bc09d81810cca048c1c281a314f903a65be862111d60e1205fc53f024a049c09d816b078a128c3ad86011aee34f43b38d5503c2078c0f3818103421c14167861d093a14442878425071602fc3bc877d0e6e1d146e1836d080605542fe4093802a128c2248d290132328c6548cab16ae09a42f981e701fa2aac48987e480f304a401880270092036400a89e5012601e206cc5950f32077c326800b0b860fbc43083968127128c25f875b1a521d9c37988c11aaa1d8c38282cf0126072406c813f027a026460e8c1b03ce17cc2e385b3038e092428540d98bb2206a049c1250276176460e8725186101e60ab84a28093009c29b80310b32)))) (q (q (ReplayFast.packedGroup 6 0xdfc00a881f00aa02f4036874d009a0eec06180a3047e07cc0c1404d800e12540ef84e101d2005440f837f00da1d34024c129009a077c3cc8d9300920a2412d85b11056213427981f30212154c2ab81cf0816193c000841a80db1e646c980070b1a16442a8806d02ba31e4167829d06560ca4580817d02c101b62c8858d03be001c094804d154e15b416881c7160101560038005092a077c270868901d2090414a821b0e7501360ef87991b26164c27a804c80570b4446d4005911a0012013c27d04f6076c0bc876c80470b445474005804e001c0028d93004605f42bc806302d6077c0154027804e00540028d93004605f40ef86230b52030c0368bfa809b0a2447c82110ce5009e00380051b26008c0be857900c605ac0ef8027005712fc3468167042a1d2c03c85d507ea24d2013c007000a364c011817d002a02645ea8bd917ce1a545ef4023804601c46354023804601ec29a8027000a1e6409d8d9302d604a41e2804d089a020c3608055012e0eec0158acb15f2131430081e1030500ae29a8d9302d6077c01540978a6a1e646c9816b03be0a2410780a3014e039c1e9809715ee1c3c53540978a6a0cac342830c81070134002802300f6364c0b58082809b008c03d8535000a364c0b581df000e005404c8b01009a311a03dc023000a364c0b581df002a01ec226853101322f54573802b861a0cac46b40278046009c29a800503be22c421f87990276364c0b583c50056113402a80970d8220dc5658af90052131441e810306ed025e0028d9302d6008c013802b010704ac02ac5350fb900ae01180270a6a001c00a8099160211c46234027800a077c45880231b2605ac003801500f61134298809917aa2b9c543832b061a1ca46b7881100562caa011c0051b2605ac003862b0046216462c87dd19d9008e31580050f3204ec6c9816b000e02d429983c501322d0c25f868d02ce08540134005800a01546354005812e008c0418005043a14cc0318007097e1a340b3816b017f01e416b84450631008e02a8097010614cc0028063000e036427180230e4203bc492878701be32f202ac055012e020c4018005017e032422680990d8231f205fc0bf0ada19940e4813b089a14cc48385a30852138c2458d550e7a1c8c19c86010ba20c9205fc099089a115c21487e11692186c6274083812e001400380bf10b233b400380630852138c5bf872101de0094041878701bf089412a8257093502fe04b8055000a02d405f80070b9205f429a800707aa10a4271864501322d4430d813d05ae315c5538323023902fe04b8055016a001c2e48535000e0f5427186450132350c63f40b5800e0baa04bc00500c6001c05a88591812025c0be84730cca04ec2b6817d1a6a138c25f8d7b0e421b5c077802505ae0c9c2d48323036a2fec004812d037611bc0f0849b1665025e02a80b51836302404b8005000e305c31c8329182e001c42c80150eb616b43b1816b024e03bc2d481c917f616dc477806c816b025c02a8005055a1134298809917c61f342d48bd6812f001c60f807b800e1a8a03cc0ef004a1ebc3c4406383b605e4093405580c601e400a80071112001403d80bf012e05f43328ca708e604a404c8449005e2cfc19180230efe044c02a4097802a001c44480971952037c6524097802a001c4448d35089211340178323016a025c078c1d5129a049205fc015017e329a06fcc3b002a11245ab8023043a0e1c2228de2817f01ec0318005017e03260be8699005d02fe031807b089a10fc03c8015000e222400284491a6a00bc1918097016b310c0d28cb0812f026461f8b3f070e08542ea82d702060af203dc015000e32b404c8c4680f300543dd4063802a0efa026c32b00c50016002800700e2013403c807b18962494003841108922d1203dc007082201ec04b8af1124a11245654097800e1044238407b989211244928b4280f310445f38bd90ffe2f6c573844d120100160038071082201340028c6d18c211c457e4005800e104403c844918d610442718645000a1f842388b00800b2d0c3928027000a316a03ccbe717b21f845ed407180e206e4003809910b201e45838b1b124a2b3c698894480f3013403881b9013201ec03c832b000e020c1d780c91101020e4928cd080f7001c42c807b1a6221dc0b4407b88922dfa03cc00710b233b465e8b11043a0074559892516da061436c8d9100fe33ac371828f1b0e0de2038c071009a001c04c8859089234d469c8ce700f22c6c567802702d200140c08b1512920e1203cc4e30c8a11241958481038222043b582d103020d8c1c28b75025e29f2038c04d000e01c404c885915d63024195868b0ed6111460a80050e5901c6003809910b22bac599836518110136117812a8057009c002c0fd005202d4002822500f601d413a8255073a025a013c72d005203f43c380f108da129c31e810480370b642e783170901001e003857d002a04a4015805b08a6009c00d846502220f7c026807118a615fc3308c5480e30134270807105fe0fec08883d30a760a5c44e81410ae22f52026c24d123a16142c584e11862045c30a401b8252001c2be802b004e016c00d8c51000e00ac094857d004e006c0268071990615fc640405986560b3c15f886d1ac90136003802b052e04a42be802700362f8402d80151882317c0268afb00b2) (q (ReplayFast.packedGroup 6 0x4345af859d115504364398b590222133c2ce8113021a2e02089c1131716162c5a54113889604460028b28821b010c2864103824a049c0bd84d681f7020c57740e789d224aa06fc0e50245027e47b80b080ab1e045e5404380aa010c0018297013d03760a3812281a3030400481ef01fe02c406e809b024d015606f8043800a00b402182e902060154439809901f5015602a82e90eb2026407d805b116612ec1228bba808f10ec1a683ea8087010c073804701a207bc07240d1808e051c267804301ce14a406880b101fe131426b8127047a09ba068c047028e00b402180e701ca03fc2cb845d013f0bc43b24047805a010c0738529024a048c255892d01b2131433781331242099412b82630b2e027c31a80b9097603442318047083d010e0868042821f082c1078124821b152c0ea80c5100e028a081cba50a6a2e42021c00501ce0154469813b02920824101815b041e15b447d888d0206010c29a8ad31732006c3f48b928087039c2b6800500aa2b6c5e087e917660b642e7869d0e220a8c1e98042820b19245d54103964614d459240fb90f22e5a074c24b1835039e446827e812720cc103809281bf0a5400140c981322ee202ac005111a0152059c099158501560598055019103662a580d880ab09fc06f80e702960f043c783bb0cca04cc02a818b0345039e29a8a9081cb135c262882081bf09fc29a8a910296048c1dd80d983de1312064c27f0166032406bc2af0296084c3c7866502ee0eec1ee814b02e6030c0f78109016103264a08a8a817f21a455940bd898a197a05ac0f910ba2ed2059cb9d0a6a22345e1409787f2015a046c6c907b5020e57e8af50c5229aa036c10d0b1a01b2040c2bd11be063a03dc15903ad01c6334832c80db160c5c74069852a14e427840558012131446f40518d86007615c82bb0dee0b3c4078a79003a2aa2026c009057a237a024c63505060382018c8930865008e2408c60801b37bc1894007859e008a002c007000a00fc00a8051001a1eac623858118850036028800500b600540068c37002a001402d8be9000e0054002805b193210142238b52801b00540288c41002a001c028888d009200341dd80050062013414b80550005013600a80070092001414b8b2d16ba2d5410e806b009a0232018c015000e0124224803117d5014600286cb00a101560358129094634f402a81e103ee1804084813b0c7a19c42b440558d0e24c41fd806905720b244204051800a00fc02a8051000e1d0202ac051000e22342088005088e016c02a8b4108922f5a02ac00d000a111c4468051000e104401f817300d601b409d815d094600c43b38b4d169e1adc5a34051800a1b2c003800500b6223402a888f001a0144035800500b600fc28b800d088e12fc36b8449000a016c0b98b6b0276176202ac88d000e165c0068005000e01ac01f858700a901ae14b80030cc2105406b4055801a0144002844700a90066091823b0102006202ac1730276057400284490c0207840f3868707f6105430e8b8280a30144365800480a32234006800500b6001c028888f17f2001402d8ae90656001c603858f052e1f0c6ec832f180901460028447001a0014446800702e600fc09d815d0762165c30081e103ce1a1c20a806a8093222425e8bea801b001414b8dd9001900d62bb8706801b00340038015025200d45ea8c47167e1efc299883d00e2310a01ac00d000e005401a8049111a12f2026c1e70c0220fc2614049802a001c002803f001a1eac01a8005002a04fa01ac00d002a2fca013c2970b36192a006c129000a0144162800d000e0124013807908ce104402d806d009a01ec2c3865903a206141e98055152e00d4626405586d211fc3a38a9c809b01440948005058a001c024802700f2119c006806d0822111402d83b1009a2f5a006c005000e04a40288049004e01e423382c500b6003402a808300f616142c78ce080f7001c03d408380a2012400280070252009c03c8467001a015429a82c5010619642c2858f06d211fc5644083800e04a40288049004e01ee03c84450d8214d4002800700f2119c222805b089202fc25f8d6702d605f434685df0c0a059a02ac051009200140038129004e01e4233800d088a0b1402d83b10b2e138c0268645026205f405f404d82520014162800709461d3c041876714ea2cd40be856d0bd622a4146400d8252001402d82c5000e24640268c0f01ca1c3444d8533001a33c2028c00500b6001c01f804900a202cc031807902d605f422284670af203fc2ea821500aa01ec04b85ab0652059c4188d30812f001c07d82da80f715e45ec83b101062f5a02ac0070af2001402d82970a7a015403d80970986300204bc0830b560ca42e98b8481071d3c53a86fb166d01ee00385790986303a038c581089101b6003841101f6043a026cbf9198e10145af4049800a223402d803f009213345f08c5115422d2c57d818505e9012600380050092016c0268cdd180210145b3404d8b2e0134168847f06d219642f68ad080ab15f432582e2809b2a4453f8393158d00fe14b803f091a0462024c007181e33ec2028b7080870754021401d86d2324a002c00509c2001c24a868903be03a402680550e9a0124456801c8093001c24a81df09c203a43a6804906fd0156492873a809b001c002849503be138434480e91b26) (ReplayFast.packedGroup 6 0x4dc0a4807109ad00066c980df1b5a0d9c0388517013a0c1404a832b06ce048c09d878f000213a46ec810d025e00cc34f86f70b9e2ac2000c0df06ce088c04b81270a6e0004278862501fe248c04d80e0800336b413a827100020342038c59909f607c4038406780ce18ca04ec0470132323c0238303192a13e464884bb07a60a5c14f8c97024e07240b3409784ea14dc1374095808e02540128b02812b00940b68303012a16145864095897613e41e98b090f1e067453640938192011c5d8859d01f212ec23488b30b5e2f0c1e98b95004a2b641958093179e22d42f18bbd0b1604d2049c5850c85011e439804701e1022e11082230199011e267804680f336b40604047808e24b40a3808b04da04941a68149018201e427382af0562024c6e7811b1245024e1a683ed08c6041c33580a10c5e156c093408b808e24b40a381490182139c29b88170556146c092855d00de1894070809d124502260d680be80f30394303407395fe055c57b406f84e2097c26c404785220a7c29b85d70cde037c111804702163764384806f035a181a037c85d029d019e2b1855f07420b7202bc3fb088a0512029c2911bb221cc1f28bcf175e160402d81b9174501364488092804b03bc012804d1bc2013402984ad0952175402b812708e609e46a2405780a612b42ea84a708c60134077802502f20894494862080a71114357804d00e6186c00286cb00f20b5c0be817900a6116424280570e96205c10581df1bb2025c07e82bd042a09e437a836317862f3c037872f0da2019c062406f8d8e027c4688b9280cf2f0c04c8bb517722e5c541806f0615014e03c82d7009a014c04480670d5e1b2c236803b087a0754060819f057901e6026805301121abc03986cb090e0fc4236806308e60682029c0670d5e03bc0128dc700a605f424380ed06ad019e02680ef004a022c1458052809b1b2c077802500ce01346e3805302f201e404a848709960cfc2364095804a03bc026805300ce371c0bc8079090e05f43f786af06ad0136357809500ce06f424383a30fde0d5c332804d10fd03c60028104812b019c36582d7038205e403c804d012a134426586af08d9019e02680f100ce0c9c0e1887f024503b601280ef01da0fb401d80c700ad03b61a78053074e0aaa062cba904ee2eba04bc1c1009a1b2c07780250baa1e1c07f80ed0012134426a80c503b2025a0e1c32707460b5a0e0c0ef004a014c0d882d6837b018c03c41bb87aa160c09a41af86d206ba0dcc15d1651010e0218388801b010c00641b78086136a02cc04300b106d602183bc835f010c23f41ad8086124a0d4c0430d1d069602181fc8347010c2f7419d80861c3a0c8c04308e1063e02187a0831b010c10241858086247a0c1c0430db505fe021848a82e7010c1da416980861f0a0b3c0430339059602182b482c3010c0dd415f8086171a0aec0430ca9056e021873282b3010c261415780860cca0aac0430da5054e0218d4082a3010c3d1414580861d5a0a0c0430ed502160218084827f010c30e413d80860b1a09ac0430d6504c6021868a825f010c3ca412d808612fa090c0430eb504760218d348213010c2a7409f80860c22043c043061d0206021816480ef010c0de404d809a20a203ac0430bb901ce0268d4480df04845df404d877601cc043800100de01d4084804c80df01cc03b808700da01bc040811d12610206036808080ef021c0008d5100ee098c026c063009901ce0368295000a2ca41498191175604b404c809e80df0a4c000829504c601bc03984b5031a1fac1be412d97760da45e1412b8d0e21c431e412186522f1a08ec00104ba097c03a409f852e0a4c14a819711921f42036c4e9055d01a627e814d09da01b410b40338e1200cc01f8b888067047453f8043013e1c2401985a10cb201a409083fb07122e02090c12103de037a090c0b901fe037a04fc7090b42053427b844b013d04760a5878f0cca068a086c04309c5027e09a815109da1e9c036c1ad0a4501a65b384fd00da01a404f810d0b42016c08e4103829a0482036c043021a2d9c04f85a10526016c27e806d11ba133c1198d351a72045c2a381210256049c081816b03de0c440c08165167104ae478811f0ac9048609082fc822f13f408b835f095e1324269410d81ca2d9a083c10701c1027e02185a10a6e0a4c282810d046613f402d806d02560bf418881250302098c04f8db502d6221c1b8409f8172106404f88dd09fa04b41a3835f09a20d4428a412d8172027c20c82c3068e0d7a095c29309fa36bc49685a10a6e0a4c282810d046607bc092c1490a6e135c26285b882430e3c12e819302ee048a086c4fd029a13b410b81fb04ba0432036c57d1b5e01b206fcdad098a037a08ec0170b3d04660218df0822f20941404113829215bc09041118086128a072c5bd05c2184c0a482df01ca0d4407f81ef0076106405c410d832615d4290403390e6016c086811116a6045c0a580330f322da2019c04300b6043408c8b6b02222d4c08b814b01f22d7c2ce857f09c6044c5b28665159a00cc597411980b604340888b53022e052c2554117821a044402d81170232112c5b5411980b604342c58b40822f010c088810d00b629ec07c8b5f052e044c5b284f9053e2d8c5b582d9085a1c3c19583d3159a002c33287c516d1044e021805b01f2))) (q (q (ReplayFast.packedGroup 6 0x341098a86802b005402d8047806a314200ac035000a2eac0008015089619da00ac0250092043432284eb002a2f840238aa115f60b44240808518bd01265f08015008e01d45504047855e052c273866515f6190c1288c5e802b310402380490029011e00a84cf0115005600a88bb178600d4029404188ce304a004c1890316002201fc4fb00c900d614b8dd9000a00d4594809300ae0254023803f000a00d45e78585052e3764594809300ae025402c800300d6010409583fb0351016601a8005052e3764594809300ae02545db81af150900d604a805b01260a5c6ec8049099e022c02c810d0e42007401a40598092133c045844b012a00fc01280930b0a162c2c387cf0c222c8402c8cb8803b133c06f801d01fe07bc3724095807e0094049805b012a027422580490116145c0908d551982334c5858ab1122e324a01ac09f004a0124045835b00b6050c14b8dd9032e14f404d84e70786115435d803b006a051c09181b303620eaa04dc29709e224b40a380a1024e076c26b807b01fe248c33c80b901360f2407040a1852e3764012811f0faa1ee40d380a3015204e405583c701c1027e024808b08960a5c6ec803f004a016c2ce88b308d2114c1e186bb047200ec2728035028e151204ec00500b62eea04ac00500b6090a049c02d0b81012626782af0296139c02f8048811f119c545408b80b60a5c43d83e71b9e0e7c18082ef014a16ea043c005174102160888d3d0d020a6c233836306460aec499813480fb080411a407b83d207bc004403586b6023c0a1803480f30094079407184e601c2039c84f02e901be3cd807c80cf09cc037404b9032012a032c07b01b5015e0028bc28093016c35c404787ce05742be83cd00ae0f3a022cd3d0ece06aa01cc69d022100a60398afc804f0774328401b810234e408e40018036026400084cf0015006e0028001008e14dc00d802901f21674013880b09f200945e18bad179e2e845c88ad50afe190a014cc6b00370004267800500720a543b087b5062a000a005c00517550006002800b00360ac40008baa8037002c023801b01f20014014803917421af45d3401b8016006c002802981262e8a00dc00500162eac04c800b000a00e43da83230ec20d8c05a873f1789002e00587610f6a0cf401480651b5a22b406088490c75002e00d8d9302ee01e4005401b808a016c00d404581ae019c042810b010e1c84086401b811601240bd80670216019446e84fd1b5a0024281804502d60094023818104ba062c17e80330276047469c8081150e2f545738bd900362f72045c06500f102160338065010a022a043c065010e022e03c8048810f019c0948025010e01940bd804700fe036400e83fb017203fc26b81930265021e0238001010d021601280470a6e0a5c02d859d116611a425d83e30196101c06b8dd9019e156c2ab8143011e1c1a024c0670a6e012404580850f1e019c08580950562026403f8033022234f404b8ab3157604543674097822234f43f38ce6812b022c023885e8117019c29b80490216022c64040498092049a045c067010a04846aa80470f1e009407d808b024235540888d3d012a30f40c88c5a812b0ac41c687250f523112045cc3b18b2319c1958140810b1e3c03380250252011c29b8001010a15841198087989a314c5788c55186e31241c6857f012d02160948001008e0c8c0148c4d18a6315461b838d0afe0462033c065004a011c29b829f0b32025414a806680ff037c0738dd880cf05ec329822100cd01960bb80dc8093167425d8469009100e6012808517860274594803901ea00041b480470116203419581610e7e1cac6c38065013201fc5e28a8301fe10fc05e4039978602745948085010e000404580990071022e00088b3086e0fec5e78585035100e61b48047176a0cac0b0873f0e522f146b7843f0072022c432408797860274594800106d21114043872b1a7a11a40238099176a0aec3f383fb0c7a2a0a01cc03d007205ac03f865f150502760428bc30132011c04e8447176902761958bc9097610dc1e98bcf0b0a04d2042cbc30002183c04c8add126e111c2ce858503462ca2000c001008a20ea034c3d5033901160228029838a13f445c8293008e20a4042814d09da040c0fd8029108e1e3429082e706b21564071811300d1021602388dd0526000c0168029022d011614984fd1b5e15f40e288dd1172011c3da80250006037c01482750446133c4968033011e04ec04e816b023e011405080b1013e021469c80b3031a06040408a9081672adc0db8a728163016c0ca805b0132338c58a832b00fe1fd40df87f88143016c26780a1013e05ba050c05b0165027e16c88db0219011602d84cf1272011402d857b00b606340a981811a7202043d6409d899e08cc6da40018126000429b80df04e209d4111800b013a049c1b380950162027c2ce84bb00930284024409f81be088c00583671b5a09d41388095024e0724023809f005a034204fcc8d198632fc6628cbd0be605fa04ec0df0002027c04e80b188d202c204ec2230a6e027431940b188d61eda04fc0df09ce027404f846b1981027e111862f04c2099409c409d8ab61ed4660400b9b5a037c29b8595001619340ef83ef099e170c31686690c150006000817701be36b406c80ff0162117430340978656046204ac4fb03d6) (ReplayFast.packedGroup 6 0x1a940d6808919d233946758a2b1622010c42b81a50c62057c4a7849d07fa0cc419b82190ce9002e49780128007003400f810b098a13ec06e81f88003003c005800301ae001c00180df04e2133c00e8d9302d601fc00084fb0cda005c05b82fb0302011c1fd8051010100060068007000600746c9816b01be07bc267800101fe0dfc05c83fb00460c440c0801a8047011c09f88050045007600180010006037c267801f03de09d4138807f111a04740888d391a7a009c00e8046804f001c27e83110a86045c2a381810cae23f40404023801a341200fc00d021601c424a4003803e02644468007099e000c27d866d002e07d40c080370722008c62e87c1004a2bca011c00d000e133c1c8804700460094015802f0e2601bc3cb80ac8047001c6c981df02d6020437186e70dc234f4322882d0d9e0a841948697009a2be2001c025000e008c0c084cf003e009c001811d1a7202040b58d93005e2a6462d806918c100be0908d55005613f40db8af915ee23b4535402b801a011c1c884810105008e267801f004a009c00c803102420e446aa818300be0f4c16a802315f9007e012800d099e00fc001801f008e13f400b8027111a0dbc0db8b16803f00fc0c084cf005634bc6c9801f02921d72015c00703b6049c11d816b0276020437386450055007e0068181001200bc0908d55003e0b444468039054100fe00684cf0cda006401381211aaa00c4023801f05a201dc44682a106c60e1401cc097104500c600c84fd071e0c44018814700f6076c0538101014500c606380af09a500ae015801f801a2af43c28aba8033052c06180188007052c036801f0005009e006857d02160dfc3cc8d9303be20cc21388a70c16009a017c00d000e00bc018809102c601ba017c00d0a3e31a2007cc41001a217a005c00b010e0034002880d0017003c0178039001600fc0178005008a0f4c1ea8bcf004a0b52022c00d00ae001402a842f026900fe00680050002015201cc00d000a003c02a8001005e00140128079007206ec09a8bcf07a60b5201cc005004a16440248ad4805f0034017400f801e223402b400f801a003c017c0051791003e012802f0656001432e40078096016402e8047007e0014031800715020b443cc81df027600e41e980a70176043c00782890d36213438c849f173d00e6002800700b201842c8805d008e00fc540804b05a2060a003c0630cfa0034267805d008e001c02c804b007215f4039805309f607d4022818e8073001c025818307a60194003806303be029c05d8039001d019601f8a90800f00fc02e80470096133c0034063801a001401f805d008e016402580d300ca018c02f4065801a03a2031c00705a2133c540405f87aa060a01fc00d00b2017c2c8806101a600fc0394061800a2e4202fc00500be052c109805d008e016402584ab00c2100404c813f17b901863f8805880bb22342d4805d00b2012c04c8bd903222b9a02fc8cb00b1017600280590b222e44006804b0532005c0394059801a3062025c00d18321e4c02585f7001a016402385010026017402f81b506e1004e009804080bf02644468bd880bb00340694059800a232c04c805880b716f416f805d09fa18fc18840598c26052409d85bd0592140402c84b917c6055c5f281f50cda110c147841d0bd216643ec405989fa005402040358c2605240a384fd0e0201f433c8540804316f416f82e10042105c01a404b809607fa029c59117b9012e26780051195002e2c8800a80930cac1dc8190808f214c0068cca802716d41ff8013075211041a7830080830fdc02582d4807b17dc2de82df07020a3a01ac3ed0f96205a00ac0630c2612cc26b835300ce106439c400d80b6011c0068015006a111c5a5815d0dbd0036006803c802b003400a803d806a310200ac01507ca00f4002844b179d00f600a85850896002a00ac00d002a32d42c58c40802b15f402f400d8d96003401a8afa801b00d400a800d02e2016419a85ad008204a4024858500a60a940a887130d4a34e43b488c5007a072c3b78355033208c4123821f0dfa1bbc38a8187072a018439f866280a716140b883350b4e0f5c4a383550ee61dd4353868d007a1dbc11382470dfe03da024c00d02e20cd402c85ad10ce05640c2813d0d521a341eb8641007a072c07b824700a61afa020c0350015003602c85a100921114020800d08ce015a020c33502621f7c48d83b0801b012419a8041028200340328213011d0126024833507a60a9403580590c8a056c0b4803517c901ae02c833507a60a94322815b0cc2304407c82851869016602c806b07d201d2020c04108ce163c5ec407580b2012601a84bb009101ae01a8be2808311a4020406588ce302a02cc33502e201640328791007a0b2c16786a50d4e1b9c3b981cb0ede0d54084822908f6066c06a877b0aaa191c30c811c80cb016419a83ad00ca0d543b987750c8a1a34150876f059a089c035406581d608c40b88335010a2314032807502c9021611883350d4a1c4c042406584620cd40328085854201d6166806b88fa0232032c23108fa0cd43898d3900ca1dba02cc171066a0a940a887130d4a34e43b488c5007a072c3b783550462120c123805900cb18640a0854904d61e0a02cc2310b4a1e94029c6f9006a087a00ac01518f5012619a80051722112c153814117ba)) (q (ReplayFast.packedGroup 4 0x31ac57d8c7b02aa072c3af8c828007003400780470012133c6d6800b01be00cc0018275035a004427d8c5f121231ac64182c902a90046003812d0d1a04343908047006606b4267800b055e04e40c0808102d600444848c5b099a069454c4011808e0b241d282b706e60d0c266400f800e00246d684cf0972002c27e88dd05fa0c442de80150026005c09d8181059204340968029001e1a7c34681cb085600cc5a44009800e36b40058011008e13f41888181002604b4346808102d6049c0ed84d9001216f416f82e1006a223400d838107da00ec33f84a506d5006e0038dad0022011c00583110302004c096868d010205ac09381db09fa136405c80110832011a00bc00b0042016c20b803c8027002c18884fd099e007c2fb879e80230034442800d052200446ec86c4802306b43f48099005a0034673400b8bee002c008800b0c26051c03d81ef006a076c06f88e7014602a405780ab08720382008c4fd0029003e54e8aa302ae2a92005c00d0016011c0f081f5099e004c0078b89168a2d3c0b98b46801f003408581ad111a00346308c5b18b205cc631400b808e002c267800d0132078401281f503de223408580df0032047469c8011035a003c6714011800e003404c8b77086a2df45b6894f00222dfa007c00d000e042c04c811d1a72) (ReplayFast.packedGroup 2 0x1a0004002810500060ffc1fb8d9303be010402780a8800717dc0048291000e20a40014007801a34e432d811c8007000c00780470012133c005801105920aac1918b4b000e31cc1698019153d001e006865b021a1a9c57d80070396215c0c081e5154100460068007008e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24685 : (runProg 6 (evenMask 217) (s24685,get4 s24685 0) p24685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [15] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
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
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h66 h67 h74 h75 h77 h82 h85 h89 h114 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s24685 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z4900,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1440 96),(R Z6532 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2203,(R (R (R Z7656 u55 55) u85 85) u119 119),Z2203,Z2203⟩,Z3078⟩,⟨⟨Z357,Z5508,Z357,Z357⟩,⟨(R u96 Z1651 96),(R Z6806 u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z7727 u55 55) u89 89) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u77 (R u75 Z763 75) 77),Z5758,(R u77 (R u75 Z763 75) 77),(R u77 (R u75 Z763 75) 77)⟩,⟨Z1869,(R Z6991 u89 89),Z1869,Z1869⟩,⟨Z2628,Z7817,Z2628,Z2628⟩,Z3613⟩,⟨⟨Z1148,Z5994,Z1148,Z1148⟩,⟨(R Z2027 u119 119),(R (R Z7159 u55 55) u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R u49 Z2898 49),Z3830⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5189,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u77 Z1502 77),(R (R Z6586 u55 55) u119 119),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2243 48),(R Z7673 u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3121⟩,⟨⟨(R u74 Z504 74),Z5624,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z6835 u55 55) u89 89) u119 119),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2409 48),Z7747,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3359⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5788,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1923,Z7034,Z1923,Z1923⟩,⟨(R Z2676 u114 114),(R (R Z7845 u55 55) u119 119),(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3649⟩,⟨⟨(R u32 Z1218 32),Z6076,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2070 112),(R Z7578 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z2946,Z3869⟩⟩,⟨⟨⟨Z276,Z5363,Z276,Z276⟩,⟨(R u96 Z1560 96),(R (R Z6638 u55 55) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2286 112),(R (R (R Z7693 u55 55) u89 89) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3176⟩,⟨⟨(R Z591 u10 10),Z5701,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R Z1813 u67 67),Z6866,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u48 Z2465 48),(R (R Z7772 u55 55) u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3452⟩,⟨⟨Z999,Z5836,Z999,Z999⟩,⟨Z1955,(R Z7119 u89 89),Z1955,Z1955⟩,Z2736,Z3710⟩,⟨⟨(R u9 Z1266 9),Z6160,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R Z2104 u33 33),Z7606,(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R Z2993 u114 114),Z4152⟩⟩,⟨⟨⟨Z310,Z5410,Z310,Z310⟩,⟨(R u96 Z1605 96),(R (R Z6692 u55 55) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2335,(R Z7709 u89 89),Z2335,Z2335⟩,Z3224⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5731,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨Z1846,(R (R Z6967 u55 55) u119 119),Z1846,Z1846⟩,⟨(R u49 Z2499 49),Z7795,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3517⟩,⟨⟨Z1044,Z5867,Z1044,Z1044⟩,⟨Z1976,Z7138,Z1976,Z1976⟩,(R Z2783 u114 114),Z3771⟩,⟨⟨Z1360,(R Z6472 u85 85),Z1360,Z1360⟩,⟨Z2167,(R (R (R (R Z7639 u55 55) u85 85) u89 89) u119 119),Z2167,Z2167⟩,Z3035,Z4720⟩⟩⟩,⟨⟨⟨⟨Z159,Z5028,Z159,Z159⟩,⟨(R u96 Z1450 96),Z6544,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2224 75),(R Z7660 u85 85),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3101⟩,⟨⟨Z382,Z5547,Z382,Z382⟩,⟨(R u96 Z1655 96),(R Z6820 u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2377 112),(R Z7731 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3322⟩,⟨⟨(R u75 Z767 75),Z5765,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R Z1892 u33 33),Z7003,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2648,Z7821,Z2648,Z2648⟩,Z3617⟩,⟨⟨Z1180,Z6006,Z1180,Z1180⟩,⟨(R u48 Z2035 48),(R (R Z7167 u55 55) u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u49 Z2907 49),Z3847⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z5269,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u32 Z1523 32),Z6600,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2254 48),(R (R (R Z7678 u55 55) u85 85) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3147⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5651,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R Z1759 u114 114),Z6840,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2429 112),Z7751,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3380⟩,⟨⟨Z936,Z5808,Z936,Z936⟩,⟨Z1930,(R (R Z7103 u55 55) u119 119),Z1930,Z1930⟩,Z2681,Z3661⟩,⟨⟨(R u96 Z1232 96),(R (R Z6086 u55 55) u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),(R Z7583 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2958,Z3875⟩⟩,⟨⟨⟨Z287,Z5371,Z287,Z287⟩,⟨(R u32 Z1576 32),Z6648,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2306,(R Z7697 u89 89),Z2306,Z2306⟩,Z3182⟩,⟨⟨(R u77 Z646 77),Z5712,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨Z1818,Z6882,Z1818,Z1818⟩,⟨(R u112 Z2473 112),Z7777,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3458⟩,⟨⟨(R u82 Z1017 82),Z5850,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1959,(R Z7123 u89 89),Z1959,Z1959⟩,Z2754,Z3738⟩,⟨⟨Z1307,(R Z6404 u85 85),Z1307,Z1307⟩,⟨Z2121,(R (R Z7614 u55 55) u119 119),Z2121,Z2121⟩,(R Z2998 u114 114),Z4184⟩⟩,⟨⟨⟨Z328,Z5417,Z328,Z328⟩,⟨(R u32 Z1628 32),Z6708,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u77 Z2340 77),(R Z7713 u89 89),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3250⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5741,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨Z1852,(R Z6973 u85 85),Z1852,Z1852⟩,⟨(R u113 Z2513 113),Z7800,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3525⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5871,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1990,Z7142,Z1990,Z1990⟩,Z2852,Z3794⟩,⟨⟨(R u75 Z1394 75),(R Z6484 u85 85),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u74 Z2172 74),(R Z7643 u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3048,Z4767⟩⟩⟩,⟨⟨⟨⟨(R Z167 u2 2),Z5056,(R Z167 u2 2),(R Z167 u2 2)⟩,⟨(R u96 Z1457 96),(R (R Z6554 u55 55) u119 119),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2229,(R Z7665 u85 85),Z2229,Z2229⟩,Z3106⟩,⟨⟨Z401,Z5563,Z401,Z401⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6825 u55 55) u85 85) u119 119),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2389 112),Z7735,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3333⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5777,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1899,Z7009,Z1899,Z1899⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7827 u55 55) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3633⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z6020,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u48 Z2044 48),(R (R Z7567 u85 85) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u49 Z2913 49),Z3855⟩⟩,⟨⟨⟨Z261,Z5309,Z261,Z261⟩,⟨(R u32 Z1535 32),Z6612,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2269 112),(R Z7685 u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3155⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5661,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1765,(R (R Z6852 u55 55) u119 119),Z1765,Z1765⟩,⟨(R u112 Z2433 112),Z7760,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3394⟩,⟨⟨Z967,Z5814,Z967,Z967⟩,⟨Z1940,(R Z7110 u85 85),Z1940,Z1940⟩,(R u49 Z2698 49),Z3668⟩,⟨⟨(R u96 Z1241 96),(R Z6124 u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2086,Z7588,Z2086,Z2086⟩,(R Z2967 u50 50),Z3881⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5376,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1581 32),Z6664,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2326,(R (R (R Z7701 u55 55) u89 89) u119 119),Z2326,Z2326⟩,Z3191⟩,⟨⟨(R u77 Z653 77),Z5716,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨Z1822,(R (R Z6897 u55 55) u119 119),Z1822,Z1822⟩,⟨(R u112 Z2478 112),Z7781,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3500⟩,⟨⟨Z1024,Z5857,Z1024,Z1024⟩,⟨Z1967,(R Z7127 u89 89),Z1967,Z1967⟩,(R Z2759 u50 50),Z3760⟩,⟨⟨(R Z1330 u10 10),(R (R Z6436 u55 55) u119 119),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2135 u73 73),(R (R Z7629 u55 55) u119 119),(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3009,Z4392⟩⟩,⟨⟨⟨Z341,Z5464,Z341,Z341⟩,⟨(R u96 Z1643 96),(R (R Z6727 u55 55) u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2349 48),(R Z7717 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R Z3262 u119 119)⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z5745,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨Z1858,(R Z6983 u89 89),Z1858,Z1858⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),Z7807,(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,Z3559⟩,⟨⟨Z1105,Z5926,Z1105,Z1105⟩,⟨Z2004,(R (R Z7148 u55 55) u119 119),Z2004,Z2004⟩,Z2866,Z3813⟩,⟨⟨Z1404,(R Z6508 u89 89),Z1404,Z1404⟩,⟨Z2179,(R Z7647 u85 85),Z2179,Z2179⟩,Z3052,Z4816⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5179,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1477,Z6572,Z1477,Z1477⟩,⟨(R u75 Z2233 75),(R (R (R Z7669 u55 55) u85 85) u119 119),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3112⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5586,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1712,(R Z6831 u89 89),Z1712,Z1712⟩,⟨(R u48 Z2404 48),Z7740,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3341⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5782,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1906,Z7019,Z1906,Z1906⟩,⟨Z2672,Z7831,Z2672,Z2672⟩,Z3642⟩,⟨⟨(R u32 Z1209 32),Z6064,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2061 112),(R Z7572 u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u113 Z2930 113),Z3862⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5332,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1549 96),Z6628,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2279 112),(R Z7689 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3163⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5679,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6862,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2457 48),Z7766,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3436⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5831,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1950,(R (R (R Z7114 u55 55) u85 85) u119 119),Z1950,Z1950⟩,(R u113 Z2713 113),Z3684⟩,⟨⟨(R u96 Z1247 96),Z6146,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u9 Z2093 9),Z7598,(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z2978,Z3886⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5394,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1601 96),Z6680,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u77 Z2331 77),(R Z7705 u89 89),(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3208⟩,⟨⟨(R u77 Z660 77),Z5723,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1834,Z6962,Z1834,Z1834⟩,⟨(R u112 Z2483 112),Z7790,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3510⟩,⟨⟨(R u82 Z1029 82),Z5863,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1972,(R (R Z7133 u55 55) u119 119),Z1972,Z1972⟩,Z2776,Z3764⟩,⟨⟨(R u74 Z1349 74),(R Z6456 u85 85),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2158 u10 10),(R (R Z7635 u85 85) u89 89),(R Z2158 u10 10),(R Z2158 u10 10)⟩,(R Z3025 u51 51),Z4620⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5479,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1647 96),Z6738,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2359 48),(R Z7722 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z5750,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨Z1865,(R Z6987 u89 89),Z1865,Z1865⟩,⟨(R u113 Z2615 113),(R (R Z7813 u55 55) u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3589⟩,⟨⟨(R u82 Z1138 82),Z5942,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2018,(R (R Z7154 u55 55) u119 119),Z2018,Z2018⟩,(R Z2890 u119 119),Z3826⟩,⟨⟨(R u32 Z1420 32),(R (R (R Z6518 u55 55) u89 89) u119 119),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2183,(R Z7652 u85 85),Z2183,Z2183⟩,Z3066,Z4850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z4902,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u96 Z1444 96),Z6534,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2212 u11 11),(R Z7657 u85 85),(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3080⟩,⟨⟨Z360,Z5531,Z360,Z360⟩,⟨(R u96 Z1652 96),Z6811,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z7728 u55 55) u89 89) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u77 Z764 77),Z5759,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1870,Z6992,Z1870,Z1870⟩,⟨Z2645,Z7818,Z2645,Z2645⟩,Z3614⟩,⟨⟨Z1149,Z5996,Z1149,Z1149⟩,⟨(R Z2028 u119 119),Z7161,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u49 Z2901 49),Z3831⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5191,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u77 Z1508 77),(R (R Z6588 u55 55) u119 119),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2247 48),(R (R (R Z7674 u55 55) u85 85) u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3130⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5630,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6836 u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2410 48),Z7748,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3372⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5801,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1924,(R Z7095 u85 85),Z1924,Z1924⟩,⟨(R Z2677 u114 114),(R (R Z7849 u55 55) u119 119),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3656⟩,⟨⟨(R u32 Z1219 32),Z6080,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),(R Z7579 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2947,Z3870⟩⟩,⟨⟨⟨Z277,Z5368,Z277,Z277⟩,⟨Z1572,(R (R Z6639 u55 55) u119 119),Z1572,Z1572⟩,⟨(R u112 Z2287 112),(R Z7694 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3179⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z5704,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R Z1814 u67 67),Z6867,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u48 Z2469 48),Z7773,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3454⟩,⟨⟨Z1014,Z5837,Z1014,Z1014⟩,⟨Z1956,(R Z7120 u89 89),Z1956,Z1956⟩,Z2748,Z3715⟩,⟨⟨(R u9 Z1270 9),Z6162,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z2110,(R (R Z7608 u55 55) u119 119),Z2110,Z2110⟩,(R Z2994 u114 114),Z4164⟩⟩,⟨⟨⟨Z320,Z5411,Z320,Z320⟩,⟨(R u96 Z1606 96),(R (R Z6696 u55 55) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u77 Z2337 77),(R Z7710 u89 89),(R u77 Z2337 77),(R u77 Z2337 77)⟩,(R Z3232 u55 55)⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5734,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨Z1847,Z6968,Z1847,Z1847⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7797,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3519⟩,⟨⟨(R Z1064 u17 17),Z5868,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1977,Z7139,Z1977,Z1977⟩,(R Z2785 u114 114),Z3773⟩,⟨⟨Z1362,(R Z6476 u85 85),Z1362,Z1362⟩,⟨(R u74 Z2169 74),(R (R Z7640 u85 85) u89 89),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3042,Z4724⟩⟩⟩,⟨⟨⟨⟨Z160,Z5047,Z160,Z160⟩,⟨(R u96 Z1451 96),Z6546,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2225 75),(R Z7661 u85 85),(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3103⟩,⟨⟨Z383,Z5548,Z383,Z383⟩,⟨(R u96 Z1656 96),(R Z6821 u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2385 112),(R Z7732 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3326⟩,⟨⟨(R u75 Z768 75),Z5774,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7005 u55 55) u119 119),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7822,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3619⟩,⟨⟨Z1191,Z6008,Z1191,Z1191⟩,⟨(R u48 Z2038 48),(R (R Z7168 u55 55) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u49 Z2908 49),Z3850⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5303,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1532 32),Z6601,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2255 48),(R (R (R Z7682 u55 55) u85 85) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3152⟩,⟨⟨(R u75 Z544 75),Z5652,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R (R Z1761 u66 66) u114 114),Z6841,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2430 112),Z7752,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3384⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5809,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1931,(R (R Z7107 u85 85) u89 89),Z1931,Z1931⟩,(R u49 Z2686 49),Z3663⟩,⟨⟨(R u96 Z1235 96),(R (R Z6088 u55 55) u119 119),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2079,(R (R (R Z7584 u55 55) u89 89) u119 119),Z2079,Z2079⟩,Z2959,Z3876⟩⟩,⟨⟨⟨Z288,Z5372,Z288,Z288⟩,⟨(R u32 Z1577 32),Z6652,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2307,(R Z7698 u89 89),Z2307,Z2307⟩,Z3184⟩,⟨⟨(R u77 Z647 77),Z5713,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1819,(R Z6890 u89 89),Z1819,Z1819⟩,⟨(R u112 Z2474 112),(R (R Z7778 u55 55) u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3460⟩,⟨⟨(R u82 Z1018 82),Z5852,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1960,(R (R (R Z7124 u55 55) u89 89) u119 119),Z1960,Z1960⟩,(R Z2755 u50 50),Z3756⟩,⟨⟨Z1311,Z6412,Z1311,Z1311⟩,⟨(R Z2131 u73 73),Z7617,(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z2999,Z4308⟩⟩,⟨⟨⟨Z329,Z5422,Z329,Z329⟩,⟨(R u32 Z1634 32),(R Z6720 u89 89),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u77 Z2341 77),(R (R (R Z7714 u55 55) u89 89) u119 119),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3253⟩,⟨⟨(R Z695 u13 13),Z5742,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1854,(R Z6975 u85 85),Z1854,Z1854⟩,⟨(R u113 Z2515 113),Z7801,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3528⟩,⟨⟨Z1095,Z5872,Z1095,Z1095⟩,⟨Z1995,Z7143,Z1995,Z1995⟩,Z2853,Z3799⟩,⟨⟨Z1395,(R Z6488 u85 85),Z1395,Z1395⟩,⟨Z2176,(R Z7644 u85 85),Z2176,Z2176⟩,Z3049,Z4774⟩⟩⟩,⟨⟨⟨⟨Z185,Z5101,Z185,Z185⟩,⟨(R u96 Z1458 96),(R (R Z6556 u55 55) u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2230 75),(R Z7666 u85 85),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3108⟩,⟨⟨Z403,Z5564,Z403,Z403⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6828 u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2401,(R (R Z7737 u55 55) u119 119),Z2401,Z2401⟩,Z3335⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5778,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1900,(R (R Z7012 u55 55) u119 119),Z1900,Z1900⟩,⟨Z2663,(R (R Z7828 u55 55) u119 119),Z2663,Z2663⟩,Z3635⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z6024,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2047 48),(R Z7568 u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u113 Z2921 113),Z3859⟩⟩,⟨⟨⟨Z262,Z5311,Z262,Z262⟩,⟨(R u96 Z1546 96),(R (R Z6616 u55 55) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2273 112),(R Z7686 u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3156⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5662,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1770,Z6856,Z1770,Z1770⟩,⟨(R u112 Z2435 112),(R (R Z7763 u55 55) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3395⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5815,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1941,(R Z7111 u85 85),Z1941,Z1941⟩,(R u49 Z2699 49),Z3670⟩,⟨⟨(R u96 Z1242 96),Z6130,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u9 Z2087 9),Z7589,(R u9 Z2087 9),(R u9 Z2087 9)⟩,(R Z2968 u50 50),Z3882⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5381,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1582 32),Z6668,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2327,(R Z7702 u89 89),Z2327,Z2327⟩,Z3193⟩,⟨⟨(R u77 Z654 77),Z5720,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1828,(R Z6959 u85 85),Z1828,Z1828⟩,⟨(R u112 Z2479 112),(R (R Z7783 u55 55) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3503⟩,⟨⟨Z1025,Z5859,Z1025,Z1025⟩,⟨Z1968,Z7128,Z1968,Z1968⟩,Z2769,Z3761⟩,⟨⟨(R (R Z1333 u10 10) u18 18),Z6440,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨Z2136,Z7632,Z2136,Z2136⟩,(R Z3020 u51 51),Z4512⟩⟩,⟨⟨⟨Z346,Z5473,Z346,Z346⟩,⟨(R u96 Z1644 96),Z6728,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2350 48),(R Z7718 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3264⟩,⟨⟨(R u77 Z707 77),Z5747,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1859,(R Z6984 u89 89),Z1859,Z1859⟩,⟨(R u113 Z2603 113),(R (R Z7808 u55 55) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3561⟩,⟨⟨(R Z1121 u18 18),Z5930,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z2007,Z7151,Z2007,Z2007⟩,Z2878,Z3816⟩,⟨⟨(R u75 Z1405 75),(R Z6512 u89 89),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u74 Z2180 74),(R (R (R Z7648 u55 55) u85 85) u119 119),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3054,Z4818⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5183,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1479,Z6578,Z1479,Z1479⟩,⟨(R u75 Z2234 75),(R Z7670 u85 85),(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3115⟩,⟨⟨(R u74 Z497 74),Z5597,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1723,(R Z6832 u89 89),Z1723,Z1723⟩,⟨(R u48 Z2405 48),Z7741,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3351⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5785,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1918,Z7021,Z1918,Z1918⟩,⟨Z2673,Z7832,Z2673,Z2673⟩,Z3644⟩,⟨⟨(R u32 Z1210 32),Z6068,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2064 112),(R Z7573 u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u113 Z2933 113),Z3863⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5336,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1556 96),Z6632,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2280 112),(R Z7690 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3166⟩,⟨⟨Z565,Z5692,Z565,Z565⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6863,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2460 48),Z7767,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3437⟩,⟨⟨Z989,Z5832,Z989,Z989⟩,⟨Z1951,(R Z7116 u85 85),Z1951,Z1951⟩,(R u113 Z2724 113),Z3703⟩,⟨⟨Z1255,Z6148,Z1255,Z1255⟩,⟨Z2095,(R (R Z7601 u55 55) u119 119),Z2095,Z2095⟩,Z2982,Z4028⟩⟩,⟨⟨⟨Z300,Z5395,Z300,Z300⟩,⟨(R u96 Z1602 96),Z6684,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2332,(R Z7706 u89 89),Z2332,Z2332⟩,Z3210⟩,⟨⟨(R u77 Z664 77),Z5724,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨Z1843,Z6963,Z1843,Z1843⟩,⟨(R u112 Z2484 112),(R (R Z7791 u55 55) u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3512⟩,⟨⟨(R u82 Z1030 82),Z5864,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1973,Z7135,Z1973,Z1973⟩,Z2780,Z3765⟩,⟨⟨(R u82 (R u74 Z1350 74) 82),(R Z6460 u85 85),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R Z2159 u10 10),(R (R Z7636 u85 85) u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3030,Z4644⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5480,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1648 96),Z6739,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z7723 u55 55) u89 89) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z749 u11 11),Z5751,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1866,(R (R (R Z6988 u55 55) u89 89) u119 119),Z1866,Z1866⟩,⟨(R u113 Z2616 113),(R (R Z7814 u55 55) u119 119),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3591⟩,⟨⟨(R u82 Z1139 82),Z5956,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R Z2024 u119 119),Z7155,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R Z2891 u119 119),Z3827⟩,⟨⟨(R u32 Z1426 32),(R (R (R Z6520 u55 55) u89 89) u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,(R Z7653 u85 85),Z2189,Z2189⟩,Z3074,Z4857⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4903,Z141,Z141⟩,⟨(R u96 Z1445 96),Z6536,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2214 u11 11),(R Z7658 u85 85),(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3081⟩,⟨⟨Z379,Z5540,Z379,Z379⟩,⟨(R u96 Z1653 96),(R (R Z6814 u55 55) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2375 112),(R (R (R Z7729 u55 55) u89 89) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3318⟩,⟨⟨(R u77 Z765 77),Z5760,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1871,(R (R Z6997 u55 55) u119 119),Z1871,Z1871⟩,⟨Z2646,(R (R Z7819 u55 55) u119 119),Z2646,Z2646⟩,Z3615⟩,⟨⟨Z1160,Z6000,Z1160,Z1160⟩,⟨(R Z2029 u119 119),(R (R Z7163 u55 55) u119 119),(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R u49 Z2902 49),Z3832⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z5192,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R (R Z1514 u85 85) u89 89),Z6592,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2248 48),(R Z7675 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3137⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5643,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6837 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2411 48),Z7749,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3375⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5803,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1927,Z7099,Z1927,Z1927⟩,⟨(R Z2678 u114 114),(R (R Z7851 u55 55) u119 119),(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z3658⟩,⟨⟨(R u32 Z1221 32),Z6084,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),(R Z7580 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2950,Z3873⟩⟩,⟨⟨⟨Z282,Z5369,Z282,Z282⟩,⟨(R u32 Z1573 32),(R (R Z6640 u55 55) u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2295,(R Z7695 u89 89),Z2295,Z2295⟩,Z3180⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5706,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R Z1815 u67 67),(R (R Z6878 u55 55) u119 119),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u48 Z2471 48),Z7774,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3455⟩,⟨⟨(R Z1015 u18 18),Z5848,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1957,(R Z7121 u89 89),Z1957,Z1957⟩,Z2749,Z3716⟩,⟨⟨(R u9 Z1273 9),Z6164,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨Z2112,Z7612,Z2112,Z2112⟩,(R Z2996 u114 114),Z4168⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5414,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1607 96),(R (R Z6700 u55 55) u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2338,(R Z7711 u89 89),Z2338,Z2338⟩,(R Z3235 u55 55)⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5738,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨Z1848,Z6970,Z1848,Z1848⟩,⟨(R u113 Z2511 113),Z7798,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3521⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5869,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1978,Z7140,Z1978,Z1978⟩,(R Z2786 u114 114),Z3774⟩,⟨⟨Z1364,(R (R (R Z6477 u55 55) u85 85) u119 119),Z1364,Z1364⟩,⟨Z2170,(R (R Z7641 u85 85) u89 89),Z2170,Z2170⟩,Z3046,Z4728⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5053,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1452 96),Z6548,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2227,(R Z7662 u85 85),Z2227,Z2227⟩,Z3104⟩,⟨⟨Z386,Z5558,Z386,Z386⟩,⟨(R u96 Z1657 96),(R Z6822 u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2386 112),Z7733,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3328⟩,⟨⟨(R u75 Z769 75),Z5775,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R (R Z1896 u5 5) u33 33),Z7006,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7823 u55 55) u119 119),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3620⟩,⟨⟨(R Z1195 u85 85),(R (R Z6013 u55 55) u119 119),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2039 48),Z7170,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u49 Z2910 49),Z3852⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z5307,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u32 Z1533 32),Z6604,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2259 48),(R (R (R Z7683 u55 55) u85 85) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3153⟩,⟨⟨(R u75 Z545 75),Z5653,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z6844 u55 55) u119 119),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2431 112),Z7753,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3385⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5811,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1932,(R Z7108 u85 85),Z1932,Z1932⟩,(R u49 Z2687 49),Z3665⟩,⟨⟨(R u96 Z1236 96),Z6092,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2083,(R Z7586 u89 89),Z2083,Z2083⟩,Z2962,Z3878⟩⟩,⟨⟨⟨Z289,Z5373,Z289,Z289⟩,⟨(R u32 Z1578 32),Z6656,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2312,(R Z7699 u89 89),Z2312,Z2312⟩,Z3189⟩,⟨⟨(R u77 Z648 77),Z5714,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1820,Z6892,Z1820,Z1820⟩,⟨(R u112 Z2475 112),Z7779,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3462⟩,⟨⟨(R u82 Z1019 82),Z5855,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1962,(R Z7125 u89 89),Z1962,Z1962⟩,(R Z2756 u50 50),Z3758⟩,⟨⟨Z1314,Z6424,Z1314,Z1314⟩,⟨(R Z2133 u73 73),(R (R Z7619 u55 55) u119 119),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3005,Z4348⟩⟩,⟨⟨⟨Z330,Z5453,Z330,Z330⟩,⟨(R u32 Z1636 32),Z6722,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2342,(R Z7715 u89 89),Z2342,Z2342⟩,Z3260⟩,⟨⟨(R Z697 u10 10),Z5743,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1856,(R (R (R Z6978 u55 55) u85 85) u119 119),Z1856,Z1856⟩,⟨(R u113 Z2516 113),Z7802,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3531⟩,⟨⟨Z1099,Z5914,Z1099,Z1099⟩,⟨(R Z2001 u55 55),Z7145,(R Z2001 u55 55),(R Z2001 u55 55)⟩,(R Z2864 u55 55),Z3800⟩,⟨⟨(R u75 Z1396 75),(R Z6496 u89 89),(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u74 Z2177 74),(R Z7645 u85 85),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3050,Z4804⟩⟩⟩,⟨⟨⟨⟨Z186,Z5137,Z186,Z186⟩,⟨Z1466,Z6560,Z1466,Z1466⟩,⟨(R u75 Z2231 75),(R Z7667 u85 85),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3109⟩,⟨⟨Z404,Z5565,Z404,Z404⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6829 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2402 48),Z7738,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3337⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5780,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1901,Z7016,Z1901,Z1901⟩,⟨Z2664,(R (R Z7829 u55 55) u119 119),Z2664,Z2664⟩,Z3639⟩,⟨⟨(R Z1199 u119 119),(R Z6056 u85 85),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2050 48),(R Z7569 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u113 Z2924 113),Z3860⟩⟩,⟨⟨⟨Z263,Z5312,Z263,Z263⟩,⟨(R u96 Z1547 96),Z6620,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2274 112),(R Z7687 u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3157⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5671,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6859 u55 55) u119 119),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2436 112),(R (R Z7764 u55 55) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3433⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5816,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1943,(R Z7112 u85 85),Z1943,Z1943⟩,(R u49 Z2700 49),Z3677⟩,⟨⟨(R u96 Z1244 96),Z6132,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2089,Z7590,Z2089,Z2089⟩,(R Z2970 u50 50),Z3884⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5389,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1599 96),Z6672,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u77 Z2328 77),(R Z7703 u89 89),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3202⟩,⟨⟨(R u77 Z658 77),Z5721,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨Z1830,(R Z6960 u89 89),Z1830,Z1830⟩,⟨(R u112 Z2481 112),(R (R Z7787 u55 55) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3505⟩,⟨⟨(R u82 Z1027 82),Z5861,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1969,Z7129,Z1969,Z1969⟩,Z2770,Z3762⟩,⟨⟨(R u82 (R u74 Z1347 74) 82),(R (R Z6450 u85 85) u89 89),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2144,(R (R Z7633 u85 85) u89 89),Z2144,Z2144⟩,(R Z3021 u51 51),Z4584⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5476,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1645 96),(R Z6736 u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2351 48),(R (R (R Z7719 u55 55) u89 89) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z724,Z5748,Z724,Z724⟩,⟨Z1860,(R Z6985 u89 89),Z1860,Z1860⟩,⟨(R u113 Z2604 113),Z7811,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3564⟩,⟨⟨(R u82 Z1133 82),Z5934,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2014,Z7152,Z2014,Z2014⟩,Z2879,Z3817⟩,⟨⟨(R u75 Z1406 75),(R Z6516 u89 89),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u74 Z2181 74),(R Z7650 u85 85),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3060,Z4829⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5187,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1484,Z6580,Z1484,Z1484⟩,⟨(R u75 Z2235 75),(R Z7671 u85 85),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3117⟩,⟨⟨(R u74 Z498 74),Z5606,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6833 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z7743,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3352⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5786,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1920,(R (R Z7023 u55 55) u119 119),Z1920,Z1920⟩,⟨Z2674,Z7840,Z2674,Z2674⟩,Z3645⟩,⟨⟨(R u32 Z1215 32),Z6072,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2065 112),(R (R (R Z7574 u55 55) u85 85) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u113 Z2936 113),Z3866⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5337,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1558 96),Z6636,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2281 112),(R Z7691 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3167⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5697,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨Z1796,Z6864,Z1796,Z1796⟩,⟨(R u48 Z2461 48),Z7769,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3439⟩,⟨⟨Z996,Z5833,Z996,Z996⟩,⟨Z1953,(R Z7117 u85 85),Z1953,Z1953⟩,(R (R Z2731 u85 85) u119 119),Z3704⟩,⟨⟨(R u9 Z1257 9),Z6152,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u9 Z2096 9),Z7603,(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z2988,Z4044⟩⟩,⟨⟨⟨Z308,Z5404,Z308,Z308⟩,⟨(R u96 Z1603 96),Z6688,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2333,(R Z7707 u89 89),Z2333,Z2333⟩,Z3211⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z5727,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨Z1844,Z6964,Z1844,Z1844⟩,⟨(R u112 Z2485 112),(R (R Z7793 u55 55) u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3514⟩,⟨⟨(R u82 Z1031 82),Z5865,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1974,Z7136,Z1974,Z1974⟩,(R Z2781 u114 114),Z3767⟩,⟨⟨(R u82 Z1351 82),(R Z6464 u85 85),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2162 u10 10),(R (R Z7637 u85 85) u89 89),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3031,Z4688⟩⟩,⟨⟨⟨Z353,Z5486,Z353,Z353⟩,⟨(R u96 Z1649 96),Z6741,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2361 48),(R Z7724 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u77 (R u75 Z761 75) 77),Z5752,(R u77 (R u75 Z761 75) 77),(R u77 (R u75 Z761 75) 77)⟩,⟨Z1867,(R Z6989 u89 89),Z1867,Z1867⟩,⟨(R u113 Z2617 113),Z7815,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3594⟩,⟨⟨(R u82 Z1140 82),Z5990,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2025,Z7156,Z2025,Z2025⟩,Z2893,Z3828⟩,⟨⟨(R u32 Z1431 32),(R Z6524 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2197,(R Z7654 u85 85),Z2197,Z2197⟩,Z3075,Z4860⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5001,Z158,Z158⟩,⟨(R u96 Z1446 96),Z6540,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2219 75),(R Z7659 u85 85),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3092⟩,⟨⟨Z380,Z5543,Z380,Z380⟩,⟨(R u96 Z1654 96),(R (R Z6818 u85 85) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2376 112),(R Z7730 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3320⟩,⟨⟨(R u77 Z766 77),Z5764,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨Z1873,Z7002,Z1873,Z1873⟩,⟨Z2647,Z7820,Z2647,Z2647⟩,Z3616⟩,⟨⟨(R Z1173 u55 55),Z6004,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2032 48),Z7166,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u49 Z2904 49),Z3842⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5225,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1522 32),Z6596,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2253 48),(R Z7676 u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3139⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5649,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1749,(R Z6838 u89 89),Z1749,Z1749⟩,⟨(R u112 Z2428 112),(R (R Z7750 u55 55) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3378⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5807,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1929,Z7100,Z1929,Z1929⟩,⟨(R Z2680 u114 114),Z7852,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3660⟩,⟨⟨(R u96 Z1229 96),(R (R Z6085 u55 55) u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),(R Z7582 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2952,Z3874⟩⟩,⟨⟨⟨Z283,Z5370,Z283,Z283⟩,⟨(R u32 Z1574 32),Z6644,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2300,(R Z7696 u89 89),Z2300,Z2300⟩,Z3181⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5707,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R Z1817 u67 67),(R (R Z6880 u55 55) u119 119),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u112 Z2472 112),Z7775,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3456⟩,⟨⟨(R u82 Z1016 82),Z5849,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1958,(R Z7122 u89 89),Z1958,Z1958⟩,Z2750,Z3721⟩,⟨⟨(R Z1276 u17 17),(R Z6402 u85 85),(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2115,Z7613,Z2115,Z2115⟩,(R Z2997 u114 114),Z4172⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5416,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1608 96),Z6704,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u77 Z2339 77),(R Z7712 u89 89),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3249⟩,⟨⟨Z671,Z5739,Z671,Z671⟩,⟨Z1850,(R (R Z6971 u85 85) u89 89),Z1850,Z1850⟩,⟨(R u113 Z2512 113),(R (R Z7799 u55 55) u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3524⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5870,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1988,(R (R Z7141 u55 55) u119 119),Z1988,Z1988⟩,Z2840,Z3793⟩,⟨⟨Z1375,(R (R (R Z6480 u55 55) u85 85) u119 119),Z1375,Z1375⟩,⟨(R u74 Z2171 74),(R (R Z7642 u85 85) u89 89),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3047,Z4732⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5055,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1456 96),Z6552,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2228 75),(R (R (R Z7663 u55 55) u85 85) u119 119),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3105⟩,⟨⟨Z400,Z5562,Z400,Z400⟩,⟨(R u96 Z1658 96),(R Z6823 u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2388 112),Z7734,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3331⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5776,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1897 u5 5) u33 33),Z7007,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7824,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3632⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R (R Z6016 u55 55) u119 119),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u48 Z2041 48),Z7171,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u49 Z2911 49),Z3854⟩⟩,⟨⟨⟨Z247,Z5308,Z247,Z247⟩,⟨(R u32 Z1534 32),Z6608,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2261 48),(R (R (R Z7684 u55 55) u85 85) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3154⟩,⟨⟨(R u75 Z548 75),Z5658,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R Z1763 u66 66) u114 114),Z6849,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2432 112),(R (R Z7755 u55 55) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3393⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5813,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1934,(R Z7109 u85 85),Z1934,Z1934⟩,(R u49 Z2688 49),Z3666⟩,⟨⟨(R u96 Z1238 96),Z6096,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2084,(R Z7587 u89 89),Z2084,Z2084⟩,Z2965,Z3880⟩⟩,⟨⟨⟨Z293,Z5374,Z293,Z293⟩,⟨(R u32 Z1579 32),(R (R Z6660 u55 55) u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2318 u13 13),(R Z7700 u89 89),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3190⟩,⟨⟨(R u77 Z652 77),Z5715,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨Z1821,Z6894,Z1821,Z1821⟩,⟨(R u112 Z2476 112),Z7780,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3498⟩,⟨⟨Z1022,Z5856,Z1022,Z1022⟩,⟨Z1963,(R Z7126 u89 89),Z1963,Z1963⟩,(R Z2757 u50 50),Z3759⟩,⟨⟨(R Z1329 u18 18),Z6432,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2134 u73 73),(R (R Z7627 u55 55) u119 119),(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3006,Z4364⟩⟩,⟨⟨⟨Z335,Z5462,Z335,Z335⟩,⟨(R u32 Z1642 32),Z6724,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2348,(R Z7716 u89 89),Z2348,Z2348⟩,(R Z3261 u119 119)⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z5744,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,⟨Z1857,(R Z6982 u89 89),Z1857,Z1857⟩,⟨(R u113 Z2518 113),(R (R Z7804 u55 55) u119 119),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3540⟩,⟨⟨Z1104,Z5922,Z1104,Z1104⟩,⟨(R Z2002 u55 55),Z7147,(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R Z2865 u55 55),Z3810⟩,⟨⟨(R u75 Z1403 75),(R Z6504 u89 89),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u74 Z2178 74),(R Z7646 u85 85),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3051,Z4812⟩⟩⟩,⟨⟨⟨⟨Z187,Z5164,Z187,Z187⟩,⟨Z1471,Z6564,Z1471,Z1471⟩,⟨Z2232,(R Z7668 u85 85),Z2232,Z2232⟩,Z3111⟩,⟨⟨Z405,Z5581,Z405,Z405⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6830 u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2403 48),Z7739,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3339⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5781,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1905,(R (R Z7018 u55 55) u119 119),Z1905,Z1905⟩,⟨Z2671,Z7830,Z2671,Z2671⟩,Z3641⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z6062,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u112 Z2058 112),(R Z7571 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u113 Z2927 113),Z3861⟩⟩,⟨⟨⟨Z267,Z5330,Z267,Z267⟩,⟨(R u96 Z1548 96),Z6624,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2275 112),(R Z7688 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3158⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5678,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6860,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),(R (R Z7765 u55 55) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3434⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5830,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1944,(R Z7113 u85 85),Z1944,Z1944⟩,(R u113 Z2712 113),Z3680⟩,⟨⟨(R u96 Z1245 96),Z6144,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u9 Z2090 9),(R (R Z7593 u55 55) u119 119),(R u9 Z2090 9),(R u9 Z2090 9)⟩,(R Z2971 u50 50),Z3885⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5393,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1600 96),(R (R Z6676 u55 55) u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2329,(R Z7704 u89 89),Z2329,Z2329⟩,Z3207⟩,⟨⟨(R u77 Z659 77),Z5722,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨Z1832,Z6961,Z1832,Z1832⟩,⟨(R u112 Z2482 112),Z7789,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3506⟩,⟨⟨(R u82 Z1028 82),Z5862,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1971,Z7130,Z1971,Z1971⟩,Z2775,Z3763⟩,⟨⟨(R u82 Z1348 82),(R (R Z6452 u85 85) u89 89),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2153,(R (R Z7634 u85 85) u89 89),Z2153,Z2153⟩,(R Z3023 u51 51),Z4588⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5478,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1646 96),(R Z6737 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2352 48),(R Z7720 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z5749,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨Z1863,(R Z6986 u89 89),Z1863,Z1863⟩,⟨(R u113 Z2605 113),(R (R Z7812 u55 55) u119 119),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3566⟩,⟨⟨(R u82 Z1134 82),(R (R Z5938 u55 55) u119 119),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z2016,Z7153,Z2016,Z2016⟩,(R Z2888 u119 119),Z3823⟩,⟨⟨(R Z1408 u89 89),(R (R (R Z6517 u55 55) u89 89) u119 119),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u74 Z2182 74),(R Z7651 u85 85),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3061,Z4848⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5188,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1489 u13 13),Z6584,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2236,(R Z7672 u85 85),Z2236,Z2236⟩,Z3118⟩,⟨⟨(R u74 Z501 74),Z5608,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6834 u89 89),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2408 48),(R (R Z7744 u55 55) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3357⟩,⟨⟨(R u82 Z920 82),Z5787,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1922,(R (R Z7031 u55 55) u119 119),Z1922,Z1922⟩,⟨(R Z2675 u114 114),(R (R Z7843 u55 55) u119 119),(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3647⟩,⟨⟨(R u32 Z1216 32),Z6074,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2067 112),(R Z7576 u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z2942 u89 89),Z3868⟩⟩,⟨⟨⟨Z275,Z5362,Z275,Z275⟩,⟨(R u96 Z1559 96),(R (R Z6637 u55 55) u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2285 112),(R Z7692 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3175⟩,⟨⟨(R Z590 u11 11),Z5700,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1799,(R (R Z6865 u55 55) u119 119),Z1799,Z1799⟩,⟨(R u48 Z2462 48),Z7770,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3451⟩,⟨⟨Z998,Z5835,Z998,Z998⟩,⟨Z1954,(R Z7118 u89 89),Z1954,Z1954⟩,Z2734,Z3708⟩,⟨⟨(R u9 Z1260 9),(R (R Z6156 u55 55) u119 119),(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u9 Z2102 9),Z7605,(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z2991,Z4132⟩⟩,⟨⟨⟨Z309,Z5405,Z309,Z309⟩,⟨(R u96 Z1604 96),(R (R Z6689 u55 55) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u77 Z2334 77),(R (R (R Z7708 u55 55) u89 89) u119 119),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3223⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5730,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨Z1845,Z6966,Z1845,Z1845⟩,⟨(R u112 Z2487 112),Z7794,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3515⟩,⟨⟨Z1040,Z5866,Z1040,Z1040⟩,⟨Z1975,Z7137,Z1975,Z1975⟩,(R Z2782 u114 114),Z3769⟩,⟨⟨(R u82 (R u74 Z1353 74) 82),(R Z6468 u85 85),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u74 Z2166 74),(R (R Z7638 u85 85) u89 89),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3032,Z4716⟩⟩,⟨⟨⟨Z354,Z5505,Z354,Z354⟩,⟨(R u96 Z1650 96),(R (R Z6744 u55 55) u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2362 48),(R Z7726 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u77 (R u75 Z762 75) 77),Z5757,(R u77 (R u75 Z762 75) 77),(R u77 (R u75 Z762 75) 77)⟩,⟨Z1868,(R Z6990 u89 89),Z1868,Z1868⟩,⟨(R Z2626 u119 119),Z7816,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3595⟩,⟨⟨(R Z1145 u85 85),Z5992,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2026 u119 119),Z7157,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R u49 Z2895 49),Z3829⟩,⟨⟨(R u32 Z1432 32),(R Z6528 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2201,(R Z7655 u85 85),Z2201,Z2201⟩,Z3077,Z4875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24685 ok24685)
