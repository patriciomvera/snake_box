import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s26312 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 9371846805035894243374) (lf 1106053) (lf 1106053)) (node (lf 837765199746654346) (lf 1157559260223012968) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 61028197523471) (lf 8560235114981610897478) (lf 61028197523471) (lf 61028197523471)) (lf 1144050661371723958)) (node (node (lf 112709673787531) (lf 9150503904843137646664) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550856885) (lf 1071933684510261260) (lf 12550856885) (lf 12550856885)) (lf 122609976631495) (lf 3391773)) (node (node (lf 46732801187861) (lf 93469293944874) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091061) (lf 8560181040999756775438) (lf 16980091061) (lf 16980091061)) (lf 106390194915959185433296928) (lf 6862972500923845558288)) (node (node (lf 125906229469349) (lf 141298653020180) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007083520135) (lf 8560181053094384680996) (lf 127007083520135) (lf 127007083520135)) (lf 8322416684) (lf 9371846801737359360040))) (node (node (node (lf 13355835527) (lf 9371927869829187059758) (lf 13355835527) (lf 13355835527)) (node (lf 6936768500368374268044) (lf 738665108095533064) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 131406606491791) (lf 9445854497302812229816)) (node (node (lf 7527046286980976582788) (lf 9372081006510169096264) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702591025317) (lf 8781415867995595816972) (lf 134702591025317) (lf 134702591025317)) (lf 14564384921) (lf 3506497)) (node (node (lf 31337759285257) (lf 1157559253780561928) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819292319) (lf 1071946878649925652) (lf 12819292319) (lf 12819292319)) (lf 1892581) (lf 7895981166252251250712)) (node (node (lf 96218610196615) (lf 1157540563961659428) (lf 96218610196615) (lf 96218610196615)) (node (lf 15638012103) (lf 8781415882289246978086) (lf 15638012103) (lf 15638012103)) (lf 140203773485263) (lf 9298275998224501112872))) (node (node (node (lf 110510650499205) (lf 9371846809433940754486) (lf 110510650499205) (lf 110510650499205)) (node (lf 105015105904807) (lf 6272640657369000624136) (lf 105015105904807) (lf 105015105904807)) (lf 14027448521) (lf 140754468700348)) (node (node (lf 113811198828687) (lf 8855401038958056620110) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639543) (lf 909805195020632078) (lf 8120639543) (lf 8120639543)) (lf 999920078253867210) (lf 3457393)) (node (node (lf 119859250970762) (lf 1157540562351046668) (lf 119859250970762) (lf 119859250970762)) (node (lf 1515681) (lf 1098971775351734292) (lf 1515681) (lf 1515681)) (lf 16040911015) (lf 9372026939125384740892)) (node (node (lf 57727112224777) (lf 1157559255793827878) (lf 57727112224777) (lf 57727112224777)) (node (lf 49483258363979) (lf 9002956955159259398182) (lf 49483258363979) (lf 49483258363979)) (lf 132507191877809) (lf 7896125292435443646508))) (node (node (node (lf 11476770955) (lf 8043699252721969889338) (lf 11476770955) (lf 11476770955)) (node (lf 3288719377) (lf 8781596009781667708936) (lf 3288719377) (lf 3288719377)) (lf 1744981) (lf 3449251)) (node (node (lf 82209907429036952849055752) (lf 9298239994716249522262) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685107371) (lf 7305658328797149446158) (lf 12685107371) (lf 12685107371)) (lf 8523604059) (lf 6420169578360718196752)) (node (node (lf 270365) (lf 909815644944941070) (lf 270365) (lf 270365)) (node (lf 125358554317000) (lf 1108016358136594452) (lf 125358554317000) (lf 125358554317000)) (lf 128108474212521) (lf 9371729708147047514152)) (node (node (lf 6789194545579406164104) (lf 1157536168196784198) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679437) (lf 9002920928561263624234) (lf 1679437) (lf 1679437)) (lf 1135043461982748852) (lf 9150666019036560490540)))) (node (node (node (node (lf 9463472261) (lf 7822347324439237607470) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 1157560360539963508) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 8781695123058330501190) (lf 114912858300559) (lf 114912858300559)) (lf 66528440393833)) (node (node (lf 95117487743109) (lf 8855365006862502707272) (lf 95117487743109) (lf 95117487743109)) (node (lf 1523894) (lf 7748371178268217606156) (lf 1523894) (lf 1523894)) (lf 16577650899) (lf 3440927)) (node (node (lf 14429659271) (lf 725157614459142152) (lf 14429659271) (lf 14429659271)) (node (lf 4228341807) (lf 7748542316153569624078) (lf 4228341807) (lf 4228341807)) (lf 2105567) (lf 7895990169053459496976)) (node (node (lf 810742502202318980) (lf 141301337702420) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1035945575865450695) (lf 8560199067492894195748) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 69826572574799) (lf 7896134297435675148328))) (node (node (node (lf 1122313) (lf 9298276001523035996206) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 909801896485748744) (lf 1433647) (lf 1433647)) (lf 8781650092566125297806) (lf 8523849787)) (node (node (lf 43433863553039) (lf 8855392030659290234956) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639143) (lf 7748524300655548481548) (lf 12416639143) (lf 12416639143)) (lf 16711885001) (lf 3408201)) (node (node (lf 14563877001) (lf 141296639574028) (lf 14563877001) (lf 14563877001)) (node (lf 516145) (lf 891803990382395412) (lf 516145) (lf 516145)) (lf 16443580645) (lf 9372026936926361485336)) (node (node (lf 100617059360903) (lf 1157560355171254308) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147913) (lf 7748524314949199642662) (lf 128106595147913) (lf 128106595147913)) (lf 9372026984762366017710) (lf 7600842279266732589100))) (node (node (node (lf 92919001391241) (lf 8043708257722201391158) (lf 92919001391241) (lf 92919001391241)) (node (lf 131404458746027) (lf 9002758780282980319240) (lf 131404458746027) (lf 131404458746027)) (lf 16174948557) (lf 140204310388927)) (node (node (lf 7600842271574581174410) (lf 9150666037728258162766) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416639157) (lf 1098956382188765198) (lf 12416639157) (lf 12416639157)) (lf 8389369933) (lf 3408249)) (node (node (lf 14832345229) (lf 1157559254048997388) (lf 14832345229) (lf 14832345229)) (node (lf 2105505) (lf 1044943972181000212) (lf 2105505) (lf 2105505)) (lf 9076870068535266164902) (lf 7600977379558972555294)) (node (node (lf 92919941079177) (lf 1157533967294447658) (lf 92919941079177) (lf 92919941079177)) (node (lf 129206509478091) (lf 9003083055948826001446) (lf 129206509478091) (lf 129206509478091)) (lf 2007157) (lf 9371864818334892130348))) (node (node (node (lf 13624270987) (lf 8043744288718243676218) (lf 13624270987) (lf 13624270987)) (node (lf 7583703081) (lf 6124958620587021942796) (lf 7583703081) (lf 7583703081)) (lf 14832804051) (lf 3408145)) (node (node (lf 7674638256168252850316) (lf 9372081014206750490710) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564859) (lf 8781397854696597929998) (lf 1564859) (lf 1564859)) (lf 6376054815) (lf 6346391609265000529936)) (node (node (lf 1319069) (lf 1157540562485264398) (lf 1319069) (lf 1319069)) (node (lf 125358554316932) (lf 7748380198661611896868) (lf 125358554316932) (lf 125358554316932)) (lf 9150634525732254580904) (lf 9371765736944066543656)) (node (node (lf 1400875) (lf 1157559257941311558) (lf 1400875) (lf 1400875)) (node (lf 5436448781) (lf 9002956957358282653738) (lf 5436448781) (lf 5436448781)) (lf 9298276040562678857908) (lf 9372062976718496792620)))) (node (node (node (node (lf 1155205) (lf 9150512897748741242926) (lf 1155205) (lf 1155205)) (node (lf 4094009381) (lf 639585915219591176) (lf 4094009381) (lf 4094009381)) (node (lf 131405532717255) (lf 8781695125257353756746) (lf 131405532717255) (lf 131405532717255)) (lf 113643749955258445950943288)) (node (node (lf 95118293049477) (lf 8855401035659521736776) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987297813) (lf 8560036924712169029644) (lf 64324987297813) (lf 64324987297813)) (lf 9076798002144061571270) (lf 3522857)) (node (node (lf 14429905055) (lf 765700456466169864) (lf 14429905055) (lf 14429905055)) (node (lf 4228243487) (lf 9002956941965119864846) (lf 4228243487) (lf 4228243487)) (lf 2105565) (lf 7600977371862391160848)) (node (node (lf 1026919682631049348) (lf 135250735710228) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1035945575865442438) (lf 8781596025174830497828) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 69276749652046) (lf 8855401018067335692328))) (node (node (node (lf 40134926082057) (lf 7527172400960118521908) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049810447) (lf 1098953083653881864) (lf 61026049810447) (lf 61026049810447)) (lf 5436465169) (lf 8456732730)) (node (node (lf 96216999387275) (lf 9298140910026889052236) (lf 96216999387275) (lf 96216999387275)) (node (lf 12819292327) (lf 9076689873965052117004) (lf 12819292327) (lf 12819292327)) (lf 6241869899) (lf 3539279)) (node (node (lf 12550660235) (lf 1157516373094875148) (lf 12550660235) (lf 12550660235)) (node (lf 1564849) (lf 1071947978161569812) (lf 1564849) (lf 1564849)) (lf 16443547813) (lf 9297933718055750565916)) (node (node (lf 1035923583082487942) (lf 1157533967026012198) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564270217) (lf 9076689888258703278118) (lf 14564270217) (lf 14564270217)) (lf 9372022478413690945710) (lf 9371729710346070769708))) (node (node (node (lf 6198790635083801870468) (lf 8855401025763917086774) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7010555477762724118670) (lf 7748398197666958622728) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 16174948497) (lf 2105473)) (node (node (lf 9346855575561) (lf 9372062995410194464846) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622761) (lf 7305649321597894688782) (lf 12416622761) (lf 12416622761)) (lf 16980353243) (lf 3506553)) (node (node (lf 1288081172622204942) (lf 738678859104550926) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 13758963845) (lf 1044946171204288532) (lf 13758963845) (lf 13758963845)) (lf 62129453998121) (lf 9372026940224896368670)) (node (node (lf 101716168335497) (lf 1157540564364312618) (lf 101716168335497) (lf 101716168335497)) (node (lf 129207314800843) (lf 7748524317148222898218) (lf 129207314800843) (lf 129207314800843)) (lf 68177774944340) (lf 8043744281021662281772))) (node (node (node (lf 1155085) (lf 8855419042361449857082) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 9002650696090946486284) (lf 11879702673) (lf 11879702673)) (lf 1098999269854716114) (lf 3391763)) (node (node (lf 18388500500) (lf 9298276025712291807322) (lf 18388500500) (lf 18388500500)) (node (lf 4094009373) (lf 7453250295785603809294) (lf 4094009373) (lf 4094009373)) (lf 17114587355) (lf 6346436645261274316816)) (node (node (lf 29140078370853) (lf 1157555955648282638) (lf 29140078370853) (lf 29140078370853)) (node (lf 5235081287) (lf 9076545771971115532324) (lf 5235081287) (lf 5235081287)) (lf 16040943787) (lf 9150422822457658785832)) (node (node (lf 3087368235) (lf 1157555959674814538) (lf 3087368235) (lf 3087368235)) (node (lf 14027432077) (lf 9003083058147849257002) (lf 14027432077) (lf 14027432077)) (lf 66528440148023) (lf 7896026214343152943150)))) (node (node (node (node (lf 11208302727) (lf 9150548926545760272430) (lf 11208302727) (lf 11208302727)) (node (lf 103915460059301) (lf 7453124191697502322696) (lf 103915460059301) (lf 103915460059301)) (lf 131405532717199) (lf 136905775554793)) (node (node (lf 7526974222789667537028) (lf 9298239987019668127816) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16443187381) (lf 7305676342096147333132) (lf 16443187381) (lf 16443187381)) (lf 8120901657) (lf 3522871)) (node (node (lf 117659959279768) (lf 1157536164036034568) (lf 117659959279768) (lf 117659959279768)) (node (lf 12819325103) (lf 765702099425329172) (lf 12819325103) (lf 12819325103)) (lf 1777825) (lf 9298239956233342550032)) (node (node (lf 3087335463) (lf 765702107411333156) (lf 3087335463) (lf 3087335463)) (node (lf 12101460473106039095304) (lf 7305676356389798494246) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 140203907735787) (lf 9371927866530652176424))) (node (node (node (lf 110510650499207) (lf 9372026952319524274228) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318524510375) (lf 7305649318299359805448) (lf 97318524510375) (lf 97318524510375)) (lf 7583965257) (lf 1024093)) (node (node (lf 113811198713999) (lf 9298276018015710412876) (lf 113811198713999) (lf 113811198713999)) (node (lf 16577388711) (lf 738668406630416398) (lf 16577388711) (lf 16577388711)) (lf 122610245066955) (lf 3473761)) (node (node (lf 102265185861770) (lf 1157533965281181708) (lf 102265185861770) (lf 102265185861770)) (node (lf 1548465) (lf 909820588183601172) (lf 1548465) (lf 1548465)) (lf 15638257863) (lf 9371765730346996776988)) (node (node (lf 22542605918217) (lf 1157540564095877158) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 9002920926362240368678) (lf 50033081294923) (lf 50033081294923)) (lf 7584210993) (lf 9297996777246626889772))) (node (node (node (lf 7379454317793767399558) (lf 9372062982216054931510) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8781505959783715618958) (lf 7453376393276635529224) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 120410953392339) (lf 2105597)) (node (node (lf 82208726765350394861289480) (lf 8855419057754612645974) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622825) (lf 8781388847497343172622) (lf 16711622825) (lf 16711622825)) (lf 14832803997) (lf 6198790635077291409424)) (node (node (lf 1826975) (lf 765700456868823054) (lf 1826975) (lf 1826975)) (node (lf 15369674957) (lf 1071972167417741332) (lf 15369674957) (lf 15369674957)) (lf 61579698176040) (lf 7600842277067709333544)) (node (node (lf 128104984289445) (lf 1157559256062263338) (lf 128104984289445) (lf 128104984289445)) (node (lf 981897982156300426) (lf 9076689890457726533674) (lf 981897982156300426) (lf 981897982156300426)) (lf 136905641205941) (lf 8855419034664868462636))) (node (node (node (lf 42334217805837) (lf 9372026955618059157562) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686381) (lf 891789696731086860) (lf 16174686381) (lf 16174686381)) (lf 119311441748167) (lf 3473689)) (node (node (lf 5704687637) (lf 9372081028500401651824) (lf 5704687637) (lf 5704687637)) (node (lf 12685107357) (lf 9002776797980024717326) (lf 12685107357) (lf 12685107357)) (lf 14967038111) (lf 7600833256674315042832)) (node (node (lf 99517413531813) (lf 90170758299668) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486189767) (lf 8560054952304818077732) (lf 127007486189767) (lf 127007486189767)) (lf 8389533741) (lf 7600959370658021179432)) (node (node (lf 96218878664843) (lf 1157555960211685458) (lf 96218878664843) (lf 96218878664843)) (node (lf 61028197556295) (lf 8560199086184591867974) (lf 61028197556295) (lf 61028197556295)) (lf 65978684325942) (lf 7600959373956556062766))))) (node (node (node (node (node (lf 1138821) (lf 8855355985369596788782) (lf 1138821) (lf 1138821)) (node (lf 1053937981860438154) (lf 1157560359734657128) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100949364644900102929465358) (lf 8781596043866528170054) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1144050661371592886)) (node (node (lf 112710479093899) (lf 9298077857433082495048) (lf 112710479093899) (lf 112710479093899)) (node (lf 12483739828) (lf 6125057699778824273932) (lf 12483739828) (lf 12483739828)) (lf 14967038163) (lf 3440925)) (node (node (lf 12282224793) (lf 141302814277665) (lf 12282224793) (lf 12282224793)) (node (lf 12684992669) (lf 8781541969884674048014) (lf 12684992669) (lf 12684992669)) (lf 1827037) (lf 7379481334988652527632)) (node (node (lf 125905424130181) (lf 141300532297748) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023109831) (lf 8781541981979301953572) (lf 127008023109831) (lf 127008023109831)) (lf 7516815404) (lf 8855355982071061905448))) (node (node (node (lf 1368199) (lf 9150666020136072118318) (lf 1368199) (lf 1368199)) (node (lf 846773498580123812) (lf 747672307484491784) (lf 846773498580123812) (lf 846773498580123812)) (lf 8781650092566125297862) (lf 9445854497302006923448)) (node (node (lf 1171471) (lf 8855365009061525962828) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925860) (lf 9002776796880513089548) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 14564368585) (lf 3522881)) (node (node (lf 10330573028833030774804) (lf 1157560353292206088) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819226783) (lf 1098968476816801812) (lf 12819226783) (lf 12819226783)) (lf 1925349) (lf 7600842268271616311320)) (node (node (lf 100616656707719) (lf 1157552658589745188) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490512009) (lf 9002776811174164250662) (lf 13490512009) (lf 13490512009)) (lf 131407411798191) (lf 9372062974519473537064))) (node (node (node (lf 92919001325701) (lf 9298077847537477845046) (lf 92919001325701) (lf 92919001325701)) (node (lf 96218744414351) (lf 7305658325498614562824) (lf 96218744414351) (lf 96218744414351)) (lf 16174948559) (lf 2089087)) (node (node (lf 6420178585566483398790) (lf 9150548944137946316878) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8120639541) (lf 945833992576466958) (lf 8120639541) (lf 8120639541)) (lf 6241869901) (lf 3482023)) (node (node (lf 10478164998020239958036) (lf 1157552656979132428) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 2105529) (lf 1107978974740693012) (lf 2105529) (lf 2105529)) (lf 16577781959) (lf 9372080982320913285148)) (node (node (lf 89464347826477860678565896) (lf 1107976778603741222) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 6040420427) (lf 9076743931454231822374) (lf 6040420427) (lf 6040420427)) (lf 132506789224625) (lf 8043699245025388494892))) (node (node (node (lf 13624254603) (lf 9298077849736501100602) (lf 13624254603) (lf 13624254603)) (node (lf 7583703087) (lf 9002956938666584981512) (lf 7583703087) (lf 7583703087)) (lf 64327135158293) (lf 3482023)) (node (node (lf 79724190736521) (lf 9372026971011221946454) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548475) (lf 7453232281387094294542) (lf 1548475) (lf 1548475)) (lf 6376087583) (lf 7600761199080276983824)) (node (node (lf 270361) (lf 1157536164438687758) (lf 270361) (lf 270361)) (node (lf 116561924391044) (lf 6272640672762163413028) (lf 116561924391044) (lf 116561924391044)) (lf 9150666052579048063176) (lf 7379517376979811090472)) (node (node (lf 8560118009301034123428) (lf 1157552660871446598) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436448843) (lf 9076707904856236048426) (lf 5436448843) (lf 5436448843)) (lf 1135043461982617780) (lf 9298239971626505338924)))) (node (node (node (node (lf 11074084997) (lf 7896134300734210031662) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 630578715964833800) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967751) (lf 9003083073541012045894) (lf 131405666967751) (lf 131405666967751)) (lf 66528306077785)) (node (node (lf 112709673787525) (lf 9150512912042392404040) (lf 112709673787525) (lf 112709673787525)) (node (lf 1482805) (lf 6272640659568023879692) (lf 1482805) (lf 1482805)) (lf 135804653068487) (lf 3490079)) (node (node (lf 14429905049) (lf 1157503178686709768) (lf 14429905049) (lf 14429905049)) (node (lf 8523341883) (lf 9002920913168100835342) (lf 8523341883) (lf 8523341883)) (lf 1826977) (lf 9371729694952907980816)) (node (node (lf 1026919682631073957) (lf 141302814277652) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 963883583378350214) (lf 8781559996377811468324) (lf 963883583378350214) (lf 963883583378350214)) (lf 69826572574767) (lf 8855364989270316662824))) (node (node (node (lf 22541666230281) (lf 9372062977818008420398) (lf 22541666230281) (lf 22541666230281)) (node (lf 34637770743847) (lf 945830694041583624) (lf 34637770743847) (lf 34637770743847)) (lf 8781650092566125265038) (lf 8389353531)) (node (node (lf 43433863667727) (lf 8855401037858544992332) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515703) (lf 8560181039900245147660) (lf 1515703) (lf 1515703)) (lf 14564270233) (lf 3457353)) (node (node (lf 972878685320454280) (lf 738678858970333196) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 96718788214909369626001440) (lf 909818389160312852) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1908965) (lf 9372080980121890029592)) (node (node (lf 127005875364007) (lf 765703206922960934) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638077641) (lf 8560181054193896308774) (lf 15638077641) (lf 15638077641)) (lf 8855513644349823500462) (lf 7895990184446622285868))) (node (node (node (lf 110511187435657) (lf 9298086854736732602422) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403384971407) (lf 9076545756577952743432) (lf 131403384971407) (lf 131403384971407)) (lf 14027432081) (lf 1153061708850118878)) (node (node (lf 7600842271574581174406) (lf 9298239990318203011150) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416639145) (lf 1107963581577723918) (lf 12416639145) (lf 12416639145)) (lf 8389369885) (lf 3424633)) (node (node (lf 990895282853224588) (lf 1157560353560641548) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9445588753034933305504) (lf 1071965570347876372) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1908841) (lf 9298077834343338311710)) (node (node (lf 128104447402149) (lf 909820594022334506) (lf 128104447402149) (lf 128104447402149)) (node (lf 113813212455051) (lf 9076870032243798425638) (lf 113813212455051) (lf 113813212455051)) (lf 68727597867093) (lf 8855364991469339918380))) (node (node (node (lf 1400971) (lf 9150548933142830039098) (lf 1400971) (lf 1400971)) (node (lf 7583703057) (lf 6272532573176966791180) (lf 7583703057) (lf 7583703057)) (lf 16443416787) (lf 3440913)) (node (node (lf 7674638256168252850312) (lf 9150666044325327929434) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1532075) (lf 9002758783581515202574) (lf 1532075) (lf 1532075)) (lf 8523603999) (lf 6420178585559972954128)) (node (node (lf 1319065) (lf 1044923633766301710) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 8560036937906308562980) (lf 1630279) (lf 1630279)) (lf 9150666052579047833768) (lf 7379535391378320605224)) (node (node (lf 32438747504683) (lf 1157560357452955718) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432139) (lf 9076743933653255077930) (lf 14027432139) (lf 14027432139)) (lf 2023543) (lf 9372080991117006307372)))) (node (node (node (node (lf 1351813) (lf 9298086850338686091310) (lf 1351813) (lf 1351813)) (node (lf 3020201997) (lf 6124958618387998687240) (lf 3020201997) (lf 3020201997)) (node (lf 113813078204559) (lf 9003083075740035301450) (lf 113813078204559) (lf 113813078204559)) (lf 113643749955258445950812216)) (node (node (lf 112710479093893) (lf 9150548940839411433544) (lf 112710479093893) (lf 112710479093893)) (node (lf 11363716799950966136868) (lf 8781397853597086302220) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 8120901719) (lf 3391789)) (node (node (lf 14429905031) (lf 891801246032773128) (lf 14429905031) (lf 14429905031)) (node (lf 8523341871) (lf 8781695092272004923406) (lf 8523341871) (lf 8523341871)) (lf 1810593) (lf 7896125277042280857616)) (node (node (lf 1368103) (lf 141303753916436) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9076743930354720194596) (lf 1646665) (lf 1646665)) (lf 69276749652014) (lf 9150548923247225389096))) (node (node (node (lf 39585103085577) (lf 9371864822732938641460) (lf 39585103085577) (lf 39585103085577)) (node (lf 34637770711055) (lf 1107960283042840584) (lf 34637770711055) (lf 34637770711055)) (lf 5436448841) (lf 8322236474)) (node (node (lf 113809185431691) (lf 9150666036628746534988) (lf 113809185431691) (lf 113809185431691)) (node (lf 1564855) (lf 8781695091172493295628) (lf 1564855) (lf 1564855)) (lf 6107586635) (lf 3391829)) (node (node (lf 14698143883) (lf 765700456734605324) (lf 14698143883) (lf 14698143883)) (node (lf 1564833) (lf 1098969576328445972) (lf 1564833) (lf 1564833)) (lf 1876133) (lf 7527055294175667142684)) (node (node (lf 1035927981128999046) (lf 909818394999078950) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15638012041) (lf 7748542329347709157414) (lf 15638012041) (lf 15638012041)) (lf 1974385) (lf 9297969755648862617644))) (node (node (node (lf 7379382255801213173892) (lf 9150666024534118629430) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8781505959783715651750) (lf 8560054936911655288840) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1728595) (lf 1056889)) (node (node (lf 26939175854093) (lf 9372081009808703979598) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622745) (lf 7453223274187839537166) (lf 12416622745) (lf 12416622745)) (lf 14832853149) (lf 3539321)) (node (node (lf 1288081174635479071) (lf 1157515273717448718) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 15369674953) (lf 1071967769371164692) (lf 15369674953) (lf 15369674953)) (lf 66527500509225) (lf 9372080983420424912926)) (node (node (lf 128105521160359) (lf 1157552658992398378) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410416439435) (lf 8560181056392919564330) (lf 120410416439435) (lf 120410416439435)) (lf 68177774944308) (lf 8855401020266358947884))) (node (node (node (lf 24740957921293) (lf 9150566947541339553850) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686383) (lf 738667307118788620) (lf 16174686383) (lf 16174686383)) (lf 1761367) (lf 3424531)) (node (node (lf 1946361877) (lf 9372063002007264231514) (lf 1946361877) (lf 1946361877)) (node (lf 8389107741) (lf 7748398200965493506062) (lf 8389107741) (lf 8389107741)) (lf 14967070879) (lf 6420223621556246741008)) (node (node (lf 2953117733) (lf 1157559254183215118) (lf 2953117733) (lf 2953117733)) (node (lf 5771952199) (lf 7305676355290286866468) (lf 5771952199) (lf 5771952199)) (lf 15772246187) (lf 9297996775047603634216)) (node (node (lf 3892674603) (lf 1157559258209747018) (lf 3892674603) (lf 3892674603)) (node (lf 14832738445) (lf 9076870034442821681194) (lf 14832738445) (lf 14832738445)) (lf 69826975031351) (lf 9150404811357684154414)))) (node (node (node (node (lf 13355786375) (lf 9371909855430677545006) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 7748272096877392019464) (lf 95119232770189) (lf 95119232770189)) (lf 131406606491847) (lf 136905775456473)) (node (node (lf 7527046280383705464964) (lf 9372026963314640552008) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12685058213) (lf 7453250294686092181516) (lf 12685058213) (lf 12685058213)) (lf 14564384981) (lf 3408193)) (node (node (lf 117659959230598) (lf 1157552656710696968) (lf 117659959230598) (lf 117659959230598)) (node (lf 12819325087) (lf 891802890870751252) (lf 12819325087) (lf 12819325087)) (lf 2105553) (lf 9372026932528314974224)) (node (node (lf 3624206375) (lf 1157518573728776228) (lf 3624206375) (lf 3624206375)) (node (lf 12101532535098593320968) (lf 7453250308979743342630) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 132507192090831) (lf 9150666016837537234984))) (node (node (node (lf 110512261111943) (lf 9372080995515052818484) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318524510351) (lf 7453223270889304653832) (lf 97318524510351) (lf 97318524510351)) (lf 5436416017) (lf 1024061)) (node (node (lf 113810124955787) (lf 9372062994310682837068) (lf 113810124955787) (lf 113810124955787)) (node (lf 2023607) (lf 747675606019375118) (lf 2023607) (lf 2023607)) (lf 14967070931) (lf 3514795)) (node (node (lf 119857371906186) (lf 909815644810723340) (lf 119857371906186) (lf 119857371906186)) (node (lf 1548449) (lf 945849385739436052) (lf 1548449) (lf 1548449)) (lf 15638257831) (lf 9371864809538799108124)) (node (node (lf 57727112241189) (lf 1157552658723962918) (lf 57727112241189) (lf 57727112241189)) (node (lf 49483258363979) (lf 9076707902657212792870) (lf 49483258363979) (lf 49483258363979)) (lf 111225898279995991730552880) (lf 7527172396562072010796))) (node (node (node (lf 7379454317793767399556) (lf 9372080996614564446262) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8781505959233624260750) (lf 7748524298456525225992) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14363033811) (lf 2105593)) (node (node (lf 82209907356971112272592904) (lf 9298140915524447191126) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16711622809) (lf 9002749776382260445198) (lf 16711622809) (lf 16711622809)) (lf 16980353229) (lf 6420151563962208682000)) (node (node (lf 14966579343) (lf 1157518572252381198) (lf 14966579343) (lf 14966579343)) (node (lf 14295867525) (lf 1098993765584617492) (lf 14295867525) (lf 14295867525)) (lf 65977744687144) (lf 7895990182247599030312)) (node (node (lf 101716168319113) (lf 1107978977626996778) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053955576194228362) (lf 7748542331546732412970) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 136905641074869) (lf 9150566939844758159404))) (node (node (node (lf 41784394776589) (lf 9298276008120105762874) (lf 41784394776589) (lf 41784394776589)) (node (lf 11879653521) (lf 909804095509004300) (lf 11879653521) (lf 11879653521)) (lf 14564384979) (lf 3490073)) (node (node (lf 29139004497941) (lf 9372081032898448162936) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091067) (lf 9076563774274997141518) (lf 16980091067) (lf 16980091067)) (lf 17114587343) (lf 7895981161854204739600)) (node (node (lf 95119098552453) (lf 141298250317844) (lf 95119098552453) (lf 95119098552453)) (node (lf 113812943986823) (lf 8781415881189735350308) (lf 113812943986823) (lf 113812943986823)) (lf 7583932461) (lf 7896107275837910876200)) (node (node (lf 129204361732267) (lf 1157560358258262098) (lf 129204361732267) (lf 129204361732267)) (node (lf 43435743043599) (lf 8781560015069509140550) (lf 43435743043599) (lf 43435743043599)) (lf 69277219209270) (lf 8855337970971087274030))))) (node (node (node (node (node (lf 1138823) (lf 9298077843139431333934) (lf 1138823) (lf 1138823)) (node (lf 1053944578930204810) (lf 1157559260625666158) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 114912858300615) (lf 9002956972751445442630) (lf 114912858300615) (lf 114912858300615)) (lf 1117028512710705334)) (node (node (lf 112711552835723) (lf 9371864833728054919240) (lf 112711552835723) (lf 112711552835723)) (node (lf 1491124) (lf 6272631652368769122316) (lf 1491124) (lf 1491124)) (lf 135804116164807) (lf 3359007)) (node (node (lf 14429708441) (lf 141303619682337) (lf 14429708441) (lf 14429708441)) (node (lf 16980091053) (lf 9002902898769591320590) (lf 16980091053) (lf 16980091053)) (lf 1827033) (lf 7527055287578597376016)) (node (node (lf 99517413499013) (lf 111061479538708) (lf 99517413499013) (lf 99517413499013)) (node (lf 118211393151111) (lf 9076689887159191650340) (lf 118211393151111) (lf 118211393151111)) (lf 8322121772) (lf 9298077839840896450600))) (node (node (node (lf 1630343) (lf 9298239972726016966702) (lf 1630343) (lf 1630343)) (node (lf 846773498580123788) (lf 765686706262409224) (lf 846773498580123788) (lf 846773498580123788)) (lf 8191291231262545068174) (lf 9445854496202495295672)) (node (node (lf 25840603766799) (lf 9298086866831360507980) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 9076563773175485513740) (lf 1499191) (lf 1499191)) (lf 16711885013) (lf 3547567)) (node (node (lf 10330573028833030774792) (lf 725157614727577612) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325167) (lf 1107975676205760532) (lf 17114325167) (lf 17114325167)) (lf 1925351) (lf 9371765728147973521432)) (node (node (lf 127005875314855) (lf 1157555957124677668) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035271) (lf 9076563787469136674854) (lf 128107132035271) (lf 128107132035271)) (lf 131407143362735) (lf 9372080988917983051816))) (node (node (node (lf 110511187370117) (lf 9371864823832450269238) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403384971431) (lf 7453232278088559411208) (lf 131403384971431) (lf 131403384971431)) (lf 14027448465) (lf 8523800687)) (node (node (lf 7600770206283894702214) (lf 9371909873022863589454) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8120639529) (lf 1044913185855012878) (lf 8120639529) (lf 8120639529)) (lf 6241869853) (lf 3506545)) (node (node (lf 10478164998020239958028) (lf 1071945231396356108) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1450145) (lf 909835981346619412) (lf 1450145) (lf 1450145)) (lf 16577781927) (lf 6715398556030482104350)) (node (node (lf 97318121824421) (lf 1157560355305472038) (lf 97318121824421) (lf 97318121824421)) (node (lf 6040436811) (lf 8781695105466144456742) (lf 6040436811) (lf 6040436811)) (lf 1153054011731607728) (lf 8855355984270085161004))) (node (node (node (lf 1171595) (lf 9371864826031473524794) (lf 1171595) (lf 1171595)) (node (lf 3288702993) (lf 639588114242846732) (lf 3288702993) (lf 3288702993)) (lf 12544308438262711230484) (lf 3547567)) (node (node (lf 97316511015053) (lf 9298276023513268551766) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685107371) (lf 7748380186566983991310) (lf 12685107371) (lf 12685107371)) (lf 6376054863) (lf 7895909104260166680592)) (node (node (lf 270353) (lf 945833992576573454) (lf 270353) (lf 270353)) (node (lf 125358017413252) (lf 7305658340891777351716) (lf 125358017413252) (lf 125358017413252)) (lf 9150666052579048063144) (lf 8855256902879259574312)) (node (node (lf 8560118009301034123400) (lf 1071965573770756166) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6241755211) (lf 8560235099588448108586) (lf 6241755211) (lf 6241755211)) (lf 1117027413064843444) (lf 9372026947921477763116)))) (node (node (node (node (lf 1122437) (lf 8043708253324154880046) (lf 1122437) (lf 1122437)) (node (lf 3020251173) (lf 6272523563778688778248) (lf 3020251173) (lf 3020251173)) (node (lf 114912858267791) (lf 9076870049835984470086) (lf 114912858267791) (lf 114912858267791)) (lf 66528306077753)) (node (node (lf 95118293082253) (lf 9298086864632337252424) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864341) (lf 7305658327697637818380) (lf 64325255864341) (lf 64325255864341)) (lf 14967038151) (lf 3424553)) (node (node (lf 12282224775) (lf 141296371138568) (lf 12282224775) (lf 12282224775)) (node (lf 4228309039) (lf 9076707889463073259534) (lf 4228309039) (lf 4228309039)) (lf 1810649) (lf 9371765723749927010320)) (node (node (lf 1026915284316102788) (lf 141303216979988) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1035941177416278150) (lf 9076707901557701165092) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 62129856700463) (lf 9150512894450206359592))) (node (node (node (lf 40133852274697) (lf 9372080992216517935150) (lf 40133852274697) (lf 40133852274697)) (node (lf 25841409253391) (lf 1044909887320129544) (lf 25841409253391) (lf 25841409253391)) (lf 8781650092016033906830) (lf 8523571259)) (node (node (lf 25290780835855) (lf 9298122895628379537484) (lf 25290780835855) (lf 25290780835855)) (node (lf 12416639143) (lf 8781541968785162420236) (lf 12416639143) (lf 12416639143)) (lf 16711884953) (lf 3490121)) (node (node (lf 12550660253) (lf 1157515273583230988) (lf 12550660253) (lf 12550660253)) (node (lf 1564861) (lf 945847186716147732) (lf 1564861) (lf 1564861)) (lf 15638241445) (lf 6346391615862070296604)) (node (node (lf 819750800968704134) (lf 1157518573862993958) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14027399305) (lf 8781541983078813581350) (lf 14027399305) (lf 14027399305)) (lf 9372026984762365821102) (lf 8855220876281263800364))) (node (node (node (lf 110512261177481) (lf 9371873831031705026614) (lf 110512261177481) (lf 110512261177481)) (node (lf 105015105872015) (lf 7305676339897124077576) (lf 105015105872015) (lf 105015105872015)) (lf 16174948553) (lf 1153061708849987774)) (node (node (lf 7600842271574514024582) (lf 9372026966613175435342) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416639129) (lf 6125057700878335901710) (lf 12416639129) (lf 12416639129)) (lf 14832853205) (lf 3449251)) (node (node (lf 1302559) (lf 88520215658510) (lf 1302559) (lf 1302559)) (node (lf 14295867593) (lf 1098987168514752532) (lf 14295867593) (lf 14295867593)) (lf 66528037642313) (lf 9150666011339979096094)) (node (node (lf 97318121824393) (lf 1157536166317735978) (lf 97318121824393) (lf 97318121824393)) (node (lf 129207314784459) (lf 9076897053841562697766) (lf 129207314784459) (lf 129207314784459)) (lf 68727597867061) (lf 9298086849239174463532))) (node (node (node (lf 1663115) (lf 9298122885732774887482) (lf 1663115) (lf 1663115)) (node (lf 11879702701) (lf 7305550241306580729868) (lf 11879702701) (lf 11879702701)) (lf 16443449557) (lf 3457297)) (node (node (lf 7674638256168252833928) (lf 9298239996915272777818) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107771) (lf 9076545759876487626766) (lf 8389107771) (lf 8389107771)) (lf 14967070935) (lf 7526983229984559317008)) (node (node (lf 1319057) (lf 1157552657113350158) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 8781397866791225835556) (lf 47834058006599) (lf 47834058006599)) (lf 9150666052578913616040) (lf 8043618178033072422952)) (node (node (lf 31888924573739) (lf 1157540566511796298) (lf 31888924573739) (lf 31888924573739)) (node (lf 14832738507) (lf 8781695107665167712298) (lf 14832738507) (lf 14832738507)) (lf 69827109511255) (lf 7600869301964008489006)))) (node (node (node (node (lf 9597689991) (lf 9371873826633658515502) (lf 9597689991) (lf 9597689991)) (node (lf 90671650296583557193433100) (lf 6272532570977943535624) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 131406606491851) (lf 9076870052035007725642) (lf 131406606491851) (lf 131406606491851)) (lf 113643749955258445145505848)) (node (node (lf 112711552966797) (lf 9298122893429356281928) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593222676) (lf 9002758782482003574796) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 8120901717) (lf 3391797)) (node (node (lf 100066162573446) (lf 1157533965012746248) (lf 100066162573446) (lf 100066162573446)) (node (lf 8523341855) (lf 9076870019049658892302) (lf 8523341855) (lf 8523341855)) (lf 1777873) (lf 9371864802941729341456)) (node (node (lf 30239724216359) (lf 747687708901818404) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 8781695104366632828964) (lf 57729259986953) (lf 57729259986953)) (lf 61580100878382) (lf 9371909852132142661672))) (node (node (node (lf 39585103151113) (lf 8855364995867386429492) (lf 39585103151113) (lf 39585103151113)) (node (lf 61026049777679) (lf 6125057697579801018376) (lf 61026049777679) (lf 61026049777679)) (lf 7583965261) (lf 8456454202)) (node (node (lf 96216999387271) (lf 9298239989218691383372) (lf 96216999387271) (lf 96216999387271)) (node (lf 16577454263) (lf 9003083041655174840332) (lf 16577454263) (lf 16577454263)) (lf 121510733439179) (lf 3375457)) (node (node (lf 14698373279) (lf 1157518572118163468) (lf 14698373279) (lf 14698373279)) (node (lf 2105535) (lf 1107976775717404692) (lf 2105535) (lf 2105535)) (lf 16040927463) (lf 7600842270470639566876)) (node (node (lf 1035927981531652230) (lf 1157536166049300518) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560262142083443769480) (lf 8560199068592405823526) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7584211049) (lf 9371765739143089799212))) (node (node (node (lf 7379454313395251101828) (lf 9298239977124063477814) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8781442908838841073806) (lf 9002776794681489833992) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 6107619411) (lf 1056881)) (node (node (lf 44531361898509) (lf 9372026969911710318676) (lf 44531361898509) (lf 44531361898509)) (node (lf 16711622837) (lf 7748371179367729233934) (lf 16711622837) (lf 16711622837)) (lf 14832804045) (lf 3416479)) (node (node (lf 10551960982613844549646) (lf 747686058359308302) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 14295834757) (lf 1107996566926999572) (lf 14295834757) (lf 14295834757)) (lf 65978214719560) (lf 8855211866882985787432)) (node (node (lf 128104447402121) (lf 1071950180607967274) (lf 128104447402121) (lf 128104447402121)) (node (lf 129207314768011) (lf 8781541985277836836906) (lf 129207314768011) (lf 129207314768011)) (lf 65978550091828) (lf 9150548925446248644652))) (node (node (node (lf 42333143965709) (lf 9150666026733141884986) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686313) (lf 747674506507747340) (lf 11879686313) (lf 11879686313)) (lf 65427317907539) (lf 3408153)) (node (node (lf 5704458261) (lf 9298276037806919712880) (lf 5704458261) (lf 5704458261)) (node (lf 12685107381) (lf 8560054940210190172174) (lf 12685107381) (lf 12685107381)) (lf 14967038159) (lf 8043537100045640073232)) (node (node (lf 3489988645) (lf 1107974028549603342) (lf 3489988645) (lf 3489988645)) (node (lf 5772001351) (lf 7453250307880231714852) (lf 5772001351) (lf 5772001351)) (lf 130857655943338) (lf 9371783751342576058408)) (node (node (lf 3892690987) (lf 1157560357721391178) (lf 3892690987) (lf 3892690987)) (node (lf 990906280989769868) (lf 9076897056040585953322) (lf 990906280989769868) (lf 990906280989769868)) (lf 69277286588502) (lf 9371765740242601426990)))) (node (node (node (node (lf 1171591) (lf 8855419035764380090414) (lf 1171591) (lf 1171591)) (node (lf 97318390243469) (lf 8559928836122088685576) (lf 97318390243469) (lf 97318390243469)) (lf 122609439662223) (lf 136905775456441)) (node (node (lf 7527046286980976582794) (lf 9298276015816687157320) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16443220149) (lf 7748398199865981878284) (lf 16443220149) (lf 16443220149)) (lf 14564384969) (lf 3440961)) (node (node (lf 117659959279750) (lf 1071945231127920648) (lf 117659959279750) (lf 117659959279750)) (node (lf 17114325179) (lf 909817289648668692) (lf 17114325179) (lf 17114325179)) (lf 1712289) (lf 9298275985030361579536)) (node (node (lf 3624255527) (lf 1157533966891794468) (lf 3624255527) (lf 3624255527)) (node (lf 14027399367) (lf 7748398214159633039398) (lf 14027399367) (lf 14027399367)) (lf 132507192090799) (lf 9298239969427482083368))) (node (node (node (lf 84122371432581) (lf 8855337975369133785142) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403519221931) (lf 7748371176069194350600) (lf 131403519221931) (lf 131403519221931)) (lf 7583965201) (lf 8389566525)) (node (node (lf 113811198697611) (lf 9372081008709192351820) (lf 113811198697611) (lf 113811198697611)) (node (lf 135802505322663) (lf 765690004797292558) (lf 135802505322663) (lf 135802505322663)) (lf 14967070923) (lf 3539297)) (node (node (lf 119859250970780) (lf 1157536164304470028) (lf 119859250970780) (lf 119859250970780)) (node (lf 2105533) (lf 1044928579017981972) (lf 2105533) (lf 2105533)) (lf 16577847527) (lf 9150666010240467468316)) (node (node (lf 26940786663433) (lf 1071947981584711718) (lf 26940786663433) (lf 26940786663433)) (node (lf 49483258363979) (lf 8560235097389424853030) (lf 49483258363979) (lf 49483258363979)) (lf 132507192074449) (lf 7896107278036934131756))) (node (node (node (lf 9597722763) (lf 7896107285733515526202) (lf 9597722763) (lf 9597722763)) (node (lf 3288719405) (lf 8781541966586139164680) (lf 3288719405) (lf 3288719405)) (lf 14631469267) (lf 2105585)) (node (node (lf 82209907429036952849072140) (lf 9371927891819419615318) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1531963) (lf 9076536752677232869390) (lf 1531963) (lf 1531963)) (lf 14832738461) (lf 5829873768000938803216)) (node (node (lf 1318945) (lf 891801246435426318) (lf 1318945) (lf 1318945)) (node (lf 15369609349) (lf 1108000964973576212) (lf 15369609349) (lf 15369609349)) (lf 128108608430249) (lf 8855220874082240544808)) (node (node (lf 128105521160357) (lf 1157560355573907498) (lf 128105521160357) (lf 128105521160357)) (node (lf 1053962173263995018) (lf 8560199070791429079082) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 139104664330421) (lf 9298140892434703007788))) (node (node (node (lf 41784394874893) (lf 9372062984415078187066) (lf 41784394874893) (lf 41784394874893)) (node (lf 16174686377) (lf 945832893064839180) (lf 16174686377) (lf 16174686377)) (lf 14564384967) (lf 3522841)) (node (node (lf 46731190542357) (lf 141296371245064) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058221) (lf 7453376396575170412558) (lf 12685058221) (lf 12685058221)) (lf 14966972575) (lf 9297933711458680799248)) (node (node (lf 125905692598437) (lf 91270269943828) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 7453376408669798318116) (lf 127008023060679) (lf 127008023060679)) (lf 8389238829) (lf 8855337967672552390696)) (node (node (lf 102815948431499) (lf 1071984265468428392) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028197556239) (lf 9002920943954426413126) (lf 61028197556239) (lf 61028197556239)) (lf 135805189939383) (lf 9150485876150976970798))))) (node (node (node (node (node (lf 9262121092) (lf 9371864819434403758126) (lf 9262121092) (lf 9262121092)) (node (lf 1053944579064422538) (lf 1157560360137310318) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131405666967755) (lf 9076743949046417866822) (lf 131405666967755) (lf 131405666967755)) (lf 1144050110474928310)) (node (node (lf 86321394720901) (lf 7896134315027861192776) (lf 86321394720901) (lf 86321394720901)) (node (lf 1523892) (lf 7305649320498383061004) (lf 1523892) (lf 1523892)) (lf 14430134471) (lf 3408159)) (node (node (lf 12282175623) (lf 1157502079175065608) (lf 12282175623) (lf 12282175623)) (node (lf 4228341815) (lf 9076689875064563744782) (lf 4228341815) (lf 4228341815)) (lf 1827025) (lf 7822203192758487072784)) (node (node (lf 125906229502117) (lf 141300800765972) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044231) (lf 7748542328248197529636) (lf 127008023044231) (lf 127008023044231)) (lf 1957999) (lf 9371864816135868874792))) (node (node (node (lf 13356032135) (lf 9372026949020989390894) (lf 13356032135) (lf 13356032135)) (node (lf 846773498580074636) (lf 891787497707831304) (lf 846773498580074636) (lf 846773498580074636)) (lf 8781587041621250719886) (lf 8523849819)) (node (node (lf 43432789811215) (lf 9371873843126332932172) (lf 43432789811215) (lf 43432789811215)) (node (lf 1396180759832100919) (lf 7453376395475658784780) (lf 1396180759832100919) (lf 1396180759832100919)) (lf 14564368537) (lf 3375433)) (node (node (lf 84628054252200188107194376) (lf 1157503178955145228) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516153) (lf 765703198936973332) (lf 516153) (lf 516153)) (lf 15705358564) (lf 9371864807339775852568)) (node (node (lf 127004935774343) (lf 1157559255659610148) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107668906183) (lf 7453376409769309945894) (lf 128107668906183) (lf 128107668906183)) (lf 9372026984762366017742) (lf 7527055302971760164908))) (node (node (node (lf 110512261111941) (lf 7896134305132256542774) (lf 110512261111941) (lf 110512261111941)) (node (lf 105015105904783) (lf 7748380183268449107976) (lf 105015105904783) (lf 105015105904783)) (lf 14027432137) (lf 8523735135)) (node (node (lf 7600842263877932630150) (lf 9371927887421373104206) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639513) (lf 1071934784021889038) (lf 8120639513) (lf 8120639513)) (lf 8389369941) (lf 3539313)) (node (node (lf 85837127663781805736230924) (lf 1157555955514064908) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105521) (lf 945864778902454292) (lf 2105521) (lf 2105521)) (lf 15503777959) (lf 9371729702649489375262)) (node (node (lf 101716168335525) (lf 891806195512819754) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410416455883) (lf 9003056034351061729318) (lf 120410416455883) (lf 120410416455883)) (lf 1153054011328954544) (lf 9298077842039919706156))) (node (node (node (lf 11476787339) (lf 8855364999165921312826) (lf 11476787339) (lf 11476787339)) (node (lf 3288670225) (lf 6051171644292049518604) (lf 3288670225) (lf 3288670225)) (lf 14564368595) (lf 3383707)) (node (node (lf 6493974569610265067656) (lf 9372062999808240975958) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12819325099) (lf 8560036925811680657422) (lf 12819325099) (lf 12819325099)) (lf 8523604055) (lf 6198817656675055681552)) (node (node (lf 1319071) (lf 945844441963970574) (lf 1319071) (lf 1319071)) (node (lf 125358554284164) (lf 7453232293481722200100) (lf 125358554284164) (lf 125358554284164)) (lf 8855486620552901755048) (lf 9150404808059149271080)) (node (node (lf 8560118009301034107016) (lf 1157555959406379078) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5167996941) (lf 8781596028473365381162) (lf 5167996941) (lf 5167996941)) (lf 1135041811574325428) (lf 9298276000423524368428)))) (node (node (node (node (lf 11074117765) (lf 8855364992568851546158) (lf 11074117765) (lf 11074117765)) (node (lf 3020251149) (lf 7748263089678137262088) (lf 3020251149) (lf 3020251149)) (node (lf 131405666967695) (lf 8781596046065551425610) (lf 131405666967695) (lf 131405666967695)) (lf 113643749955258445950943320)) (node (node (lf 112711552868493) (lf 9371873840927309676616) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325524299797) (lf 7748380185467472363532) (lf 64325524299797) (lf 64325524299797)) (lf 16577650887) (lf 3457321)) (node (node (lf 14429708423) (lf 747686057956655112) (lf 14429708423) (lf 14429708423)) (node (lf 4228309023) (lf 8560235084195285319694) (lf 4228309023) (lf 4228309023)) (lf 1810641) (lf 7896107262643771342864)) (node (node (lf 1026919682362613892) (lf 141303619682324) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1035945575462789254) (lf 8560235096289913225252) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 69826438094895) (lf 8855392010868080934952))) (node (node (node (lf 40134926016521) (lf 9371765743541136310324) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049810471) (lf 1071931485487005704) (lf 61026049810471) (lf 61026049810471)) (lf 7583965263) (lf 8456732762)) (node (node (lf 42884040736783) (lf 8855419052257054507084) (lf 42884040736783) (lf 42884040736783)) (node (lf 135802102669479) (lf 9002902897670079692812) (lf 135802102669479) (lf 135802102669479)) (lf 1794139) (lf 3539273)) (node (node (lf 14698373277) (lf 747686058225090572) (lf 14698373277) (lf 14698373277)) (node (lf 1564857) (lf 1044926379994693652) (lf 1564857) (lf 1564857)) (lf 2007269) (lf 7600770212876601507868)) (node (node (lf 1035927981531660455) (lf 891803996489564198) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 15638143177) (lf 9002902911963730853926) (lf 15638143177) (lf 15638143177)) (lf 9372026984762097385646) (lf 9297942734051098345516))) (node (node (node (lf 110512261243017) (lf 9371900852629469298742) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403384938639) (lf 7453250292487068925960) (lf 131403384938639) (lf 131403384938639)) (lf 14027399313) (lf 1153061708313116862)) (node (node (lf 1187857) (lf 9298276019115222040654) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 6272631653468280750094) (lf 16711622839) (lf 16711622839)) (lf 14832853197) (lf 3473785)) (node (node (lf 1288063580436160526) (lf 141296773791758) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 15369609417) (lf 945866977925742612) (lf 15369609417) (lf 15369609417)) (lf 66528037642281) (lf 9298239963929923944478)) (node (node (lf 128104984289447) (lf 945849391041364010) (lf 128104984289447) (lf 128104984289447)) (node (lf 120410282221707) (lf 7453376411968333201450) (lf 120410282221707) (lf 120410282221707)) (lf 66528305913909) (lf 9371873825534146887724))) (node (node (node (lf 13624500363) (lf 9371909862027747311674) (lf 13624500363) (lf 13624500363)) (node (lf 11879702697) (lf 7748272099076415275020) (lf 11879702697) (lf 11879702697)) (lf 16443482325) (lf 3522833)) (node (node (lf 679957) (lf 9372026973210245202010) (lf 679957) (lf 679957)) (node (lf 8389107765) (lf 7305676343195658960910) (lf 8389107765) (lf 8389107765)) (lf 14967070927) (lf 7895918111459421437968)) (node (node (lf 1351717) (lf 1071945231530573838) (lf 1351717) (lf 1351717)) (node (lf 47284235075655) (lf 9002758795676143108132) (lf 47284235075655) (lf 47284235075655)) (lf 16040943819) (lf 8855274917277769089064)) (node (node (lf 31888924573739) (lf 1157552661139882058) (lf 31888924573739) (lf 31888924573739)) (node (lf 13758980237) (lf 9003056036550084984874) (lf 13758980237) (lf 13758980237)) (lf 69827109511223) (lf 7600878309163263246382)))) (node (node (node (node (lf 1122439) (lf 8855401021365870575662) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 7305550239107557474312) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609439694991) (lf 9003083080138081812562) (lf 122609439694991) (lf 122609439694991)) (lf 113643749955257345633878072)) (node (node (lf 6346382602072256233604) (lf 9371909869724328706120) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416622757) (lf 9076545758776975998988) (lf 12416622757) (lf 12416622757)) (lf 8120901705) (lf 3424565)) (node (node (lf 117658348617862) (lf 909815644542287880) (lf 117658348617862) (lf 117658348617862)) (node (lf 12819325111) (lf 747687700647411732) (lf 12819325111) (lf 12819325111)) (lf 2105561) (lf 7896134284241535614992)) (node (node (lf 29689901285415) (lf 1157516374705487908) (lf 29689901285415) (lf 29689901285415)) (node (lf 12101532535098593321030) (lf 9076870031144286797860) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 69276682272814) (lf 9298140890235679752232))) (node (node (node (lf 92918464454791) (lf 9298239976024551850036) (lf 92918464454791) (lf 92918464454791)) (node (lf 61027123585039) (lf 6272631650169745866760) (lf 61027123585039) (lf 61027123585039)) (lf 5436448785) (lf 1024117)) (node (node (lf 113809185431687) (lf 9372026965513663807564) (lf 113809185431687) (lf 113809185431687)) (node (lf 1499303) (lf 9076870017950147264524) (lf 1499303) (lf 1499303)) (lf 14832853203) (lf 3408225)) (node (node (lf 14698373259) (lf 891801246301208588) (lf 14698373259) (lf 14698373259)) (node (lf 1548473) (lf 891806189405683732) (lf 1548473) (lf 1548473)) (lf 16577798375) (lf 7895990175650529263644)) (node (node (lf 1384489) (lf 945847192018108454) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 8781559997477323096102) (lf 1663051) (lf 1663051)) (lf 7584211025) (lf 8043618180232095678508))) (node (node (node (lf 7379454317793297612932) (lf 9372026953419035902006) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8781505959783715651726) (lf 9076563770976462258184) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 49483795300435) (lf 2105599)) (node (node (lf 26939175854089) (lf 9372081013107238862932) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416524441) (lf 8560027918612425900046) (lf 12416524441) (lf 12416524441)) (lf 16980353237) (lf 3383707)) (node (node (lf 1302671) (lf 1157516373229092878) (lf 1302671) (lf 1302671)) (node (lf 15369576581) (lf 1044950569250865172) (lf 15369576581) (lf 15369576581)) (lf 65978214719528) (lf 7379481348182792060968)) (node (node (lf 97318121808009) (lf 1157555957527330858) (lf 97318121808009) (lf 97318121808009)) (node (lf 1053962173398221003) (lf 9002902914162754109482) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 68177573347380) (lf 9298122878036193493036))) (node (node (node (lf 42334217707533) (lf 9298239979323086733370) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686289) (lf 765688905285664780) (lf 11879686289) (lf 11879686289)) (lf 65426781003847) (lf 3424537)) (node (node (lf 5704491029) (lf 9372063014101892137072) (lf 5704491029) (lf 5704491029)) (node (lf 12685107373) (lf 8781415869095107444750) (lf 12685107373) (lf 12685107373)) (lf 17114587351) (lf 6420241635954756255760)) (node (node (lf 3490021413) (lf 1157560353694859278) (lf 3490021413) (lf 3490021413)) (node (lf 118211393167559) (lf 7748398213060121411620) (lf 118211393167559) (lf 118211393167559)) (lf 8389533773) (lf 7527172394363048755240)) (node (node (lf 102816082665643) (lf 1157552661676752978) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 7748542346939895201862) (lf 1695823) (lf 1695823)) (lf 69277286588470) (lf 7600896323561772761134)))) (node (node (node (node (lf 11208351879) (lf 9298140893534214635566) (lf 11208351879) (lf 11208351879)) (node (lf 103915460010125) (lf 8781289765007005958152) (lf 103915460010125) (lf 103915460010125)) (lf 131405532684431) (lf 136905641238745)) (node (node (lf 7527046286980775231620) (lf 9372062992111659581512) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16443154597) (lf 8560054939110678544396) (lf 16443154597) (lf 16443154597)) (lf 16711885015) (lf 3473729)) (node (node (lf 1253401) (lf 1157555955245629448) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 1044925280483049492) (lf 12819292335) (lf 12819292335)) (lf 9445732885817342951584) (lf 9372080975723843518480)) (node (node (lf 100617059377319) (lf 1157536165915082788) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564270279) (lf 8560054953404329705510) (lf 14564270279) (lf 14564270279)) (lf 132507191861423) (lf 9372026945722454507560))) (node (node (node (lf 92918464454789) (lf 9150485880549023481910) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318524477583) (lf 8781388844198808289288) (lf 97318524477583) (lf 97318524477583)) (lf 14027448525) (lf 1153060609204125884)) (node (node (lf 113811198697607) (lf 8855392031758801862734) (lf 113811198697607) (lf 113811198697607)) (node (lf 16577388711) (lf 891790796242714638) (lf 16577388711) (lf 16577388711)) (lf 14698569931) (lf 3441009)) (node (node (lf 119859250954378) (lf 945844441829752844) (lf 119859250954378) (lf 119859250954378)) (node (lf 1515697) (lf 1071950177184858132) (lf 1515697) (lf 1515697)) (lf 16040911047) (lf 9298239962830412316700)) (node (node (lf 57727112241161) (lf 1157555957258895398) (lf 57727112241161) (lf 57727112241161)) (node (lf 5235114059) (lf 8781596026274342125606) (lf 5235114059) (lf 5235114059)) (lf 132507192074417) (lf 7600977387255553949740))) (node (node (node (lf 1155211) (lf 8855337977568157040698) (lf 1155211) (lf 1155211)) (node (lf 3288719401) (lf 8781559980984648679432) (lf 3288719401) (lf 3288719401)) (lf 14631485651) (lf 3416479)) (node (node (lf 82209907429036952849072136) (lf 9150666042126304673878) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228341803) (lf 6272640660667535507470) (lf 4228341803) (lf 4228341803)) (lf 6376087639) (lf 6198808649475800924176)) (node (node (lf 270367) (lf 1157533965415399438) (lf 270367) (lf 270367)) (node (lf 15369674885) (lf 1071984262045827092) (lf 15369674885) (lf 15369674885)) (lf 132506789388489) (lf 9150368779262130241576)) (node (node (lf 128104447385737) (lf 909835987185123398) (lf 128104447385737) (lf 128104447385737)) (node (lf 1053962173398212746) (lf 8781559999676346351658) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1135043461982748884) (lf 9371927868729675431980))) (node (node (node (lf 95117487743115) (lf 8855355999663247949896) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686353) (lf 1044912086343385100) (lf 16174686353) (lf 16174686353)) (lf 16577667287) (lf 3375389)) (node (node (lf 46732801155093) (lf 141298653020193) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058205) (lf 7748524301755060109326) (lf 12685058205) (lf 12685058205)) (lf 778329) (lf 6715398548333900709904)) (node (node (lf 99517145063557) (lf 141298384551956) (lf 99517145063557) (lf 99517145063557)) (node (lf 118210990497927) (lf 7748524313849688014884) (lf 118210990497927) (lf 118210990497927)) (lf 8322416716) (lf 9150485872852442087464)) (node (node (lf 129205167038635) (lf 1157555961688080488) (lf 129205167038635) (lf 129205167038635)) (node (lf 61029271330887) (lf 9076707920249398837318) (lf 61029271330887) (lf 61029271330887)) (lf 1144050661371723990) (lf 9298059828740921819182))))))
set_option maxRecDepth 524288 in
private def p26312 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3413580e08bd301c432b865d10ae196c42c84c71082153424b865910b617a42bb870d011e21123daccdd000d025632b865d10ae196442d865b10b2131c420854d0aee21142bc87b50b92125c28b8349068633b4038808f012a021438687390bd20b1c6774ced8cae197442b865b10b2131c420854d1316196442d8577108a15e43da851b0a2e14441a4834706860cf4113822507ea052c037873919da33be3928c75025533b60b786570cba215c32d8859098e21042a684970ca20b1c07d8617105e1b3c0bc86630ed21a3c13480310385339e2bc87b499cb0d9c646852f1401131e32b865d10ae196442d84c719d5338e32d86590a5e177a490cc6f01d5131e32b865d10ae131c3b489210052196442d851706920d0c2bc8ce50f69213e01280068bd3196432b885b05e6132c0b2865b10b2194430b8cf70d91131e32b865d10ae196442d85790f6a338c49080290cb6216432885170a220d241a1833d069a213c2e58495098e17a42a586170d92197c359846502561c9407e8ce68bd3196432b885b069a213c32d88590b960d441a7865d10ae248401485790f6a146c28b834706860cf41da81e703ca009c0bc8547036a17a450085b5140a091467a82249243195c32d88590cba215c32c885b068e0d0c676854b0a9e1da467781e70af215dc29987b5108a05e41a6882f0bd217344904cef8cae33bc42286570cba215c32c857710b533be32b865d10ae196c42c8ced0a9e1da4026870d009e1c94023803b19e233bc28d851119f60fd467fc06d000d33f60bc822699f7195c32e8857087a196c42c849902c601c467cc0e119e719ac33086778cee0492676cce319da33ca67bc65f0d020512671c6570cb6216428b834906860b1c6788ce299eb02140034cf38cae196c42c884f0cb2216c2e58cf31236248429485de99e7195c32d8859109e125432c885b0b96194430b86cf0cc61a3c36586610cd6197442b8577108a15e43da8347067a33bc6748227069e0ecc0b78a01038617a40bc876899d301c4047870d02ca33a2678c2c5058e1da4027872499df09a41358769009a1c32676c6570cba215c32c885b069a33ae2bb884499d310f40704ce78e7202540a54ce599c21c340158ce382561c92670c51b06920d1c04780ec99af0d342ef484d8076011c00345af80ca30d22d6c5af0a4a16b23fac6570a36142466f8cd7002633843fa800713d201940368973084a27cc1fd884c99c3263c32b833d0a220d240a5873919ba03cc3924cdf85d60a2266ec51706920d0c00b812a8feb195c288834906860cf40a587390fea001c00982a319ae3366175828299af27644a48657068e0cf466c89a68feb252432b851b06920d1c19e87f500d601942a380e919ae06cc38681c900e608843da4cdb80d6001a66cc22104161ed23fac9c10cae0d1c19a806b00ca27644b98251045a1fd266bc9730cae146c1a48347124203ac068870c99ab14c461c4cd380ca0502668c53f0721333e0ab813a999b017c0034ccb800614441a4833d02763326043814a998f0d1c19a802700420942662c347066a008c00e82509987121c1c84cc1804a0e4265fc065000d32f614881769977263407789f8997309d40bc8ca6992f09d40bc81e089bf194c24984df0a010c36249865305820c342f8832b0c2a325c34e4c9d8a12195c64e4cb780be026a65ac26d0449324e18c8c929967128c2384cb1888213bc4bd8ca10a3e0f1c25183688b8f197422685c6995f06840f04cad8cba171a4bdc4cd099e0da24bcc97b12f20d2a655c5710b5132a62da859499431104650851e994f07840f38ca58a7606d2651c17903cd32861cf8424993f0dec0034c9d884a10ac2b785a8993715d42934c9980be025a35ec6650d79325e33086ca992b140434086d50d6d324e0fb81a104a1324636a8694991f079401383b4991b14ac1b34c8b85620a22644c27505fa05e4495c92d12560d2a34bc27505fa05e41104683828e0a5434186cd0d2d321e29d8526935726ac4d6834a990b14f42934c838a66149a34fc57307bd195632a85bb06561b04361869e99030e841c44c7f8cba196432b88d30b16232a63ec6590f5e201263dc22f046a256a63cc65d0cb2195c41688270aee201a63bc347066a15bc2b9825298eb005c6304771868e0cf40098011044d1dbe28d8349068e023c074476b8cba196c3b8876b0a9a1dba639c22903e931c611681f498df01746284c5f8cba196c62f4c6d890e009408e4c6b80160632634c3fb0789319e32e865b0ac631961c9837098c714d42b14c61801a001a429c65d0cb615442a9885298bf15442a988de98bb00346184c5b80220fbc1b44c59802e001a62bc3a10ac5315611781f098a708d40ce4c518022001a627c3e70785313623585de989700e40754c4981c6005402e80c6988f17cc4154c458576180a61cc65b0cb20a7c2f047af8cba196461c87ae9887267c0dd89ee988330ec1444c3f8cb6195c24285fe987b06dc0cc4c3b854a067261cc65d0cb215ec2be88248f5f1ebc2bb87ac986f017461ac01d000d30ce004805d186300540034c2f841a2692616c05d000d30ae10681769853196c32c87ed102217344094c27890e117a612c57b0afa23b2611c65d0cae09142d44c21845e07d260fc22f033930764e981bb1335306e1fc83c4983310e413485510b75) (q (ReplayFast.packedGroup 6 0x41c0034833811a195c32e88b70cb222f42bc87c9067a0d1c1118343054620be17582868e73146c1a48347068600dc39c81e0820f196c32b88bb058e0b0439381070109201e01180068f0f0ecc1b2473b8cba196c29d81d50ac91a760338c3083f7023432b8659117a197445b8347067a07ec4534309807e01042b541fb83f61a342a5808d0cb6195c45d8659117a197445b86510a2e0d241a18071001220bc47e812b0af21c9c3e48499058e022430b87150da609ac21e80e10cca19ba0fdc6570cb222f432e88b71922210432d865711760d241a180290a2e32440958727058e12640b1868d068e023442c878703c214ec32c88bd0cba22dc135802d110a15842bc87c901221cec17981fb10660a542e680fb131d07ee19e8347011a088c346854b0cae196c45d865106860a8c2e486170a4e1b2c0fd81ff0cc2201c432869d06120caa648c347011a195c32c88bd0cba22dc19e88a7844e33a242cc0290cae146c28b8349068e0d0c42c80ed114d216632b80290cb222f432e88b70a2e0d241a1812b0e4e00ac420c715011233a2346c08d068e0cf442c82270022196c32b88bb0cba22dc34687870a9e02344d188590ada001c01189bb0372005c48d468f8056246a346c08d10b215b419e8347044e0bbe1a181e703c6006411bc009000d023632b8659117a197445b8ce919aa02320c3c2dd03e5023632b8659117a18dc1778187046e086c32d86571176197445b808d0f0e153c50089050aca14d442042ef8cb6195c45d865d116e02343c3854f046e003c32c88bd1066063c2e685310a5a2802046c16f0cae196c45d8659117a197445b8651011a221424b854d0af21f240bc88330b9a0bbc16186170d1e1b2214ac65b0cb21782046c6570cb222f432e88b70d1a195c046804f0e4e196c45d8659117a173414a408d846e003c32b865b1176196445e851b06920d1c04685cd106605e402f809b000e1da600e80ea8d07146c1a483470142027c02e80ea811b08dc007807102de196c32b88bb0cb222f428d851706920d1c1a18c910e2a03ac02e808d0e76027c26582f302f220cc161868301f61da2341c1610d05023611b86570cb222f432e88b7011a33a2648c237001e033c6488179196d324632b851706920d0c4198769052b196c32b88bb0586196445e82ef046e003c0b7849900be0a54347c65f0d2a0a4a14ac65b0cae22ec16186510d92185c2a58c8f000d08de0b7865b0cae22ec32c88bd0cba22dc28d85170a220d241a38343067a08dc2a5854d0a9e22143c3830d0e2a1a3c0b28859044a05e441982ef02961cec14a83b503ca04ac2a38727184603ec2da898c852b0b0c014804f0e4e126407d8127052a324433a4c238ae2308a647c51b0a2e0d1c1a1803b191d339e01381e490b3195c32e88b70cb233a445e468f8cae196c45d865d116e08dc2a787870cb222f42e6868d99d620ca186c51b06920d1c02680ec846f0c3432b8659117a18dc673865d0a5a196c2b285350cae22ec3c382c50ad624140b786570cb222f419e85110692052c39d82f302c2145c1a1868f0e2a08dc0148858846f197432b88b7087a09a43288347066a070c34686610cd61a7435f80df065616ec051823704b231e2347c65d0cae22dc134865b1176194428d8349068e03b4014804b03861c9c34784990cc61b3c30b430d8cae0c344198659117a197445b8ceb82f233a62bc87c8920b14b432e865b0a76072c2b2430d8cb619641458ce70a5a178432b8659117a196c45d82c305de17341458ce70a5a05bc32882930d2a197c3648617092e2214009818f0aba196c32b88bb0cb222f42e6890505de339c296865d116e146c1a483470aca158c0db81df03960e4c07689c10e2a06640cd826b061a0dcc1d089e899cf195c32c88bd19aa338631b8a00914f1c5442cc02b0ed1215e0328845803e001a420ca0513b2195c1a3833504a627041178806905f196c32b88bb0cb222f41a1833d0b92173415188328feb201c05488a68ed304ac3934739803e03aa392c347067a1c940c28009044d1c9628d8349068e0cf4003856d02f2015403f80e900ce08922b6c347067a089c03082228ad715b4290856a8e1b185c1cd86cf0d571b0c35544c7802607f600681e6812b0d1c1a181e303ca023e0058c30810b197432c865710b6215c67386570cba215c32c885b19d6195c32d8859010a1c941638163098e210424b865d10ae02540fe808f0e1a09ac6798ce883fb025432b865b10b2196442d81fd0b9a20bc0428725058e197442b84c71082153424b8439068e0cf4113816f02f20e6c3b486af04d2070c332869083fb195c32d8859010a1c94163865d10ae131c420854d092e10e432c885b0ca2185c2bb86cf108a198c355839b012b195c0428725098e2104014802d19c21c32042c6570cba215c32c885b012a07f42bb88450e7233743b88007010a1fd20fec739012a131c32b865b10b2196442d834706860cf42e6882f05461dc429987b505120d9404281fd04491ce632b865d10ae1964673885a8bd3077c0c640958cae197442b865910b6339c04a85290cb6196432e84c70ac6178429d856d0b92195c1a38343067a325c0bc80290446089c03080090bd21ed439245e980e2195c32e88570cb6216426388410a9a125c21c8651058e185c36586610bd2058c3358739011a) (ReplayFast.packedGroup 6 0x226c06b81790fca0d342be808c81af19441a38343067a0a8c0f385c90a96185a06ac6c901b2195c32d865d11ee194428d8349068e035c471849301b61c6c0768cf30092012c3cf856b058a250c06a861481b7195c32d865d11ee035c47180db058a04043cf40db8cae1974069883901ae238c34d81610cb2195c32e88f905e61944364865b11ee124c06d832b0d6e145c1a48343067a04ac080810500161aa415185c90c2d041666e83490686145c09580cf00aa001c32b865b0cba23dc249865911f2132c0b080d90ca2146c28481050ea213a41888501104e10dc2188c91119a02f41e583a30849041632e865702060214183813110f104061a483430a2e04ac66e86570cb6197447b84930d6e196447c84cb02c219440278043113610ec28084df09d223bc3a88133000d036e06c865d0cae145c1a4834304ce0994130879f0fca209c34b81f90256010c3da40d78cae197434d865911f20bcc0b0865b11ee1944082810b02121d4404282c1061e0cac32b865d01a620e4343816101b2146c28b8349068e0d0c09580d70e3603a4051814e81af036432e865704ce0994130879f0fca209c021869703f2001a069c69b0d0e19d432c86570cba23e4179816101b2196c47b86510a360d241a382c319e21ca406d84ff0926238c082810b0ea20214187832b02aa028c074871b01ae197432b832901a60554082875081af195c32e865b11ee036c24b889b0926238c27f867519e21ca4161869b0d0e196447c82f302c20364328810502161d44042830f0656055413380d70f3e013c48340db8cae197432d88f70cea33c439482c30cb223e42e6828b0d9219a40b080d90ca2145c1a483430c2e0e64080812b19ba235401486a9000e0544679871b110a252406d80e0910b036432e8657086e10ec6488221869a226a06dc02901b2197432b8347067a0cd4133826504c21e7c3f28827009e07e444d82210876221406d80a304a133ce024804b0e7105461a486570cba196c47b867519e21ca4161865911f2173432886c90c261a6c34382f302c2036428d834701aa238c082810b0ea20214187814f0656028c0698cf281ab1adc34386590cae197447c84cb02c2036432d88f70ca2146c1a483470be20214081875109d214040a880a301aa33ce074871a8733195c32d865d11ee0b0c32c88f90b9a194436486130c2e19d467887290516145c1a4834319e604ac4c783990d53011402187388733196432d85e306920d0c28b812b005217ac35b86a90cae197447c84cb02c223dc32885090a5e11ac4c48cf5069a226c39c80490e3610ec280839908ea0dac24888e299eb195c32e808d06ca01d4025871a99e703644944cf18586058424c80fb024533be32d86570a8a0afa676c65b0cae1802626c65b0cb23132675c51b06920d1c05c80ea81b3017c06c8c50995f041c0464cab8a56158a34cc65d0cae14fc6554663883e16b2264c65d0cae0d1c19a80a3045a094441340d981b2007428d8349068e005c07540d9802e03621ffc65d0cae146c64e85ac81b3036432b865d0e361a64394851b068e0d0c01284c9113600b421d801d0cc619b40f281a1034e32741ff466d8cba196c32b8347068614d42b185230a5a32bc2d446639216245432e86570a361424215891f08022332264c01d0cba0364012851b191e157400280010a120d1c1a1833519d60ffc2128c9d07de0684128809b043607821ffc0d90cae197438d865b11ee1a64394849902c601c432c88f90ca2233433b88270b5a02a4130897112be03741ff83f90cda258c33183ef0d72023426485008cef197432b8347066a068412882590cc315c42d340d98cae197438d800500021a64394816300e21e7c0158267002e07ec33b86610cd6038406c84310146233464f8cea8cef00ac32b865b0cba23dc163849902c619da675c6570cba146c1a3834901d61c6c2848431086e23340468ce987de109234cccdd19d11996332869899d332546664ca3846226fa64ac51706920d0c004812a986332540a248fd8da21aec33d48bb9362272411789e6908b01a4422402f8aa200ba45bc65d0cae150412785a88feb278c4f783f913fd0afe15f8600828f0bcc0a347398cba195c39c854d0fe91ce632e86570e72226a453c3470686328a347c54f0d1d1ad636b86848ccf140435a86670d0a054a442c1c90f911a3632d8657091e17fa03fc07f000d041e32e86590cae041c34688f88e2b089c083871490cb01bc1124841801e20ce03180068adb15b400347f58aa61e7a3e4c531031d1ce62a78780805f00bc48d4727905a163446947158cb2195c32e88f9068e0cf4113868d8af61faa083c65d0cae041a0fdc65d0cb615ac32b88f70e521e7c44d85530062246a083c5770afa1f92046c1071066172464880710d1a152c046865b0cae22ec32e88b70ca2146c2848347068607ec66e872702c6126430b86cb0cc219ac35f87c90e721c54135843d01c203742dd80290146161c0f08027034210ac3fa47c983f61a344198529011a195c32e88b70cb222f42bc87c90ada0cf41a382230cb60cd42b285250a7614d42f088410502007442cc259040d210619e808d0cb2197432b88b7068e22f42bc87c919be088a0fdc08d0cae197445b8659117a15e43e4856d03f6001a083c08d0cae197445b8659117a15e43e4856d03f6))) (q (q (ReplayFast.packedGroup 6 0x14e429a81fb052a1cac02982c701c6185c21582590d96234c41686cd0b1a098c35f85ba852b017c3da41fb867a012c041865d0cb615ac0ef852f0cb2178406b8657069214440a5874303f61cac3da80490e3e1c9432c86570a3614443f58073195e24b41fa820d00de24d20fdc0830cb6196432b88a10052172447d80d30ca20b1c18840d7810600a4025854b0a5e172432c86570cb623ec069865d0ca20d24288833d00120a540a5874302c2035c450856b0872125c021803f0e561c7c163826b0c2e1b2c366866b01c201cc39287ea81af196432b833d0a220d24004814b0e86058400580290096152c2e4865b11f6034c3288347008a0104395871f058e1264135843d0c2e1b2c366866b01c201cc11387ea8107196432b865b11f60d241a1851702561cac24c82c70b92012c2a586510c2e1b4435d867b02c60494160851b0a220d1c19e830701060d34666814b01da1d0c38f8cf1005620ec3d280d7195d020e32c865705820c1c32885c90096152c1a483430a2e04ac395865b11f6048c2978511067a235c1b480fd0e86052c04181fa860f0d5467142c18cb60d0c025852f0cba0d1c2b585630a7630e40f041038102001a025c34902060cf4288804b0296049e02f8c50820b017c11b4103802e195c32c8cdd0e56196c47d80d30692146c28b83470206228464783b50f4a008434780eb0e3d012e32c86570cb623ec06983490a360d1c0258cdd0e56049c0818105114203b4647871f0d1e1e92093c0170095041632b86590096000400283490a36145c1a3810311420ed4093802101d60262081c6570cb23374395865b11f60b1c2e480d30ca20d2428d8347062200b43b4871e8097195c32c874302c2172432d88fb01a6194410a804b114210e42a6849713ee0414014831107360c9c16082c70d4e1ab442d872b0dae1aec34286d10216040c30788e90ea611d40a9410581a6196432b865b11f615341a4851b0a2e0d1c1a1812b12361cac016871f124203b2025c6570cb20c1c41d87430cb623ec06983490a2e0d0c025812b0e56041400881270d06229c3d2868f00fe1c7a093c52f0cb6196466b404b8cb2195c32d88fb00960b1416387a5009e1caa025c3a3005208542e486590cae196c47d80d30ca2012c39584990732153c3d2804d0e3e09ac21e81270c2610c445e834d11ae03f44c48329130510c60b0807519f1049e069843d04d6196432b865b11f612640b086cb0da21b3435d866b0cf60384093807501fa22f41a688d68733196432b865b11f6012c3958499005205842e486510c2e1b4435d867b0249012e1d18029042a058429785c90cb2195c32d88fb01a61944025804f0e3e1e94135843d0a9e27dc4f183290c221b2c2ef86cd069a19ac45e807501c10ca632c86570a2e14242f58477092223a2188c4390a9a125c38643078a5e196c32c828b0bc10bce29482c38a6e149a149c0d30cb2195c28d8517068e0d0c0f383b50f4a099e01788a084cb08344d14105820a04cc0fd8cae84c3121c08b41fb8a5e196c32c81fb0bbd088600683a306c908562978c4c8247058c1638499024623f430b41958cba196c1104105832a04cc0828215000d088629c8564842b061414a41fb86b6001a0cac347067a14c4113415581a6196c32b887d0a9e1dd20a7c52f0a4d041e2da80d2820b0d1c19e822681b714fc2d340d9832a26ea069c65d0cae14441a4833d01b2034c0a5874081af0d1c19e8cfc81ab002c00340d3820a0354069865f01b2197432b851b0a220d1c1a1833d066a089c1fa87e5020e24ac106893500de31d406b80db04422352083c6570cba036419e834701aa089c3f285110a3604141fa834900e6083c109871b133603b40378c74820b035406c8347067a1c5404640d5820a035400580d30cbe1acc32c86570cba23e426580d90cb623dc28d8511068e0cf408383f5069a14cc46a85cb092a119407e8729009e31d4432818c820f197432b865911f218dc06a8105011a002c32b865d01b2146c1a48347067a041c112814f00ea1c6c074803902a3019c003414f81b233544a441478a660d9a099c51b0a220d1c19e806b00da042611283f5195d04160b780d30cbe1a5432c86570cba23e4179865b11ee042408288390b9a0b0c149410981aa002c06c851b06920d1c00b8055197e03a2082c0d5001605bc069865f0d26195c32e80d902f207243f28109002a041c6488105000d042632c86570cba23e417980d90a360d241a380e90e3601cc1328931042a249c0f484c8820b036428d851100d20fd2080c069000d035632e865701a6197c06b88d50d02040406a86570cba0d241a1851702561ca407d88390a360d1c06c80ed0e36226c0fd80db02f201cc3f241018cae197428d834706920364076871b0cb223e42658161028e01d4648834d1136195c32e851b068e0d2406c80ed0e36145c1a1812b121a00b439440d78cae1974359865911f2132c32d88f70b961254232865d0cae145c1a4834301fa035a06dc6570cba146c1a3834901b203b438d85170686241c01680d782561ca206ac6570cba146c1a3834901b203b438d80d30cbe1a0432c88f905e6132c0b0834d011a01d40a240d38cb2195c32e88f902c2036432d88f70a360d241a386750d92034c41c80d50e5212641638125024600a407e80ed11aa1c6c015802d0f3e) (ReplayFast.packedGroup 6 0x146c2888509139a0fd41f3836505820dec1bc842286f7023432e86590652228a160c9d705820fe44e9804f13910ca62c487bf0af22292193c5250a36142402d853f08490c463fc888f0b162222183c9d70c8a2772160c65d011a0d1c19a89d70b6a0fe42c789c91006151c12942958c8a205202dc65d0cae0d1c19a85ad0b4e1504128405980b6000402c42938fe6311c40c4197832e164c2a785f684d70acc144831b0229099e22384cf0a3d098e22780e883f7177426b863e83f305a40a541c384ee08920cac00d0a561e1a0b1c5030a0e0fd2099c49d09ea110428f4109803a030a07dc06307b101264ff822f137500b6024802d0266017403380690073146c2888347067a0422016c0390cb2195c32d88fb0692146c28b8511068e0d0c19e800d0022004c0a580ed054604ac3a1871f10761cac07d898f121a173c01688d706aa2282099cc350091049600380150769040e1fa836281bf090c103404f8cba196c29c804b874232aa024c049009e0e84025408380c2001a025c04f0096012432c86570cb623ec06983470686020c2a787a501bb0e8c0f3404f8096196432b865b11f6034c450854d009e020e01c8a011346196432b8343067a037a027c65b0092197429c8caa8097012402586590cae0d2428d8347009e1c7c07580e900160e8c299810306c9013e027800b0106012c06e40e18a8630fa027c04b009e035e0078ccc8107012c666404f8cae19641a483430a2e04ac395816f0092034c288833d029604943a180fd01f6235c41d8533009e01cc03a87eb117a05e41a687a5032a099a027c6590cae196c47d80d306860cd4483804f005622843d2834d191232ba024c04b0cb2195c1a4851b0a2e14441a38343067a0124075871f01c204cc095814b0e561d0c09280fd01ae235c0b1834d076a24140038083195e14d41ff81f91969068629a856482c7038432b86590a360d1c1a4804901d61c7c32d88fb01a622842a6816312da246c068894282c714cc32b86590a360d1c1a4804901d61c7c32e865b120a318c041413381c2195c32c851b068e0d2402480eb0e3e145c1a1812b0e56004c06b812592522434068894e81c3012c09340b587de018c04c404f893210f413581650a9a00b4070839b0cde1a9435740498cb2195c32d88fb01a600a4024854d0a9e22843d280b5009e0134395871f02c60b1c24c843d19f2195c32c80d30cb623ec024854d1142153c3d28047009601c406ec133000d035e01c86590cae0d242888343067a052c151874301f620ea024c0490766012405a80d30cb2195c32883490a3614241a3896d13c6037406b85bb087a10bc21a871f11a622f467480e881af012401c8a01016a00a432c86570cb623ec1a1833d0d821b1c36186a50d22035c395804f0f4a0b140e1816f01bf262c15182911075035e33c89030cb2195c32d88fb058e126409240b581a6196432b826904d61e94026871e809300a432c86570cb623ec0698651114210e424b80b50e56035c4b689e307361ab435d86c501ba16ec60c826b0f4a012438f40dd8cb2195c28d85090b0e100421588d281af195c32c80b50e56196c32e856b03aa012438f80830a6a32aa041c51b0a120d1c19a8082816b196432b865b11f6228424b80d3087200a40b182c7024a19f435286af0735012e00b804a810710ac12c80b48097009406986590cae196c47d804b1142153428d8509010625b44f180d713de10941fd88d28107195c32c851b068e0d24075871f0096197432d8509066a15ac041842b016a068412c40b58cb2195c46980d3105a163405a40d78cae196428d8347069203ac38f80d30cb623ec02588a10a9a00044b6891b05260344299836507de250a041c65d0cb619b42b5404b8cba196432b851b0a2e1424041871f00960fdc1bd842501ba005c1da8535193a020c32e865b0a36145c1a38343066a0ed429585650342078412880d701be319c48a80d11271037e000800504360fbc04d40d798ce257a025c6570cb2020c38f865d0a36145c1a3833511a6012c00b802500460ed405a8259198a14d433040b58cb2195c469865d105a16b4054897081070d2428d83471895012e32c865701a60d1c19a85870b1a20b401182588073196432b865b11f6034c32885c90096152c0418cdd0e56058c16384990c2e1b2c366866b0d7e035c03880b500721c7c135843d0b7603842c3802d005622843d2855d01ba234c33b829481bb146c284837b085500e632e865b0692146c1a380eb007200dc2b540b581ae01c432c86570cb623ec2e4808319ba1cac163804b0a96194424c86170d961b3435f866b02c6034c05180dd0e3e02d405b882d11a6098c217858d0b750376135843d01b9035e32c86570cb623ec2e4808319ba1cac163804b0a96194424c86170d961b34335816301a60d242888343067a052c3a180d70e3e09ac21e81fb0582028c00f80dd01be01cc03a802d00561fac45e88a10f4a325c1a685e28583034c32b86590106035c38f826b0ca2196c47d85c919ba1cac163804b0a96126430b86cb0d9a1afc21e85bb0b0e146c2848347066a0094011842b04b21c9a14ac58d105907ee00b808281af0d2428d834701da005407440838096020c1d980d70a5e012c041873b0a96172432c86570cb623ec069865d0ca2146c2848347066a22842b18439092e)) (q (ReplayFast.packedGroup 6 0x154c3fd46ed92e2255c117853712da18fc0cc46c3868e0cd43368253011e00e41a4851b0a2e14243768157003a0424003870d09221b0c08b470d897e332a376c0390a4a195c28d85170a1225c44ab89770856257c117864507be12fc4b4849108ee206a36bc4bf08bd13a601c8157003a13a408446d182ae0472365c65b0cae034c473854f0f291b2640c875b0a9e205a06ac2bb051100ee0f181e500760352184c2b70511022e01c85250cba196c1a4851b068e0f6c00e80c7000e022c18480ec8d8f034c01686c58aee0232336c53f0a7a023c01c85250a2e1424336841907be12fc3348491026a00e41a4851b068e007408b8007018a1b0e64a803d01d91afe32e865b0d7e214c41e854f107d1b064d4800b124519b62a085350a4a25b44ab805b07ee19b4152863f033519b629f895f0a7a25dc2a089570a6a25b432d8659050a0a2416e863f0cfa1adc34d86bf0bde1e84313866c8d7f197432d87650ece15343b146b78a7e14d434bc0390a36145c63a83b48cfb150429a8039068e0d0c0f181e502fe316231fc039037606fc4a9890b012b002c62c408f811e256c31f89d7012a14ec2a289d30d22277204ac9d7139a00e432e865b0a3614241a3833504a619f429b854313a6272421183f9012a197c34b86a68cfb275c01c89dd0c8a034c33e85390d2716d44e9467d868e0cd4129867c8c7f00e41a38343067a0cd42a089ab0c7e08a42d2801d02ae031461d84e88c7f0d1c19a8343067a15044d58535007200740ab8109000e13a4152819b00263072309c0390692144419e863e89d300e400383490a2e0d0c08a803d0255023e30984e912c627c4047853b0a8a27bc34889f48d070b74144408f8c2627c401c865d0cb60d1c19a8253136a08bc34185370a8627bc04a865f011e1d5c3ae854d0ebd1a0e30989f1136a08bc1a3833504a600e432d865713ea1914069882b0cfa14e434189ee8cfb146c284869289d3184c01c851b0a120d1c19a84e90a6e15142a1825308461a1433e46b38cb2195c40a88130d5f189c1e246978d2e162c3c588c90aa62222354c78b0f1a15343bc469b8cb6195c39c87a28cfb0d1c19a82530cba25c44b6895712be31ec1fc86178b6a203a274c6130cfa185c274869b0d5206ac347c68f05111ab632285968d5313a401c86848527196c32b82928d4f197432d8811101e15343fc469b807208a434246978cb6195c39c88d08d2b23142c588c08c2f184c33e80390a3614241a3833504a6185c29c869388461a12149c2930d2617bc2f687f08d27195c32d8293010a17c440d4685803a055c06646838a9e02543b046178c260d1c19a82530d06152401086850c2e1a3e16e81f48d07184c2a4802100921a0c34786918c8a041a347c039000e0d1c19a82530d0a185c16e81f30932083400789a48d0b12bc2fb86808d07281c11789c48d0300e406681350cd119f61a38335099225c44bb82570c8a034c3408c7b12ae14ec33e468181a6195c40a83f912be14e433ec5b512d919be2a687928c27184c2d28229064e19bc0fa467b830a316233cca09042a27ea33ac8db0c522372337c2dd0cd300e41a48511067a00740ab80070c7e0312309c53f064e14f42a085350cba195c2d683f70c2627d44f0866906ea11cc23b845f13d919a64fa89b5095e19a4047866d86ea066c2f98634811f27bc01c8c43037e023c48c466980720d24288833d05ba00740ab8109000e18fe66481388c27197432b85ad07ee14fc19385410a6a00e431f80950c260efc0f9865f0cd119ae23983748cd3197432d86590afa15ec330c8f50f3a154c44c465f8072146c28b8c5d0769184e30981f28c7f0f14316c62d0c5600b230bc03902ae0502309c2090a42083c106894313461846007818c824b04941b2460f801231622fbc3f7078913fe290801106c910e61f083be8863196404688630c4e2182160c8770af6218a01cc3470862028c19a806b09fe095c01c82c10cba146c288805f00da24f426489f1046210e41fa8c79041e17722f1c80f0af2204a2eec7ad0b121ea22aec8130c521fda27fc431014601ac036832689bf083c49840398862028c03582c10cb2195c1a38335076e137c193825700be00e421c855d09fe126411885bb902a204c313880c89ff195c2dd87ce807310c4051834700be0cd403583b7064e095c26f82c10cb204dc21c80390aba16ec24c84ff04621fda27fc1eb09fd16ee28d83b70a220fd432e87bf0f961ea42c584648abb017c28d83b70a220fd41a3843101460cd4035832704ae0b041fe855d08ca126411687a68abb0ff41fd89bf0a8e279a27fc629102513a628d85090a82151c21144df80d60edc03284c8899715e443144c98a361424193842888630194218806d12c510c603284308933083c4a3449587ce24e223ac1c9031911961f3894688771edc31487dc886301ac1608439068e0edc193833504ae25c402f83b70a36144421883f5124e08bc10783e70f4d10e602f806b068e0cf411244378b1e163406944358e0a1c4405586ec8863146c28883f50a12249c4b189570a82151c1f3842912e2257c1fc837a879718dc0164399842a2744077898085830b041cc8065064d0e6e45888af0af21f0a1ccc2c10a7e272400185250a4201a402d83f7079631941b242c180be000c03689d7068e0cf411289350a42) (ReplayFast.packedGroup 6 0x25429d85410a8a12440d5825709d203642f986690462185c20089eb0526069434ac6970cf9185e04580950a8215142748669035617cc118853b01b20d1c19a80a304ae142428d842b0cba185a274c08b012a150428480a30a2e15142488347066a06ac12b8695034e0694274469580721494284851b0116028c2a0842b0d2a07dc1ed853b0d52145c18583b506a21bbe00c80068d2b15142a0853b0cba196c32b88c1118a230c34a8a0713fe17bc2a78847034a1e2235fc70b014e1d1a354c9e3080227fa334c669140d1a0605480ab0ddd06ae04a80390a4a0bac0d5467d8cb61a0232fc65d0cb61aa22f9c5f313b918fe32f89c481b3278c501847713ed025604580d90a7a14dc33e82ed0c7e11cc21786bf012a26c420089be812b00e438789e3033206fc0dd8915012a2672387c08b007210044ff81990ddb06fc0dd891f012a269235fc08b05da028c19a834704b2142428d842b0cba196c40788110eb2153c38845bb8a12146c04580a3085600e429286590cae0f7c0fb85ba8cfb022c0518335068e036429e82590e8518fe3a880d883ef07dc31f89e681b3022c051851b0a120d1c19a80d913d6271433e82510d7e10ac50384010cb2022c4ee822d1026195c40a862918e11afe04589c513ba08b41a383350146094432d853514061adc21786818dda1c543af854d0ead19f606c89c50cdf1d0c0b2c2291876337a06cc5170a12124404580a3068e0cd40b2825101b20bb414982a50cde19a4629865e8bc7197432c85e28cdf0a4c15285090a36022c051842b0cba195c4058817103616240ce89be85db0bb4116823513ad0bb665189ac81b3059404585170a12124429a86b701b20a9421782ed0be6197c330c22d0339197e4d88477137117ce4e8847713910bb618582ec885f00e41a3834303c602540f242ed811626ec176819c8617196c32f872481b31adc29a8347066a022c051825105260a1433e82ed0d7e17cc06c42ed93a608b44dd41658116028c01c8525068e0cd40b2872883ef0ff420089e082cb059429280390692144419e85350e86337c0fb8205050e086c0c280070296043409c41f78a420d1c1a181f7050206440c5800b03c9059601c852502ca09a6175820482cb0d1c1a1808b01460cd43a182590a6a078c2d285870452145c28484910072149432d86590a2207dc14482a50d6e19bc26083db0ede059413482ed1362278c4ce869b037617b43b586290f410bb61a3834303c6196c1b6847713ee26e44d08661037615343c64269868e0d0c0f1865f033a26ea0b2c3470686078c32d816505da11dc4d889e304d22672176c3470686078c32d89f713722684134c69b03761caa0b2c65d0cb6196432b8887112e224444a88930ef62174387842f0a9e0b14134830b05da059432a466f8072144419e813f02820434003866d812207e2334c9e708ee27e232fc65b0cda317c337463f87f627c22f9c65b0d3617bc2f9868081b3196c32b863f0d3603643c0463f8bde17cc449408b8c7e15142a0853b011625c44b6869112ed022e31f85470a76022c01c85250486007c32f8203056e19a2392c66d1126153c3bd466986860a140d68725197106ae10381ab051118fe045863f0a7e00e42928347066a0bac42c80390042001c29282eb040e19a41c180c1022e1c3409c47638cb6195c06988f30a9e1e6239cc65d0cb2034c476862910e118fe04587390c7d1d7617580d48eb7172c3c747538c6e18ca3a8c65b0cae3112188c65d0cae0c4233ac6590cae19d4316886f0c4e21b23a1c0390a4a1c9a31ac6450c691ce617587388e830fe41ba473b87ee0dd239cc01d18de00e40038525068e0cf41028287030a089a31fc08b007214941a383350c7e14f439446758cb2195c33a88688e5717b43bf463f92ee257c4ab808b007214941a383350c7e1ca612c872785d6081a31fc65b0a6a1adc4b6863f0e4e066c15282850cfa1a6c2f7877e8e4f00e41ca8c7512151c7e103871b851208a461d470d992a0d24288833d02951bb632e865b0e191b4600e86d08d2b197432b869510151b0e32e865b11be17bc428468198be1e4a336c65d0e3513a601c8007068e0d0c14281ad02fe1bb20cbc2b70239023e1fb82290b59022e1a38335011e19b40cb895b0116151c12986808117196c32b8347066a022c2a2825309d23112330c69b0cba196c2fe86290ed621d42a9885e8bfb197432d86590cc113a62fe84e88117275c4ee864501a6022c29d86928117275c4ee864513920d1c19a82530a921b0c27482a50d8e022c4e884770bf5022e22f83c701151b0e23984e9054a17ea0cbc197056e1b0a38dc79118be2242361c1970a8a151c04780390d86007c003871b0da11a6e32d865701a61ce434d8551113d1c6e1a485170a22142419e8491097e055c08a813b192a052a376c00d194d1b0e0cb85450a8e19b404780390a4a195c28d85170a120d1c19a897104ae25dc215895f0c8a0f7c25f8969092211dc14984371189065e336808f068e0cd412986c30a72150c340897112da255c4bb86ed045e191415281968d0300e4292841300421a041ef46ed8a8614e432d865712e225b44ab8977045e191414980d310560df42a688008d8719b436186ed05761c6a364c65d0cb61b2238dc347066a094c27447158a9e15443fe471186ea278a386c8230eba)))) (q (q (ReplayFast.packedGroup 6 0x197432c89f90cd227c433a84b303fe236446d85790fa1042e08580ff821a03fa0c1c243003e06d2086c2b719bd03fe28b85090922022c1a383431376271431f864501fe1b2c30481e319aa2702085c5170a12124414a89ff140e19a407f8609140a14bc26440ff8cb6196432b88e511ce18a4175886a8117196c01c86570782196c32b803901fe022a083c375086e0672045c10700de0434291808b05ba1c7a045c42f0b7612bc14a808b13fe18d4501408b83260434083806f011610bc2dd8295061611cc22c810b0d360db43228375086e060a1b6c06f06e60e5463a891e82170d3c1ab810a8617064c086810700de022c217865d08b60d4c34d830b0c2e1914309840106da16244bb877d003a06ec0df86c1000d185e34d82950cb6281c2f6861306da1bb43bf4613852a146c284865f085600741af800681170d1c1a1808b03c516ee083806f0d3e117c2aec3f70cd510be083806f021a148c0c982950a2e14241a3833509220bac21741078cb600e432b8107078303fc14a84e8820f196c32b803901fe0a5408343498ae6149a086c10d029700e432d865701fd043614a84c90ae613a4083c06b03260bac0868289050e12bc152851b052a1424211865d0cb2052c0838a0313ea0fe42da80d310ce18a446541078c8a00b4069810713de1fd42bb83c0829727fc0ce819b045206ec0df8201134a19ec48f403b807604ea086c06b069214441a3833d066a0bac1448141027e04340ab800704b20804048814a89d3279c4f589e30e86191406944c98072149a217c20704b2055c00e8139022e1c34003438182ae334a1bec34706860cf40f08227002e011c66642958072195c32e85710b52092c61182950a36169c284842500de0bac1be84bf0512117c088814086fb26e4077897e864f0d0c19e852d0a520a8c14342958cae00e432e857102ca16a20d3c0390cb6195c61d8600830714cc4d4812383760662085c51b0a2e31641da836281ff0aec300409584520672045c1e50306316202dcc2f13ad00ee38681148073016c01c8347068600ec29d81a7034a001c142817f03f900ee02d8039068e0d0c01d853909d100ee08580950116028c01c85250a36142421586bf0116042c09182ed0a12146c051842b066a0d1c12c809500b600e429283430d2e03fc2a5803b0d4d048e04580a30072149430b810b80b614d42a0842e80b7016c3ac83470cde0cd404580a30a82095c2a385090a3610ac2a2853b0cae042c33e89ff0d520a54501410b80b6150429d866f0116042c4e9823113fd042e3af805b80b619bc1a383350116028c128810b0a7e14e42a182ed1376280c61d87508217016c33780950116028c01c85250a361424193842b0d2e03fe284851b0116028c2158657068e0cd412882ed03ee205432c88130d5e14dc07f86b313e903fe284851b0116028c215865b1022025432886130e4a0df44058281021616ec61487ed0e46116409180ff10110df632c86570aba2052193c09500b619bc1a383350116028c128865d0cae14d42d6832707ee1b5c239871086ab0a94341405b868e0cd4337808b0146094404a803900b614fc176835480b702541a383350cde022c05182510072149428d850900b610ac17686bf0e8d016e02d854b068e0cd4337808b0146094429e89dd138a08b434a405b8bd6152c1a383350cde022c0518251012a00e429284c900b60bb42a483558cfa0e041be800706aa116a264c66f0116028c26480950072149425f83dd08ba0d6c01c8525012a12fc1ee86d70692144419e8007021e0fbc0a5813a8ec30d2428d834701d6002407447438b6a279a337c66f0a8e142428d808b0146150421585450a761d643a18a0313d6281c200865e8e8719bc2a3808b0a8214ec3b089ff0d5219143a182290b2d1d86337875f812a1d642a385090a36022c0518541085600e429286bf0cbd1d662a3853b0072146c28b83b50d6f0064630466f8116028c19a83470e86096429a866f137614fc4d885a5012a00e429286b70cbe0fec34b89b48cbf197432f87590aa6153c44447598cba196c464855111151abe04581f70d5e27ba3abc40106e11d4604a86c9890e0a4a35fc1f70d2f12fc1ef46138fde196c32b88150bde20421c1c37513610d460df819a812b0d4404a85470a7210ba1a8c6bf0c26022c04a85470a7e1a5c17680a3066a0d1c12c85430a7200e429286c90706280c33e83810e8e0ff44fa83db06a2001a3a3c65d0cb61d64408854f101d0e0e309808b012a151c29f869705da0e0c23980a3066a0d1c12c82930e570a9462947258cb6195c40a85ed10211b2632d86571376271432280d31056153c3b046bf8c26022c04a85470a7e1a5c17680a3066a0d1c12c85430a720fdc1bc867d0d5a280a309c0950a7e32ea1c3c0ef13190e0e04a8547068e14e401c834309d2022c04a85470a7e1a5c17680a3066a0d1c12c85430a7200e432b86c907060df41c3867d137627fc50187250e56191414480070222184c35f472b93a61ca616e8c708e4b150c29c8a030a7e27fc2a3808b01460cd41a382590cae0a52364c08b0146151c19a83470a7e09642a185390cae206c36489ff0e1f19145014697812a14fc01c85250116028c2a38617866a0d1c39444e983c6079400581ab8036001a06cc6090c6e239204ac08b0146145c2848347066a) (q (ReplayFast.packedGroup 6 0x1dca3b6c6590e7221cc2a787970c521db2439c65b0cb223c43148872930700e41a3833504ae094c00f81b2885f10bc4f049818072197432b8347066a094c12884190b4d206601c865b0cae20642ff497f897e309a4b4c511067a12fc0fc813a929f00e432e86570822169a4a0c347066a00840138258927f251c322894a924f08d40cc492180360e3a48dc22f0331245631681f4830b061414340c380ca055c061476188521a320d5c51b068e03a4075876100be06aa486c04101d923f60328139010e030a47dc589104923e631681f283fb146c28883470686051c0fe810291ef123c1c848ef868e0d0c19e833518f623944d548e983ee03fa473c3fd07f2257a345c0ff0d152396118822f12ad1a2e34586b291c7008c09348df803e31ba2eec65d0cae1772400c3b506c91ec60e487fa8bbb1f3c2ee87b08f9f10dc32e86570f96162c3e747fb803206c233ec67d086e197a188c65d0cae0c4421b87fb0b12200246ec20b02e50bbe1a382ee91b7004c1b248d78606089246ac2730b89234e01381b491a3095412b802704de06ca466c01106cd160e2da8582918b0ff41188838918718242ab48c18726159a45ec2dd184122ee06680c5115f09c407648a788ee0dd2450c2b70359227e00585ae91370454250c4a10255225e2da85550bda164241cc83903e1206e230881a912b08b44354893841e07ca448c47308c2116a447c5330412064414583e10afa1b5423085d68be306fc1ca85f10335222e13a8224910f0bf4136834a910b14fc1c6487d88e617d243cc941127e0d2a438c6090ab521be30485d290d730f4435486d889232b2435c18d041207c2434c31f0511219e13c85c490a714ec4294865872a0dc2431c2a503352186104818c90bf11dc1b9485d89aa0fd242dc44307192166637842890a7072c0d8485185a20792426c29f0509212e00985330b8e09f413c818c909303bc59441dd83ba211e15087c8907f003c616483d8a5a077c1d485669077083c03d4839877e15ec2ca482d8a420e32415c53907191e8e1e284af08be11cc3a040a187661e8a04ec0a100060272413c40b0f69208e0cf8722859f0b3c310481b895e117235ec3fb0d791c36106870c8d7b1af41b845f186e617c42ad477d845a1df4638481988e60dca40bc52b07420d92408c3f70d192036243838e90170b6431048098a6a149a401c39306c91ff624e845a8ff311a422e47f788d6116a156c53b03a60ab40d947f387f20efa3f8c4430b891fb62da85588fd704ec0b481490a3d1f9629485268fa3003402a47bf804e1e623dbc00d07460d9a3dac39d07191eb629c83a107191ea60dc81728f4b08c40f847a3801a32323cfc43f06c91e6629c87988ce70fe41b7458d877e16342c1432b8ce60caa3ccc3a1071d1e5623083688f27159c2b182d90f23127c310478f8a6a1e223c6c2dd02711e2629585268f0f06fc0cc4781872611841b3477f837206623bec35503391dee16e82828ef308b40f84775872a0dca3b7c0130a6608243b781b703191dbe1f0857b06ca0e4c2ac476b8c1217523b4c3fb077d1d9e032815702111d961fb83be8d7f14cc35f475f87e60da203dc0d100f51d6610687268ea303bc5904747841a0c240f94727838205ca392c1b702e51c8e0da871f845207c2388c2b703690c2616e83088e1b05cc0f881b7045206c2376c0110d451b5629983688d9b14cc00983688d97083c1f385848d87009406b46c181de2c5a35fc01303211af61df839307c20d9235dc0ef165d1ae61d1801b00a51abe1f383be8d530834353c1f30d4b05dc350c2dd0d411a8e0128ccc8d430a2c143469f87f60dd234dc03919391a5e03686968be7022c2f946998d86034a345c08b117519de01c86768ca709d464946158ca618520a2c1610289050e0b081428ce71aec34546718d9a19ca078c6d501e1140635c850086571a8419540f18ce203c2339c67301e11a5632e80390cae169a0a9c15f02a507ee32c81fa84c705b413140b5802202d20a3c013028d1a360128cc287ff00e41ff468580721a32341c2d1192d19ee21b8c7e81db05b407640e782da039a075c16d01d503a60b680e88b8b19742e2412b82d604aa312c65b0c49188e32d86228c43196c310464f8cae193a326c6570c99192e32b864a8c83196432046758d32022a337c03919d919ae037869e8c7f022c4e446178a82308a309c3f70b5516ee19585010d7a1a8a274c20d02e5132619586a50d4510b60ab80c4884f00841c8437d80ca1a12193c4b307890a562da859084b710b4283842684ab0954198825a8117043401c865b0116197419385230aca158c14a8347066a132412c806b05d60a1c100817906f9132601c865b0116197429185650ac60d1c1a1806705d60a1c00e884d000e05fc0f040858cb20214425862710910c9e04580390a4e0bac193442f93ea11dc4f640ff8072319a045c0ff052a022c4d88cef09d1037e03380de878301ac39340ff829603fa185c3c5095e19ac22f410b801a0ed207fc10b078210bc2b9806f01fe0a5428d8509061610ac34b41978046065a217c08b13761a444e243c1811603fc085851b052a1424211810d0cb6195c4dd89c5136a19141fc88d10c1208544e0436d895e117a185c039056e060a085c295011604344df40ff821603fc28885090ae6130428b8491052a) (ReplayFast.packedGroup 6 0x26ac31b8199036e3074430858487c7042c217854b0a3614241fb84250872049602e80110a36145c092439982f610bc1cc863f011e08343b7899c873318fc0bd8c19085d042e0bd8311085e022c01f851b0a220fd408583f707320efa085c08b0cba195c2d6822902160e661f38935011e1dbc261410b8116152c28d85170732042c1da83e3126a0f9648a83c287c718dc1a3833d044a197432d865906860cd445c87c7116a153c10784c308ea06644d5417b862210bc01f851b0a221424211817b07ea0c4e18984950e990c4e0458347067a08942a5865d0a36145c18983f906f61cf412f83b486270d1c19e82250cb2251c23289d7041e18dc3e3417b8a3614242118311085e00fc2a5865d0cb6196428b817b076a0c4c39e83e30c6e22721f1c6091032281a189c65d0cb21d0c31b889882f7022c32e8347066a1cfc189863f0e86279c619895f04ae0ff40bd43138052097c35a837084bf0f941f1865d0cb619643288347067a16d41fc80d31192232c306860b0afa173431e87cb106a088c0bc878b195219cc12f83130e32139c47f85ba8e9b197432c87430c6e22d239fc73f13ce0efc1fe8c3312bd1cfe01487f3077e1ad61fd8144862310bc18886b50a96146c28b873f076a042c217808b062227644f4865d0cb214241f083e712921d342118a050b6a0fe4465857d0e3232a23a6c08b13d2161c35e897300ba038c04d820910e51cfe188842f0d6a0f841f383650022252235ac08b13b21ad44f4473d8b6a0fe444446b5877e0fe460c8a048733197432d8659068e0cf443f888311021cf42e6854f0f761ad441843118622022c1cc4311842a0c4239ec65d0cb221fc2bc888286230c44106834706860cf419a8cd5134203bc4bc4311842a10bc047803f0a3614242118cbb0116152c28d851703e208a438c83b506211c6601c8347067a08a43e78223044a1ec462488e48d6b27ac3bb442f807e022c4e686b513ea152c32d8659068e0cf421789f30c6e182444e85d30ab6042c14581b7031e088c4cf820d0fcd10be01f86b513c20dcc10a842e8d6b278401f88188d0b08544f9467f803e1c42333c0390d19194e013838e8c23086c308463b8d0a27d231cc2ed12e1154601c8c9a8987130c4cd820f1259130e1068213126907fe28d85090c2e090c21441fd8a3614242d180bd085105ee118880e828b25c4619891e825f002c23a412d80720d1c1a1838d0036339a01fc39303fe034c01f86290c4e18e431d8637025a04bc0bd81fd028a118410a84c308e6115c1e189ec89c300841c644c381a600e432e865b0cae23642f685ff0cf203bc4c941fd8a2214242608215028905ee28d851106ce0d8400883f4828b0f0c4f9412f81a6197432d851b0a2223ac43a88b3025e04d41fa873d0e9a01c418a84eb028a05860bd867e825b00fc0ff83930cba196c1f0857d025a1f843b88364825b152c1c981ff07c200fc2be85530cba0d943b888f90ea900fe0ff80d30cba196c32c86510a22142447a8497007e1304476862d09c221dc2bf85810866130c0b0873f025a07f43a7416182c20bc403c8c3083fb057c18a866682f71ad40a9403f8072149c0ff854b072617f40fe85510ae2022c32c865d01a600e428d85110a120d1c1a1803f03ca079c013838d0852019c003800f02f60fd449f80ed0ca500fe2b8808b0cb2197406980390a3614442848347067a006c1c684290d3a30cc01f800b044e0fd449f86538e321f8c03b88b48aa3196432e81ff0072149c2a583930bfa07f428d8511068e0cf42ba87db0fd2154411283f50fc6194c45a47e987260d1c1a181e711b60f842bf47db872600e41a383430fb60794013880c8fb70e4c01c89b88ca715443298773802a003465f46538cb2196c32e88f501a6146c1a3833507fe03a41288719033e01dc42a85ef1295154628d8509001230cc66683ff084a19da0fec6590cba0e4c01c865b0cae038404585ff0a4e15d42a888770c5a23b43b981fc8aa3196c01c86570c020384045834706860cf4677828103c607940058191044a3334619865307fd07fe1c9854d119a15440ff854d0b6a15e431b87e90c4e21cc32d85110a120d1c19e8cd504461f6c10a84c08fd3196c32b8347067a1fa41118cd510e727640478a0483ff16d42bc8577011600e40ff8873140e21f4478c025071921f601c851b0a120fdc21483bb0042189c43e838e90e715c43b2869483ff022c01c85110a1203842608c230116038401c865b0cae27e425985270fb623cc0ff88728ceb00e46114551919a15342a883930a9600e432d86590a2214244c789fb0b6a15ec0fe8675098223c425989f918322744611c5710a4d19d623082150ba2281460c89d90cea185c11481991381306632e8657077e0f0c1fb862d18e616b24fdc54b0b0a0f8447cc4c706c9023e47c865d0cae07c404783c493d705e411148cd93d615341c9854b131e07f423085d11391131e1a38343098d07f646681fc93d718dc4e4c9f3042a261e4f680ef130d26e600d880c935b0adc08a498f8726196c32c85fd0aa215343d0498d8026001a4c4c29102e921ee65e898a8f2f1a14045410b8a36145c08547738a22142422c84c08edb0a94145828482ab1db40aa4763993e001c34a894082ab05543168762846f006c11b476d8cba196c32c876d0c5a189c43b887b0a9e))) (q (q (ReplayFast.packedGroup 6 0x2f446788b90f4220a444e842906ba250405c8055005e1c7205ec65d0cb615ac1a9802d028a10cc2c5826906b206a432c851b0a120e5c441888d0ffe0d74214894101790e5e0a284330b6a240c1a9802d0b6e09a41ac836b0ca2125c1cb86ab0776191c258850088670d4c134835906d606a401c865d0cb6196432b851b0a1223d4465879d08520b1405180210ada17ac2ff8377113217f424b86150d9e1aac21984e1116910ce21983968adb146c0d485090cb219741a98269119610a41ac85330042028c0d4865d0cb20d1c19e84e1116a15b403883e7044e267c10987e28adb008405186590cba1e7432d88f5005a14ac2b683a306ee238433e85ed13520704491456d8a5600842fe867289c306a428d851107ea0d3c038852b0bfa19f21a9c35301a614bc0a286370c8a052c50443538a5e14ac31e814484d30d640a2803907ee197c1fe852b0d3209a42da85bb12da0d3c27042698d3214bc295865f07ee0d6429980390b9600841c6834f06ae0d4c1d185f318de15b4500894307ce09a22b6c65d000e15b463780670d2e130c1f387c48be719743c1857d0ada1d522e5c6990a5e14ac0a2865f07fa0fdc1ac85330cba196c4a9896d12e6172c1a983a30be6242a34cc52b028a197c1fe843707ee0d6429985230072197432c8347066a00b439e858912821e741c6834f06ae0e8c45a83e70cfa1d8c34b806100ba095a34bc92d0382241a33ec96d0ce731bc4a14669841a1f1232fc145086e0fdc1ac8533035200e432e8659133e197c016873d0b1225043ce838d035214ac1d189ef0382246232fc1a90a66267c1fb8359028a197432d852b0a5e27bc4f985b50b960d4c1d189190be707043ad879a8b9700e41c689410cf916ee2c486c48a9f022c4e683f90c7d11964cf83f913390d66299833d068e022c11181a90a3614242118145066a0d644cf89cd041a17744c182b704a50e6632e865908c90d66299814506b210dc1fc839888cb00b42c487e286b314cc19e83470116088c0d4851b0a12108c0a284650f9e19ec2be863706f60d741a783590cbe33922a6c7cd0f9615dc1df44658116051401c865d0cb6195c41c85bb0c7e17fc654847313a61a6c339442f90220f121c3c027036502f605e8006828b14cc0a242698cba196c45985cb1151061e32e865b0cb222d43c2854f117105164d2818713ae08340a2418784d21e5c50341458a5609a450389a513fe06a44f885110a12275c0c38155095e130407089e718d20f0c2328759028909a62978a050c6e06a44f8826908ca004429589ff0a6626942978a050c12196c32c87a110de06ec0e08171137e247c3f380190ad909a629589ff0a5e2814304865b0cb209a41a78637131e2272134c52b13fe14bc50286090cb6196431b88b88353148c0d48387011506a60d4833d068e14cc11141a98352148c134894f0c7e195c01c865d0b4e0fdc045842f0b52260467785f306e90e1e4a7826984d20e1c34b41a98d2e148c0d4894f04d20e1a0d4c2690a4600e432e86570352279c2d4822903e2148c32e8657007209a44f385a903d23314107820d127221044ce41a9829609a4291865d0cae00e40d485a9085e1dbc28b8509092219a43a787d30aee1f04295865b0faa19743e989ff069e15343de41a983d21a5c291898119de1c7c0d48477041a14cc4d441a98e3e142428b842f0a4607a44c08cef09221dbc32e820f0af215f445581a907de252a0d4c76f0e3e15e432e85090a2e10bc29181e9130233bc248820d0072195c34c81a90f161cec2d3478b84d2126442089a48eef18a40f7476f84d210bc29180390cba195c3b7878b0eee16a23c5c14b0cb2145c28484910cd21f5a3bbc71f0edf07a429180390cba195c3b785a70b52260429984c300c60fbc008809b0dde33aa3b7c2690e9f083429989a48e9b08344d44697885e148c13489f9129e195c01c865d011627442d4822903e2083429989a084d3052c299852f04d216d406986450d2e08242c385231352083410983cb1296022c0378011040625046664743895e18ca39fc3f7195109a629582688e7b00b432e865911f6204a134c2690b921a4c322814b140509a634b82090a46280429889a3041a274c03782688d2f052c34b86b50c8a14bc50486370a561c6650185b50b011ad6069857700591a5e30686450a561a5a34dc3930ad51a5e297869381a600b431ec5b519c118362c18a030b0a14a431b8a088c17005465f45cd80de08122ddc9d7060e0f2c06985290d250f2e18383cb13b1132e0378206885f148c21786968873018c1f783da885f1b5c21c842e892b15ec26544398a46197428d8025003a008c04589810d3510be2178523050a044403684bf12d204ec003809307b910be1a1833d07c714cc0c0c52f054505ee2c383b702f606041fc84370a660e6631f899d041a07c20c0c587076e05ec28d8509084616d4045865d0cb619641a3833d119623242e585cd117e20d41a9865f1952060411482230bba0d642be88a2862315f433d4125940e03844fc410b807e152c28d8517011610bc188817b021600441cc83e308720f841b28125076a197432b85ad068e0cd4128849509cf0fec1b8449592b6023c104820d08ea254a21cc6570cba16b4114808b08721da41f2895a8873195c32e85ad0452022c2a5824f07ca0d1c1a1833d066a) (ReplayFast.packedGroup 6 0xcf419a812d1356067c26f8c6f1362022c1a3833504a2255c1ff83fb05da178a0cfc12d13620cd41a3808b0126067c128895707fe0fec17686b2833f04b4049819f07ce24c406b8c6e833f04b44d8865d01260cd41a1833d068e022c4d5865703e208a42d687f3137d05f6017865d0072196c2b18565068e0d0c0afc3b303c104b6017865d0072196c2b183930aca022c0498657120a04b42d6824f033e057c31f84e712b5057e045815f098605ee00880d71999057e06b80390e4504b6045833d068e2414111802f0cba00e432d85630726159406b812d02be05ec232820d104617720bdc02f0cba00e432d8563072624140968565036e05ea0afc02f0cba00e432d8563072624140968565036e057c0bdc4e91349057e049802f0cba00e432d8563072604b41df83c50c5a07d418881f2825b024c045863f13ae0fe41b840d7804a007406b863f0116196c32e8039005e04b42b2851b0a12109433b895b07fe23a2096c0d7005e0094045810b13a5047e2b8869481af008c01280d681bb07a4472863881af00bc01c8347003a07a419a825107fe326a060c20f1295024e060802f0126042c4f78905133e197401c865b0aca06dc04584e9139903064e480c113e2013c4f785b5005e00fc04985550c1233bc4fa40c18126009c01c8617139a03040d881b701ae27bc48284e9133d035e01c80c1005e00fc0498027036206dc2ad898701c227d430486848183024c30b89cd005e00e406089ef0a4e168c06b866713d9035e11480930a22142422984c103ea0b740aa819f051103060498027005e00e432e865b0aca24140cf899f041a1c8a049c0c1012608a44da802f0072197432d8199036e15944f78c43037e227c48c40cf80ca10b2060c9b5005e00e432e865b0cae0304067808b13c2042c4e689ef045e158c4f883930b5a0fdc1b840cf936a00bc01c865d0cb603742b281b710c626d404980d7018227c411789cd0cb6197401c802f01ba15940db856307260ea448c8067004200d4019811f019e031c1bb811a81bb024c06b89f113de1a4431d40d78cba195c33140c1812600e406089cd01ae022c0338021018e03741c640ff98de0c32060c0c103d200bc2a840dd800e146c1a380111219035e4da80c113e200bc01c865d0cb61cfc4f78c3d0ac90306049802f0cba195c2d6841f07ee278408580ff13dd024e01780390a4e258c04989cd136a08b41a3833504a2197432b857507fe16b406089ed033a03844fa82a50d91030601780390cba196c288850908a6130405f819d054a19bc4fa829306ee158c4f78715033102fe32e865901a62094313881c8127022c01780390a36142404985270ae21d82049c08b0cba19642888509067a130401282eb00d604fc0038093017e18b421886b50c4e21dc24a866d0f7102fe04986590e72030435a857b0ee210ea049c51b0a22024c1fa404d80d60502017c1a9009a00bc32b85230072197406e80bf0c2e273401385a9045207c4107820d127a035c4cf40bf835201344da802f0cae148c01c865d0b5202fc38d40dd809a06a432b8523017e197401c802f0b5208a42d3851b0a12109445b8c41136902fe02681a905ba148c32e8657007200bc2d4822905d607d44e6404d809a004405f808b0d46013205fc04d024e148c32e8657007200bc2d485a70352146c2848cc7017e1092060c659011a22c43148430817b15ec21d40b98cba19641cd404d8a66013429780b907ce252205cc52f0c6e0f9c19a833d06860d1c49582270cba1964151892905221ecc2bd8836809b195c29180390cba00bc3b285a6805f14cc05c802f0ac20d3c1a38343067a079c023804d017a088c0608cb70985030605c802f0ac20cf41a380bd04460d0c0f3804d008e0d3c65b851b017200bc2b080c10a5e06a42848423067a0d1c05e82230686078c0f3834f072600e432d865701ba17740cf860101ba146c2848423067a0d1c111865d0cb604b40af89ef13e627d42da86090fc1057e1f389431292097c49c40dd8a36142421189f113fe0c4c50240c1868e02e401783430ac2037205ec0b9068600bc1a3856103ce011c6478cda817300bc0db81a9017a02e4104817d02e6267a05cc02f068e0d0c05c85330a5603040f14145842605ca05cc533035202f44e681a9017a267c10680b8817b14ac05e412d811a197432c851b0a12108c1bd832908ca19a42a740bd8a5e14cc01781a90a36142405e89a5134e268c0bd812d07ee10a41a38343067a0cd41df83e71256017417740bd805e0d1c1a181e30172082406080bd041a275a05ec02f036e02e41a3834303c6082406080bd1312130c0f38019028a05ec4c54145805e06a428d850910b204b2060c02f0352148c28d8509011604b421481ff00ce080a05ec20d13b102e6392802f8cba196c0a28533086616d4017857b017215ac4d1852f10f6280205cc433005e05141a9802d0b1616d4134835901720f9c295894306ae20e44e98061109d02e621981450b6a06a405c402f828a10cc2da81a9005e02e629589ee805f05141a9802d0866162c2da85b904d20d6429981a90072196c32c86570ca2146c284802f069e22944028785117210a41bb80c1058a17fc456874b0bda124c0af83151352185436984c904221832017c353005a0514219858b04d20d640d4865d0cb6196428d85090ad6)) (q (ReplayFast.packedGroup 6 0x7ac007818d000e068c63b881f079a31f2016c02d007e00bc01c85270ade196421d84bf197502e6316803f0ade195c1a3833d0c6e18a450280d30d8e335405c404987c2161201dc02f0072149c024862d007618dc31380d30af200fc36383c90b6a02f405f8347067a030c66a80c081870d1c19e8693120a030611187cf03dd02fe2c3802f0072197432d8347067a0cd412985dd0446335434989c10aca08bc61e40bd805e00e432e865b0cb227644e985df069a158a01dc587007e00e432d8657068e0d0c19e8335005a00ec18385ff0c0211cc15280bd0cf633bc4d588ef0826041c31f40bd8b0e00b401d8307017a196c01c86570b0e00b401d82bf060d02f61a38343067a0cd40d389aa807701243168587007e0d1c19a80bd0076094c07083c918fa08240f7403b817a012431684af0b0e00e432d865700760afc060403b804600fc1a38335017e095c03485af02ae0adc01d40c1805a19142da870f120a1d340f740bd805a19142c38039045208bc11884370cf602f4677867f12ed02f601f80390cb6195c4e280dd0bfe104c23983828093161c01f802f0072197432c8347066a149c05e80c3018233bc129804919aa035c07083d1103e162c47640e18cf61cf206bc6370c5230844e040498b0e0d1c19a80c119de094c32d80390cae1804152802f0a4e02f419e8223009217741068c1f132d030601780390a4e030c32280bd068e0cf406082230e9a01243e787770cb20e643e640c1818619142c3803f0cba19641a3833519aa282431b80d711da0f541e8867b0e7a094c12b8905003e1c64003800f0181035e2c3803f0cb20d1c19a85b50b161624387890504a6204c1e8881e8187161c01f8657068e0cf419a80d3005a1b1c2bc83c9079a231c3ef84370446208466a8253120a1a4a05ec02f007e00e429385870cae0d1c19e814b07960c1c66a80d3005a1b1c05cc2230af20f343ef405b807e15cc2b7805a809300fc1e483d1009102361f781948117144419e801103f102160718052809f06dc2ad404789660f0a01fc047009e00fa024c65d0cb201243e187dd0aee1f62024c2090cba196461280b8807f011c04280e108a600fc33c803f009202140458691017a023410a89d8817b00fc04282151409024e009818c807f0124023808501c2022c017803f068e0cf431b809313ba18242ad886f036e0a2c05e818b031e004411240bd8cb619641a3833d0446266c0b887e6812718dc0168047010a0384045802f0126035c28d8347011a02f42da86450e3208242bf83e107ce088449f8c6f01d60184008809a817b011c042808b08a60494437808f851620ba046c02f0ce9022e023808501c20124017803913a6280c0458a010c6e00b43228c2313fd022e10a8085811a0214024809301162744259804701ae024c0178039018611841e183e106d1023600880848117035c0414085812602140458093008e035c01c83c307ce030c2308ce31292118c494408b868e0d0c19e8335189e21e2042c51b0a220fd402480930cba19641a38343067a0cd425989d113ee21e41f3808d0c4e22d42da83bf13f20fdc08f4049811618b40f9817b0092022c28d851107ea011c0178221011e0d1c0f4833d044a0d0c2618013031a079465781e9068e0cf4112802f0986064404983b90a3614441fa862d095e035c01c865b0cb2189c05e8281010a001c0da852703fa233a05ec65d0cb20b02042c1e9068e0cf4112802f0986064406b80390502001c67781b50a4e03040fe85ef0109023e0f48347067a089431684af005e196c32c8343011a10c4313818711721f1c26381e703ca06446778281018217bc421408b8126011c01c85110a12022c21784c08117023c05e82dd011502f61a3808f07c205ec0f4833d044a196439c80bd195d030e22b84730bee0e42045c1f30afa18ca024c093008e035c017803900920fdc1c884730116030c1f083e7128600441b4846101fe115c4fb40ff8cce011a061c08b011f0f0c049408b808e01241fb8093077212cc4fb80e10cba195c10a8a010c6e00b438789ff0b5a08a41f240498126035c1df83e7033d011e02480ff008d012606181930116024c017865d0cae146c2848347066a109412885ad025a05f43454047868e030c0c9802f0072197432d8343008e15940af8562808f011c045833d068e088c017810b0cba195c4e9826500920fdc2d687f48093030c017810b0116274c0c980930352023c02441a98f5e0efa023c08b045200bc085804713a609940f840478186064c06b802f0072197432d8347068615942b181e1008e32fa0bec09311ce07dc4b8412d8116146c2848425005e042c04987f503fd03fe03280d71319030e017865d0072196c0d485630aca146c284812d084a108c06b817d049e03fc061417d8352146c284812d084a035c0be8013197d06a6096802f021626ec28d85090846109406b8039049e1c42096c02f021604b40d489ba83ff27fc4e98347066a25b412b82310d6506a610881a90116024c32e8659068e0cf40ff82230a990846017810b13c6024c32e86570fea0fec2d6824f12d907fe017808b01ae0d1c19e801303fe11d4093822483ff004c017810b13c6035c049851b0a2e14441da836507c20fd4637876912d906a6017810b0116274c06b820f033f049c4a1412d8116035c04983470686) (ReplayFast.packedGroup 6 0x26a30ac6190bc905260a4809a8bc308bc43543058bca0c142f042f790a6072c0c782f703191846065802c8c1b148424786048bff08d4057440d883a103401b41238376048a2fec52f15d501f61f0807c8bf7084c65e4303860608122f9c279195917be2998b788bc7084c54540858946129c042425f88020dd2091c17304be048a2eec28b02e9176e0dd89888ba7140c2878422848b09140da45cd837606e450e45cb8a460b9c144831f040d025e0b4816d012d171e16e87528b7718dc2eb417182e2174a2dcc3250c0116de18b802e8b3b0c5c2ce45a98a4210c22cec319030d10c623c821f08b503861ef843101c1162e18c81b48afb2c1c3048b00884b05f4212457b84120b740964579856e0a122bbc2b90509140624385008adb08bc5794561804a0e9c23e838e8aa303bc55c454f899a13541ee45178a2e2b9212fc20904bd15361fb830681c7038c1ef451f894a116a28dc4cd006d145e0778aba8a23006c1d4838e8a13123c280c025071d13fe0778ac0817f104405f44ed8026223a273c00111f9016e02f805a829714c40a542678a66099a132c26507b5137621f84dc81d70024075408580120212249c53709250ee61d783b88793018c1e440c184da0302045c537011506a600c81a883cf14b40f344e1841e07c208fc52d023d0136175804c898f14e441e4463863a131a21bc4a508c50d2e033843684c3009413041d38a8e074a183c53906950b6e2a3865281ff03fc183410780d6041a05ec2db0179034e22880d285830c7416040d789b6035a265c5730995135e29988da855b008c1564445888a03a2182c30509ae190226fc2f505451376287851508820d941b1852f08e1134615d82848993149429083eb06ca11041ed44c789e2193a261c16702d6000408b44b180c60f72256c20b02ed127620c839a893319142fd449788d6117224ac16702d204f2249c5290c32158a23ac3fd077d089e136822685c70b8c143446f85a611b6253812a88cb15c42d541ab8ae606aa231c2d50bb61892076c27701d910ee236846f006d10de2b8824b040d10ce1c78441072110c61ee843f07bd10be14d8286885b133c1fa43ff874624821f2c003199d091e175812c8477091c11d802e87ab00443af43cb850e0b2414443c987de0f620a5c3170322052c3e443bb873e0d9a071c43f013e117c071845c8773119c646439b8ade0f7a1ccc5370f110e5e29c83a10a56159a1c1c16d02d2003c04c40c982da059c1a283330192031400f825286f7045408c802509210dde00e80c486bb0e4c0db856884c3059c0b5826082c318dc2c2414382c2050a1acc28102290d5e1048176805700ac0cd40cb85a20b240d940c981920014065435380ca055c1c0834f82720d3626981f886970ea400d838c868f0a141a1c2f505110cf624e8490866b005c08e432987de13fa189c525036a06cc1428289063209bc168829d005d087e251849b071d087610e821f005d07ee18081fa84cf0ddc13388db09aa051a188c5c710b632b2186c56f08320f6a183c1c900160064296853b10a6063c09782f783660c7c164802c85df14cc0c742ed89a219020bfc00102fe06c2162c203000600140d8852103190b06278864c857f12a42528146852715cc18f83170995093e009853300de15cc0ff8191031a081417a824e84e701bc2b98265035509a62d385b104e632b2133c03f09ea051c24d803684cb004c29986d507ba236c25184ef099a110401b404989da012212fc2290405093e2b9812d04060c64137802e842b13740fc421189b207e20ffc19105a206320fec21b001e1844168819081f7009c07d41f789aa00da0f7c18d05fa063a0f5c48f0235079e0e5853b031a00040d941d3804e0e420d5c06f07b506a609781c90a4206ca0d3c6010c0e127c312419f803207440d641878a8e234a0bec4ef09ea117a0bdc20705ee080a024c49d0091057e1fe83c482ab0c5c0a5c2cb024904ce1038125040504b62b985cc824b09d417b802e823f072c29d856881ff05b40b58019001603fa085c16702d626b2083c16702d20bac09c40ff8392014205fc543017d03ee2a3838c81d7005c66640e38936038627a803681bb122422d40d7860a1902069c27f01d9030e24e84ab023503062ce85c4817f009447b40bd895a189205cc52d0315027e26784d508b9026e04f809904ee03aa045c1d3055e06ca016c02d110d016e01687ea809300b4133403f805a04ca01dc02d196100e60168ca0806f00b428f402f869600b601f802f00720d2401f802f0072196c32c803b0a4e15bc0168637140a178466a828b00b605dc4d2402d805a00ec01780390a4e0d1c19e80370446016c024803f00da022c3a183d8811719643e3803f0ade026c00886590a360d1c4a3808b001a1cc407680750df9026e32c87c7007e01b4288833d000e026c37e8cb7128e01d40fc87308137146c28480b7035610aa01bc02d007600fc01780390a4e15bc4eb80b9006e08240f94037807e15bc01b83e10b0a0fbc24c4037806e12640f94037807e00bc28d834700c6003c04d80fb031a001c05b803701d502e63a1802d807600fc01780390a4e15bc4eb865d0cb6145c2888347067a0b7414380b9005a088c112817919aa15944ff8155097e11c462d402d85ba00fc01780390a4e15bc144806d0c5a1964016805b0932))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc2008393072a029404e89fc8057042c02c816702d600ac15d84d103d61a4c03986d2814b14741a2856f0a7a16ac3c48cac80e70d14199825100f2146419d851d014a0ed429b8399012e15bc1e88225017201cc36a8944814b0d14199825101520d9405283c70a7a02e436a81ed137902e60b681670dfd02a61a0833b07c5029629383cd06c9027629b852b06ca025e1e6878880f305b40b480b4805701640b68169016a1b240b585190a16059c1bd83450666042c128805902da05a40158955125e025c1e383d3000e3164089890f01a21b9437d80790e25025e085816d02ce01cc1e7800718b2044c487809701a21a0438b402b82d61464285816706f601640158cfe80e705b40b3816900ea10d404e87a700e61cca04ec0a501521d22015c3450666042c128805902da059c0b48017022600ac4ac89331222025c06886810dca1bec38b8079078e1c4a015c16d0cc22494484802b041e1bea015c16b041e00ac390409782da05a439b870900e61eaa02cc50b0a2601642604077936e03bc4be40598216059c0b58059136602e40b3810b00b226cc4e5816b12c201dc08a82a50cc101de04c826100b2147421283450666042c12889b313962584116807708b211cc4ef816d02d205ac0028001002e025c48b893b0dd2034436d86e101fa1c1a03bc96102ce14740b584c3022e001400b8097122e24ec216807680b3098404c810b095e14741a2833300b2271c09b842504a225641fd83bd02da05a41f08075013a24ca09bc33306820cec08583451356059c0b580b9803a0454152806502da059c04a810880b3016425785f700ca0dda02cc099026e02e4152809902ce02e425781690b4a04e414080588b4b017c2d28924817309844ae816d02ce05a428e851302d6046408a847308b200041b98c990726040a02cc26112ba042c4aa816701ba25d40b6816b033606dc337847306e617e41c9855300b225ac48480b903722542337c1b702162554261866f18b225440dc8908826f059c130810b095e05a409b813905ba31a40c0cc71135d04de0b3816b0006001402f8137022e0a1c22c834106761be4366818106d11be628e842c8def05b40b587108dd31a7c4c2435b86b61172371c9090802247236ec3a11919169662789608b3314f430085990ac503260b3816b019102ae1f380a7841e058203bc16d02ce01d4068843480eb05b40b385a500ea01dc03c86e901561bda03bc16d02ce05a437080ab0db901d60b3816900ee029c03a872c8b4b169403a870e8b4b05b40b486f900f21b8a2d1c06502750266085809887070ff4111c2310d5906be0e5853b035d032615d811481330264002800306760d1406441ed845a2752064cccd044902660b681670192026408483770b46169437e40998446258404c89b3045a08240b381690f1a07b2111c22306760d141c18715095e0f0a38ac16702d204ea387c16702d21cd4052872e87070f841c1822481331c3c111816d02d2272c4e389590d92003c04c83e10ed11c4600b80528d930cec1a282248193142c28e870f084603241a28223041205b40b4833b044a003c04c83e10e221b244d9877912c11b26364895d08ea2792388c9cb138e1da44ac470f84460cec1a286c304491bfe3f786ff014e1d1237ecc8304451b561a0833b068a0ccc118823513550dde0b6816706ed1b4e4a680ef12cd1b3e20c825284470cec1a282228d931da43f9896e83d700940f5427584ea0792080c01502011b1e26a84708d8b128433a46b9852e0a1235ac52b0ad1188e15f86228d67069414246ab8d3206d4191802e84ef14cc00981d704ee0162334c31b0cd11a8e00982ef024a06421a1c2b9068615da34dc06901991a660d9826f03691a5e5718ae907f22b822f4c52d0bd11a5618f831905111a4e00b81148d2314cc0c6468b801a1a72342c679050d19fe0068cda8cbb114432e467d801a01ac62c421b80c2086c100414b853e052a33dc27511ad09de13b818c831309dc13d8188827b044409e467985fe07e233bc2ff042116de09a845e84930b242db4155850a0a1c0c78155032108f6124823c8ceb008c08a42ef80260bba070c54f01c1167e221859f11a9037606e84890576134419a846f023119ce15480230cda0a12337c533031505fe11c817e860701ac18181388cdb0aac16981148cd30c84144417f838a05fa333c01f03590b1614d82e1050505fe10b82c50a4a148c0bf46638046228232fc2eb00d6080232ec27f01d10b1610b82390589052e0a582868cb7116c000852f009103060e5852d031e062c00080c110a519660e5853b03ce03040d740e38a4a038c1ee40e189360382024c36706d2012422e465789e2117a329c4ef006d07de1b38365093607da1d2c3a510b6158a328c3ef06c918b61168231177d17760dc85dc874f14e41d342458a8209122b0c00d0d71144629c85608a1314e428842798a861422085c023021508f611e802e835701bc2918521049610641018465035609e44364595882233420bfc18b02fe063217bc52d05ed109e2098426833316541b8862d0331191e5cd8571176d18fe224863a8c7b15a431dc27d0b8918e62b78c8485ef14ec17b462f8c8a18ba319c4f70c9518b60db88c08b2b16cc2ca4629846207d230fc4f70c9d0e9e1d3861f0ac518965dc856f1791185e26a809b89b2) (q (ReplayFast.packedGroup 6 0xe0417c81f88a1706dc177431380c60c4a284c01d18dd0b0620d82c089f70fec19344f98e520a1a271c401195111fe368811508fe04aa262c37d0aba1b42219c2a90d71075614b802c81d30754074439188be116c1c8843309de133410f80368987150c1c8860709f60c742d0864e820712ac25385150a1a040a0b6c2f502d90c96277843f006d081e10b802f063a0c9410344a98952188224ec4f503c51216295800d0a12028411083070936135427a824f006d0e261d085390a5612141c7838900021b740ae845e862f14b46434113862e06440c782cb022503a629d87fb00320ecc006819500aa112c37780b1010203a224ac23f03590946196833904a10a4e143829305110e7e25f83ef07d60fb40368467006e0b2427c86d68593050409d82f9042907961378251065e0792149c2c9099604b4149802c870f151c1c342f78a7e23c4660839f05ed0b6e0e08174824b0e4c01a40fb81f60b6c21f812486170fec18540e1897e038422f4101890e040221dc489090e2ffa070c523097e01b40704159897a056409d41018202117a1eec001000a0f241f783f707ba0dc42918802886b116c25a803e885b117c070c0e108b9109615b8186881b0f9c0b0440b850e0f2c01643e5802e33fa1f1c32d0672095a1e9ccb504da0cb412b40e984e203a21e8c02507421eb43cc851109ea10140ad803707da0d821e7c3250c990f36198864c878f0f5c1ec852300060da21dec52b0dba315c1cb800105b21e443cc414b829621321d4c3af19190dee1f285ae86f30de4106821315310de6543820f16e50dde5e985b517a90d16572862d17390d060da869901960a2419dc2f5063200ba099c53b00460adc29481330a4d0cce0c8818f05061acc2c5811283ef004c013854703620e1c1778691063e07da195c467006d0c5629185250f250c4e2b783ef020d06062358180861b0ce41968205040215c412c4303962e06fc58f42f7891a00da178ca2101de28f2172c1bb14450b3625187fc8583102c01b4273841e29ca133c1570271074e2a381d3086613bc01b415d89de1334233815d006e00ec3cf409f822e0474253809e84cb00740ab811681bb037424485b701a902e600e80b884c30b94181425d8b6a164a0e8c1cd03a200ba127c43f04930eac1b2423d89ea0d9421f81e2847711ac024407f8036002403a81df00fe08ce1d4801b00a9087624d84908093012422d415581de2c62015c02b02a9052e015814a809300ac02441f7805618420f6c02b0479078e01581f681c300ac07041818056196a071c02b01c505b6015824882d700ac351416980561aaa0b3c02b05ed0576015840c82b700ac21d41438056087209bc02b047504ce0158312824b00ac1334121805604ca089c02b0249042e015824e821300ac139410780560992016c02b005900fe015803e807700ac01d4039805600e201bc02b006d00be015802e820300940158521072213bc219845b0b52146a079c3eb01e603f600183da81e70e741f583db06ca001441640f180d21272064c06502b622ea05cc1570da202a608b809f859a04aa04cc02b001a0e8c243838b071e148404c8367184e027c21f84670ca5029624184bb08bd027629c8c80813314841bc8364812714cc0494097801a040203cc5390f1101de109872680eb002c2f4407380d20c3202dc2350d5900ae083802a80b315c43c74031837205d2015c02b0a32142c0b3851d00b6042c018892f006224cc015849505ba31c402c8924806300ac018805982ce05a42d1403180b200ac24a82dd0062254403a8958806301cc02c8031013200ac1a0816d02ce05740b4833b068a0ccc0b5810b04a2078403b8901135624444cc81b901a21bd436f86d90dce1bcc37884c505e2138c12e82330286054c090832a80ef0164085802b092a0b7403a8c71132901d610581f280e701641a0816d068a05ac00b800d0dee01441d9810b03c501660188099005612540b3816902d6004c299819105020454002813a806301b438a802b82da059c1a2833302160164015801d00d2042436780c48057016425f810b02ce05ac01584730232045c15d8025006226dc4e18477135d00c60b58167005611cc08b802502320aec152803100ea01cc4ed8477138d01d64ba847712b901ce0b5816708e6045c012800502320aec085816902720b740c0847701de2642018c9cf0cc2259a015c5190a1605b40b5802b0002130c06484910ac201640b68169016a042c02c802b0002032428c850b0986124403b816702d6045415283450666094403980310cc22422039c003095e142c0b381690666276c09c864d05ba18d44ea856f0a7e10442d8403182ce00ac00183450666042c12881690f1a059c0b5800101920d040b6816906760d14199803112ce21e411680d10db61b84375870105821c2c07980f109d60c543438152806303bc638894c8057042c03b810b00b205ac28c850b02ce00ac152837b0d260464247834506660944018891306ea0fdc05286e28063042c02c816b0a32142c0b3802b054a0dec3498119091e0d14199825100f21b4c0b6833b0a3a01cc4e38937045a03440188703076a14dc04b83990e0a0f441128074806305b41a2833304a205ac36d8341072600c404e81e50de501ce085805902d61464285816700560a941bd834506660944369837506e6) (ReplayFast.packedGroup 6 0x22c24581cf030e056c30241b1804e1eb40d8859f072d061e2a282af005e16e40c342cb85ba0352110c1610c6e0f843ca85d683c300342a183a30036078202bc00d00ae04a421a41e1871e137424581e2822f14dc30c82f303c21ad419782cb09ee18042cc864e817b0e8413c40bb891e02f415e4081802e14cc00683a30f6e088421a847d00a6129c180808104ee045c05d8444898f11dc3ba4233804a093a059c013029501fe00581df060e01fc2638233016619720f3c00b029500c60dc819b0eda00c20d4c433056e15e40d48288835b1184015828b0b7506a60e48019035200b40d641af835e00b40f346e38a761762370c04906e711842dd435d86e60d740cd46df802601221c8c487004a0e4236dc2b710990eb61d883ac8ccf08b4270427d84fa117a0e8c4730fed014600f8c6f0242074400686ef005e199c16980508c7705340cb45b7841631522c9c47b006d15b615c854500460cea18cc31904a5098e17581d281cf039c1318445060113ce43481d488f30094243838b184e0e74279859308b5110624380250151105e1048092880b11e440b40f3873a1014079856d082d101e203863a86c711a41b144178a460d921b1c4bf01c2117c2db83c885c30d8c1b4844105c1102620484168db31b6411a823117351b66571822f15e10d162c383448adb000400183db0a4a0e321a2c345046a15b2363c5030a0a11c225ac4b50ff102a6054811c8657135419545618ac21b1c2ef40cf803a033a36ac45f08b612ec195430180360e2a06bc0d70c820c0435f46d38c6e2c42363c3010c8116fe17e8224894b1e642088001094911e6000879887af082404985aa80af005c02b43c7842629ea1c2c47909020f341eb83850a460f1a1ebc479080a16842df845c878f120423c83cd070a14941e3839d0d8e1ed21e3c48108f20f342d085bf078d0e1607985bf07ad0dfe0318011000e0e141bf84390a4610ba2d5c20f0b562a22367c03f085d1b2600888328d8f00041b2462d806e0f54316852b076918b600884690c590f5623483d48b53143c28a84710abf0e741b38361000210fc3da44118a720e842958614875b0eb401b43cd87da16a207ec36106d2110407e40c58b5e01941be80c504e22432188c3e1008d09a615285c70511074e0ab8065070204e414182ff0699038e2a3845b03a6117a06dc06d097e038a05fc56f0a7e104401288f1017e036c660848d089a09a42af852684d314fc18883cd04d1181e2b787e48b57084c1068a9c898718dc5f440db882214fc2b785ab01b6130c1e745bf897216fa2cac1bf0ab113c63038a6b04262b3a261c4110ade130c2788595000a0e6a35cc56f0f1d1aae11687868cef07140e3802e8a9f0fc40088cb6886b0d9c3638364884710641be42e18a4605f421182e1086a1172170c54f094600da11cc23905c200ba12ec64504b9183627a80c4892b0b5415141d3804e074a0f5c48d09de330205ec2bb017907360778a7482eb01bc21640bd83d602f430640b1837605d2028c0050006015c02880b104e2098a090c1cd0929037e09082e701bd04fe22e82870cee04fa353c7f708e61a7a351c20b0d4d002600488328d23008c15b866e8d0f05dc14585788b97148c03585cb04091a0600f80ca8cdf148419d40cd803a033232dc2d30255194e032805f14d119462a784a3082f105c01b463f837e246a31ec3ef00e518ee20a80368c5b0fcc1b14569841a1e922b1c5690c7e158a30ac63d0ac516fe25a8036834316fc0d041d3899a087c0e944dd89ba1ed22ccc5230b31081e10c82068193141c064415180420542029c00d00a50f4629583d083a7009c0e9416b8a6605aa24ac01f0929133e29f8826885f004432843bd85c210ba17dc41f07790bb617d82ec864b133c19246058c3214a42ef83010c2913de30284f70c011476017814303b2024a127c539049d124e1b285370a3a124c30c85070c761ad230fc2130f511846191831f0229181e1068610898713d427b85a68843110c2144303818a1084181411b894e046a231cb9308a303bc59244378ea22e42139c20d04e50c0e2078036805b0c6401642e585ca114418142238802088a205c5a3097600da029c3b1028e129c029427d85760354244846304f90d062bb82b90a8a0d0213ec28508be116c13e86070a6e10da102c06b05d60f042058204857b009415d80d50a86130c29342af857a0abc017461785320a740174611841e299a301c3e70b0515fe2da857e89c708c427145f985d60a4a252c4a507510ef6010888482eb066c3b681748363009c2a381b082cf008c0b343a78a720e842958563074e186c25283bc849f0e8412745e9800608ee297823a88a306e40e08b2e85cb28b41728a2086430c84017427f88a209fc65685350b89179600981668bb3008c15b833a8b6f00fc1b245a987d600da13ec2890c0a180c29e846283c318642918525092615a413e81e086770d0414240f3880a03ca18ec6050c020c7430f40cb8d3206d4065833a8b4b121c012809f813e116a2d1c45f08ba1686240859388d200da2c5c0130db9158629085e48abb110422780c48a3b0d9c249844902b5146e29086050bb20a1224ec50f0c2d093e295838f071a093c295849c826304c414440998036026228cc44903c5144e1bd84d903f10be662d83ef00c6148c1ed41f986f6))) (q (q (ReplayFast.packedGroup 6 0x229a178c43b0ada118c21d8409087601b435b844505e2008c36442f185e20e5442f8b91081607c43f6822905e511165bd8b7708ee097c5678775012e28da170c06305c110ee06d85d8881310245c741ab82aa2dda063c0c703562df4211820b963603bc5bf41ab818e06ac10582f986b62e1a105c2f916ce2e242f88a3b04161dcc569420b8efa0e745ba41ab83561b0410541ab841610ec0d5444180d230d20d5c1ab01de110458f41ab88a218e4222815503561542222c56f08a211140778ab9164601cc31e863707c209cc2c244418be203bc55c8097144110ee2fc877d02a9082e1058423171d082e1058b69084715bc216420b8ade10b42fc8b77041628f404b877d15a9082e2b7842d0bf22ddc3c38229045a108c56a40c7818e082c1adc0ef1639082e10580c706b610260778b1e8577134415d801d02ae19b423f43f387c205821adc35b170601b41f98b7b0ae60f04114878708110fce03683f3081331d451f43f3837e1e1c114822d15b213140cd4389915e033a1b6c573048e0f04136c26d0d2a09621adc4b10bf20552063c20b018e2df45c48b8b06b62b4c0328c5d14760e540df87ec86b7314c3be82a519be2dd2063c20b018e12fc0ba835b17022e0c5b9822f04ba03745c2435b80da12fc22f847308ba0e7c39d83d8849f12fc22e845f093601b4234839f049d031e5c38b8f1722031c56a82350f0e28f4082c06d18e9031e5c7835b002a041454485f9018e2dda1adca3d0c7e17e45bb42f981ba2e32170c3ef00220d8c17082f886a7152429342cd8802016a105cb6716da082c13ec6c116d1082e0368b6b16ca12fc22e845f08e6126c12f8acd0416001c1ad8469049f10241ec420b802a1dd451a41eb891209f20a4c01100be0fcc0a441d78702055c0f581908007000c002824e83231304269813882a303bc595410187ce011a04cc20b0f4901e604c807902ae1692076c43305621102071c20f04262d8a063c20f18a902760eb8c6a80f304044bf82cd00f2124c5698ae3013200c450c407992fe031c04e8079059a2e240718927037e026451d40e383222e2a03cc97f06da01e40c883890139031e29c80ec813b25fc166836b013a0db45dd843b01c502762f5835300f302740a88078813b031c04e435383220b341018bb7059a2ed41a986d904b9124e2a380ec891f12641528285051630aa243c6330cae192a216c4bf00da10b2240c02519fd09d6254856483cb32d40f28092827b04f414441918a7e03b20aec18f04ea0642080c101004a121c009809908be057402444798516142a232c18f0cf606420a8c53f02a110c61fe85fe87231774417438986a60e241528289184e04d463643898cc2066c0dd8c5317d90d4e1c8830d8a4a081203cc04b061a01e41d080010b3620aa0a8c18108620542076c68d01da140204ec3530096045c04e844306550c3602586dd061a16f41c4430d809616f4186444182fe0ef4017434f85d601ac02683bd069d0b3661384bb05990e762b88204859b121c22d8c27099a12bc01283c507ee0e2c166839d006d1086145802a82bb0574233847901510db62a1839084cb0994239836d02bd01fe00d800b00fe001a1ebc1e907ad0e1600e80c4866710cc1994353870a0d4a1b1c01106c5106e2908560881707a42d541178a2a1292045c08b022d10162798286809714e402540fd87d603f21c4c4670b41035e26d80d68653004419441758ae605d2079c3eb01e50cce337833286ab14a424940418ae201021a9c3890a72031c025848106a5031e29585390302031a1a9c353000210843d64353874214ac28c8816865714e402584110fe20cfc310430d8f320274202800108360cac36e42fd8426103213cc2a305fa0c32102ccdf040a0c7c1e04151899e0542132c49906aa18a2125c2e90c2d080e2a385d882a3102c25b85a281db009404c8431088213f401c84b70ff1031e3cc87ad08d612042af8428808b16bc247827904ca011425580b8811303bc58d40418a7e054420f82fb00ce092c0108465018e080c2268041011203b2130c55d018902460ab8261027202441a946e9953e30cc52944c5854a1312062c15701891b9e0778a2488ab0f1422a83748dcb09cc62a46b59422121455f465d81de2cda328c0ef1671193e29583608333100411a81988c1f0e4c1fb88848c0b14ac1d7842e8b2b0e542ca44b1845e307c1aa81f48873084c53b403b80220fbc21c84b10a5600ec1b24601872621c2194c6010a420ca400883ef087200ec258460180c614841948c5b0872132432845b981ba2f622cfc017001116660dd82db0eda066a184c3090c69146e431828889ef08241f0858289bb00b433142f3836e198a16ac2ab0509090623582f28473008c15682b7036a090411c8288859f188416782d50509122e1fe832688fb0fe43d144458a5e32121ffc66d05450e9e0c085e918c10b2e16581f2874b0fc41b2439780ce30d208bc4850742045a18ec31d05110af606a82bb063902ee05d848f0576146c15e438f8622065202bc3b300ad012e1cb804b074e202a183c3f9064d08f6006801b07fe0e8c11e838c860306e446e42f388ba12bc60d41b1845e06c211bc23707190abe183823787ee0c9a030c061046d073e030860e83630fe435641878372066a07dc0fb09ad022e30c852b0a8a009c3df81b1074a) (ReplayFast.packedGroup 6 0x2ab204cc48b179e02644718aa6824300241928121180630045fb8c070c8a0ff414a412180120c9412e812117fe122c606425d803219fa090c325001204845fd8bf914b21c9c104825d0452197a090c4b309160c6460482db056e0a2c66c4009864a17e4090868700120de2090c5f9024230045e8875914b504862fc80ef02410fc611482090cbd0c96086832487d32f6c2b48c0e87bb2ce42b48b5287a32f7c5f182f317b50f065608307158d02960528036875f0f9c3b4438987d21952194c52506510e1e1ca81c10fd90db625f80e10dae1fe436783c885ef008c66642c185820bda1afc01104750d0e11884e0868306dc3004339817e0cd601e8b20865b2fdc195c0ef16890c660af8a5c862b09d4168c03d17050a8e12382758a821762139c3f90d5d094e01e8b90848708340f9422f97b218d45ea420b8ba60a8a0c1c4ef0191037e0338243056e198c0c186b30a4a0b4406f4129840604a20fdc03d0ea104a600f834100ca0e1415b81290c15075e13a8566832309cc21c4121944e2d243ac8b368173048401740a98a2a186c1d7861480b7143c28a84708087140c2868491015100f602180790b0e016c01e8ad103222d9405c872b19bd064608680b9808601e42c3805b007a2b445b980b901cb1df45b240b980f2161c02d8ad116e602e421d8b7c817301e42c3805b04ca15b45c2403d807a0b24021403d8b0e016c021807916e602e45b2822f02ae037400e8b85007a010c04f847b033a0a94142865b022902e60fd8384808703940218b8703222da42c3820b03ae2b5411a80b883af161c0eb40438bf2010a072c58701c9010e2c380428323161c18c40e5808603940c981d706da0d6c259819083af010c186806b05d6082c2fc81d6832303bc0af8ab881cb1b040868042810f1df45b4403d8d5a0fdc01e404381ca2ddc105804315aa08c40438b8701730ff405d8314810f03945bb804315aa08c410580250176094c5c9825d171d010e0728b770416008463780650ee6010c5b4822f010e055c19580b9091a064426084d30f1a07d20c8cb6916ee22f41c040e582aa0c6407286c101de1df455c40bb817a02ea072c15501ca0c64105802118de1dcc1db806502ae0cac05c848d0d8208bc0fa82dd03220e020e9c2a505ba074a195c50d0a0a0962072c20b06320d6c043c413010e0392021c027197e0e1415b815700860e1a192c547056e109434a88d08633080c105400980320022105c24704150c563568b92854713bc260427189a61302129c0f30f5a0f4405e8511065500f62d7837d019e09c401e861104a5092e1c4837c848f016c123824b062a0a8c56c86a704b6023218ac05b011a17e45c542c980ce30d4175882f02ae0f2c1c08139096e19e417f813709cd09e625f817480b70a8c123808d00b6092c120825b80d60bac41783cb04f1092e086808c80b7091c0f582a3011a043412d8b6704962b4c02d8b8c8547091c046836b049e0b2207ec57301f909261f882488107004404140fd8a5e11ac24b87f7096a03f425c8592848f0a8c21b409180de30d42b982eb0122091a151c2a304b6023418a8ad5021a2da4166875d17250c56046836b0593019c17585cb0a12055c164813909a61a12151c25b01de0c1c58e425b8bf20232113c3c1044e091a12cc4c103f105ee2b9806f065a0ce412c817a84ab1d4c2bd816084970fe42008ad283f7055c15b86730af20a241a3812104960a8a0d8c2b706860a220cfc51308b904a60ab80170d260cd4094803d0c1a1242021c0430d2504ce1a180d481cb00740ab869b019e09c412982e9063e074a043c01d0b5e055c036869b019e021c0728319027102360cf808d026606c45c5877306162b620d8c133033e2dec0468b8b06d60374243831516da06c412d8ad904aa0fec11683c509f22054257862703f611720d8cb8b01ba2e5c18a8b6d147e0dac0ab8065003a06c422d845d090611ec25b80370aba0c7432785f117290c762258325019d0c5651f83850bb22b6429d83fb10ca2e520cfc13317221d44099c08d02662dd40cf847d16ed06c62d7835f0629067e099815480a30e9c2bc82b7068e0a8c197833f033e014412b4133836204cc046847d06390d0e16e8628863b1dcc569831d0efa2d9a18ec0190682088c5c641b1826611f40d841fb83f6204a18ac4670a120b2422c80b8836304cc046836b03622d9c063852b045e0dac3be8ad30a12055c03282c9096e07d416e82870cf204e20d8c13303620ae61a085770686151415c8181092a0c720d8c08d171a0e141118ad282670c54099830707f203ac3578a8882670f740998315147a2da431f8b8f036206ac5c941338ada0e1409943dd860e0c521c2c2b702ae1b4433986c4862b02345c3808d06b50b26289815700ca0b240fc83610a1e174c1c242f188ee126215ec6370b0106d625f849682672e445c9822315a90236046806d0d6e0bc429d82ad00460adc09982bd036a1a641f1825705460ba414142bd803e0ab415b815711361b420d5c537057a134406a861d0c32137a046c36b076e031c29581ab011a181421783ab0a121b240a48037097a0f720d5c315086e0c540d584090dca2c5a204c40901de2da2204c0ef0816315218ac36b076e01b421684bf049e10ec22e845f092e031c234839f07b213d4215803f088607ac18a42f38802)) (q (ReplayFast.packedGroup 6 0x7942d6843f00720d9208cc13d0daa0eac1b284490ad6076401786690566046209ec0130a6600ac14b804908ce11a41718459090604f401b82e907560b6c01742e18026052c04e85af0efa0b8458582b514e10bee283816310010b5614b82d485cf0b3c3c8851e85c70a6c17142db8b8607642b542d195561dac55842b5841e0f9c2c288930c560f0a10dc01305b507be0db841680ab14cc00b8054831b00bc17382d0828715c44044141844a21440c6409d801e017c299804907aa00ac233829b052e050c04e866905d2050425d83ad074a00da0a1c00f0a6600ac14b829b0092119c1ea81ef028507f602f800f0b960bac1de81fd19be086c100831f005d02160078533010a01220efc2b503bd017602e800f186905362ba8352828700bc0a1809304f6153c0a684830da9027601781430139069e29e82b50c92069a17cc53300560a2c0248461029601e417c877d16090be644a857d0ba90b8629982db80560a2c37042d185660a220f7c2b303bf0ba414441c386d20d9c1d883cc8017002c1f240758b5e29ba02ac00b03be01d41d981ef03860152160c5af14210ae644a8abe855b004c22042a982ea02ac53242a3968a02ac53c429582ea2b22078c41900e603c40a4824a85270e841aa42618ca22f6a0d0c683034216fa12ec19f095e313a11dc013047509160ab802105f6107c130413b966e02fc59f410f821e04ea11cc06b109d080610b818d04de08020d9c1b317a106c610481b0845b2f6c44a8b08844f050c0c641ed83da16c210fc573044d080e44a8afe83e7009429f84cf0582087c1dd41e9804232fa02bc53303be015a0d8c19b036207ca0f0c41503da16b20d9c0bf17cd06c6152877a834714cc4938191836e063e0c7818d0516082411041758a662252054c537015105ce03c85a8829b01e431641498a2a0c72094c50f0291043603c82e0810b0fbc1b14015802a0212072c07903c102265b4808782520022028c08701122b54028800900f22b4412380e5021a2b4a072c051010e022456a846b08ba0d7c2578c4f14cd02b60ba8293095e171a028c087015a2b3c0448ad500f2014456840ad815a021c0448ad500f22b441238ad30ade05ca056c08715b618dc0048acd01122b5403c8ad10d96299c0088247157202b456e80f915ae0ee429a852b059e012423085d10bae0a2c143828505ba0a9431885ed06b902b6043808901ba2b52044c551010f0224056808701ca2dda07cc60910de03e42e840e5873a094a043c0ad01120024043408981ca022437684b301de313c53940e586b60224077833881130394044410d821a031a090c4af08ad043629a860681cb0024056827d01ca0024123836b015a04341db856f018e00ec09080ef14e6199c58c412196ee102c3bc410d81ca02b408684fb06b504363be8b7681cb091c004836b01ca0edc02c80c681cb02b417c80e50a5613ec1fd83bf0d7a0f9c0088a8881cb03942e583fb10ca13ec09040e589f62e3a056c009021a039403c8b6505a217a40c0846b074e116c22e835f14722a1c068839d16e608b427c829d069a02b40a6847b0272196c1ac40e5821a01e40c88b7300f2043400480e48323002412d410d848e04342b783b702e701e40048172821b002408682470ae20c2c0c8410d801204341858b74821b1df4086419180f205ce3c780c6821b0c2c5b34051873a091a004c10d001205cc01182b703222dfc028853f06750646004817300f20c520b9c00905450436229810c824328f400686bc821b09d402840af87c220ea028c00904a600240fd4019848e0b42004c2750e8e002400c843b00f20144090810d08e62bdc3a08af080a30434577401984ea006400480af0bb2048406d847304be07a434f857905161b8c60882db00a2297a057c009003210ec086812108e61a7c0574121856e0a2422f8135032d02be12f8bde803309d400c409985620aa40d181a1005d00660048099021a006415c8079004615e4093828b095a2ac204cc00900f20264011810d052a2f5204cc099001201e408686e300a215e4145826517a60b6c5264099801201e421d8bfb0bb206c42928205179d006603c85b88013002404c8019015d03a635e8bda803309d412e80190e8e2bca00cc25d001a00641f486910d7902be13a8099001204342ec85790a760a2c6158a5117ce0e1c5f2409984ea026400480af024200640744121803203bc27d83dc8033003400c8cfe815f097404cc2750ada043400480af0132048458a83071619048609084fb0ad23052090cbf317c6100422a40e981de0f0204cc0990e8e2bdc1838af0813303a429d809908ee1a7c1e840e988ee03a434f825f18221d6452f40e988ee1a7c42f8a4f072a2f72057c10d001203a409080ef16862d8412f8231080211cc31d80ae81d303a4086812180461b24278868681d3043400480e90a5603bc42f8393085e14ec01182b7036606dc0c8817281d303bc1798a2f16be1d6459f40098012080c09080e915de150404c40e981d204862b6812115de008c351812714d904865818b0715fe17e457e84b30611002613a800881d3008c15b824480130024090853b01d2008c15b82ad194a1a641f1825702d2184425081968243002429d82388133008c38640098ada002419281210132300c5fb8bd10706301a04cc09917aa008c14ac6a3024e) (ReplayFast.packedGroup 6 0x3341b083cf0a42148c2d340a785160dca02bc10b043204241f683eb0ae601bc009805703ba081c05b4057821604241f585f3014e08641f6857300de14c429380570542188c10381e101a3056c20d40b78ae614d40f68415080e056c1d440a78216086408483eb002615cc0378531014e081c0f0815b038502d6239835c814f076c423409d85ae062a01fc0790a660ca401f409b81520e8421a407f81de2aa203ac0130a661afc177815d066e222a02ec00f044d015e29880130d7e0bbc0ae82d90609005600a81fd002a172c00a805702ca0bac0c2865e80af0054029c2eb00d60d3c10083bd00730bac66f83cb064100d6081812a80670cf410e8366802b02cc01c80ef002600d4019801516822cfc0d18441157900e60198035002a00e45f38be90026068c67f801d15e500d600a8105006a00542c380330a6618e4029813b144a2d0c26386b91679014e07780358066005401c8b3b0a6618e45f5803500ae2f945f484c301f100d60198039002a14cc31c8beb0b0e06cc52885f10d722f92019c033001e052c00a8033007214cc1948035007f08f402940338166004c2998033007e017407788950bc22b1a02ec441002901561b28cb306d100fe2998015007e15bc036810707c2110444a8a65014e2b2201fc0ef006702cc00a8033007e003c240405380c6003c2998c5b01e60dfc19483ef085e32cc213809a807f00cc00a8035801e00e42998c5b062610bc3638cb30a1e25ec26c83c9016a10ac05b883e8067005400580150066004c2404033802a00e40198b5b14fa14cc0098895041e2b0c0b08c5507c201cc5ac4033806600e4009853301d100ce01c8015007e00d423080330a5a01b4009805506d20ea40ac83cc806b00e400a803f0066004c2968015007200d4029820f08821ae458887a5182d014e01c80150a5a00d42a588950bc200e422089650da6083c2dd80f5112616142c0828d051e06f416f8388806b225403a4033876e00e401985330026110444a8b0e80670e540df87870be21dd435583510c7e16541b8855b006a00cc115843d09ca0b1c20182a70cca1ac201fca63141e083c0b0877918aa0f8450d807314c1006e0328244802b004c0a5805d002a2ce401c80ef17b5005601c80130a6600fc03f801b07461edc21a851500a6129c24d801504ee034203fc03f00fe0174009823301de2d045128b3d096609a41a8403f80fe017401f865c80ff017401f80130a6600e45e88be9013a294400d807f01ca0e8c3db8be517d610d4230876b0a2a014c24d828b002a0624068c1e901cd027602e8039007e2f44361805d007200fc5e880130a66064c08c8a9d17ca06fc3c381e9068a2bcc5f380d103e600cc286809c80bb004c0a5810f00ba04a4009853301de22540f48ac08253043c02e803f0655043e02e803f002614cc01c812918b202040878c3701de0ae2087c0390026316404080ef021d04a602e803f002604a405d8233004a050461b80ef027a058c259814c82c7004c14a414d802614cc0a6414181de05020a6c895158a2b2c0df891b10e20f143078ac68283004c29985af112a0404532413d802614cc44a82c0825303bc00985330b5e0ae200ac01b047a0e8c3db853f086a1b1c00a849b08520e2a08cc5390a6605cc009858b10ba205a087c2a31699017602e8013186e00e401f85330d86080a074c5af0405017601c801300ba16bc087405d8072004c2998895056a01d201fc03f00ba194402e803f002614cc07786bd0b5e2af201fc05d007e00e4009853301d230dc579405d8026052c02e803f023203bc0098533112a30dc5604125802614cc01582e3052e077c28e4119802614cc01c84b3186e0f0c1f0836506d232cc075812880bb004c0a5803f0072046402e810e823300e404a81190a122b0a08cc095002614cc01c80eb02321424588819101eb004c29980f50b760a2c0d886be81eb118407a812506cd04662848a1a807f004c0a58039007e098401f8013023204f42d784fb157904f60778119807200fc009853301d216bc579409d872610d204ac0130a661af201fc055007214cc0098095013a0dec01f810f002614cc44a84fe821f004c299822c807f00e401f8013021e046407782948233004c07782a8821f004c01c817501562c4201fc013021e05d401f410f802605d403a4055802614cc23282ff00a902764bd84c0812b1b1c0b1836880ab084410a8368807f03bc5324039813a0b8c01c82eb069e337c1e58669054a00bc10b80950cbd00e6171809d0a66004c0248211007212fc0368cff021e117a01cc03f00f214cc009802b05160124230814b013a037401c877300aa0be409e40398a66004c024846702960374167802b05c60274108819308de046401c413d8b762f5a08cc533002600ac14b804908d20b8c08c40398a6601e401c814c807f14cc009804908d204f425f806d073e117c1b2803f07b104f61708533002600ac14582e3013a0124108846708d211840a58079032605040d080dd059e053409e845f0daa12bc1d5836507c20f0a0d0c5bb17c105061708533002600ac145804908c2052c0a087730b762f8435e8af8828314cc009804908ce052c06e82cf00560a5c171809d032600e40d08093036e076401782e90a3500e629980130092119c234802b05c601e417d8141006e0cc42e0864d0b5e)))) (q (q (ReplayFast.packedGroup 6 0x99407c40fd807218a45d140ed81d200e601c8baf00f203da01cc03901da0b2412d40ed86d60bac076807d178219f406a80fb89f6010c04c40f981aa2f3201cc0130a6600ac14d81fd002614cc03582eb069e080401c40f7827a2f02076cb3304f203e2074cba301d20db454a40e9876e01c403684bf01d2093c21680990c521892074c2dd027d038610685e2809f11840a383930516173c027407d81b201f206fc5090131036606c80dd1776037c11d821b1771037e5b386a91736081466f8647054a0b2424c81d104b50366291853316ce1aa41028b9a81370a4c04d40d78cba2f4202cc53300b1034e1ca85590b66184c1b840c181f60d040fb40a78026059a04cc0a70a2d0166009818e806b037406080d9006a0264053801500b2096a060c059005a036401a8099014e0054060816101d613c2060c3e10329026607f8008811f023c0bb4059874e00d602c8035014d016606c80090866035c29d81cb062e14b40eb82e7023e113406086590bca024c14d809910cd00d603c8015016e014402c803501a5016600a80510062285a01ac035005a005402880d9006202b406f8059143d037e23e8a18806b005402880d9006a14a40a18031143e01e450b80fd0482286206cc0d9014e037c00a8051006202c450e40df81be0364053801500a20e9c016898901622b1206fc0df01b2029c00a80510b9a0e9c12d40df81b2029c00a8051016e00d457a8abd0bb600b206cc009002614cc015804908c20a2c06b85bb0059035e004803501da213201ac035014e005402880b7074e034e0188a14806b1b6c004402d81ae00540098aeb004600b467f8b0a805b035c00a8aeb076e034c0098023000e14cc219802d056e00d4098867481af002457580b704b62be2069c01511c62baa016c02b086604bc0e48663005a1012053c0d300a2004c299823b009200ac0538aea81a7037457680d301b612fc07085270692117c2b78adf08e6123c57440d381b22b7c06b805104861a8406940d781ae0044299842101a5036604780d381ba2bb40698aeb0c6e035c00885bb10de1184573852b0091035e5718a6901a62bac03c83e701560efc56f839d0d2d034e2e48ae300f22b842fe83a7092e0d7c3fb8a13095e29a42398c1b0eea2ba45738143056a2b7a04ec115023a1284169809c81a30a6c14140c7801a0ee41e68194807b00f45b6409f8dce294203ec151176501de5ce805781de2c9a025c0df001100ce02584110b8a0cfc3108791022d006e00d80ef006614fc04f803300ae14fc0638535020614940918599020a289202bc0330a7e14f429a839d002a015c0a08050808714240214057816e02c459e40338066150429f80570d52046202bc53d0a8201dc59a807700ae150429a801b0a4211dc036885f072601f41ba836707ee1184090839a80fb0034087407781de006a02bc5410a6a14fc00d803300ae01dc03e8bb509f62b9a03ec541003605442a085350a7e006c019805700ee03a427d80d118ea0404329407797562e9c08c8759148604040758a8c80af00cc2a085350a7e015c5d585af0022003454680771485015e2a08535003614f403e8bbb176a1dcc02b407d8a82006c29e807d0a12040454b407d8036150403e85350a82034a019c0330a8214d400d853f0a7a2d945b58b7100a211dc3ba87731469034e35d84c701a503462638a1280fb03bc27d87731575015e23b8775148900ce00d854101ee054402b8013003614fc29e85350a821494290800b00da0424264810700660f341f680d7057e034406c847700f9036635d80d90eea292a06cc0d90eea2922084c41500da12f41cd40578276150429f80f7174e0c4c546853d0a6a004c2908057173201d4107828b044202cc5d740578216042402b820907c205845d7413b8a7e150407b800b174d03de07b801b0a8214d429e853f0276212209ec0ef166504ee0778b35021f2cbc2638a2281ef006c29f85411092150400d80ef09f6227c55d40e98a8214f400d807d81de2cd200dc541003601f41ce8b9c809f013c177407d8a6a150400d8bbd0276022429e853f0026052c5e08bc3165a2ea429085af021e2b94145813d01d21dac5d981b708c203dc18983d706d201f4547413b8a82006c29a853d0a7e04ec2908ba9177a2ecc09e8ae502830074032812718ea010a09ec3fb0d7a21940068a468277150400d8329151e14d45de810504261c9c523412380de048a00dc0150a4a04ec00d820516ed04ee29a853f061a027c094c0b117c9046629282051731043e290802a82070e7459e40f981de2f0207ac849175103a63b5878110e100ee2b98011072e00ea073c2130c05034e0778a22816f1aa404f80b701ce02fc06940e7802a02fc03c8252816f02dc00d80d3802a07ea00dc09f00360054028801103d1006e00a801b00a102de04f801500a201e40108c6f170e0ad4544409f813e00543548050813f027c06980e90a12039c05b809701ea03bc07885b7060228ba07ac09701de03d205bc0970d4602dc50740f5816e282a074c50901a6027c06380e78ee6010e00e8157008607e40c184c081a71dcc15d40cd89a2035400e815705ea0ffa063c3b7002a064c06386b90031027e06e86a9013d02de0dc84e8813f142400a8019006f1dcc032801d033e055c0c184b7013e116423d80370606103c0a4855d01a6) (q (ReplayFast.packedGroup 6 0xadc1c281570cda0d1c05c408185d2322a03dc03b00f2293459b8bd703722622035c9891579019611f824d005d018600f883e808b11843b5403b8096337c1528045105e0a2c0bb803a809b20bc66f828b054a05dc022c3f1033900ee025801500f200a61ce8018804303bc000c021000201ec0258015066a00a45a88b5300ca28a40228b45007606ac5aa404580c20f1c047403b80960b341788ac1054a073c131402985d602440258193025a09b42654021805201ec025801516ae06ac0148b5d0052012c00a833516b200045a7807b16ae01945158091158608d416686ad0a9a2d1a000c02900f6012c00a8335076e00040108b5716b22d7401d8b4707f21ab4114823515860df40ab820b009900ee01d804a80430084025807b008a005419a830700ca019e5a4838f144d0086022804b002a0cd403d802906d612cc025815f00422b1401886b480430edc2848020808b012c00a833500f62d7c0228b4b055e0202022c001076e00a41b584fb158e019c62e8042800301ec0008b5f008a02f45a540458002012c00a833500522d640228a2f0efe13ec0c38229098a2b1a022c07b00022d7c014838f16b1000600083070052012c00a8335000201ec5ab8537009601ac2958199158631741c88a2a8003012c014807b002a0cd40008b57168e00ee0188485145500060258015066a01ec01d8001071e00c451340018a6e00a429583a1046e000404d403b8966057c5a48045158900a60258015066a00a401d8081806228ba01dc02900f22d2c03d8b5f001a065434e83e1158e1da40638b528053012c00a833500f200a4006803b00ca0b2406440658062012a01dc04b0052003401d807b002a0cd402580650ae60e640408a7e80cb042c0258031018900a601d804b00f20194295808300521a741d9819501420f8426a80c7019a14dc1fa84490ace06dc4938034818f047c06340cd819a1ad43f98ac0819b11d45aa82cd1689020e01d8065009600540418334818b03145054083809614ac03c839701060b0c01880c99466289c1668a108107012c2b9803101062842062ca3105fa28a2032c04b00f6005419a8a7f00ca019c62e80818c3e28b2032c07b00ca2b1201dc04b002a064c040803b124e073c172403b839e012c0408235002a0cd401d877f010701e4513830b1451020601a8011072d01ee025801501620cd2032c04b16be314c0328b510096064c0bd8015043d019611a83fd0862165c19384eb061e054c338868880a705b4089404b80a6012c0bf82b7058a0452025c04b00a701ec02980c50a5e01942fc807d073a2efc04180990d7a0044040408380a60314417829d05160bac1e58083011204dc1ab865e818b00e403d8053010602240628011165a17ec54740c580ca17e403e839702060262041c0530106006c2b88c82810701ec03280530bf201f45df81fd010309cc547407b80ca17e403e84b300f603bc634809908aa00a41fb808100e2014c2fc801d803a092c064850f04b1020600e80f680f717e403e806501a603bc0664065818a009403285f900fa020403d80468103020c0e6806480f717e41f3807c80cb014c2fc807d00ca01ec04183e7151d01ee01280c480cb0314012805301062a3c2fc8081018a02240328a470426008403d809880cb0314006823880430bac18680210702019420e82708103033c0624007802600940408006819f004c11c40c581ea014e03c81230216014c0678a8c80a701c406285330026014a062c12300f22ca40918453018a042c2fd803882470b242fc8121820201f208fc4b902fa19aa08ec32f034d02a629580a88233005403e40a38146014208bc25103c902060f38080822b0b540c6411182162952087cb7f002a2ea207dc25707a6071404940f1867e0cdc11281fe81ab042c01c40cf83fa2d94284816f04b50316044807916c9008601080cf071a113c06240d389f60262066c773144501960328266815b00dc5968a230b9202b459a80d505ba0bac59380cd013218a407881f51662148429185330a5608a417280d3165d03362d78013019903c627d862902a218e459840ad806e2cb451184770eea2cbc295837507ee217c1c985eb015a0544036842f01e22cc4179864505e218dc04c81d30c6103c653a8a230ade0f6c1ef80f107c212bc04c825510762c9a056c36b076e03ea01bc0dd015a01f4087830b0132142401b410f966202b423e807c815b037459a8637015a2c9c2118b31021a18bc11184af033e0262085c46b02160a7422d852f021e143424f86410bbd043e085829908d611741d381810256043c14481350229043e085846b08b611741af829d069a17a414081110271042e235845d0a5e179c1768286821316ec01c41038b961af207fc0ff088200d403c8b990dae108c239825f174103fe0088013164e2a2c5b185fb036a00e207ec681001103de6378a74814b07ac5d8403981fe2dbc01c801301ee01e40748baf00fa029454a85af075e0262052c0ff16de004c07e80ff16de14cc07b83d50026040c1dc82490149040e07b8079020600e4074807d175e0fec5248865178d040e075803901ee03a403e8079175e1dcc04c83af15290406185809881ff00e43548ba281db00e45d180ed0d522dba07ec5af013103b60768099002616ba07cc24f013103b607b8039174603b403e80fd05ba) (ReplayFast.packedGroup 6 0x44075842306162a6a008c017005a004401b8019001200ec21180310616293a00bc017006900de03c803b005a004400c810b17ae2cdc14885bb00f602c423080a117a5004603c8011007600dc0168b98806f004400b803b005a040407f807c805b1aa400cc01700a200440858533002a018200bc24f002e00b400c80150a1200ec542825d16e9005e00c802d0a1200ec3b980170062283200bc03b00321dcc085802d002e187c52a4017842600643b9802d197a005a016c0b7003300642848011001200ec0858039006e2d8c070802d0076004400c803716c6142454580e10216103401c403780321424354803700222a0c08580ab007100de284801900221aa4541820f021600e4004802d80fa0fcc0394019802614cc015853300260124085846100220a2c0844017807600c4512401184ea0026004801705120a14008853b00890046085802d0022006405b805908fa00ec01b8be0805b042c01681eb006e006405b8059002a091c01d801705120b745fa80310c6a295425782cd0b3e067c01a405980762fc401bc017050a0a2c14482dd0b76206c3a9402d805a006400b82850516016400c802d002e0a141458039006e0024296821a80b30a7c01bcc2b048d00b6086803b00320024545810b0a5603a410d80e3164e32f412340178032016412382a5001200ec085802d016e037415582e70062066c0db80370aea1e2403283b3002e1f4413f856a80cb042c01d8a4f14aa289418585fb006a14245064037821600b406e82ab05ce0a94004852b0032036c05a86d6805b042c01680118072006402c8247007600dc65e80e10022043461b812080b300b400480150a5a0162030c013009206b401c404581fa0a5c0d74019803200b63718008803300ec03c801917aa2e6400a8b7303d62f640188a4d005a0a9424c8c5308e62bbc22f8c33095e0de43528090805b07ac00c807900762f645ea864505120b74318863702162f5a00cc079003202dc5d64019816e07ac016807d003201e45d8826501bd00b60868019803202dc03c8a8d041e1e9407c4019816e01e403e8a8d041e0f9c2c681f0801301e4016810b001202dc00c80130a6600ac024828b08c201145d68bab01da1dac0524045805a018401a856d0032004c299804908c200ac1458009021601e4022808f010a01ac0328c0b118a2ff2035c01900f200b4009853300560a2c085856d00921184022808f010a018401a8009181223145fc4065803201e401680130a6600ac145810b0ada01242308045011e0214030803500121dac60688c517fd01160308035008a002403c802d02160d0c605406180ca0062022c009041e0064009853300560a2c110401980f20064004c079005a042c01d837717aa2f4c5eb8009173200545b985db166d0026085807900762f5c2b68bd90c12230c0db85550726011400480b916e62a641bc81c10c06031c5e74045812613dc26b40198d520062016c06100d600242998045005a00ec03880350866043411885750d1e149c15881a500b901c6030806b00760024009853301e2012423381a90256008c15b867502622632035c061003e020a032c01f0866004c29981a9009200ac236829b00ca198c135867680c30184299821b00d501860168247041a0114030806b048e0af465e85b5165d01ae01d806b011a005406a406b8d5200b2030c0b700590116016810b00c2011405b8038808b018401d806b011a00540098533178a108402280dd1795011602285330dbd01ae0168061041a32f405b8b3080c301842998013007601ac038802b0536020442b80fb0cee198a035c0610a66004c0158049051611840358ab311be0434589830b182101ae2b6810b00d6237c08680350616304c3b58c1480d72adc3b58ab480c3042c016824701721a8c55a820d197a2a02016c03b00d60234299802d002a15b402cc21b01a900b601d806b011a004c00a80bd018a00b45f98afb174a01844228aa504e62f8a016c03b017a01ac04680c5002600540168ba110ae2bda016c013021600ec2da8059019a1554064860907f22f84422802c819b16d4299803b07260e5426b83e10b060824049812f036e230c08840c9912e0dba02cc5b5002a035446181b700b1031600a803b01922e840628ba48193042c01d80c917e62fd4200886514ae072402c40c9821600ec0628bf10c1218dc027c86f009e1742062c4010eae097c2da8591072617b426b855707c206dc20b858280d700ec05e806b02de02e406280c9154217ec59f40c982de02e42b68009007616d41c380c701922a6c552864507f21642064c5b504260af2063c03b012e28342fd8a24818b05bc004810b00762fc405c8aa301ce2f8404b8387022101ae03580b101a901ae01d80c7018a01ac04c85b5019218dc3ab855302e21602064c03b13122c9a035c03b0376249c03540c7974206ec4c48b3e818b00ec28480c70192039c06c8097018903260dd8144818f2a2c0dd898914ed03161c38a40817b00ec5f680bd018a091c063807111be1ba40188b9e818f00ec0858bef153e17ec59e40c5807600540098b9f11be211454f827317b902f601d8bed15ea02f404685ef002600ec12f86bd08e61b5c5ee40bd80762bd40858bef167a0a442dd889104bd003e00782f68173237c0044091807601e4117408f85a22aba041c0810af2))) (q (q (ReplayFast.packedGroup 5 0x41c0578a8e8037002404380b30012021c009880700be002404381a90032002415b8087002614cc011816701e2007c26b86cd0186016c236801a803f0024043801f028e016c26a8028803f006400480870026059c29980f100460adc06184470256006e1da86750a8e007c00d81688053002401182b7010e004c29986c7196611c40f1811a804f0024043827d004302dc006c00d00330064025801500520024025801500a20104010825280330134025400d80120064006802717c900360048019001a2ddc00a80a71739009e0048019001a2ddc00a8b9d0ada2fac0598be9004e294430480c100020e543ba855b08e606dc0cb866301260bbc19181d4804f002400c800d16ee00540d48b9c8033003400c853302a900660168027002a00c400c80988063009c009802303520adc199829b051200c4049809d063619da018c43302f21372016c027002600540778857164d009e0068154803f07dc0e381c5004e151c009859d00a6032c0b5401b856e034200cc00d0146005402b400d803600240068af300620062006c00902de021c007801f153a00c4528800d020a31645ed83af0002000c094401f8012006c01880eb14a1006e016801f001203bc0828b3909661dcc55e84fb02be000459f83a3003617dc478402d805a00c6004816f010e00c4007402d81de03ac512401f81de2894077800902de021c007861f14ed007600487730a12007200bc009017e03cc295809b0065003e004804b0d5201da000c001016e0024007808701e9003e00b800f14f20024007807f002f002400a80f5002e029c004801f016606a402383e109ae1b34251805b0769007e00480b3000202ac60240178012005c196400f801e002400a80f4802f007c004802d002a005a016c009003e301400a8ba90ada301c31b802d18021824027402d801200540538ba8803f0054424806d0046263200bc6db1751000600480d700960054014804b002e00040588b488003000402580170a96007c5a2803100cd007e00b804b00de00c463a8a26802f03bc000c0090096064c0878001037219f452d40018012012c0c9810f168e000400d85711312053c602400180121d740258c030012064c087892715fe00c400480010ee60e145234001801202dc000801700331dcc5284017802e1a2c00480428003006407782eb0696000200cc0b70ee61b9a00bc00900d2005c05b8c5d0bf2027a00bc0970096005c52082ad0d5228d200bc00900d2021c00f898c802314bc1d0808b0c32158c26b4009821600242118017006e00641858011005a00ec01a8cbd17c100d6016803b1671004600c8213002e00b401b80090076) (ReplayFast.packedGroup 4 0xc31c80270a66004c015828b002a002c00d801d000e02640008009004e005400d80130a66000c00280a9086a0e4c00f80ef0eae2efa00fc027002a006c3ab8b30800b009c00a801b0072004c2998221003e0014549401f801a009c0098533041e088200ec0b3004d002e0138007002614cc03183ef18b612740048027002614cc0598054800f0ab401340038042001c001800b0002006c05f803c800f0024001801b00a2022403e832707ee0072001c00b0002004c2408002800b003400a801b0c6e083c276857f1521000e059801b0016000400980150072000c26b86cd102e0e4c23080070012005400d8bc3000a2ef2003c6cd08c2135c1c980010026205c00a801b007203bc5978b35000b1dac23c88708007002c0018001004a2632001c3e1003604643b28009001a002c000800307c2005400d80390232001c00f847300462f0c5de83bf0c1217d43218005177e163c2c481f103de155a002c01900060014009801b110a212c2d681e9024e045a011c01b0622046200fc00b0002001466883e10036005408c801f013200241df804707fa2efa00fc01303d1001e00480068017009c0098015003602cc01c801f01de16bc04c84fb0232002c056401f8012003400a801b002616bc04c8bc3012a0464005806d148e088c5df856f0626)) (q (ReplayFast.packedGroup 3 0x6c00281190026005400180bb0b5e034c00040078012009c00a801b00162a3c00381250005001e0068009004e005400d8005023202cc01c800701562a3a003c027002a006c05985330026000c015829b052e001c00080050232004408e802f00ba1af413d826f0ece0262008c00d0012006c0138015000e00045de8bbf09c6037a003c0bb000500160028007017e000c2a180270026004400b4005804e02cc0028007007e009a002c019004e006c00380030a66039405f807505160012003c01d0b3e001a00ec00d004e001c04b80150036026429980030c72002c0998a9280170034107800d0596000a003c0270a66) (ReplayFast.packedGroup 0 0x42006c0078007004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26312 : (runProg 6 (evenMask 217) (s26312,get4 s26312 0) p26312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h57 h61 h74 h75 h77 h89 h98 h118 h121 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u61 (R u54 (R u49 Z2686 49) 54) 61)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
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
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s26312 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5550,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1089 u81 81),Z6664,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1996,Z7776,Z1996,Z1996⟩,(R Z3047 u121 121)⟩,⟨⟨Z277,Z5758,Z277,Z277⟩,⟨(R u89 Z1281 89),(R Z6913 u74 74),(R u89 Z1281 89),(R u89 Z1281 89)⟩,Z2226,Z3452⟩,⟨⟨Z478,Z5907,Z478,Z478⟩,⟨(R u96 Z1558 96),Z7139,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2471 48),Z4815⟩,⟨⟨Z924,(R Z6188 u74 74),Z924,Z924⟩,⟨Z1801,Z7533,Z1801,Z1801⟩,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z5381⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5580,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1142,(R Z6750 u74 74),Z1142,Z1142⟩,Z2023,Z3101⟩,⟨⟨Z299,Z5788,Z299,Z299⟩,⟨Z1348,Z6978,Z1348,Z1348⟩,(R u112 Z2275 112),Z3618⟩,⟨⟨Z579,Z6020,Z579,Z579⟩,⟨(R u96 Z1604 96),(R Z7211 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2506 113),Z4960⟩,⟨⟨Z968,Z6376,Z968,Z968⟩,⟨(R u98 Z1847 98),Z7574,(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2827,Z5415⟩⟩,⟨⟨⟨Z180,Z5671,Z180,Z180⟩,⟨Z1185,Z6806,Z1185,Z1185⟩,(R u112 Z2061 112),(R (R Z3208 u118 118) u125 125)⟩,⟨⟨Z346,Z5824,Z346,Z346⟩,⟨(R u32 Z1420 32),(R Z7045 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R Z2342 u125 125),Z3829⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z6076,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u96 Z1653 96),(R Z7235 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2614 113),Z5189⟩,⟨⟨Z1005,Z6440,Z1005,Z1005⟩,⟨(R (R (R Z1895 u5 5) u53 53) u165 165),Z7615,(R (R (R Z1895 u5 5) u53 53) u165 165),(R (R (R Z1895 u5 5) u53 53) u165 165)⟩,Z2876,Z5475⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5720,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1209 32),Z6865,(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2136,Z3333⟩,⟨⟨Z379,Z5858,Z379,Z379⟩,⟨(R u89 Z1497 89),Z7098,(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R u48 Z2404 48),Z4754⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6138,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z7288 u74 74),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,Z2670,Z5339⟩,⟨⟨Z1036,Z6572,Z1036,Z1036⟩,⟨Z1924,Z7664,Z1924,Z1924⟩,(R Z2994 u121 121),Z5503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5559,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z6704,Z1095,Z1095⟩,⟨Z2007,Z7783,Z2007,Z2007⟩,Z3054⟩,⟨⟨Z285,Z5764,Z285,Z285⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6952,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,(R u75 Z2231 75),Z3463⟩,⟨⟨(R u75 Z547 75),Z5958,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1574 32),Z7145,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2475 112),Z4820⟩,⟨⟨(R Z930 u81 81),(R Z6208 u74 74),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1812 u97 97),Z7540,(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2795,Z5391⟩⟩,⟨⟨⟨Z141,Z5584,Z141,Z141⟩,⟨Z1148,(R Z6756 u74 74),Z1148,Z1148⟩,Z2027,(R u61 Z3109 61)⟩,⟨⟨Z310,Z5798,Z310,Z310⟩,⟨(R u89 Z1388 89),Z7002,(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u112 Z2285 112),Z3653⟩,⟨⟨(R u75 Z600 75),(R Z6036 u74 74),(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1629 32),(R Z7218 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u113 Z2550 113),Z5053⟩,⟨⟨Z979,Z6396,Z979,Z979⟩,⟨Z1854,Z7598,Z1854,Z1854⟩,Z2835,Z5423⟩⟩,⟨⟨⟨Z184,Z5682,Z184,Z184⟩,⟨Z1189,Z6815,Z1189,Z1189⟩,(R u112 Z2070 112),Z3255⟩,⟨⟨Z350,Z5832,Z350,Z350⟩,⟨(R u96 Z1440 96),(R Z7050 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2362 48),Z3859⟩,⟨⟨(R u77 Z706 77),Z6092,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1657 96),(R Z7259 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2626,Z5277⟩,⟨⟨Z1018,Z6460,Z1018,Z1018⟩,⟨Z1900,Z7627,Z1900,Z1900⟩,Z2946,Z5480⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5738,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1219 32),Z6888,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u98 Z2167 98),Z3393⟩,⟨⟨Z403,Z5862,Z403,Z403⟩,⟨(R u89 (R u77 Z1504 77) 89),Z7103,(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,(R u48 Z2408 48),Z4769⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6144,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z7494,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,Z2678,Z5362⟩,⟨⟨Z1042,Z6592,Z1042,Z1042⟩,⟨(R u54 Z1940 54),Z7670,(R u54 Z1940 54),(R u54 Z1940 54)⟩,Z2998,Z5507⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5563,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u54 Z1113 54),(R Z6731 u74 74),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z2015,Z7804,Z2015,Z2015⟩,Z3074⟩,⟨⟨Z290,Z5775,Z290,Z290⟩,⟨Z1327,Z6965,Z1327,Z1327⟩,Z2236,Z3515⟩,⟨⟨(R u75 Z557 75),Z5982,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1580 32),Z7155,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2479 112),Z4868⟩,⟨⟨(R Z934 u81 81),(R Z6226 u74 74),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1817 u97 97),Z7548,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z5404⟩⟩,⟨⟨⟨Z161,Z5608,Z161,Z161⟩,⟨Z1164,(R Z6761 u74 74),Z1164,Z1164⟩,(R u48 Z2039 48),(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189)⟩,⟨⟨Z329,Z5809,Z329,Z329⟩,⟨(R u89 Z1397 89),Z7007,(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u61 Z2303 61),Z3688⟩,⟨⟨(R u77 Z658 77),Z6052,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1645 96),(R Z7223 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2557 113),Z5100⟩,⟨⟨(R Z985 u81 81),Z6416,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u98 Z1859 98),Z7603,(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2839,Z5430⟩⟩,⟨⟨⟨Z188,Z5694,Z188,Z188⟩,⟨Z1195,Z6822,Z1195,Z1195⟩,(R u112 Z2076 112),Z3264⟩,⟨⟨Z354,Z5836,Z354,Z354⟩,⟨(R u96 Z1450 96),Z7086,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2377 112),Z3863⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z6114,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨(R u98 Z1751 98),(R Z7266 u74 74),(R u98 Z1751 98),(R u98 Z1751 98)⟩,Z2647,Z5309⟩,⟨⟨Z1023,Z6468,Z1023,Z1023⟩,⟨Z1911,Z7653,Z1911,Z1911⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5494⟩⟩,⟨⟨⟨Z247,Z5743,Z247,Z247⟩,⟨(R u96 Z1235 96),Z6898,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R Z2185 u74 74),Z3403⟩,⟨⟨(R (R (R (R u9 Z429 9) u11 11) u13 13) u25 25),Z5866,(R (R (R (R u9 Z429 9) u11 11) u13 13) u25 25),(R (R (R (R u9 Z429 9) u11 11) u13 13) u25 25)⟩,⟨(R u32 Z1533 32),Z7110,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2430 112),Z4784⟩,⟨⟨Z894,Z6156,Z894,Z894⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z7499,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,(R u113 Z2720 113),Z5370⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6616,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u98 Z1963 98),Z7682,(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3009,Z5526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5574,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1126,Z6740,Z1126,Z1126⟩,Z2019,Z3080⟩,⟨⟨Z295,Z5784,Z295,Z295⟩,⟨(R u89 Z1337 89),Z6973,(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u48 Z2261 48),Z3579⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z6000,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1600 96),(R Z7203 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2483 112),Z4899⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z6354,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R Z1840 u34 34),Z7569,(R Z1840 u34 34),(R Z1840 u34 34)⟩,Z2815,Z5411⟩⟩,⟨⟨⟨Z174,Z5649,Z174,Z174⟩,⟨Z1175,Z6797,Z1175,Z1175⟩,(R u48 Z2047 48),(R u61 (R u54 Z3166 54) 61)⟩,⟨⟨Z336,Z5814,Z336,Z336⟩,⟨(R u89 Z1401 89),(R Z7039 u74 74),(R u89 Z1401 89),(R u89 Z1401 89)⟩,Z2332,Z3761⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z6068,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1649 96),(R Z7230 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2604 113),Z5137⟩,⟨⟨Z992,Z6424,Z992,Z992⟩,⟨Z1873,Z7609,Z1873,Z1873⟩,(R u54 Z2844 54),Z5462⟩⟩,⟨⟨⟨Z192,Z5706,Z192,Z192⟩,⟨Z1199,Z6848,Z1199,Z1199⟩,Z2110,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z374,Z5853,Z374,Z374⟩,⟨(R u96 Z1457 96),Z7091,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2387 112),Z4735⟩,⟨⟨(R u77 (R u75 Z763 75) 77),Z6122,(R u77 (R u75 Z763 75) 77),(R u77 (R u75 Z763 75) 77)⟩,⟨(R u98 Z1755 98),(R Z7274 u74 74),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z5332⟩,⟨⟨Z1028,Z6484,Z1028,Z1028⟩,⟨(R Z1919 u97 97),Z7658,(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z2987,Z5499⟩⟩,⟨⟨⟨Z267,Z5749,Z267,Z267⟩,⟨(R u96 Z1242 96),(R Z6908 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2217,Z3436⟩,⟨⟨(R u9 Z469 9),Z5871,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1548 96),Z7115,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2434 112),Z4805⟩,⟨⟨Z920,(R Z6178 u74 74),Z920,Z920⟩,⟨Z1797,Z7506,Z1797,Z1797⟩,(R u54 Z2749 54),Z5374⟩,⟨⟨Z1071,Z6640,Z1071,Z1071⟩,⟨Z1989,Z7770,Z1989,Z1989⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5555,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1091 u81 81),Z6668,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2001,Z7778,Z2001,Z2001⟩,(R Z3048 u121 121)⟩,⟨⟨Z282,Z5759,Z282,Z282⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6946,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,(R u75 Z2228 75),Z3454⟩,⟨⟨(R u75 Z544 75),Z5930,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1559 96),Z7141,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2472 112),Z4816⟩,⟨⟨Z925,(R Z6200 u74 74),Z925,Z925⟩,⟨Z1808,Z7535,Z1808,Z1808⟩,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z5386⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z5581,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R Z1143 u118 118),(R Z6751 u74 74),(R Z1143 u118 118),(R Z1143 u118 118)⟩,Z2024,Z3103⟩,⟨⟨Z300,Z5792,Z300,Z300⟩,⟨(R Z1359 u74 74),Z6979,(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u112 Z2279 112),Z3619⟩,⟨⟨(R Z588 u11 11),Z6024,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1606 96),(R Z7212 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2507 113),Z4971⟩,⟨⟨Z970,Z6380,Z970,Z970⟩,⟨(R u98 Z1848 98),Z7575,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2829,Z5416⟩⟩,⟨⟨⟨Z181,Z5678,Z181,Z181⟩,⟨Z1186,Z6809,Z1186,Z1186⟩,(R u112 Z2064 112),Z3211⟩,⟨⟨Z347,Z5825,Z347,Z347⟩,⟨(R u32 Z1426 32),(R Z7046 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2350 48),Z3830⟩,⟨⟨(R Z694 u13 13),Z6080,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1654 96),(R Z7236 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2615 113),Z5192⟩,⟨⟨Z1015,Z6442,Z1015,Z1015⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z7616,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z2885,Z5476⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5723,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1210 32),Z6866,(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2146,Z3335⟩,⟨⟨Z380,Z5859,Z380,Z380⟩,⟨(R u89 (R u77 Z1498 77) 89),Z7099,(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,(R u48 Z2405 48),Z4760⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6140,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z7489,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,Z2675,Z5353⟩,⟨⟨Z1037,Z6580,Z1037,Z1037⟩,⟨(R u54 Z1927 54),Z7665,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R Z2995 u121 121),Z5504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5560,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1101,(R Z6714 u74 74),Z1101,Z1101⟩,⟨Z2009,Z7791,Z2009,Z2009⟩,Z3066⟩,⟨⟨Z286,Z5765,Z286,Z286⟩,⟨Z1307,Z6959,Z1307,Z1307⟩,Z2232,Z3465⟩,⟨⟨(R u75 Z548 75),Z5960,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1576 32),Z7149,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2476 112),Z4825⟩,⟨⟨(R Z931 u81 81),(R Z6212 u74 74),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1813 u97 97),Z7542,(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2796,Z5393⟩⟩,⟨⟨⟨Z158,Z5585,Z158,Z158⟩,⟨Z1159,(R Z6757 u74 74),Z1159,Z1159⟩,Z2028,(R u61 Z3115 61)⟩,⟨⟨Z320,Z5803,Z320,Z320⟩,⟨(R u89 (R u75 Z1389 75) 89),Z7003,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,(R u112 Z2286 112),Z3656⟩,⟨⟨(R Z617 u74 74),Z6046,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1642 32),(R Z7219 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 (R u98 Z2551 98) 113),Z5056⟩,⟨⟨Z980,Z6402,Z980,Z980⟩,⟨(R u98 Z1856 98),Z7599,(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2836,Z5425⟩⟩,⟨⟨⟨Z185,Z5685,Z185,Z185⟩,⟨Z1190,Z6816,Z1190,Z1190⟩,(R u112 Z2071 112),(R Z3258 u125 125)⟩,⟨⟨Z351,Z5833,Z351,Z351⟩,⟨(R u96 Z1444 96),(R Z7051 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2364 48),Z3860⟩,⟨⟨(R Z723 u74 74),Z6096,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1658 96),(R Z7261 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2628,Z5283⟩,⟨⟨Z1019,Z6462,Z1019,Z1019⟩,⟨Z1901,Z7628,Z1901,Z1901⟩,Z2958,Z5484⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z5740,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨(R u32 Z1221 32),Z6889,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u98 Z2170 98),Z3394⟩,⟨⟨Z404,Z5863,Z404,Z404⟩,⟨(R u89 (R u77 Z1509 77) 89),Z7104,(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,(R u48 Z2411 48),Z4770⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6146,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,Z7495,Z1765,Z1765⟩,Z2679,Z5363⟩,⟨⟨Z1044,Z6596,Z1044,Z1044⟩,⟨(R u98 Z1951 98),Z7671,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2999,Z5508⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5564,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u54 Z1114 54),Z6735,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2016,Z7812,Z2016,Z2016⟩,Z3075⟩,⟨⟨Z291,Z5776,Z291,Z291⟩,⟨(R Z1329 u25 25),Z6967,(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R u48 Z2248 48),Z3528⟩,⟨⟨(R u75 Z558 75),Z5994,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u32 Z1581 32),Z7159,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2480 112),Z4870⟩,⟨⟨Z936,(R Z6228 u74 74),Z936,Z936⟩,⟨Z1818,Z7550,Z1818,Z1818⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z5405⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5624,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1165,(R Z6762 u74 74),Z1165,Z1165⟩,(R u48 Z2041 48),(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189)⟩,⟨⟨Z330,Z5811,Z330,Z330⟩,⟨(R u89 (R u75 Z1398 75) 89),Z7023,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,(R u61 Z2312 61),Z3708⟩,⟨⟨(R u77 Z659 77),Z6054,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1646 96),(R Z7224 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 (R u98 Z2558 98) 113),Z5106⟩,⟨⟨(R Z986 u81 81),Z6418,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u98 Z1860 98),Z7605,(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2840,Z5441⟩⟩,⟨⟨⟨Z189,Z5702,Z189,Z189⟩,⟨Z1196,Z6823,Z1196,Z1196⟩,Z2083,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z356,Z5837,Z356,Z356⟩,⟨(R u96 Z1451 96),Z7087,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2378 112),Z3864⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z6116,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u98 Z1752 98),(R Z7268 u74 74),(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2648,Z5312⟩,⟨⟨Z1024,Z6472,Z1024,Z1024⟩,⟨Z1912,Z7654,Z1912,Z1912⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z5495⟩⟩,⟨⟨⟨Z261,Z5744,Z261,Z261⟩,⟨(R u96 Z1236 96),(R Z6903 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2189,Z3405⟩,⟨⟨(R u9 Z460 9),Z5867,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u32 Z1535 32),Z7111,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2431 112),Z4785⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z6160,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z7503,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,(R u113 Z2726 113),Z5371⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6620,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u98 Z1968 98),Z7683,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z3018,Z5529⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5576,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1127,Z6741,Z1127,Z1127⟩,Z2020,Z3086⟩,⟨⟨Z296,Z5785,Z296,Z296⟩,⟨(R u89 Z1338 89),Z6974,(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u112 Z2269 112),Z3615⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z6008,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1601 96),(R Z7206 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2484 112),Z4900⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z6356,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R Z1844 u34 34),Z7570,(R Z1844 u34 34),(R Z1844 u34 34)⟩,Z2816,Z5412⟩⟩,⟨⟨⟨Z177,Z5652,Z177,Z177⟩,⟨Z1177,Z6798,Z1177,Z1177⟩,(R u48 Z2048 48),(R u61 (R u54 Z3167 54) 61)⟩,⟨⟨Z341,Z5815,Z341,Z341⟩,⟨(R u89 (R u75 Z1402 75) 89),(R Z7040 u74 74),(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,(R u77 Z2334 77),Z3763⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z6070,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1650 96),(R Z7231 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2605 113),Z5164⟩,⟨⟨Z993,Z6428,Z993,Z993⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z7610,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,Z2865,Z5464⟩⟩,⟨⟨⟨Z193,Z5707,Z193,Z193⟩,⟨Z1200,Z6849,Z1200,Z1200⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z375,Z5855,Z375,Z375⟩,⟨(R u96 Z1458 96),Z7092,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2388 112),Z4737⟩,⟨⟨(R u77 Z765 77),Z6124,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u98 Z1756 98),(R Z7275 u74 74),(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),Z5334⟩,⟨⟨Z1029,Z6486,Z1029,Z1029⟩,⟨(R Z1920 u97 97),Z7660,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2988,Z5500⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5750,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1244 96),(R Z6909 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u75 Z2219 75),Z3437⟩,⟨⟨Z471,Z5872,Z471,Z471⟩,⟨(R u96 Z1549 96),Z7116,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2435 112),Z4807⟩,⟨⟨Z921,(R Z6180 u74 74),Z921,Z921⟩,⟨Z1798,Z7508,Z1798,Z1798⟩,(R u54 Z2750 54),Z5376⟩,⟨⟨Z1072,Z6648,Z1072,Z1072⟩,⟨Z1990,Z7772,Z1990,Z1990⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5557,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1093 u81 81),Z6692,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2004,Z7779,Z2004,Z2004⟩,(R Z3049 u121 121)⟩,⟨⟨Z283,Z5760,Z283,Z283⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6947,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,Z2229,Z3460⟩,⟨⟨(R u75 Z545 75),Z5942,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1560 96),Z7142,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2473 112),Z4817⟩,⟨⟨Z926,(R Z6202 u74 74),Z926,Z926⟩,⟨Z1809,Z7537,Z1809,Z1809⟩,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z5388⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z5582,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R Z1145 u118 118),(R Z6752 u74 74),(R Z1145 u118 118),(R Z1145 u118 118)⟩,Z2025,Z3104⟩,⟨⟨Z308,Z5794,Z308,Z308⟩,⟨Z1360,Z6980,Z1360,Z1360⟩,(R u112 Z2280 112),Z3620⟩,⟨⟨(R Z590 u11 11),Z6030,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1607 96),(R Z7213 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u113 Z2511 113),Z5001⟩,⟨⟨Z971,Z6388,Z971,Z971⟩,⟨Z1850,Z7576,Z1850,Z1850⟩,Z2832,Z5417⟩⟩,⟨⟨⟨Z182,Z5679,Z182,Z182⟩,⟨Z1187,Z6810,Z1187,Z1187⟩,(R u112 Z2065 112),(R u61 Z3222 61)⟩,⟨⟨Z348,Z5827,Z348,Z348⟩,⟨(R u32 Z1431 32),(R Z7047 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2352 48),Z3831⟩,⟨⟨(R Z695 u13 13),Z6086,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1655 96),(R Z7257 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2616 113),Z5223⟩,⟨⟨Z1016,Z6444,Z1016,Z1016⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z7619,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R Z2890 u118 118),Z5477⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z5724,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u32 Z1215 32),(R Z6884 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R Z2162 u34 34),Z3339⟩,⟨⟨Z382,Z5860,Z382,Z382⟩,⟨(R u77 Z1500 77),Z7100,(R u77 Z1500 77),(R u77 Z1500 77)⟩,(R u48 Z2406 48),Z4762⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6141,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z7492,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2676,Z5359⟩,⟨⟨Z1040,Z6586,Z1040,Z1040⟩,⟨(R u54 Z1932 54),Z7667,(R u54 Z1932 54),(R u54 Z1932 54)⟩,(R Z2996 u121 121),Z5505⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5561,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u54 Z1102 54),Z6719,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨Z2010,Z7792,Z2010,Z2010⟩,Z3067⟩,⟨⟨Z287,Z5766,Z287,Z287⟩,⟨Z1323,Z6962,Z1323,Z1323⟩,(R u75 Z2233 75),Z3510⟩,⟨⟨(R u75 Z555 75),(R Z5964 u74 74),(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u32 Z1577 32),Z7150,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2477 112),Z4848⟩,⟨⟨(R Z932 u81 81),(R Z6220 u74 74),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1814 u97 97),Z7544,(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2797,Z5394⟩⟩,⟨⟨⟨Z159,Z5586,Z159,Z159⟩,⟨Z1160,(R Z6758 u74 74),Z1160,Z1160⟩,Z2029,(R u61 Z3121 61)⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5805,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u75 Z1394 75),Z7005,(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u112 Z2287 112),Z3658⟩,⟨⟨(R u77 Z647 77),Z6048,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1643 96),(R Z7220 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2552 113),Z5058⟩,⟨⟨(R Z983 u81 81),Z6404,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u98 Z1857 98),Z7601,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2837,Z5427⟩⟩,⟨⟨⟨Z186,Z5686,Z186,Z186⟩,⟨Z1191,Z6820,Z1191,Z1191⟩,(R u112 Z2073 112),(R Z3260 u125 125)⟩,⟨⟨Z352,Z5834,Z352,Z352⟩,⟨(R u96 Z1445 96),Z7082,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2375 112),Z3861⟩,⟨⟨Z724,(R Z6102 u74 74),Z724,Z724⟩,⟨(R u98 Z1749 98),(R Z7262 u74 74),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2645,Z5307⟩,⟨⟨Z1021,Z6464,Z1021,Z1021⟩,⟨Z1905,Z7630,Z1905,Z1905⟩,Z2959,Z5486⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z5741,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u96 Z1229 96),Z6892,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u98 Z2176 98),Z3395⟩,⟨⟨Z405,Z5864,Z405,Z405⟩,⟨(R u32 Z1523 32),Z7105,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2428 112),Z4775⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6148,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,Z7497,Z1770,Z1770⟩,Z2680,Z5368⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z6604,(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨(R u98 Z1955 98),Z7674,(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z3005,Z5513⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5565,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1116,Z6736,Z1116,Z1116⟩,⟨Z2017,Z7813,Z2017,Z2017⟩,Z3077⟩,⟨⟨Z293,Z5777,Z293,Z293⟩,⟨Z1333,Z6968,Z1333,Z1333⟩,(R u48 Z2254 48),Z3564⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5996,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1582 32),Z7168,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2481 112),Z4875⟩,⟨⟨Z941,Z6350,Z941,Z941⟩,⟨Z1828,Z7553,Z1828,Z1828⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5407⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5628,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1167,Z6793,Z1167,Z1167⟩,(R u48 Z2044 48),(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189)⟩,⟨⟨Z332,Z5812,Z332,Z332⟩,⟨(R u89 Z1399 89),Z7031,(R u89 Z1399 89),(R u89 Z1399 89)⟩,Z2326,Z3758⟩,⟨⟨(R u77 Z660 77),Z6056,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1647 96),(R Z7225 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2602 113),Z5107⟩,⟨⟨(R Z988 u81 81),Z6420,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1869,Z7606,Z1869,Z1869⟩,(R u54 Z2841 54),Z5453⟩⟩,⟨⟨⟨Z190,Z5703,Z190,Z190⟩,⟨Z1197,Z6826,Z1197,Z1197⟩,(R u9 Z2096 9),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z357,Z5849,Z357,Z357⟩,⟨(R u96 Z1452 96),Z7088,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2385 112),Z3875⟩,⟨⟨(R Z749 u11 11),Z6118,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u98 Z1753 98),(R Z7270 u74 74),(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z5323⟩,⟨⟨Z1025,Z6478,Z1025,Z1025⟩,⟨Z1917,Z7656,Z1917,Z1917⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5496⟩⟩,⟨⟨⟨Z262,Z5747,Z262,Z262⟩,⟨(R u96 Z1238 96),(R Z6904 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2201,Z3433⟩,⟨⟨(R u9 Z463 9),Z5869,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u96 Z1546 96),Z7112,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2432 112),Z4794⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z6162,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z7504,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,(R (R Z2731 u118 118) u125 125),Z5372⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6624,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R Z1974 u118 118),Z7685,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5531⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z5577,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1133,Z6742,Z1133,Z1133⟩,Z2021,Z3087⟩,⟨⟨Z297,Z5786,Z297,Z297⟩,⟨(R u89 Z1340 89),Z6975,(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u112 Z2273 112),Z3616⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z6014,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1602 96),(R Z7207 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2485 112),Z4901⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z6368,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u98 Z1845 98),Z7571,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2817,Z5413⟩⟩,⟨⟨⟨Z178,Z5668,Z178,Z178⟩,⟨Z1178,Z6799,Z1178,Z1178⟩,(R u48 Z2050 48),(R u54 Z3176 54)⟩,⟨⟨Z342,Z5816,Z342,Z342⟩,⟨Z1404,(R Z7041 u74 74),Z1404,Z1404⟩,(R u77 Z2336 77),Z3764⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z6072,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1651 96),(R Z7232 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2612 113),Z5187⟩,⟨⟨Z995,Z6434,Z995,Z995⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),Z7612,(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,Z2872,Z5467⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5711,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1203 32),Z6852,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z377,Z5856,Z377,Z377⟩,⟨Z1466,Z7093,Z1466,Z1466⟩,(R u112 Z2389 112),Z4751⟩,⟨⟨Z777,Z6134,Z777,Z777⟩,⟨(R u98 Z1757 98),(R Z7276 u74 74),(R u98 Z1757 98),(R u98 Z1757 98)⟩,Z2664,Z5336⟩,⟨⟨Z1030,Z6488,Z1030,Z1030⟩,⟨(R Z1922 u97 97),Z7661,(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z2991,Z5501⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5751,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1245 96),(R Z6910 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u75 Z2224 75),Z3439⟩,⟨⟨Z472,Z5874,Z472,Z472⟩,⟨(R u96 Z1556 96),Z7137,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2436 112),Z4811⟩,⟨⟨Z922,(R Z6182 u74 74),Z922,Z922⟩,⟨Z1799,Z7531,Z1799,Z1799⟩,(R u54 Z2754 54),Z5378⟩,⟨⟨Z1076,Z6658,Z1076,Z1076⟩,⟨Z1993,Z7773,Z1993,Z1993⟩,Z3045,Z5548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z5558,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z1094 u81 81),Z6696,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z2006,Z7780,Z2006,Z2006⟩,(R Z3051 u121 121)⟩,⟨⟨Z284,Z5762,Z284,Z284⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6950,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,(R u75 Z2230 75),Z3462⟩,⟨⟨(R u75 Z546 75),Z5956,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u32 Z1573 32),Z7143,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2474 112),Z4819⟩,⟨⟨Z927,(R Z6204 u74 74),Z927,Z927⟩,⟨Z1811,Z7539,Z1811,Z1811⟩,Z2787,Z5389⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5583,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1147 u118 118),(R Z6755 u74 74),(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z2026,(R u61 Z3108 61)⟩,⟨⟨Z309,Z5795,Z309,Z309⟩,⟨(R (R Z1383 u11 11) u25 25),Z7001,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,(R u112 Z2281 112),Z3652⟩,⟨⟨Z591,Z6032,Z591,Z591⟩,⟨(R u32 Z1628 32),(R Z7215 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z5028⟩,⟨⟨Z972,Z6392,Z972,Z972⟩,⟨Z1852,Z7597,Z1852,Z1852⟩,Z2834,Z5422⟩⟩,⟨⟨⟨Z183,Z5681,Z183,Z183⟩,⟨Z1188,Z6811,Z1188,Z1188⟩,(R u112 Z2067 112),(R u61 Z3225 61)⟩,⟨⟨Z349,Z5831,Z349,Z349⟩,⟨(R u32 Z1432 32),(R Z7049 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2360 48),Z3832⟩,⟨⟨Z697,Z6088,Z697,Z697⟩,⟨(R u96 Z1656 96),(R Z7258 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2617 113),Z5234⟩,⟨⟨Z1017,Z6458,Z1017,Z1017⟩,⟨Z1899,Z7620,Z1899,Z1899⟩,(R Z2892 u118 118),Z5479⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5728,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1218 32),Z6887,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u98 Z2164 98),Z3341⟩,⟨⟨Z400,Z5861,Z400,Z400⟩,⟨(R u89 Z1503 89),Z7101,(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u48 Z2407 48),Z4768⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6142,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z7493,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,Z2677,Z5360⟩,⟨⟨Z1041,Z6588,Z1041,Z1041⟩,⟨(R u54 Z1934 54),Z7669,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R Z2997 u121 121),Z5506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5562,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u54 Z1105 54),Z6724,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨Z2013,Z7799,Z2013,Z2013⟩,Z3073⟩,⟨⟨Z289,Z5767,Z289,Z289⟩,⟨Z1326,Z6964,Z1326,Z1326⟩,(R u75 Z2235 75),Z3512⟩,⟨⟨(R u75 Z556 75),Z5978,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u32 Z1578 32),Z7152,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2478 112),Z4862⟩,⟨⟨(R Z933 u81 81),(R Z6224 u74 74),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1815 u97 97),Z7546,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2807,Z5399⟩⟩,⟨⟨⟨Z160,Z5597,Z160,Z160⟩,⟨Z1161,(R Z6760 u74 74),Z1161,Z1161⟩,(R u48 Z2038 48),(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189)⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5807,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1395,Z7006,Z1395,Z1395⟩,Z2295,Z3660⟩,⟨⟨(R u77 Z654 77),Z6050,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1644 96),(R Z7221 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 (R u98 Z2556 98) 113),Z5065⟩,⟨⟨(R Z984 u81 81),Z6414,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u98 Z1858 98),Z7602,(R u98 Z1858 98),(R u98 Z1858 98)⟩,Z2838,Z5429⟩⟩,⟨⟨⟨Z187,Z5692,Z187,Z187⟩,⟨Z1193,Z6821,Z1193,Z1193⟩,(R u112 Z2074 112),(R Z3261 u125 125)⟩,⟨⟨Z353,Z5835,Z353,Z353⟩,⟨(R u96 Z1446 96),Z7083,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2376 112),Z3862⟩,⟨⟨(R (R Z745 u11 11) u13 13),(R Z6104 u74 74),(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,⟨(R u98 Z1750 98),(R Z7265 u74 74),(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2646,Z5308⟩,⟨⟨Z1022,Z6466,Z1022,Z1022⟩,⟨Z1906,Z7652,Z1906,Z1906⟩,Z2962,Z5487⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5742,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1232 96),Z6894,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u98 Z2179 98),Z3399⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5865,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1532 32),Z7109,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2429 112),Z4778⟩,⟨⟨Z883,Z6154,Z883,Z883⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z7498,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,(R u113 Z2719 113),Z5369⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z6608,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨(R u98 Z1957 98),Z7675,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3006,Z5524⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z5573,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1122,Z6739,Z1122,Z1122⟩,⟨Z2018,Z7827,Z2018,Z2018⟩,Z3078⟩,⟨⟨Z294,Z5778,Z294,Z294⟩,⟨(R u89 Z1335 89),Z6969,(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u48 Z2259 48),Z3566⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5998,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1599 96),(R Z7202 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2482 112),Z4877⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z6352,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R Z1839 u34 34),Z7562,(R Z1839 u34 34),(R Z1839 u34 34)⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5410⟩⟩,⟨⟨⟨Z173,Z5648,Z173,Z173⟩,⟨Z1168,Z6794,Z1168,Z1168⟩,(R u48 Z2045 48),(R u61 (R u54 Z3163 54) 61)⟩,⟨⟨Z333,Z5813,Z333,Z333⟩,⟨(R u89 (R u75 Z1400 75) 89),Z7032,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,(R u77 Z2328 77),Z3759⟩,⟨⟨(R u77 Z664 77),Z6066,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1648 96),(R Z7229 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2603 113),Z5109⟩,⟨⟨Z989,Z6422,Z989,Z989⟩,⟨Z1871,Z7608,Z1871,Z1871⟩,(R u54 Z2843 54),Z5459⟩⟩,⟨⟨⟨Z191,Z5704,Z191,Z191⟩,⟨Z1198,Z6827,Z1198,Z1198⟩,(R (R (R Z2104 u33 33) u57 57) u169 169),(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z359,Z5852,Z359,Z359⟩,⟨(R u96 Z1456 96),Z7089,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2386 112),Z3881⟩,⟨⟨(R u77 (R u75 Z761 75) 77),Z6120,(R u77 (R u75 Z761 75) 77),(R u77 (R u75 Z761 75) 77)⟩,⟨(R u98 Z1754 98),(R Z7272 u74 74),(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z5330⟩,⟨⟨Z1027,Z6480,Z1027,Z1027⟩,⟨(R Z1918 u97 97),Z7657,(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5497⟩⟩,⟨⟨⟨Z263,Z5748,Z263,Z263⟩,⟨(R u96 Z1241 96),(R Z6905 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2203,Z3434⟩,⟨⟨(R u9 Z466 9),Z5870,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1547 96),Z7114,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2433 112),Z4799⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z6164,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1796,Z7505,Z1796,Z1796⟩,(R u54 Z2748 54),Z5373⟩,⟨⟨Z1070,Z6632,Z1070,Z1070⟩,⟨Z1977,Z7769,Z1977,Z1977⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5579,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1138,Z6744,Z1138,Z1138⟩,Z2022,Z3092⟩,⟨⟨Z298,Z5787,Z298,Z298⟩,⟨(R u89 Z1342 89),Z6976,(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u112 Z2274 112),Z3617⟩,⟨⟨Z565,Z6016,Z565,Z565⟩,⟨(R u96 Z1603 96),(R Z7209 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2487 112),Z4903⟩,⟨⟨Z967,Z6372,Z967,Z967⟩,⟨(R u98 Z1846 98),Z7572,(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2823,Z5414⟩⟩,⟨⟨⟨Z179,Z5669,Z179,Z179⟩,⟨Z1180,Z6802,Z1180,Z1180⟩,(R u112 Z2058 112),(R Z3207 u125 125)⟩,⟨⟨Z345,Z5819,Z345,Z345⟩,⟨(R u75 Z1406 75),(R Z7044 u74 74),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u77 Z2339 77),Z3828⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z6074,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u96 Z1652 96),(R Z7234 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2613 113),Z5188⟩,⟨⟨Z999,Z6436,Z999,Z999⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z7614,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,Z2873,Z5473⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z5713,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R u32 Z1206 32),Z6859,(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3331⟩,⟨⟨Z378,Z5857,Z378,Z378⟩,⟨(R u61 Z1481 61),Z7095,(R u61 Z1481 61),(R u61 Z1481 61)⟩,(R u48 Z2402 48),Z4752⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6136,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z1758 98),(R Z7279 u74 74),(R u98 Z1758 98),(R u98 Z1758 98)⟩,Z2666,Z5337⟩,⟨⟨Z1031,Z6570,Z1031,Z1031⟩,⟨(R Z1923 u97 97),Z7663,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R Z2993 u121 121),Z5502⟩⟩,⟨⟨⟨Z276,Z5757,Z276,Z276⟩,⟨(R u96 Z1247 96),(R Z6911 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u75 Z2225 75),Z3451⟩,⟨⟨Z475,Z5906,Z475,Z475⟩,⟨(R u96 Z1557 96),Z7138,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2457 48),Z4814⟩,⟨⟨Z923,(R Z6184 u74 74),Z923,Z923⟩,⟨Z1800,Z7532,Z1800,Z1800⟩,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z5379⟩,⟨⟨Z1077,Z6660,Z1077,Z1077⟩,⟨Z1994,Z7774,Z1994,Z1994⟩,(R Z3046 u121 121),Z5549⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26312 ok26312)
