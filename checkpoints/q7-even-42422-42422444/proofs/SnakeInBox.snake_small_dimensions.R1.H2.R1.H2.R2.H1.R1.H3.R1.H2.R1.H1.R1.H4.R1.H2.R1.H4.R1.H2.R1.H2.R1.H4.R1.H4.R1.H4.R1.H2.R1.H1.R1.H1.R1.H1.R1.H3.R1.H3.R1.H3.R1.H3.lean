import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s28054 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 7896026197850478526480) (lf 1138823) (lf 1138823)) (node (lf 1450033) (lf 8855401021365870575662) (lf 1450033) (lf 1450033)) (node (lf 185823237144659) (lf 141300800765990) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827377979483) (lf 78072305303566) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 96217938911367) (lf 6715326497336932417564) (lf 96217938911367) (lf 96217938911367)) (node (lf 16711622837) (lf 9298239979323086733370) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 74768132964360) (lf 14564384981) (lf 14564384981)) (node (lf 3408145) (lf 1062957271447273492) (lf 3408145) (lf 3408145))) (node (node (lf 101715094462601) (lf 9371927859933582409756) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325167) (lf 10805583892) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 1125977980355592204) (lf 6376054815) (lf 6376054815)) (node (lf 3522881) (lf 84667093368858) (lf 3522881) (lf 3522881))) (node (node (lf 270361) (lf 7600896320263237877800) (lf 270361) (lf 270361)) (node (lf 120410416439435) (lf 1157536164438687758) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104127393965) (lf 129749620244492) (lf 139104127393965) (lf 139104127393965)) (node (lf 3482023) (lf 9224434979833511772202) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4899151881) (lf 9372026932528314974224) (lf 4899151881) (lf 4899151881)) (node (lf 11879653521) (lf 9150422830154240180278) (lf 11879653521) (lf 11879653521)) (node (lf 64327672045651) (lf 1157554858015686698) (lf 64327672045651) (lf 64327672045651)) (node (lf 1144052860663316666) (lf 1098960780235292692) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 82209907429036952849072140) (lf 8043537106642709839900) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 94905178124558541550600218) (lf 8855401035659521736776) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626072694859) (lf 675614712372822024) (lf 67626072694859) (lf 67626072694859)) (node (lf 3195163) (lf 1126010965704917012) (lf 3195163) (lf 3195163))) (node (node (lf 120407194820747) (lf 8043591150937750011934) (lf 120407194820747) (lf 120407194820747)) (node (lf 1548465) (lf 1157540562082611208) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 82465922400268) (lf 778329) (lf 778329)) (node (lf 3244363) (lf 111055640870950) (lf 3244363) (lf 3244363))) (node (node (lf 57727112241161) (lf 9298113868637915480104) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323595) (lf 10804838420) (lf 130306155323595) (lf 130306155323595)) (node (lf 139654084542638) (lf 134148203790348) (lf 139654084542638) (lf 139654084542638)) (node (lf 3449251) (lf 129749620686918) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900812294652502150) (lf 6715371531134182948888) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 134153036562613) (lf 9150548930943806783542) (lf 134153036562613) (lf 134153036562613)) (node (lf 1098999269854716114) (lf 945863679390810145) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9445872513900345000124) (lf 107756703236116) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 46732801155093) (lf 8043600157037493141532) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107771) (lf 9372081008709192351820) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855771) (lf 693629116385280008) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326247) (lf 82468070014998) (lf 3326247) (lf 3326247))) (node (node (lf 85837127663781805736280076) (lf 9371783745845017919518) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111747322053) (lf 17247289356) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777825) (lf 909811792090447884) (lf 1777825) (lf 1777825)) (node (lf 3424597) (lf 129749620408358) (lf 3424597) (lf 3424597))) (node (node (lf 102816082649227) (lf 8855220876281263800364) (lf 102816082649227) (lf 102816082649227)) (node (lf 52232104534031) (lf 137447141023764) (lf 52232104534031) (lf 52232104534031)) (node (lf 1675407238955171892) (lf 1099008059235991564) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3383707))) (node (node (node (lf 5167620109) (lf 7822347312344609701912) (lf 5167620109) (lf 5167620109)) (node (lf 12349530262) (lf 9298077849736501100602) (lf 12349530262) (lf 12349530262)) (node (lf 122060287959250) (lf 141301337882706) (lf 122060287959250) (lf 122060287959250)) (node (lf 2105599) (lf 1098971775351734292) (lf 2105599) (lf 2105599))) (node (node (lf 100615985504407) (lf 9298059818845317169180) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341807) (lf 9150666042126304673878) (lf 4228341807) (lf 4228341807)) (node (lf 8389369885) (lf 882780300735184904) (lf 8389369885) (lf 8389369885)) (node (lf 3162419) (lf 8707809041183276679190) (lf 3162419) (lf 3162419))) (node (node (lf 86441664369572614550798358) (lf 9371927861033094037534) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 99135754527527676485861384) (lf 10805493772) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8255266891) (lf 137447141064716) (lf 8255266891) (lf 8255266891)) (node (lf 3228003) (lf 137447141605414) (lf 3228003) (lf 3228003))) (node (node (lf 15906250925) (lf 9372080991117006307372) (lf 15906250925) (lf 15906250925)) (node (lf 5436448785) (lf 141297579245594) (lf 5436448785) (lf 5436448785)) (node (lf 13798732086666477617206) (lf 78073244581902) (lf 13798732086666477617206) (lf 13798732086666477617206)) (lf 7822122127965194256400)))) (node (node (node (node (lf 106505) (lf 8043618164838932889616) (lf 106505) (lf 106505)) (node (lf 7583703087) (lf 9298239972726016966702) (lf 7583703087) (lf 7583703087)) (node (lf 118211795902611) (lf 17247830054) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727731871803) (lf 78073244991502) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7600770206283894702214) (lf 7822131141761518780444) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1531963) (lf 7600977402648716738632) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 765686706262343688) (lf 16711885013) (lf 16711885013)) (node (lf 3522833) (lf 111055641034772) (lf 3522833) (lf 3522833))) (node (node (lf 1269787) (lf 6420223629252828135454) (lf 1269787) (lf 1269787)) (node (lf 499769) (lf 74769005379592) (lf 499769) (lf 499769)) (node (lf 14967070935) (lf 93461307097100) (lf 14967070935) (lf 14967070935)) (node (lf 3162439) (lf 9224434971037418749978) (lf 3162439) (lf 3162439))) (node (node (lf 1319065) (lf 9371783751342576058408) (lf 1319065) (lf 1319065)) (node (lf 119860593516682) (lf 1157540562485264398) (lf 119860593516682) (lf 119860593516682)) (node (lf 138554371571884) (lf 107756837699596) (lf 138554371571884) (lf 138554371571884)) (node (lf 3195253) (lf 115454224416818) (lf 3195253) (lf 3195253)))) (node (node (node (lf 40134926082057) (lf 6862891440528599253016) (lf 40134926082057) (lf 40134926082057)) (node (lf 168228903354419) (lf 7896107283534492270646) (lf 168228903354419) (lf 168228903354419)) (node (lf 64327672045637) (lf 141300398063666) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727732084845) (lf 765696601867108372) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 936845490254913678) (lf 7895981168451274506268) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 138001528610987) (lf 9150566955237920948296) (lf 138001528610987) (lf 138001528610987)) (node (lf 104576584825608357357961242) (lf 74770146295816) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326235) (lf 115456640434196) (lf 3326235) (lf 3326235))) (node (node (lf 8043492070650799079562) (lf 7896026205547059920926) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515681) (lf 141296371941384) (lf 1515681) (lf 1515681)) (node (lf 106390194915959185433296928) (lf 82468069883916) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391821) (lf 134148203626534) (lf 3391821) (lf 3391821))) (node (node (lf 101166882300040) (lf 8855419032465845207080) (lf 101166882300040) (lf 101166882300040)) (node (lf 130306155323589) (lf 10804936724) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577380161131920359472) (lf 111057654333452) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3187075))) (node (node (node (lf 11476787339) (lf 7600878297068635340824) (lf 11476787339) (lf 11476787339)) (node (lf 65424767508531) (lf 9150666024534118629430) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106587159) (lf 141300398473284) (lf 48934106587159) (lf 48934106587159)) (node (lf 115457138711704186634616894) (lf 6979633172) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10182981059645553180693) (lf 7600896313666168111132) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 8389107757) (lf 9298239990318203011150) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675162) (lf 909801896485896200) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3506473) (lf 1062931982679588886) (lf 3506473) (lf 3506473))) (node (node (lf 120958896832669) (lf 8855337962174994251806) (lf 120958896832669) (lf 120958896832669)) (node (lf 14228750533) (lf 141300398063628) (lf 14228750533) (lf 14228750533)) (node (lf 2900074) (lf 84670314397708) (lf 2900074) (lf 2900074)) (node (lf 3359067) (lf 945866977925742630) (lf 3359067) (lf 3359067))) (node (node (lf 102266259726474) (lf 8043618180232095678508) (lf 102266259726474) (lf 102266259726474)) (node (lf 114912858300559) (lf 82465922490390) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664330421) (lf 1126034055449444364) (lf 139104664330421) (lf 139104664330421)) (lf 3506559))) (node (node (node (lf 43432789811215) (lf 8855392002071987912728) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639543) (lf 9371873833230728282170) (lf 8120639543) (lf 8120639543)) (node (lf 122060287959190) (lf 1157562557281550418) (lf 122060287959190) (lf 122060287959190)) (node (lf 3219847) (lf 4698030100) (lf 3219847) (lf 3219847))) (node (node (lf 118208171532423) (lf 7896134290838605381660) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228309023) (lf 9372081014206750490710) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 78066667864076) (lf 14832853149) (lf 14832853149)) (node (lf 3309875) (lf 84665751093274) (lf 3309875) (lf 3309875))) (node (node (lf 105014032031887) (lf 8043564134837543878696) (lf 105014032031887) (lf 105014032031887)) (node (lf 118761216090248) (lf 141296773791758) (lf 118761216090248) (lf 118761216090248)) (node (lf 68727060930667) (lf 909820588183601164) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178857) (lf 134148338384934) (lf 3178857) (lf 3178857))) (node (node (lf 26941189349415) (lf 9371765740242601426990) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027448525) (lf 1157536165243994138) (lf 14027448525) (lf 14027448525)) (node (lf 66528440393833) (lf 693632411296284686) (lf 66528440393833) (lf 66528440393833)) (lf 6862900443329807499280)))) (node (node (node (node (lf 565261) (lf 8855337954478412857360) (lf 565261) (lf 565261)) (node (lf 7583703057) (lf 8043618184630142189620) (lf 7583703057) (lf 7583703057)) (node (lf 981902380739747986) (lf 141304022384678) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 67627146502203) (lf 765694402843820052) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 7600842271574514024582) (lf 9150296715071022415900) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 67624059232283) (lf 9371864833728054919240) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711884953) (lf 909801896485683208) (lf 16711884953) (lf 16711884953)) (node (lf 3293463) (lf 134148203790356) (lf 3293463) (lf 3293463))) (node (node (lf 50031738740763) (lf 8043537107742221467678) (lf 50031738740763) (lf 50031738740763)) (node (lf 1056817) (lf 88519813005320) (lf 1056817) (lf 1056817)) (node (lf 14967038159) (lf 111055640625164) (lf 14967038159) (lf 14967038159)) (node (lf 3293511) (lf 909820588183601190) (lf 3293511) (lf 3293511))) (node (node (lf 1474728) (lf 8855337967672552390696) (lf 1474728) (lf 1474728)) (node (lf 42336231399437) (lf 1157559254183215118) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974447) (lf 1062957271447273484) (lf 1974447) (lf 1974447)) (node (lf 3211639) (lf 7919419442) (lf 3211639) (lf 3211639)))) (node (node (node (lf 110512261111943) (lf 6198817661073102192664) (lf 110512261111943) (lf 110512261111943)) (node (lf 64325255864371) (lf 9371864823832450269238) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311307530437) (lf 10805379122) (lf 119311307530437) (lf 119311307530437)) (node (lf 114852675792889672658288700) (lf 909811792090447892) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161207443) (lf 6862972507520915324956) (lf 14161207443) (lf 14161207443)) (node (lf 1126004373065261226) (lf 9372062992111659581512) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 138003542139083) (lf 945830694041583624) (lf 138003542139083) (lf 138003542139083)) (node (lf 3490077) (lf 129750291808276) (lf 3490077) (lf 3490077))) (node (node (lf 8043618172539877081226) (lf 7379535385880762466334) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2105505) (lf 17247141900) (lf 2105505) (lf 2105505)) (node (lf 2105567) (lf 1098960780235292684) (lf 2105567) (lf 2105567)) (node (lf 3162451) (lf 909834881834975270) (lf 3162451) (lf 3162451))) (node (node (lf 1342104577880981547) (lf 9298239969427482083368) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1062970472298815690) (lf 111061479538708) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1153054011597390000) (lf 1126010965704917004) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3375485))) (node (node (node (lf 13624500363) (lf 9371765728147973521432) (lf 13624500363) (lf 13624500363)) (node (lf 30239992635415) (lf 7527172404258653405242) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003847) (lf 17247830086) (lf 65426781003847) (lf 65426781003847)) (node (lf 17114816703) (lf 137447141064724) (lf 17114816703) (lf 17114816703))) (node (node (lf 47832447000599) (lf 9150422815860589019164) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107357) (lf 8855401042256591503444) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 1098953083654029320) (lf 6241869909) (lf 6241869909)) (node (lf 3260715) (lf 8707628897198181531670) (lf 3260715) (lf 3260715))) (node (node (lf 52228882915351) (lf 8043708244528061857822) (lf 52228882915351) (lf 52228882915351)) (node (lf 179226167279687) (lf 115454224113676) (lf 179226167279687) (lf 179226167279687)) (node (lf 66527500509225) (lf 107756703236108) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408225) (lf 111058593857574) (lf 3408225) (lf 3408225))) (node (node (lf 59926403964941) (lf 9371864818334892130348) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893197967) (lf 141297310908438) (lf 13893197967) (lf 13893197967)) (node (lf 138554908508340) (lf 78067875872782) (lf 138554908508340) (lf 138554908508340)) (lf 7379382255796850196496))) (node (node (node (lf 1216014783430770703) (lf 9298122867041077215256) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825541145) (lf 9150548933142830039098) (lf 3825541145) (lf 3825541145)) (node (lf 5973401673) (lf 141304022384744) (lf 5973401673) (lf 5973401673)) (node (lf 3416479) (lf 129749620244500) (lf 3416479) (lf 3416479))) (node (node (lf 7896026202252887867526) (lf 8043735265026314502172) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523341855) (lf 9372063002007264231514) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 78068681129996) (lf 16980353229) (lf 16980353229)) (node (lf 3522871) (lf 945840589646381082) (lf 3522871) (lf 3522871))) (node (node (lf 7010483411371519295630) (lf 9371729708147047514152) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 58829979639883) (lf 88520215805966) (lf 58829979639883) (lf 58829979639883)) (node (lf 68726792233005) (lf 1098971775351734284) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342697) (lf 93463186391082) (lf 3342697) (lf 3342697))) (node (node (lf 11142112670088899641358) (lf 9297996778346138517550) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16174948557) (lf 141297579900954) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445950812216) (lf 78072305205262) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 7379454313390888255504)))) (node (node (node (node (lf 10134610055) (lf 8855391997673941401616) (lf 10134610055) (lf 10134610055)) (node (lf 16174686383) (lf 7379535399074901999670) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 141298653249578) (lf 1744981) (lf 1744981)) (node (lf 140204713140443) (lf 909809593067159572) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 44531361898509) (lf 7379454319987958022172) (lf 44531361898509) (lf 44531361898509)) (node (lf 32439015923739) (lf 9298086864632337252424) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278171) (lf 1098953083653816328) (lf 51133398278171) (lf 51133398278171)) (node (lf 3424537) (lf 111057654333460) (lf 3424537) (lf 3424537))) (node (node (lf 120409073885339) (lf 8043555122140730982430) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564849) (lf 141296371384328) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 134148203380748) (lf 14966972575) (lf 14966972575)) (node (lf 3457353) (lf 93466407551014) (lf 3457353) (lf 3457353))) (node (node (lf 161631833489447) (lf 8855364989270316662824) (lf 161631833489447) (lf 161631833489447)) (node (lf 59928551661581) (lf 88520752545812) (lf 59928551661581) (lf 59928551661581)) (node (lf 2089167) (lf 111055641034764) (lf 2089167) (lf 2089167)) (node (lf 3342711) (lf 1126029657402867762) (lf 3342711) (lf 3342711)))) (node (node (node (lf 110512261243017) (lf 7895918115857467949080) (lf 110512261243017) (lf 110512261243017)) (node (lf 93091568025198314593337364) (lf 7896161326730020814902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771141) (lf 17247944754) (lf 134704738771141) (lf 134704738771141)) (node (lf 139105067245757) (lf 84670314397716) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 29139004497941) (lf 6862999529118679597084) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126004372998013082) (lf 9150566957436944203852) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 138003676356811) (lf 74774709698568) (lf 138003676356811) (lf 138003676356811)) (node (lf 3162407) (lf 693636808537489430) (lf 3162407) (lf 3162407))) (node (node (lf 33537051025421) (lf 8043618172535514284062) (lf 33537051025421) (lf 33537051025421)) (node (lf 5167980613) (lf 141297579147276) (lf 5167980613) (lf 5167980613)) (node (lf 2105565) (lf 765696601867108364) (lf 2105565) (lf 2105565)) (node (lf 3293523) (lf 1126007667169984550) (lf 3293523) (lf 3293523))) (node (node (lf 1342130966965370923) (lf 9372080988917983051816) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 44535523139599) (lf 17247830036) (lf 44535523139599) (lf 44535523139599)) (node (lf 66528305913909) (lf 115456640434188) (lf 66528305913909) (lf 66528305913909)) (lf 3473789))) (node (node (node (lf 24740957921293) (lf 7896107267041817853976) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407757334) (lf 9150485882748046737466) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65427317907479) (lf 141300801011786) (lf 65427317907479) (lf 65427317907479)) (node (lf 1056895) (lf 909820588183601172) (lf 1056895) (lf 1056895))) (node (node (lf 1252047979033116695) (lf 7822320292945868685340) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091061) (lf 9372026969911710318676) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 882780298319118344) (lf 8389369941) (lf 8389369941)) (node (lf 3457325) (lf 82470351814678) (lf 3457325) (lf 3457325))) (node (node (lf 34636696838159) (lf 9298122870339612098590) (lf 34636696838159) (lf 34636696838159)) (node (lf 57729259987013) (lf 17247830028) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621361843598065704) (lf 6979633164) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3514795) (lf 1126015363751493670) (lf 3514795) (lf 3514795))) (node (node (lf 11879686315) (lf 9150548925446248644652) (lf 11879686315) (lf 11879686315)) (node (lf 5436465225) (lf 141297311350806) (lf 5436465225) (lf 5436465225)) (node (lf 66528440148023) (lf 909805195020632078) (lf 66528440148023) (lf 66528440148023)) (lf 5829873768000938803216))) (node (node (node (lf 113811198713999) (lf 9372080980121890029592) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639145) (lf 9150566947541339553850) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 141303619698804) (lf 5973385241) (lf 5973385241)) (node (lf 3547567) (lf 107756837699604) (lf 3547567) (lf 3547567))) (node (node (lf 13745439023113) (lf 9371909845535072895004) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325179) (lf 9372081028500401651824) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 945833992576417804) (lf 8523604059) (lf 8523604059)) (node (lf 3408193) (lf 84670314496026) (lf 3408193) (lf 3408193))) (node (node (lf 8191210140627843072142) (lf 8855256902879259574312) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1486246157188972619) (lf 141296774037518) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 13429788191944845393964) (lf 4698030092) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3285391) (lf 93466407616554) (lf 3285391) (lf 3285391))) (node (node (lf 12819226795) (lf 8855337970971087274030) (lf 12819226795) (lf 12819226795)) (node (lf 16174948497) (lf 17247387686) (lf 16174948497) (lf 16174948497)) (node (lf 1153058410180837560) (lf 1125977980355788814) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 8043555114444149587984))))) (node (node (node (node (node (lf 1204359) (lf 9150404794865009737744) (lf 1204359) (lf 1204359)) (node (lf 3288719405) (lf 9150548926545760272430) (lf 3288719405) (lf 3288719405)) (node (lf 185823505580115) (lf 141301337702438) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827377979451) (lf 882783596988366862) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 113810124955783) (lf 6862900449926877265948) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416524441) (lf 9372026955618059157562) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 675614712372756488) (lf 14564384969) (lf 14564384969)) (node (lf 3440913) (lf 1098986069003108372) (lf 3440913) (lf 3440913))) (node (node (lf 972878685320454294) (lf 9298239962830412316700) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 17114325151) (lf 17247830049) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 82464848642060) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 1062934181702942746) (lf 3547567) (lf 3547567))) (node (node (lf 270353) (lf 8043618178033072422952) (lf 270353) (lf 270353)) (node (lf 119860593524939) (lf 945833992576573454) (lf 119860593524939) (lf 119860593524939)) (node (lf 138554573168844) (lf 134148203626508) (lf 138554573168844) (lf 138554573168844)) (node (lf 3506545) (lf 107756837699634) (lf 3506545) (lf 3506545)))) (node (node (node (lf 22541666230281) (lf 9372080975723843518480) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686377) (lf 9297996782744185028662) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158341) (lf 1157559256062263338) (lf 64327135158341) (lf 64327135158341)) (node (lf 138555311210682) (lf 82471291109396) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 82209907429036952849072136) (lf 9297915703657241051164) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001394393259) (lf 9150548940839411433544) (lf 138001394393259) (lf 138001394393259)) (node (lf 50033349713947) (lf 693629111150739464) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244315) (lf 115455700910100) (lf 3244315) (lf 3244315))) (node (node (lf 120409073901723) (lf 6863008537417445982238) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548449) (lf 141296371826696) (lf 1548449) (lf 1548449)) (node (lf 778321) (lf 765694402843820044) (lf 778321) (lf 778321)) (node (lf 3260747) (lf 115454224252966) (lf 3260747) (lf 3260747))) (node (node (lf 10920940896786848227336) (lf 8855401018067335692328) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 121509793849541) (lf 17247289364) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974385) (lf 7919419404) (lf 1974385) (lf 1974385)) (node (lf 3473785) (lf 129750291808326) (lf 3473785) (lf 3473785)))) (node (node (node (lf 7379454317793767399558) (lf 7895963151853741735960) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1499191) (lf 9298122883533751631926) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716100) (lf 945863682545041476) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9445872513899808129212) (lf 4697931796) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5704491029) (lf 9371765730346996776988) (lf 5704491029) (lf 5704491029)) (node (lf 4094074909) (lf 7896161339924160348238) (lf 4094074909) (lf 4094074909)) (node (lf 138003407790235) (lf 74770146443272) (lf 138003407790235) (lf 138003407790235)) (node (lf 3408169) (lf 909809593067290646) (lf 3408169) (lf 3408169))) (node (node (lf 85837127663781805736230924) (lf 7600959365160463040542) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 116561924391109) (lf 141298653020172) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105553) (lf 945840589646282764) (lf 2105553) (lf 2105553)) (node (lf 3490133) (lf 134148203790374) (lf 3490133) (lf 3490133))) (node (node (lf 102266259734699) (lf 9297942734051098345516) (lf 102266259734699) (lf 102266259734699)) (node (lf 52232104501263) (lf 137449758998548) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104933028053) (lf 129750291808268) (lf 139104933028053) (lf 139104933028053)) (lf 3408255))) (node (node (node (lf 42334217805837) (lf 7896134288639582126104) (lf 42334217805837) (lf 42334217805837)) (node (lf 104465954168982) (lf 8043708259921224646714) (lf 104465954168982) (lf 104465954168982)) (node (lf 999917878962176150) (lf 1157554860700041298) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2105597) (lf 93466407550996) (lf 2105597) (lf 2105597))) (node (node (lf 118208171548823) (lf 7600977378459460927516) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341791) (lf 9298239994716249522262) (lf 4228341791) (lf 4228341791)) (node (lf 14832853205) (lf 1062924286098456584) (lf 14832853205) (lf 14832853205)) (node (lf 3195187) (lf 1062931983351250966) (lf 3195187) (lf 3195187))) (node (node (lf 86441664369572614550798350) (lf 9372026940224896368670) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 114912455598217) (lf 137449758998540) (lf 114912455598217) (lf 114912455598217)) (node (lf 8255266859) (lf 93461844148236) (lf 8255266859) (lf 8255266859)) (node (lf 3260771) (lf 1099008059235991590) (lf 3260771) (lf 3260771))) (node (node (lf 15906349229) (lf 6863008546213539004462) (lf 15906349229) (lf 15906349229)) (node (lf 7583965257) (lf 1157518573057687578) (lf 7583965257) (lf 7583965257)) (node (lf 1684412239320891446) (lf 1125977980355641358) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 8043483056850111528976)))) (node (node (node (node (lf 172041) (lf 7600959357463881646096) (lf 172041) (lf 172041)) (node (lf 3288702993) (lf 9372026949020989390894) (lf 3288702993) (lf 3288702993)) (node (lf 120410819158163) (lf 141303082745894) (lf 120410819158163) (lf 120410819158163)) (node (lf 69827243630683) (lf 945833994053369870) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 7600842263877932630150) (lf 7895918118056491204636) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33539064487979) (lf 8043699260418551283784) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368537) (lf 74770146230280) (lf 14564368537) (lf 14564368537)) (node (lf 3277077) (lf 115454224416788) (lf 3277077) (lf 3277077))) (node (node (lf 32437673631771) (lf 6715371534432717832222) (lf 32437673631771) (lf 32437673631771)) (node (lf 499761) (lf 88519812939784) (lf 499761) (lf 499761)) (node (lf 14967070927) (lf 3355607052) (lf 14967070927) (lf 14967070927)) (node (lf 3211591) (lf 93461844148262) (lf 3211591) (lf 3211591))) (node (node (lf 1319057) (lf 7600959370658021179432) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 88520216346638) (lf 1679437) (lf 1679437)) (node (lf 1135039063399170220) (lf 909834881834975244) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3277173) (lf 6979895346) (lf 3277173) (lf 3277173)))) (node (node (node (lf 92918464454791) (lf 7822122132363240767512) (lf 92918464454791) (lf 92918464454791)) (node (lf 168229171789875) (lf 8855337975369133785142) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327135043605) (lf 17247551538) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366077) (lf 84665750994964) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7674638256168252850312) (lf 8043555121041219354652) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 138001528610971) (lf 9298239987019668127816) (lf 138001528610971) (lf 138001528610971)) (node (lf 104576584825608357357895706) (lf 882780298318872584) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391773) (lf 1126015363751493652) (lf 3391773) (lf 3391773))) (node (node (lf 8043618172539944263826) (lf 8043600158137004769310) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 2105529) (lf 141296773742604) (lf 2105529) (lf 2105529)) (node (lf 1827037) (lf 909809593067159564) (lf 1827037) (lf 1827037)) (node (lf 3457357) (lf 7919255590) (lf 3457357) (lf 3457357))) (node (node (lf 1400875) (lf 9150566937645734903848) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 107762944606228) (lf 130306960629957) (lf 130306960629957)) (node (lf 111225898279994892218925104) (lf 1062960569982205964) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3219847))) (node (node (node (lf 13624270987) (lf 7896026202248525037592) (lf 13624270987) (lf 13624270987)) (node (lf 34638307680295) (lf 9372026953419035902006) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426915254343) (lf 1126007669787672644) (lf 65426915254343) (lf 65426915254343)) (node (lf 14093889002893577273406) (lf 129749620146196) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1237015) (lf 7822257242551085383708) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 9372026966613175435342) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029609626) (lf 945830694041731080) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522857) (lf 1098960780235423766) (lf 3522857) (lf 3522857))) (node (node (lf 1302559) (lf 9150485867354883948574) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 10805100556) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 1125984577425457164) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391835) (lf 111057654333478) (lf 3391835) (lf 3391835))) (node (node (lf 1417261) (lf 9297996777246626889772) (lf 1417261) (lf 1417261)) (node (lf 14027448463) (lf 82472029437974) (lf 14027448463) (lf 14027448463)) (node (lf 138555110105300) (lf 137447141720076) (lf 138555110105300) (lf 138555110105300)) (lf 3539327))) (node (node (node (lf 43433863553039) (lf 9298113859841822457880) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825639465) (lf 7896161328929044070458) (lf 3825639465) (lf 3825639465)) (node (lf 122060220809366) (lf 141303082745960) (lf 122060220809366) (lf 122060220809366)) (node (lf 3252619) (lf 111055640870932) (lf 3252619) (lf 3252619))) (node (node (lf 6715326495144419672198) (lf 8043708243428550230044) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8523341879) (lf 9150666044325327929434) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 675618010907656204) (lf 14832804045) (lf 14832804045)) (node (lf 3326259) (lf 882790193923670042) (lf 3326259) (lf 3326259))) (node (node (lf 122606218076303) (lf 8855220874082240544808) (lf 122606218076303) (lf 122606218076303)) (node (lf 972891882211803272) (lf 1157507577135939598) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 68727060930637) (lf 945849385739436044) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211625) (lf 1126034055449444390) (lf 3211625) (lf 3211625))) (node (node (lf 34637770743847) (lf 7527109347266800336942) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027448521) (lf 141297579786266) (lf 14027448521) (lf 14027448521)) (node (lf 66528440295513) (lf 765690004797440014) (lf 66528440295513) (lf 66528440295513)) (lf 7379409277394614468624)))) (node (node (node (node (lf 565269) (lf 9150485859658302554128) (lf 565269) (lf 565269)) (node (lf 11879702701) (lf 9371864822732938641460) (lf 11879702701) (lf 11879702701)) (node (lf 117661972979858) (lf 93469293297706) (lf 117661972979858) (lf 117661972979858)) (node (lf 13946306041455445885018) (lf 82466727706644) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1187857) (lf 9297870667660967264284) (lf 1187857) (lf 1187857)) (node (lf 34638576115755) (lf 7822347338732888768584) (lf 34638576115755) (lf 34638576115755)) (node (lf 1794139) (lf 945830694041518088) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 7919419412) (lf 3326231) (lf 3326231))) (node (node (lf 1270046982769180699) (lf 6420241643651337650206) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 96718788214909369626001440) (lf 141296371138568) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587351) (lf 115454224007180) (lf 17114587351) (lf 17114587351)) (node (lf 3342663) (lf 93465468026918) (lf 3342663) (lf 3342663))) (node (node (lf 1474732) (lf 9298059825442386935848) (lf 1474732) (lf 1474732)) (node (lf 59929625469003) (lf 88520216461326) (lf 59929625469003) (lf 59929625469003)) (node (lf 17114734799) (lf 1098986069003108364) (lf 17114734799) (lf 17114734799)) (node (lf 3252619) (lf 137447141326898) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001391241) (lf 6862900447727854010392) (lf 92919001391241) (lf 92919001391241)) (node (lf 64325524299827) (lf 7896134305132256542774) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510330785989) (lf 17247830066) (lf 121510330785989) (lf 121510330785989)) (node (lf 114852675792889672121417788) (lf 945840589646282772) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161240211) (lf 7895990175650529263644) (lf 14161240211) (lf 14161240211)) (node (lf 1126004373065261210) (lf 9372081006510169096264) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245066955) (lf 74773770174472) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359007) (lf 1126029657402867732) (lf 3359007) (lf 3359007))) (node (node (lf 15944730714125) (lf 7527109338470707314718) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445588753034933305504) (lf 88520752545804) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826977) (lf 82471291109388) (lf 1826977) (lf 1826977)) (node (lf 3195219) (lf 945863679390810150) (lf 3195219) (lf 3195219))) (node (node (lf 10994736881380318609451) (lf 9372026945722454507560) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1062970472298815684) (lf 141300800765972) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 2007157) (lf 115455700910092) (lf 2007157) (lf 2007157)) (lf 3391869))) (node (node (node (lf 909820593553129611) (lf 8043618169236979400728) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 65424633258023) (lf 7896107285733515526202) (lf 65424633258023) (lf 65424633258023)) (node (lf 47834326425623) (lf 141303082745926) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114587327) (lf 93461844148244) (lf 17114587327) (lf 17114587327))) (node (node (lf 47832447049751) (lf 9297996768450533867548) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091067) (lf 9298122900026426048596) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 74774709846024) (lf 6241869901) (lf 6241869901)) (node (lf 3309867) (lf 9224137731262988501014) (lf 3309867) (lf 3309867))) (node (node (lf 34636696870927) (lf 7896161313535881281566) (lf 34636696870927) (lf 34636696870927)) (node (lf 179226167328839) (lf 115459526115340) (lf 179226167328839) (lf 179226167328839)) (node (lf 1621361844068098120) (lf 4697931788) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3440993) (lf 1126010965704917030) (lf 3440993) (lf 3440993))) (node (node (lf 11068316686594672508940) (lf 8043708252224643252268) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14966972559) (lf 141297311072278) (lf 14966972559) (lf 14966972559)) (node (lf 1135043461982617780) (lf 78068681179150) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 7600743184681767469072))) (node (node (node (lf 96216999387275) (lf 9371909843336049639448) (lf 96216999387275) (lf 96216999387275)) (node (lf 8120639529) (lf 9298122885732774887482) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 129753177571436) (lf 8120901719) (lf 8120901719)) (node (lf 3449251) (lf 134148203626516) (lf 3449251) (lf 3449251))) (node (node (lf 7896026205551489900678) (lf 8855392004271011168284) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819325111) (lf 9372081016405773746266) (lf 12819325111) (lf 12819325111)) (node (lf 14832738461) (lf 882783596853706764) (lf 14832738461) (lf 14832738461)) (node (lf 3506491) (lf 84669374971930) (lf 3506491) (lf 3506491))) (node (node (lf 8191075032088930599054) (lf 6863008542915004121128) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1486237360290627659) (lf 78073982926862) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 13429788193594314408012) (lf 93466407550988) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3178861) (lf 909820588183666730) (lf 3178861) (lf 3178861))) (node (node (lf 97318524510351) (lf 9371783754641110941742) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432081) (lf 1157562553523453978) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955258445145505848) (lf 1062927584633077774) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 7600815242275805528080)))) (node (node (node (node (lf 1122313) (lf 9150548910053085855760) (lf 1122313) (lf 1122313)) (node (lf 11879686313) (lf 7896044233139708969014) (lf 11879686313) (lf 11879686313)) (node (lf 48933972369477) (lf 1157536166317735978) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204578660539) (lf 945838390622994452) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 26939175854089) (lf 7600815248872875294748) (lf 26939175854089) (lf 26939175854089)) (node (lf 67623924949035) (lf 7896161336625625464904) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626206978075) (lf 74774709633032) (lf 67626206978075) (lf 67626206978075)) (node (lf 3473689) (lf 1062960569982205972) (lf 3473689) (lf 3473689))) (node (node (lf 102815008776339) (lf 6862972508620426952734) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564833) (lf 882794046778015752) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 7919009804) (lf 17114587295) (lf 17114587295)) (node (lf 3490121) (lf 1125993373518610470) (lf 3490121) (lf 3490121))) (node (node (lf 161631833538599) (lf 9150512894450206359592) (lf 161631833538599) (lf 161631833538599)) (node (lf 100344827939109294114947084) (lf 141297310679060) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2089135) (lf 115454224416780) (lf 2089135) (lf 2089135)) (node (lf 3375481) (lf 945863679390826564) (lf 3375481) (lf 3375481)))) (node (node (node (lf 756688309946753158) (lf 8043492068447412797464) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11363716799950966136852) (lf 9371900852629469298742) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 134705007206597) (lf 141304022384690) (lf 134705007206597) (lf 134705007206597)) (node (lf 139105067180253) (lf 1125984577425457172) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 46731190542357) (lf 8043591149838238384156) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124085) (lf 9298140910026889052236) (lf 4094124085) (lf 4094124085)) (node (lf 122610245001371) (lf 1125974681820758024) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 693636813906198550) (lf 3211559) (lf 3211559))) (node (node (lf 51129237069837) (lf 8855274911780210950174) (lf 51129237069837) (lf 51129237069837)) (node (lf 5704851525) (lf 2550407180) (lf 5704851525) (lf 5704851525)) (node (lf 1810593) (lf 84665750994956) (lf 1810593) (lf 1810593)) (node (lf 3342675) (lf 111055641034790) (lf 3342675) (lf 3342675))) (node (node (lf 102816082665643) (lf 6862972516317008347180) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535523106831) (lf 141303619682324) (lf 44535523106831) (lf 44535523106831)) (node (lf 1675407239156768852) (lf 1126015363751493644) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3506557))) (node (node (node (lf 42333143965709) (lf 8855337958876459368472) (lf 42333143965709) (lf 42333143965709)) (node (lf 104465954168982) (lf 7600977394952135344186) (lf 104465954168982) (lf 104465954168982)) (node (lf 65426780905495) (lf 1157554860163170378) (lf 65426780905495) (lf 65426780905495)) (node (lf 1056893) (lf 945849385739436052) (lf 1056893) (lf 1056893))) (node (node (lf 87421443301523) (lf 7896107269240841109532) (lf 87421443301523) (lf 87421443301523)) (node (lf 12684992669) (lf 9372081013107238862932) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 74773770420232) (lf 6241820701) (lf 6241820701)) (node (lf 3506477) (lf 882787995034877974) (lf 3506477) (lf 3506477))) (node (node (lf 52228882882575) (lf 8855419026968287068190) (lf 52228882882575) (lf 52228882882575)) (node (lf 57729796874311) (lf 141303082745868) (lf 57729796874311) (lf 57729796874311)) (node (lf 8255283307) (lf 129749620146188) (lf 8255283307) (lf 8255283307)) (node (lf 3539297) (lf 129749620686886) (lf 3539297) (lf 3539297))) (node (node (lf 130304007577771) (lf 9298122878036193493036) (lf 130304007577771) (lf 130304007577771)) (node (lf 7583965263) (lf 141297311465494) (lf 7583965263) (lf 7583965263)) (node (lf 69826975031351) (lf 945833992576466958) (lf 69826975031351) (lf 69826975031351)) (lf 6198808649475800924176))) (node (node (node (lf 96217938911371) (lf 6346391615862070296604) (lf 96217938911371) (lf 96217938911371)) (node (lf 16711622839) (lf 9298140900131284402234) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 1157562559563251828) (lf 8120901705) (lf 8120901705)) (node (lf 3383707) (lf 909834881834975252) (lf 3383707) (lf 3383707))) (node (node (lf 84628054252200188107210772) (lf 8855419025868775440412) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819292335) (lf 9372081032898448162936) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 78072305008652) (lf 6376087583) (lf 6376087583)) (node (lf 3440961) (lf 1125984577425555482) (lf 3440961) (lf 3440961))) (node (node (lf 1318945) (lf 9150404808059149271080) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 1157532865903755278) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091597) (lf 111055640870924) (lf 139104396091597) (lf 139104396091597)) (node (lf 3375473) (lf 1125993373518676010) (lf 3375473) (lf 3375473))) (node (node (lf 11745452175) (lf 9150485876150976970798) (lf 11745452175) (lf 11745452175)) (node (lf 1728595) (lf 4697931809) (lf 1728595) (lf 1728595)) (node (lf 140754200232120) (lf 765690005334343694) (lf 140754200232120) (lf 140754200232120)) (lf 9371720687753653223440))))) (node (node (node (node (node (lf 1204363) (lf 9371765723749927010320) (lf 1204363) (lf 1204363)) (node (lf 3288719401) (lf 9371909855430677545006) (lf 3288719401) (lf 3288719401)) (node (lf 185823505596499) (lf 6979633185) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727732002907) (lf 7748515294555805351950) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 113811198828687) (lf 7526983236581629083676) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622825) (lf 9372062984415078187066) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 693629111150673928) (lf 16711885015) (lf 16711885015)) (node (lf 3457297) (lf 107760058925076) (lf 3457297) (lf 3457297))) (node (node (lf 7969822190145161576584) (lf 9372026939125384740892) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516153) (lf 17247944737) (lf 516153) (lf 516153)) (node (lf 6375989279) (lf 84664140333068) (lf 6375989279) (lf 6375989279)) (node (lf 3178821) (lf 882790194058133530) (lf 3178821) (lf 3178821))) (node (node (lf 1319071) (lf 8855274917277769089064) (lf 1319071) (lf 1319071)) (node (lf 113263389532298) (lf 945844441963970574) (lf 113263389532298) (lf 113263389532298)) (node (lf 138554573168812) (lf 7919255564) (lf 138554573168812) (lf 138554573168812)) (node (lf 3539313) (lf 945863679390810162) (lf 3539313) (lf 3539313)))) (node (node (node (lf 40133852274697) (lf 5829873772398985314328) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686353) (lf 9371783759039157452854) (lf 16174686353) (lf 16174686353)) (node (lf 46734814781461) (lf 141298653642794) (lf 46734814781461) (lf 46734814781461)) (node (lf 139654822838458) (lf 1125982378402168852) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 82209907429036952849055752) (lf 6862963500321660567580) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 138001394393243) (lf 9298122893429356281928) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072694811) (lf 74769340989448) (lf 67626072694811) (lf 67626072694811)) (node (lf 3277083) (lf 1062964968028782612) (lf 3277083) (lf 3277083))) (node (node (lf 120409073868947) (lf 7379517371482252951582) (lf 120409073868947) (lf 120409073868947)) (node (lf 2105533) (lf 1157554855733985288) (lf 2105533) (lf 2105533)) (node (lf 761937) (lf 82466727706636) (lf 761937) (lf 761937)) (node (lf 3293515) (lf 6979731494) (lf 3293515) (lf 3293515))) (node (node (lf 11879653513) (lf 9150548923247225389096) (lf 11879653513) (lf 11879653513)) (node (lf 130305886871749) (lf 93469293232148) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722695729) (lf 137447141326860) (lf 62129722695729) (lf 62129722695729)) (node (lf 3506553) (lf 9224434997425697816650) (lf 3506553) (lf 3506553)))) (node (node (node (lf 900812294652559497) (lf 7895981166252251250712) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 31339772796967) (lf 9150566945342316298294) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 141300398358596) (lf 1761367) (lf 1761367)) (node (lf 9445872510601273245884) (lf 111055640772628) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 46732801187861) (lf 7379535384781250838556) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 8855392031758801862734) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675210) (lf 882780298319020040) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424553) (lf 945838390623125526) (lf 3424553) (lf 3424553))) (node (node (lf 990895282853224602) (lf 7822320294045380313118) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 13691846853) (lf 17247387660) (lf 13691846853) (lf 13691846853)) (node (lf 1712289) (lf 84669374873612) (lf 1712289) (lf 1712289)) (node (lf 3539285) (lf 7919419430) (lf 3539285) (lf 3539285))) (node (node (lf 95669055742090) (lf 9371765739143089799212) (lf 95669055742090) (lf 95669055742090)) (node (lf 12322848423588720590862) (lf 137447611514900) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104933028021) (lf 1126029657402867724) (lf 139104933028021) (lf 139104933028021)) (lf 3441023))) (node (node (node (lf 1171471) (lf 8855364980474223640600) (lf 1171471) (lf 1171471)) (node (lf 12752183446) (lf 9150512904345811009594) (lf 12752183446) (lf 12752183446)) (node (lf 999917878962176150) (lf 1157559258746617938) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2105593) (lf 1125993373518610452) (lf 2105593) (lf 2105593))) (node (node (lf 118209782161559) (lf 8043699236229295472668) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341883) (lf 9372026971011221946454) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 945830695518486536) (lf 14832853197) (lf 14832853197)) (node (lf 3227955) (lf 9224434968838395494422) (lf 3227955) (lf 3227955))) (node (node (lf 86441664369572614550765582) (lf 9372080983420424912926) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 119310502109321) (lf 141304022384652) (lf 119310502109321) (lf 119310502109321)) (node (lf 7181262891) (lf 882798990016725004) (lf 7181262891) (lf 7181262891)) (node (lf 3309923) (lf 129750291808294) (lf 3309923) (lf 3309923))) (node (node (lf 1062952877965025450) (lf 7896026214343152943150) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 5436416017) (lf 141297579343898) (lf 5436416017) (lf 5436416017)) (node (lf 1684415537855774774) (lf 675618012786769934) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 9371648630159615164432)))) (node (node (node (node (lf 565257) (lf 7822320286348798918672) (lf 565257) (lf 565257)) (node (lf 3288670225) (lf 9372062977818008420398) (lf 3288670225) (lf 3288670225)) (node (lf 120410953375891) (lf 141303619682342) (lf 120410953375891) (lf 120410953375891)) (node (lf 69827243630651) (lf 693636807732150292) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 7600842271574581174410) (lf 8043492070646436053020) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 33539064487963) (lf 8855355999663247949896) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711885001) (lf 882780298318807048) (lf 16711885001) (lf 16711885001)) (node (lf 3211543) (lf 6979895316) (lf 3211543) (lf 3211543))) (node (node (lf 50029859676187) (lf 7379454321087469649950) (lf 50029859676187) (lf 50029859676187)) (node (lf 466993) (lf 141296371073032) (lf 466993) (lf 466993)) (node (lf 17114587355) (lf 107756703088652) (lf 17114587355) (lf 17114587355)) (node (lf 3227975) (lf 882798990016725030) (lf 3227975) (lf 3227975))) (node (node (lf 12148121769) (lf 7896107275837910876200) (lf 12148121769) (lf 12148121769)) (node (lf 59928820162635) (lf 141296774479886) (lf 59928820162635) (lf 59928820162635)) (node (lf 2089201) (lf 945863679390810124) (lf 2089201) (lf 2089201)) (node (lf 3309941) (lf 129749620408370) (lf 3309941) (lf 3309941)))) (node (node (node (lf 110510650499207) (lf 7895909108658213191704) (lf 110510650499207) (lf 110510650499207)) (node (lf 168229171806259) (lf 9150485880549023481910) (lf 168229171806259) (lf 168229171806259)) (node (lf 102762974726248130400632852) (lf 141300800766002) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 114852675792889672658419804) (lf 882790193923571732) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 936845490254913672) (lf 9297933718055750565916) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 138001260044443) (lf 9372026963314640552008) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733439179) (lf 74771488473096) (lf 121510733439179) (lf 121510733439179)) (node (lf 3440925) (lf 129749620686868) (lf 3440925) (lf 3440925))) (node (node (lf 8043618172539944263818) (lf 9150404802561591132190) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1450145) (lf 2214756364) (lf 1450145) (lf 1450145)) (node (lf 1827033) (lf 945838390622994444) (lf 1827033) (lf 1827033)) (node (lf 3490125) (lf 137447141163046) (lf 3490125) (lf 3490125))) (node (node (lf 32438747504683) (lf 9371927866530652176424) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898132676) (lf 10805100564) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177937) (lf 1098989367538040844) (lf 16175177937) (lf 16175177937)) (lf 3244411))) (node (node (node (lf 11476885643) (lf 9150404799263056248856) (lf 11476885643) (lf 11476885643)) (node (lf 34638307680279) (lf 9372062982216054931510) (lf 34638307680279) (lf 34638307680279)) (node (lf 65427317907539) (lf 141300800766022) (lf 65427317907539) (lf 65427317907539)) (node (lf 14093889002893308837950) (lf 134148203528212) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 30238650343447) (lf 8043618171436002656284) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107381) (lf 9372062995410194464846) (lf 12685107381) (lf 12685107381)) (node (lf 9224362949183415074970) (lf 74773770321928) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195179) (lf 82471291240470) (lf 3195179) (lf 3195179))) (node (node (lf 17044242358287) (lf 7600977379558972555294) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468220762757857351) (lf 17247551500) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66528037642281) (lf 93461307244556) (lf 66528037642281) (lf 66528037642281)) (node (lf 3318163) (lf 1062960569982205990) (lf 3318163) (lf 3318163))) (node (node (lf 59926672416811) (lf 7527172396562072010796) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966972619) (lf 141297310810134) (lf 14966972619) (lf 14966972619)) (node (lf 138555110105268) (lf 675618010907705358) (lf 138555110105268) (lf 138555110105268)) (lf 5756068777307456864272))) (node (node (node (lf 43433863667727) (lf 8855401009271242670104) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639449) (lf 8043735281518988918842) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 141303619682408) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 115454224252948) (lf 3318163) (lf 3318163))) (node (node (lf 7895918115861830975622) (lf 8855364982673246896156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228243487) (lf 9372026973210245202010) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 693632409685573644) (lf 16980353237) (lf 16980353237)) (node (lf 3391797) (lf 84667093270554) (lf 3391797) (lf 3391797))) (node (node (lf 122606218043535) (lf 9150368779262130241576) (lf 122606218043535) (lf 122606218043535)) (node (lf 1663051) (lf 1157509776159227918) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 93465468026892) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260777) (lf 137447141720102) (lf 3260777) (lf 3260777))) (node (node (lf 25841409253391) (lf 8043618181331607306286) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448465) (lf 1157554856941944858) (lf 14027448465) (lf 14027448465)) (node (lf 66528440295481) (lf 78068681326606) (lf 66528440295481) (lf 66528440295481)) (lf 7895918111459421437968)))) (node (node (node (node (lf 9597689991) (lf 8043699229632225706000) (lf 9597689991) (lf 9597689991)) (node (lf 11879702697) (lf 9372026952319524274228) (lf 11879702697) (lf 11879702697)) (node (lf 119860996235410) (lf 141298653085738) (lf 119860996235410) (lf 119860996235410)) (node (lf 13946297033705294348346) (lf 882787994900283412) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 9346855575561) (lf 9371657643955939688476) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638576050203) (lf 8855365006862502707272) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398278219) (lf 74773770108936) (lf 51133398278219) (lf 51133398278219)) (node (lf 3375385) (lf 137447141326868) (lf 3375385) (lf 3375385))) (node (node (lf 1270064576834273307) (lf 6862963501421172195358) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1564861) (lf 1157509775756574728) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 6979485708) (lf 14967038111) (lf 14967038111)) (node (lf 3375433) (lf 1062942977795899430) (lf 3375433) (lf 3375433))) (node (node (lf 30239724216359) (lf 9371846801737359360040) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710733) (lf 141296774594574) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114734767) (lf 107760058925068) (lf 17114734767) (lf 17114734767)) (node (lf 3277175) (lf 1062960569982206002) (lf 3277175) (lf 3277175)))) (node (node (node (lf 110511187435657) (lf 7379409281792660979736) (lf 110511187435657) (lf 110511187435657)) (node (lf 64324987412501) (lf 8855364996966898057270) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206611) (lf 141303082745906) (lf 134705007206611) (lf 134705007206611)) (node (lf 114852675792886373586534460) (lf 1062934181702746132) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 115459056910483) (lf 8043564128240474112028) (lf 115459056910483) (lf 115459056910483)) (node (lf 9224227824150619963546) (lf 8043708269816829296716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003676356819) (lf 1062924286098046984) (lf 138003676356819) (lf 138003676356819)) (node (lf 3408159) (lf 134148338384916) (lf 3408159) (lf 3408159))) (node (node (lf 33537051025429) (lf 7600896314765679738910) (lf 33537051025429) (lf 33537051025429)) (node (lf 1613893) (lf 141297310679052) (lf 1613893) (lf 1613893)) (node (lf 1810649) (lf 1125982378402168844) (lf 1810649) (lf 1810649)) (node (lf 3227987) (lf 1062957271447273510) (lf 3227987) (lf 3227987))) (node (node (lf 1342130966160048171) (lf 9298275998224501112872) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1695823) (lf 115459526115348) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 1062964968028782604) (lf 68727597867093) (lf 68727597867093)) (lf 3416479))) (node (node (node (lf 1946296333) (lf 7600959361861928157208) (lf 1946296333) (lf 1946296333)) (node (lf 65424633258007) (lf 8043681238323460374586) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003799) (lf 17247944774) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153061709118423230) (lf 882798990016725012) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1252047977422454807) (lf 9371783744745506291740) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685058221) (lf 9371909876321398472788) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 1125974681820905480) (lf 8389369947) (lf 8389369947)) (node (lf 3326251) (lf 882787994900512790) (lf 3326251) (lf 3326251))) (node (node (lf 52228882915343) (lf 8043735266125826129950) (lf 52228882915343) (lf 52228882915343)) (node (lf 1646665) (lf 141301337702412) (lf 1646665) (lf 1646665)) (node (lf 1621361844068098088) (lf 111055640772620) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3473761) (lf 1062964968028782630) (lf 3473761) (lf 3473761))) (node (node (lf 90673421238059478307651596) (lf 9150512896649229615148) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 999913480378728590) (lf 1157536164975558678) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69827109511255) (lf 882783596853755918) (lf 69827109511255) (lf 69827109511255)) (lf 7895891089861657165840))) (node (node (node (lf 113809185431691) (lf 9298239960631389061144) (lf 113809185431691) (lf 113809185431691)) (node (lf 8120639513) (lf 9371909862027747311674) (lf 8120639513) (lf 8120639513)) (node (lf 5973385289) (lf 141303082827884) (lf 5973385289) (lf 5973385289)) (node (lf 3482023) (lf 7919255572) (lf 3482023) (lf 3482023))) (node (node (lf 7896026205551422750854) (lf 8855401011470265925660) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819325103) (lf 9298276037806919712880) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 78070023307276) (lf 6376087639) (lf 6376087639)) (node (lf 3350935) (lf 1062934181702844442) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843104918) (lf 7379517376979811090472) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1486246156383649867) (lf 141296773939214) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 13429788193594314407980) (lf 1125993373518610444) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3244397) (lf 945849385739501610) (lf 3244397) (lf 3244397))) (node (node (lf 11879702699) (lf 7600959373956556062766) (lf 11879702699) (lf 11879702699)) (node (lf 16174948553) (lf 93469293232166) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955257345633878072) (lf 1098956382188912654) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 7895963147455695224848)))) (node (node (node (node (lf 1677860873) (lf 9298122862643030704144) (lf 1677860873) (lf 1677860873)) (node (lf 11879686289) (lf 8043618185729653817398) (lf 11879686289) (lf 11879686289)) (node (lf 64327403610195) (lf 1157540564364312618) (lf 64327403610195) (lf 64327403610195)) (node (lf 139654890217690) (lf 82470351585300) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 44531361882121) (lf 7822176177757792567324) (lf 44531361882121) (lf 44531361882121)) (node (lf 67623924949019) (lf 8855392028460266979400) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232909905995) (lf 1125974681820692488) (lf 52232909905995) (lf 52232909905995)) (node (lf 3490073) (lf 1098989367538040852) (lf 3490073) (lf 3490073))) (node (node (lf 120407194820755) (lf 7379481342685233922078) (lf 120407194820755) (lf 120407194820755)) (node (lf 2105535) (lf 141296371548168) (lf 2105535) (lf 2105535)) (node (lf 9371950412022486253726) (lf 137447140917260) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3539273) (lf 107756703334438) (lf 3539273) (lf 3539273))) (node (node (lf 1384489) (lf 9298086847040151207976) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114897932) (lf 88521021014036) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1695919) (lf 6979895308) (lf 1695919) (lf 1695919)) (node (lf 3408249) (lf 945863681806843972) (lf 3408249) (lf 3408249)))) (node (node (node (lf 900803498022609030) (lf 9297870665461944008728) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16443187381) (lf 8043744286519220420662) (lf 16443187381) (lf 16443187381)) (node (lf 9003002018649834406084) (lf 107756837699617) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139105067180221) (lf 93461307244564) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3556974613) (lf 6863008536317934354460) (lf 3556974613) (lf 3556974613)) (node (lf 4094124077) (lf 9372026965513663807564) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855819) (lf 675614713446580232) (lf 138003407855819) (lf 138003407855819)) (node (lf 3260711) (lf 82466727837718) (lf 3260711) (lf 3260711))) (node (node (lf 51131384569877) (lf 9150422816960100646942) (lf 51131384569877) (lf 51131384569877)) (node (lf 5704884293) (lf 10804838412) (lf 5704884293) (lf 5704884293)) (node (lf 1777873) (lf 882790193923571724) (lf 1777873) (lf 1777873)) (node (lf 3375445) (lf 115454224416806) (lf 3375445) (lf 3375445))) (node (node (lf 96218878664843) (lf 7527055302971760164908) (lf 96218878664843) (lf 96218878664843)) (node (lf 52232104534087) (lf 10805493780) (lf 52232104534087) (lf 52232104534087)) (node (lf 1675407239156768820) (lf 129749620686860) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3539325))) (node (node (node (lf 42334217707533) (lf 9298059816646293913624) (lf 42334217707533) (lf 42334217707533)) (node (lf 12752191671) (lf 8043699252721969889338) (lf 12752191671) (lf 12752191671)) (node (lf 103367511432038939215151126) (lf 141300801126474) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056889) (lf 93465468026900) (lf 1056889) (lf 1056889))) (node (node (lf 100615582834835) (lf 8043681221830785957916) (lf 100615582834835) (lf 100615582834835)) (node (lf 16980091053) (lf 9298140915524447191126) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 1062924286098292744) (lf 8389369933) (lf 8389369933)) (node (lf 3359023) (lf 7748515298953851863062) (lf 3359023) (lf 3359023))) (node (node (lf 86440483642843358226989070) (lf 9150566932148176764958) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 57729259986953) (lf 134151224066060) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 134148203528204) (lf 7315742795) (lf 7315742795)) (node (lf 3162467) (lf 134148204068902) (lf 3162467) (lf 3162467))) (node (node (lf 12684992683) (lf 9298140892434703007788) (lf 12684992683) (lf 12684992683)) (node (lf 5436465169) (lf 84664945745946) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537923154006) (lf 1062927584632930318) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 6862891436130552741904))) (node (node (node (lf 113810124955787) (lf 6420178592157042720796) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416622761) (lf 9371927876426256826426) (lf 12416622761) (lf 12416622761)) (node (lf 5973286937) (lf 141304022384758) (lf 5973286937) (lf 5973286937)) (node (lf 3244303) (lf 945863679390810132) (lf 3244303) (lf 3244303))) (node (node (lf 84628054252200188107210760) (lf 9150566931048665137180) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292319) (lf 10805583884) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 1098956382188716044) (lf 6376054863) (lf 6376054863)) (node (lf 3473729) (lf 765696602404110362) (lf 3473729) (lf 3473729))) (node (node (lf 270367) (lf 9371765736944066543656) (lf 270367) (lf 270367)) (node (lf 113813212455051) (lf 88520216068110) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104396091565) (lf 115454224252940) (lf 139104396091565) (lf 139104396091565)) (node (lf 3441009) (lf 8707773023381373927466) (lf 3441009) (lf 3441009))) (node (node (lf 12819226767) (lf 9298077843139431333934) (lf 12819226767) (lf 12819226767)) (node (lf 50033618231379) (lf 8657616934) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056315) (lf 882783596854001678) (lf 2056315) (lf 2056315)) (lf 6862972500923845558288))))) (node (node (node (node (node (lf 9799024774) (lf 7527109330774125920272) (lf 9799024774) (lf 9799024774)) (node (lf 3288719377) (lf 9150666020136072118318) (lf 3288719377) (lf 3288719377)) (node (lf 120410953392339) (lf 8657895462) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727732002875) (lf 882783599270068238) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 6420178585566483398790) (lf 7600770212876601507868) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16711622809) (lf 9372080998813587701818) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 74769340923912) (lf 14564368585) (lf 14564368585)) (node (lf 3490065) (lf 1126007667169984532) (lf 3490065) (lf 3490065))) (node (node (lf 972878685320454280) (lf 9372080982320913285148) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 516145) (lf 137449759055994) (lf 516145) (lf 516145)) (node (lf 8523603999) (lf 2550300684) (lf 8523603999) (lf 8523603999)) (node (lf 3293509) (lf 7748515301152875118618) (lf 3293509) (lf 3293509))) (node (node (lf 1319069) (lf 9150422822457658785832) (lf 1319069) (lf 1319069)) (node (lf 119860459298954) (lf 945833995731091470) (lf 119860459298954) (lf 119860459298954)) (node (lf 131957301805228) (lf 137447141163020) (lf 131957301805228) (lf 131957301805228)) (node (lf 3178869) (lf 111055641034802) (lf 3178869) (lf 3178869)))) (node (node (node (lf 40134926016521) (lf 6715317487938654404632) (lf 40134926016521) (lf 40134926016521)) (node (lf 32439284441139) (lf 7600959378354602573878) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158293) (lf 1157562554597195818) (lf 64327135158293) (lf 64327135158293)) (node (lf 2072701) (lf 84664945688596) (lf 2072701) (lf 2072701))) (node (node (lf 936836693155233928) (lf 7527046286976412385308) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 105015911211163) (lf 8855419050058031251528) (lf 105015911211163) (lf 105015911211163)) (node (lf 67626072629275) (lf 765686706262409224) (lf 67626072629275) (lf 67626072629275)) (node (lf 3293467) (lf 1098993765584617492) (lf 3293467) (lf 3293467))) (node (node (lf 6862900449933387776138) (lf 7600878300367170224158) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515697) (lf 1157559253780561928) (lf 1515697) (lf 1515697)) (node (lf 729169) (lf 882787994900283404) (lf 729169) (lf 729169)) (node (lf 3342667) (lf 129749620244518) (lf 3342667) (lf 3342667))) (node (node (lf 12416524425) (lf 9298122875837170237480) (lf 12416524425) (lf 12416524425)) (node (lf 130306960629963) (lf 141298653020180) (lf 130306960629963) (lf 130306960629963)) (node (lf 13577380161132188794928) (lf 945866977925742604) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3539321) (lf 1126029657402867816) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10403045515) (lf 7379517368183718068248) (lf 10403045515) (lf 10403045515)) (node (lf 31339772796951) (lf 9298140897932261146678) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426915254355) (lf 1157559257807093828) (lf 65426915254355) (lf 65426915254355)) (node (lf 2089087) (lf 115454224154644) (lf 2089087) (lf 2089087))) (node (node (lf 5704687637) (lf 7527109337371195686940) (lf 5704687637) (lf 5704687637)) (node (lf 4094009373) (lf 9150666037728258162766) (lf 4094009373) (lf 4094009373)) (node (lf 8191345281055680184474) (lf 74771488620552) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3457321) (lf 82470351716374) (lf 3457321) (lf 3457321))) (node (node (lf 990895282853224602) (lf 8043681222930297585694) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 14228717765) (lf 107762944606220) (lf 14228717765) (lf 14228717765)) (node (lf 9445732885817342951584) (lf 1098962979258581004) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490135) (lf 137447141326886) (lf 3490135) (lf 3490135))) (node (node (lf 102266125508746) (lf 7527109346167288709164) (lf 102266125508746) (lf 102266125508746)) (node (lf 14027448523) (lf 1157509776696098838) (lf 14027448523) (lf 14027448523)) (node (lf 136905641074869) (lf 134148338384908) (lf 136905641074869) (lf 136905641074869)) (lf 3473791))) (node (node (node (lf 25840603766799) (lf 7896161310237346398232) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655833) (lf 9298086856935755857978) (lf 3825655833) (lf 3825655833)) (node (lf 118761685926038) (lf 141301337997394) (lf 118761685926038) (lf 118761685926038)) (node (lf 2105585) (lf 107756703334420) (lf 2105585) (lf 2105585))) (node (node (lf 118208171532435) (lf 9371864809538799108124) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309039) (lf 9298276023513268551766) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 74774710386696) (lf 16980353243) (lf 16980353243)) (node (lf 3277107) (lf 765696601867206682) (lf 3277107) (lf 3277107))) (node (node (lf 87421577519247) (lf 7379481348182792060968) (lf 87421577519247) (lf 87421577519247)) (node (lf 118761216090308) (lf 88520215658510) (lf 118761216090308) (lf 118761216090308)) (node (lf 1941613) (lf 93463186325516) (lf 1941613) (lf 1941613)) (node (lf 3342691) (lf 1126029657402867750) (lf 3342691) (lf 3342691))) (node (node (lf 1433647) (lf 9150404811357684154414) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 141297579507738) (lf 7583965201) (lf 7583965201)) (node (lf 2039929) (lf 693632410490978318) (lf 2039929) (lf 2039929)) (lf 6715326490739862650896)))) (node (node (node (node (lf 172045) (lf 7896107262643771342864) (lf 172045) (lf 172045)) (node (lf 7583703081) (lf 9371765743541136310324) (lf 7583703081) (lf 7583703081)) (node (lf 119861130461395) (lf 17247944742) (lf 119861130461395) (lf 119861130461395)) (node (lf 69827243499579) (lf 82465922400276) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7600842271574581174406) (lf 8855148809891132719132) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 67624059232307) (lf 9298077857433082495048) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564270233) (lf 74771488407560) (lf 14564270233) (lf 14564270233)) (node (lf 3277079) (lf 129749620408340) (lf 3277079) (lf 3277079))) (node (node (lf 50031738724379) (lf 7895963155152276619294) (lf 50031738724379) (lf 50031738724379)) (node (lf 1056825) (lf 74769005445128) (lf 1056825) (lf 1056825)) (node (lf 14967070879) (lf 4697784332) (lf 14967070879) (lf 14967070879)) (node (lf 3260743) (lf 93463186325542) (lf 3260743) (lf 3260743))) (node (node (lf 1409192) (lf 8043681228427855724584) (lf 1409192) (lf 1409192)) (node (lf 59928551710789) (lf 1157554856136638478) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974479) (lf 107759119400972) (lf 1974479) (lf 1974479)) (node (lf 3342709) (lf 134148203790386) (lf 3342709) (lf 3342709)))) (node (node (node (lf 92919001325703) (lf 8043483061248158040088) (lf 92919001325703) (lf 92919001325703)) (node (lf 1482805) (lf 9371846809433940754486) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400518164) (lf 141301337702450) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 114852675792889672658419772) (lf 84667093172244) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10403111059) (lf 9371720694350722990108) (lf 10403111059) (lf 10403111059)) (node (lf 855787295844155546) (lf 9298276015816687157320) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 138003542139091) (lf 909801896485748744) (lf 138003542139091) (lf 138003542139091)) (node (lf 3473693) (lf 1099008059235991572) (lf 3473693) (lf 3473693))) (node (node (lf 8043618171440365453450) (lf 9297978755151535980574) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2105521) (lf 10804690956) (lf 2105521) (lf 2105521)) (node (lf 1827025) (lf 82470351585292) (lf 1827025) (lf 1827025)) (node (lf 3457359) (lf 107756837699622) (lf 3457359) (lf 3457359))) (node (node (lf 58827831894059) (lf 9150666016837537234984) (lf 58827831894059) (lf 58827831894059)) (node (lf 990906280989769924) (lf 17247551508) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16175177905) (lf 111058593857548) (lf 16175177905) (lf 16175177905)) (lf 3277179))) (node (node (node (lf 13624369291) (lf 9297978751853001097240) (lf 13624369291) (lf 13624369291)) (node (lf 65425170161715) (lf 9372080996614564446262) (lf 65425170161715) (lf 65425170161715)) (node (lf 52232641470487) (lf 141301337702470) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114816735) (lf 7919157268) (lf 17114816735) (lf 17114816735))) (node (node (lf 47830836387863) (lf 8855274910680699322396) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107373) (lf 9372081009808703979598) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956382669815962) (lf 1062924286098194440) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244331) (lf 1125982378402299926) (lf 3244331) (lf 3244331))) (node (node (lf 34636696870935) (lf 8043699237328807100446) (lf 34636696870935) (lf 34636696870935)) (node (lf 179225630408775) (lf 141300800765964) (lf 179225630408775) (lf 179225630408775)) (node (lf 62129453998121) (lf 3355754508) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375457) (lf 1098989367538040870) (lf 3375457) (lf 3375457))) (node (node (lf 59927477723179) (lf 8043699245025388494892) (lf 59927477723179) (lf 59927477723179)) (node (lf 122609439694991) (lf 1157518572789252118) (lf 122609439694991) (lf 122609439694991)) (node (lf 136355885252788) (lf 693632409685622798) (lf 136355885252788) (lf 136355885252788)) (lf 5829855753602429288464))) (node (node (node (lf 1216014782356914191) (lf 9150548914451132366872) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 8120639541) (lf 8043744288718243676218) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 17247944808) (lf 5973401685) (lf 5973401685)) (node (lf 3350935) (lf 6979731476) (lf 3350935) (lf 3350935))) (node (node (lf 7896026205551489900690) (lf 7896161312436369653788) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8523341871) (lf 9298276025712291807322) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 78067875823628) (lf 14832803997) (lf 14832803997)) (node (lf 3424565) (lf 909811792090546202) (lf 3424565) (lf 3424565))) (node (node (lf 122608365592727) (lf 9297942731852075089960) (lf 122608365592727) (lf 122608365592727)) (node (lf 50033081294923) (lf 78067875979278) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722466349) (lf 1062942977795899404) (lf 62129722466349) (lf 62129722466349)) (node (lf 3309929) (lf 882798990016790570) (lf 3309929) (lf 3309929))) (node (node (lf 11142112670088899674126) (lf 8855274920576303972398) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 14027432137) (lf 1157559254988521498) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955258445950943320) (lf 78070023503886) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 8043492064049366286352)))) (node (node (node (node (lf 10134560903) (lf 9371864802941729341456) (lf 10134560903) (lf 10134560903)) (node (lf 11879702673) (lf 9372080995515052818484) (lf 11879702673) (lf 11879702673)) (node (lf 119861130453138) (lf 1157532867782803498) (lf 119861130453138) (lf 119861130453138)) (node (lf 13946306040904549089338) (lf 82468069883924) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 26939175854093) (lf 6862945485923151052828) (lf 26939175854093) (lf 26939175854093)) (node (lf 67624193450011) (lf 9150512912042392404040) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626206978131) (lf 1062924286097981448) (lf 67626206978131) (lf 67626206978131)) (node (lf 3408153) (lf 945866977925742612) (lf 3408153) (lf 3408153))) (node (node (lf 1270064576834289691) (lf 7527046288075924013086) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1564857) (lf 141296371286024) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 129749619998732) (lf 17114587343) (lf 17114587343)) (node (lf 3424585) (lf 1098971775351734310) (lf 3424585) (lf 3424585))) (node (node (lf 161631296618535) (lf 9371864816135868874792) (lf 161631296618535) (lf 161631296618535)) (node (lf 44535388872717) (lf 1157562552718147598) (lf 44535388872717) (lf 44535388872717)) (node (lf 16174932143) (lf 1126007667169984524) (lf 16174932143) (lf 16174932143)) (node (lf 3309943) (lf 1126010965704917042) (lf 3309943) (lf 3309943)))) (node (node (node (lf 110512261177481) (lf 7600770210677578252312) (lf 110512261177481) (lf 110512261177481)) (node (lf 11363716799950966136882) (lf 9150512902146787754038) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134704470319301) (lf 141303619682354) (lf 134704470319301) (lf 134704470319301)) (node (lf 139105067245805) (lf 1098962979258581012) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1946361877) (lf 9150368772665060474908) (lf 1946361877) (lf 1946361877)) (node (lf 1126003273486385306) (lf 8855419052257054507084) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 122610245066907) (lf 1098953083653881864) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490079) (lf 137447141720084) (lf 3490079) (lf 3490079))) (node (node (lf 51129237069845) (lf 7822257243650597011486) (lf 51129237069845) (lf 51129237069845)) (node (lf 46734412161093) (lf 88521021014028) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810641) (lf 84664945688588) (lf 1810641) (lf 1810641)) (node (lf 3277139) (lf 107760058925094) (lf 3277139) (lf 3277139))) (node (node (lf 1342130966965354539) (lf 9372062974519473537064) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 44535523139655) (lf 141301337702420) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867061) (lf 1098993765584617484) (lf 68727597867061) (lf 68727597867061)) (lf 3441021))) (node (node (node (lf 3020038157) (lf 7822320290746845429784) (lf 3020038157) (lf 3020038157)) (node (lf 65424633159703) (lf 8855337977568157040698) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907527) (lf 141304022384710) (lf 65427317907527) (lf 65427317907527)) (node (lf 2105473) (lf 93463186325524) (lf 2105473) (lf 2105473))) (node (node (lf 1252047979033067543) (lf 7600959364060951412764) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685058205) (lf 9298239993616737894484) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 765686708141637640) (lf 6241869853) (lf 6241869853)) (node (lf 3391789) (lf 82468070113302) (lf 3391789) (lf 3391789))) (node (node (lf 52231030431771) (lf 9150548917749667250206) (lf 52231030431771) (lf 52231030431771)) (node (lf 48933166964805) (lf 10805379084) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621357445551554600) (lf 115454224154636) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3490145) (lf 115456640434214) (lf 3490145) (lf 3490145))) (node (node (lf 11068532865974057410572) (lf 7896161321232462676012) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5436465229) (lf 1157540563022135318) (lf 5436465229) (lf 5436465229)) (node (lf 69827109511223) (lf 78070023356430) (lf 69827109511223) (lf 69827109511223)) (lf 9297843639466133225488))) (node (node (node (lf 113810124972175) (lf 9372026936926361485336) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639157) (lf 8855419042361449857082) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 1157562559026380908) (lf 8120901717) (lf 8120901717)) (node (lf 3514795) (lf 137447141163028) (lf 3514795) (lf 3514795))) (node (node (lf 1253401) (lf 9298122869240100470812) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 9372063014101892137072) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 909805195020582924) (lf 6376087631) (lf 6376087631)) (node (lf 3375425) (lf 1098962979258679322) (lf 3375425) (lf 3375425))) (node (node (lf 8191210140627843104910) (lf 7896026211044618059816) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1486246157188956235) (lf 1157518572252381198) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 13429734148749316948012) (lf 107756703334412) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3342701) (lf 1062942977795964970) (lf 3342701) (lf 3342701))) (node (node (lf 105015105904783) (lf 7822320302841473335342) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027399313) (lf 141298653020198) (lf 14027399313) (lf 14027399313)) (node (lf 140754200461528) (lf 78073244729358) (lf 140754200461528) (lf 140754200461528)) (lf 9297915697060171284496)))) (node (node (node (node (lf 4899086345) (lf 9298239956233342550032) (lf 4899086345) (lf 4899086345)) (node (lf 16174686381) (lf 8855274924974350483510) (lf 16174686381) (lf 16174686381)) (node (lf 51132995625029) (lf 141298653528106) (lf 51132995625029) (lf 51132995625029)) (node (lf 139654890217658) (lf 1062931982679457812) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 82209907356971112272592904) (lf 7895963154052764991516) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 67623924883483) (lf 9298113886230101524552) (lf 67623924883483) (lf 67623924883483)) (node (lf 52232909905947) (lf 639585915219591176) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522841) (lf 111058593857556) (lf 3522841) (lf 3522841))) (node (node (lf 102815008776331) (lf 8043564129339985739806) (lf 102815008776331) (lf 102815008776331)) (node (lf 1548473) (lf 1157536164036034568) (lf 1548473) (lf 1548473)) (node (lf 778333) (lf 693636807732150284) (lf 778333) (lf 778333)) (node (lf 3195211) (lf 4698030118) (lf 3195211) (lf 3195211))) (node (node (lf 57727649128487) (lf 7896161319033439420456) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082885) (lf 141297579147284) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114456239) (lf 129749620408332) (lf 17114456239) (lf 17114456239)) (node (lf 3424633) (lf 111058593857606) (lf 3424633) (lf 3424633)))) (node (node (node (lf 900812294115631238) (lf 9371657641756916432920) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16443220149) (lf 8855401025763917086774) (lf 16443220149) (lf 16443220149)) (node (lf 990910679573217476) (lf 107760797139012) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 139104664527037) (lf 3355754516) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5704458261) (lf 7896026204447548293148) (lf 5704458261) (lf 5704458261)) (node (lf 4094124061) (lf 9372062994310682837068) (lf 4094124061) (lf 4094124061)) (node (lf 120410684874907) (lf 693629111956094984) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 882787994900414486) (lf 3309863) (lf 3309863))) (node (node (lf 85837127663781805736280084) (lf 9297996769550045495326) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459212463857270853) (lf 8657354764) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105561) (lf 84667093172236) (lf 2105561) (lf 2105561)) (node (lf 3391829) (lf 6979895334) (lf 3391829) (lf 3391829))) (node (node (lf 102815948431499) (lf 8043564137036567134252) (lf 102815948431499) (lf 102815948431499)) (node (lf 43435743043599) (lf 17247944724) (lf 43435743043599) (lf 43435743043599)) (node (lf 1675405039931916340) (lf 137447141605388) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3359103))) (node (node (node (lf 3020136461) (lf 9371864807339775852568) (lf 3020136461) (lf 3020136461)) (node (lf 104465954168982) (lf 8855355991966666555450) (lf 104465954168982) (lf 104465954168982)) (node (lf 122609976631447) (lf 1157562556744679498) (lf 122609976631447) (lf 122609976631447)) (node (lf 1056881) (lf 1062942977795899412) (lf 1056881) (lf 1056881))) (node (node (lf 118207768879251) (lf 8855337961075482624028) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341815) (lf 9371927891819419615318) (lf 4228341815) (lf 4228341815)) (node (lf 6241755165) (lf 1125974681821003784) (lf 6241755165) (lf 6241755165)) (node (lf 3506479) (lf 1062931982679851030) (lf 3506479) (lf 3506479))) (node (node (lf 86441664234464075638292494) (lf 9298140884738121613342) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 99135754527527676485877768) (lf 141303619682316) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315742763) (lf 7919157260) (lf 7315742763) (lf 7315742763)) (node (lf 3195235) (lf 7919697958) (lf 3195235) (lf 3195235))) (node (node (lf 15906218155) (lf 9372026947921477763116) (lf 15906218155) (lf 15906218155)) (node (lf 7583965261) (lf 84671052693530) (lf 7583965261) (lf 7583965261)) (node (lf 1684415537923153974) (lf 1098956382188765198) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 7379400270195359711248))) (node (node (node (lf 113811198697611) (lf 6641539521041959993372) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416622745) (lf 9150666026733141884986) (lf 12416622745) (lf 12416622745)) (node (lf 8120901657) (lf 639585914816921608) (lf 8120901657) (lf 8120901657)) (node (lf 3293455) (lf 107759119400980) (lf 3293455) (lf 3293455))) (node (node (lf 84628054252200188107194376) (lf 9298140883638609985564) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819226783) (lf 88520216551438) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 78073244532748) (lf 8523604055) (lf 8523604055)) (node (lf 3506497) (lf 8707628899397204787226) (lf 3506497) (lf 3506497))) (node (node (lf 270365) (lf 7379535391378320605224) (lf 270365) (lf 270365)) (node (lf 120410282221707) (lf 141296774201358) (lf 120410282221707) (lf 120410282221707)) (node (lf 132507057627309) (lf 6979731468) (lf 132507057627309) (lf 132507057627309)) (node (lf 3457393) (lf 9224281857446180896810) (lf 3457393) (lf 3457393))) (node (node (lf 855780697969082510) (lf 7896161322331974303790) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 1522266157846528083) (lf 17247551526) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827377979499) (lf 78070023602190) (lf 69827377979499) (lf 69827377979499)) (lf 7379481334988652527632))))))
set_option maxRecDepth 524288 in
private def p28054 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41dc4a1854706f641f624383488b63199c1fa85b096932d1c5a48332a0f70d0427583aea0f3199c2d8507789c613941a4507586f60f527d8c6f9062527d62a48fb10369250e1f583d4923b250c03580691239250e4a1806713e941968328312a0e709447274ffb8cf21d6a346cffb0d1941c6339879ea0df1ed436b506d830e13cc0a3506b8f6a1cfa3abc6770eae14a2834c2c920cf13742b881d7073a1b6c396c7590e59419637b90638f821efa830c37b098d417e3d5868ca0bb1ed4376505b84760c4c37687b50df1416624685faa0af1cd4351c7930d4541560c490450a7e0cca377c14304761ab43d086eea0a70b340c9505186820daa827c3bf069d304e278864497ef3054609833297eb2fd45fb8332a04b4094346504d8ef21b425d3c5650aba397a5d2cba5174e0cca825c565036d41262b283751fa73f4c0db50478abe06da822c189020905c60c282f702e1410e80f8734a08300240058d0aa053113c386467d88a640a41a8444f8f2619f2224c44f089214a281fc6590a06193281ec7b50d5540ee32f85a906261dfc3c086fca0731cd481bc7930f5940d629487490f821d3a3b9c7a90ee53f360f68fcd036940ce7e98376930b40040cb468f8ebe1522308c7790d1d183629c853106620c7408e84c9016205d2303c54306620cbc05446058cc6198430286070c1a1844579497f8cce19944c3897f0a962612302c6630cc240cc53e8605150d40ce30585ff14f51c86390834ea05f1d34388466f8d821014337873aa05b07b40dc50218bb215441a84ff588b629027f8c6670cc60de41b9855d0716160c6104fef800e00540d44c798296045a4ecc6670cca276236ac66f0da91c7e33786c08d431b041a9866d8cde1c4a334c70b06a50eb618e86670cc6198419283ad0e3e16840f3861d0c3e124c14482af037607ec2c2866d1852094c5f88b9518ea312462e84bd18ce405c0cb86bb0cd21a843718733022a08ac20180c5177d31261df902098533fc40cd466d892619b462a8c53097a094c626855d1fb91c7e33186610e3e1872594c22b045e064a58cd017032d2a260cb87218e221d3435f471f876a0eb418e832b04ba124c38f84bd06f619b43908c67151219a4385834f18de2c561aa8359068a3122544c6650cc61ccc20184190692312421185cb18f11c86331866104a62a2433486e30e4208b2544c6bb0e1606641a9834f08a22924630466d989e31545f3866d0cc61984390c2890c3d19b67f386e50dd219ac33686a30e72045420180c3175d1c7e24983b5075a0c74195825d0cce198c33085430a620c9430f8289055e0f54024871f18aa31347f386e50cd61c841b98379071615742c18c528e3f14e429884c70e3e2fc45f5825315120d4c1a7845b06ba2f1c8198b1495133fbc385471f8926199c3318a8918ba31bc58c834f0e1619a438f837306f20e2c2ae858318e92c661aa835906ba312459480151fea0d1a544cfe704a61b8c37286690cd61aec38586a303320d4c1a7844508b629245ec80b10032045c0a580f49493199c332854f0aa229221d6c6630cc214e42988325063a30e430e861f09260abc1d68a89098e2c646194a89876a124c25e902d185d27568138352875b0c9418e86630cc2275430f82af0c3a124c33285cb1872199c29f85310b42079c0dd81fb185630cc2c28b79075a12f4617846108a2101439986690d761c2c0cb835113b3153c2a88ae0875b30d46198c2b0a8614fc29c8531098e30b421b83bf18520d9c1d68359071e2a224eacc390cce19943318661064a0c7461b89d9185e187430f8493097a0abc6168c2b186617a458c85a1037607ec2c28b79186a0efc7f089d50ade2b1a58ccc2b185a150c29883b507aa0124817871f0cd21c2c1a7835306ba116c58c8bd120670054818c0b1000d40be333866306e60de41c5855d0b0630d24eccc37187227648118493205d27661fd8c390cce199433186610a7e14c4192831d0b42187c615846118660abc0dd84510bd2161457089d915ce15b461a502f876a40b6615902b88a20d4c814c405204f1c2c812c7ab0e65408e33186610c3940862ae89c2a03f1e4c390501d985a128c5f2501b8846401280cc32b064a0902801c6670cc6400a80bc19d031d40560998114a027094c808c4511ffd403e1b4900d802e001a805c5b70b6a40261158ffd0805401e3a687388ec71d8c2a450058a92100c3b1c7630e6f1de439b500383be1612800c5490d761eac3af4fff880a08b47fec7390e9a1ba27fdc7ab0dc53fe61298fdd8a923f741164ff79faa160a7fac40b000d3fce0cc8ff18d763fbe33486e304593fb600381bf03253fae11486e30cd21aec0cc4fe984a22f6a7f3c25304593f963b185489fc73f742a44fe18aba3f3a7d7cfaf0e413f7e11a854904563f763b18fdb8ef21b9a7ecc02d01553f5e7d981b69fab0e2c7e74a0d8bb62832566c5d91599270e7e583789383199c33189c313813f4e3698fd18e9a1c927e7cfcb06ed3f3636686690d76065a7e5cfb90e41270e33386630ade15c450449c1938615ac4e04fc984ae06627e3c019000d3f1600a80069f8715241a98fc18ebe3efe3d5870a9f7b15247d881b89f771e4c3674fb98cd63ede3b085489f6b07441ca89ce9f6715247d8c6cf1f5f1e4c3b04fad8d9a3eae3d586ba9f530f8c107854f0b51) (q (ReplayFast.packedGroup 6 0x43060c689dea017060407f80a50e871a643d086828de3150c29f832f065606a41b48a4a8cf319dc3a142598196199c330866315f2199457b865701b6430406f80dd016202bc4b1890515ca10f423985d904d20ba45f88c6718720434085900b150617c485187a704b219e437850c38b6616dc1208a14a18314e41988325217e02bc0a250bf86620cac29f8102a17b199c33085430a720cc41978325075e0dfc025804f06fa2bb4054814721122b2c410890512c601a40868b6ca177114c57250b984ea17c407f87a5216f1d6434e4abd8596050a3bec5b70ef926563338661132a152c55e49958cce19844ca8aaca16b42bc3a750b38a5242c634c87a10ea519d633a8684a15f1f0435950ad81fe28bc0a150ab8bca3fbe37187918f561e427f4c29d1fb9318e2008ffd04512a466298c6308a231d24e8c6670cc619844e88a9115f130de02881e4957f02b44104abd8aa226ca4cac54d13292a462b789e093a3199c33089d09497199c332866115ee21dc4d98aad0aa200a45914a1398723fa460749d18ad615c44ef49978cf21a22473cfc10a91217e33286630b991bbe0bf86ee902f19943308abf0cc62b043338abd0a8614fc29c8331064a292c2a5854d1522265c6358817186e060c4e8818d14260b140a488e706d209bc00d803910be11fc05c80ff1f5f08ec82e869698f70cbc1958031035127463308665157e199c55e8a4b0a962a442a6899718d6205c84f8663158214e4198832513a130de3308665157e199c55e8a4b0a962a442a6899718d6205c84f8663158214e419883250b6e284c0c689d193a225f461b4c6b8a860cc41978037015930de0a488e69847198c330825318fa187c526c2ad0759292e5ac800f17711d763ae8548946315247d78374945f1aac3da8696938b19d43bf497d8ada01645ad48c3802a010238cc5f506c21e8c3c08718900b0cbc1958fee887b10f485790aa887b16cc3308667149619945268805145e152c5dc8663149e10f4635856b146215b44e285430a7e14e4198832f06560c940f28b590762052402888c302662fac4be8851020e040c507c0af201925f63308667149619945268805145e152c23d865704ea02e42fa8a0f0f46063433a897d0d8e083c01481a2964b02bc0034a3b8682110a402c8050036150c29f8368900b10f43308665149a199c5258663149e150c29f8c230a9a25f44028b2506d615b42b589c5146206341a08a0f0ba616dc59348058cc2199c5258665149a308c2a6897d006e201451d8a310cc2199c5258663149e15ac21e8b5b00b631ea51dc6610cce292c3328a4d184615344be8037100a10f42a1853907660d0451d8c37138a016463dd0a7118530de330866714961994526854d12fa198c61b90ac9477198c3308a4f0cca293451d85b5087a199c5258b5b16be15b42e9818d1389308e21e86610cce292c3318a4f0a8614e4859856b146231ec8588c23076531ee3308665149a14fc198832b04ea42d463d50b1964619843328a4d147611dc3318a4f0b6a195c2fa87a30cea1b1c3338a4b216615b44e290b118da068c2e9818d12f942d6139827512fa00e442850b3887a31aa858c20f042225f401b8804984710f433086671496198c5278341146215ac6354a2584220f9c2d5477d858a18d2293c7b50f6510f685786610cce292c512897d041e19945268273087a159c32b853f06620cac61185f50a4e11fc2d588510efa041c339801b0d8a068a857c6630cc219945268a4f06560c942d985b70482283a63dc10710a1308e33086671496083c3328a4d04e610f42b386570a860cc4197879f0f4619cc33a877d0d8e16ac0d183e7003602b440247078e9a1c1a512c6610cce198c2c290af087a19945268a4f18da16dc0c68a0e887b19843328a4d0cce292c331854d12fa10f4857858493d30d041b3443d8cc2199c5258665149a15344be832f065606a43308665149a198c5278667149615344be8585031a283c2db843d0a9628bc0189003181a27a484b8c23144910f6330866714961994526854b145e198c63d85850b0610f41a090ad8cc619845278665149a28ec2da90aa887b19843338a4b0cca29342a6897d031a10f2632c6790d3d10f63308665149a198c5278a0f0b6e319429f8539087a311c51d8425177531ee33386630b0a31ec85650af8cca198c0c685cca15b14fc29c843f0cc219945268667149615344be8663186d31ee33386630b0616143308a4b0cca29342a58a2f0a9a25f41a08c37831a174a5dfcbbf0bd22ee2611cc7b18460a6c61b47058a921c143d4875ca1572eec0078b5ea15314fc198832b0206005c08350a78a720cc4192814893d3303485189e9214b02cc00349e9981a1984197831d009a011c6118b9103fe07b44f450a3864a0c741d682b29573199c3328ab90ad62baa850c0470261427e33386630b05427633186610c3d426e7dd8734a13340040cd50978cc6198430e84c1075919b6360866d06a142460da866b8d9e19ac3b09090a12b02cc849c047000d42462b28548a11f072c4fa45178cc2145c2a3411f85ee047c0bb48ada11e0b0415e88aca11f229416488d2a11b197423984f50a51422e1f79050a1130c742988176a10f061c0a3508585ae420e0c384ef0291420610981e4a0ff1c2c1a8412d890e1102095c12d000a04aa4a1c3eb0a16) (ReplayFast.packedGroup 6 0x1ecc37686d70cc619843338af9059613843328af70cae0cbc192809f01b601e450a85b704de1df405c8631046e159c43b90a9023e001c0908047009a037c0f289de824317f433186610cce2be429c8531064a0c741598a830c120a7414d8aed17c60144265411f86620cac29f82590205036e04d86670cc2199457b854306620cbc4ca8bd916b2005c099803f17d602a40238b2480f3026c04b86710f661b5c33186610cce2be416584e10cae150c29f853906620cac192831d031a277c06f8015203216cc31886350bfa159c4e8881701b60ecc1d88007086e047c0e281c7056602bc0928103071201e401e411f8bfa025c33886ab0cc619843338af9059613840bf85390a620c9418e82b11506182457684c9021202bc0a081d1179d037e33186610cce2be4165854306620cbc054882100b2082c5a081d3165606ac86240db8cc6199c2a18539009616141d8409f812e19c437686630cc2199c57c82cb0cca2bdc06d8a15013e16cc80c409f8136150c19783310cc2199c3318af909c205fc04b86710d562af43328af705961bb406d8a15013e208405480df031a26545dc40df8cc619843338af90596025c33887b309c2195c31a856702fe1aac09f8109157a150c29c832f06560c9418e89df13a2074440b83b100962e8c5d290a3038d027e33386610126016404f89de81b716dc137823a813f063401f90a90089026e04b86710cc619843338af90cca2bdc06d85b30b6e285404d809f0cc2199c2a1832f066202b4410866315f213840bf80970ce21aac06d85b30cca2bdc2db8a1501362af402d881701322b6429f90508137199c330809915b2150c1978331015a2084394866315f2138429f85390656026c083844310ee0cd41a0881700b60f8406f839c81b7199c33080970ce2026456c8543065e0cc405688210f661aac3318af90596138432b853f065618d42b380db020e21dc05c8a1501360dac1a0881700b6037e4e88b0d031a008c4d9409b8cc2199c198832b0a7e041c43b80b9142a150c19780ad10422ab4525809b01bb063402c89de81b719843338543065e0cc405688210cc62be4270817f0a722af402d881707660d0404fcaad0cc2199c2a1832f066202b4410853f0656041c589802510ed026633086670a860cbc19880ad10421ecc39f86ab0cc62be416584e102fe199457b86570a7216d423b86350ace026455e842f00b60cd41d988168133199c330853f06620cac05d8098813719843338543065e0cc405688210a7e0cac58680250133041c43b40978cc619843338af9059605fc3328af70a8614fc198832f0d2e025c50a809910ee11fc13a80fd01f6006c05d80ad15b22084011802513662ab40c689df00b20dac10583350682205c1f09066813314fc198832b02061e7433086650cce2bdc32b854306620cbc04f8ae508e6026c41080ad10be00cc4d9827316b22ee42f981330131026e33086650cce2bdc04f8ae5012e285404d80dd04e6036c4d940dd8cc2199c04b8a15013e2b9437c817f0cc619843338af90596195c3ce809b06261d44854832b0cc219943338af708e6195c19280df000e037412085b30be1037e33086650cce2bdc239866315f213840bf86570a8614c406f89630a020bb42948a0b07c20f7440b8acb00fe0df41ea40df8cce1984298833101c210f416f82e71506282c03d811e81b70cc4195853f020e006c85486610cca199c57b84730ea21a043318af909c205fc32b8039155a0f94294908d01461404576806512c6036c8448121000d027e33086670df2198c57c82cb02fe199457b865701c603944b1843d04d20ba418986610cce025c50a86b502fe199457b85430a7e0cc4197832b020e026c41080a910be01945dc8b590266057204dc6670cc2083410590c11365025e37c86b50d2e198c330866715f20b2c0bf866515ee195c2a18331065e09bc8688877013e1484239847b15ca2ab485f80e301ca258c21e82e90626059403280a91042026c33386610a7e0cac183820d012e26cc0b2803912c6038c822409b8cc2199c3328af7013e11ec556847315ca148434b90d110ee09bc37c86b50cc62be4165817f0cae2cd407180e512c610f4174831302ca083404d89b300722c3204fc6610cce199457b869721a221dc137866315f216dc3ce868102fe195c29f8331065617c42fa80df018a041c854810315b2006c06e800702be217c41090bd013e029285ec6670cc20f841f28817155a0d0485e409f8036199c330832f063a083410582071366277c5058039037a2ab41f2809f00ca07fa42fc033006a26520afc33106561984333866515ee1a5c86888770a7e037c081826f0cc62be42db86570f3a17c437c86b5059605fc2a1832f0266026457280e301ca258c21e82e902ba0c4c032809710bd02663a886b50cc619843338af909c205fc3328af70cae150c198832f0bb210f407089630a0214a40af80650132217e054882081bb1984332866701ba2bda06fc6610cca199c57b866315f216dc117885f1775037606f80dd15ca176421e50d184de05fc23f80b901f5433e0c084e101722af25dfcbbf17751b1e3c086c6a15b060485650cd8cca198c21b85ca8df70c4c07e86fb0d331e8434c50cb8df60c4a593cb2701f22eea864c2b31505431e14e8a82a18b199c330832f063a01940f681ff1415))) (q (q (ReplayFast.packedGroup 6 0x41544108877006a205c02d8b0d01f22cc201ac6610cca199c57b832f063a0c94195802d0196020c82a88770a860cc40568821006a198c57c80990b6a16dc56c8a1520f62ab4525802501ba2c3204cc0990cc2199c197831d064a0cac01680cb0106415459388768133150c01a8539075e0ec42b386610cca199c57b832f063a0c94195802d0196020c82a887704ea11fc19880ad1042198c57c82cb09c205fc32b853f0a6216cc86686350f6619c43a8879d0be21194572845508b22d54590809d0a51020e33086670036026456c81d310ee198c57c84e10596026c3328af708fe09d405b8082813f2fa41ca8b38810705fc041409b805a032c33386610a7e14c4198832b063a04240ba8963021a04845764099806a00b406586630cc2199c57c82cb09c2199457b86570a7e14e4298833106560c742da8477013204240ba8963021a2bb426584c70bfa0fec31887b70ce61d0421680bb023d026633086650cce2bdc3318af9005a032c16584e10a7e0cc4195811f08ee05fc13a80bb010703fc517813e806b026401a86670cc2020c57684bf009e00b404d80cb0cce198429f853106620cac18e8007002a05e4231896315ca033c08f409b8986032c33386610a7e0cc4195831d0c1a040c4b1809b10ed026601a86670cc2020c57684c3005a032c197832b064a0c7482a8877013218344b1809b819a097c21e40998cce198401a81090132026c56c40998cc219943338af7065e0c74192832b005a032c82a887704ea11fc2a18331015a20843318af9059613840bf853f0b6a02ec04c813f0ce21ab434b867301fe1d04012842f155a0cd41b5409b8cc2199c197831d064a0cac01680cb20aa21dc2a18331015a208401a808315da12fc02780070136027c0118c7b1365027e33086670a860cbc19880ad104214fc586805b2116205a04dc6610cce0cbc18e83250656032c82a88770a860cc405688210a7e14c455680251642118c85d8b1c810700d4027802d01961984333853f0a620cc418e809b09ee13ec27a8acb12c62b940bc8083214a118a04dc6630cc2199c57c809b1506182406d409b8926027c01a804f02120c9418e82b1070e057c01680cb0cce198429f83310656040c598809b10ed057e01680cb0cce19842a1853f0a7214c4198832b064a040c43b80b90176285456c824120060ecc21b815f087a03442318ae482bf0cac18e825a81b700d4084836d0cc619843338af9059613843328af70cae0cac19284ab0e9219ec3d890c30c61027e2499022806b00b406586670cc619842988331063a05d44b1803515da043404f861d17e5027e33186610cce2be4192831d0bfa1824864409b8cc219943338af704ea11fc3318af9059613840bf86570a860cc4197813f0d5619c434b875101fe14a400d809d157d00d601680cb0cc2199c29f83310656047c3308667006a036c56c80bb173d00d63308667063a14c401680cb066205d44b1832502a2042c541809f02be2b640e98877017600d42fe82b500a2026a0e9c02d019642fa0afc6610cce00b406583310a7e0cac090c0db023f040c43b409b8136001a06dc6610cce0c74298802d01960cc40ba89630a7e033c572840708c9027e3308667063a14c401680cb066205d44b1810b15060c9415984bd016900d633186610cce2be416584e102fe199457b86570a860cc419785b508ee18c43d987b70f7619c433986770d2e1d443a086b10a5210bc55e8397102e0dec56583dd07b2208455680ad18d600d400d89b310ee09cc07f409b8cc2199c18e8531005a032c198817512c600b40a6809b165604cc5b4409b81960cbc1958325063a005482a86f0812f018c5ad4079802a0482016c02d213e199c330866315f2199457b82cb012e19c43d984e10cae00b42b386350b6a2b642d980790a7e14e451d402d80f2026c04b86710e7e198c330866715f213843328af70a8614fc29c8331065e0cac192802d07660ec419a834115b216d423b842f017621dc081811f0072403461b818e805b01e404d80970ce214fc29c8817013e036c0af802d087e02c40598b9b02662f1a0afc0db012e19c404d8079013e205c29f8539065e0cac192831d166a2d245ad8017071e274421f8b4f03ca02c40aec051000d036e33386610cc62be43328af706560c9486180da805b199c330854306620cbc192805b00c620844ef80a9005a0794090c049000d036e04d8079012e19c404f88170f661aac33186610cce2be416584e102fe199457b86570a8614e42988331065e0c9431886350bfa27440f2812100b60e5441080a901b6012409f8109177e2ecc21b84c9070d04862fe86630cc2199c57c82cb09c205fc192831d0282042415990c71689036e33186610cce2be440b82cb012e19c43d984e10cae18d403c809b0a860cc4197813300b60e5441080a9005a012400380db01bf0f441c240db97d202bc5ea409f902e1ecc33186610cce2be416584e10cca2bdc32b832f064a2b642da84770c6a27440f280db0692027a06dc73f0d5613840bf8abd073210ba04fc6670cc20cbc1958325063a02ec43b90a9023e00d4003882100a2016c5a7838f169101e604b86710f661cfc33186610cce2be416584e10cca2bdc32b85430a722ab423d807915b216d431a8567068e0ecc40b833713a2311c21785d3031a036a03cc0970ce2) (ReplayFast.packedGroup 6 0x2a2232c9e7141a280a22cc2530536066c082cfad036500be017810488af0fa483a444987de13942a340e38312038c0bc44298b9213b432043df8cc60a042e285f88293061c0a44397837642021b0c21d03c90cde1658632846f14ac29783b082b3120c28883eb0a8d03960be83d700da038629490b502c903160bf82c700b2050a04ac27508fe14a485880fa8067198c33090a7120e00cc07086630cc214fc29c832b064a110c56d8095018a039204ac6630cc2038429f80330a72110c56d866515f60cac19280951775039e2a18539065e0c940f283b1010502ae3368198806700cc03280e10cc619843328afb005a150c29f832b064a056456d84770156152c2a68ab313720da401b80390036039c411887903060f9c05182750d0a1e0434d80ff01820392055c6610cc6056456d866515f603840558c6c82b7001c00a836882b3056c0ac803300ca038433186610cca2bec01685430a7e14e42a5854d156626e41b48341006200dc00d80e71582001c41183df0306028c34487030eb61104204840b15d22bcc269908c82b300cc03286630cc2199457d802d0662150c29f8539064a011c0248147120e05fc0ac854b0a9a2acc4dc8369006e006c0738039104621e41f3827508fe028c34287810d3603fc05d80b915b6285c1a0818d0105056661980330cc61984192831d008e01240ac415b81c231b4331866106560c945dc8241186608d450b4159855e2fac60f8299150d04f65c88b8d0bd22e52055c32b064a02562dc80e48067038433186610662150c29f8539065e0cac19280330156208c083814910f2241c04a80b901cb090450b409596622c4c04a8b688067198c330866515f600b400d80330a96153455989b901ce00e401b88791046060413a847f07ce0394052900b0d0e1a2434287590e061e0437f875b0d3603f433186610a620c7419880cb02f2259432b8539064a2cac0a4815902b6241c189813d0a5103963308663005a199457d80330a962acc2a689b9006e208c01c88790a8614fc1b380e700360cc429c832501ca05244838059017227840c68a1681cb00b41f386630cc2199457d887908fe09d40c080e10cae03fc34e87590f06169c8538907046e016c4f08ac1031a0d0450b8adb0b722eea019c03301ce00b433186610cae0cc42a1832f01ca16a41f380a91045039601980e70036198c330866515f61dfc3c287810e061b2c0728879007226e4173c2730345039634d87a31606314433186610cca2bec32b853f0a6209d423f85f301fa116c06580e481cf00b43318661041e08444dc8037104500ce00d80e10cc619843328afb005a195c55983e308f6039c43c8c6d17720b9c1b0871b0eb21e0c2d48fa9042226e4019882285cf038433186610a7e14e419a842b05cd039e33186610cca2bec32b8275156611ec00d83370196060407e869d0eb21e942f9802d07c61a7c381871d06be1d6c19885430a620c745c683970a5210a41e1845712ca2b3c57480e702ee0f54027900c88532e3433186610a8614fc29885050a0213ec0aa8acf15d22bcc5f583d5097e11821cbc02d0cc6198455983e30036199457d847b0196060413a80fd0d3e1c0c38e8361066a195c34e87590f4a17d4070853f0a7210a417343378cc619841988531063a05e44b290bf10f22f6433186610a7e14c406780e485cf110c56d426f8eb21a1a134c3310a860cbc7ec425984220f9c05040e588d22ba2070c3310a720c940a480e10a8614fc1b386610cc603843328afb005a2acc2a58bb900263112070c6610cc6241c0bf85b30cca2bec0168657066214fc1958335219a09bc55983e30a9611ec5dc8c6105ce006c12c8361060a0c34134827304ea1c5438d8717149e26e443c87c10eb21e8401981030d661e9434188230196039407085ef014a2ba44b28133089a0582173c02d0cc619843328afb0a960cc42a1853f065e0cac0838b2310f20094056882284df198433189070a8614fc1b486630cc2199457d826f04e609d44dc803910f109be00d90cd0b66198c330866515f600b432b853f0a620b9c43c847f066e15344dc8037104608441f383970be21184574844915820d0456d80bb176e09bc5d7444982fe137c02d80a50d121a1438187810eb61a6c294845901f90e5e01683e70422198c330866515f611fc0bf879f0f4a1e843ac86830d3a029407f805b01762b041a08ada866f198c330866515f60b9c43c847f003643340bf85b3005a195c29f8531177231842fa80bb0f3e1e9456d87a10eb20d043a9869d158203f41ef84df019611242318ae885cf433433186610cca2bec0168039137215346308c5118de09be33186610a7e14c4228846115d109661f1854b08f61c6211bc02d0cc619842b68059120d074e3ac86b082bf036c48088d50222225206dc0db1282043453e413f805a198c330890712022354304856b18ed04865ac8beb02662ee208fc341076503e607c811f053a0a7c60a411f984e0a6461d40f997c62fcc14d8be48107199c33188170b16274404140dd805a19943308a850a9a262206dc10f0216258204dc29f036d02660878bf281071984197832516b6079404187e500c61fea041c05b00ba22ba01acc0918de094c619402d8cce198429c8331064a00b40a48904805b1984333854306620cbc1958325063a00b40658083015a)) (q (ReplayFast.packedGroup 6 0x25e2b28493010707041bc407f8cce198c7e583750716160c33b40738a7214c4192831d056a132c039807f184e306c5f18605094e199c331832f06560c9418e8c1f17ea309460c80831fee3082041c6650cc615243af87650f561d3438586bb0e4a066c0cb837720420e2c55c8aee80ff14e429884cb064a0c7415a807f18be2fa4302829f1f7901fe2b280f91f7901ce29c853109960c9418e82b503ce01cc6138c1b17c6181425386670cc216841da8fcb1fe101f6331866114c629a43008a6680e7079c33386610b420ed42da85390a62132c192831d056a198c03e85830b0a0e2c0e5807f209201cc62f407f8cce198c2da81e70cc2168403e858307160ed40d785490eca1d34392837518be0a7c5f4407d8a720c9419881470a62132c18e82b50cce198c2a1832f03ca0ec403e807f035a020c04b860101322a04530856f18b5025e33388cd14ee29742b780968133198c34a860114c1020e5b281d118ed01fe2a18539076214c4265866300fe27244e589c70d2a180462f407f8a8614e41d883250662051c29884cb00fe027c22c829f18bd01fe34e89cf0132229a03ec5430a720ec41928331028e14c4265831d056a19840738817027e01dc06d809e80e718147eb406380e6019403183910cce198c33083310a8614e41978325063a16d42d5859d009e0df41c080a9028e160c30e81e5056a020c03e807f03da06f44f788b113e225f43fe41bd80e6018c03285b50cc616ac02783810cc2187407c407f96820744605407d86620194844807d03da26f44df8913137627040888bec80fb198c60881bd17c101d60f689f480e7018c1c886670cc6198419885390a620c9418e807300ea19b4023804b00fa051c5a78be918020eb415a84cb18be19cc0af829f0b0a316c0e8807e8ce719b4025853900c60c940e5804700e601d45f483910a620c7415a84cb18be181414f8fd68cdb01cc03a80630722199c33186610662150c29c832f064a0c745c0804f06fa0e040548b2b028e2db42c1861d03ca2e3c5cb82b5010607440dec29f00ff19ec30089ca80eb0ed4031836d0b6a011c03a807d00fe018c1c885650cce198c33081bd0b0a19cc1d6861f0c3a2d04605828909260e540e8866c8ce70db429c83250662051c07385430762199c3318531063a0ad426586730d0a1a1c34a8807118e297c4be8a608d2b0db404f84a70ced1a1e33386630d0d1a16339854306da14e41d88663035a11644fe86030d2919ce1b685390a62132c3318673013e19dc253867a8ce70db429c85310996150c1d8869d0d2911661b6809f053e19da0dec063072215943338663065e0c940f2858300f70e2c518407380c60e44333866300e601ec023804b169e11642c28c5b03a206f222cc04b008e072c0dec0630722199c33085390a620c9418e85a1180231740f383ad056a132c62f860508b230b203dc0630b5501ce0de8673008e199c331858500c60e442b286610b42079c039807b0d0a0eb430f861d1682302c1448493072a40cc0dc468586da14e41928331028e039c2a183b10cc614c418e82b509961a1434a869d0d3e18043078a608d3f199c3318ab711ca2aec4be88148d3b271c30789ce8d2b0db429c85310996150c1d88b6517e631dc7da81d1138e044448b468586da14e429884cb064a0cc40a386670cc619dc342809f053e129c343ca77119a29ec4be8808813f027c5f646858aca424233dc9c90c06277233bcb65072a31da339c36d00c616d2336d033036d07062b28fca837b072c03183910aca199c33085a103ce4242031c5430a62012402883d500c61984331861f0cce07042d04063866201240269089065e150c05480510cce198c33085390a62132c1ea85a103ce06f40e08585076219b433b806318be300462d855b0a921d7c3d586bb1631018e29c83250662051c33986850d0e129c3fc881500c61f8a33bc049009a014433386610a8614c41ea85a1037a198c2c2866d0a720ec40e081e709960cc4844867b033a19dc62f8c0118b61a262ad89848cef14e41928331028e19dc339cb5b16722d943398b4c8cef1a1434384a70cee274c475806315691a1e62b8c77077e0e5455a88e3021a2532342cbf317ce2fb41df8395102e2ad43078a5a8cf7012402886670cc2150c29883d50b4206f40c74677877e01a46298395129d19ce2538c488cdb150c29c83b10a62132c333866316562e045b68b97171e129c1ca866c8bdf01a4035891e8723199c33185ef1842160c1c883a518360e2c197832b064a0c742da8bf5008e2f8c1d68c270ce3129c2b08fce8bdf2d0c33386630a8614e4298832f06560c9418e856703ca2fd42f78c1b076216d41ca804717c60eb461384cb094e19b655d8ab70ada273a2f7c32f063a0cac1928bf518320e44025804f0b560eb41da837d184e0d142ad83550ba715247e0834e8b6b150c29883d50b550e4660b86670cc6150c29c832f064a2d0c2da8c1b075e0e442c18c2103ca307c60b86670cc6150c29f8c1906ce0d6454789cd0ada2a322dac04b0b560c9402785431686307c60b86670cc6198429f831d06fa0e042c1861d1842309c15a839918320d9c1ac8a8b151e182452845ab8cce1984197831d03fe16822d4c6590d2a1f043df864a8b1705fc05d827101fd1486012820b00b2402a23bc65f041e153c2d54473843a) (ReplayFast.packedGroup 6 0x2a8c2a6898c81332fe414486650cc61032016c6650cc200b4578854d135900ce04c80330cc610f404c8603148d039e019809901ce094c5f884a718b9039e80e8c2e80e701cc33186610236187c15683ad01ce2dd2206c22b045e173460682351745039e33086630c3e0ab41d6840d063a0cac12e806318122014073869d1f8e1aaa206c6610cc6187c15683ad0c3a303c18e832b04ba2ffc33386650cc6198429c8531181207ec2d083d1098e02c4206840b0d562f342e5845b181a17a452046f989261012376c99d0a9e2a62343c6650d0e1aec33446df8e42066a1c8c6630cc20e440198a750c0229ca36bc4a320551b2e09988be8d83182c2a443918cc619841c88a6e8d3f3ee43d64695894a1aca33dc6670cca2a9c5758551135119a633386650cf5183614e8bea8bb3153452c41638032183209ecc7d181e30e45f8829d1851046e18e832b04ba04f403981ab00c6199c330853f0a620c940fd85a103920ed414482b3021217640578125023602cc23486ab087a058c2ffc5ff0dda31522ffc6cb0dad058e4f28a3f125228f4177820902fa13ec0b181ef0d6e1d6436f45d9863a0cac12e8063100a039c2ec86ab0d3a30246378c3317b23f9c37187ab18a2116c334413d972e2de45bf8b750cc614fc298832b063a09745ca8253087a1be409e84611712114452186030bfe3f7209ec6670cc2150c298813d07aa2e042d0856103ce426209ecb8d0d2a02bc5bf80630a8614fc33584bf088a0e1c20a813d033206744f4869c827b1b0437a87990d7e1d343888b8d172a0d442f183590d3e04f237ccb9716f201cc0318325063a0acc5b681c9053a079c61446ed989e11545e946cb88a2116c5eb466f8cce1b2a039c0730dda1984331861d0926187c14480630a7e14c41958325063a09741578123024a1304073880508c21bc434e866f0d571aac5e68a1304aa2fe2378cc3318a231bc01a901118c119b6336837c8ddb198433180730c3a2dd41d684c30b6904fe33686670cca04fc301897f14fe154452b413f8cce1994331813e8daf319c2298bda8d9f40bc1a946cb93462764550466d8cca198401689950cda153c55846178c2e40e420246bb8a9a153c4fd46878cc619844b8896f0c0225a233dca0712d615444fc466b897e105a306c0af02ce03d215ac0af1f8d027e18e832b04ba199c331866113e627c44f789e30c0227b41bd858313d615ac04f407380e619ac5bb867b07a2018c1c48325063a0ad4612832f06562fd460f8bf704ba03e4129860c8cd701cc33586868d6b1144359c76308091ac63d5907e8d3b199c332869d149228ac2a68a2c8cdf006407a466b80c60f441c48493064a0c7415886b1097e1acc335866f179a30446078bff17f2095435a466f89261acc18e832b04ba1aac306866f18ae0a6c615466f89261acc33386610b42079c33786b58a7e14c4230831d06560974331843d0c1a0a6c3018c39185e1144521466f98fa30ec634825308a219bc0cd46b398e231bc62880351866318414d90108d630c74195825d064a0ac433386610b42079c29c8531099203e4350860d0d6230442b18fbc8c1b018c3338665065e0cac50f8a210a9a152c4b98a19100a06a4018860d006e0222358c0630d56006481846ab9426094c12b8bd08d43302401a8c2918651a1e5c6868716fd1a7e8668b7a8d3b199c332897912f6152c4ba469596fe2e5433386650a7e14c45b5846904ae116c5208a3f0a9a152c055468796ea2e545cb86670cca0cac192831d05622de412e82530536287c510843d0a9a152c2ea80aa80ff40040cc407380e601fc33d8b768bb300642ec4685947e25dc2a68a408cf73094197831d06560c945fa8c2705622fdc12e82530cf619ae00c866a8cf710f460c8c250cc614fc2988bcf08d2116c50d86778c06290a03fc07f00e519ce4cc899b0a96262a336c6650cc226544db466b815e1766031800688cb199433084650bb2175c2ea89e48bb319843328465087a176450244598032059c048437d86560c7412e80350879051e1da8378812f287c510854d12e5020e350819a80ff14e42988325063a16d403f81e7028e317c6008563012e131404141c18a96269204bc0b3012e26120a3c07f03ce16d42b281c106fa051c33581b8828f198c330853f0a620a6c0198147185630e4617846108a20e4656e860315bd0df62da807f03ce07042b285390a62124c2628fbd028f02cc0738063100a1594333866305362fe461985490ebe1d943b087ab0e9a1e4c35d87250d9e066c1bb81b50716051c2c1809e8383304463e8c3b0aca094c84c41bd8ece152203fc5b50cce1984192831d0b420ed403f8c5f189a06f4041c08305623174600832b063a30b412e8253013106f662f8c5d0ac6300429c8531092613140598083012e15243af87610f561e4c38586bb0f5a0d4c0cc80db8bb6185a04bcc5900c606847e28b1e81070a6c616407f8cce19842d083b5064a0c742b2807f012e020c15880da82b711141a941478cce199433185710ade04fe57a89b10aa22aaa073c0630a8614fc0ad40db81ce0cac18e825d0132036c04f40e78cce198c2c185850716072c82440db8aca199c33185490eca1d843a687930e4a1b3c1ba81b70ae215bc540409f981631d41298c348133198c21e8a1d0c02288a041c565010600ce30786090065)))) (q (q (ReplayFast.packedGroup 6 0x2c405986ab055e187c07c8096832b19943318aaf0c022aa204ccc2703da304203ec02d00e6018c192831d013216740ca8bff18122fe4134807d077e30042d5860518220acc5f0813f053a25fc2a785d884d30654607826918110656039831d013216740f3802d00c6195c1959097032a31bc62a8c7d04ba30e42ff866d00fa0df434e83bf0376092c62e813f207e18143df8bf10f820a743bd897f1f5217622ffc02d212e31541d6807300c60d543a486ab027a1b7c302840d877e31721d6c02d016202cc355813c86fb00b484b8c7d0cce198c2c290170d1231d20cac02d212e01cc18e80990b3a079c0318665065609740ca8c5118e230cc1be8035075a0efc62c86050c1a1a821d6c3ad010506560398065063a0264195825d005a425c2ce80630cca198c198832504d219b403e869d0bae094c61d8c2b077e30b430282b3211204fc30381950a9e10344c3426980e6019418e8099065609742ce80630cca0cc429f85310bfe1d2400384690d5605e413482eb087a175451b864d925a01a440145ff8a7e01cc032854306d20cac0168331000602c408186070075125e2f485e2832b252c034881280fb199c03e81950aa2153454a41958cce1994563854f152d026604c8c0f032a026403181c9005a428c059807300ca199c33085430a7e14c42d08c6f07aa046c22b874908d1065604c8c0f0132018c0e4802d214602cc039909700ca199c33085430a7e14c4195831d0b4231bc62a8c7d04ba0ed41ea8457097e111423483530e921c2c336869d0f5606543af86c1092d056e2ad88e6813317fc5ff815b0cce198460485a102360ed41aa8099069d17fe0ad8063039200b429f853106560c7412e90a308ca02cc22285ff08d1181625f83888bff199c33087490b42046c1da8c51006a020a1d6c5d5146d056e03181c9005a01cc03286670cc2150c2988325063a16841da83d5075a2ffc2d582b3013202cc0ad866a8133018c0e4870b0f561b8c04c45ab805a198c33084bd0c39115e0168325063a105c33584bd05650eb618e832b04ba0a24016853f0a62425c85180b3097e19ac22284690e9219b41c88c5118660d4c38587ab0dc63f9a1c8c6670cca198c34e819504a6175c4da89af0e32180461d435b86a6178c387834b8ef21e52147c7790f5d07061988531063a05dc057817882371994390407d8cce1994339402d863a0cac12e853f0a62118403980650cc61984197802d03fe16d42d581610c3e046c03e8669038207b4232809f053630e20e0c1c11849046e3308663005a01cc03285b502c2187c197831d03fe0cac12e853f0a6211843888715051e046c0d4834b015e1c721a5c31d0656097403286670cca0cc429886ab02f228fc520866f0a9600dc514411b863a0cac12e811b05d61aac057874885d7199c3328684851f199433085390a6203e42648a7514e2286c1c885d718f905863318661064a0c7415882af09861872016c31d0656097403186630cc2195c1ad85ff0cee115c33481610392187c2ce807d005a02bc3a4871d0cda1a7409f85db09fe0bac5828c551872193412287bf0f821bdc1d6834b0bb20a3c3018313041e264a2ecc6650bb225fa1d6c13f0cca198c376860313021534532402d8cc2198c30f807d00e619a422b831d0656097403185390a6213241c480330c0a00b4073c19d130901f662b83ad18f900b6073802d0bb6315461c8bf118ba0a741df807c82c319dc3348a4d02c119a638b8c0e82c319dc22b85ff01960d6c18e832b04ba199c3318657064a0acc08480af0e921c74336869d0bb613fc1758b05181e31f432687c90eb21adc0b086690376161480b8689152119a633286690d0e1aec09189088cef17fc29f853108c214e439f909d0cee30246088391099202bc3a4871d023519de29f853108c20c74195825d06b617fc39f909d0cc619ec05787490e3a19b408d86f118e200d433b467b863a0cac12e807300ca0cc429c8531099242241c8867b184630ea39fc6630cc21cfc30e82ad0926428c60184050e721d3437480988e7f0a24192831d056602bc3a486f10e3b018c197832b201a06a2388c6670cc211942d08c55181e31bc1da871c8bff0d6c18e832b04ba14fc298846100e6019419886ab02f217fc33dc07300ca0cc42a1832f13ca24a42ce8a3300d202a4400435b863a0cac12e80630cce198419281e70b4207140e483b50e7e032c38882b30efe02bc3a487670cda115c34e835b0bb6303a22bcc5118de1144630435b89fe0bbc084807300ca195c298869d032a176c5828c5518ce193463e87bf0f921f043ac874f0d6e05841ad849708ae048c58a890c892f199433d435b8cca198c3008497132626d41ad908c8e23198c330861d055a124c8518bff0e22303a3bfc289064a0c7415980af0e921bc43b3c32f065606a40c680171fd91bc618e832b04ba14fc29884610cc619b408d8c71006a1bc43008a428e93018c2a1853f201d1cfe2ff807300ca14c4198831d02f21aac195825d0a7e11842a1832f015219ba392cfb320591c8633486bb12da152c4b3471d8cce19945008a0306a61534544467b8cf61c664d5854b131d1c5e5ff84511805070660e84511831046e33281c102351c5660f81ed18111c468158c028cdf20040338928881b180c4da43ad88a231a20e0c6650cde27640e0411b8cde) (q (ReplayFast.packedGroup 6 0xa2414582930132101424a849d09260ee41df83b716e62dbc34e43b9880a125424e849317fa2fec6f783b90d3b188c312813d0c4e191c12486938ae617742d285eb027d1a2e202836f06a61a2a344c4510d123c7a348c5e9084e16fa344cfe51fb63edc7dd86890d1b08ac0db822f0396064a344c28908a23edc2a18529200e3f44344468b872a354a344c6850926188c3138d530d0f07441ca85788d0b0ddc201838b071e10641a48f2e8cff17a42dd856b0aa516e62dc8f248ce7401c20045b98ce616e477985e18ec619aa2dccf5b0bc21d8c3398401080a12746038c050bfa1a3c7db8fe51fba1e447dd8fdb049e09240db822b039a073c2dc80e30bba1f2c32545e18ec6178215ac047056919ee1a6867786ea0d541c583448bc319cc202849308020a2479f868f1fca3efc3c88fdb0bc2095476380990cd237c2339c4511e7d02fe06380bf04521a3406b466f872a0dd22f0c289045216e42f086470c4916e611784190bce16e42e78f5c8cdb190c39341478926051a335c4a3080919a61df83528ccf169c4e284728ccb140c2d4452187ca148204ac1810129198e16186ee8cc3197485c4605809e18122c5c4790b150cde32d83368caf19743be465584f2096a2fac65d0be917ce32e85f2828305fc0a0414382fe050a324c6590c91192e32c864a8be319742f8462f8cb618ba052c183014902860c180a081ff060407f40fb830203ea07ec18101f918c632d86308c6b196c31a462d8cb618b2319c65b0c65169e32f85a68c9b1d643a346458eb21c6a321c6f50dd5190637a86a88c1b1bd434946078e9a1a9a2ffc74d0d2117ee3c0872e8bf31e0439545f78f021b622edc7a10e8117663da874a8bab1ed439445b58ef21e2a2d5c7790d4915263bc868a8a871e4c3ba453f8f561daa29cc7a90f0d14c63d487688a531d942a444778eb614a2239c7550a5111963a9852888b31d4429444578e9e14a2189c6ff062510f637e83128147060c051416582fa05921f1c3e308ed10a63318428881b199482c440b831611ca1cbc2cf072d09660c1825887ab197c51243ad890e422a1c8c663182502b60c580ac814f062c05340a9831602a20bcc18502f105d60c2817486fb15941bb41078312041a081c18902050cc63318644865f19942fd432b8cca17e2192c6650bed05ce0c2817282ef06140bb431d8cc21952175c6630c8509a6331864083830b6c83641bb80a20e220cac7a10d89058611680dd036d05163138622827f0c4c2948ffb0e0104f62f284050c8e048624986248237191c249849d0c4a192c14487bf036e1f040e780f98dee0c4a071c3130e061c0206ed04d0dcd036e0b38088813f06b40cd4099815e059c85040978a923f743b287610e9a1e4c39c87ad01b61012041c5610ac6156c7be407d808e1162039c38f1fc101963e086dc80c7114c7e140438092024201acfbf0dc500ce0a58070805f1d3433f402d88b60d4a015c02b010600cc192831d056200b403980650a7e14c404b85b508d200bc07c80b30cd500ce01a802d01621c72017c31d06560974332853f0a621aac234843d14361754510402b806a00b403980630cca14fc298832f06560c740d4825d0132010c01780330166181438e80070d5611a4015843d0c9a01f42ea840d18a901f64948069100100ce04c8043005e199c33085a103ce0cbc01a832b03520c7412e802d00e6018c33286630a7e14c4019871d000e1aac234802b082e027c2d58457038e06342e6807d0279027e01680730a7214c406e9097099500ce04c8043005e199c33085a103ce0c74195825d005a01cc03280630cca198c29f853101621aac2348033071216ac20585cb0c0e0eb403ec6650c9a10f419283310a72051403e85d5024222fa019c5310a7e00b405884690d560264021802f0cce19842d0831d0656097403980630a72037484b90a30996071c019809f18f903765ff83bf1801027e21e803500e6019433286630cc20cc42a185390a620cbc0dd818d0c3e02a42e684cb00fa00cc6384043806a01cc03283310a620c740bc81c10e3900be1978035065606a418e825d00c6199c33283310a7e14c4021871d000e1aac234802f006228dc51a8927109228cc51380cf0a962f62021c31d0656097401683310a7e14c405886ab08d2040c49388491466033c0218bda813300d4016807300ca018c2a1853f0a620c9418e83d50b3a16ac0e482b3016619ac38e846880fb0c941988539028a199403e864d0bd217545df8bef0d962d7a03ec5d70bb6255c034881a808719943308043159a10f2021c5d50bb628da01ac07d008600d2041c02d0cc61984192831d0c3e187426082ae806b0cbc18e807300ca07fc33386610656168404b8c090e2a314401a825d076a020c2228464808701f40218097865e0c74039806503fe199c33085a10b6a30946078c3902c216ac0f68c7d0536027a021c097063a0cac12e832f00fa01cc03281ff005a018c29f85310b6a05842d580dd01f219ac25f846902621d2407480e30c0e19b408d869d0722010c04c85d717fe2c5c1ae819481bb01f403980650b6a16ac0b08097063a0cac12e832f03fe199406e82690e92046c34e897f0132175c09f854f14b109a606e831d06560974332853f0a621aac2348a210baa0baa04bc31d0656097403e802d0cce19943318661064a) (ReplayFast.packedGroup 6 0xe3427a844b03d50ede2948707205e3edc80f8e0b1c0a2e1c5c1838f0dee0d6419f874f06fa0ef41db84d103d740d425441cd9f6e3eec80f85430dd6366a09ec13d013e3edc7dd901f0a861bac7db8fe51fb63eec0e68fe51fb6350c3a88d7c839b3bc41dc8f22827b027c09e4147877e0dd209ecfb70a521a3c7dd901f0a8640bc7d586eb1b3604f422d835106aa0d141c5837d0926355c12b8199033a1b2c0e5818e827b14a48178fb7203e079c6ab81ed0cee0ed467c807d1a59027e34e856701ca07b40f38fb70a523eec80f8543205e401c375813d013e051c3358d3f06a235141ac8d3c828f3edc80f8451088e113469f84a306ee0de41c9838f071a30f461f83c4813f3edc7dd901f0a861bac29485ff205e011c0a381cd06a20d4c04f83b5012201f40a587031db20d6476a41cd9f6e3eec80f85430dd6051c02381cd0dee0ed4048807d029614a42ff809f0e063b5a0e6c09f1f05051e0848fb7203e114422a81470dee0ed403e8d28828f115422881470e9a3e0a09ec68f0f223eac2949007205e1a742b380e503da1dac3b2835106a60ef40e683591bfa027e129809f027907362fe8e070d8207340f5476b83da11443b2ce030026375a34ec5670d3a03922dcc25704a63b6224ec49d0cd60e2c39983451f7e16e2360c2531c011a760f681e70ace3edc294868f1f76407c2a1902f0bfe401c36087910dd60b4c3b2876b0eea1a741aa85b10ece168432385e504a63c023bac4511a7d1dae02382b50122052c3818d290d8b114436283508e07115438147659f6e3eec80f85430dd614a4803902f0ed60d1c20c87648ed70d543b38cf48ed3095c2f2476788a20d423b2c40108a233d2169c3b50b320dd41bc838b09260d24312861d05120b4c27681b70662072c2e481928ec34194325475f84fa06a22d8c5b10446087c0c7475b847a06423acc4190926100a3aac6c10ea71b4c37483b88e3b32fc14c8cc28e031c7477946e78c4a187416983308bc30b64198427b84f60caa23dc38b0dcd09ce1df867681bb06dc06e822a83d7066c0cc81eb0bca178c23d864b04e61c02132c40f088a1782130c265062e098233bc677069d1d4614c8fe68aa3105c20a84450832178c2a8833e8e9f0d5c22583508e9b0a247fc474b84aa3f723a4c437068d1d1e0d081988e8310cc1a4473f877e31241a987398926111420b472f882a103c0588513068e120c234472b8e56187a25ac4af096a151a395c6270b42168c2ba4729886e1742390c7730eb91c7614c8f248e3710dc1a447199aba07b467e46cf877e1b3a38bc22f04511c561bc904308051c4621384008aef128c2bb470b805e1b4a381c25701b1027e129809e827b1a3c2948fb70f22401c7dd813d0512412a04fc68f1fba3eac04f46738ce61e5a380c5f520e21f122fdc1ed0335051e7828e031db602640a3807c878b0f142fd84728dff239c2dc834708321aaa090c37d0512048237ec8e706a11bde1c78a308deb124c36546f186aa1bbe20c83468ddb178c2a8c55103311bae0e883950d961b9e24983768dbf07b40da46dd86b20d4236cc35d06a11b2e0db857905120512362c3550d3b1a741a346c1a00e3f44251837d0d77100c1c58419069115be0e59017071615bc1a283550aad19fe1c58349068a10641aa867e8d6f17a42df46ab8ce614a2354c34506920d5420c86a786a21a9681384008d43095408d469d88321002349cfb71fca3eec7ed83b88ccb0a9433246898c4a188c328863906651a1611480c1080119ee11a82288ccb0aac19945ed801234522f0c3470b730d541a845a5883208bc2e7457786f2410c335449d894619ac821837c85170b74198411b884e08d463140e58b72039408d828b0bc23bd21dcc2990d190a2e1458f2686df17a4149c68f0f22178a145c76308020a2c7e5837d09260dd41da85fd0d1e3edc7f28fbf20be1e447dd8fdb1e820efc6f9869d1d92095411682290bca178c06b8351052617ac2f680c10042199407f428b87161a3c2948fbf200e1004202841906de3d041a6835506b20d0c79a411b88a23d02072c5b9051603942949007023619ac77441cf859e07920e6c4230801046e29490071fa2114477684a30d0903961458529200e0394335840102363bdc2138e26823714a4803828b01ca19ac34787910802101424e84951dda10645ef8bdd1fca3f6c7db85431f763f447df83b906ea0edc0e6811b0bce17ac2f685cb0b9e11dc313822f0af208a40e7824f01c5046e2fe85e30bba093c124811a839b16940e6857687730e3c1b7867b1dd503967db8fbb0a523f443038451088e11542268eed17fa128c14c837706f2045c0dc839305da0392145c3b90d120a2c78f8529200e1a3c7df840108320d4419d8355068e3c72145c5291fa21a3c7df9007080a100420c87911fca3f6c3508375092a127435283b71fca3f6c7db8fbb0d1a14a4803840509263edc2a1868f0f220a241458293027a188c31282550492189c3238bcb17921a4a352cec104aa08b4144813c8d430e2c1c7836f06923cbc0168ebe8d17189c2d1857287731a247db8fbb0a523f441dc8f1f0d160df41ba8493076a0efc6f6869d80fa02640f3828903711a2e29490070d1e3efc34543b98d123f947ed8fb71f7614a4803868f1f7e1a2c34685291fa20dd4803840509263edc2a1868f0f22))) (q (q (ReplayFast.packedGroup 6 0xe941c2474f85ba160417540f3834215643a7819881df03bc00180f28f7f12f41c380050829084e27284eb082900ae01582128d1300ac34444b5805612d2332c02b0cc91126015844882b300ac0ac47b58056250a2a3c02b0a8d0cce015833285730a6c14f8e2a856f0adc18a82b8869b11441a647b3829a095449447af892606ea3c5c41920091e1e3c3895e8e03043446941b38e0206ca3bbc78b0eed1eb6803878c8f57109c80247a98a0e0bc409f47a39116033441647a19102033c413479fa0c6192a3cec8e5129e042c52e409f8aba027a3cbc87b1232043c48a4795880e131a19fc38f067d15c681b8fbb036e15c430a41b9853e06e23c9c2c1027d02ae22d825701551e2e36a81b681b7011c06d478794f6042c47f469f8c521a7c30a470b8e1601c23c0c60112811dfe02881c68efb01440e4477b8aba28c23bcc3bf0ba51dd622886aa8ed706740c8429384aa0a4a3b4c2f10c951c8600a90948af31c842bc47658a721d72382c29b03710cfe382833e8e9f1c7c3b8444d833a1132366c6cd0b4d1d361ac85d28e7f17a42ee46d1851e1b42397c52708b11cae14d8fdc8e531284202471989421aca2efc5df06963f9238bcfe304511c1e02682ad03911bd612081908dd71a3c29f85588d9b27143e34465830611cc23286750d32028c18680fe8443000405480a704420102365c04b000d1b0616d81e485070bfc0bb410780720a0c083468b898202cc20a46778122022430cc217015917960098d0a8b73149c7d8457388aa1002073c1ed01cd15560e88fd685a70bdc15741ad9f6e3eec0db81cb1fca3f6c59440e5888a1064209409f835a027c1698fb71f7606d40dc80e70512072c7db901f1f76150c375875d0a721a3c3c885290e0e0394015818f0326354413e838f001a0ddc24986250c461554323859b0c4e15cc2f28005016602c438e86cd0c3206942dc8b710d11186677b82991e5115562f485548bcb105c20a8445083217742a5833e8aab189431186470c4e17742dd84450832103a169c1ad01ce0b4a2a8c4c10166105a0d6c09f0aaa1a2c0f68fb7203e3eec2a186eb1fca3f6c34787911f5614a438381e703561bd41c786f706ee0ed424986190d96072c0d6818f032609f432886470aa219dc11f82af0d8210542078005016211147f386cd0bca095c6f247018396405a37ac0e51f6e407c7dd85430dd61c047f28fdb1aee1d4469e46cd8c9e19442cc86f48aa302cc84a855104a633c2345cfb7203e3eec2a186eb0a5240bc0f380e503561b346a8838f0dee0ddc1da84930c321b2c32881cb031e064c13e867701661a2c39f8d528e034254679432786420c9c12046cd9f6e407c7dd85430dd63f947ed81e7035616e46a8838f0dee0ddc1da84930d9618640e581ad0c9e19440c9822f047e1a2c15786c1082a0014058822b02ea02446f6468ba12a33ba2dccd510dee0efc6a9455583ce027c16981ed1f6e3eec80f85430dd61a3c3c880e50356363c2aa838f0dee0ddc1da84930d96072c0c7819304fa186432885b90cef19dc31182cd055d19de16c82408b7308fc2dc46198b421a2c30e45b98c8e194415786c1082a103c05884450b7217922aad09519f50b4e7db8fbb203e150c3758d588243095411640e581ca0b4c07340e585a603947db868f0aaa3eec80f853f0b3606d40dc856f0241039616985670c323edc2aa8fbb0b3606d40dc81cb051203940c946199e7e1c5c33b822f0d9a18640dc46cd9e4a1b3436986d11f7e3f447ed8273045637c484a87008e2f10dc1a381910b9e0a14206461985121c04260862485a7079c2b38fb70d1e3eec80f85431f5614fc37582d30aaa18640e5818f0326067427a827d0b4219dc38b856f06fa124c39784330bc2188c33fc2cd048118660f385550ace3edc80f8fbb05a6150c375868f1f5606ac0db82890e5618640ce87170cfe066412987190cee360a38cc193043607946c186390e511c5e0cc82531afd18663238fb71f7607b480f85430dd63f947ed868f0f22079c2b381ab031e064416a86770c3219fc38c83610116011c6a387511b051bd60ba80908c33367430c8d2f19f60ad46a287511afd186622d87688aab159c7db901f1f760b4c2a186eb0eba14e4347853f0c32072c0c78193033a13d411785a10cee35646ae85e90d3a15b42aa46198ace3edc80f8fbb05a6150c37581b705121cac6ac867f1aba10dc33b85d10c321cba33fc75d0a721a3c29f8fb70a863eec33f86f51fc119de21b823d068e1cbc20686190b95084e16a82130665027e33b809e8e07004c72340e58c4a187c27385e0813f039404f81d11aad1bfe5aa8b530665027e04f90908d83172431146bd84a608a234ec5e90b7903960728677813e039a27ac5b104460d14254c3f120f1039e073908f031d03962b380e48207122c081444d845e0642225c2530ea20a6437181611f56072c80b8198888f3f947ed868f1f560f1612981eb833206740f543bd9f6e14a480f902f04e50ede1a586bc8727114437f41eb8e2e06420e6ceeb027b004c713409f813e04f47db8fe51f76407c2a18fdb0dd607346ab81eb071b004c68941eb9e0e1d447c241cd8212079c2fe8fb70a523eec80f8543205e1bac0e68d5703da0edc6d981eb076a01f41c6835106b236321c6c45b1a5907ae37b837506f20d4c6218c410726) (ReplayFast.packedGroup 6 0x3e442989b914f211fc13a8165030e23340c58809030a24e40bd821107ce06540a882c3058e04d409c8a111392402c011818d130506560c48853031620240c2893902a6053c17682e90e8627b450e81578036008c13c898282a305441f38211027e0c4c09b813b04de42dc12c814d01f505461088150812b084423f8275059602540a8c15702aa0544189826f216e26d204ac2cb09c20f9c108847f04ea04fc23b8153029e265c12c81330129059607c8185030e197c32c8a770b1a057a08fd0b704de11f43ca40f9830a20ec07c810b023e11fc2b6411f830a03e4085818b0fde0afc41d89a9030e047c4888023041a09c40b2815f0f4e256c1f389b912ba153436380a50d06065417346c784e20834011813301fe1a6c36382e68f4f062c0c287ef02f6164c2ca8951011a247c1ee85ef05c22bfc4cd4165907609c40c5818502161fbc1068023057e05ec32c82e502ca038c18981330f9609bc05285230c95047e0c280f9021620ec08f82750adb26e44ae411f81f2042c0c2811f05be24ac2b5c32903df0c6c12e411f81f2042c0c581850fde047c10881ee823f03e4085856b030a0afc4d4854102f6038c3de811f124215b44ae87e50b6617144d7863112bd15b607c810b030a047c490883b03161fbc0bd856b057e432c34c89a512b6038c3de83230a7615b419885c90f4e255208fc17b01f2042c2b582bf21961a6441d80b9023e03fa3d3c0bb003a03fa2b6c0f9057e042c4d48185030e26bc4af83370c6216dc2b68921031a1e5a3cac02507ca17d607f8133014915ae0c2865f03df26944ad411f81f20614085883b031600743f740f99076062c0c2817b030e0c8c29d888d0fc60b8c08f88ff066216cc07c85c50b8622ec47882bb04da030458089a511f6084482d4165804608343ca80fe81f314ec1918187023e23fc1988185111a0b8c41d8545065a23f483c88fb0ad603e415e82bb051a22ac45d818d1142153461840f9830e062c3f183e7042211fc13a865d0b660614446817b01c603e418987a70f0a42bc032826f0bea255c2a5854d11ba169c4dd816503de019c03488b50b3e23aa0f7c18703de166c45a49bb830e062c3f18185111a15042a28155014606d600d836882cb157c0de855f030e062c3f18211030a223438f86d502ca22d40da859f03a223ac034825882cb05940338fc903e115ae0c3811f11fe14ec191862505d5047e0c28187111a0b8c41d82c1137223f413a865b030e062c3f1817b0a8a0cb483c88fb04220f9c071831304de42dc81d87bd1352047c31785e918e5047e0c3832d0a8a41e447d854b11ba062c3f183e708fe09d432d8185111a05ec2b5879d023e11dc0aa815104b2003c07d411f830e151429d84d9023e23c24dcc54106520cba4d4c533063617f418e89a8936f062c0c287e9042224ea468c185030e24f408688d08e0306140c387009067062c0c287e907ce0f7449d8593126920a60c28187031220a40868832936b096409980fa936723f4085895c935f042c270895e907706140c381891076042c41749a98a760c8c2fe82eb031606140c38545065a057c4ca893f101226a410889ac9353061c466853b064617f41758a7b09c20b2c0c289390a0e0bc432c8545065a26ac4d489ada0f229da4d4c17b0312214c0c588090a820ca41f3813f08fe26a24d5c18910a61504194827513530cbc53c49a58a8a0cb483c499b814619d421e4995830a061c30786030f0d24fe0c281870c021c06380893e8e231144388498f802a424a37ec3590df9262614085c7065502b610e80ac930f10e421d854693030e941c343ed88160fb41fc85a092ff0e1c1f4838892fb18dc311497b89ca0ec24bcc51b063925d6272834707de241a4b9c1f703e60cca1c0c37b070224023fec1fb0391084e1f48213082e1ff420a497188620d1a4b7c425080525b63e0850b070d25ae144822a92d311547ff411b88a6094408d45798c5215e24b3c37d0aca3f4a3cac699219513a60d3833303ba414c0e3408f89c614243ca408d811a00040474099808e059c04c80af024e13a40a44965807601041fb840a92c71fb406687d48e8709d423f80fd08d71d0c051446788d614b42334483890611820b2c06705da059213cc279042a06a24abc2750be1253628d81789297005c07a4943894a100a4a0c1e303c20cca214c2d9085124b62298400925308740c749198606146c0bb491785d6174248ac50d0c360c72489c30105f21df2486c48d09120d1a44ac05104fa064c0c781c7059a2252484c0511202208a483c5090a8e120c2408346920b056428883470902151a480c349070e0d14243850b09c60fac2a348178a12205a471c1df0b11235628a8282915f18a42e0471589421c52453c00110f7071c0e2818f032609f4166887a912b1dfc0e2887b85ea085419944f389e6052213ec19304fa063a43cc1a7031d1eb620187ad0d6d21de0d3819090bf063c413c2d50321208e02883848edf17a43b78558820f123c083457788a215da410c4bd082d205e2418448902b410c202411985a2046484348138a2a05e2403c21b059e0cca3b7d02f0edd201606c83531007183438947fd890214442a3472b8ac61caa3fdc4bd070d048e17b850f024605d23fcc485065d1f96142832a8f8f1384293903d20de18cc0a0829f03a91f162af81b48f83)) (q (ReplayFast.packedGroup 6 0x15e404a883b018a02e207dc54107bd02e60c581850af2025408587ef057e20ec2a0817b030e151421e80e31f620c4c2fb89c50f7a42dc08f8947017204d409c813f09be04dc26d879d01fe03ec4aa41398af20254085818503161fbc15f80f90ace147c2d387cb02721e1c31981650b2616542f789508273062c0c28579012a042c3f782bf01f2159c0c3857d0f2e01640eb413582f6025415f8fb1017210f44e28675031606142bc810b0fde03e42b381870142016402d87970f3a15fc31887ca8173062c0c28579012a042c3f782bf01f2159c0c383e107ce1e743e5857b0afe1e1c3cb80590f8d02562bc80f9031606140bd8187031224e44298809026a26ac4dc87c30cba11fc04a897d0f92057c178815114ee02e42c78a62817305ec2bc81851272062c404818910a626e43e1865d08fe26ac09a818701f202544be87c902be0bc40a88a770a0e02e42b383dd00d204e410589c90afa1e1c27087570f7618d209cc43d027e19d409d80a0812b062442989b90f8611fc32e89ab026a062c4048185127215e40bd809514ee08441f3815102a6053c17682e90e8627b40ab87a6812b02e40c58809027202544e4805916b9096627086348273062442989b90f8611fc32e80b9026a062c4048185127215e407c856702f6061c1058207139227b409c857f0b2a1e1c52e815f09c218d41f085070e5d031613a82588173062442985410b6602e413382750f4e09ec3e140b98b66062442980b90312214c06282c388fe09664dc87c2818b062c404825913920164105818910a615e42a08185030e15142908a55018a149426f84db20161e7453680fb80364142062c18b1012062442982591392016410585b3026a061449c85790a8205ec06290ad0d5a074c0118699130603ec3f2814f0f86197418942598b66062c4048541065204e43c38095041a260c19587c30b6e0634508409582721e1c0c58809030a24e407c809514ee15fc52e83e100b60b0c33a80a100ce01a412c42c38316202407c81390f0e025453b857f14ba016c0c4885306520c8c35790cf0482284204ac65b031620240c48853030a24e42bc8541065205ec04a814386561f0a09cc135031620240c4885301f215f42c08a7714ba016c26f81390d5e050c05cc2c50172284209cc18b10120f9c10880f90ace17d209ac57901f20c2418582c702720b0c09a82cb1392284453d857d14ee1e7c0c5880907ce06244298541201611e423f8a6d13121f0a3cfc18b1012062400e88528e8b18d41f0872e8bab061c0c587e3119a15e407c820b042222ac2be87ca8b8b15ec49f40c187c2016c22c85d5073502762bc87b1105203e44be85b30ace062c0c2817b030e1f7444187c909f6057c32c879f0b86171446588b909a211e413680c117861294216874520d62cbc6328459013a03fa3cfc185030e220c17884fb0e0224fc26a879f0c591ec607c897d0b6615e42b38185030e043c08887c902be183c27c82e50ffa224c160862f0f3f1e7c3d847fd830a06240c388250b861714444887f01822f0a11cc185030e15e407c897d0f92057c44682e3107616cc0bd8291132a0a742e185c511e222ec13680c11f62417411c47cb830a061c47d810b12b51f26299831b06391f0e2bc87c314f11e1e2bc8185030e1e1a3e1c185030e26ca3d3c579030a061c50e8923021a22f23c0c75d0a7217023b4c4510d511b1e2cf86208d0701243fe466783be070a325c3d1071118c610885a68beb27142d345c784220f9c3334579830a061c0958579001e2e722bcc185030e04ac59b454d886e0cc207cc0f9030a061c0958b37001e03e40c2818702562e7224cc81506ed0c1e2508fce85cf156c2bc42c586520c8c120416582ca1824301896082cb1e0449c40f98a820ca40c5818502f6061c191853b031226a407c82c50222043c41287d9134a223c32f83e705ce05940af862505ca0bac32588930f86418c26a82c10a4e115c318847f0b660cac4484165830e03e41628111030a043c4d2888f030e062c0c287d907ce08440c488250a820ca42cd8599065e21f40468887112201ac5c98b7d17162dc42a5854d01560592173c18701f20b140878111030a13dc44384f90b32057a162c18b030a151419682c50fd20c1c4d280f9105226e4468847f02f606140c382c51106135c173849902be13e42e344998a8a0cb483c8185058a0b9c07c88291372234423f81871106135c0bd84990b8f11dc13a818b0fd226dc00e856d98ca265c2fa449981f2061416284f70b3224d2173c185058a1514196865f05cd0c1e1f382e7a0f224ea162c18b030e03e408687dd134a233c1f38185060e057c32c82e709f620a44d48541065205ec191853b0c961f2431282eb0e0213543ab847f11a20cac2d987c30a4e1f240bd818709aa18c43ab82c508f222e42e388ca860f061c07c810d0a8a0cb41839079119d0c1e07c85410652166c183832f11a10c1e0c58187021a1f74458806707ce084432f84fb105205ec23f830708ee265c23ec01d01450c1e0c385410316061419185450a761354268849911a6232c1988599011a2e2c5c2854b086e0d9c46242e78316061c07c810d0fba20a40c2830705e2054c0a782ed02be22c42ca89b9119e23441f38165803a1d0a07cc0f90a8a0cb40b289ac84b3298c2cb89ec832b141c3b441658312) (ReplayFast.packedGroup 6 0x1f72062c18b030e1f741f382110a8214ec051826f0f060f542a5844306822312050c18b030e019c2bc809d021a1f7402e88cf07ce084427d8095105209d423f865d02f611dc4cb801d018a028a02ec18b030e019c2bc809d021a1f7427d8095105209d423f865d01f2159c0c2817b0276028444b811f08ee11cc3ab89970bf21eec0a188a504160174463857b02721c044568601027e057c17685951161050e09d81870ace15f43808657031a22e202ec18b030e1f742a0854504160174052839d0036009419a836b118904e609d8567030e15fc2bd88ad0c661c0208fc0670af20274086818703161f7404a882904ea197407c818507c20f7446388c90afe22942c9820b02be0bc408f8134814303e42bc8067021a04ec0c581870fba13ec04a882904ea11fc32e818502f604e41f083dd118e23242bd8701028618040504143821a061c0c587dd02f620a427d813b02720f84463857b0e0215fc4568023041a159c09a8633029e1edc34c80fc8277061c26a84d30e0215ec46341398046083409bc0c508ee265c05141358316061c3ee856702f614941f088c70afe15ec456870101c61ef4319409d830a062c3f4857901f2061c04e89b70416081c3cb891b0afe24cc1f08595026902760338185030e220c26b818b0fd202542bc882904ea197407c856702f602740af811f026a0f841f383dd126624ec49a857f0af6165c3cb870112360b1c31982ef0b7104d62bc8067030a061c0af811f09f2220c26b8095105211fc32e80f90ace05ec191853b0eae1eec19b87010c4a09a208fc3230a7617f4134893e81f700941f280b98ada11da04ec067030a061c44184d7012a15e4414827508fe197405c8185030e220c0c587e90a8205ec2a2883308ee265c632856d0f2a027205cc1850af2019c414809501f2159c29184f7126a164c49d8185030e220c0c587e904ea11fc2a085450c621e0c3c2811f0ada02760da8930812b02542bc8067021e04340c289b9127902562bc8067012a0ca42a0809d065502560c2818711a2044444840678a820ca4033832f0f85019e04a8067030e062c3f180b9041a22841868185111a0624417831b08fe03ec07e80cb019a195446040fb812a019c2ea8787030e062c3f1820b115603e42bc88cd04221f2c2bf88e509ba0c2c2b386970a4e04d431940c5829a055485980fc8173061c0c587e3041a2284194832d003606a2033c185030e02544468189105e062c3f188cd0af2031405c814d026e0c2415e82bb115622ec07d87c308fe019c07e8023031a2282033c187012a02e40c2888d03161f8c03388b500d223ac2cf88cd0af2057c09c815505c616a209bc185030e15e404a80c5017222340c587e300ce22d403488eb0b3e057c32c814d119a0b8c0c4882f0a820ca40bd813b02861f0c09b90cb0d3203f423c832b0b8623c20a1c47f04ea1bea09dc187012a062c3f18189003a20ba09cc187031602543f18185111a02e42bc814d018a23341718189105e05ec191853b0bfa0a4413487c902be196411c87c308fe09d48658699003a03f205cc0c50172061c04a88cd0af2061444682e3031220bc0c587e302f60c8c29d81390bfa0a4413487c902be196411c87c304ea10f433a847c8273061c04a8189105e062c3f1801d018a02e40c38095119a061444682e303161f8c07c8541065205ec051826f02721f0c195813707be25f445d8b0705760c4a09cc187031602543f180b9030a22340c4882f06520c6c3a180cb019a097c46041378312061c04a882f04da03ec45d40c58172061c04a818b0fc6031409c8137014504e60c48187105e062c00e87e2826f04d40c38095119a1e1c160865b030a22341718189105e03e42b38541065205ec340826f0a4e0c4c31782750b66050a062c095030e0614446818b0fc601a44758067116a15e4062815f026a02e446680f90ace165c0ca86cd0f9503160c38185012a22340c587e3027223ac06280670b3e22d2062c095030e1e1c06284d911e206142bc84dd0f3a2334160865b017222341718189105e062c3f1817b026d04e60c380950f0e031426c88f1030a15e426e879d119a0b0432d80b9111a0b8c0c4882f03161f8c0bd8069026f26e43e18275087a19d4051801b004a0eb446e40c58f0e031409ac5fd0a660c6c0c281870af21e1c04a88cd0c060c740af40c5830e025446682c10cb6061444682e3031220bc07c856702f618cc3de80c501c502e60c38095119a062c3f1857907ce0f743e5858f11d502862c9815e812b15e407c8567030a025441d8135026e02e4182829713721f0c23f80a10f0e26bc19b87b70d3204e405b80fe827315e404a810b030a062c3f7883b026a04dc05c82e1123e0b7c09c892a814315e404a883b021604d409b80b913721f0c23f8185030e0b940af82e1123e0b7c495829503161fbc15f80f90ace05ec2ca87cb07ce04ec3cb8581129e016c26f81530f0609bc396875701420e6c1e0859f12a1054e0c581850fde05461f3863082770f9c02c81d50db609bc05281398036008c13c8910826f062c0c28579012a042c3f780f90cbe196c3e5895f0af6253c02d8afc826b062c0c28579012a042c3f782070422247c3e58595031606142bc809502161fbc10887cb01f2061c10587970afe253c02d857d0f0e18840b28b62817315e404a883b0586))))) (q (q (q (ReplayFast.packedGroup 6 0xa4a300c1ed18510e76001800507a20e72021c123008517e60598e2a8bef0aa40e445f5818604520b8c1fb02e117be0078d8a8bcb383c0588e46858b38440578e2882e3000c00281c900860a2463c410d858a05c4086862483e30364088822c80cb01940f845d79d2e02c470c45d586b20c2a2e9cea50162387a2bcc5c70af202c470645c7821202cc2bc45c59c6202bc70c4155877e05522e1c0130b6f004468845a98ab63a8211cc71f0c8608e22d3c0110bc9164e008838c8afb074482345799c3602bc71945719afa02c4692456d9a2602c468145558a3205d2292cd3b016635f2291c00f1ccd1486211892c8a3f0c2c813892c8a0f157c2aa44fb88a6108c352830a89f300440078e5489ef13dc008800f1c2913de69380131a05137e26f8011001e3a0226fcd910026345a26ec4dd0022003c74344dd9b2e135e0098d1c89ab156c34f44d384a21afc3748238899f087c83c44cd98ca1ef224dcd03015e341211cc005047111f62f4845b04aa0d6a16fc23505bd11e6261838888ef19343d244738ab63fa2217c32b029a10ba22bc55b0a510e761ce8388887b0ed4189442fa05201ba1f0ce13015e38aa1efc29b036d0f56389873b05290ede71a80af1c3d0eb67df8766873b1a0c0fd812301210e6e12a90aa86d740bc195433786ba174a195c45306a50c4e22989d512590c3621386aa8617114c1a843098c52156c3c0416582fa0592182c6290c290bce7fe840085e33fbc24b42e985e60cca171c5e905250b8612a871685bf0a6411542c58a1e05ca161c1cb05121dfa160c4a306ed0afe81280d6857b138c2758386852f095c0cc83b7092d0a561a98291876a1be41c4427b897a1fec109c213071109e682f80d684bf0ab4312423983ae08b2105c4a10ac240120ebc19b0512079c0e441d5876a1eba0dac52d099105ee2b280e682cb19643d4415f8abe15c20abc1830b8d05562ae86f682a724041c2414f804a1a220a1c55d0d0d04fe0c0866082770e944b6413983be229a09bc1d10f8904d62708336823f0b6c279410f860625e2086c303129903ee17c891481f313c43a740c58ece030622886a48173077c0c940a180a20e1a04ec2dd09da0baa04ac5690d39019e267852b0999017622d835080b709fc1204057873e0d141f58384804b06140c3857900b6057c03380250222043c02e805709ee1664443405d8bfa1f2202bc57900ce00940878111030a061c02b805b02be0b842cd887c80af06140c38579012a019c012810f03120444412847f03161f6432e80f90ace01743c2809d0f2e0af410580570a4a13542698893110a15ec2d3888e80af1ef42b3818502f6061c23b863300ae224a04ec187031606143ec817b013a11dc1f083e7110a15fc447409d830a061c050405d812a15e40338025021e06140c481870222209413a818b0fb2197407c817b013a1e5c02e80a189aa134c4498581110901762bc8187030a019c012811102f6025432e810f03161f640c4882504ea02743cb847f01f2159c02e88930afa171c447409d857a082c071405d812a15e40338025021e06140c481870222209413a847f03161f6432e80f90ace05ec160863301c61eec108820b0eae223c3cb83e10afe221202dc0950af2019c012810f030a06240c38111104a09d423f818b0fb2197407c856702f6183c27c82e500b6224c26a82c10c661eec3de875701c60f841f3820b110a223c2bf879680b70094172806709f2183c04a8579021e06140c481870222209413a818b0fb2197407c817b00b6134c442857b0b02223c3cb8211057a1d8202dc0f90af2019c012810f0222015c17284f90c1e02540c28189030e209413a847f03161f6432e832902f60c6c22b847720c6319432485d71102007407e80cb04bd015e0c3818b030a1f641f083e7110a15ec4474025812a1974033857901f2159c0c5818502f6061c414847f04ea015c2d9897d00ba043426b87e90f92057c27c805b004a0f9407d80b90eae0c2c10587bb0c6a1e5c2be870080b7019c0c281870af203e402b897d00ba04343e4815f09f2062c3f484d7012a20a423f865d0ace05ec04e805b0182129c5b1409d80ce15e402e810d030a24c441485410a8a24cc04e80a1066a0d9a05cc18503161fa40bd893b136e0f9c05c40a1830a061c2bc80f900ae25f4033805d021a1f240af818b0fd2135c2d98095105209d423f832906460cb418d80a1126e0d04625893f0b021e5c02c8b48814302ec07f842f20d61a5a04ec185031600743f4405d8af2019c414818b030e1f7400e8185030e15e407c805712fa1f240af8067110613ec0c587dd0b660254414827508fe19742b3817b00ba027446780a10616082c452857f0afa231c3a287008143061c0bd882903161f740c2888309f6027446782f1026e0f8409a85c5118d027610883e7026d01760c3857901f2015c4be806710521354268849b0e02232c2e488b9017a2f0a02bc0950af2019c414827508fe197407c818b02f6061c04e84fb021a1f7402e88cf04220f9c02b88a5014204dc26a84d30e02160446340a1830e019c2bc809d021a062c3ee801d1051015e0338579013a0434414811f01f215e403380a1013a04340c384d3118e1344465818b0fba017446783e704220254414827508fe159c062814d01fa1a6c33a80570149047e0c3818b003a) (q (ReplayFast.packedGroup 6 0x369415681c90986044c0fc8131079a05e2019c131076a00ca11dc25f0225082635f86e90e5a066a103c1a509d1055e32f815683e325d41a4409b8ac6026a0dcc55f0f5106662b181b8827f013c3264113809e11e2088c04f00a23b9a038c065076e114c009819906b2175433e86890e1e128c3748611047607c2032c3b708a606641ac85d50026147c33e84fb0e121c34387841f0836044424985310d463eec3088fdb002207c41238251049a00340388299045608bc3318191022606740a681930aae15640e585f103621e6c104806480e3175438786110e1a113c38485310836004c1ac8097084a00041c483b500e2321c00a8cee80e3114c0a6842f00e20354103813f20160f9c2a9442582ba35320ccc199076d108e0098e3c875b09441abc1df051b064c3ee818e83eb07d4199427984a20812135c2cf055d08ee1288e44845b18dc30e4205837a3f7438f87010335068e0098d068333066400986f683330034009845304a21a2435f86e9033606641168229040a0a3413581a30d921b0c85b905d0476148427d873306ae09e219dc049038d0bce31b8588812f004c04b85e30022126a04bc013012e167a085ca6b11de042c4a942d3801e35e204bc013012d0b160ef82398c6e161204bc2d3012e08e4162874b0aca38f2162c09705a6391211cc09705a6391431887a4812f18cc353845105a6025c12982390366106421182f3058a1092179c4510cd61ccc19d83ac858b396474e855f05e60b1211cc6a704a618cc22882d304721c4c39d87670cd60d6474c46a785a61a9c3a58e9f0aca398a3a5c5e30fca1f0a353c2d31d3e18c43e342d38c66042404b83fb0e961be4228879f0d4e38f414c8e4906b21ff43a284191c9618dc16285d10b96090c11f823d065e1fe420680b50922294c16980ee8ffb0d6406246a78f3e18cc35386f88f3f18cc37c874b0f3e39743f1c3590ece1f6638787131fb61ec638f83c4836711440d9479f8f3e1d4419d83ad0dc51a9e2288e4906b21ff421186a68e9718cc37c86f708a200143a5474f86320aba3a5c25304720f5237cc0111a35178e009859f002600441db86890d7e1ba40f58d06835f09440cd81af045909e607f8278876f004c31942f38c6e3a6a088c45304aa0cec344867d06161ba438781210c22044406c42c58ba2172c11785e704523fbc2f14097812e0b141db80130e9d06ce0d984010e661cec7d5864305e61af21dbc2c50fb2004c16283b70d121afc37481eb1ca1135e7d780fe876f135c162c09700260b141f08e690fde158c2ad87b0858b0edc16284d38ac60a6c0d642c5812e004c3f182c50ab617cc212c529205e11441a8833b0d550ede0098097076e158c14d87ef0e950ede00980111a1e0edc34486bf0dd238f40f5c25103d50ede00880131a1e0edc2ad868909a610921dbc01100261fbc68742f3845e089c37c41b388a20bcc7f34105820a08bc11586e30dca3eac7dd81b3032d04160c88193033a072c0828196858b0b141db47b19ca639c45d48796858b0b143d88797015e2e623f4c35506151d2e3f18e690e963a4a3f1ce2f015e385a3ecc0131ced1e7e22887d88f3b114420044d780263a5204bc0970022135a344d02f200e0c2c19d892c83ab075420240978d12025c3ce80130fd2114473a479d812e04243ce855b00261e7a3cec0970f391e7e72987b11ce11e7625287e30b3f004468540978f3e1e7404b855b002610963d28e3c812f1e7414e84a5012e10942cf4097812e393a3cec8150ac61e7240ac689094a0a7480981090f3a156c0098e630f623ac23fec0111a311a2634480131cd11a263fe88150026395c72185630d111ff600987fd1cd20a747478e430ab61a22182c55b06091a267fc8e92851f3f6c147822b0d1218523fec56700261ff2414c25512d1205614e829f1ee11ec6002879703be1ec2404c52f09911ff65d687971d1d1fbe22986ab0d1e3efc19d830a8fd3158c34a47e589461f94802425f84be1c1a3f2c33d1f9d1f8e3b1896e8913173443b84888fbb08bc0ce8fea83af075c7f347d985e61d423a7c74f1c491f2e82b90148f8b0a643e247c98c6e17423e3ceb1177a1e5a3e2c2530c011c9614c87248913122419747a58f4a392a3e1c5c50d2639623d8c31b06460acc0e34117829a045a3d7c7a901063e023d4c5630aca3e923d3c29d1f011e965d087968f3f158c349479d853a129400980111f6e3f947ee901b200a1a8c7ed8245083e0454331822a8f2f00140ef887a8f2b090405c478789463d4a3c2ce510ac2391234bc2550d2d1e0675580b31c751dae75480b11c451d3e0578e3a8be738e40578e2288ef11dc2f947458abe1a4a3a1c0131c891cb6116870183ce0a243be469992861cd434c873a86ef129c1bb409d8b9e02742e646fb846a22ba37cc76b03311ab680086ac8def004468346db8022003464046cd89e20eca357c23f03251ab61288717089a066234fc5d10b961a6e14087f88d333eec32183b88d2f3aec1288ef88d13189c11785d08d0f1b8429c86b68d030044684467384ae39d2330c0131c95197611a87168caf0a247ef4655a00217ea326c4c3070d167e252900484bf167c261825e8c93157c7b9462f8aba18ba31ac01119d118ce0088d0e8c63128c039462f8abe3962307c45504aa19cc24b42fb85f607fa301c5e908aa) (ReplayFast.packedGroup 6 0x13ca375c5e90dd51dee026877783be0d9c0e381c50c63064c13e82150d0915662f4869d0c6215623b6c27d0e9707d40e2472f874a3b72396c263074a037a37fc05104f505e60948179025d03ce12980f281d303a409846ed83f601f2364c3bf0ef519363b285be8a8f12f420a451b872a0b9a0bac30302e9085e10b80a88a0b0acc15b82f5038911ae2ec864d1c1d119669c85471a950c4671b8e311c6a341471d8e290c5215740e882b90eee050a187c465061e0c4407fc46b01fd0b3e167818b0552079212cc2cb04b1140e28183d90ead12a60bf84e10e5e04d21eec57b095105f6093812b009e1312034c17d07ba01a428280e082f30bdc0bc41758a3605d2363c3f301591b0e10f857f104e0792066c6c3019a210c0698840819b033406789768d87243c41880d112151a1616682f50315098e3e0898104c61532337c43104b51826089870709860ab436341b783a2050c30481b68ccb00041c28263070d106e21b841a87370e6c09043eb87d6096a326c25520e5192e327861c8bb309441298e228ba339e47458e171cd201c471745159d823b342288ec482ef14542ec846682e705cc0bb456b8a8e361c14c8d4a8a8f0a7c14d8d3a814b009c05245458dc61ccc342454189320572299c437003911862408460837312844e140838372020c3d7855d1efd007600e8412835f0014001808a803b00740d741f5803a07d2123c01d048d106e00e841a8427007410942e9803a0ba225ac01d0c9907ae00e81ea893300743cb427b803a09ea231c01d130d081e00e8206889300744a04139803a04e2203c01d12e50e0600e838083e300740f84379803a241a199c01d12090cb600e8894865300744844153803a054a015c01d00550c8e00e84b4863700743324297803a11220acc01d02b1098e00e87b484b700742a3418b803a0cca0c4c3a50691061e2b084a109310616025864a8277012c09d40b78152102c2e840558aca0de2012c821097a00141c44021800200f200fc5ab0229007601285410a66007400f8469001e2eb42a280b700420094194831b04b6062c0c388bf00aa200205bc545031606140c3818901a61e8c02a8962803f2d2c5978b3d0a8a00942a085330652061c18d818904c62d84234845b04ae22fc05b884a803b19bc2a2818b031215ac1a3801d003e003c5ab8b0b008a2d2c1918b3d033a10dc5ae8b6108b60a5a00fc01d165e2c4433783470316062401e8001002a007c5d68ba116ce0cb4364840708c60ed41df83891761118e5d68545100a09445d4432d975a1514010c45b1779007e2a280250a8214cc231874b0d9100760c281890042007400f883486470c6c1948323065a1bfc2a280250a8214cc2318b4b08a61bb22b5c72d0ad615145a5845b16c115ae2a2818b030a061c007856b17521b0c5d0474b975a114c5da472d8e5a003c1aa854517522eb45d0825106a2200c06c472d8dda00942a0853308d11bb60c281870312222c41c80b7165d08462ab855907ce084423f900a8d93062c0c281870fda015444546c384a2220402a87e68d6306747e640df8096037a337c66f0022003c5d5466f8d922d1a2a2c025166600940078b988a7721340678a408043062c0c281890fd600843e7436783be063a0f7c55d0cdd00962a28541004a0d9c39686c2804b0094194874b016206240c281ef0bb1023e35886e2804b15042a283690e9602c4194818506360624012800104ba03aa012c74b030a0c8c18d81890eda14ec2b580ef011e00943c382ae811f023c1a3454d874a0d1229dc76d0e960ca40c283230a760c6c0c4825d01de1e540128981055e0acc1a3854d0dd91e5620383468edb1d2c0c28187016204a4194831b03120d1c203876c8f0f0ca419185450a760d141a384370f2a0ec2396c18b03121cb23a5c329030a0c6c0c4874b0edb0974077474b8a8214cc23046df83a20582079c5e901e517ee36f8fad0bf51cb600b803c8d871b0c5d5800b16351c0600b815c8ddb06ec365c5990c391b260098011165d1b0e006801316211b0610d81a88d4f0054365468989d61102340c90d065d198e0d28929008919360c88807032518ce02580908c6316d43b645f189da187217ec34906cd05ce17e80f102e5178e0ba8177003203c22ecc01701d512ae22c85d9095517561f883ae8ba3085c0e2442587f210922c3c1d90aab06940c7452184361b02277c4ef0881052616b8148886b10d420a42e984ee0ba2271c63712fa187c28684e3098d145e3c88fab1f7e114412986ed0ecd07d60fc81f489f713ec7ac8ef1094e3d2227dc4fb094a128477744fb8f0e3bea274c4e506f6132a24dc051038906d627181b50881042e213810a88f341e42d0442f8a6a11a2043c0870aaa022a212c2250151106e00181af08250eb6246832485bb17442e5848d04d30a04197425f8b0e160c16e84ed04d1093621b84128427084c1c341af835e0d1a123c97f0a2e0e22102c66b20860b020f5c817074605641c441af8692205c20a4065853a3c6a019c6bf0dd207aa017c00d002209440178c8f0d1200cc1048c88805f00441288065012e08140198d3f009e3f1401740338d121fbc35f86e9035d00be67a81ed0bf630a435f8289053600bc6d284c30066044a102c20500261a02102c01104a20194065809700a208241d680790d12367c69f82050ab6))) (q (q (ReplayFast.packedGroup 6 0x1c628a80711e8a114c7ab407188aa116c79e406d9d72094c75d406b86c60ea41a2406985ea00d415740598796096a012c7c900b2009410f86370b960a0416a818b00d60ba417b806d00d20fe40d7818d0bc602b2036c63705b901a602c80250afe0d0c3e486370b9601a40d7869b031a033407784f680d718dc0524069833a18dc2e5802500b206bc022857f06861e1a014c0150c65009e311850d0c3d009631b85830f92016416a85cb0502159c2d985fd065e06bc34d82dd0a7a14b423680d301a206a41a383e9004a044c0e0806d004e06340a84027838206740228069004e060401480710146038405d84fd07b2038c035881e817723b40678ac880d7060427e80e31206282426d80bb00d60c3a070c8f515c6033e2c584cd0269028e40c88f315ae2b4456283e50cb6028a038c02904e2153c1f18ce51982336c670878300e242dc07e4027833a01140ed83e5004e20ac434886b10ce218432f80a389fa12a2013c3e50306009c43a886d02ae2192013c02707ca08340c1865f0a9e0f8c6738ce5198233843c1841f04de19143ab80a306be127c1e1902a80d3070403481db10ae217442c885b10aa060c0b2406d843a02b4054818b002a012c181809080d306040e0817f00d20c0c0ba891904ba058a034c06d153a203454d8a93153e27dc4a2865f09c201a2036c4db017601b44088aa115562a544fc89490cb601a617680cf00d101b632f80ff0ffe202c3f583db05da01b4407818109fa033c07040ff841e09c4011891d07ce03fa0bfc7df11be235c46d88e111b205961f3815789fa05920a8c21902a21fc44c9898d1322262c270815682a305fc10183e50cb6096425487b9138a05444d184fd133105fe3fa87f302fe1fda10cc89b11321f6c44e889f114613f41ec818301c5080e4d089a7133a26c426d815789fa055a0edc7d50f9a1f4c3e8817f0fad06a62cc80d38c6e172c3e48281065e14f429a82dd0b0608b40d481db06f6034c3a483ae83b71f2431b85cb050201642c1832f0c3e0b740d481db04031a142d041db8632076c13541a9845a130c1f4416588de038e32d84d901c5049629a853d075d046627284c70a5e0eba071c4590a4e18b2068c30100550296328861e80b31f2431b85cb05020cbc3fc822d0f9218dc30f82cd00b20fec2c285cb0502124424280a5024a16bc174818b05ee03bc05a40a58c6e172c17987f9045a1f2430f80590b66121424684e509260b341448585050208bc2b385fd068e04640c7819d0b1e088c174831b031606a417b894b09ee1214246849108da034407181651ffe40243d18679014905960b28195801e36120b2c4050e663efc7d58fc91e4a3c7c3ca8f1c81c70fec3ee85d1105219f473783591ccd016631b80590ff2187a068c46d091a0342069c4e50a16418202cc2f30f9218dc2e5858505f213941668059088a0fc414080e3092224342d7818b05d20c6c17b80ef02ca12f41d740d1832a034c0688837106a20940bf883c832b1e840ca8501019e1f844238849109e19641ec84a8832b249c492892f02ff13f41ec865b0951059627b81651f3a004c754416588b63e6c00985d081c71f2431b82690b95016631b85cb0f920a0419786370b0a1f2402c82cd0b1a187a02cc7c90c6e172c2c282f90c6e172c242848d092211b417984e50b0a1f2414085670b6617f43fc861f023201640c5858f05d21a1417b816515a62b544eb89ff1536219c4778ac31472254c165820309c2038a0b2c679032a029447b88f911b620b445488b311d222fc44582c90406038e1ec826702c902960bf80bb10b221cc43888630cb218b428187ba80b308041118219044a16e433c80a5154a276c43889a7103a23dc138802900b20b1c05d90ac814b196c31687b70f721ef42ed8675085a029441688a9113e22cc0c082c904e2038c17788f8814b02ec42c88450faa210c02c83e5014916e656987cf15aa275c4cf89ff10ce23bc32d82c904e20bbc2dc813485f30a04116897d05f20b342d7818a8cf3136c26c88f6832b10b439e867920c61eec3168959032a2ba23fcc6370b1a16123f7c365068e122c01e433386520e7c1d18379066606ea3f6c4bd07051f9e1d2907d0a991f2e25287cb1285040e13f81028fcb0aa40c5470783f601240e286c7011504c60028532810301341568707000e04c404082ff10251f8642880d3107d1f767428ea91cea388c0388e38870b0e0c1c2804f09911f3e0c1817f0fc11d862ec8e128bc7230c05442878cb21d820d7c491050e0cba0b1c163035e178a3e3c3f9044a41e23e1c297097208da3e0c39f04b51ed61d6897106491ebe644800f194d1ea621b8414827704ec025846307921f023d2c35900b91e7e025827a8f3710cc12d46ef8eca1ada205c30b06aa1bbc496407780ee102a0dcc561077e06e23ccc14d092f125c06c860d0f311e5e2f48aa28f2b0d643b347878f0e1b6e00986da8f0f1e1c65580091a191e1e007800b19191af634281928d0f375c0078cf485073624042c00f1cf101ee1df807b0691019e28782830992019c025808509ca0e12141c50f05050fa629e8535068e0eba174c2cd05d10c8628583e904b50c560ec818b05f20c040e442d1846a1a1c35e4035862a0c840ff402d805a00d40904129897e0e7c1d1804f0862096c09485190c0904a6098812905a2) (ReplayFast.packedGroup 6 0x246af44cd801e13160048ca4895f3cdc0088d5e801b0024005800d1a1912b60c886c1032512ae0c885210325127e2ae85611f3111fe2b285611e3511d62b28f7688ab15942b08f7a885b1ba4369829b0d190c86218832086ef10c4197433f885a1efa172c437067d0b7e058849e857f0e7c1a4428789e20b7a136c3a50b1103f623f80fc84670e8c1a4412989d604a2118c56106ed06de2b081b6844309b426b419f84a61c5c7ee836f044201fc119823105ca13fc0cf8286817f115405ec0bf18c6100405e82be843b1c3c7df86110439001e0598006878701240e4433d89460cf21ddc00f1b3109261dd83c308ea0922003c2ad009a1304003855089530f0468d40e98aca020647381f6800f02040748006893f01ac187801d086206020ebc71f0c86075a248c45b04ae125a198c1f50bee062a10dc61f09ce0cc20a3c55d028d075e12981d682b312f400287fb0712086c1d1840f02b20d1a0d8c1ed0e1606c2046c08d00320f4438380de890f157c36f427b80a209ec14ad007205e114414a40758abe074403a446f897a0612236c55f1d49119681790070d89117e25c83a6848f1cec38986c484370e7c27583a5097a086c0028246843712f43d488210436116628986e6887f157c1c94435897206ea0f5c1eb06e910b625e87ed074e16642f8442b8c4a18742bd80690b41108632786e6883f01240fd81c4860f01247e340e5849e0394168418181620c1a07cc0f90301107622d836e8817114c38c43f984e637a21fac6cf0a510cf619e9004860b411c368830487d71284105833d88323f541a4415182a20cf410543e984a619721f3c4510a2e1ccc394421984a608621c7c35d0dd5051e1c7814681e302c413040eb81d6235407843e5a05e401c20541b38fb206ca13bc45106ba1dbc36c41b383661bc43b3405b81620934120805b04ee03c21f1ce31001e35021efc41905a10f6e257843487b315747f243d5897212c41a3832386ca0c8a1c3c38712fe1b321e5c48b090e00f2123c3b3076210dc21882470dcd083e6ac8d55041e357a1e4c5d90ce61d821e0c2530ca905ce0b980ec875f0ebc1e087a71dfd0f0614d82991e110ebe7bb8f99053e3c0a030c06102290ea60ef80d2874f0e0c0edc3c703b50e861fa854c871b0a74115421f8792087a1bdc52b0a5a1102197c43302fe096c1c382f1000a105a18fc4eb0cdd0a06175832f063e0a0448b42eb8b9e0dec2e540db8032036a16fc0f905be0baa1bdc2d905d5079619382d503c90dd621b840e86e7064c13e867e86bf005c020421b89021e6a0e7c21b039d084e059821286870954127433f8d3e13c438d432386c6096a190c30308661fb41f5834483d704c438d81eb0e910c0e1d187c085e31424288838285bf0b640c942718b1e160a127c2f10cf5092626884aa841f35741388d57041e15742b28d5b1a9a1dec05c8d37045e128c3d684271a0d083e1388d57041e1dd46a9420f84e2355c6a78d5d0c0634843ae85390a6214a47e881bd0c8617a459f8b3b083210742108349068e0e2c1aa82c10dd6154c69b819d041e0ad40c88cef045e0dd438b85bd04560f6c1e08249049e1e4a138cd5d1a9e0db416f8d610ac209c436a8303033a1bac1aa834708321bbc11a8d06860706440c783030396356c0ef83df1a990b7e6ae8d4f06da0b7c6838191046a067419086ef0de21baa190c36d0ac215742b28d611ab6353416f80b8862b10dc012430f87561d02183c25b0646117c20b42df9aba355416f83031ab50b7e6ae822f1a0e0b7c1838565071635341a2836711c60d540ce86270ab10c1e16f85651a9a1ddc24c8d53009200746778419077e1adc3c4878d1f7e3f44334873906e50b7e0de875d0c8614e435b84190d16007469b84991a9e0b7c6a64303845e35542b3855d0eba14e434e86b70c4e18a420c8d61060635441a3834907de25ec68386230cae353a181c55d0eba14e435b842b1a0d0be614f82f88427013c25f82128603002c68442f98ac6129430b42f7801e38b2177c4eb087d05fe259817e85db0e9c1d0825a85d3003c6bb42cb8e5e3b82164c00f1d090b1e163800f002239f2163c38d1b1909d668480131ac904ee02583a50fce26041a490770276110207ec27501f90abe31c85cc82db0d1c34483448247012c06f818507a2139403e812302da132213dc253041107de228866883e70af4243825a805707cc0fb802b0d0a0cea138c561037909be2b185611ad109ae2af868e84d3114434a425d809e02cc13d425988a20f5206cc14d08a6036201ac035210108962ae833e82470064048408d80a2061406f83d10d0607ec09181c50d8e0232110c5e90bbd087e1e7825a843b151406b4219a0021d1a106c4550f31080e0078d9e83b70f3412d41c78532045a0d7c00f1aa1033e12880ce835339fc0c1c00f1b1d060628281c682ff12b412d41658ad611946b1829d1ae9028e12d843f0752028a065c4e3004901b6065806c81031304040416383ba0c520abc42705a105462b083068197032c34b41358ac21c52069c0d3032504a62438a3a81ff02cc09440e382721502070c4e50641034e1a484290b1103463538007044200f2067c2551e6d0336001800503f6024205dc5651ea502b62b1870481131394285837b098a02cc274405981120f4c02c40a587a2044a051c5ad0b05)) (q (ReplayFast.packedGroup 6 0x178c657442d8ac610b223dc00b0012344a0acc1590a660c82180c3150d5507960f284e685df360c6be8d811b0a11442af830c83cb1234177878703ca11ec190853706010c861bb81590642151a29bc537001618bc26c825309fa06cc0e58ddb06de17ea317cdd71d261a5c1e04537874a1f9c2a68349088214dc1b4447b85de1e1c23d81e489af359c6b581b31ae511ee23d800b0012135c68781b31a2508ce0bd8de083cb123417783010bfa002c0048d111a322cb42b284d7033e34520a4c233009e12fc31781e502920dcc097438f82f6374a0d0c1a1071d18666f1817b1d410bbe17784e681b7156c3b2861880fb0f4406f818501b601f234ccfdf19f90e861d287e70a9a0d241b483a104bd0eae1d5843b06911236273848d0f0e1a6c34c86ab886e14cc38d83470162056411b832b87de25ec1d8842f06e908761288453043a0caa246c48d06010f961f28032891b1e1c34d86ab086e1c6c1a3828707de172c24683688d571e1c34d86ab0d6e157c00580091a3a0a6c2dd8407020a140467481e702451b0667f81b319f11aee15a8cfe8d6f00246da8d9f0d6306cc6e146ab8106002c0048d1d1a260fac688469b89ce0bbc34d878686030024180469b862a1a66004800b1a1e344c33ac1b309b10bbe0048301001634742b1829b0b76101c2808ce9056a341422584d6824b049417746158ac6159475045b38ac619d224fce650ac239621fecc93001e32c21f8c00f1af90f5e411847907e216821e1cd970ab63642104c2511fe507a624f8f950ab63e5a056c5630d310156250829b0456037437486e51fa23eec81b820900aa02b430a83d703d241a21acc29f094e259a10dc65104350ce61df8a3106721de2167c6ad1a51089616783c280e70d642ae86fd044a0ff4039421b8436189212cc5b304b11a5e34b855f19c600246cf46979ace002466b46959f4615747cf452d837a039c2d98e08828b15940a1c1bd0daa15f41448fb70a860e547e781430926051210fc52d043d075612881d48cdb15741c941c5846219b41c6402b80560712348c3bd1bf51a360738dfe841312841be41d58412114c0ea462f8326064425581cf025d17fe14d857c8b770a6c146453d872a19c21cec08d073a01e2153c3cd03ea168206cc25101b200ca026c1f5009a1db40e481d9054e062a291c1930322072c3584401809618ba185cba70a45049e057812681b714f406d40bf84aa02fa119c4330465095e22d82568493158403d41d5a00e40bc0ea835281b3114c81785ff200e0cac18580d90802092420243cb802e0f2c344417f8bee05fa0f5c5e90d3a031c2dd417f886e07ac15f823302fe0bac24687488d0b0f340dd40f386ba03ca072c25301c919e62b083f488171584205467789421eaa1d9c52f076519d62b28db08ce70e4c6f046698cd2158c2af8ee48cdf397c2ad8e648cd33b4c2ad8ed08cbf0d64047c45b011e048203dc3bf00f5117e22f8322866f156c19b465b877e1b5a17ec06b05f919263248d6f0ab635d2324c5630abe371223ace6b0aca394a236ce770ac6394a22cc3bf03dd0dbe2368e5a864310cc25e836f08b20c82197c32f0aba11d2197c6491f290bf62a687e7074a0cbc17e4659809a283a32bcc970ab63272131c04f04c519566c385631ac519163228f7b0ab63dda1fac3bf07ea1ce44e14305853e0c12322c5630abe3e6231ac4a7202918ce74580971cf118161d2813e882708d434843f79af20b960078e6882cf0d241a2843107ee0da2093c167024d030e21b80c30826103c1a480b309ca132c2968280818710dc17280c30501178e16084a30d75009e0128637004e118a2c5c4530a521aac817858a843f12e410f458b88321fa41a340bd88a602f2288c9432136026a22ac45108a634ca148c4550b163dca031c4531fca018c39b8290890b14dc29e8440879f1324025852f079e19da23dc1590f3d105e096834880fb178c03e4265886e1c6c23d8264882b056437f413581620382061c48505d5007e39180c3003d01ee09a841900f50b0e26a82c305cd0fce25f8415082e120423485110c0903860258fc681b70fcc07080da86ef0e943df83770a5e0c82060c451074a030210fc04b043e0e22317c4390876118c10f84b9071110361a3840d0b9d18b60278a0e8c4702cc25f87a88c33109c37d4617800a04ec13145f7874a1c6a2f8c1a104ed03062a6834906aa106406083508923053424845e38c32036a0adc15b0db1176e21385da8bbf05ec680440783da04121e1c4070785176e11a86ee8bb30a743e5428d84a20a322e8c49900f116e6728800f1ac116ce32187b08b5b094c1ab458d80fe094c6dc40538326077c02940bb8ac602ea137c26f1ae9162e2b285631f2d16260058e3c8af7002466f456b9aaa002466445599cd615160078d7a8a8336ac0078e9a8a4f35540078e448a4718bc74d436f82b2208212bc25706dd148672880131e7113162628d0685930b246ca41af835e3902226c55d033d0a360b081cb051901fe03f844d0e2d1456678800f1ba514162828cf3001e3752282c0130c69140e690800f1c1d1406280800b001e320a280cca10012340a27ec253051913a62d385231aed139e8208c8b001e32a2271ccc30012353a270ccd9001235da26dccd50012358226cc4d71936003c65c44d78012002c68d44d199a6) (ReplayFast.packedGroup 6 0x26402a802d02b204d4093803300ee003c71c82991d621f9c1d2854d0276185c354845f1bc2111422990770c761804711838304da090c1da81cb1296052c0d8407782b2370c3f3872d074a153409d861700020d24354845f088a1154295843b0c7605cc1368101020e078c37a403382b2044c31683b500650176030809900aa00b40ac805d00ee094c27e81cb02c20a64047800f1c5e06cc719408f9a7e06cc6a1407780c2026402a802d00ba039404c805500c200b4057805d82b204fc08984c30c5a013c1cf83a3076a017412984fd0396047c0b08289025604bc28c800304b601dc3f7405d824e00ce09a805d1c460dac019405d801e0874699402d80aa0264030805d0466157c2b2854102a205ec1f1825309fa06cc14c81e5005a023c1048c2908b60ed41aa819d03ce0e6c1a286c30c8e1682119c05d088e02bc072c00f0d2638e2057c6931a91017602a809900c202bc2af85650a8201ac0a8817b09fa06cc0f28033205e01741aa8347068a16040728e970982192c18f40e5801e369c6d480b30a6603946d641e583ca003c74b82df1c3107966d382df1a5505ee6d7800f1d3d05461dd8e88815f1ab405741359b72003c75440af80c2026402a813503ca111c3908151001e02bc0bd8e9e83cb08cc0d983c103ca003c2e3898f1bb507960f28cf8846705440078e231d3e0ad411941519b5e34cc0bd86ba826b04d43568150826b0ad429641279b46003c7494105866a181409f862d05963b7c0d98ee281b301ac0f080bd8636009a057cdd91b9a005c16f8de1013e377202ac09900c2015405785630abe02f474a8eb305fa0e9475587691d6d02f62b1800f0c92369417e83a51b761da46e540af815e015404c806101b202f40078e3b05321c9414681051bc638940f38135050502f6030809900aa02bc06c8165080e0a340828d011a6a079c05e40d9853616ec203810503ce03640938d03017a33a2093c12707f60bf415286a70a0e3772152c5070ba5049e349812685071a9c09180b4824f38340918dce81b30a6c21686070b76003c1db800f053604140f384070b760bdc1908ced0246347a05ec135024502be02a809900c2013c396811d015e158c2af8649001e3aca057c04f0e5a18b41b68283015e0a9405e8eab17822f1471280d91bc50476027848c815f0a6c2dd8407020a079c057800f0a0e387a057c04f19d60f440c28015023a1a9a02ac09900c20b6c0578055024e003c71d844b1d6d049e6a5844b1b95015604c82db00aa1a4c0934055853610b480386070b760cd4007805505ee0ede3498d1f016214cc7ef8d4680ab0a6c02a83e3064302b425285f485ef1a4c6a142db8c2a003c2d940af850602bc15282db001e186216dc5df1b610a960848721056a263c05e8e2507ca1e0205ec00f1b7602f469a40af853610b42dd8407200e0a940578ff91bc102be14d8335001e33dc67580af00aa33e4299869880ab003c02a42a5885a401c2dd8109066a1c8415a898f054a15e41f585c4854b003c6958d2d00ab015425080c708050a0e1418e95001e3692141c29b0b76101c0a882b50d0d054670b800f1a51049e71d829b0ac63fe471c40dd816614ca04cc0990aca0a0c16d8151035203740078d8b0592049c69e87c50ea2141437181850a2e12f46c6412784ba013c12c8d8c81bb39ec16480dd1c5a1f143a885050dc6061428b84bd1cf9037612e804f04b239f204cc69305b601841528d3d01323634059898f05ed02660a882db0506343409380991a4e02f612880bc813301840a882db07ce08bc16a81cb01ba0a2404c82f799e60f046ca42d589fa3652093c2d5024e1ab469342a585b60bdc00782db02a20edc190815105b601841f3822f054a072c06e8289013237541e082c887cf064443b8523034a141418d8098876f0b5409383218d5a385216ac2d5054b13f416441278326148c2828047054a049a141c28305b705441db801105b6159400985c31a2a346c3f1859304ba12f468281850f8a141216dc011076e018416d801309520c8216dc0130b2634543f18d1a83cb0ad4696412785b6049a092c12505e50546030815103ca0f9c6cb85630536101c6798015212a1a4c69e43e783ca054426e80610ac60a6c20383218026141400a90950d2634120f2c15100c2004426e85630536101c0078505002a4254716844b059105460f281511a1a36346cb85630536101c0828cf303ce16ec27b81231b16015425080c72009047608e809082a301842c984dd012e158c14d84070a0a054435385c283cb004426e800f0ac60a6c73c8e7d0b76101c0828e7f09ee14140f381231cf60f9c164406189ce07943d780610bfa07942f1878706020c842fd8b09193232442b28c95033e326a2fdc301064217f40078b0f196e32bc2b28cb3033e13622f1c1e50f0e178c6498c8f0366326a2f1c00f196219d4656406183ca01843d7448d8e5a188c0a4c0b3029101860f28787091a01846408c9d0ac60a6c2dd8c83016214cc7ef8c9880c3003c65d8563053616ec21684070a02181c7e88c9f0032425409a8ca3195e129c0308230891b07942464537a00e10b2246c787091a003c64e8c930ac60a6c2dd842d080e04146418fd1200e31fc0f382b5024632142f18c90891b32c465d8563053616ec2168407020a14047e89007193e079c15a81231946)))) (q (q (q (ReplayFast.packedGroup 6 0x79c16c8197001e161435f86b90b46109481785310ebe1fbc0b68355209e155c67d40fd820a010404180fd036604fa07ec1ab001e002c09f8dc302360326213820b046a15743d583d90cba3f7c19e864d092a15242da824b0b8218ac15086f3216e074c07e8141019104fe0078db50aba3f7c1de82890d0633e2082c041032a041404181df06ce0dcc0ce866703ce065c35f800f08ca35f2082c00f1afa19b46c04041827e041409f81790106021c09f8041001e36a46d783df003905e62e185ee8297003c27e8dae827f04fc0208083001e021c6e0855d088e371a09fc041010604fc0a5855d02eb003c00984df02cf077c16a414b846a1c5c1298013059104fe0208083010e04fc0a5855d1f4200741ef8694829708d438b8253024d04fe0418087008204fc2ae800f1b7a00741ef8dc2827f08d438b83bd0d5a094c09f800f19fd04fe00780e7016234ca073c30700f21402066c00b001e326c32b83e8808313a4020828c818b0dcc19d404181060104043c1df01720dcc13e8667048216440d6404185a6020c0628087008100761a38349003a08dc1f7897b01620ec4217840e810f04cc2ae85448083001c34785291f7e3f442a282730a2a012434181fb05520dcc15181d90662039c00180b1010e1f1c09f820710ee09fc0208355069e0ed40ba80cc827f1b1c0b340e78a2a01e427340c5810603140ef877b0eee0d9c1d48373009206741c5866703ce039c7c38f930ce23c02073c1970d7e40bc7e880e70a8a08c42b083f88267003c6c040e7801e361a062c1e9029503060058cdc8107020c060802d1ca5030601681150107020c073802d027e03146858e691cda39d400880c11ccd031604180e7005a04fc00980c51af23e3c7c58f831f2215341d287e70276098c2f483ad0692078c0bc84ef1e0241dc27681ed02660e0c2c18597116d0316274800f0a9a360c6c28d7d06aa109c062413f8106039c016806105fa13a2073c02d027e039c127c59f1ccd039e09f8e69027e39c42af808301ce056473683931ce9039e09f8e710abe39dc0738dd31f6e3eec0308d0b011e1c8415c857c827f00b409f417981be37fa09fc01304de0ba40418061011e04fc7c68f890abe093c346413f801e0bba052c04f0c5a029409f811309860e7c1d183cd03b60c8c01981790916198c148c00301521fba137c2e904de0a360078d8284df020c0ac864502971d7429c8195001e36046bf814b1b0d095e736833d1c5506b616c858482870a6c069c5650359020e041802d0285020e041802d0ab1020e04180d304ae09bc016800f1cdd09be04180d304ae00b4172808301a6095c030802d0aca09bc7398529205e401c1468e6d0022399c3628e74851b09d416f82838022399a13ace7507921074709426f8106034c007825780c200b46bc8d7f1a1615946c18529200e004c6bb8d850e2235f416f82571a49034e041808f04de018401684e90aca003c73b838f0e42034c715426f80c200b40478d871a1615940738cf100261c846bb80d31a75020e01680830287394c08ac00f1ac5020e016832f00c2020c2ac8115001e050c73841159b023614073809f002a33c2041c083005a13a2041c08307f600b40478f73022a394a041c26f005a3dd40308083005a3dcc7b88d631ef63ddc348853d0e423bf2137c061011e020c01680e7037a1a3c36a853f0a2a1c84137800f1cee39ac738853d062109be6c38d7f1af6360469d86710ade026a0f5c013010a01740f5830c84b719cc6eb424f830a124c3c583d4836306c468b421b8436062a119c14f098e14bc2858478843b11ec1fe4209832606442568285013907ae22882c880fb120c230834680cf01f40c280df0246139403383ce83cb32b40048d0e83c7105c1a241cf802234720b0c1611a3905d60ba85a0836f003c6db41158106003c6b886771ae9017e02f81148363003c0048cb482f7064c0e7819082e712ac16b908309e60d220b0c0091975047e007811e82bf0e543ae8fb71f9e1dcc7dd81b6829718a40f54135801e002c647412f801e368208fc009196d04160078dac81a73edc3388fbb0716026c0e580d281cb062c224855481333edc14f84a702be19c2047c02d00c213a404780990caa35e46be84e9015f0e4c6c24099801e39a42368e770132039c6e940999cda1a9c09d8e710a0e162c14f83e0811f00b42748291011e361c6be83eb1af5023e0078e771cd60fac7364085810a364c0098d18810b00440078e828097012c02b815308020e8c03bc21f0065017602a8d0f0026362202ac011010900b6016806100aa017404c808f00ee003c057815905fa1922057c00f09ae015203bc07702b20bf43374099805a01740308055011e02640078d691ada09bc2ae8d6f09ae35cc16f831504a6348c6b8845b049d026624f830b1cb239740358e6304a606cc72d82df062a0c3c70882611cc21ed422d85e908fa29041b883791489023e016808f00fe094c6b9408f801e01fc1298e6280ef396c0d98e6280bb395c0078d6680ab13e413a403386920d1c1b28302805b02640308055005a056402e855f006601dc047800f015e06cc7198ea50f8a04ec6ed40af9c5e3a3c3e2813b1bad023e04787c5015e06cc360813b1b6902be6cf813b19e901de0ac8605020a01dc74781b306dd01de00780bf1b6900ce02e855f00c2) (ReplayFast.packedGroup 6 0x20c080838b104602841da849301fa3a1c1cc8d1c82030b9c26e40ff8b0e126c3bf88790d7903f622b855b0c5213548178fb70eba1a3c13c8289069e0d4c2a190370a723eac3be877f08e2184c0f381cb09fe066c4c2857504a60914113854f08ba11dc2de40f3800e031602d8786812b014409f405b81060144020805b1ce6025475382591d69025668c8329012a047a02dc08300a21cb4020805b018a39c4078c1b31d61031602d808306520cb40e5838b00820b9c07880f30366075475b80771c4502d619681d903ba0ca41d180510e5a1a9c10f80b5018a0892079c0411cee39bc020808300a21cb419483a3065a0a2c3048e2b00ee0e7470983c91cea08346e940f18082016c27381b301e5016e041832900a21cb4020805b01e2025475240f180b601040788ea300b6020c194838b065a072c173804101e2014439683a305163aac3048e3300ee386c1ce8ea90922376a078c08301cf0ca404ac0fd073e0c7c019405b8106014439680410362020c194832d03960e2c02082e7043a05640b04007800e021402080071d2239cc02d8ea703663ad202dc0411d3a020c02d80871d5d016e0208e730106157435683bd1c42377c05880e6800f001c02d805d008201fc1fd8083012a137c0ef87770ef609f40c980490482141416c82cd0372238c2c281c309ba04642ca8620812b0104041855d0a523f4412786ad012a343470a839508b207bc1608dd5076a1bb471640958aba025c19c80e70a09016e00380950082016c74480411cd2020c07881051d1d03c62ae80411cd2020c19e86ad1c5e196470b405b800e025402d80411cd603ae0d98e9e80b7020c020805b01e206cc1fd80830b0e010475881df093204e405c806b06ce1dec2e8835706e609f40ce80a9048609440e182410fde079c16c816d032e16141aa81070d72168c07585310aae3872078c1b30082020c2ae858b067a0ef4060c25b0be6039a02dc11b07f615742c582570cb2384a003c00700823a24041805b010e3a3a02dc0411cd215742238e92800f0254020800700b601fe2db8e7a80b713a402d8083008201fc06081df09fa004416440c180223a0203fc0410106345c2d68d1a80b713a41ec8fdb0aba14a47e881bd0e3e1ab40208083078a3a140a38126800f0254020808300b639ac0038e9b003b077c27e8e9e800f01040418e971d323a7c2f48e6b04a61ed42b3858700fe13f406081dd000e00741f18433086203c403c8dd9092238648068181037e14bc10d80c582020312078c0f10bae10247fa405b812a03fc0418087025e01040418ea51d5a3ac42f482530f6a161c03f84fd0ac207747598007003a38d40818ddd077e12441ad8e1f0ba6111400b900d00b606fc43b821a820717a42c3804900f20cc405885d301e2102443b810308b614ec24b412f8aba1ab41ec8fdb010615740de871f077a01041e281279bc21dac03c40ff8082020c73680ff0237021c73840ff808239bc2ae8041010609d40588307077a374a079cd1b001232e204ac09503260c9c3af818e81b7340c674856d060d03062ae85a8812b01040e5808303be02540608cb51d1e3ab40798eb0818301040608e89195a3a34749855d0431030602080c10bda32ca060c041018203cc26c40c1995e32045878cb90a36113204ace6b1ce239a4654855d1cea06847374041801e025402080c11b42360c041827b1b8d0306041804100a21ddc00980c0818b069c191835e818302542138083008203040628d8f02ae3652062c0c51b3a055c6d140c5823609ec6998dc301b6372c03b800b193501de028832d03b2077419883290746005c08081a712ca0d7c1a08076818301446bf8d771b0235e4194832d0716072c0ee81d905ce361c1988d85052a17c42f4878d191616fc1178876812b020c02080510eee02540db8013051a010400780831b263704199832902b203fc6e48d470ab60a747fc8dc6812b0254060800f1b650306009808300820144060872d03510306041804100a2030425e8159025d03060c18329065a0e2c0e5800f1b7a0b9c6df40958026030416380410106014439683f1046a049c20c834706aa03142fe800f012901de03b808c812b01445a88db51b72067c0eb85e90ee21e3c04a8552818b020c02080510e5a0ca41c5832d0396003c062412787e20b44066c00f1b7103166da82e71b7503060628419010601040608051019a1ddc0288127027f12f4097c1bb070e1b2a093c00f078619741298d94819b03f402881590e5a00cc06640c1818a1064041804105d203f401980c081fb12cc34240c58082020c062823505a203f40078d9481fb01443968159001e03f207fc0b3097e03fc20840fd9b860c246e540c581060104071800f0189030602880c10e5a1382060c0c50182002466c40c186520cb40ac838b039615ec17380c0818b35dc6c08329065a05641c581cb05ce361a020c0c502f20314020808309d2159c0ba4041818a010416384df0aba07aa062c00f01fa03146cc40fd8082031400785450193369c0d98dae818b031409780c50082020c043800f1b6e37042ae83bd0b160cf467e8d31056a351a062c083018a03f4064810583be13f409340c981fa020c02080c50356003c0058d9b1b3e157435680c881fb0b4c062c041010603f40ef813901720d9c1b9827d018a070c193819d0482)) (q (ReplayFast.packedGroup 6 0x107c00a861b0b42022c2bf87c6805f105404a402d8012356a013c01900cd00762af85631f4d001e013801d01c600b40208e53005e001a024c0c5014101060178115000f009c003808f004a18dc00e8061018a122411f80e50ca208b425884b901461f9c274402f804e007400385f709d1009e013833509be0104025802d00e6009c19a801d009200bc0798e8a805f012c0168073003a001c07f81dd0b0e014406283310082012c024800700e6031400e802d00a203fc0b181dd0b0e009c01781f507ae0ed43a6855b039d012600e80730082012c0168027066a012404a86f904a6004468e84731a09012e2d38026805f0074751802f1d46387404b8700804f010400e80270096399c7408e791d0a09ec1298e7d012a084c74384731c59012e00e80070096009e0398041003a001c0168e531ce239a47338e750abe009c07e40738f0e00740308007009701d402d40418106004c00e8073009601ec04a8041001e01fa041c07300b901ee007807a80ff363413d8d9480f701cc0098041078602ba039c01d000e012c0398075865a07740ec832907460e7c0288331047a1d6c14285cf0872118c0ed843480e70074025800700b70cb4194839f099e016c0ee83a300a2082411e868102c60a9c02fc46305d5012e016804189d20104003801d065a0ca41cf84cf0096016e19681dd06520e7c02880c502c60a9c02ac4630065012e007800b19150106274801d000e0154030804b008235e47c68f7100ea37fa020c1150082003c6c08d85087e35f202ac041011e19147b88f751ac63de400883931edd012631680b307e50106003801d00c213a4013c0c50e3610dc0ac82870d02172a00ec083004e39ac016801d0081009e013805d000e016c020802701b21ddc0248055058e14140dc84dc80ab010402d8027000e03643bb80490932141433c84dc804f020c02d8041000e02e411f822f03be09f43bd8055019a01ac072802707520e2c08180070082033403581df04fa02e411f80e5004e13f4041805e804f0aa4013405f80be158475b405f8eee012424c85331bc23aa403d8eb680b700b402ac0410106001c734805509d21264299877b0eee39b471580490946374c1df902b1ce901560418d0b0506001c0418e6900c2031423a8e531a1601040358e7500aa39b404784510c6e0094013849d091238ac11f82ab01c901560208083000e14cc18a80ab0bf239dc32086d5053e129c02f809a8083020c02a8e8900fe020c02a8e6b000e01040758e9680ab016c26f805b010602d402a8083020201cc1ca8073002200b42ae80071cfa3f3c36487870946375406280851c5901ce6868d1500e6344a05ac05b010602d402ac0551a1d02d60808083016a157422380111d0902d601683fb0aba34340aa86ad01b5016e0808083000e016c747804101e23a9202dc05b0aba0404041802d016a3a2c68786ad067a385c71780090cb232b205ac1010106016c05a810503660e54016855d0d921ab419e80c0820b15742238ea8820738bc0e28e948203020c12780831cd2020c73a8e710aba001c02080fd872639b2066c1df06ce1dec0c9875f044608fc18c821504720acc33340a188921abc0724083810605e404180cd0142003c0098167005903660ef8025024a12640ef82c507b6175417940cd8106137c00980a101061574057c447059102862748083815e028404181df02961512041c0a101061502057c0a1005a1512050c0cd014202bc169800f03be13f46d140af8142020c10140a1819a028406c80fd001e1ddc05c81b30092001c11f81df04fa0fec0fa80af19fe199c07282490552372a07ec00f0eee01243bd8d3b19e2128c1df902b1b09036605080830266003c35840cd805a0b4c05080cd001e01840358007018a00b41fd8d631b0a114424e808f1a76009c06c85550635033601680830265028604180a101fa001c08081df093214cc27e80cc8203001c00780411b6903f60508083000e003c6be8d81093214ca050c02d0106003c05040c98556009a055c7270e26099400340a1800e358c6bc8d7d1b0214cc38d8437062a15c4292838b068e361c1ac83551b0a072c80b80aa810b107c0ee804c810702140418150810b02840648083010a003c2ae833d059e34fc32c81348193001c2b38083001e01046cd40838142020c07e800f019100ae2c380c5009200ac0ee822481fb003c07e402b8056064a07ec083016a0282062c1a70eb502d62ae858d03661ab419e83bd1a66352415a86c0815f19d410e40a185a6003c0418d7b0aba02bc6be4085805a159c197808505a60e4c0ca4085805a0fc4041c56700b7001c020c5330e3610dc058823706560d1a003c083000e010402d80a1010a0fec020805b1cd2001c04180c5016a39e4079c633005e1c0470b40b58106001c06280ff03ba072c2b3804100b639a404283fb1d220ca41c5839105ce3a3474a86091c5e02d403b8dd71c2e11ac1068e92818b010402d81e4810b010402d800701060214050c0e31d1d0216041804100b63a2c748800700ba0ca419681590716072c1738e9480b7001c02d8085000e0284062805b0082020c12781d501e6025c0ae80170022340a079c0830082016c127827b1d090286003805b0106028407184de8143001c02d808301e613a407f81cb0142020c003856700b6025416340a18082) (ReplayFast.packedGroup 6 0x760128067003a0e943f3825f0b1e01a200ec37b004a0074010819110be00a41588067003a022c010818f004a012420c807b032212142678029063a16841e883ed076a0c4c19483cb0a0500a618b867e8043019c00e808b090a01ec20c8049034e13d433f817b096a01440208329016e244c1e585a1087a140a00ec067090a00740288041065202dc0e481f3060607e42458207008900760338485004a01ec20c802903ce1674034853506ca122c0108493099218b403883ff0e6a1cdc7dd8fe500ea1924334864500d6183c00e8f1280d73c6409b8f64804306141c48217004101a6220868920ee0e0a014c067004a01ec20c804900520004002804f036a01a41aa812907060ed40358d5f1e323be47b28f6d03a21442035c4510d4a0d32034c08d02d900a60338173004a01ec20c804902a60af40f983030916198c0148185071202a41da83cb0626140a014c0670702132423c810f00520a440be40258092019c03d8077004a01ac03f87330e6e1e4403490770972130c0198323068a0e7c1bf84630106191c2cd80fb039201547f284510bba01d42f48f5b0abe3c4a03acf630abe3c5a034c06700d606140438347006602042d883cd0c9e01d42d0811300d21892043c06700d6021c03a804d08720e0c181864f0c3a18942e4817a810f019c0418599011d01fe0338077004a01ac024807b00fe02040418599010e023e1c18389073e04a43448001000a023624580d0810f019c03b802500f6012403f806b0eb20202041c06700d60204041838120ee078c220812d073e122c3318479010e187c045c3970c62063a043c28b0bc2064a041c61d09da1b9a040c347069200cc1b287c30746108203fc06b018a01d40b980a5009a0154228879d080a10642498347069200cc16e840d0c9e18e403f874f0c4901fe1ee8201029d01567958f191df21d147b2404d878e0f3402a402580ee012400a806700f63d4403f804d0f3a1c4420c8f4f068e0d2401282dd06c613c41d8404d80fe01ec00a8f5100ce3d2c03b873b0e6e190c0408f4f1e420134117822b04520a2412182551d86020c0c7808703b207847888f4d0abe3f92043c23f018a062c0a786510c3e18dc2e4834706920d943e14083847e03140d2818b029e194430f85c9068e0d240f88365052e00e40b780ee809b019c03b801500f63d447a5807f01023d3c06286810e6e06442e785cd055e069421d863703163d343288fe50abe3c440fa804d055208ca040c7310a72104c790407f802a391203bc0150ad6012403d8067099a35646af8c8708a21b6438787371abe11443ce84050832124c1a483a3074a356c1c9855f1a9a01d40dd85990dcd01266a980490012331a024c067002a3cec6a9807b00923bb403b8f471e3e0a7403f8f0f015a141c20c81891e8101fe7a3832d0652038c02d81cb07163d041738f4280ef3c7c03380151e7601ac7a080491dda3d143a28f0f00ee01041998ec100e2098408687b31bdd01ae1d2854d0fce117c258863b04e20e0a024c07b002a3cec79f80670c5a013c3968f4100923d1c11d8f0f1e3e157c04640498ab6023478f4015802a011e6a9802b801e390a00ac07f00ce01ec04180850056022c1b68451012a020400a80470ba201243aa806b09f63bec29b840480d71d8c3ce8419004a023a024c33d1dcd011e015808300ce01ec6f3866b040a1d5439d838b1bd6190c1d485fd010d0056045808100d600546e882b51c1e180c2058e4d1ca20324024401581021dec05085db0146005405f8046814711440358df5018a012418c80a308321e74803842d017a37e2051c349004a0e2c0c38df8808f01ac15a80471d960eac02481fd02d202441e9832308c60d1a04ac02b0aca025404b877b0143353404dc00f1c79025e69b800f1c4d02562b0856500f611440338083010a00ac045836d0212128c33587330e6a1cc439d8fbf0d4614e432181f7010e11fc6a68e3d202a104c14480cb1e2d021e015808501060db405c85d1045e37e44b580cb010d022e7af8f3f01161594789877b0ba23bcc32d8df0811702046f885d11e261d5477982b51d8e02fc724402b80f6019c0158f5f01163cfa015c0850106019c03d802b1e8a3d042ae833d1dda023400b86591e1e354c04f815f1e8d023629490071e8a3b0403882550526180c2b987170bce16947a1402b810a01ec0418067011a00ac2338261012a19b4764409588a2006c12a82470c1a190c06b8121045208bc15d819110ee13d43408a3f148217a42f5854b0442031c28f402b88a2025404b8ef50cd61ccc3988fbf0a7207dc6f9809b0aca158478a8f670056392c2098f628137114433587331f7e07dc6f987350d46401c25187530aee3c541da8171060d025e32c82b51e2a03a46f94095802e157435a8081067a128404a8df91bce027c32c8dea812b157400b82b51df6027c773802b011f3bdc2ed8e26811b3d942ae83bd0b160cf46fb8ecd056a3be2045c66d1eb502160058c87001e3292005c00b0989020e2718f1f0106157479380830aca3c2c03d877b0ba23cac774865b1bd9020e033807b072601fe727800f1abd01ee0038d5700e7003c7234067800e010a030c0111ac100a61e880288097156c1344043835e004c37b81ae808307ec3418041011a0f440c28123002a010a020c051011a037c1e8818503f6))) (q (q (ReplayFast.packedGroup 6 0x16402b84370a6602cc1a383550716001c293803f1dce3bb41a8902f085900fe253803e8047015c2fe817e8043015c2fe817f005209340598057086e0d241ba838b09260164010803f000e008c773403f846200fc391402386fa3f442164021849a02cc0038ee900ae016412680b1016610dc1a4838b000e0dd42fe84e50996143c24980890262106c11887230e4e16ac36a8f0b1d7a008414f81e7022e0244011405980ae17f4098843702fe030c02d8749049a0d2416e80b300b1016e21b869f01ba015c2fe817f018604c438d80598c7e03e202bc007060216e201fc29d007d00be1bb802e80ab02cc25b816b2141014e026801a8007000c04c405180063f5a027c00302bd013600183bc8097000c1fa404980060b82022c0030ddd010600182e2807f000c147403d80061a4a01dc0031fc900e60018fb6806f000c1dc403580063f7a019c00300a2018a018cd5d001e3932017c2fd0bee0e82016c0030379009e001868e8047001c00dc01b1ba1007600186fc8037003c677400b85320192001c0070006006c0054003800e000c01180270ac200746b040278006001c0118d55003b003c3c240038006001c011801d0ab616e2001c0e3000500966ad80111e69008e0118025000600bc00040258006038c011c023000600940138029800e149a013c1a706ce00a2012c023000e000c664855d199e077c13e40238006009401380228053001c2ae801c804f077c33381f50c7a16442c240258006009c2c380030546009c0ec8029055a0a2401280071992330c2ae8ccf00a616bc1178ccd019a1614669822b19a2189c37085390d3900a63a58002804f0a8c3f240258006107c0ef8023800e00742ae85268007001c05085650006332400085650abe3d3405d8f3b1e960094798831505be3d3c7618e451ea2116c01140258aca1d0a011c3431e41000e050855f0ac6000c0028023004e0094665825d197d009601280291dd60bf4778402984ba181479940279eaa097477a4025827a0974381402399aa3d647b382fd0a41007600e8d5a8007000c002c3fb0001000e050855f0ac6000c00080051e6a05647b34005800a335417e8f38800b0ddc0d7400380061c0c050855f000a158c03040058a8e20842408004803b003c72540058cc20cd419f84eb097a0bb4327822d0885000e19a805d021202840018ccb19a602c46668cc30e3a197c65e40038ac6000c0c28703097a16e2001c3350a0a000c00985e48007004c001845b1c9d000e009814d00060014008801d07120ed440283530e121c343878531089e184403780d5012603dc133803b007a06741aa82111c910076249801d0e1a1a8c0e38e3e803b1b747244015871a08d471e400988463c32000c007002a149c012804900ce01ec000801d009e00a402b81530e5a01f418183a3050e243402f80090046009c22884d0804f00b40138cd302b63db2016cf5d1c923d842ad830c804f009c668815b1ed5009e2f48aa315ce0d743148cd48047333c7b28f5b1ec60d7422887968013019c00e804f0e5a0094014805702a60e8c181890d00be01ec000804906aa00242498389076a008c228834d0e1e3efc1a5868f004e3d6c7b18f670c161cfa013c55b09b5008e7af8cd31eca0cdc7b6400980ce009400e8029009e015c396815307460c0c486805f071600246af8f651ed23db417382c303a23c62004c02500f6019c00e8029009e015c396815307460c0c486805f00920d5433e848f00fa0004228802d0d6a00246678f5b1ec63b2413b85e9004e21bc0538023103500262ad800919a900b66ac8c871ac2056c6ad401d80020094033801d074a15343f383a107560e9c4048368803b0004012804900f6007477c8cbf1de63bd477d845102b5007600e84db0096134200ec02d199d00060338025009201ec0008347069200cc1b2838b07460e9414383cd05020c942d88029003a072c0e08031006a124c286850f0a1216841cb803700723d947258f6308a2042a01cc04b05ce3da201bcf6d1ec23d9c7b584510bd21acc570856915cd00d60e58185037600d42d08647006e3db47b08f671e363dac228873f0f2209aa01bc4a5006e3c647b283051ed100de228803e80633bdc77a82e71df500a61e6804f09760e2200ec06700020d1c0c78037006200e42aa832d004a01ec1a483a507460d9414085b100660f341aa82bf009200740c28389000a00a42d08647021e144c076807100aa010401f809680833cb47678e510d423daa01fc2f900963c52014c59b03fe0bec17f81770a3900761e684930a1a143c284837f0cfa11e402c82fb01de3b2475c8ecd00963b3a000c02500ce007402684390876000418183848003019c00e804d018a1064012804900f614bc000832d03261554117823f085242140c5826d0ca611e40f382f505fe00a424984bb08061cd439d8fbb0c86008411583af02ca04dc71e8f1b0bb23b9a014c389025601543ce87350e763eec321802104560ebc0b281371c7a04442ec8f1a80433cb478581991dd100062978067003a0314340804d08320094024807b0396008402d809d099e08fc0c6908106c216842868389070600041a0803e8043038c1d2854d0276185c1c182f106aa199413184930a1e100c399873b1f7e190c01080ed01ea041c1218191045e08a47968f0b0a223ba2010c07106a1) (ReplayFast.packedGroup 5 0x2c010801f0062003402c802d0c86149c015803d1e1e353400a85b9001e0012009c00b0056008c78a4011828a16e2004c02b0011002e00b800b004e00740158007005216e4009801d000e16e4015801102863532013c007035e0034015803b005a3f6c36a80110db6108c01b862d1a6d005e274800b803a00ac03082fd00160fdc00385270b72050c787400b800e018417e85270042014c00e800d002e007c2dc82fd0a4e00ac84a820f02863b9c005802d0c8218d471e401d803a001c010800d05be021200ec01d008a00ac2748007084600f409e401389a63c32006c007001a00ac0098d4d005e16e40ac8026805f00ac0098d4d004e00ac009800d003e00bc018811d1e2a0174773402780223c32011c03d1de9004e006836d00b600ac011802f004e00fc2dc825d009212f4023848108d2004c32783cd0855009e3958255095d008e0068023066a009c2dc805b00721cac7dd82551abe17fc7b240278092011c2408469002614ac1d94023801a016c01185b902b2097479a8d51019e017c7754023801a016c14d802b00721cac7dd82550046047401e8ef880473cd42be8d50801b015c015800d000e3534006802b000e026a006c0070a4e003402d8023004e3efc01e804b0036010402a8cc480831c840e6400d801a001c0158588801b00a400680070047008c0a185b8807f149c23785b88067004400381a28057001c00080331aa600ac019c0330a4e00fc025801a807f00fc0424033806602140738042806700cc6ab803300e500160028040809700140254059800a0382024c0050a8d011e0028820807f001403c4033808e00cc00285030e020212009c33f000100160028012803b001c0d74013800e01ec024801300c6392401f8e4f0062116c00f801d1c81004e010807b00b2003c00981af003e083a02cc08500b2004c007803d035e039c6a6405981660162024cf1f1c86004c797801f006208d47a2804900c7016c058800080c3001c042405f8532121a02ec29d08e600d4235405b800e140a02cc00f1a6d015666987a519990116003804500b2003c02a4059808a068c6a84045800e000400f868b083200c402c80211c8608d47a280451e7d016600080070c0a149c0298721010900fe01f8e3e80af001c023405580223902020ce4b00a601047078d07028a0c1c71e4041803e00c401fce491c9e116c0204023803e001c018802d007a0134069864300360a24011806d0cf6389a011c68b0aa201542188468804338fc0078d4e803f10dc02b85fd00b20084011871b071600fc003853303e202cc15b85271c7e3c2c774829f0462129c00f8a6c807f1c6c0118021088a)) (q (ReplayFast.packedGroup 2 0x14004800d000e001400580231e4d003600380050a0e353c01a8d0680130a6c14f8ee8800b001c01580a08007001c0058005004a00840068005001200640078059056a149c0e6800300a216e40e8809f1abd003e004800d05320ad40e64005804200340158059056a149c00980051dce34dc0278010800b) (ReplayFast.packedGroup 1 0x200cc00381af0006001c00285270036013402b4005803e002c0158149003e001c0ac85b90062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28054 : (runProg 6 (evenMask 217) (s28054,get4 s28054 0) p28054).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h70 h74 h82 h89 h114 h115 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u99 := (R u119 (R u115 (R u113 Z2613 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s28054 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4843,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1201,Z5573,Z1201,Z1201⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6420 u83 83),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3108,(R (R Z7122 u89 89) u116 116),Z3108,Z3108⟩⟩,⟨⟨Z343,Z5061,Z343,Z343⟩,⟨(R u96 Z1452 96),Z5748,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),(R (R Z6714 u70 70) u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3393,(R Z7252 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z599,Z5186,Z599,Z599⟩,⟨(R u96 Z1607 96),(R Z5887 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2408 48),(R Z6900 u70 70),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3619,(R (R Z7435 u89 89) u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5365,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1912,Z6140,Z1912,Z1912⟩,⟨Z2780,(R (R Z6987 u70 70) u89 89),Z2780,Z2780⟩,⟨Z3830,Z7681,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z4900,(R u2 Z156 2),(R u2 Z156 2)⟩,⟨(R u96 Z1244 96),Z5660,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2142,Z6476,Z2142,Z2142⟩,⟨(R Z3155 u117 117),(R Z7185 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z377,Z5083,Z377,Z377⟩,⟨Z1490,Z5775,Z1490,Z1490⟩,⟨Z2312,(R Z6748 u74 74),Z2312,Z2312⟩,⟨Z3443,(R Z7271 u74 74),Z3443,Z3443⟩⟩,⟨⟨Z659,Z5242,Z659,Z659⟩,⟨(R u96 Z1649 96),Z6004,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),(R (R Z6919 u70 70) u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3665,(R (R Z7580 u83 83) u89 89),Z3665,Z3665⟩⟩,⟨⟨Z999,Z5401,Z999,Z999⟩,⟨Z1953,(R (R Z6182 u74 74) u83 83),Z1953,Z1953⟩,⟨(R u119 (R Z2837 u117 117) 119),(R (R Z7006 u70 70) u99 99),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,⟨Z3861,(R (R Z7782 u99 99) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4940,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5695,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2185 u74 74),Z6541,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3207,(R (R Z7217 u74 74) u83 83),Z3207,Z3207⟩⟩,⟨⟨Z475,Z5133,Z475,Z475⟩,⟨(R u32 Z1523 32),Z5816,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2340,(R Z6787 u116 116),Z2340,Z2340⟩,⟨Z3506,(R (R Z7323 u83 83) u99 99),Z3506,Z3506⟩⟩,⟨⟨Z695,Z5267,Z695,Z695⟩,⟨Z1749,(R (R Z6052 u70 70) u83 83),Z1749,Z1749⟩,⟨(R u112 Z2483 112),(R Z6938 u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3710,(R (R Z7600 u83 83) u99 99),Z3710,Z3710⟩⟩,⟨⟨Z1082,Z5427,Z1082,Z1082⟩,⟨Z1992,(R Z6229 u74 74),Z1992,Z1992⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7028 u70 70),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u2 Z265 2),Z5029,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),Z5723,(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨(R (R Z2236 u99 99) u123 123),(R Z6632 u116 116),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7235 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z544,Z5155,Z544,Z544⟩,⟨(R u32 Z1574 32),Z5857,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2364 48),(R Z6842 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3553,Z7378,Z3553,Z3553⟩⟩,⟨⟨Z747,Z5306,Z747,Z747⟩,⟨Z1844,(R (R Z6094 u70 70) u123 123),Z1844,Z1844⟩,⟨(R u49 Z2698 49),(R (R Z6970 u70 70) u83 83),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3769,(R (R Z7622 u83 83) u116 116),Z3769,Z3769⟩⟩,⟨⟨(R u82 Z1134 82),Z5508,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u48 Z2045 48),(R Z6300 u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3022 u57 57),(R (R Z7051 u74 74) u123 123),(R Z3022 u57 57),(R Z3022 u57 57)⟩,Z4761⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4854,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u32 Z1210 32),Z5582,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2113,(R (R Z6428 u83 83) u116 116),Z2113,Z2113⟩,⟨Z3115,(R (R Z7143 u99 99) u123 123),Z3115,Z3115⟩⟩,⟨⟨Z348,Z5066,Z348,Z348⟩,⟨Z1466,Z5753,Z1466,Z1466⟩,⟨(R u112 Z2280 112),(R Z6719 u70 70),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3399,(R (R Z7257 u74 74) u99 99),Z3399,Z3399⟩⟩,⟨⟨Z618,Z5194,Z618,Z618⟩,⟨(R u32 Z1632 32),(R Z5953 u70 70),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2428 112),(R (R Z6905 u70 70) u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3642,Z7482,Z3642,Z3642⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5372,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1923 u97 97) u117 117),Z6144,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z6992 u70 70) u99 99),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3843,(R (R Z7698 u89 89) u99 99),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z161,Z4910,Z161,Z161⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5666,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2153,(R Z6496 u89 89),Z2153,Z2153⟩,⟨Z3163,(R Z7190 u74 74),Z3163,Z3163⟩⟩,⟨⟨(R Z403 u70 70),Z5096,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1507,Z5780,Z1507,Z1507⟩,⟨Z2318,(R (R Z6753 u74 74) u89 89),Z2318,Z2318⟩,⟨Z3449,(R (R Z7276 u74 74) u123 123),Z3449,Z3449⟩⟩,⟨⟨Z666,Z5252,Z666,Z666⟩,⟨(R u96 Z1653 96),(R Z6024 u123 123),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2471 48),(R (R Z6923 u70 70) u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3672,(R (R Z7585 u83 83) u89 89),Z3672,Z3672⟩⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z5408,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z1962,(R (R Z6190 u74 74) u89 89),Z1962,Z1962⟩,⟨(R Z2865 u55 55),(R (R Z7010 u70 70) u116 116),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4994,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1364,Z5702,Z1364,Z1364⟩,⟨Z2193,(R Z6564 u123 123),Z2193,Z2193⟩,⟨Z3234,(R (R (R Z7221 u74 74) u83 83) u116 116),Z3234,Z3234⟩⟩,⟨⟨(R Z482 u9 9),Z5140,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u32 Z1534 32),Z5833,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2344,(R Z6810 u83 83),Z2344,Z2344⟩,⟨Z3514,(R Z7327 u83 83),Z3514,Z3514⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5273,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z6064 u70 70),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6944 u70 70) u123 123),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3733,(R Z7605 u83 83),Z3733,Z3733⟩⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5459,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z2007,(R Z6241 u83 83),Z2007,Z2007⟩,⟨Z2991,(R Z7035 u70 70),Z2991,Z2991⟩,Z3885⟩⟩,⟨⟨⟨Z309,Z5038,Z309,Z309⟩,⟨(R u32 Z1420 32),Z5731,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2240 u99 99) u123 123),Z6652,(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3320,(R (R (R Z7239 u74 74) u89 89) u99 99),Z3320,Z3320⟩⟩,⟨⟨Z556,Z5166,Z556,Z556⟩,⟨(R u32 Z1578 32),Z5862,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),(R (R Z6884 u70 70) u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3560,(R (R Z7412 u83 83) u89 89),Z3560,Z3560⟩⟩,⟨⟨Z764,Z5335,Z764,Z764⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z6104 u74 74),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2736,(R Z6974 u70 70),Z2736,Z2736⟩,⟨Z3793,(R (R Z7630 u83 83) u123 123),Z3793,Z3793⟩⟩,⟨⟨Z1149,Z5531,Z1149,Z1149⟩,⟨(R u112 Z2058 112),Z6320,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3054,(R Z7071 u89 89),Z3054,Z3054⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4864,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u32 Z1221 32),Z5603,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2131 u97 97),(R Z6448 u83 83),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3125,(R Z7176 u74 74),Z3125,Z3125⟩⟩,⟨⟨Z352,Z5070,Z352,Z352⟩,⟨Z1476,Z5760,Z1476,Z1476⟩,⟨(R u112 Z2287 112),(R Z6723 u70 70),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3428,(R (R Z7262 u74 74) u99 99),Z3428,Z3428⟩⟩,⟨⟨Z634,Z5203,Z634,Z634⟩,⟨(R u32 Z1640 32),(R Z5962 u74 74),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2432 112),(R (R Z6909 u70 70) u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3649,(R Z7570 u83 83),Z3649,Z3649⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5378,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1931,Z6160,Z1931,Z1931⟩,⟨(R u119 (R u115 Z2820 115) 119),(R Z6996 u70 70),(R u119 (R u115 Z2820 115) 119),(R u119 (R u115 Z2820 115) 119)⟩,⟨Z3852,(R (R (R Z7703 u89 89) u99 99) u123 123),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z177,Z4921,Z177,Z177⟩,⟨Z1311,Z5679,Z1311,Z1311⟩,⟨Z2164,(R (R Z6510 u89 89) u116 116),Z2164,Z2164⟩,⟨Z3181,(R Z7194 u74 74),Z3181,Z3181⟩⟩,⟨⟨(R u65 Z447 65),Z5104,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1514 u89 89),Z5787,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2329,(R Z6757 u74 74),Z2329,Z2329⟩,⟨Z3456,(R (R Z7285 u74 74) u123 123),Z3456,Z3456⟩⟩,⟨⟨Z670,Z5258,Z670,Z670⟩,⟨(R u96 Z1657 96),(R (R Z6036 u70 70) u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2475 112),(R Z6929 u70 70),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3697,(R Z7589 u83 83),Z3697,Z3697⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5413,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1974 u70 70),(R Z6202 u74 74),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R Z2892 u116 116),(R Z7015 u70 70),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5001,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1374,Z5708,Z1374,Z1374⟩,⟨Z2203,(R (R Z6580 u99 99) u116 116),Z2203,Z2203⟩,⟨(R u119 Z3252 119),(R (R Z7226 u74 74) u83 83),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z522,Z5145,Z522,Z522⟩,⟨(R u96 Z1548 96),Z5839,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),(R Z6815 u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3522,Z7338,Z3522,Z3522⟩⟩,⟨⟨Z737,Z5287,Z737,Z737⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6073 u70 70),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2648,(R (R Z6961 u70 70) u83 83),Z2648,Z2648⟩,⟨Z3759,(R (R Z7610 u83 83) u123 123),Z3759,Z3759⟩⟩,⟨⟨Z1105,Z5480,Z1105,Z1105⟩,⟨(R u119 Z2019 119),(R Z6252 u89 89),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7040 u74 74) u83 83),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z4741⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5045,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1430 32),Z5740,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2247 48),(R Z6672 u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3331,(R (R Z7243 u74 74) u89 89),Z3331,Z3331⟩⟩,⟨⟨Z562,Z5173,Z562,Z562⟩,⟨(R u32 Z1582 32),Z5867,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2388 112),(R (R Z6890 u70 70) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3579,(R Z7416 u83 83),Z3579,Z3579⟩⟩,⟨⟨Z771,Z5339,Z771,Z771⟩,⟨Z1885,(R Z6118 u83 83),Z1885,Z1885⟩,⟨Z2754,(R Z6979 u70 70),Z2754,Z2754⟩,⟨Z3800,(R (R Z7634 u89 89) u99 99),Z3800,Z3800⟩⟩,⟨⟨(R Z1173 u55 55),Z5540,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2070 112),(R Z6344 u123 123),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3075,(R (R Z7101 u83 83) u116 116),Z3075,Z3075⟩,Z4789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u96 Z1236 96),Z5653,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2136,(R Z6460 u99 99),Z2136,Z2136⟩,⟨Z3134,(R Z7180 u74 74),Z3134,Z3134⟩⟩,⟨⟨Z357,Z5078,Z357,Z357⟩,⟨Z1483,Z5766,Z1483,Z1483⟩,⟨Z2302,(R Z6728 u70 70),Z2302,Z2302⟩,⟨Z3434,(R (R Z7266 u74 74) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z654,Z5217,Z654,Z654⟩,⟨(R u96 Z1645 96),(R Z5988 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),(R (R Z6914 u70 70) u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3656,(R (R Z7576 u83 83) u123 123),Z3656,Z3656⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5393,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1943,(R Z6170 u74 74),Z1943,Z1943⟩,⟨(R u119 (R u115 Z2830 115) 119),(R (R Z7001 u70 70) u99 99),(R u119 (R u115 Z2830 115) 119),(R u119 (R u115 Z2830 115) 119)⟩,⟨Z3857,(R Z7726 u89 89),Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z187,Z4931,Z187,Z187⟩,⟨Z1330,Z5687,Z1330,Z1330⟩,⟨Z2176,(R (R Z6528 u89 89) u123 123),Z2176,Z2176⟩,⟨Z3191,(R (R Z7200 u74 74) u123 123),Z3191,Z3191⟩⟩,⟨⟨Z471,Z5116,Z471,Z471⟩,⟨(R Z1518 u89 89),Z5808,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2335,(R (R Z6762 u74 74) u123 123),Z2335,Z2335⟩,⟨Z3498,(R Z7294 u83 83),Z3498,Z3498⟩⟩,⟨⟨Z679,Z5263,Z679,Z679⟩,⟨(R u2 Z1725 2),(R Z6044 u70 70),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u112 Z2479 112),(R Z6934 u70 70),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3704,(R Z7596 u83 83),Z3704,Z3704⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5417,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1981,(R (R Z6212 u74 74) u116 116),Z1981,Z1981⟩,⟨Z2962,(R (R Z7020 u70 70) u123 123),Z2962,Z2962⟩,Z3877⟩⟩,⟨⟨⟨Z261,Z5015,Z261,Z261⟩,⟨Z1385,Z5714,Z1385,Z1385⟩,⟨Z2208,(R Z6608 u116 116),Z2208,Z2208⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7230 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5150,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z5849,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),(R Z6829 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3531,(R (R Z7347 u89 89) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z741,Z5301,Z741,Z741⟩,⟨Z1821,(R (R Z6080 u70 70) u116 116),Z1821,Z1821⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z6965 u70 70) u83 83) u116 116),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3763,(R Z7617 u83 83),Z3763,Z3763⟩⟩,⟨⟨(R u82 Z1122 82),Z5496,(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨(R u48 Z2035 48),(R Z6272 u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3009,(R Z7045 u74 74),Z3009,Z3009⟩,Z4751⟩⟩,⟨⟨⟨Z336,Z5056,Z336,Z336⟩,⟨(R u96 Z1444 96),Z5744,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),(R Z6704 u123 123),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3339,(R (R Z7248 u74 74) u99 99),Z3339,Z3339⟩⟩,⟨⟨Z567,Z5182,Z567,Z567⟩,⟨(R u96 Z1602 96),Z5871,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2404 48),(R Z6894 u70 70),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3615,(R (R Z7421 u83 83) u123 123),Z3615,Z3615⟩⟩,⟨⟨Z775,Z5359,Z775,Z775⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6128 u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2759 u50 50),(R (R (R Z6983 u70 70) u89 89) u99 99),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3823,(R (R Z7641 u89 89) u123 123),Z3823,Z3823⟩⟩,⟨⟨(R u119 Z1189 119),Z5547,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u112 Z2076 112),(R (R Z6408 u83 83) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3101 u123 123),(R Z7106 u83 83),(R Z3101 u123 123),(R Z3101 u123 123)⟩,Z4808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4846,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1203 32),Z5574,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6424 u83 83),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3109,(R Z7128 u99 99),Z3109,Z3109⟩⟩,⟨⟨Z344,Z5062,Z344,Z344⟩,⟨(R u96 Z1456 96),Z5749,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2273 112),(R Z6715 u70 70),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3394,(R Z7254 u74 74),Z3394,Z3394⟩⟩,⟨⟨(R Z614 u74 74),Z5188,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1608 96),(R Z5930 u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2409 48),(R (R Z6901 u70 70) u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3620,(R Z7439 u89 89),Z3620,Z3620⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5368,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6141,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z6989 u70 70) u89 89),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3831,(R (R Z7688 u89 89) u99 99),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z158,Z4903,Z158,Z158⟩,⟨(R u96 Z1245 96),Z5661,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2144,Z6484,Z2144,Z2144⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7186 u74 74) u123 123),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z378,Z5086,Z378,Z378⟩,⟨Z1501,Z5776,Z1501,Z1501⟩,⟨Z2313,(R Z6749 u74 74),Z2313,Z2313⟩,⟨Z3445,(R (R Z7272 u74 74) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z660,Z5247,Z660,Z660⟩,⟨(R u96 Z1650 96),(R Z6008 u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2458 48),(R Z6920 u70 70),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3666,(R (R Z7581 u83 83) u89 89),Z3666,Z3666⟩⟩,⟨⟨(R Z1015 u18 18),Z5404,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1955,(R (R Z6184 u74 74) u83 83),Z1955,Z1955⟩,⟨Z2840,(R (R (R Z7007 u70 70) u99 99) u123 123),Z2840,Z2840⟩,⟨Z3862,(R (R Z7789 u99 99) u123 123),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z192,Z4946,Z192,Z192⟩,⟨Z1360,Z5696,Z1360,Z1360⟩,⟨(R Z2188 u74 74),Z6543,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3208,(R (R (R Z7218 u74 74) u83 83) u99 99),Z3208,Z3208⟩⟩,⟨⟨(R u2 Z477 2),Z5137,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u32 Z1531 32),Z5817,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2341,(R (R Z6807 u83 83) u89 89),Z2341,Z2341⟩,⟨Z3509,(R Z7324 u83 83),Z3509,Z3509⟩⟩,⟨⟨Z697,Z5269,Z697,Z697⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6056 u70 70),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2484 112),(R Z6939 u70 70),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3713,(R (R Z7602 u83 83) u99 99),Z3713,Z3713⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5429,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1995,(R Z6230 u74 74),Z1995,Z1995⟩,⟨Z2984,(R (R Z7029 u70 70) u123 123),Z2984,Z2984⟩,Z3882⟩⟩,⟨⟨⟨Z267,Z5030,Z267,Z267⟩,⟨(R (R Z1411 u83 83) u123 123),Z5727,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R Z2237 u99 99),Z6636,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7236 u74 74) u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z545,Z5157,Z545,Z545⟩,⟨(R u32 Z1575 32),Z5858,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2375 112),(R Z6851 u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3555,(R Z7390 u123 123),Z3555,Z3555⟩⟩,⟨⟨Z748,Z5309,Z748,Z748⟩,⟨Z1857,(R Z6098 u70 70),Z1857,Z1857⟩,⟨(R u49 Z2699 49),(R (R Z6971 u70 70) u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3771,(R Z7624 u83 83),Z3771,Z3771⟩⟩,⟨⟨(R u82 Z1139 82),Z5521,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u48 Z2047 48),Z6304,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7052 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4860,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u32 Z1215 32),Z5583,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2116,(R Z6432 u83 83),Z2116,Z2116⟩,⟨Z3119,(R Z7152 u116 116),Z3119,Z3119⟩⟩,⟨⟨Z349,Z5067,Z349,Z349⟩,⟨Z1471,Z5756,Z1471,Z1471⟩,⟨(R u112 Z2281 112),(R (R Z6720 u70 70) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3417,(R (R Z7258 u74 74) u99 99),Z3417,Z3417⟩⟩,⟨⟨Z621,Z5196,Z621,Z621⟩,⟨(R u32 Z1633 32),(R Z5954 u70 70),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2429 112),(R (R (R Z6906 u70 70) u74 74) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3644,(R (R Z7567 u83 83) u89 89),Z3644,Z3644⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5374,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1924,(R Z6146 u116 116),Z1924,Z1924⟩,⟨(R Z2786 u114 114),(R Z6993 u70 70),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3847,(R (R (R Z7699 u89 89) u99 99) u116 116),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z173,Z4914,Z173,Z173⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5668,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2156,(R (R Z6500 u89 89) u99 99),Z2156,Z2156⟩,⟨Z3176,(R (R Z7191 u74 74) u89 89),Z3176,Z3176⟩⟩,⟨⟨Z404,Z5097,Z404,Z404⟩,⟨Z1508,Z5784,Z1508,Z1508⟩,⟨Z2319,(R Z6754 u74 74),Z2319,Z2319⟩,⟨Z3452,(R Z7277 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z667,Z5253,Z667,Z667⟩,⟨(R u96 Z1654 96),(R Z6032 u70 70),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2472 112),(R Z6924 u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3675,(R (R (R Z7586 u83 83) u89 89) u123 123),Z3675,Z3675⟩⟩,⟨⟨Z1042,Z5409,Z1042,Z1042⟩,⟨Z1967,(R Z6194 u74 74),Z1967,Z1967⟩,⟨Z2866,(R Z7011 u70 70),Z2866,Z2866⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4996,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1371,Z5704,Z1371,Z1371⟩,⟨Z2197,Z6566,Z2197,Z2197⟩,⟨(R Z3235 u55 55),(R (R Z7222 u74 74) u83 83),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z512,Z5141,Z512,Z512⟩,⟨(R u32 Z1535 32),Z5834,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2345,(R Z6811 u83 83),Z2345,Z2345⟩,⟨Z3515,(R Z7329 u83 83),Z3515,Z3515⟩⟩,⟨⟨Z724,Z5274,Z724,Z724⟩,⟨Z1770,(R (R Z6066 u70 70) u99 99),Z1770,Z1770⟩,⟨Z2645,(R Z6945 u70 70),Z2645,Z2645⟩,⟨Z3735,(R (R Z7606 u83 83) u116 116),Z3735,Z3735⟩⟩,⟨⟨Z1095,Z5462,Z1095,Z1095⟩,⟨(R u119 Z2013 119),(R Z6243 u83 83),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7036 u70 70) u123 123),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z3886⟩⟩,⟨⟨⟨Z310,Z5040,Z310,Z310⟩,⟨(R u32 Z1424 32),Z5732,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2241 u99 99) u123 123),(R Z6656 u116 116),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3322,(R (R Z7240 u74 74) u89 89),Z3322,Z3322⟩⟩,⟨⟨Z559,Z5167,Z559,Z559⟩,⟨(R u32 Z1579 32),Z5863,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2385 112),(R Z6885 u70 70),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3561,(R Z7413 u83 83),Z3561,Z3561⟩⟩,⟨⟨Z765,Z5336,Z765,Z765⟩,⟨(R Z1870 u116 116),Z6108,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2748,(R Z6975 u70 70),Z2748,Z2748⟩,⟨Z3794,(R Z7631 u83 83),Z3794,Z3794⟩⟩,⟨⟨Z1159,Z5533,Z1159,Z1159⟩,⟨(R u112 Z2061 112),(R Z6328 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3060,(R Z7095 u83 83),Z3060,Z3060⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4865,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u96 Z1229 96),Z5624,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6450 u89 89),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R Z3126 u57 57),(R (R Z7177 u74 74) u89 89),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z353,Z5071,Z353,Z353⟩,⟨Z1477,Z5761,Z1477,Z1477⟩,⟨Z2295,(R Z6724 u70 70),Z2295,Z2295⟩,⟨Z3430,(R (R (R Z7263 u74 74) u99 99) u123 123),Z3430,Z3430⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5208,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1642 32),(R Z5964 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2433 112),(R (R Z6910 u70 70) u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3651,(R (R Z7572 u83 83) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5380,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1932,(R Z6162 u123 123),Z1932,Z1932⟩,⟨(R u119 Z2821 119),(R Z6998 u70 70),(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3854,(R (R Z7704 u89 89) u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z184,Z4926,Z184,Z184⟩,⟨Z1314,Z5681,Z1314,Z1314⟩,⟨Z2167,(R (R Z6512 u89 89) u116 116),Z2167,Z2167⟩,⟨Z3182,(R Z7195 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z450 65),Z5109,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1515 u89 89),Z5788,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2332,(R (R Z6758 u74 74) u116 116),Z2332,Z2332⟩,⟨Z3460,(R Z7286 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z676,Z5259,Z676,Z676⟩,⟨(R u96 Z1658 96),(R Z6038 u70 70),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2476 112),(R (R Z6930 u70 70) u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3699,(R Z7590 u83 83),Z3699,Z3699⟩⟩,⟨⟨(R Z1064 u17 17),Z5414,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R Z1976 u70 70),(R Z6204 u74 74),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2946,(R (R Z7016 u70 70) u116 116),Z2946,Z2946⟩,Z3874⟩⟩,⟨⟨⟨(R Z244 u70 70),Z5007,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1375,Z5711,Z1375,Z1375⟩,⟨Z2204,(R Z6584 u99 99),Z2204,Z2204⟩,⟨(R u119 Z3257 119),(R (R Z7227 u74 74) u89 89),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z531,Z5146,Z531,Z531⟩,⟨(R u96 Z1549 96),Z5841,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),(R (R Z6816 u83 83) u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3524,Z7342,Z3524,Z3524⟩⟩,⟨⟨Z738,Z5292,Z738,Z738⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6074 u70 70),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z6962 u70 70) u83 83) u99 99),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3760,(R Z7611 u83 83),Z3760,Z3760⟩⟩,⟨⟨(R Z1116 u18 18),Z5483,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨(R u119 Z2023 119),(R Z6260 u99 99),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2998 u114 114),(R (R Z7042 u74 74) u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4743⟩⟩,⟨⟨⟨Z329,Z5046,Z329,Z329⟩,⟨(R u32 Z1431 32),Z5741,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),(R Z6682 u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3333,(R (R Z7245 u74 74) u89 89),Z3333,Z3333⟩⟩,⟨⟨Z563,Z5174,Z563,Z563⟩,⟨(R u96 Z1599 96),Z5868,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2389 112),(R Z6891 u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3595,(R (R Z7417 u83 83) u116 116),Z3595,Z3595⟩⟩,⟨⟨Z772,Z5352,Z772,Z772⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6119 u83 83),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z2755 u50 50),(R (R Z6980 u70 70) u123 123),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3810,(R Z7635 u89 89),Z3810,Z3810⟩⟩,⟨⟨Z1177,Z5541,Z1177,Z1177⟩,⟨(R u112 Z2071 112),Z6348,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3077,(R Z7102 u83 83),Z3077,Z3077⟩,Z4791⟩⟩⟩,⟨⟨⟨⟨Z141,Z4891,Z141,Z141⟩,⟨(R u96 Z1238 96),Z5657,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2138,Z6464,Z2138,Z2138⟩,⟨Z3147,(R Z7181 u74 74),Z3147,Z3147⟩⟩,⟨⟨Z359,Z5080,Z359,Z359⟩,⟨Z1484,Z5768,Z1484,Z1484⟩,⟨Z2305,(R (R Z6729 u70 70) u123 123),Z2305,Z2305⟩,⟨Z3436,(R Z7267 u74 74),Z3436,Z3436⟩⟩,⟨⟨Z656,Z5224,Z656,Z656⟩,⟨(R u96 Z1646 96),Z5990,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z6915 u70 70) u74 74) u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3658,(R Z7577 u83 83),Z3658,Z3658⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5394,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1948,(R Z6172 u74 74),Z1948,Z1948⟩,⟨(R u119 (R u115 Z2831 115) 119),(R (R Z7002 u70 70) u99 99),(R u119 (R u115 Z2831 115) 119),(R u119 (R u115 Z2831 115) 119)⟩,⟨Z3858,(R Z7734 u99 99),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4932,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1333 u18 18),Z5692,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2179,(R Z6532 u89 89),Z2179,Z2179⟩,⟨Z3192,(R Z7201 u74 74),Z3192,Z3192⟩⟩,⟨⟨Z472,Z5122,Z472,Z472⟩,⟨(R u32 Z1520 32),Z5809,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2336,(R Z6763 u74 74),Z2336,Z2336⟩,⟨Z3500,(R Z7305 u123 123),Z3500,Z3500⟩⟩,⟨⟨Z680,Z5264,Z680,Z680⟩,⟨(R u2 Z1727 2),(R (R Z6049 u70 70) u83 83),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u112 Z2480 112),(R (R Z6935 u70 70) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3706,(R (R Z7597 u83 83) u99 99),Z3706,Z3706⟩⟩,⟨⟨Z1070,Z5420,Z1070,Z1070⟩,⟨Z1984,(R Z6224 u74 74),Z1984,Z1984⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7021 u70 70),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3878⟩⟩,⟨⟨⟨Z262,Z5017,Z262,Z262⟩,⟨(R (R Z1407 u83 83) u89 89),Z5717,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2209,Z6612,Z2209,Z2209⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7231 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z539,Z5151,Z539,Z539⟩,⟨(R u96 Z1559 96),Z5852,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),(R (R Z6833 u89 89) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3533,(R Z7353 u99 99),Z3533,Z3533⟩⟩,⟨⟨Z742,Z5303,Z742,Z742⟩,⟨Z1824,(R Z6084 u70 70),Z1824,Z1824⟩,⟨(R u49 Z2686 49),(R (R Z6966 u70 70) u83 83),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3764,(R (R Z7618 u83 83) u116 116),Z3764,Z3764⟩⟩,⟨⟨Z1125,Z5497,Z1125,Z1125⟩,⟨(R u48 Z2038 48),(R Z6288 u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3018,(R Z7046 u74 74),Z3018,Z3018⟩,Z4752⟩⟩,⟨⟨⟨Z340,Z5058,Z340,Z340⟩,⟨(R u96 Z1446 96),Z5745,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2259 48),Z6708,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3341,(R Z7249 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z588,Z5183,Z588,Z588⟩,⟨(R u96 Z1603 96),Z5872,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),(R (R Z6895 u70 70) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3616,(R Z7422 u83 83),Z3616,Z3616⟩⟩,⟨⟨Z777,Z5360,Z777,Z777⟩,⟨Z1899,Z6132,Z1899,Z1899⟩,⟨Z2774,(R (R Z6984 u70 70) u89 89),Z2774,Z2774⟩,⟨Z3826,(R Z7642 u89 89),Z3826,Z3826⟩⟩,⟨⟨(R u119 Z1190 119),Z5548,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2083,(R (R Z6413 u83 83) u99 99),Z2083,Z2083⟩,⟨(R (R Z3103 u116 116) u123 123),(R Z7107 u89 89),(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩,Z4812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4848,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1206 32),Z5576,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6425 u83 83) u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3113,Z7130,Z3113,Z3113⟩⟩,⟨⟨Z346,Z5064,Z346,Z346⟩,⟨(R u96 Z1457 96),Z5751,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),(R Z6716 u70 70),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3395,(R (R Z7255 u74 74) u123 123),Z3395,Z3395⟩⟩,⟨⟨Z616,Z5189,Z616,Z616⟩,⟨(R u32 Z1628 32),(R Z5946 u123 123),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2410 48),(R (R Z6902 u70 70) u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3632,(R Z7444 u99 99),Z3632,Z3632⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5369,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1920 u97 97) u117 117),Z6142,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R (R Z6990 u70 70) u89 89) u123 123),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3832,(R Z7690 u89 89),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z159,Z4904,Z159,Z159⟩,⟨(R u96 Z1247 96),Z5662,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2145,(R Z6488 u123 123),Z2145,Z2145⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7187 u74 74),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z379,Z5091,Z379,Z379⟩,⟨Z1502,Z5777,Z1502,Z1502⟩,⟨Z2314,(R (R Z6751 u74 74) u83 83),Z2314,Z2314⟩,⟨Z3446,(R Z7273 u74 74),Z3446,Z3446⟩⟩,⟨⟨Z663,Z5248,Z663,Z663⟩,⟨(R u96 Z1651 96),Z6012,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2462 48),(R (R Z6921 u70 70) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3668,(R (R (R Z7582 u83 83) u89 89) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u82 Z1027 82),Z5405,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1956,(R Z6186 u74 74),Z1956,Z1956⟩,⟨Z2853,(R (R Z7008 u70 70) u99 99),Z2853,Z2853⟩,⟨Z3863,Z7811,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4960,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1362,Z5699,Z1362,Z1362⟩,⟨Z2189,(R Z6548 u116 116),Z2189,Z2189⟩,⟨Z3210,(R (R Z7219 u74 74) u83 83),Z3210,Z3210⟩⟩,⟨⟨Z478,Z5138,Z478,Z478⟩,⟨(R u32 Z1532 32),Z5819,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2342,(R Z6808 u83 83),Z2342,Z2342⟩,⟨Z3510,(R Z7325 u83 83),Z3510,Z3510⟩⟩,⟨⟨(R Z720 u74 74),Z5270,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z6060 u70 70) u89 89),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2485 112),(R (R Z6940 u70 70) u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3715,(R (R (R Z7603 u83 83) u99 99) u123 123),Z3715,Z3715⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5453,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R Z2002 u55 55),(R Z6231 u74 74),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2985,(R Z7030 u70 70),Z2985,Z2985⟩,Z3883⟩⟩,⟨⟨⟨Z300,Z5032,Z300,Z300⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),Z5729,(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨(R Z2238 u123 123),Z6644,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7237 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z548,Z5160,Z548,Z548⟩,⟨(R u32 Z1576 32),Z5859,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2376 112),(R Z6863 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3557,Z7391,Z3557,Z3557⟩⟩,⟨⟨Z749,Z5312,Z749,Z749⟩,⟨Z1859,(R Z6100 u70 70),Z1859,Z1859⟩,⟨(R u49 Z2700 49),(R Z6972 u70 70),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3773,(R (R Z7625 u83 83) u123 123),Z3773,Z3773⟩⟩,⟨⟨(R Z1145 u70 70),Z5526,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u48 Z2048 48),(R Z6308 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7057 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4767⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4861,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u32 Z1218 32),Z5585,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2122,(R Z6440 u83 83),Z2122,Z2122⟩,⟨Z3120,(R Z7173 u74 74),Z3120,Z3120⟩⟩,⟨⟨Z350,Z5068,Z350,Z350⟩,⟨Z1472,Z5757,Z1472,Z1472⟩,⟨(R u112 Z2285 112),(R Z6721 u70 70),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3424,(R (R (R Z7259 u74 74) u99 99) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z622,Z5198,Z622,Z622⟩,⟨(R u32 Z1636 32),(R Z5956 u70 70),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2430 112),(R (R Z6907 u70 70) u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3645,(R Z7568 u83 83),Z3645,Z3645⟩⟩,⟨⟨(R u82 Z920 82),Z5376,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1927,(R Z6148 u116 116),Z1927,Z1927⟩,⟨(R u119 (R u115 Z2818 115) 119),(R Z6994 u70 70),(R u119 (R u115 Z2818 115) 119),(R u119 (R u115 Z2818 115) 119)⟩,⟨Z3848,(R (R Z7700 u89 89) u99 99),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z174,Z4915,Z174,Z174⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5669,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2159,(R Z6504 u89 89),Z2159,Z2159⟩,⟨Z3179,(R Z7192 u74 74),Z3179,Z3179⟩⟩,⟨⟨(R Z405 u70 70),Z5100,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1512,Z5785,Z1512,Z1512⟩,⟨Z2326,(R (R Z6755 u74 74) u99 99),Z2326,Z2326⟩,⟨Z3454,(R (R Z7278 u74 74) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z668,Z5255,Z668,Z668⟩,⟨(R u96 Z1655 96),(R (R Z6033 u70 70) u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2473 112),(R Z6925 u70 70),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3677,(R (R Z7587 u83 83) u89 89),Z3677,Z3677⟩⟩,⟨⟨Z1044,Z5411,Z1044,Z1044⟩,⟨Z1971,(R (R Z6198 u74 74) u99 99),Z1971,Z1971⟩,⟨(R u119 Z2869 119),(R Z7013 u70 70),(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z3869⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4999,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1372,Z5706,Z1372,Z1372⟩,⟨Z2201,(R Z6572 u99 99),Z2201,Z2201⟩,⟨(R Z3236 u55 55),(R (R Z7224 u74 74) u83 83),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z518,Z5143,Z518,Z518⟩,⟨(R u96 Z1546 96),Z5836,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2346,(R (R Z6812 u83 83) u116 116),Z2346,Z2346⟩,⟨Z3519,(R (R Z7330 u83 83) u123 123),Z3519,Z3519⟩⟩,⟨⟨Z735,Z5277,Z735,Z735⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z6068 u70 70) u99 99),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2646,(R (R Z6959 u70 70) u83 83),Z2646,Z2646⟩,⟨Z3756,(R Z7607 u83 83),Z3756,Z3756⟩⟩,⟨⟨Z1099,Z5464,Z1099,Z1099⟩,⟨(R u119 Z2017 119),(R Z6244 u83 83),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7037 u74 74),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z4733⟩⟩,⟨⟨⟨Z320,Z5043,Z320,Z320⟩,⟨(R u32 Z1425 32),Z5733,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2242,(R Z6664 u116 116),Z2242,Z2242⟩,⟨Z3326,(R (R Z7241 u74 74) u89 89),Z3326,Z3326⟩⟩,⟨⟨Z560,Z5168,Z560,Z560⟩,⟨(R u32 Z1580 32),Z5865,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2386 112),(R Z6886 u70 70),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3564,(R (R Z7414 u83 83) u99 99),Z3564,Z3564⟩⟩,⟨⟨Z768,Z5337,Z768,Z768⟩,⟨Z1871,Z6112,Z1871,Z1871⟩,⟨Z2749,(R (R Z6976 u70 70) u116 116),Z2749,Z2749⟩,⟨Z3797,(R (R Z7632 u83 83) u123 123),Z3797,Z3797⟩⟩,⟨⟨Z1160,Z5537,Z1160,Z1160⟩,⟨(R u112 Z2065 112),Z6332,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3061,(R (R Z7096 u83 83) u89 89),Z3061,Z3061⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4871,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 Z1232 96),Z5649,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6452 u89 89),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R Z3130 u57 57),(R Z7178 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z354,Z5072,Z354,Z354⟩,⟨Z1480,Z5764,Z1480,Z1480⟩,⟨Z2300,(R (R Z6725 u70 70) u116 116),Z2300,Z2300⟩,⟨Z3432,(R (R Z7264 u74 74) u99 99),Z3432,Z3432⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5211,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1643 96),Z5972,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z6911 u70 70) u74 74) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3652,(R Z7573 u83 83),Z3652,Z3652⟩⟩,⟨⟨Z941,Z5381,Z941,Z941⟩,⟨Z1934,(R Z6164 u123 123),Z1934,Z1934⟩,⟨(R u119 Z2822 119),(R (R Z6999 u70 70) u123 123),(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3855,(R Z7707 u89 89),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z185,Z4927,Z185,Z185⟩,⟨Z1317,Z5683,Z1317,Z1317⟩,⟨Z2168,(R Z6516 u89 89),Z2168,Z2168⟩,⟨Z3184,(R Z7197 u74 74),Z3184,Z3184⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5110,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1516,Z5791,Z1516,Z1516⟩,⟨Z2333,(R Z6759 u74 74),Z2333,Z2333⟩,⟨Z3462,(R (R Z7290 u74 74) u123 123),Z3462,Z3462⟩⟩,⟨⟨Z677,Z5260,Z677,Z677⟩,⟨Z1712,(R Z6040 u70 70),Z1712,Z1712⟩,⟨(R u112 Z2477 112),(R Z6931 u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3701,(R Z7592 u83 83),Z3701,Z3701⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5415,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1977,(R Z6206 u74 74),Z1977,Z1977⟩,⟨Z2958,(R Z7017 u70 70),Z2958,Z2958⟩,Z3875⟩⟩,⟨⟨⟨(R u2 Z258 2),Z5013,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1376,Z5712,Z1376,Z1376⟩,⟨Z2205,(R (R Z6596 u99 99) u123 123),Z2205,Z2205⟩,⟨(R Z3260 u123 123),(R Z7228 u74 74),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5147,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),Z5842,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),(R Z6817 u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3525,(R Z7343 u89 89),Z3525,Z3525⟩⟩,⟨⟨Z739,Z5293,Z739,Z739⟩,⟨Z1818,(R Z6076 u70 70),Z1818,Z1818⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6963 u70 70) u83 83),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3761,(R Z7613 u83 83),Z3761,Z3761⟩⟩,⟨⟨Z1119,Z5485,Z1119,Z1119⟩,⟨(R Z2025 u99 99),Z6264,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z3005,(R Z7043 u74 74),Z3005,Z3005⟩,Z4745⟩⟩,⟨⟨⟨Z330,Z5052,Z330,Z330⟩,⟨(R u32 Z1432 32),Z5742,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2253 48),(R Z6684 u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3335,(R (R (R Z7246 u74 74) u89 89) u123 123),Z3335,Z3335⟩⟩,⟨⟨Z564,Z5179,Z564,Z564⟩,⟨(R u96 Z1600 96),Z5869,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),(R (R Z6892 u70 70) u99 99),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3613,(R Z7418 u83 83),Z3613,Z3613⟩⟩,⟨⟨Z773,Z5353,Z773,Z773⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6120 u83 83),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R Z2756 u50 50),(R Z6981 u70 70),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3813,(R Z7636 u89 89),Z3813,Z3813⟩⟩,⟨⟨(R u119 Z1178 119),Z5543,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u112 Z2073 112),(R Z6402 u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3078,(R Z7104 u83 83),Z3078,Z3078⟩,Z4793⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4892,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u96 Z1241 96),Z5658,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2139,Z6468,Z2139,Z2139⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7182 u74 74) u116 116),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z366,Z5081,Z366,Z366⟩,⟨Z1485,Z5770,Z1485,Z1485⟩,⟨Z2306,(R Z6730 u70 70),Z2306,Z2306⟩,⟨Z3437,(R Z7269 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z657,Z5225,Z657,Z657⟩,⟨(R u96 Z1647 96),(R Z5996 u99 99),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2453,(R (R Z6916 u70 70) u74 74),Z2453,Z2453⟩,⟨Z3660,(R (R Z7578 u83 83) u89 89),Z3660,Z3660⟩⟩,⟨⟨Z989,Z5395,Z989,Z989⟩,⟨Z1950,(R Z6174 u74 74),Z1950,Z1950⟩,⟨(R u119 (R u115 Z2832 115) 119),(R (R (R Z7003 u70 70) u99 99) u116 116),(R u119 (R u115 Z2832 115) 119),(R u119 (R u115 Z2832 115) 119)⟩,⟨Z3859,(R Z7752 u123 123),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4935,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u82 Z1348 82),Z5693,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2183,(R Z6533 u99 99),Z2183,Z2183⟩,⟨Z3193,(R (R Z7215 u74 74) u83 83),Z3193,Z3193⟩⟩,⟨⟨(R u2 Z473 2),Z5127,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u32 Z1521 32),Z5813,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2338,(R Z6766 u83 83),Z2338,Z2338⟩,⟨Z3503,(R (R Z7321 u83 83) u89 89),Z3503,Z3503⟩⟩,⟨⟨Z690,Z5265,Z690,Z690⟩,⟨(R u2 Z1730 2),(R (R Z6050 u70 70) u83 83),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u112 Z2481 112),(R Z6936 u70 70),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3707,(R (R Z7598 u83 83) u99 99),Z3707,Z3707⟩⟩,⟨⟨Z1071,Z5422,Z1071,Z1071⟩,⟨Z1988,(R (R Z6226 u74 74) u123 123),Z1988,Z1988⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7022 u70 70) u116 116),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3879⟩⟩,⟨⟨⟨Z263,Z5019,Z263,Z263⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),Z5720,(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨Z2212,(R Z6624 u123 123),Z2212,Z2212⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7232 u74 74) u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z541,Z5152,Z541,Z541⟩,⟨(R u96 Z1560 96),Z5855,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),(R Z6834 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3536,Z7355,Z3536,Z3536⟩⟩,⟨⟨Z745,Z5304,Z745,Z745⟩,⟨Z1828,(R Z6090 u70 70),Z1828,Z1828⟩,⟨(R u49 Z2687 49),(R (R Z6968 u70 70) u83 83),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3765,(R (R Z7620 u83 83) u116 116),Z3765,Z3765⟩⟩,⟨⟨(R u82 Z1126 82),Z5501,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨(R u48 Z2039 48),(R Z6297 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7048 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4757⟩⟩,⟨⟨⟨Z341,Z5059,Z341,Z341⟩,⟨(R u96 Z1450 96),Z5746,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2260 48),(R Z6712 u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3385,(R Z7250 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z590,Z5184,Z590,Z590⟩,⟨(R u96 Z1604 96),(R Z5879 u70 70),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2406 48),(R Z6898 u70 70),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3617,(R Z7423 u89 89),Z3617,Z3617⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5362,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1901,(R Z6134 u99 99),Z1901,Z1901⟩,⟨Z2775,(R (R Z6985 u70 70) u89 89),Z2775,Z2775⟩,⟨Z3828,Z7662,Z3828,Z3828⟩⟩,⟨⟨(R u119 Z1194 119),Z5557,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2084,(R (R Z6415 u83 83) u99 99),Z2084,Z2084⟩,⟨Z3105,(R Z7118 u89 89),Z3105,Z3105⟩,Z4815⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4850,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u32 Z1209 32),Z5581,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2110,(R (R Z6427 u83 83) u116 116),Z2110,Z2110⟩,⟨Z3114,(R Z7131 u116 116),Z3114,Z3114⟩⟩,⟨⟨Z347,Z5065,Z347,Z347⟩,⟨(R u96 Z1458 96),Z5752,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),(R (R Z6718 u70 70) u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3397,(R Z7256 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R Z617 u74 74),Z5192,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1629 32),Z5951,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2411 48),(R (R (R Z6904 u70 70) u74 74) u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3639,Z7446,Z3639,Z3639⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5370,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1922 u97 97) u117 117),Z6143,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z6991 u70 70) u89 89),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3842,(R (R Z7697 u89 89) u99 99),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z160,Z4909,Z160,Z160⟩,⟨Z1255,Z5664,Z1255,Z1255⟩,⟨Z2146,Z6492,Z2146,Z2146⟩,⟨Z3158,(R (R Z7189 u74 74) u83 83),Z3158,Z3158⟩⟩,⟨⟨(R Z401 u70 70),Z5093,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1506,Z5779,Z1506,Z1506⟩,⟨Z2315,(R Z6752 u74 74),Z2315,Z2315⟩,⟨Z3447,(R Z7275 u74 74),Z3447,Z3447⟩⟩,⟨⟨Z665,Z5250,Z665,Z665⟩,⟨(R u96 Z1652 96),Z6020,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2465 48),(R Z6922 u70 70),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3670,(R (R Z7583 u83 83) u89 89),Z3670,Z3670⟩⟩,⟨⟨(R u82 Z1029 82),Z5406,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1958,(R Z6188 u74 74),Z1958,Z1958⟩,⟨(R Z2864 u55 55),(R Z7009 u70 70),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3864,(R Z7836 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4992,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1363,Z5700,Z1363,Z1363⟩,⟨Z2192,Z6560,Z2192,Z2192⟩,⟨Z3211,(R (R Z7220 u74 74) u83 83),Z3211,Z3211⟩⟩,⟨⟨(R u2 Z479 2),Z5139,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u32 Z1533 32),Z5832,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2343,(R (R Z6809 u83 83) u99 99),Z2343,Z2343⟩,⟨Z3512,(R (R Z7326 u83 83) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R Z721 u70 70),Z5272,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z6062 u70 70),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2487 112),(R Z6943 u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3722,(R (R Z7604 u83 83) u99 99),Z3722,Z3722⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5455,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u119 Z2006 119),Z6236,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2988,(R (R Z7034 u70 70) u123 123),Z2988,Z2988⟩,Z3884⟩⟩,⟨⟨⟨Z308,Z5036,Z308,Z308⟩,⟨(R u32 Z1419 32),Z5730,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2239 u99 99) u123 123),(R Z6648 u123 123),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7238 u74 74) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z551,Z5164,Z551,Z551⟩,⟨(R u32 Z1577 32),Z5860,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2377 112),(R (R Z6872 u116 116) u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3559,(R Z7411 u83 83),Z3559,Z3559⟩⟩,⟨⟨Z761,Z5330,Z761,Z761⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z6102 u74 74),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨Z2734,(R (R Z6973 u70 70) u99 99),Z2734,Z2734⟩,⟨Z3774,(R Z7626 u83 83),Z3774,Z3774⟩⟩,⟨⟨Z1148,Z5529,Z1148,Z1148⟩,⟨(R u48 Z2050 48),(R Z6316 u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3052,(R Z7069 u83 83),Z3052,Z3052⟩,Z4772⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4862,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u32 Z1219 32),Z5597,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z6444 u83 83) u123 123),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3121,(R (R Z7175 u74 74) u83 83),Z3121,Z3121⟩⟩,⟨⟨Z351,Z5069,Z351,Z351⟩,⟨Z1473,Z5759,Z1473,Z1473⟩,⟨(R u112 Z2286 112),(R (R Z6722 u70 70) u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3427,(R (R Z7260 u74 74) u99 99),Z3427,Z3427⟩⟩,⟨⟨Z628,Z5202,Z628,Z628⟩,⟨(R u32 Z1638 32),(R Z5961 u74 74),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2431 112),(R (R (R Z6908 u70 70) u74 74) u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3647,(R (R Z7569 u83 83) u99 99),Z3647,Z3647⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5377,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1930,Z6152,Z1930,Z1930⟩,⟨(R u119 (R u115 Z2819 115) 119),(R (R Z6995 u70 70) u116 116),(R u119 (R u115 Z2819 115) 119),(R u119 (R u115 Z2819 115) 119)⟩,⟨Z3849,(R (R Z7702 u89 89) u99 99),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z175,Z4916,Z175,Z175⟩,⟨Z1307,Z5671,Z1307,Z1307⟩,⟨Z2162,(R Z6508 u89 89),Z2162,Z2162⟩,⟨Z3180,(R (R Z7193 u74 74) u99 99),Z3180,Z3180⟩⟩,⟨⟨(R u65 Z443 65),Z5101,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1513 u89 89),Z5786,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2327,(R Z6756 u74 74),Z2327,Z2327⟩,⟨Z3455,(R Z7284 u74 74),Z3455,Z3455⟩⟩,⟨⟨Z669,Z5256,Z669,Z669⟩,⟨(R u96 Z1656 96),(R (R Z6034 u70 70) u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2474 112),(R (R Z6926 u70 70) u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3684,(R (R Z7588 u83 83) u99 99),Z3684,Z3684⟩⟩,⟨⟨Z1057,Z5412,Z1057,Z1057⟩,⟨(R Z1972 u70 70),(R (R Z6200 u74 74) u99 99),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u119 Z2870 119),(R (R Z7014 u70 70) u123 123),(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z3870⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5000,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1373,Z5707,Z1373,Z1373⟩,⟨Z2202,(R Z6576 u99 99),Z2202,Z2202⟩,⟨(R u119 Z3251 119),(R (R (R Z7225 u74 74) u83 83) u123 123),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z519,Z5144,Z519,Z519⟩,⟨(R u96 Z1547 96),Z5837,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2347,(R Z6813 u83 83),Z2347,Z2347⟩,⟨Z3521,(R Z7331 u83 83),Z3521,Z3521⟩⟩,⟨⟨Z736,Z5280,Z736,Z736⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6072 u70 70),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2647,(R (R (R Z6960 u70 70) u83 83) u89 89),Z2647,Z2647⟩,⟨Z3758,(R Z7609 u83 83),Z3758,Z3758⟩⟩,⟨⟨Z1104,Z5476,Z1104,Z1104⟩,⟨Z2018,Z6248,Z2018,Z2018⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7038 u74 74),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z4734⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5044,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),Z5738,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),(R (R Z6668 u116 116) u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3328,(R (R (R Z7242 u74 74) u89 89) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z561,Z5172,Z561,Z561⟩,⟨(R u32 Z1581 32),Z5866,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2387 112),(R (R Z6888 u70 70) u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3566,(R Z7415 u83 83),Z3566,Z3566⟩⟩,⟨⟨Z769,Z5338,Z769,Z769⟩,⟨Z1873,(R Z6117 u83 83),Z1873,Z1873⟩,⟨Z2750,(R Z6977 u70 70),Z2750,Z2750⟩,⟨Z3799,(R Z7633 u89 89),Z3799,Z3799⟩⟩,⟨⟨(R Z1172 u55 55),Z5538,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u112 Z2067 112),Z6340,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3073,(R (R Z7098 u83 83) u99 99),Z3073,Z3073⟩,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u96 Z1235 96),Z5652,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2135 u97 97) u121 121),Z6456,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R Z3131 u57 57),(R (R Z7179 u74 74) u99 99),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z356,Z5077,Z356,Z356⟩,⟨Z1482,Z5765,Z1482,Z1482⟩,⟨Z2301,(R Z6726 u70 70),Z2301,Z2301⟩,⟨Z3433,(R Z7265 u74 74),Z3433,Z3433⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5213,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1644 96),(R Z5980 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),(R (R Z6912 u70 70) u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3654,(R Z7575 u83 83),Z3654,Z3654⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5389,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1937,Z6168,Z1937,Z1937⟩,⟨(R u119 Z2823 119),(R Z7000 u70 70),(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3856,(R Z7711 u89 89),Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z186,Z4929,Z186,Z186⟩,⟨(R Z1329 u18 18),Z5684,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2170,(R Z6524 u89 89),Z2170,Z2170⟩,⟨Z3189,(R Z7199 u74 74),Z3189,Z3189⟩⟩,⟨⟨(R u2 Z470 2),Z5112,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R Z1517 u89 89),Z5807,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2334,(R Z6761 u74 74),Z2334,Z2334⟩,⟨Z3465,(R (R Z7292 u74 74) u123 123),Z3465,Z3465⟩⟩,⟨⟨Z678,Z5261,Z678,Z678⟩,⟨Z1723,(R Z6042 u70 70),Z1723,Z1723⟩,⟨(R u112 Z2478 112),(R (R Z6933 u70 70) u83 83),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3703,(R (R Z7595 u83 83) u123 123),Z3703,Z3703⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5416,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1978,(R Z6208 u74 74),Z1978,Z1978⟩,⟨Z2959,(R Z7019 u70 70),Z2959,Z2959⟩,Z3876⟩⟩,⟨⟨⟨(R u2 Z259 2),Z5014,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨Z1380,Z5713,Z1380,Z1380⟩,⟨Z2206,(R Z6600 u99 99),Z2206,Z2206⟩,⟨Z3264,(R (R Z7229 u74 74) u99 99),Z3264,Z3264⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5149,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),Z5848,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),(R Z6820 u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3528,(R (R Z7344 u89 89) u99 99),Z3528,Z3528⟩⟩,⟨⟨Z740,Z5300,Z740,Z740⟩,⟨Z1820,(R (R Z6078 u70 70) u116 116),Z1820,Z1820⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6964 u70 70) u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3762,(R (R Z7616 u83 83) u123 123),Z3762,Z3762⟩⟩,⟨⟨(R Z1121 u18 18),Z5488,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u48 Z2032 48),Z6268,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3006,(R (R Z7044 u74 74) u99 99),Z3006,Z3006⟩,Z4749⟩⟩,⟨⟨⟨Z335,Z5053,Z335,Z335⟩,⟨(R u96 Z1440 96),Z5743,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),Z6688,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3337,(R (R Z7247 u74 74) u89 89),Z3337,Z3337⟩⟩,⟨⟨Z565,Z5181,Z565,Z565⟩,⟨(R u96 Z1601 96),Z5870,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2403 48),(R Z6893 u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3614,(R Z7420 u83 83),Z3614,Z3614⟩⟩,⟨⟨Z774,Z5357,Z774,Z774⟩,⟨(R (R Z1896 u5 5) u33 33),Z6124,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2757 u50 50),(R (R Z6982 u70 70) u89 89),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3817,(R Z7638 u89 89),Z3817,Z3817⟩⟩,⟨⟨Z1188,Z5544,Z1188,Z1188⟩,⟨(R u112 Z2074 112),(R Z6404 u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3099 u116 116) u123 123),(R (R Z7105 u83 83) u123 123),(R (R Z3099 u116 116) u123 123),(R (R Z3099 u116 116) u123 123)⟩,Z4797⟩⟩⟩,⟨⟨⟨⟨(R u2 Z154 2),Z4899,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨(R u96 Z1242 96),Z5659,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2141,(R Z6472 u116 116),Z2141,Z2141⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7183 u74 74),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z375,Z5082,Z375,Z375⟩,⟨Z1486,Z5772,Z1486,Z1486⟩,⟨Z2308,(R Z6731 u74 74),Z2308,Z2308⟩,⟨Z3439,(R (R Z7270 u74 74) u123 123),Z3439,Z3439⟩⟩,⟨⟨Z658,Z5230,Z658,Z658⟩,⟨(R u96 Z1648 96),Z6000,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2456 48),(R Z6917 u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3663,(R (R (R Z7579 u83 83) u89 89) u99 99),Z3663,Z3663⟩⟩,⟨⟨Z996,Z5397,Z996,Z996⟩,⟨Z1951,(R Z6176 u74 74),Z1951,Z1951⟩,⟨(R u119 Z2833 119),(R (R Z7004 u70 70) u99 99),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3860,(R (R Z7774 u99 99) u123 123),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4936,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u82 Z1351 82),Z5694,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2184 u74 74),(R Z6535 u99 99),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3202,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3202,Z3202⟩⟩,⟨⟨(R u2 Z474 2),Z5132,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u32 Z1522 32),Z5815,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2339,(R Z6780 u83 83),Z2339,Z2339⟩,⟨Z3505,(R Z7322 u83 83),Z3505,Z3505⟩⟩,⟨⟨Z694,Z5266,Z694,Z694⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6051 u70 70) u83 83),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R (R Z6937 u70 70) u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3708,(R (R (R Z7599 u83 83) u99 99) u116 116),Z3708,Z3708⟩⟩,⟨⟨Z1076,Z5426,Z1076,Z1076⟩,⟨Z1990,(R (R Z6228 u74 74) u123 123),Z1990,Z1990⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7026 u70 70) u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3880⟩⟩,⟨⟨⟨(R u2 Z264 2),Z5028,(R u2 Z264 2),(R u2 Z264 2)⟩,⟨(R (R Z1409 u89 89) u123 123),Z5721,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨Z2228,Z6628,Z2228,Z2228⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7233 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z542,Z5153,Z542,Z542⟩,⟨(R u32 Z1573 32),Z5856,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2363 48),(R Z6838 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3542,(R Z7365 u99 99),Z3542,Z3542⟩⟩,⟨⟨Z746,Z5305,Z746,Z746⟩,⟨Z1843,(R Z6092 u70 70),Z1843,Z1843⟩,⟨(R u49 Z2688 49),(R (R (R Z6969 u70 70) u83 83) u123 123),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3767,(R (R (R Z7621 u83 83) u116 116) u123 123),Z3767,Z3767⟩⟩,⟨⟨(R u82 Z1128 82),Z5505,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨(R u48 Z2044 48),(R Z6299 u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7050 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4758⟩⟩,⟨⟨⟨Z342,Z5060,Z342,Z342⟩,⟨(R u96 Z1451 96),Z5747,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2261 48),(R Z6713 u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3388,(R (R Z7251 u74 74) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z591,Z5185,Z591,Z591⟩,⟨(R u96 Z1606 96),Z5883,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2407 48),(R (R Z6899 u70 70) u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3618,Z7429,Z3618,Z3618⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5363,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1906,(R Z6136 u99 99),Z1906,Z1906⟩,⟨Z2776,(R (R (R Z6986 u70 70) u89 89) u116 116),Z2776,Z2776⟩,⟨Z3829,Z7666,Z3829,Z3829⟩⟩,⟨⟨(R Z1195 u83 83),Z5566,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6416 u83 83) u99 99),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3107,(R (R Z7119 u89 89) u99 99),Z3107,Z3107⟩,Z4816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28054 ok28054)
