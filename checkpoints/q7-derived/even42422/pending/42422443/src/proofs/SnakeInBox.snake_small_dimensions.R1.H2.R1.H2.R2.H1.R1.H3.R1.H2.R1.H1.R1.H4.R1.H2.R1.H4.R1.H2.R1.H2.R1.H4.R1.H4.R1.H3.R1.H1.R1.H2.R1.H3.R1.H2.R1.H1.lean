import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s43055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 132507191877809) (lf 12013830180) (lf 57349)) (node (lf 88521223381137) (lf 3391797) (lf 84668301131790) (lf 88521223381137)) (node (lf 2023575) (lf 1144046256076603504) (lf 2023575) (lf 2023575)) (node (lf 48934106603593) (lf 9150539909450900865052) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 6198790635083801870468) (lf 2039929) (lf 1071955128611618852) (lf 6198790635083801870468)) (node (lf 11745419427) (lf 3457381) (lf 8781415881189735350308) (lf 11745419427)) (node (lf 95507501207548606221221916) (lf 954857688666898476) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140202833862863) (lf 8855392010868080934952) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 84023517438318590189256710) (lf 141304358985967) (lf 8781442887394336833544) (lf 84023517438318590189256710)) (node (lf 97318390292645) (lf 139647641542782) (lf 97318390292645) (lf 97318390292645)) (node (lf 96718788228421268019740704) (lf 1135039057157390448) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1603345245797105700) (lf 8855392014166615818286) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 103914654638235) (lf 3227907) (lf 11006574628) (lf 103914654638235)) (node (lf 106114751766697) (lf 1116987274916986924) (lf 106114751766697) (lf 106114751766697)) (node (lf 1925259) (lf 9372026936926361485336) (lf 1925259) (lf 1925259)) (node (lf 7584194661) (lf 9371900862525073948744) (lf 7584194661) (lf 7584194661)))) (node (node (node (lf 1335443) (lf 1007715) (lf 720947) (lf 1335443)) (node (lf 2885984291) (lf 3178813) (lf 114355115524110) (lf 2885984291)) (node (lf 12416622745) (lf 1080947483117223960) (lf 12416622745) (lf 12416622745)) (node (lf 53332287234073) (lf 9150620974244193681436) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 96767761850504) (lf 17114833147) (lf 936857586157355078) (lf 96767761850504)) (node (lf 10920724719606218145800) (lf 3309935) (lf 9445579735936314867754) (lf 10920724719606218145800)) (node (lf 106115557138589) (lf 1116988374764159022) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332690018385) (lf 6862999537914772619308) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 48929945329673) (lf 70927023841377) (lf 14898937870) (lf 48929945329673)) (node (lf 26941189349391) (lf 774704907143184412) (lf 26941189349391) (lf 26941189349391)) (node (lf 7121298999747529801888) (lf 8264852997332330070040) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029808365639) (lf 9298023803242437673012) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 52229017165851) (lf 3260687) (lf 103365904662576) (lf 52229017165851)) (node (lf 434227) (lf 1080962875944468532) (lf 434227) (lf 434227)) (node (lf 132506252353743) (lf 8412471988117571960860) (lf 132506252353743) (lf 132506252353743)) (node (lf 1135039063399366828) (lf 8265105231896812109908) (lf 1135039063399366828) (lf 1135039063399366828)))) (node (node (node (lf 4764803079) (lf 1859763) (lf 15972884590) (lf 4764803079)) (node (lf 88253503491431971867082756) (lf 3293511) (lf 936830092259754004) (lf 88253503491431971867082756)) (node (lf 103916399583387) (lf 1080949682140479516) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 9297942726354516951070) (lf 1810525) (lf 1810525))) (node (node (lf 1220629) (lf 114852675792889672658419772) (lf 140754065293400) (lf 1220629)) (node (lf 1400875) (lf 3391869) (lf 8781641067768174051376) (lf 1400875)) (node (lf 4362592315) (lf 1135009370343440442) (lf 4362592315) (lf 4362592315)) (node (lf 106390194929471084095537184) (lf 9150449846254446313516) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 828746454143238280) (lf 70926620958785) (lf 130851816718356) (lf 828746454143238280)) (node (lf 131403384971431) (lf 783713205909569566) (lf 131403384971431) (lf 131403384971431)) (node (lf 56630687899719) (lf 8264925054926368129048) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175128745) (lf 9298059835337991585850) (lf 16175128745) (lf 16175128745))) (node (node (lf 122606218076311) (lf 3277083) (lf 140750105870396) (lf 122606218076311)) (node (lf 93091568007182266614972436) (lf 1116998270033264704) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295916691) (lf 9150359765465805717532) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485231) (lf 9150666042126304673878) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 79791760605869319544422404) (lf 16712114389) (lf 936847139119169562) (lf 79791760605869319544422404)) (node (lf 125905692565637) (lf 3195229) (lf 8781587012478017601562) (lf 125905692565637)) (node (lf 33539064504365) (lf 774711504548495400) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232520860) (lf 9371909846634584522782) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 117108525703317) (lf 141304224522429) (lf 103363220307976) (lf 117108525703317)) (node (lf 8633859947400709554314) (lf 86871083409438) (lf 1153042459476590680) (lf 8633859947400709554314)) (node (lf 17114325179) (lf 1008922874427998292) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214564941984) (lf 9150593961442522431532) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 8043618172539877081226) (lf 141304224751809) (lf 93469226123296) (lf 8043618172539877081226)) (node (lf 62125695672361) (lf 864783496760524840) (lf 62125695672361) (lf 62125695672361)) (node (lf 1477229061658451976) (lf 9298059816646293913624) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1080990369708572840) (lf 9150485886046581620800) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 53330676293661) (lf 3408169) (lf 15838576728) (lf 53330676293661)) (node (lf 516119) (lf 1117010364661170262) (lf 516119) (lf 516119)) (node (lf 16443416725) (lf 8412553052910864777244) (lf 16443416725) (lf 16443416725)) (node (lf 70926084186193) (lf 9372081028500401651824) (lf 70926084186193) (lf 70926084186193))))) (node (node (node (node (lf 286727) (lf 141303419347153) (lf 11811577904) (lf 286727)) (node (lf 123705863938193) (lf 3522869) (lf 90165859352590) (lf 123705863938193)) (node (lf 3825639465) (lf 702645114417414168) (lf 3825639465) (lf 3825639465)) (node (lf 66526963769431) (lf 9150548916650155622428) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 7379454317793767399558) (lf 13872528070710259515448) (lf 936847140192911402) (lf 7379454317793767399558)) (node (lf 15503515783) (lf 3457383) (lf 8117504231320823922724) (lf 15503515783)) (node (lf 95509714830349899516968988) (lf 1116987275252531244) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202699579551) (lf 9371954888128416448552) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 14429659287) (lf 141304358887615) (lf 8781641045777941495816) (lf 14429659287)) (node (lf 130303739125925) (lf 783709907374686232) (lf 130303739125925) (lf 130303739125925)) (node (lf 106115691323553) (lf 1144052853481914492) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789605) (lf 8855446057362144362542) (lf 15369789605) (lf 15369789605))) (node (node (lf 121508719730843) (lf 3514795) (lf 130852890460196) (lf 121508719730843)) (node (lf 132504104607917) (lf 837765197531136046) (lf 132504104607917) (lf 132504104607917)) (node (lf 893021) (lf 6420178592157042720796) (lf 893021) (lf 893021)) (node (lf 68726792429613) (lf 9150548940839411433544) (lf 68726792429613) (lf 68726792429613)))) (node (node (node (lf 2483101701) (lf 2023669) (lf 14764703795) (lf 2483101701)) (node (lf 15235063971) (lf 3350935) (lf 1153043558988234766) (lf 15235063971)) (node (lf 16711688377) (lf 756690508969213980) (lf 16711688377) (lf 16711688377)) (node (lf 103972048137830297584074776) (lf 9372026939125384740892) (lf 103972048137830297584074776) (lf 103972048137830297584074776))) (node (node (lf 936845490254913672) (lf 17114816747) (lf 1071965574978715718) (lf 936845490254913672)) (node (lf 97318121824393) (lf 3539315) (lf 846773492874969136) (lf 97318121824393)) (node (lf 139101174472861) (lf 864790094165835828) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332689952801) (lf 8264952087519248678956) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 84628054252196339615170568) (lf 70927023808577) (lf 84672327663636) (lf 84628054252196339615170568)) (node (lf 34637904994319) (lf 864776899690758172) (lf 34637904994319) (lf 34637904994319)) (node (lf 9445602264933327044768) (lf 7379454317788934766616) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007367) (lf 9371846808334429126708) (lf 15504007367) (lf 15504007367))) (node (node (lf 52229017165839) (lf 3195157) (lf 120958090969136) (lf 52229017165839)) (node (lf 1482931) (lf 1026922978950807610) (lf 1482931) (lf 1482931)) (node (lf 123709085524113) (lf 9297915703657241051164) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826572574767) (lf 8855473099850629562452) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 10134560903) (lf 8389599349) (lf 98417296834574) (lf 10134560903)) (node (lf 88255274414894044227608580) (lf 3244369) (lf 6493974574551758274586) (lf 88255274414894044227608580)) (node (lf 138001528610987) (lf 756691608480841758) (lf 138001528610987) (lf 138001528610987)) (node (lf 68725718556701) (lf 8855301933377975222302) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 29139004497941) (lf 114852675792886373586534460) (lf 1153057309192093790) (lf 29139004497941)) (node (lf 1342097980676988962) (lf 3539325) (lf 8707854103567829532742) (lf 1342097980676988962)) (node (lf 4228341807) (lf 1008911879311720512) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212113) (lf 8855337969871575646252) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 32437673631771) (lf 141304359002361) (lf 93468823470106) (lf 32437673631771)) (node (lf 1071953480082866342) (lf 900806796221415454) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 127008023060679) (lf 7822230218754297856024) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712081637) (lf 9298113878533520130106) (lf 16712081637) (lf 16712081637))) (node (node (lf 999903581619609754) (lf 3522845) (lf 122059079008326) (lf 999903581619609754)) (node (lf 134702859460773) (lf 1026930675532202056) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 7822203199355556839452) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017710) (lf 9371972933313251541088) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 92918464454791) (lf 16980549813) (lf 1112485875721568288) (lf 92918464454791)) (node (lf 8412490009117514285188) (lf 3162463) (lf 8781650062872800903194) (lf 8412490009117514285188)) (node (lf 68723570860077) (lf 864783497096069160) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701911) (lf 9150666011339979096094) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 117110136283269) (lf 139104127525053) (lf 120955406614536) (lf 117110136283269)) (node (lf 1417261) (lf 98965711314996) (lf 8781713150650979549278) (lf 1417261)) (node (lf 1581121) (lf 1080981567977685078) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 9372026947921477763116) (lf 6913040483) (lf 6913040483))) (node (node (lf 51129505521691) (lf 141303956250849) (lf 114359947362336) (lf 51129505521691)) (node (lf 11216124826914795126824) (lf 1116985075893731368) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14027399367) (lf 8855392002071987912728) (lf 14027399367) (lf 14027399367)) (node (lf 16040960235) (lf 9150548936441364922432) (lf 16040960235) (lf 16040960235))) (node (node (lf 10625756967207516225564) (lf 3162411) (lf 129757136912476) (lf 10625756967207516225564)) (node (lf 1564857) (lf 1080987065200279648) (lf 1564857) (lf 1564857)) (node (lf 52232775721031) (lf 9371783744745506291740) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577380161132323242064) (lf 16577003528) (lf 13577380161132323242064) (lf 13577380161132323242064))))) (node (node (node (node (lf 1138821) (lf 17248952497) (lf 12617932860) (lf 1138821)) (node (lf 123708011454617) (lf 3473719) (lf 1062942977795899406) (lf 123708011454617)) (node (lf 4362543129) (lf 783709907710230552) (lf 4362543129) (lf 4362543129)) (node (lf 66526426882073) (lf 9150593952646429409308) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 148436083138566) (lf 17249018101) (lf 1153014971685560362) (lf 148436083138566)) (node (lf 26940786663433) (lf 3244397) (lf 1153011673150980132) (lf 26940786663433)) (node (lf 139101174472891) (lf 837765197866680366) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161129118) (lf 6641611587432091074604) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 14429708439) (lf 9445881521099734106334) (lf 11006148622) (lf 14429708439)) (node (lf 130304812916909) (lf 1008889888743620632) (lf 130304812916909) (lf 130304812916909)) (node (lf 106115557171361) (lf 7379400274593406222360) (lf 106115557171361) (lf 106115557171361)) (node (lf 1941733) (lf 9298239972726016966702) (lf 1941733) (lf 1941733))) (node (node (lf 121508719730837) (lf 3211529) (lf 108863060230186) (lf 121508719730837)) (node (lf 132504104607889) (lf 1035923581135798318) (lf 132504104607889) (lf 132504104607889)) (node (lf 14966972615) (lf 8412426952121298173980) (lf 14966972615) (lf 14966972615)) (node (lf 130307900350637) (lf 9298167929425630068808) (lf 130307900350637) (lf 130307900350637)))) (node (node (node (lf 1122437) (lf 2007219) (lf 14899634270) (lf 1122437)) (node (lf 1351717) (lf 3473729) (lf 8781370836397368541204) (lf 1351717)) (node (lf 1531963) (lf 837755302262030364) (lf 1531963) (lf 1531963)) (node (lf 16846135515) (lf 7822176178857304195102) (lf 16846135515) (lf 16846135515))) (node (node (lf 1812111379) (lf 16846119099) (lf 135803645395024) (lf 1812111379)) (node (lf 11879653541) (lf 3424633) (lf 8707755012281399296048) (lf 11879653541)) (node (lf 139100905906333) (lf 1135006071808557108) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332555800609) (lf 7084387488397454164012) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 88520954929289) (lf 70926889590897) (lf 96766955749396) (lf 88520954929289)) (node (lf 61026049777679) (lf 1026906486276390940) (lf 61026049777679) (lf 61026049777679)) (node (lf 15369576581) (lf 7379472332187444281368) (lf 15369576581) (lf 15369576581)) (node (lf 131407143526599) (lf 8855446060660679245876) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 52228882915343) (lf 3277079) (lf 140749300564016) (lf 52228882915343)) (node (lf 1482805) (lf 1144016569262653498) (lf 1482805) (lf 1482805)) (node (lf 1008921229322158224) (lf 6862963500321660567580) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1648386740367253550) (lf 9298239993616737894484) (lf 1648386740367253550) (lf 1648386740367253550)))) (node (node (node (lf 13356032135) (lf 8389566565) (lf 120958292295694) (lf 13356032135)) (node (lf 125906229436579) (lf 3359063) (lf 6936768489915630878746) (lf 125906229436579)) (node (lf 9224227824150620029082) (lf 864777999537930270) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733455517) (lf 9150485867354883948574) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 83417800140907063963435012) (lf 139105067180253) (lf 1153057310265835630) (lf 83417800140907063963435012)) (node (lf 96218878664867) (lf 3441023) (lf 999913472794493008) (lf 96218878664867)) (node (lf 8523341871) (lf 1135012668878323776) (lf 8523341871) (lf 8523341871)) (node (lf 123710025113761) (lf 8855392013067104190508) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1270046982769172498) (lf 141304358969585) (lf 114359544709146) (lf 1270046982769172498)) (node (lf 1450033) (lf 1026907585788018718) (lf 1450033) (lf 1450033)) (node (lf 1035945575462789254) (lf 7379562404179991855128) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16711983273) (lf 9371954898024021098554) (lf 16711983273) (lf 16711983273))) (node (node (lf 18144022470681) (lf 3211553) (lf 13959364688) (lf 18144022470681)) (node (lf 9002857885867424759972) (lf 1144024265844047944) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632852) (lf 8855220867485170778140) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372022478413690945710) (lf 9298276029010826690656) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 84122371432581) (lf 991351) (lf 87968916897824) (lf 84122371432581)) (node (lf 1368103) (lf 3318163) (lf 8117504229121800667168) (lf 1368103)) (node (lf 68723839311925) (lf 1080956279210246184) (lf 68723839311925) (lf 68723839311925)) (node (lf 1576329145255452758) (lf 8855211866882985787432) (lf 1576329145255452758) (lf 1576329145255452758))) (node (node (lf 7822230218758660702340) (lf 9445872513899808129212) (lf 140746616209416) (lf 7822230218758660702340)) (node (lf 33538124898341) (lf 116557897359444) (lf 33538124898341) (lf 33538124898341)) (node (lf 70922862567473) (lf 1080987065535823968) (lf 70922862567473) (lf 70922862567473)) (node (lf 15772475619) (lf 9297996778346138517550) (lf 15772475619) (lf 15772475619))) (node (node (lf 33537319477269) (lf 9482770506747171700960) (lf 129753110380576) (lf 33537319477269)) (node (lf 97318524526737) (lf 837764098019508268) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027399305) (lf 8855401009271242670104) (lf 14027399305) (lf 14027399305)) (node (lf 16040943843) (lf 9371954901322555981888) (lf 16040943843) (lf 16040943843))) (node (node (lf 88521357631633) (lf 3326251) (lf 130856782774366) (lf 88521357631633)) (node (lf 1564851) (lf 1035953267949748324) (lf 1564851) (lf 1564851)) (node (lf 122609976631495) (lf 9150449837458353291292) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419363565) (lf 1466382) (lf 141303419363565) (lf 141303419363565))))) (node (node (node (node (lf 1204359) (lf 974965) (lf 13959299123) (lf 1204359)) (node (lf 8265006124671624773776) (lf 3359035) (lf 990888681219162126) (lf 8265006124671624773776)) (node (lf 8120639513) (lf 954846693550620696) (lf 8120639513) (lf 8120639513)) (node (lf 66526426865737) (lf 8855464061865049227292) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 97317584773257) (lf 2056315) (lf 999897535378866224) (lf 97317584773257)) (node (lf 89462576903014139050622984) (lf 3162479) (lf 8117360119431282688042) (lf 89462576903014139050622984)) (node (lf 103916399599773) (lf 1008901983707070510) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332690051161) (lf 8264925065921484406828) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 18143619768329) (lf 9408965512754617893054) (lf 13288128526) (lf 18143619768329)) (node (lf 1062952877965025450) (lf 1134990678310223896) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 106115288670369) (lf 9371648634557661675544) (lf 106115288670369) (lf 106115288670369)) (node (lf 16443613413) (lf 7084387492795500675124) (lf 16443613413) (lf 16443613413))) (node (node (lf 990895282651873428) (lf 3326217) (lf 122057199960106) (lf 990895282651873428)) (node (lf 8855301943827497320592) (lf 1144009972192886830) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7583965257) (lf 9371657643955939688476) (lf 7583965257) (lf 7583965257)) (node (lf 1135039063399416036) (lf 9298239987019668127816) (lf 1135039063399416036) (lf 1135039063399416036)))) (node (node (node (lf 1105927) (lf 2056419) (lf 15838666860) (lf 1105927)) (node (lf 55528357437477) (lf 3162439) (lf 7674638249566820237332) (lf 55528357437477)) (node (lf 94905178124558541550665754) (lf 963856091828633628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070875) (lf 8264916051025648255006) (lf 14967070875) (lf 14967070875))) (node (node (lf 14161191059) (lf 70926889492541) (lf 122052099637299) (lf 14161191059)) (node (lf 12416589993) (lf 3539321) (lf 8781587024572645507120) (lf 12416589993)) (node (lf 9298023808194401632412) (lf 1008908580776837178) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010280529) (lf 7822284272944942678060) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 101715631349897) (lf 70926889525313) (lf 9932832788) (lf 101715631349897)) (node (lf 105015240155307) (lf 1134992877333479452) (lf 105015240155307) (lf 105015240155307)) (node (lf 15302459524) (lf 9150359763266782461976) (lf 15302459524) (lf 15302459524)) (node (lf 16711999717) (lf 9372026952319524274228) (lf 16711999717) (lf 16711999717))) (node (node (lf 105014166282395) (lf 3490073) (lf 120958896275516) (lf 105014166282395)) (node (lf 64324987297813) (lf 1008911878976176192) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 8264916049926136627228) (lf 1728595) (lf 1728595)) (node (lf 140203907735783) (lf 9372081013107238862932) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 40134926082057) (lf 7852564533) (lf 140749501890574) (lf 40134926082057)) (node (lf 99517145063557) (lf 3178841) (lf 8117414153830718210074) (lf 99517145063557)) (node (lf 35738222026805) (lf 1080950781652107294) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218653) (lf 9298113863140357341214) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 83418980840616371454885892) (lf 141304224719069) (lf 87970057289736) (lf 83418980840616371454885892)) (node (lf 129204227498147) (lf 3277185) (lf 9445723872015111913552) (lf 129204227498147)) (node (lf 12953575583) (lf 1026930675867746376) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474209) (lf 8265105209906579554348) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 6862900449933387776138) (lf 141304358904001) (lf 129752707727386) (lf 6862900449933387776138)) (node (lf 35737416622121) (lf 1144001176099864606) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535120453641) (lf 8265042148516679974936) (lf 44535120453641) (lf 44535120453641)) (node (lf 16174882985) (lf 9298276008120105762874) (lf 16174882985) (lf 16174882985))) (node (node (lf 53328528793625) (lf 3195173) (lf 130855843250256) (lf 53328528793625)) (node (lf 516153) (lf 1135023663659057236) (lf 516153) (lf 516153)) (node (lf 14295916693) (lf 8264952078723155656732) (lf 14295916693) (lf 14295916693)) (node (lf 62129856946225) (lf 9298276032309361573990) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 92919001391241) (lf 2040055) (lf 936847139790258212) (lf 92919001391241)) (node (lf 11342766243) (lf 3490145) (lf 1153009474127724576) (lf 11342766243)) (node (lf 33538661785629) (lf 810742500590780460) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025195735) (lf 7822257249148155150376) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 2080579607) (lf 70927023726687) (lf 8117233999950018412552) (lf 2080579607)) (node (lf 59926672416805) (lf 126453502009446) (lf 59926672416805) (lf 59926672416805)) (node (lf 96716463925156082222497824) (lf 1080989264559079524) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876069) (lf 7896107279136445759534) (lf 1876069) (lf 1876069))) (node (node (lf 85837127663781805736280084) (lf 9482770504547611443392) (lf 96768029491236) (lf 85837127663781805736280084)) (node (lf 132503030849705) (lf 963864887586111532) (lf 132503030849705) (lf 132503030849705)) (node (lf 1925327) (lf 9150593950447406153752) (lf 1925327) (lf 1925327)) (node (lf 16846250155) (lf 9298276011418640646208) (lf 16846250155) (lf 16846250155))) (node (node (lf 123705863954585) (lf 3211569) (lf 140753461313646) (lf 123705863954585)) (node (lf 1564823) (lf 1144039659006836836) (lf 1564823) (lf 1564823)) (node (lf 1108003719927611542) (lf 9298059818845317169180) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16175194321) (lf 12013748250) (lf 16175194321) (lf 16175194321)))))) (node (node (node (node (node (lf 155653) (lf 17248952557) (lf 16577232932) (lf 155653)) (node (lf 106113677893785) (lf 3424565) (lf 1153006175592333326) (lf 106113677893785)) (node (lf 9076653869361316282518) (lf 1135043454868357240) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 66526426882133) (lf 9298113862040845713436) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 7379382255801213173892) (lf 70926621122649) (lf 1153019921904435236) (lf 7379382255801213173892)) (node (lf 15503515811) (lf 3359079) (lf 7305703376888051138596) (lf 15503515811)) (node (lf 95509714830349899919687724) (lf 963864887921655852) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 140202833862815) (lf 9150539916047970631720) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 10268893331) (lf 141304358985951) (lf 8117414143935113560072) (lf 10268893331)) (node (lf 103915728511147) (lf 702645114081869848) (lf 103915728511147) (lf 103915728511147)) (node (lf 96718788228420168508112928) (lf 1144046256412147824) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1603345246266892324) (lf 9150539919346505515054) (lf 1603345246266892324) (lf 1603345246266892324))) (node (node (lf 121506840682651) (lf 3293443) (lf 120957285662756) (lf 121506840682651)) (node (lf 97318390276241) (lf 1135001673426501676) (lf 97318390276241) (lf 97318390276241)) (node (lf 128657491869834) (lf 9372062965723380514840) (lf 128657491869834) (lf 128657491869834)) (node (lf 62129722662957) (lf 8265105225299742343240) (lf 62129722662957) (lf 62129722662957)))) (node (node (node (lf 729663413244969092) (lf 811091) (lf 1466456) (lf 729663413244969092)) (node (lf 6644080675) (lf 3195197) (lf 999913472794427406) (lf 6644080675)) (node (lf 16711622837) (lf 1116976280136253464) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769369) (lf 9298194926834138529820) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 114359947894920) (lf 16980599019) (lf 135802974306374) (lf 114359947894920)) (node (lf 10920724719606218129416) (lf 3342703) (lf 936842186887659562) (lf 10920724719606218129416)) (node (lf 139101174472885) (lf 1135002773273673774) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329689) (lf 7084360466799689891884) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 48930482233353) (lf 70927023841345) (lf 15838576654) (lf 48930482233353)) (node (lf 61026184060971) (lf 783712106397941788) (lf 61026184060971) (lf 61026184060971)) (node (lf 9445602264933595545776) (lf 8855148807692109463576) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13208400242012121219110) (lf 8265042163909842763828) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 18144022421519) (lf 3293455) (lf 108863462883376) (lf 18144022421519)) (node (lf 483379) (lf 1135006071473012788) (lf 483379) (lf 483379)) (node (lf 123709085573265) (lf 8486258964412544385052) (lf 123709085573265) (lf 123709085573265)) (node (lf 1957999) (lf 8855401042256591503444) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1543626759) (lf 1728691) (lf 16577839214) (lf 1543626759)) (node (lf 88255274414894044227608610) (lf 3342663) (lf 8781587009179482718228) (lf 88255274414894044227608610)) (node (lf 138001394393259) (lf 1116978479159509020) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057749) (lf 7379508364282998194206) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 29138736029715) (lf 114852675792889672658288700) (lf 1112511168515915868) (lf 29138736029715)) (node (lf 32438747504683) (lf 3416479) (lf 8781650074967428808752) (lf 32438747504683)) (node (lf 4362592303) (lf 1144016569598197818) (lf 4362592303) (lf 4362592303)) (node (lf 106390194929471084095471648) (lf 9298023798844391161900) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 828750302635278472) (lf 70926084087873) (lf 140747421515796) (lf 828750302635278472)) (node (lf 131404458746027) (lf 810734803673841694) (lf 131404458746027) (lf 131404458746027)) (node (lf 1468220762355195910) (lf 8855220865286147522584) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16711999689) (lf 9371846811632964010042) (lf 16711999689) (lf 16711999689))) (node (node (lf 855771900802187414) (lf 3293467) (lf 114362497499206) (lf 855771900802187414)) (node (lf 103916265447589) (lf 1135012668542779456) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698602707) (lf 9297933718055750565916) (lf 14698602707) (lf 14698602707)) (node (lf 140203773452463) (lf 9298239994716249522262) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 9740205152083657170950) (lf 16712114357) (lf 999897533902471194) (lf 9740205152083657170950)) (node (lf 125906229436549) (lf 3244381) (lf 990876586591584282) (lf 125906229436549)) (node (lf 33539064504349) (lf 783718703803252776) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135028616763703452) (lf 8412724190796216795166) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 99516071190661) (lf 139104664527069) (lf 108860778528776) (lf 99516071190661)) (node (lf 8633913991695816810634) (lf 92368641548328) (lf 1153043558988234840) (lf 8633913991695816810634)) (node (lf 12819226783) (lf 1135023663994601556) (lf 12819226783) (lf 12819226783)) (node (lf 9445746397716005126304) (lf 9371954890327439704108) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1286173) (lf 141304224686305) (lf 96767761055776) (lf 1286173)) (node (lf 62126769446957) (lf 1008898684836642856) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027399367) (lf 9371846792941266337816) (lf 14027399367) (lf 14027399367)) (node (lf 1117019166727536808) (lf 9371846814931498893376) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 53330676293657) (lf 3424553) (lf 15972810840) (lf 53330676293657)) (node (lf 319511) (lf 1135024763170685014) (lf 319511) (lf 319511)) (node (lf 1098999269653364884) (lf 8855274910680699322396) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926084186161) (lf 9372081032898448162936) (lf 70926084186161) (lf 70926084186161))))) (node (node (node (node (lf 286739) (lf 141303419347121) (lf 12013928496) (lf 286739)) (node (lf 123708011454621) (lf 3359031) (lf 1071946878649925646) (lf 123708011454621)) (node (lf 3825639449) (lf 711652313672171544) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348761) (lf 9371909845535072895004) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 7379454317793767399556) (lf 113643749955258445950812216) (lf 1112511165160472618) (lf 7379454317793767399556)) (node (lf 8486285992611741450374) (lf 3539303) (lf 8707800041680603316260) (lf 8486285992611741450374)) (node (lf 106115557187765) (lf 1135001673762045996) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194702) (lf 9298194933431208296488) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 10671546515) (lf 141304358756543) (lf 9932275726) (lf 10671546515)) (node (lf 130304812884139) (lf 864774700667502616) (lf 130304812884139) (lf 130304812884139)) (node (lf 141300197744817) (lf 5829873772398985314328) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676963) (lf 9150593962542034059310) (lf 15906676963) (lf 15906676963))) (node (node (lf 103914654638229) (lf 3547567) (lf 140748495257636) (lf 103914654638229)) (node (lf 132503030833297) (lf 864786795295408174) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027448519) (lf 6862900449926877265948) (lf 14027448519) (lf 14027448519)) (node (lf 13429788193594314358828) (lf 9371909869724328706120) (lf 13429788193594314358828) (lf 13429788193594314358828)))) (node (node (node (lf 2483200005) (lf 2056437) (lf 14765416540) (lf 2483200005)) (node (lf 11476983971) (lf 3375425) (lf 1071986461069115406) (lf 11476983971)) (node (lf 12416524441) (lf 774704907478728732) (lf 12416524441) (lf 12416524441)) (node (lf 103972048137830297449857048) (lf 9298275991627431346204) (lf 103972048137830297449857048) (lf 103972048137830297449857048))) (node (node (lf 936845490254913672) (lf 17114816731) (lf 1112519963132674118) (lf 936845490254913672)) (node (lf 11879653543) (lf 3252619) (lf 8117414165925346115632) (lf 11879653543)) (node (lf 103915996946589) (lf 900818891184865332) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329633) (lf 8855247897879028072492) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 84628054252200188107210760) (lf 70927023743073) (lf 87970862596116) (lf 84628054252200188107210760)) (node (lf 61026184060943) (lf 954848892238331932) (lf 61026184060943) (lf 61026184060943)) (node (lf 9445602263833815416992) (lf 6420241640352802766872) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040911047) (lf 8265096207105371308084) (lf 16040911047) (lf 16040911047))) (node (node (lf 17044242358287) (lf 3227925) (lf 122057602613296) (lf 17044242358287)) (node (lf 1532083) (lf 1080966174479351866) (lf 1532083) (lf 1532083)) (node (lf 132505178546321) (lf 9371702679952213475356) (lf 132505178546321) (lf 132505178546321)) (node (lf 69826438291503) (lf 9150621005030519259220) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 11208302727) (lf 8121131109) (lf 98417699536910) (lf 11208302727)) (node (lf 95119098552483) (lf 3293521) (lf 720660608680460314) (lf 95119098552483)) (node (lf 138001260044443) (lf 774706006990356510) (lf 138001260044443) (lf 138001260044443)) (node (lf 12839492374438441811996) (lf 7896107270340352737310) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 46731190542357) (lf 141304224768237) (lf 1071986465699643500) (lf 46731190542357)) (node (lf 1342104577880981547) (lf 3359103) (lf 8781641079862801956934) (lf 1342104577880981547)) (node (lf 4228341791) (lf 1026926277821235264) (lf 4228341791) (lf 4228341791)) (node (lf 141302345490653) (lf 9150485875051465343020) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 1270031589472165906) (lf 141304359002353) (lf 96767358402586) (lf 1270031589472165906)) (node (lf 1071961176731410602) (lf 954849991749959710) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 1035945575865450695) (lf 8264952076524132401176) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16175112393) (lf 8855401027962940342330) (lf 16175112393) (lf 16175112393))) (node (node (lf 999903581619609750) (lf 3359007) (lf 129755660517446) (lf 999903581619609750)) (node (lf 134702859460757) (lf 1080973871060746312) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327672078421) (lf 7895990175650529263644) (lf 64327672078421) (lf 64327672078421)) (node (lf 8855513644349823500462) (lf 9150666047623862812768) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 110510650499207) (lf 16443547861) (lf 1112492472791433248) (lf 110510650499207)) (node (lf 8412526037914533249156) (lf 3244383) (lf 6493992592248802672672) (lf 8412526037914533249156)) (node (lf 68723570860061) (lf 900812294115098664) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001951) (lf 9298239963929923944478) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 6641530511650192507012) (lf 9445872513900345131228) (lf 122054918258696) (lf 6641530511650192507012)) (node (lf 26941055131685) (lf 102264246198330) (lf 9445804952201567518828) (lf 26941055131685)) (node (lf 35738356260913) (lf 1144031962760986710) (lf 35738356260913) (lf 35738356260913)) (node (lf 15504023779) (lf 9372062976718496792620) (lf 15504023779) (lf 15504023779))) (node (node (lf 33537051025429) (lf 141303956250817) (lf 10738139168) (lf 33537051025429)) (node (lf 11216124835161333678124) (lf 1134999474403246120) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 114912455614601) (lf 9150539907251877609496) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726115) (lf 8855446067257749012544) (lf 15906726115) (lf 15906726115))) (node (node (lf 10625756967207516225560) (lf 3195179) (lf 130856648556636) (lf 10625756967207516225560)) (node (lf 1515687) (lf 1117015862219309152) (lf 1515687) (lf 1515687)) (node (lf 52232775720983) (lf 7379562406379015110684) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577380161132323242032) (lf 891811141637423112) (lf 13577380161132323242032) (lf 13577380161132323242032))))) (node (node (node (node (lf 1204357) (lf 16174948529) (lf 16577429564) (lf 1204357)) (node (lf 123708011454609) (lf 3506487) (lf 1153014971685486606) (lf 123708011454609)) (node (lf 8120705081) (lf 810731505474502680) (lf 8120705081) (lf 8120705081)) (node (lf 53332287332425) (lf 9298167905236374257692) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 148437156880390) (lf 16712114361) (lf 1153019922307088426) (lf 148437156880390)) (node (lf 31339370061861) (lf 3260781) (lf 9445795905419894161444) (lf 31339370061861)) (node (lf 103916399665325) (lf 864786795630952494) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918370892693662) (lf 7084333445201925619756) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 14429642887) (lf 9445881521099734106302) (lf 11408850958) (lf 14429642887)) (node (lf 130304812884133) (lf 1026904287253135384) (lf 130304812884133) (lf 130304812884133)) (node (lf 106115557105825) (lf 8264843990133075312664) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906676901) (lf 9372026949020989390894) (lf 15906676901) (lf 15906676901))) (node (node (lf 846764701413228692) (lf 3227913) (lf 114360618450986) (lf 846764701413228692)) (node (lf 7084346957107568115856) (lf 1080959577409585198) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16040714439) (lf 8855148809891132719132) (lf 16040714439) (lf 16040714439)) (node (lf 132507057823917) (lf 9371954905720602493000) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 11074183301) (lf 2056439) (lf 16577708126) (lf 11074183301)) (node (lf 29139809902627) (lf 3506497) (lf 738671708655091732) (lf 29139809902627)) (node (lf 33539064422427) (lf 864776900026302492) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832853147) (lf 8264898036627138740254) (lf 14832853147) (lf 14832853147))) (node (node (lf 1812127763) (lf 9372081034554964132026) (lf 999913478498795600) (lf 1812127763)) (node (lf 12416524453) (lf 3449251) (lf 936845485422542896) (lf 12416524453)) (node (lf 7084401006900703232156) (lf 864793392700719162) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010313297) (lf 7822257251347178405932) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 88520954912905) (lf 70926889590881) (lf 103364025614356) (lf 88520954912905)) (node (lf 61027123585039) (lf 1035913685531148316) (lf 61027123585039) (lf 61027123585039)) (node (lf 15369674885) (lf 8264916047727113371672) (lf 15369674885) (lf 15369674885)) (node (lf 131407143297191) (lf 9150593965840568942644) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 52228882882575) (lf 3375385) (lf 108864268189756) (lf 52228882882575)) (node (lf 33538930286629) (lf 900825487919087680) (lf 33538930286629) (lf 33538930286629)) (node (lf 1080978823360086160) (lf 7084324429206577840156) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1648386740300070958) (lf 9372026969911710318676) (lf 1648386740300070958) (lf 1648386740300070958)))) (node (node (node (lf 891803995751907463) (lf 8389566549) (lf 122057803939854) (lf 891803995751907463)) (node (lf 99517413531813) (lf 3424599) (lf 792718202718519322) (lf 99517413531813)) (node (lf 9224218816401005428890) (lf 954849992085504030) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139103053766813) (lf 9371846796239801221150) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 83418980732527781374738436) (lf 139105067180221) (lf 9126920200) (lf 83418980732527781374738436)) (node (lf 102816082665643) (lf 3473791) (lf 1071971067906162768) (lf 102816082665643)) (node (lf 8523341855) (lf 1144019868133081152) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490593) (lf 9150539918246993887276) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 102815008792731) (lf 141304358969569) (lf 10335485978) (lf 102815008792731)) (node (lf 26941189365801) (lf 1080950781316562974) (lf 26941189365801) (lf 26941189365801)) (node (lf 1035945575865442438) (lf 8265006119719660945432) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15369576617) (lf 9298194943326812946490) (lf 15369576617) (lf 15369576617))) (node (node (lf 35736342749213) (lf 3244321) (lf 120960238452816) (lf 35736342749213)) (node (lf 9002857885867424759956) (lf 1008922874092453972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308436063486623764) (lf 9150368772665060474908) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1974385) (lf 9372063005305799114848) (lf 1974385) (lf 1974385)))) (node (node (node (lf 110510650499205) (lf 1040503) (lf 806237802793877540) (lf 110510650499205)) (node (lf 3154452519) (lf 3342687) (lf 990879885126467616) (lf 3154452519)) (node (lf 35738221912093) (lf 1116985076229275688) (lf 35738221912093) (lf 35738221912093)) (node (lf 1576312652513853470) (lf 7822203205952626606120) (lf 1576312652513853470) (lf 1576312652513853470))) (node (node (lf 7822230220957683957892) (lf 9335178535360133824700) (lf 792708304429236232) (lf 7822230220957683957892)) (node (lf 59926403964965) (lf 117657408987222) (lf 59926403964965) (lf 59926403964965)) (node (lf 70922862567457) (lf 1117015862554853472) (lf 70922862567457) (lf 70922862567457)) (node (lf 15504007331) (lf 7822284274044454305838) (lf 15504007331) (lf 15504007331))) (node (node (lf 51129505521685) (lf 9482770506747171700928) (lf 130852622024736) (lf 51129505521685)) (node (lf 132503030849709) (lf 864785695783780396) (lf 132503030849709) (lf 132503030849709)) (node (lf 1646729) (lf 9150548914451132366872) (lf 1646729) (lf 1646729)) (node (lf 16846282987) (lf 9150666030031676768320) (lf 16846282987) (lf 16846282987))) (node (node (lf 106113677910173) (lf 3457325) (lf 140752387571806) (lf 106113677910173)) (node (lf 1466535) (lf 1080989264223535204) (lf 1466535) (lf 1466535)) (node (lf 122609976533143) (lf 8265042150715703230492) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192107217) (lf 2023438) (lf 132507192107217) (lf 132507192107217))))) (node (node (node (node (lf 1335431) (lf 1007733) (lf 13960110160) (lf 1335431)) (node (lf 8265006124671490523280) (lf 3391803) (lf 999895880608120846) (lf 8265006124671490523280)) (node (lf 94300641436780481642561560) (lf 963853892805378072) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 48933972287513) (lf 9150611967044938924060) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 114909770817673) (lf 8523849851) (lf 1062947930162167856) (lf 114909770817673)) (node (lf 10920724719606218145828) (lf 3211631) (lf 8191147095726255112234) (lf 10920724719606218145828)) (node (lf 139100906021037) (lf 1026916382216585262) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690051153) (lf 8855220876281263800364) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 18143619751945) (lf 2105473) (lf 13959299086) (lf 18143619751945)) (node (lf 1062952877763674276) (lf 1143997877564981272) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 141300197695665) (lf 6346391613663047041048) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676901) (lf 9297996781644673400884) (lf 15906676901) (lf 15906676901))) (node (node (lf 990895282853224596) (lf 3162383) (lf 129753781469226) (lf 990895282853224596)) (node (lf 8855301943827497287824) (lf 837768496066019380) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 7584096337) (lf 6346436651858344083484) (lf 7584096337) (lf 7584096337)) (node (lf 1080994218402152620) (lf 9372026963314640552008) (lf 1080994218402152620) (lf 1080994218402152620)))) (node (node (node (lf 1006706695) (lf 2056403) (lf 16577822828) (lf 1006706695)) (node (lf 29139809902597) (lf 3211591) (lf 8117360107336654782484) (lf 29139809902597)) (node (lf 94905178124557991190806554) (lf 1008892088102420508) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14698569883) (lf 8855211861385427648542) (lf 14698569883) (lf 14698569883))) (node (node (lf 10403111059) (lf 70926889361469) (lf 135804584968280) (lf 10403111059)) (node (lf 11879653513) (lf 3187075) (lf 990888681219489840) (lf 11879653513)) (node (lf 9298010295745849426076) (lf 1035930178541109306) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 53332287299617) (lf 7896071249239915102252) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 6789122479188201341064) (lf 70926889394241) (lf 120956211920916) (lf 6789122479188201341064)) (node (lf 131403519221931) (lf 1144000076588236828) (lf 131403519221931) (lf 131403519221931)) (node (lf 125358554284164) (lf 9297933715856727310360) (lf 125358554284164) (lf 125358554284164)) (node (lf 15504023753) (lf 9298023806540972556346) (lf 15504023753) (lf 15504023753))) (node (node (lf 122606352326811) (lf 3162395) (lf 122058407919676) (lf 122606352326811)) (node (lf 93089501971846011145191444) (lf 1026926277485690944) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 8412490002516081475612) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 8855446079352376918102) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 9740061028098481635332) (lf 7852433461) (lf 1112485874916261908) (lf 9740061028098481635332)) (node (lf 125906229469349) (lf 3227993) (lf 9445579727140221845530) (lf 125906229469349)) (node (lf 35738222026797) (lf 1116979578671136798) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053717661) (lf 8265105202209998159902) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 83418980840616371656237060) (lf 141304224719037) (lf 90169080578056) (lf 83418980840616371656237060)) (node (lf 129205167038635) (lf 3309953) (lf 9445732879214366670928) (lf 129205167038635)) (node (lf 17114341567) (lf 1080973871396290632) (lf 17114341567) (lf 17114341567)) (node (lf 141302345375905) (lf 8855401020266358947884) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 8043492070650799079562) (lf 141304358772929) (lf 130852219371546) (lf 8043492070650799079562)) (node (lf 62125695688745) (lf 774711504212951080) (lf 62125695688745) (lf 62125695688745)) (node (lf 48933166964745) (lf 8412616101106624823320) (lf 48933166964745) (lf 48933166964745)) (node (lf 16711753897) (lf 9372080998813587701818) (lf 16711753897) (lf 16711753897))) (node (node (lf 53330676293663) (lf 3227941) (lf 140751448047696) (lf 53330676293663)) (node (lf 466983) (lf 1008923973604081750) (lf 466983) (lf 466983)) (node (lf 16443482325) (lf 7379535384781250838556) (lf 16443482325) (lf 16443482325)) (node (lf 70926084202577) (lf 9372081023002843512934) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 110511187435657) (lf 2089207) (lf 1112503468176310308) (lf 110511187435657)) (node (lf 11745435815) (lf 3514795) (lf 8191345248612301635616) (lf 11745435815)) (node (lf 68723570810925) (lf 837764098355052588) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862875) (lf 9297996775047603634216) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 5838675991) (lf 69826438225983) (lf 8781316786604770230280) (lf 5838675991)) (node (lf 59927477755949) (lf 131951060148336) (lf 59927477755949) (lf 59927477755949)) (node (lf 96718788228421268288241712) (lf 1135032460087623780) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1603345246266892386) (lf 8265042160611307880494) (lf 1603345246266892386) (lf 1603345246266892386))) (node (node (lf 10478164998020038606868) (lf 9482761497348356702400) (lf 103365099356196) (lf 10478164998020038606868)) (node (lf 106114751783057) (lf 1008900883859898412) (lf 106114751783057) (lf 106114751783057)) (node (lf 1695883) (lf 9371954879332323426328) (lf 1695883) (lf 1695883)) (node (lf 9224444023324234498218) (lf 9372062987713613070400) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 106113677910161) (lf 3260721) (lf 936830091722391566) (lf 106113677910161)) (node (lf 2023615) (lf 1135033559263707238) (lf 2023615) (lf 2023615)) (node (lf 1108007568553853078) (lf 9371846795140289593372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16175194289) (lf 16577151002) (lf 16175194289) (lf 16175194289)))))) (node (node (node (node (node (lf 286725) (lf 16175177937) (lf 12013879338) (lf 286725)) (node (lf 123705863938201) (lf 3473717) (lf 87966836064270) (lf 123705863938201)) (node (lf 1515577) (lf 1144050654123114616) (lf 1515577) (lf 1515577)) (node (lf 48934106603545) (lf 8265105201110486532124) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 7379454313395251101828) (lf 70926620893241) (lf 806241101731463210) (lf 7379454313395251101828)) (node (lf 11745419399) (lf 3408231) (lf 792723700276658212) (lf 11745419399)) (node (lf 95509714830349899919622172) (lf 1008900884195442732) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202699612375) (lf 9298113868637915480104) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 10671562903) (lf 141304358985919) (lf 8707800026287440527368) (lf 10671562903)) (node (lf 130304007577771) (lf 711652313336627224) (lf 130304007577771) (lf 130304007577771)) (node (lf 106115691421857) (lf 1135043455203901560) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906676963) (lf 8265105211006091182126) (lf 15906676963) (lf 15906676963))) (node (node (lf 103914386186389) (lf 3318163) (lf 122056797306916) (lf 103914386186389)) (node (lf 132503030833321) (lf 1144008872681259052) (lf 132503030833321) (lf 132503030833321)) (node (lf 761937) (lf 9372080980121890029592) (lf 761937) (lf 761937)) (node (lf 68727060930605) (lf 8412679177889687191624) (lf 68727060930605) (lf 68727060930605)))) (node (node (node (lf 1089541) (lf 811059) (lf 974936) (lf 1089541)) (node (lf 11208532131) (lf 3309885) (lf 122052099637262) (lf 11208532131)) (node (lf 12953526441) (lf 1134990678645768216) (lf 12953526441) (lf 12953526441)) (node (lf 66526426767385) (lf 9150666010240467468316) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 114361021636744) (lf 16980599003) (lf 1062958375723958342) (lf 114361021636744)) (node (lf 92919941079177) (lf 3457393) (lf 8781713122063677227050) (lf 92919941079177)) (node (lf 106115557073053) (lf 1144009972528431150) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332690018337) (lf 7379508371979579588652) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 84626873552489231146975240) (lf 70927023808625) (lf 15972810766) (lf 84626873552489231146975240)) (node (lf 26941189316623) (lf 810733704162213916) (lf 26941189316623) (lf 26941189316623)) (node (lf 9445602264933595545760) (lf 9371657641756916432920) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13208400242012120989734) (lf 8855337974269622157364) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 52229017165847) (lf 3326223) (lf 114361021104176) (lf 52229017165847)) (node (lf 417827) (lf 864793392365174842) (lf 417827) (lf 417827)) (node (lf 132505178595473) (lf 8855193845887406506012) (lf 132505178595473) (lf 132505178595473)) (node (lf 69826572574823) (lf 9150548947436481200212) (lf 69826572574823) (lf 69826572574823)))) (node (node (node (lf 2617368583) (lf 9224480056518695862450) (lf 17181335680) (lf 2617368583)) (node (lf 88255274378863047984037892) (lf 3490121) (lf 1071938082557329428) (lf 88255274378863047984037892)) (node (lf 138001394393243) (lf 1134992877669023772) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555767837) (lf 8855247890182446678046) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 46731190509587) (lf 114852675792889672121417788) (lf 1062971569863491678) (lf 46731190509587)) (node (lf 32438747488291) (lf 3441021) (lf 8781541995173441486908) (lf 32438747488291)) (node (lf 4362592287) (lf 900825488254632000) (lf 4362592287) (lf 4362592287)) (node (lf 106390194929471083827036192) (lf 7896107278036934131756) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 828750302635262088) (lf 116061638510497148659695712) (lf 87971265249306) (lf 828750302635262088)) (node (lf 855780697969082534) (lf 837756401438113822) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1468229558448218118) (lf 6862999526919656341528) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16711999657) (lf 8855392020763685584954) (lf 16711999657) (lf 16711999657))) (node (node (lf 999887088878043286) (lf 3326235) (lf 13288276038) (lf 999887088878043286)) (node (lf 103916265447573) (lf 1144019867797536832) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 9371720694350722990108) (lf 14430134419) (lf 14430134419)) (node (lf 140203773255855) (lf 9372026971011221946454) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 9740205152083657170948) (lf 16980549861) (lf 1112511164086730778) (lf 9740205152083657170948)) (node (lf 6641602578041397330052) (lf 3293533) (lf 999883785980543002) (lf 6641602578041397330052)) (node (lf 68723570860085) (lf 810740301567524904) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232471708) (lf 8855446048566051340318) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 117110136316053) (lf 139104664527037) (lf 114358336749576) (lf 117110136316053)) (node (lf 8633913990596238000266) (lf 94567664803884) (lf 1153052355081388120) (lf 8633913990596238000266)) (node (lf 17114325167) (lf 1144030863249358932) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564843680) (lf 9150666019036560490540) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 18143888236565) (lf 141304224686273) (lf 103364830920736) (lf 18143888236565)) (node (lf 62126769446953) (lf 1026913083346157608) (lf 62126769446953) (lf 62126769446953)) (node (lf 1646791) (lf 7896161310237346398232) (lf 1646791) (lf 1646791)) (node (lf 1117024664419893416) (lf 8265105220901695832128) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 10625612834976808796184) (lf 3457321) (lf 17180917848) (lf 10625612834976808796184)) (node (lf 93696104730989123072213014) (lf 1026943869671735392) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1761367) (lf 9150422815860589019164) (lf 1761367) (lf 1761367)) (node (lf 62129722499121) (lf 12013600776) (lf 62129722499121) (lf 62129722499121))))) (node (node (node (node (lf 1161947396767268868) (lf 132507057660081) (lf 11812134960) (lf 1161947396767268868)) (node (lf 106113677861009) (lf 3408183) (lf 792726996127137806) (lf 106113677861009)) (node (lf 8120639541) (lf 756688309945958424) (lf 8120639541) (lf 8120639541)) (node (lf 66526426882121) (lf 8412724189696705167388) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 1269899) (lf 13872496543863466033208) (lf 1062947929759514666) (lf 1269899)) (node (lf 1384489) (lf 3178861) (lf 8781587017975575740452) (lf 1384489)) (node (lf 106115557187757) (lf 1144008873016803372) (lf 106115557187757) (lf 106115557187757)) (node (lf 8265145767599913156766) (lf 9298239969427482083368) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 14429642899) (lf 140204578824415) (lf 10334978062) (lf 14429642899)) (node (lf 103915728511141) (lf 900803497686532120) (lf 103915728511141) (lf 103915728511141)) (node (lf 141300197744801) (lf 6420169582758764707864) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789605) (lf 9371954891426951331886) (lf 15369789605) (lf 15369789605))) (node (node (lf 121506840682645) (lf 3383707) (lf 96768432144426) (lf 121506840682645)) (node (lf 106114751733905) (lf 1008901983371526190) (lf 106114751733905) (lf 106114751733905)) (node (lf 14966989007) (lf 7895918118056491204636) (lf 14966989007) (lf 14966989007)) (node (lf 132507057873069) (lf 8855446071655795523656) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 10000343173) (lf 2007267) (lf 14764925020) (lf 10000343173)) (node (lf 15235113123) (lf 3408193) (lf 6272586620770541846548) (lf 15235113123)) (node (lf 16711622825) (lf 783712106733486108) (lf 16711622825) (lf 16711622825)) (node (lf 14967087323) (lf 9372062967922403770396) (lf 14967087323) (lf 14967087323))) (node (node (lf 1204243) (lf 17114816699) (lf 1153030368271532102) (lf 1204243)) (node (lf 11342766217) (lf 3375481) (lf 8191201142220318539824) (lf 11342766217)) (node (lf 139100905971885) (lf 1008905282241953844) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555800657) (lf 9150395803058917769260) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 88520954929301) (lf 70927023743041) (lf 90169885884436) (lf 88520954929301)) (node (lf 25841409253391) (lf 963856091493089308) (lf 25841409253391) (lf 25841409253391)) (node (lf 15369674953) (lf 6641602569237720039448) (lf 15369674953) (lf 15369674953)) (node (lf 16040911015) (lf 8265105214304626065460) (lf 16040911015) (lf 16040911015))) (node (node (lf 52228882915351) (lf 3277077) (lf 129754184122416) (lf 52228882915351)) (node (lf 1466531) (lf 1116994971498381370) (lf 1466531) (lf 1466531)) (node (lf 132506252353681) (lf 6420241642551826022428) (lf 132506252353681) (lf 132506252353681)) (node (lf 1648386740367253606) (lf 9298194957620464107604) (lf 1648386740367253606) (lf 1648386740367253606)))) (node (node (node (lf 13355786375) (lf 8121131093) (lf 98418102239246) (lf 13355786375)) (node (lf 99517145063587) (lf 3342673) (lf 6494019610548032061466) (lf 99517145063587)) (node (lf 7010609527555859234970) (lf 783713206245113886) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890978005) (lf 8265042151815214858270) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 46732801155093) (lf 141304224768221) (lf 1112519965682810988) (lf 46732801155093)) (node (lf 1342104577746755618) (lf 3383707) (lf 8707863110767084290118) (lf 1342104577746755618)) (node (lf 8523341883) (lf 1080969473349779520) (lf 8523341883) (lf 8523341883)) (node (lf 123710025212065) (lf 9371846803936382615596) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1270046982769180699) (lf 141304359002337) (lf 103364428267546) (lf 1270046982769180699)) (node (lf 1071961176731410598) (lf 963857191004717086) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 963883583378350214) (lf 8412526029114077249560) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16175112361) (lf 9298122885732774887482) (lf 16175112361) (lf 16175112361))) (node (node (lf 999903581552459926) (lf 3440927) (lf 130855172161606) (lf 999903581552459926)) (node (lf 134702322458773) (lf 1117002668079775816) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133264076821) (lf 8412499009715336232988) (lf 51133264076821) (lf 51133264076821)) (node (lf 9372026984762365821102) (lf 9298240000213807661152) (lf 9372026984762365821102) (lf 9372026984762365821102)))) (node (node (node (lf 92919001325703) (lf 16443547829) (lf 891811143248035872) (lf 92919001325703)) (node (lf 8412526040113556504708) (lf 3277151) (lf 765699903489130528) (lf 8412526040113556504708)) (node (lf 35738221977645) (lf 1008898685172187176) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701855) (lf 9372080983420424912926) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 7822122132367603810436) (lf 9445872513900345131196) (lf 129751499767816) (lf 7822122132367603810436)) (node (lf 33538393350187) (lf 105562781081664) (lf 33538393350187) (lf 33538393350187)) (node (lf 35738356162593) (lf 1026943870007279712) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772459235) (lf 9372080991117006307372) (lf 15772459235) (lf 15772459235))) (node (node (lf 51129237069845) (lf 141303956119745) (lf 120957017227296) (lf 51129237069845)) (node (lf 11216124835161333661736) (lf 783720902490964012) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 13490512009) (lf 9371900836136794882072) (lf 13490512009) (lf 13490512009)) (node (lf 16846266603) (lf 9150593972437638709312) (lf 16846266603) (lf 16846266603))) (node (node (lf 10625756967207516209176) (lf 3244331) (lf 140752253354076) (lf 10625756967207516209176)) (node (lf 1515671) (lf 1135030260728823904) (lf 1515671) (lf 1515671)) (node (lf 48934106488855) (lf 7896071240443822080028) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577380161132323012656) (lf 1112519958971924488) (lf 13577380161132323012656) (lf 13577380161132323012656))))) (node (node (node (node (lf 1335429) (lf 141303419117745) (lf 13289021510) (lf 1335429)) (node (lf 8264866511433774596240) (lf 3522871) (lf 846773490995822606) (lf 8264866511433774596240)) (node (lf 3825541145) (lf 864774701003046936) (lf 3825541145) (lf 3825541145)) (node (lf 66526963769429) (lf 9371954881531346681884) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 148437157003279) (lf 17249018041) (lf 1112492473865175088) (lf 148437157003279)) (node (lf 26940786647049) (lf 3309933) (lf 7674638261661448142890) (lf 26940786647049)) (node (lf 103916399665309) (lf 900815592649981998) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371950412022486253726) (lf 7379481350381815316524) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 7895918115861830975622) (lf 9445881521099733975230) (lf 11811553294) (lf 7895918115861830975622)) (node (lf 846773498580123812) (lf 1080947482781679640) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 141300197728433) (lf 8855139800492854706200) (lf 141300197728433) (lf 141300197728433)) (node (lf 2007269) (lf 9298276001523035996206) (lf 2007269) (lf 2007269))) (node (node (lf 990879889489084564) (lf 3260681) (lf 11409227818) (lf 990879889489084564)) (node (lf 8855301943827497320616) (lf 1116988374428614702) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16040845519) (lf 9150296715071022415900) (lf 16040845519) (lf 16040845519)) (node (lf 139104396091565) (lf 9371972920119112007752) (lf 139104396091565) (lf 139104396091565)))) (node (node (node (lf 1220741) (lf 2023651) (lf 15838576691) (lf 1220741)) (node (lf 55528088969251) (lf 3522881) (lf 6494019607249497178132) (lf 55528088969251)) (node (lf 94902964506261946789871642) (lf 900805697045331996) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14967070931) (lf 6420241643651337650206) (lf 14967070931) (lf 14967070931))) (node (node (lf 10134659219) (lf 2072701) (lf 1112511167710609488) (lf 10134659219)) (node (lf 11342749833) (lf 3473785) (lf 8117504237917893689392) (lf 11342749833)) (node (lf 9298023808194401697964) (lf 954865385248292922) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332555735073) (lf 9297996777246626889772) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 101715631349909) (lf 70926889590849) (lf 108861583835156) (lf 101715631349909)) (node (lf 91277957943850287122169894) (lf 1080949681804935196) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15302557896) (lf 8412490000317058220056) (lf 15302557896) (lf 15302557896)) (node (lf 9076870067985174806694) (lf 9371954894725486215220) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 86441664369572614550798358) (lf 3408153) (lf 114361826410556) (lf 86441664369572614550798358)) (node (lf 31339638464533) (lf 954868683447631936) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080987069898670224) (lf 7379472334386467536924) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140203907735787) (lf 9298276022413756923988) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 1122313) (lf 8389566517) (lf 129754385448974) (lf 1122313)) (node (lf 95119098552453) (lf 3490135) (lf 8191147086930162090010) (lf 95119098552453)) (node (lf 9224227823600260169882) (lf 963857191340261406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218709) (lf 8855392005370522796062) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 83418980840616371656237074) (lf 139105067049149) (lf 81372987424776) (lf 83418980840616371656237074)) (node (lf 129204361732267) (lf 3539327) (lf 1153035862406791248) (lf 129204361732267)) (node (lf 12953575611) (lf 963880281084444744) (lf 12953575611) (lf 12953575611)) (node (lf 141302345474257) (lf 9298113870836938735660) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 120407194837147) (lf 141304358969537) (lf 120956614574106) (lf 120407194837147)) (node (lf 35737416622125) (lf 1116979578335592478) (lf 35737416622125) (lf 35737416622125)) (node (lf 1646665) (lf 7822320290746845429784) (lf 1646665) (lf 1646665)) (node (lf 16712081609) (lf 9298239979323086733370) (lf 16712081609) (lf 16712081609))) (node (node (lf 53328528793629) (lf 3277089) (lf 122059750096976) (lf 53328528793629)) (node (lf 9002839869819446395028) (lf 1026937272601968724) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832804051) (lf 9297942725255005323292) (lf 14832804051) (lf 14832804051)) (node (lf 70926084202605) (lf 9372081019704308629600) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 92919001325701) (lf 974951) (lf 806241101328810020) (lf 92919001325701)) (node (lf 6912548903) (lf 3375457) (lf 999887084515426336) (lf 6912548903)) (node (lf 68723839311917) (lf 1134999474738790440) (lf 68723839311917) (lf 68723839311917)) (node (lf 1576329145255452702) (lf 9297942731852075089960) (lf 1576329145255452702) (lf 1576329145255452702))) (node (node (lf 7822230220957885309060) (lf 9445872510601273245884) (lf 936823494652575752) (lf 7822230220957885309060)) (node (lf 59927477723179) (lf 123154967126112) (lf 59927477723179) (lf 59927477723179)) (node (lf 70922862534689) (lf 1135030261064368224) (lf 70922862534689) (lf 70922862534689)) (node (lf 15772442787) (lf 8265006131814288850990) (lf 15772442787) (lf 15772442787))) (node (node (lf 51131384602653) (lf 9482770506747171569856) (lf 140748226822176) (lf 51131384602653)) (node (lf 106114751783081) (lf 900814492802809900) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027399305) (lf 9371909843336049639448) (lf 14027399305) (lf 14027399305)) (node (lf 16040943787) (lf 9298239982621621616704) (lf 16040943787) (lf 16040943787))) (node (node (lf 88521357598865) (lf 3359023) (lf 130857722298476) (lf 88521357598865)) (node (lf 1466519) (lf 1117018061242564708) (lf 1466519) (lf 1466519)) (node (lf 1108007568553951430) (lf 8412616103305648078876) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 132507192107185) (lf 12013699092) (lf 132507192107185) (lf 132507192107185))))) (node (node (node (node (lf 1204363) (lf 958563) (lf 13959618640) (lf 1204363)) (node (lf 1335331) (lf 3440955) (lf 1062946276330831886) (lf 1335331)) (node (lf 12953526453) (lf 1008889889079164952) (lf 12953526453) (lf 12953526453)) (node (lf 66526426865689) (lf 9298185919634883772444) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 114910844559497) (lf 8389615675) (lf 1112518862144634928) (lf 114910844559497)) (node (lf 10920688686960707141640) (lf 3260783) (lf 8781442906086034505770) (lf 10920688686960707141640)) (node (lf 139100906021021) (lf 1035923581471342638) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329693) (lf 9150368781461153497132) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 48930482233365) (lf 70927023841401) (lf 720910) (lf 48930482233365)) (node (lf 1062952877965025444) (lf 711654512359882780) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 141300197695649) (lf 7379409281792660979736) (lf 141300197695649) (lf 141300197695649)) (node (lf 16443547813) (lf 8265006135112823734324) (lf 16443547813) (lf 16443547813))) (node (node (lf 1302559) (lf 3211535) (lf 130853293113386) (lf 1302559)) (node (lf 8855301943827363070096) (lf 1008905281906409524) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1513271053890756680) (lf 6420223628153316507676) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1135039063399415980) (lf 9372062992111659581512) (lf 1135039063399415980) (lf 1135039063399415980)))) (node (node (node (lf 1543577607) (lf 2056371) (lf 15972810803) (lf 1543577607)) (node (lf 55528894308389) (lf 3227975) (lf 8191147083631627206676) (lf 55528894308389)) (node (lf 105016045559963) (lf 1026906486611935260) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846119067) (lf 9371720695450234617886) (lf 16846119067) (lf 16846119067))) (node (node (lf 14161240211) (lf 68726792364093) (lf 130849266401331) (lf 14161240211)) (node (lf 12416524425) (lf 3219847) (lf 999895880608448560) (lf 12416524425)) (node (lf 9298023808193998979228) (lf 1080966174814896186) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70925010280481) (lf 8265006130714777223212) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 720660063086346376) (lf 70926621089889) (lf 122055723565076) (lf 720660063086346376)) (node (lf 131403519221927) (lf 756691608145297438) (lf 131403519221927) (lf 131403519221927)) (node (lf 15302557828) (lf 9371720692151699734552) (lf 15302557828) (lf 15302557828)) (node (lf 15504023721) (lf 8265042167208377647162) (lf 15504023721) (lf 15504023721))) (node (node (lf 122606352326807) (lf 3195163) (lf 129754989428796) (lf 122606352326807)) (node (lf 93091568025198314593337380) (lf 1035933476740448320) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 8486276978811053899804) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735759) (lf 9150593984532266614870) (lf 140203907735759) (lf 140203907735759)))) (node (node (node (lf 9740205143286557491204) (lf 16980582645) (lf 1112485875318915098) (lf 9740205143286557491204)) (node (lf 99517413499013) (lf 3277145) (lf 8707755000186771390490) (lf 99517413499013)) (node (lf 35738222026781) (lf 1134993977180651550) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232520916) (lf 8486466131094915432478) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 99516071190675) (lf 141304224653533) (lf 93467615510536) (lf 99516071190675)) (node (lf 129205167022243) (lf 83572548526104) (lf 999920069864292440) (lf 129205167022243)) (node (lf 12819325103) (lf 1117002668415320136) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214564942032) (lf 9371909854331165917228) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 8043618172539944263818) (lf 141304224751857) (lf 140747824168986) (lf 8043618172539944263818)) (node (lf 62126769446959) (lf 783718703467708456) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933703852041) (lf 8855337958876459368472) (lf 48933703852041) (lf 48933703852041)) (node (lf 1117024664420122824) (lf 7896107289032050409536) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 35736342732825) (lf 3309861) (lf 14764703832) (lf 35736342732825)) (node (lf 466967) (lf 1026938372113596502) (lf 466967) (lf 466967)) (node (lf 14832803989) (lf 7822257242551085383708) (lf 14832803989) (lf 14832803989)) (node (lf 70926084202545) (lf 9298276037806919712880) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 110512261177481) (lf 2023655) (lf 999897534573559844) (lf 110512261177481)) (node (lf 11342766215) (lf 3391845) (lf 8781641058972081029152) (lf 11342766215)) (node (lf 68723570810909) (lf 864785696119324716) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862871) (lf 9371846801737359360040) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 5838659603) (lf 115457138711704186634747966) (lf 6494019600652427411464) (lf 5838659603)) (node (lf 59927477723173) (lf 136349106659448) (lf 59927477723173) (lf 59927477723173)) (node (lf 96718788228421268288241696) (lf 1135033559599251558) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13134604257418382426148) (lf 8855337970971087274030) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 10478164998020239958036) (lf 3162371) (lf 108862657576996) (lf 10478164998020239958036)) (node (lf 132504104607919) (lf 1026915282369413164) (lf 132504104607919) (lf 132504104607919)) (node (lf 1925339) (lf 9150666008041444212760) (lf 1925339) (lf 1925339)) (node (lf 1941613) (lf 9372081002112122585152) (lf 1941613) (lf 1941613))) (node (node (lf 123705863954577) (lf 3309873) (lf 81369766199310) (lf 123705863954577)) (node (lf 1368215) (lf 1117024658312331376) (lf 1368215) (lf 1368215)) (node (lf 9076798001593970114710) (lf 8412670146501176623132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419363537) (lf 12013797408) (lf 141303419363537) (lf 141303419363537)))))) (node (node (node (node (node (lf 155655) (lf 16175177905) (lf 16577282090) (lf 155655)) (node (lf 106113677893777) (lf 3506485) (lf 765702099425329166) (lf 106113677893777)) (node (lf 4362543157) (lf 1144052853146370172) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348809) (lf 8855401011470265925660) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 7379454317793297612932) (lf 13872528070710259515480) (lf 891811143919124522) (lf 7379454317793297612932)) (node (lf 15503581351) (lf 3424615) (lf 936838888352776228) (lf 15503581351)) (node (lf 95509714816837451367415836) (lf 1080958478233501740) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202699612319) (lf 9371900844932887904296) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 10268893319) (lf 141304358887647) (lf 8781587002582412951560) (lf 10268893319)) (node (lf 103915460059301) (lf 774702708119928856) (lf 103915460059301) (lf 103915460059301)) (node (lf 141300197744829) (lf 1144050654458658936) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876195) (lf 8855401021365870575662) (lf 1876195) (lf 1876195))) (node (node (lf 121506572230805) (lf 3416479) (lf 129753378816036) (lf 121506572230805)) (node (lf 106114751766673) (lf 810743599766863918) (lf 106114751766673) (lf 106114751766673)) (node (lf 893009) (lf 6346391615862070296604) (lf 893009) (lf 893009)) (node (lf 7584194605) (lf 8855401035659521736776) (lf 7584194605) (lf 7584194605)))) (node (node (node (lf 1409359877) (lf 111830139851395718072385586) (lf 2023512) (lf 1409359877)) (node (lf 11476967587) (lf 3326269) (lf 130849266401294) (lf 11476967587)) (node (lf 12953526425) (lf 711654512695427100) (lf 12953526425) (lf 12953526425)) (node (lf 103971162662587912732344344) (lf 9298239962830412316700) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 114361021759633) (lf 16980598971) (lf 1112518863621029958) (lf 114361021759633)) (node (lf 11342766245) (lf 3482023) (lf 9445804915917683802154) (lf 11342766245)) (node (lf 139101174472877) (lf 837768496401563700) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329681) (lf 7896017206044386557996) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 84628054252200188107210772) (lf 70927023808609) (lf 17180917774) (lf 84628054252200188107210772)) (node (lf 61026184060967) (lf 837755301926486044) (lf 61026184060967) (lf 61026184060967)) (node (lf 9445602264933595480224) (lf 6346436649659320827928) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040911075) (lf 9298059832039456702516) (lf 16040911075) (lf 16040911075))) (node (node (lf 34636831121423) (lf 3178773) (lf 11811881008) (lf 34636831121423)) (node (lf 417811) (lf 1008908580441292858) (lf 417811) (lf 417811)) (node (lf 132506252353737) (lf 9150341751067296202780) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856897071) (lf 9150593983432754987092) (lf 62129856897071) (lf 62129856897071)))) (node (node (node (lf 4764852231) (lf 2007157) (lf 17181892736) (lf 4764852231)) (node (lf 88255274414894044026257412) (lf 3178833) (lf 9445804903823055896596) (lf 88255274414894044026257412)) (node (lf 105015911211163) (lf 1144000076923781148) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057693) (lf 8265006123018195828766) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 46732801122323) (lf 114852565098911132447113276) (lf 1112519964743286878) (lf 46732801122323)) (node (lf 10994520702001000833058) (lf 3473789) (lf 8191345269503022563398) (lf 10994520702001000833058)) (node (lf 8523358271) (lf 963875883037933632) (lf 8523358271) (lf 8523358271)) (node (lf 106390194929469984315408416) (lf 8265042159511796252716) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 1269787) (lf 116061638510497148122693696) (lf 90170288537626) (lf 1269787)) (node (lf 8781505959783715651750) (lf 864777999202385950) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1468229559387742214) (lf 7379508360984463310872) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15503794345) (lf 9150539925943575281722) (lf 15503794345) (lf 15503794345))) (node (node (lf 8191210140627843104918) (lf 3391773) (lf 120959567364166) (lf 8191210140627843104918)) (node (lf 103915996881045) (lf 1008916277022687304) (lf 103915996881045) (lf 103915996881045)) (node (lf 981902380739747986) (lf 6862972507520915324956) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9372026984762366017742) (lf 9372081014206750490710) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 84122371432583) (lf 16980549845) (lf 1112518860668239898) (lf 84122371432583)) (node (lf 8412526040113757855906) (lf 3342685) (lf 8707863086577828479002) (lf 8412526040113757855906)) (node (lf 33539064438813) (lf 837761899331797032) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 9298194927933650157598) (lf 1826911) (lf 1826911))) (node (node (lf 117110136348821) (lf 139104664395965) (lf 9127526408) (lf 117110136348821)) (node (lf 8633913991695749628042) (lf 95667176431662) (lf 9445732885811436437596) (lf 8633913991695749628042)) (node (lf 17114325151) (lf 1008923973939626070) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214430625952) (lf 9298239971626505338924) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 33537319477275) (lf 141304224555201) (lf 108862389141536) (lf 33537319477275)) (node (lf 11215908654132681343016) (lf 1080956278874701864) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 13490512009) (lf 8265096191712208519192) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664285675688) (lf 8855401031261475225664) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 10625756950164884652056) (lf 3522857) (lf 122060555403356) (lf 10625756950164884652056)) (node (lf 1515699) (lf 1035951068926492768) (lf 1515699) (lf 1515699)) (node (lf 48934106587207) (lf 9297996768450533867548) (lf 48934106587207) (lf 48934106587207)) (node (lf 70926083956785) (lf 9127780360) (lf 70926083956785) (lf 70926083956785))))) (node (node (node (node (lf 1106053) (lf 17248952529) (lf 16577331248) (lf 1106053)) (node (lf 123705863905425) (lf 3424567) (lf 93464394285070) (lf 123705863905425)) (node (lf 4362543145) (lf 774702708455473176) (lf 4362543145) (lf 4362543145)) (node (lf 48934106505241) (lf 8855446047466539712540) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 1400971) (lf 13872528070710259286072) (lf 1071955129014272042) (lf 1400971)) (node (lf 22542605918217) (lf 3195245) (lf 990882084149723172) (lf 22542605918217)) (node (lf 106115557187741) (lf 810743600102408238) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161194654) (lf 9372080988917983051816) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 10671546503) (lf 140203773386943) (lf 10737680398) (lf 10671546503)) (node (lf 130304007577765) (lf 963853892469833752) (lf 130304007577765) (lf 130304007577765)) (node (lf 106115557171377) (lf 6641530511643681980440) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443613413) (lf 9298194936729743179822) (lf 16443613413) (lf 16443613413))) (node (node (lf 121508719763613) (lf 3178761) (lf 103365502009386) (lf 121508719763613)) (node (lf 132503030800529) (lf 1026916381881040942) (lf 132503030800529) (lf 132503030800529)) (node (lf 16040730831) (lf 8264852999531353325596) (lf 16040730831) (lf 16040730831)) (node (lf 139104127639781) (lf 9150593976835685220424) (lf 139104127639781) (lf 139104127639781)))) (node (node (node (lf 11074084997) (lf 2007251) (lf 16577691740) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 3440961) (lf 8117261028144852451348) (lf 8338730055520019054755)) (node (lf 16711622809) (lf 810733704497758236) (lf 16711622809) (lf 16711622809)) (node (lf 14832853203) (lf 9372080982320913285148) (lf 14832853203) (lf 14832853203))) (node (node (lf 1543675923) (lf 16846250171) (lf 114361222496336) (lf 1543675923)) (node (lf 97318121808009) (lf 3408249) (lf 891809489148756016) (lf 97318121808009)) (node (lf 139100905971869) (lf 1080962876280012852) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010313305) (lf 9297969755648862617644) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 84122774184073) (lf 70927023611969) (lf 93468420816916) (lf 84122774184073)) (node (lf 61026049810447) (lf 1008892087766876188) (lf 61026049810447) (lf 61026049810447)) (node (lf 14295834757) (lf 7084324427007554584600) (lf 14295834757) (lf 14295834757)) (node (lf 15503777959) (lf 8855401024664405458996) (lf 15503777959) (lf 15503777959))) (node (node (lf 34636696870927) (lf 3293461) (lf 130853695766576) (lf 34636696870927)) (node (lf 1466515) (lf 1135009370007896122) (lf 1466515) (lf 1466515)) (node (lf 1080987069898670280) (lf 6641602571436743295004) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1648379043718676526) (lf 9150666041026793046100) (lf 1648379043718676526) (lf 1648379043718676526)))) (node (node (node (lf 13355901063) (lf 8121131061) (lf 114361222430734) (lf 13355901063)) (node (lf 99517413499043) (lf 3391829) (lf 9445498662346929029146) (lf 99517413499043)) (node (lf 9224227824150620029098) (lf 837756401773658142) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053766869) (lf 8855337962174994251806) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 46732801187861) (lf 141304224768189) (lf 1153051258992459884) (lf 46732801187861)) (node (lf 1342104577880973346) (lf 3408255) (lf 990906273405534288) (lf 1342104577880973346)) (node (lf 4228243487) (lf 1116998270368809024) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490641) (lf 8486457131592242069548) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1270046982634954770) (lf 141304359002305) (lf 108861986488346) (lf 1270046982634954770)) (node (lf 1071961176664260774) (lf 1008893187278503966) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1035941177416278150) (lf 7379535382582227583000) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16711983305) (lf 8855446063959214129210) (lf 16711983305) (lf 16711983305))) (node (node (lf 1318945) (lf 3178785) (lf 140750776959046) (lf 1318945)) (node (lf 6936804533563976614036) (lf 1135017066589290568) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262711230546) (lf 8486285986010308657180) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9372026984762097385646) (lf 9372026976508780085344) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 110511187370119) (lf 16443416757) (lf 87966836219936) (lf 110511187370119)) (node (lf 8412526040113757855876) (lf 3293535) (lf 8191201133424225517600) (lf 8412526040113757855876)) (node (lf 35738221977629) (lf 1026913083681701928) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364418591) (lf 7822194198753371848744) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 7822230220957885309074) (lf 9445872513900345000124) (lf 130851011411976) (lf 7822230220957885309074)) (node (lf 59926672416811) (lf 109960827592776) (lf 59926672416811) (lf 59926672416811)) (node (lf 35738221944865) (lf 1035951069262037088) (lf 35738221944865) (lf 35738221944865)) (node (lf 15369789603) (lf 7084360467899201519662) (lf 15369789603) (lf 15369789603))) (node (node (lf 51131384569883) (lf 141303419248833) (lf 122056528871456) (lf 51131384569883)) (node (lf 106114751783085) (lf 810742500255236140) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712329) (lf 8265105198911463276568) (lf 1712329) (lf 1712329)) (node (lf 15906726059) (lf 9298167925027583557696) (lf 15906726059) (lf 15906726059))) (node (node (lf 88521357631641) (lf 3309867) (lf 129757271130206) (lf 88521357631641)) (node (lf 2023609) (lf 1144037459983581280) (lf 2023609) (lf 2023609)) (node (lf 103367511432038939215151126) (lf 8265006121918684200988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175194349) (lf 1152996279988445192) (lf 16175194349) (lf 16175194349))))) (node (node (node (node (lf 1138823) (lf 9445818464107209818288) (lf 16577511494) (lf 1138823)) (node (lf 8265006124671624773784) (lf 3309881) (lf 96762929217550) (lf 8265006124671624773784)) (node (lf 8120639529) (lf 900803498022076440) (lf 8120639529) (lf 8120639529)) (node (lf 53332287332377) (lf 8486529180390187106332) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 1215997190170861574) (lf 1153058410315284664) (lf 1112503468981616688) (lf 1215997190170861574)) (node (lf 31338833158153) (lf 3342701) (lf 792726998811541546) (lf 31338833158153)) (node (lf 139100906021045) (lf 963865987433283630) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 7895990184446622285868) (lf 1843297) (lf 1843297))) (node (node (lf 1253401) (lf 9445881518900173848766) (lf 12616957966) (lf 1253401)) (node (lf 1062946280693907620) (lf 1116976279800709144) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 141300197728417) (lf 9297861658262689251352) (lf 141300197728417) (lf 141300197728417)) (node (lf 1876133) (lf 9372080992216517935150) (lf 1876133) (lf 1876133))) (node (node (lf 990895282853224602) (lf 3293449) (lf 120957688315946) (lf 990895282853224602)) (node (lf 8855234388183685070992) (lf 1135002772938129454) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1712209) (lf 9297870667660967264284) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 9371981927318366765128) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 1351813) (lf 2023635) (lf 15839158380) (lf 1351813)) (node (lf 29140078370853) (lf 3547567) (lf 6936768486617095995412) (lf 29140078370853)) (node (lf 94905178124558541550665770) (lf 954848892573876252) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16846151899) (lf 7895981169550786134046) (lf 16846151899) (lf 16846151899))) (node (node (lf 10403094675) (lf 70926889492573) (lf 1062963873282097232) (lf 10403094675)) (node (lf 101716705222793) (lf 3506553) (lf 8707800048277673082928) (lf 101716705222793)) (node (lf 9298023808194401697948) (lf 963872584503050298) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010313249) (lf 7379562415175108132908) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 101715094446217) (lf 70926889525345) (lf 114359142055956) (lf 101715094446217)) (node (lf 97318524510375) (lf 1116978478823964700) (lf 97318524510375) (lf 97318524510375)) (node (lf 14228717700) (lf 8855211858086892765208) (lf 14228717700) (lf 14228717700)) (node (lf 16175128805) (lf 9150666023434607001652) (lf 16175128805) (lf 16175128805))) (node (node (lf 88521357615255) (lf 3424537) (lf 12617187388) (lf 88521357615255)) (node (lf 33538661720085) (lf 963875882702389312) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080987069898621072) (lf 7822194192156302082076) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507192090799) (lf 9372062998708729348180) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 22541666164743) (lf 7852564565) (lf 130853897093134) (lf 22541666164743)) (node (lf 125905692598437) (lf 3539287) (lf 846761398247063578) (lf 125905692598437)) (node (lf 1548349) (lf 1008893187614048286) (lf 1548349) (lf 1548349)) (node (lf 123709890928797) (lf 9150539910550412492830) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 83418980840614172431630340) (lf 141304224719085) (lf 84671522357256) (lf 83418980840614172431630340)) (node (lf 102815948431523) (lf 3178881) (lf 8191345275000580702288) (lf 102815948431523)) (node (lf 12953575599) (lf 1008916277358231624) (lf 12953575599) (lf 12953575599)) (node (lf 123709890896033) (lf 9371900847131911159852) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 120409073901723) (lf 141304358904033) (lf 122056126218266) (lf 120409073901723)) (node (lf 62125695688749) (lf 1134993976845107230) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933703852103) (lf 7896107267041817853976) (lf 48933703852103) (lf 48933703852103)) (node (lf 16712081577) (lf 9372026955618059157562) (lf 16712081577) (lf 16712081577))) (node (node (lf 35736342749209) (lf 3326241) (lf 129756331606096) (lf 35736342749209)) (node (lf 9002857884217955877012) (lf 1117009265149542484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330785941) (lf 9371729701549977747484) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129856946257) (lf 9298240003512342544486) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 110511187370117) (lf 974935) (lf 891811143516471332) (lf 110511187370117)) (node (lf 6912598055) (lf 3440993) (lf 1071944679627096096) (lf 6912598055)) (node (lf 68723839311901) (lf 783720902826508332) (lf 68723839311901) (lf 68723839311901)) (node (lf 12913288357932668993566) (lf 8855247895680004816936) (lf 12913288357932668993566) (lf 12913288357932668993566))) (node (node (lf 1237015) (lf 2089087) (lf 6936642379230459625480) (lf 1237015)) (node (lf 33538393350181) (lf 125353990381668) (lf 33538393350181) (lf 33538393350181)) (node (lf 70922862469153) (lf 1144037460319125600) (lf 70922862469153) (lf 70922862469153)) (node (lf 1053968771944571042) (lf 8855301942174068244526) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 51131384569877) (lf 9482770506746634698944) (lf 93469494558756) (lf 51131384569877)) (node (lf 97318524493969) (lf 954857688331354156) (lf 97318524493969) (lf 97318524493969)) (node (lf 1794255) (lf 8855446045267516456984) (lf 1794255) (lf 1794255)) (node (lf 15772442795) (lf 9372026958916594040896) (lf 15772442795) (lf 15772442795))) (node (node (lf 106113677910169) (lf 3178801) (lf 140753327095916) (lf 106113677910169)) (node (lf 1564839) (lf 1135032459752079460) (lf 1564839) (lf 1564839)) (node (lf 1108007568553951382) (lf 8855337961075482624028) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248952559) (lf 16577101844) (lf 17248952559) (lf 17248952559))))) (node (node (node (node (lf 1335435) (lf 958547) (lf 16577593424) (lf 1335435)) (node (lf 2617548835) (lf 3522875) (lf 1153024867290284046) (lf 2617548835)) (node (lf 12416622761) (lf 1026904287588679704) (lf 12416622761) (lf 12416622761)) (node (lf 66526963769417) (lf 9371972895929856196636) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 114910844690577) (lf 8523833403) (lf 1071955129416925232) (lf 114910844690577)) (node (lf 10920724715757726105608) (lf 3285391) (lf 8707709972986590625834) (lf 10920724715757726105608)) (node (lf 106115557138605) (lf 1080959577745129518) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332690051105) (lf 9371729710346070769708) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 31337759285257) (lf 70927023841393) (lf 14764703758) (lf 31337759285257)) (node (lf 1433647) (lf 756690508633669660) (lf 1433647) (lf 1433647)) (node (lf 141300197630113) (lf 7895918115857467949080) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892455) (lf 8855301945472603127860) (lf 1892455) (lf 1892455))) (node (node (lf 18144022454287) (lf 3244303) (lf 140748897910826) (lf 18144022454287)) (node (lf 1466419) (lf 1026919680415924276) (lf 1466419) (lf 1466419)) (node (lf 114912858284177) (lf 6862945485923151052828) (lf 114912858284177) (lf 114912858284177)) (node (lf 1135037413930598572) (lf 9372081006510169096264) (lf 1135037413930598572) (lf 1135037413930598572)))) (node (node (node (lf 2617319431) (lf 1859795) (lf 15973376110) (lf 2617319431)) (node (lf 55528894341157) (lf 3260743) (lf 7305757411287486660628) (lf 55528894341157)) (node (lf 138001528627387) (lf 1035913685866692636) (lf 138001528627387) (lf 138001528627387)) (node (lf 9224371956933029675162) (lf 8264925058224903012382) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 7748434236364146507923) (lf 114852675792889672658419804) (lf 140746079010867) (lf 7748434236364146507923)) (node (lf 6789194545579406164104) (lf 3375485) (lf 1071953475720118320) (lf 6789194545579406164104)) (node (lf 1564735) (lf 1116994971833925690) (lf 1564735) (lf 1564735)) (node (lf 70925010214945) (lf 8855301941074556616748) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 828750302635278484) (lf 70926621089857) (lf 129752305074196) (lf 828750302635278484)) (node (lf 131404458762415) (lf 774706006654812190) (lf 131404458762415) (lf 131404458762415)) (node (lf 1630279) (lf 7895990173451506008088) (lf 1630279) (lf 1630279)) (node (lf 16712081639) (lf 8855337977568157040698) (lf 16712081639) (lf 16712081639))) (node (node (lf 122608365609119) (lf 3244315) (lf 130854501072956) (lf 122608365609119)) (node (lf 93091568025198314593337364) (lf 1080969473014235200) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698586323) (lf 8855211860285916020764) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735727) (lf 9371954913417183887446) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 9740205152082650513412) (lf 16712114405) (lf 891811142845382682) (lf 9740205152082650513412)) (node (lf 125906229502117) (lf 3178845) (lf 8191291202118238208026) (lf 125906229502117)) (node (lf 68723839311931) (lf 1144001176435408926) (lf 68723839311931) (lf 68723839311931)) (node (lf 1008927827197329564) (lf 8855401012569777553438) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 99516339658901) (lf 141304224653501) (lf 96766150443016) (lf 99516339658901)) (node (lf 6862972516324592599178) (lf 85771571781660) (lf 1071977664975962200) (lf 6862972516324592599178)) (node (lf 12819325087) (lf 1144024266179592264) (lf 12819325087) (lf 12819325087)) (node (lf 1013431976714698912) (lf 8855446056262632734764) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 8043618171440365453450) (lf 141304224751841) (lf 90170691190816) (lf 8043618171440365453450)) (node (lf 35737416605737) (lf 837761898996252712) (lf 35737416605737) (lf 35737416605737)) (node (lf 1477229061188665352) (lf 9150485864056349065240) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1117024664420122792) (lf 8265042170506912530496) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 53328528777241) (lf 3375401) (lf 14898937944) (lf 53328528777241)) (node (lf 516135) (lf 1080981567642140758) (lf 516135) (lf 516135)) (node (lf 134705007206549) (lf 8264979100320919928860) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856716849) (lf 9372063014101892137072) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 110512261243017) (lf 2023639) (lf 1062947929356861476) (lf 110512261243017)) (node (lf 15503532199) (lf 3424613) (lf 6494019616045590200356) (lf 15503532199)) (node (lf 68723570745373) (lf 900814493138354220) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025162911) (lf 8486457129393218813992) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 5838725143) (lf 115457138711704186634616894) (lf 7674638242969750470664) (lf 5838725143)) (node (lf 90673421238059478307651620) (lf 138548129915004) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 96718788228421268288176160) (lf 1117024658647875696) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1603340847750594596) (lf 9371846805035894243374) (lf 1603340847750594596) (lf 1603340847750594596))) (node (node (lf 88521223397525) (lf 3195139) (lf 114360215797796) (lf 88521223397525)) (node (lf 132503030849681) (lf 1080958477897957420) (lf 132503030849681) (lf 132503030849681)) (node (lf 1794187) (lf 9298239960631389061144) (lf 1794187) (lf 1794187)) (node (lf 68727060930661) (lf 8855392028460266979400) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 123708011454623) (lf 3375413) (lf 792718200033984526) (lf 123708011454623)) (node (lf 2023591) (lf 1135039056821846128) (lf 2023591) (lf 2023591)) (node (lf 53332287348821) (lf 8855392004271011168284) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303419363505) (lf 16577200160) (lf 141303419363505) (lf 141303419363505)))))))
set_option maxRecDepth 524288 in
private def p43055 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2acc501543f959a2862a1ec1cf014e02842d6807917d6078c58b543b83b62c12a1cc1d703c62d3aa1bcbed03c62c62a1ac4c109862e22a19c4e3068950aea158b84a8631964a0ccadf28322b82a17c08f011a125c9b6542d95da2bf44948b00a8572dcc4948b80a76b4ed4a0f437589ae0dd2a14cb37124a2cea5c8c7a90f4a2e424c3c9871402507aa13c70510890dd613d8375068950965fe8c0512562faaa11c4d90a51500e13d8344a79b21c420693cca7b313943e55397a72e2fa45fe8941177d4e5e9cb93d9127a2ee29ecc93f12822fa29abd3d926ad4f7e9ef893d124e30029f5c7110a712946438884d26122234a048a5097cf023c138827504e62f9ca018b8ca7b34f649f5542182ee45529f0d3e108054ee6597893316712dae9e093b896c32dac49a8b60a7eb24c45bf4a0989c24fd24c5c98b1411507e1d083bea83b2bb449f8afaa83721ec4508910a833074c5764a4f9586293aa0bcb29127e2cd2a09cb39126a2ca29e0c08d27820234a0954158b5a029a9d4c65904164ea2a09c16502e64552a08c0c91685503e1d484a3083a21a41e953a9811a4ea2078c08d003a004407680f1095e065aa06cb47127e2d4aa05c3e5111a282ca04cacd1559501ea03893512622efaa03cbff127e2f0aa02c1cf03ae4fdc5ab4bfb811e09c413a827317f62e5ca01c7b909ca0d3a9eac41710e24f52a00caff126a2bb29ffd3d30541279655389e4a7fb023c1b993d6a7f7023c1bd93f98a520fac1a253f7811a1a0c0e253f5811e02341d588ad08a94fce59c893116694fc607d80f916994fbe3ca88f0a7db03ec07c8be315122d5a9f5cbc512822fba9f4ca2f27cf2acc55853e5a7ca2fbc48e8beca7cb24cc4938c06a7c7023c1be93d6a7c3007c00b87b90f7e0a2a9efcbe9124a2fba9eec1d9168d4f6e0958989156d0f5e1d483d6a7b3249c4948bb8a7af1efc1a45391811e02341d59390a7ab0a8444693d393ca2a9c55a53d1875210741e953cf894612b45b9894116f54f3644683bd27974ec455753c9a7922fb449a8bb8a79324cc4a08bc2a78f2dec4998b82a78b04149e1c4e70385072608284d9038507160e283f903914f068b693bf82da45129dcc08d27712a262738a88a77b21a447753bb931628d29dcd39322514ede26d8528936f2acc4db539189aa1132544c08d02224e424c6caa7151117462bf818f0cbd04a607d83a110ee023c04685bb10b6033409489b3136a26344c38a511402293c98483bf0ba2115c22c869d26d22e9a9dad3b1136914ae1f2852b09f14ece51693b1958628029d7c8ad12294eb64c68a0b07c94eae51789e39566278a541cacd15052a965538aa4a75312a40cb53a7907a100a9d2cbdb17ce15045e353a390da0f529d0c08d003a004425080f103294e7e43d84e5122a245c41e833d08054e763a1873906954e6e9cd8943126e2f0a9cdcbb912722fb29ccc8a111d60c4447753979782250c5f55395a72a24e448f8bc4a72b2f0c4968c06a72744ac0b4913a931326244dc538f810e4e3a9c8c68903994e3e02c90daa5030eac43d88ad1089482e9058239046e2e7a905cb7d047a2dba1e8c3a907a10f561d483d4a203023c00f801104d609a42568318a1fb016456e50f3811e43cc87e832f2201481e047920b240e0cac940520b86420c8c905538d811e4e2e8bc918d27130bcc8d65387980630144918bc0a70b227421bc3a3086d4e0e49d8c02a7031d2429c537f8e7214e29bec8a112250d2e008853886930d241fb834aa6f71dbc9bb5379831a086a9bbc08f044e0b829bac42b26e704240a05371844a0a2a4d6ca9f13594dbe319815a91eb0eac227883308050f3e1d483ce91e323d441588f0a6db0eac4538452a6d721fc08485bd0bed4da61d5844ca6cf219c479536589864c9e28083e50a574c9c5154145905620ec2f1413d828a0fb409e45278a560fa429353639ee23f3c49f8fd2a6c33dcc7ee89231fbd4d7e0c685dd0cbd4d764ad84db12294d6e21381f70285146e28d850b08054d661fb8522a6af30145f5892f17814d469a883f9122d4d56215810902854d4e48386cf0f9a15f4345535190f617dc41d89109ad70414081868d0afe008a6b3cd671ad635cc2ff8d789acf35946b786031acd359630486151ac94d3e55d89e8a69b0cec3e5534b833e27be0238090930b26144f75349901a16d24eeca7113b94d1e31a8844a68b4c4416449eb957a27aa9a1c03b01254d06023933f8656024a99ec09326234c444f5533b8c72160a99cc58f0ff216ca99bc8050f354cd6020805ea6670c8c1645331885a4cbe42e8896a65b006c00a932b8576021251ccabb14714ca64ec8abd13214c9e5668a0aa64b1cac2a753238236079a990c0150a714c7e0238092a63b0ad4042531b8b1e16ca983c4e711424c1a98ccabb13354c5e0988402a62b2aec4dd5313937a4c4655e899c93b72aac4ed43e18af216c21eec3dd07c213f2987c64310a6230a986c6c5146629e653d8a78a61713041d182c308b610da984c5bb0bdd4c1e43d8683129a2452982c5950f9d4c0e43e827f08054c061d182c308b610d297fc4e1115a114297ec42725f7080c09f52f9898a076c28052f7884e08340a152f5850e1cd2979c407074208fc23683bca5e304242fb42ab85720aac20152ef880e116427d52ed8dd21c8a443c871110d) (q (ReplayFast.packedGroup 6 0x764a37947b09b214840e184a5091e0ff40888ae515d60d145798ae70c160b0c94b5381884e35ac070813ea5fb073c0538a13116a15fc56f92838cc251e26b5c01f0022005c2bd81091ad548d650981cf014e2bd445a857f0cba2bc432192bb0d764ad290eca13039e029c57a8aed12761a24a2381e303c251ec56e8adf020a51dc09f4a13839e4a0c509948314264e04a39948923624a0c45a81cf011a1b24a3c8b29032a295457685a90b5a2ecc5df93950cfa2edc3078601161603845da4a55811a485c0cf925294274e04a39948923624a0c45a81cf0b02023c2938a130a520fec26d84d514aa4bf490e86e7246a02842d69491292e525444b946710be218c15a93a10f320c5c25d5497923a24c46005495980a247c5fe523596022b7c48e93a115fa218444b521da7f2149c04786c9243a029c5738aeb15be129425081910cae2b945748af10586033491a52fda8e6073c0e8947915ba1b240534a558afe4e04a399489039e284c29484db07f60fe48d888b5027e29540b194790cc61b242ef80a7112e2bf448e8b0094ab284c9c094732912073c29484db07f204fc08b8527250648743738a55033e486290ec6c925fa029c56f5219811a452a8ffc71b0f3d29568d888b5243222dc90e8a551676247c4028b3494ab160400884a501c21e742d38536942752248d88425083a10a42138405039e4fe4293938128e647fca4980a70dce2bf45718ae715ba2ba4438891d04e6133c0e880f907422c041f28adf0cfa284c32b8af314f62bc43088a552611524e212841d084e073c00f8011011e1b24a3c949115c62b9c5748adf094a123c572826515d608dc161927ea923004400b80a10b52021a9c0d48923624e0494181cf168e51bc57085ad16a6247c4988b5916aa136c2148528a7f3023c26b93f8a9134e0494181cf2912523e5768b47291b029c3679472a9134e040e7808d12de522436786d528e62b840509479163a065ca45c8b50b02007c00884a509422cfc3ce938d056a0992a3cc08d28f2452aa44c96d12de256c48d9381039e0234053946f16022bec57e91ff28e621cc269889b10921b2c47f8acb159e2b345618abf143652240cb939115be2bac23584398746052421c548988ae230c460878515ca12942468adf15d605a4a43c3a308714e0694181cf0b0202342bd808f27ee071433f93810d9e029c5808af315da13644b7896d03862bec57e83fd020a0d1456e8ae70f9a18443d492bea703073c9fb9283116a46c4a2b8bc5272a24745df8bc12702520e0538aeca70300442d39380a8f70234a36c3ed07d2070aa2bc08d28ad4a0e0e79283236224e4491946d27ee3004a3d80a7160151ee0e793f70b5a2c02a36d283236224e4a36946f16a616b45705283a8da4a0c0e7808d123651ec36781c528fa52045ac9483290a13ec22b8477032e2c72a42c08d0d9e07142bd840f0826104459e8b55160a25a43ad85b300f20282a41c89b10e602340e786cf038a51f448d84e9011e28bc5158ab3159a2ac456588fd0f460d245a087a916a625a42d685a716aa5114a0c8b490826212444581950c3203845a55481a8fa246c5048953168a2d5422f88710826212427d8a2f28ff2acc5588888a8fb13042638b4514122d62a3dc91b28da4a0c0e7808d014e51bc9fb81c50cce2c04439889b28f6131c47f8add159607742088acd15be28ac0cb845709f551ee580889b10e602340e781c50cce04140e183e9097e137c09f8aeb28ee23fc1d1845f15be2b3c5618a1b087251e60b491a8a8ef023408281c3097e07143338b0128b621cc44d88ff28eb28aca38cacd159551b694184e9039e02340ce84c528e651b448d86cf014e5114a0c8197032a115c06080df01c22ba4578840710b6507c9d984faa8db074c0eb928309d222d40e78581011a007c008808f236224e4491893528da51c405085ad166a2c545fe8c01032e065403c8879085e282406f8897096a217c3cc826b062d51c6a39946d033a13a40e7808d002e15eca22941915f62c0457e81950b4e19f40708aef0a9a2bcc5788601255e1cfc2a08af8a8db073c3735283839e007c00880170af651b4a3886c90d96029c8d894451272248c49a8afb16022bf443d867d085e2bcc44b87570e921cfc3aa886315c609ac57b854f15f22bbc574823d0a824a0aa38d46d28e651bc36a9470a8df073ca375473811a47fc92a819f243547fe04681a1035247faa38c1cf236224e4491893516a62d645aa887b0dca16b4a22842f112e1fe44158910a8df029c570546d839e02349fb81c50d921b2c05391b112462c02a35c4e927922bd45f580a7014221e44308897085e519aa34d3c91781519e008801710c2225c2ba842d010d51960d8814aa5fb063c0c886c9014e2bb456e842725fa518e1fc8528a8c32e341618b7aa8bf225c9ab545d840e149aa2dc08d020a037c0e18ae909be136457592ef15d92cb65448b2ca8b3021c05253fb8a4e12942478b3f168a0b0c5a084d727f5515e26c852907da070aa2ac11128a716f42fc54518022007410d84a301d5513e271834507fa070aa26ca3d1556267aa25c091000e052aa24d3f715c1480e9018321249d4f5e04793d68d13073c046801f0022005c2bd9447038a1a2427381c31ad62bd40f18adca88f2b840ed8af4a88b2b840eb8adca88716ac03e80a4a883) (ReplayFast.packedGroup 6 0x4a42d48b63177a2f36a028b18977b284c50093dd0b522d8c0e79491014246c41df887b177a50349988b54977b46c40e7808d03ae074ca398b1516061b2449f8195162e03c6a3380f096c728049ee8b0b168e2ecca398a550cfa183c5db4a139402073c05393a115da4fdca224a018252073c50093f71426029c57f894d0e7d284e0e78a0127ee04a4509894d0d9e2866a398b569427073c50093f7077e21ec09491b114262d5ca03947318062bfc33e842f112e49fc52a8be310c22f3c3008bd8942746c40e78a0127ee0efc43d81c9142650345aa4a13942628041df81d328e6295433e86c914322f8449f8bde9433073c0468a1915fa2cdc93f8195179a03843008bd6943324fca0e860d24fe2f2a509c1cf14024fdc43d8129011a2f0c5a3894d28e619f439f81c914aa2edc3648bc10c0651e45da8b2901c20652500c3bf039e4bf405393a0877f04a40e7808d077e252c4ab8bc317da076ca1b93c516ad0efe0e78011002e15ec8d883bf14024f749d08a89014e02842d5854d010e1d045098757287a25045888bdb274a52249574a138af6005c2a68bb9176e2ecc5de86bd0a824aba500c1cf27ee5054344d44515d90efe0e783bf282a4fdc43d812915c22bfca398a550cfa072439f85ad0d122bf239fc1cf014e50c437346898b5a169c579860d15dd0efe8d888f7039e0efc35e868924364a5a344d1b10d7a1adc35581cf011a076c0f084f312824af495d92a91ad61a2409f819127862c72344c42f28f62d521dfd1b127ae282443d8129039e005c2bd8bed17722e9c5c688a10d1250d427a84f30746028403c927f00aa2d8c5e38be703922fac43882a113be2b345058a1907ca03dc39f93d5077e183430c813f17b62f4c1f383e910ce16f4422937d0bf21cc42a7473f9036213c441930b173a4f3c95443bf81820a844f08ac314024f541df8619173a03945e941c9885e4cba094c1cf002222d4509921d02521cfc97e81c917722fbc504868927ae028403c927f286a2d8c96191b128d614da961c40f14122e9c22f891b12a213ec5f58a2f10e22124a3f4bef8e7e284c0e48bb9039e487409492fd17de248c40791b08393073c509921d02524bf404692c312b2072439f8a130afe15ec5a7869128e54bf62bd85af24fe16d2961c129084e073c97e473f8252073c39f92c3084e4bf629484db25f94b0e0e781290e7e46c449d892124361af494bca55168d486e046810528ae070c2738bc48e7f04a490e8a13116a073c046873f038a04140e1890b09b250ea39fc73f0252487450981cf0afe15ec04792970d22518493f85af0ffa0d245a092170d4a4b0c90d929aa8c31cfc570521b865e486a94bc73f0252487450981cf0af64a5c93f85b50d1225645a352978af616bc5a487fd27ae25445a08b550c3e485a39fc129243a284c0e7857f0af6076ca3986911ad61cfc94b8aed1782028403d89510b5d4a5e509812928e635ac0ed921d039e295430f873f15da2ecc93fc07b01411cfe2bd842712b2050c2d7807b0b6904a690e8a13039e15ec39f812915124f7493f89590b5e4a5c2da53818c46485a95fc5af252f15d4050527fa4fe1cfc509812915124f7426d81cf236214a449986bd085229545aa527f8e7e284c0948a8927ba136c504921d039e007c008808f16222e9c5a7947303a22bd45979297120e149c9fc927ea52f02845048ba709b6007c008808f06924a5c293927f8a521294250842504ca2deca308b9d16c608dc93f52978af62564a4141298e7e487450988b5039e023404792bf09ce070c1fe834527022c445ed8b8d02522ee49cd945712aa485c3088bea8253284c047873f257e139c0e7808d03860ff41a29381171a28245d38bdb1622071490e88b50d12117c0ee841101422cbc02a9489252e485c9549461120e12ac8d88b9d28d604a45e954898c1e15d45e35381811e1cfc95f84e7039e02340e183fd068a071490e8a13116a4e045848b0f291224ec34491b10142241c90b86070aea2c32a44c08f09ce02340e183fd068a2c24585939b28ae25549fdd2170c122c5a9c0d2bf0e7e487450988b5039e078c0ef93812736485c35e86230c1646c45f08955176d485e0479216a73702340e289072362515c9cd87f9177d4e0604784e7011a070c1fe834528f6160400f80110af62b9c5918b8b014248d429085af094a128403e879d04ca4e345b652bf8e7e282450981cf0afe02342bd808f0d1a4f74a399381169e2c145a68b450142077c3058b1d252e494c9fd843312b2522c954473f9426073c2bf808d0af61cfc34581c528e62d345a78b0516b2182c33492bc8e7f1cfc97e921d1426073c2bf857b28ee1a44a399381169e2c1405092bf290715d42d752bf811e1ff44b5834916aa2d043119217a52e485c19792bea8ef023426c811103851cfe90e8a13116a073c2bf808d0af64f740e2947b0d16044439f943b901e25da39fc87f002e15ec8d8935728be20bc2fc85690a9e1cfc2d75439965e248459d53dda7ba2ee4a1c8b10a7bb4f74a1d8b0aa7bb078c9ee53a18d122bb29c0c1cf011a0714a398ae0a5fb284c0e7857f0af646c4a2b869128e62d3c4908b58a46b136c4ac8528a43b284c0e780a715ea487497e923527422b7291ad44725fa487450981cf270248d2a23c1cf011a0714a39946ea743073c053808d011e))) (q (ReplayFast.packedGroup 6 0x2f6e32391a897af023c252818f15ca0b0c94a86b325312f3e0b591a0979b50445824a5594aa2d025dec08f06e9264e555899297732bf44998af497674ee459b4b6383622b825a4caff03e646c40948581011a0044047801d229644548c68b4904161b4436b821103fe46ac8d481b1117622dc58e91a1235a05b489880eb0916127c5a28b3f0f3a0b0c3f98b4b86922d025a4c08f231a02348a58aff03e646c4094857b0b6a2d245a591a9031e4e448d0843315d52d2e047918d222a22dc8d687f3069246bc1978b8d0d5e469a5a4c08f231a44542bf8661235222dc8d687f3069246bc1978b8d0c8e2c8a588cb11164e11a45904b1188d611fc5b84ab1865e2db20f9c1290a2e4e442c0808f15fe2bac1df8b4903e62b845a5846508d22ba457283150632097c3cc896b15fa2ac45884b4b95c2145c1df857f011a15ec9289215156206c457e92ad12aa1a425a4caf515fe15fc3308adf0c8e11ac9554ab1909221c428b83bf15ea4e44575889d123603c4046808f02922b7c1018add01f2188c20c888b155e2ac455b8ac3156629ec5608a771372049c06081990c82230c360843303624832588caff0b020234047925108ca11a45748ae5062a0c6412f88030f310efe9c88aeb011a082c0ff8adf15c211ac0a4925083a30d1414387c68253458c078c129077e2bfc0e880f1039e12a45a4852683a307441df80f1039e2d2c5888b4996920efc07881cf0af6253c4b28a190b6a511a5a5cb49025215fc9418b3896930efc0948aff03a20efc07881cf12ce2c46a2b8ae094ab2cfc1618b4483a30efc0788129039e004400e9473162229540ea81d128f22bfc57a8add0d96195421385270a52128c1fc80f3027d2c46a3983bf01e204a458881cf14322bfc254894f0a4d2c461df80f102524ea457f4a55877e2b7a344cb2316420b0c59343bf81e2073c05383bf0d124ea4a0a89672362149c9fc8a5528e61b24a4994790a52284c59a84db285129561df80f1039e1a244b385270922129c9fc9457011e2d0459f8b4505864632344c3bf01e2073c0468689038a51cc5a78a5512ca46c435586bd257929560e78b108d131a245884a198afe15ec34894770d151a2605080a70afe004400b857b12ca16aca2b8a190d210efe0e780a716922d2c1df868901e213a409481cf0afe15ec52a8b5728ee4e6c3454b4b96921a240e780a701e216042bd94150d9e149c9fc9493276e1f325a4c689039e029c0788129011e0d245cb8b49282a1b3c3648bff0a4e51e4a498b390a52129424784db17062ebc60382c30f524a725a4c129011e0d245cb83bf242d286691a8427084a021a344c129039e02340e28a18877f04a45f681cf014e03c435e91b1077e4bf458c81d90c162d5ca3b8be2877f25ac2d58c030c3e2f3a078c129039e0efc078868917862fb4603892f15fe46c4a1d80a6961f50245654a8f957a2a3a344c3bf039e1a24a3d80f1140246c458789791692203c0534b49839e02342bf81c50af61a2c08881c309be12fc333947b15ea2bb45808aeb03c2078c439889f15be2b7447f813f15aa4eeca2d4b0f877e073c344947b01e228048d8857b0e7e16044ae87cd161e2c442da8af516022b9c90b87a90d764ae2588c57b257e029a587c1cf17d22efc0f18afb162a2bce97e80a69403246c509935681e3073c344947b011a07141df812901e2280405394150d9e46c45798a13161e30044948bfc961f24b45884af3a72a2ffa500c12915fe2804344808d039e071433f873f28f60efc2c0857b161e46c44b1895f0f9a2bf456e8af315ce184490b4b0f923650b4509c879265d28061df8b010d12073c04681050386137c575889f10e604a457f84bf07f60714333947b027e28048d888ff0d962b2ca3c8acd15be28aca2d4a0192360724a1640f1839e1a24a3d808d038a0efc0948bc3178a2804585810503860fec57680a70d9e1b248d880f1027d28060e786890e7e2e2c04681c50cfe2edc1df85810af62bb405394150b521f345d9860f242d1cfe046808f289d1a261df8129039e15fc046857b0d1246c45008a1317862d1c5e294730e7e1a54364887f28f22ca40ca8aed01e30284a0a8bbf124a2f040e480f0942746c409481cf0afe15ec50981d728e61a5443f8b0f180e2c6c580941503923004588c93f18092c3e43f81cf125224b45879415162a2ffc0e48bfc961f21fca228afd03922bfa509c1cf16b22d5c494892d16aa2d4c43c81c9282a5112500c68923620efc2bf857b0d2251cc5a78b47125e2d62344c3bf039e15fc2bd868927ba1a44a23880f25f91a260e7948f0252073c50094450d12029c2d481d716922d5c4af8b550c4a469a500c91b0252073c0468a13014e511ca37941915fe1b2c2628195032e12744af80c101c2037c22b8aeb15fa2bc45748413109a28049774a13923604a40e7808d0d9e1b54a399479290a2d5ca3e8b1d12be06540cb8b550182038406f845716962d0c27d884d14034ecca0f4689839e5114a468b04877f04a450083bf0d124f744a68bcd17851a261df8a13140204a40e7808d011e4fdc0e28a892742241c05083490d1225245878b6317722e2c9c08bc0961f023c1a48b11161e4fec5844b63811e0d240f18b8d17b6522490b4689a86e2f0a1dfca13077e073c2bd868927ee4afc9d0468994021a2450093dd1426) (q (ReplayFast.packedGroup 6 0x1ff42da45df831e062c2f141f381e2004400e816303e62f342ef83c501d604d48b145df83e6115c09480f1011e177c44b891b140628d45a38b5728fa2d5427f8a2b159a2b2c5ed896929022d4c5ac8873113623f43d187a916952f6e2ef8a3516ae058c2bf866117b62d3a5a1c80f0b5d28d650188970bbe2f3490c81f302c604a4078857f0af605248069163042e086409980a5146a1a448044a358b0215ec0478a09097212dc5d683c712a20c5c3cc874f0b5d280e44b85df243204a44408b4314062d1c0a4900d146a2e925a1c8970bbe48640948b57029240345d78a35941225d2501c897123607cc22b80f10826140c51a8a37159228bc5598a031102177c5e680c1243204a4424941f17c228244ba900d16862d641e3849311362cfc460877d2719403607891630da6402688a8beb836246aa5f0c8971236177c5e6921903e6115c0b1812901e2023c25c84b7078e0c5c3be88c91182191c44e9163222a2e9c5a281b10da646aa44bc5df243204a48d88897166605245e28a09174a2f3e5d7893517592f169c390f3178624745e24897979a07cc0b18011003a21e444b83cb10c203ca2efcbcd03e6058c09480f122c62f845f583cb0bbe0fec5e7900d201246c2806cbcf011e07cc5e6812902c603c48b18be117d60f1c2ef84df09720c5c27384e312ee07e48064bcf811e07cc5e6812902c603c48b18be117d60f1c2ef84df09720c5c401812903e6058c2ef8bcd01e2458c5f08beb09ce0fec1e5819d179d43ce4948935180d177e0f98bcd0252058c078916317c22fac1e5819d0bbe46c45a48be2a013225c5fed4071782300c49c8bfc97df176442245df8b02023c0f98bcd0252058c07885df22c62f845f583c7201212e418b8bef212b1c443cc500d8252160400880170af61f343cc897312ee07f43a7875101062b9c5778ae321fa43ca804c08f17c202340e683fd068a03c48b18bcd03e604a40b18beb078e16042bd8a09092640243e6879d271a2e145bf8b6d0f5246ba804c12902c607cc5e680f122c62f845f5808d1412073420083cb033a40245e7d1b116922f3ca2f50098252058c0f98bcd01e2458c5f08beb011e023424981cd025a0ff41a280f7078e246c8069009222a463484a8803271942565b98b0716da1044602c32d26c92fae0468011003a12dc07584df025a07325f0c0f122c62f340f981630252023404781bf17c220c441583cb08aa12da5f0c0f10bbe458c0de81bf179a07cc0b181290022023c00e8be103ea07f407583c717d626e48d8897b12ea282425c831717df20245f74beb802200745e6816301d60ea443c8403112e04a45f54befa35216148d24beb803e005c2bd808f17de029440785af12ee1d6c3a18bea97df007c0088017011e0ab404387550e8625dc5f5c28b120e0d225f0c0f10bbe458c5f08879112e1b4c57f8bdb15e92fa60488be780ba266e4cd8abb131d2f860789163033a04a45f091b117c72f3c4dc4be1811e463488a81290da625ec4ba93d7120e46bc5efc32f15cd26e6a3493c927062faa2efcbcd02c604a4078857f0cc2198c2ef8bdf0d9a1b2c34186c920d246c405389b897bf15fc0b18663179a177c330819d025202340e286d903fa46c45ef81cd07f6139c4dc4bdfa36204a42008897179d2f3690c8163025203c42bf9163201e4454898816d2352198433186cd0db246ac8d881b1179a2f3a5ebc3ed07d207325e6c08d10c2225c1f683e9084607342178bcc979f2ccc0fe8bb9a8022bf2599cb4716ae24d45aa4a0b8d9a19824dcc897285907ce046914b01e2458c2bf81631416198c3308bcf0252004400e86cd0db246c40f989b9242a425495692370362177ca008ae115fa07e444b842301d526e6094808d011e402c88a918d235610cc0d8844d08ee2d5c1df8bae889b02340478b47174a0efe26f844c83e7282c0b1857f0cc21b345e7812903fa07cc88a91ab03622d1c23b8b5683e715fc330820f03fa1b648d886cd0cc604a4008801d242a42549569237036203ac2ef8b4716ae24d45aa8423112d04a62bf812903e6084c1038661077e26e490c8a0ba35205bc8d049b9877e4e4409481f303f60834103821301e215ec0478b2f16722c0c58e8b2701f20e8c2658bb9236214345eb895912aa2cdc43888490832188c4458aad156e2b3453d8a0b13720f94095827100aa0d140528b230b5e09cc13b8b1f0e8e2cca5ebcb1d165e15fc046857b011e1a4459d866d255a4954219929a97732ce448d8bb3287210a4592c4db0a450efe09481f3042615fc1038661041a004400e85170a2246c41df8b2f16724ee45818b371692218443180ed16562c9432180cd24752d2643c8896877f0efc0948517236207cc109857f040e19840fd808d169246a4357864716ae2ebc0a4925297472dc40a48b3e969302345a78bb9174d0efe09485172362141428881f3042615fc103866103f6083404680110af6023c00e83ab14121154245869127ca20cc41580eb23520efc5f68b3916322e8c34e80c924790efe8d894390c8e225c5f541f38252023404781f323622bfc5a4820b03fe0efc56f8ae10a2214145eb8aeb0756282422a8b01106620ac48e889715f92f5e0468bb98292452a5a4caff169207cc8d881290afe2bd45dc8921126e10a45808afb1412136c9eb8aeb0a462b9c5eb866115be) (ReplayFast.packedGroup 6 0x530e18f8092a983172429e54bf809a008aa5ec98f1472150a976c321267a4bb2a5dc03b267d1c261148708a97320ec2fc54b7865e0b22a5ac4fd143628b2a59c71f0bca151aa58c225004552be28f87ff0735526e50f8ad4a5df00d429e471d82fe4bba386c70d0e3a2112a4bc6391581525638f875ca8bf00c4a28c04d0ace02129e6c0b702b54e96284949aa71300d42ee853ca6a7159487953518e561f2a984c03b012104d6096813508054c062c9854c8e131c2439386f6a5df02dc076523d8eea49ec91e82e2a5db0c8416552bd836251940038090a5570cac3d842b78012025a154c2a9056e100a94ad319012548ee48d945ea42f062ca284d65909e4f3256dc91b169129463018a5095b316549a94acd8b1e4aaa44bc595112d2b0e047900c9583165491d490f8b2a243a55ed49729292aee1759388956721ec9a84aab8c463592554c87525d91c9643a87248e4721d4391443b874610ea21ac3a3086917be43b85ee954f21dc984488b90e2222a447c871111d22264388888911b21c444648ff90e623fa47ec87311f90eee1d083ba877b0e841de43c187420f0254fc4c125dd2a66264930095030eac95e4a7f811e4e9253dc593242d28de2ca9294943f28dc50f49e7946e279a4e4ca37139126c655989b094532acc53f4a279452289a4f8ca2913e1271651489c4934b28a44d2400d957a00324eccabd13b1291653d8a4494fb2a9c54049f3954e27ca538cac3158129a65618a7c94372b0c50d49c79586271a4facacd13e9272e56689ca883729c420d4a5d94e22b6a512ca711449040654f810094b72a7c56c4a3d953e29724c0caab1301285e5558a5a94232aac51e497d957625f2507cabb1531283655d8a68904f2aa4413441b942e106a1f2ca1107c926c650783e492ff28341f2410193620402006c97f0019260e4c1800c93032604006497d92fa0032a56c08d0389072643c81c8959713445655443871e510a5edc5c517b54df643d937ca6bb21ec9ae536f811a4dba0aec08d02b90566046815882bf02340af4161811a0582172c08f05c90b7e04782de922321ec488445587561152229c3ab08a5246643d8918922721ec489444f8756113a171c08f05c50b9e04782e685c3023c170415b811a056a48bc87b122d02fe1d780be87a70ea41e952f590fa4bd239ac87d0e694bce42c92f2845f0eb411752f190fe4bc22fac87f0be917f643f85fc8bef21fc2fb45fb90fe17ea95fc08f257d51f6262947ca6f70c249bd4a9d953a29b654f8a6ca9570c049bb54a9856209a2a53c0370bb61c7429e54a58b26160aa41c6312905528e0178227004552862bb865e954329c4550549f8e0e1c54422549d91f21ec2a4dc519291d52660198268a91f0124a4754938a120cfc1cd548f8096100a93dc08f24f552362ca862d0d9a1a32a45c027024201724ccca291331022e15d80898112003c0455489811e1dd419d82e0a90b1b542da546f82461ac40f6426f808251ba133c26f002a099aa41c62f10890af615e8402a80f501c8b449c3930a270a50ac3e5146e28524decabd13794afe3bb92bea9031d9c3b286eb0e6951fe448897aa8f300bc15a826ea8e745948a68169237151be091855b00b951ae01b8538a5ff0eac97f54698c5a197a94cc08f2531519e8f3816f22ad51864558914a8b7109c9ea8142a8771364a1d81ca88a30eac26f8450a8ab048c02e5453a8a6059c0ba9154a8a745b40b79144912f1b3c44b544f99a633244938ccea88f21fca29543d87561142a1dc3ed0a4117e643f85f8a87313bc1b554378ef22112543cab3150d50c610c8215084e148aa0ec5bd108950663ba87cca823041427181c2a81325bc6df540782ce45429fdc57321e526a64c88065957a26a2031c0650002018a9eec56f16854f561fc8520a793176c2ea9380a6b704149ad53c58baa4e0a9e1c87f28a94ee63fc85aea76f1a2c43f81110bf126ae55589aaa75f4f9c53b4a539566294a9d2c7770b054e863bc939b8eee21129cac22d004526ee4dd8abb139d282e3168a0aa70f29344ebca2913ad4e0e2c193818ee61dc4422536589de07a2998c31918f94cbe18c8db2a5cf02342c152d9831a197a961c6d70b614afe11682e6a4771b4c91d490f921e1a4295ec8a7089d288e55e8a22a573109c29052af8bba03b2956c4250a454aae36d8896a55304cc041529b8ae243ca4eaca9f13a927a64f48abb13ed298655e8a60a5331dd42c152978c5a1a4294ac62d120e1b2c348528390ce23b293fc08d016e4dba93dc77505cd292e4fe8a4aa4ab21fc43d8694a4a721fc43d868aa4a3063c10d4893912621124e0ca9f138148f6113831ca477241c34852378062021a467c8cf11b6211290ec04d0ace153a90dc50d0a3a100a35ac3af075a008a356c6b50d5a1aec93d46b5a5ba1ad493a5219a3ce1ab48ef52178e5615942a7521592f61efc4ba520d886631ea4feca7113f943f687e920d0d421ab4973520da1fa4b6434c92daa1fb1a8c35c86af25ad43ce01a85dd0a6d40363b78582a0130214041842b027d2f860188538952b29c454a4693806e14ea347c6930aee1a3a3dec5790afa1a323dac7bd0f6a160a5edc10d0bed2f3643d84e1275d245643d8914969702dc0114acb913621cc48f87a911f928d61d480df08420f4a501c08d011e0efe1d583be912f)))) (q (q (ReplayFast.packedGroup 6 0x17dc1fa8113021a520c11682e5004659ee01b831cacf3163c3fe85aeacef067434655c7808e151215bc2ef06420dac4fc89f713d64c6415b95c688a3229c228561b82be586c0ad567591f219d2b39c18326dd59c62f4966f808e150ab36c63903761a32b35c1b11b1959a63b782e4accf008417256658082150ab31c11b02ca02c406989a72632568a9d5c40f2755598605b965f8882057ab2ec84b110d4d76450867d26b9596e31c815c8503008c35a8281080559660ed8615109a58dc55b8ab914f24eec36287df25f14eae15093ab0a01595e07c81d90255595645188a50b05594e0fa81caaca3134447e564f86460b2ab26c8a1129a23aab25c6d70b695926427888cac8f227ca43564589aa50f2b21c89b11f91efe4a584e50f7e4df2b20c9232c7f131c27e563d898a13f2b1dc7b5122558e62578a34ac6f1854445563590d228d2228c15308a158ce49a841311164fa427e56318ed21e72b17c8a1122958b62c585690a6a14dc39b800f0a9d58ae40285aeac5318b4b13c5950b0552a601b82270e2e52a2982c90726095896a6c927aac47229c172562189ce2462b0fc5790f7a1a2c2738912ac3b0ef414d89e5140956e6adc93ccac37137c54056198afa1e6ab0bc1830c66197ab0aca6913c1584e2be865eac2322249f484faac1f1b2ca6e5549804e55225f7c5e117dd5836218960b8c66057aa6ec59529b95826a69898eabe746d4af985850b0e46e4b0091bcac0f05fc0dd93ccac0b21e43af55318f421e6c4519530ac071c5c9c456018e224e22af9d5f321c157fe38894f2abfb150cad2860b01a557ce8d991a10aaa57caafdc8dd0db219842be8798abe746d48c780412be657ec2c391b7226646f4090911700ba263c98c8a390126150c19785e9237e55648dd55fba31e0104af98587236e44cc8a691bd01620484388911700ba26444c7800d26320884049917b065e53d48df55f98eda1dac2ed95f78baa2112afac221001957ce0139132abe3147c1ce4a4d934a2932a67c0b1299d57be4cc8a4cabdb237432e55eb94222922af4d31913ed579e37786eb004615442a7859117b557963658660abc70c8498c934f267e0024ae355e18b22153aaefc63903954bb617792ecab17562c2c155dd8ed21f32ae7c86d2b9d270e4e1814eabb722bc2c155d9958a2302aebc8a7287957569948244a97b156ca5e55d38c6e1de42c155d1934a5582ae7c25f07a1567e091959eaa0715cca8155cd920e1f1aae5c593270557261958094ab8f0bbc16455c58eea5312ae1c40d11115706197931eab7f26744de814aab03198432f886711462112456c0b12b01138645684e1122556f631995bb839656e626f815ea67b0cbc99e94b6ab6f335c673854119dd56d653888c0ab6716f42f155b1865e5332ad7c1a90d3e55b2ad6c5830c7a18eca1355ab865e08841799345263d56a64d28a66ab4f1ebc55089a2aacb009c01d9549131e4c64ab255a58c2617fc2a155a3833e4c22ad0d5690129567e01d956eab3b1c5c135559b8bd23e1aa67c047033e0034a6755998ace43caacbc1110bf50af615682bcab2b10841e9559380f209aaac8c227061209a2ac7c5c50bf156360c380b702bd52f613780410bd252f2ac5c15f115e113aac4c62d0cb9561e05c95858be2171aac1c251004556060d0814aaaff00dc31e863b0e1a14f2abec4e1115a113a4ddc19f029626ec0f3557b833e27040a54137826e523aabcc01b04d555de9d689df054155d69c094c494af285452b555f8b9a557aab9d311012955c60d481e6aadf06a4352956daac255ae0f3956993aa2682ab3c051080555960cf8090aac702c4069556183520242aafc11d01a55576113830104d1556e1978094aab31da4a62c08d2989555e04685910b05555611686f6aaa71c6ca7a55518e364e22aa7c7690b2a4b9aaa6c1232a9700ec02e554982360172992c5932649551e1908092aa8b26144c140c384420bac12080c31301550e3b494a4aa831cbc2a8553f90c654f62118b48aa770264045553983620252a9bc08d016e03ac1268022aa6b1b6433055338eda54c63b58844aa5f03ac076952d90de0f42a95c86d07ad54a60ce936eaa4f202c46e879caa4b151418f871f0f95548e04686330b0554862f48542a96f0884a5b551f87f24df2a8ec63d0896057a9a8c7690b261fbc9a8551ba97654664cd805aaa2f211439486f6aa2b008413455138e3651aaa4cd49907a503d62a2944d263d03be07a801301dd544631886332879543e3b7830505c11c2e38587190a5a520c331878f0b05543631d88448dfb2a1453486fca9eb1da418794f4aa1706c404855098ede0c14a7054df8062537aa83c8dd0f3154160268a7aaa071c445f055018aca14e2a7fc0370e3614f2a7ec4e1115a2462a13c70f284d53ee190931ea6870cbc9a1498d8af21e6a1f2c98d07c953e62de85f6a9ef1da4a7ac7f50f3553ce3b487ef0f354c5e09c9316a9e3201ca77c7130f3553b611382e4a9d71374a1e54e98ce629b451f54e790ce23baa72c62d0b222b0aa71ca39131d538640387110f35537e2b3804d01055376483868aa9b702c40b6814aa9b322c422854d788065356085810f0045534e98c8090938327044d08090a9a302c40a554cf933a0242a66d345012d532e00c8082a993088416454c78e56152aa62c5952675) (q (ReplayFast.packedGroup 6 0x18b42be857f075e0eac1fa83ad07e220c483082e5067607341a180310046019c037853717c2194410c85171f4d0d0e1d783a906860f9c1fa814101d10d0e0c685dd006a03ca1a0c03b17ce024a096c0e90c6618b42178605031a04cc09683410bba19921a0c7f710f215f42bb896112921f343e3834106760d0c98a87430e560734b3c904f2d12086298ac3410686100a940c18f24f723843324891831e145c47084b68c0b181443c862f0afa1fdc448818f0a2e23844bb8d7929064a041d484b69af31c1c6bc48918c0a03a421787f710f25894319857d0aee224439c87cb0f8e0cec97f82e51f4f1c4438b831c91230f4cb12857d1af2520c1d783ab07ea418417281410676224418e88dd2d0935e639395548c0b03a421788d910c2217c3329685031e06343024acd86820d0c98b4891a94601b4a4446058c6218cc2be94a70a6a14f400a807702820fe4a1e927b05ca0cec18e40e98c6615f40748651031e194c30288910ffa2b3404f820712f625dc42f92ff2d0a529c18e931505c922467d383511af218142be86330c6203a40c7865111220d0ca1e94a7063a0b9400a87150a7922467d383511af21814319863101d2063c329923d11225a2aa51c57f29453e9e6bc863301d2063c32986511f4e5a3c28f833b0ffe25dc97f927b262b005429e52bda62a4c6495e568fa34a5a362c391ac9f4f35e430286330c6203a40c7818d0ca618b442f90c52d1648f418f8fa6ad174bfcb228974a18b147c3ff897a9af3181441888290c6203a4329862f284e5a12302c0e90ca218146bc86532189181643f88790c0a409ab3dc03b008e438a9cad10d0162442a6bcc57d01d2063c6bc962505ca418419d831d0e2e35e4830833b01d2063c2be962505ca0c74329818d272a1944b3d803704d559ee12a853cac4b0eb41169482a913089c017826aa72b4f441e98423242941862988d669af318cc31880e9031e194c97f96450fee25da3e8c58723c11bae2c391ee8a6315f42bb887d10f61f4216bc86f07a9095e12b91a085a35a1c8de826185ee461a089cc851906182464440e9822618cc316857f01d2098416884df05ae53540e642d184c203a408985310c6618b42bf968b039a1004087810b1ace0b44011426181d2044c319862d0afa0984a6c82e505c60eb41168343039a1004a41853191b2176c33242618c6618b42bf851711c212f425c8665075221bc26f81cd0802043c0859395290503a6316863302262f5c2be80152d1a0734130948905ca536428b88e1097a086c33280e910de0f5401782630dd60292130c015022618cc130830306765892130c261022618b431980152d1a0734298851711c20c2c183866520c21bae20083f50afa59e43fe897b10c21d0caaa94828a6309846bc95fb2cf5098631681130c660054b4681cd08020fd4b4794830dd615dc31786310afa5a443e5833b284e0984298967920c15a4613087f10ffa1ffc830d06100620292830d06104355a3e46c886b0cc95a3627184df24f54eae44d964311863ef65388ace9f13130c1ac8273275535e63ff87fd0fe2005408986330c5a15f4a6c968d24f6086c1a187bb12ca0734aaa866507ea10042ed94829ae735cc6bc8f891ab218246af4f898c22182c7c74d799ae63e0c6ab86231f1135ce6bc8fbd1ade187c6b94fbd8c4a18847de4d798c0e18343078d7894eb51c453a568d863a00bc052568b87f6138c6b35689805a0292555c047012d044e55586650bb6044ab43c2f905f645ea69acd3b1a6e1dfc69a56858afa1fc43cc41139556431408955c3909e570a23ec85508fa507c464898b15915a0ea1f8abe9f4f452c88a913101623e9a862c7f10afa4252859c57d0aee418e43e887b0f8d044e3fb81129c9f00a46f9c03b00bd095e17e9178822b013c2a74113842e37cc7278aab0c6618c428b96450a3e143428e82150afa15dc4b887cb10f60d04089811505ca418c12b86f729061d743af807d2d0609542b4904ea13300cc0754257842e393c831866504ae42627d3d1ab22623e9c8d050998a5a1d92831c21720c3145c28f831ca09f15fc1fa8feb80a61ad2089ce4f12e221ec31986310a2e591428f862f0c5a15f42bf8feb0bfa0fd4089810d290608b417286f70046098418e4feb9c9e25c443d86650c5e18b42be85770bee0fd408994830a9e08b429686f69c9f15f42bb895512d61f1a6f9c62f0c5a37cc39585f49be7085c55586330c62145cb22887d1ace1f0c3a196790f760c7c38f851f0c5a1c9ca4196850e561ce48308df32142413c859931f008e17a44cf8a110a8d37ce6f9855d0aae2f847f54df39c9e37cc35090990fca43126f9cdf31c9a052479e5061a0c6418482f85e90d42155c7c1568590fa1c9c8119482acd702c47d24fa782d63e9279fc36b2bd24c7a727cf3f1bee05247274fa5aa723e8698994649acf49ec95f83ad29051f0e3e187bb12e12aae10b857d0aee253c4b287c70e5659aa302cd6715563e8430586051f4d3e867d286171f792aae30e8aab0c223e8208ac57f0042006c00a8115050159f6a478086acd7085c32785170a3e237446c89650afa15dc4a787c7042e18cc31896452cfa21f4319862d0e4e520c1d480ef204640548188ff120223fd47fc85e902d659aab41c31d2d030ad4052567fa35617a48d3567d90fa18bc316857d0afe) (ReplayFast.packedGroup 6 0x5c54344971f09260c3425583d510c621b4b84571f811e4654344970d2e3e080424a8ae705862baab8fc08d22a615fc2bd8adf097207d41078a09163a1a44b8ec1b123bd1a264349639285e12b4344571596ae44748e8808d22a644e405884210afe15ec18f8fa523be5c74b8a88692c722b7c0fa820f01324dcc346571d86e212ac56f5715ae1a5c54b8b837f15be5c6e0c797198b0a4772b8bcb3504022beab8ac5810afe1f4c3ce91e10fc21e143eb91e516722bfc8f181f115812d5e0469153011e465489c911d0842160409f916b020a05940cf8ae1163a029c0c984af092a12ac5ab8b3f14aa0dfc5a9879d0f0a4782b89c8e90f392ee65a48bb8ae2302640a0570f8642551c04a800902920b1ab86cae504022c82b83c421025a007cb838be100fe09a2b85c0df0afe10840c783d32c6a21bc32e5709966e2cc44258b2916722c9c2609632ae0f096c2968084ae0b5c14322864717b15c16595864316715c0e57a8022ae0325245094b258852255459256ff86565b52b7ec2870699242e48581bf0d212a7654e8670ad9b5b3433956fb934a29cab7cc0952bd20daab7bca4b06d5251e27888bb128d5bd617b9438a6670884999565f8c66597ab79c8e710895bbe316858d2ddd5bb631981892dd95bc697f868eacc30614b30403f807a00fab77c6c90d215bb6220815cadd7088416656e9a9760cacb73d5e906d15b9647c96d4adc74e04b1456e1aad24c22991c17326455b7e21582beadbb0ff415f56db8da216c2a68c16529a15b6621083ceadab5b5404956d78086068c04856d593462a843d856d3805e5572551c7af13e327c455156d18b1615acb67c04d0a9d5b3653989a5012126a603089a901a15b2e16f96c98042057ab63c16100420b7a928c51324a1053e219816f029d56860cf95a103d106de05d81b702b55b1620f83cead8705d49b256c1855e02641ce56a786261dbcb5356bf865e0d02b5ec0310a755aee20683c0ad730e8c2658a14ad6f10840728140ad6b129c47856b383521f0ab58c44105c55abe40285b2a9db0c24a7656ad8ed258a4a308582aa4b011c98c8a392a4a024aae8d671008e574452145438ab601042f494e90a855aae2b98be0ad53158c29a567794724c64023966f01221794b3b56a7844e110417256a580821512b51c6c90b615a8627b86bd03d95a7e11382dead3b1c4c3d0569b8ac614da804c10920115a6604f85b6ad2f02f42e356958d9e20242d7569190ce178ab3fc6bb0aba048cb3f859c8a1f143c1ca55ed91be1e82ab3c62d0d9657b2aa0c62d15852a9e07f8aa6a8ff10344454fa780a25502796c04f2acd3cae03c842b02753a8e2c5858d0bf903be07788e323c136be487873481df238c47391bd1b5e51fc0778fa710d2238c433886510ba20bc75188910a6a3b0c8c390ed076e04847958f331a96180c79685652c113a8e35c86bd2d2245c26d7c8e710ce238c077947f237a3a8c6d7816b0cbe18cc8ac4ea391ce238ca3f8fa710d22364a2e94a7237a46b48c3831d09e20edc17b8ea29b5f239c471947f237a21a4a5391ad230e0c741db82f71b5d5a4e35c859cad23027c8eb52ad90261d9a6f7c38d255937666ef8def08b23762a3fc8e310ca4e2489f403f807e4eb2a1ec2b104cd343e9e9888c81df219c4328ec30cb2219c434943d01de238c43288e728fe07f489f88910a7a004cb3991bd21da47848c3915902420edc0b58d0ead1f522cb45d5ef0b395a263f3859cad0b00eca4554a58eea5292a3fc65901de224489f917128fe05c48de547fa37a43b48c3811b076e343aa05c291281550f6432820f287a51fab3fd5ef00c5531e2c994c6ac4b109c2925609821217e2af0c3f907d2050aa51c54d0b461644372548980825482a3fd389027950f603d8be0a50322345348aae9873310c61b860318710b5616a8582a42b310c30a8c3aa18b004c29e5061870e149a827c02104d53e9e46c88e323ed3b0e018853c9d631794b374eaf83624c22750c65510ce23aa728c68309ce245a726c67d12ae2acc40086e49c970e44a0a4e358bf257842fb4d6790e2106407c89b0959b1c34448c0370a791f0e01d960900bd19467fc903103623fc2327c3ab07522242302c2d1235a468417a918c8a6738d474b866b1d3114c6b3f91a28a3b2364a3f4343831e12e216bc2d71d863abc22c8eb485af0b5c75884651d450b5e22f84711d4104b607282d6820f393472886091c9503a61a1812d01d215f4566864f0bb6041c299851d07de109ca41897b12ea1ee4aaa451d959a041c29796790a6604b432790c50bba176c3288605068603a431886330afa05042008105290655543e18d672d16029428b8218820f2b342ee85db0c9e181409680e90a62485428e814108025894083453186862b342ed812d0c9e177431680e926d6181431786310c6615f42bf85770a62359cb1294832d16041c28b8141017e25ec4ba83eb00461ee4aaa852d0a96014a566cacd068623647d341078afe040e083810300453e9e2be87f71af242cca414605806218145f3c5730a6d2b36940812d01d218c43198665218a5a2c101897b242a1fc491e46058c6618bc0748133026202fc0188139068604b432785db159a25d428b8604959b15fc43d89092c4a523c0114605825a03a41a186310c665a2c8308acd0fee42ca1a1c0e90c66))) (q (ReplayFast.packedGroup 6 0x5c5632c8196a923004400b80a1014e524404385ab272d5c361c7879aae17107c436825b07a95c265948b35127e54fc59b5707882a103c5855701a7ce223a9cbc91b2a7e4e5ab2cc28d039e174400f8011160e2c8420a8209040e07c45bd8b7328fa2cfc4d980f90a0228bc9f389b7111e049c5c080c10846218c1ea874f04d1592e00f8011217d54f624f8318aa5f08242d75071913e19b447f49b3923624ec4a08b83170221a4a9e40458822023c936907113624eb451789b302560154050843306a213e2021c043008a26c2a22c08d03e20712a16c42307a5505e073865b028a4d9aa00c1950c82230a9e3c42310c60f42994c65501d94b9638d83130f3d49d625784ad16414896255849516e1485e9e38b80a17f1c6c13450bd895e42e6a0b8b36a0df2004b2543858b02023c20f8253062a0c6c1e8838510da21a43cc48738ba215fc046808f08662bac5049391285e280c9b484dd16022bb457f944515c22b9c4399217124606c419790bd20de42fc56090b89773246c5dc521795ba1044046808f08be2bac5048a0326d21374580944515c22b9c49180f917db0c846024b4f95da2bfc5728afd1092124cb1984c115d5252e00885d1003a10742bf8661242e54bc10a84d910de023c572894b0a46237418c494b8b02007c00880170af6007428f830f06de0e245a488ed11422c043e68afd2e062b9c57d87a9124e4b923dfc48b272117462e8808f2329174691285d101be03942bf808d22a645ac4a587bf169e07d4107865f23ba05bc8db8bd3285e12b45d14bd3ae0a2fb43248bd2969f252c04691530ba2037c072857f169e46dc219816f15d64774a178662969f1efc2e88ae501ca2bc44a5808d22a60f1c256927515fe19248ee47bf929648948b5808d22a6174421082e90f7e2d3c1e3918105d60bcc8d391e1079650348f24b4f811a454c8db843308e62bac9c88aec8797246c1e58513169250b45768afd14122504a008aeb15ea4c1c99447bf85d2252c2e8922522d604cc04691530f7e474406f80e5084215fc0fa820d041e029432f91dd02de46dc1e583c723020bcc8f0940d23ca2d243599357169e28240a48ba6a81b16049e7c80b16ab237c3ce494ba44a45ac0469153223a1efc8e885d101be0394210857f0af62cac56f8b55041a083c58e8b290cbe2cbc0d891dd0d66477cb8291e50d225c044a58ac1166e2cd48f184132cb14ca60a48ae0a4eb48942e880df01ca10842bf865f0cc621a4a1783d111c2128c2568b4916e2052459f930703f250ac93c5225a44a1efc2e880df01ca15fc04691d122a6059c0b491b723ba198c47487d0a44b174407280110f7e073c06f8adf01462d6603d8536940351c44ef47bf811a454c3df85d101be039400f8011002e00745008b5922d649d40fc81f523ba2bc4322970296b328043df916b16ab174406f81f515bd28063df81050ba2037c072808d039e07140e184e309ce28042c0857b011e465488e91dd02d22c8c190832f234e478c40087cc940315fc364865e8f7f174406f80e50afe023c50087bf232a44740cf8b1d02ce05a48db91dd078e198c8c088e9095a47841798b3e8f7f45ac04691530ba2039406f9275244a4774994816f236e1efc57082190292122c57547bf8ba2039406f927523ba4ca40b791b707964474047919508421b6c368821123ca2d248ef81b1168e2ccc5aa942f095a24a4a068a550f7e2d62994d2250ba2037c56f52758afe1b5c32f5225a23a027c8d3808f232a045c2e881330afe037c072820f0cbe28041d8832121ce477401d9225078e460411082eb052a00a4120932900b54896046808f236e10cc0b78b2716462d8e26e9368940302348a947e18fc248140d092248fc306c40cf92748d1315d42d945d18d121084046808f2272465488e91530fc2174409f813d22d60fe41fe810502ca067c58e84a1092a12ac52a8345069e0274400931b00fe0e722e8c7e1011a454c89c8689084215fc00880171402058c0b691dd0dae1744330942f281e12b44708a1323ca4e5c9ab87bf16ae35ac0a0809b2e0d2d5e0469153223a023c8ca91df2c5e06c42738a54940302348a9911d0d1228045ab86d103f2477c0d88b1c96af28040469153223a1a24210857f0af62b7c04d81f526e62c74346971c94031f840469153223a023c8ca8689003e004400b857b003a081425784a1092a12ac10081ef0b6a2bacb81970d15fe2bb4570893b058606c48f291df102a5c548d347e1811a454c0479195227210841e991b7105610cc0b58453164e064c102970b03311a26210808d011e44e48ca915316ae1a241e991b7105610cc0b58453164e0804575468996ae02348a99139223a15fc344816302da47743f08a0b0cc2477c10781f916c51f8689c808d22a61a240b691dd16ae023c8ca91d1084250bca0788e911c247848f28a130fc24f3c17791a714022baca168afb05861efc5734a018afe15ec0fa820f013228049b981410d1a0fe4b1753cf895a2b945c0820f279d1a265ab808d22a644e4058808f232a474488e8689234e0c847d291df2e2a2b7cb84820d014a12b459480792e1a0d7c58f57158afe15ec100820303de08142558aed15ca2b9c348836327ae5c5ab84c57f011e2b7c5918a0b03ea083c1a491dd165e2b0435991e48d13115c5ab81cf011e465488e84210a26) (q (ReplayFast.packedGroup 6 0x212444e81691116230c5388aae8793059c0b7916b0db247721e2c045011a454c0479195123654fc5fe87bf078a127c8db843317562eb44988bae878b2e0c9fa8b808787011404691530afe19848ee816d02de05a45e99139236e45ac43783c5078e0f0c1e491e52a7e2f049cb43c9811a454c2bf866123ba05bc8db816922d62f4c437816d22720f141e383c3223a023c8ca85d10b0200442bd851712ee085c4bd83c9063e0cbc8f187cb0e864dfa1e4c19d011e4654046915302da44e40b791b7078e46041108045223a0f2c8f1890723be4d14a9c43c3a302011488e808f232a17441e183c923ca145c10b819d0fee11368f183cbaae652da1e4cadb178226e21e1d11d011e4654190832f234e478c28987ff23ca54fc4dc4045811a454c2bf83cb22722d5c022816302da28cc33091dc808b2d5c362808f232a14948f082ef234e1134174911d07860dfc1c8804516722c8c25c8b29065e28248f18b3b0ffe248c8f24045811e465429291e105de469c3628b95011e465429291e105de469c36283c307222d5c2e8891b2a7e26e410480448787113456f84a1011e465429291e105de469c179918116ae1b1422683c307922ee45cad1e5102a2af25abc6c5011e465429291e105de469c226942f095e2d5c59382c316460dfc56f4b57889a12bc1e5940f285e1b1404791950a4a4784179918107860f2417791a722720ba40469153204e17441d4816502da45ac8ee88e123ca28cc10d923b042e0dfc1c784e716ae4df40de93e094670f2c89c808d22a605b48ee816522d614945ca91e08d8b14948f0844d079644e404691530d8a4794a9f8a33281e12bc9cb90b902ca05b48b591dd172b1b5c55ec58723a128ce362953f23ca023c8ca852523c20bbc8d3844d079644e4046915317fa12842898a3302ca45aa362c3cb227202348a9857f0d8a2af40b1816502da45aca9a91dc957b1b14226808f232a14948f082ef234e145448d8457011a454c1e591390162447481090250ba228cc24a8abd162a2efc5d5841109820b0c27d8a2f1456010ca388fa523be2d8460089072daa478a55ec44d0a4a47843628a33092a023c8ca82ef234e145448d8457011a454c1e591390162447481090250ba21e145e18b19175e104426082c309f62e5c5178a2b28e23e948ef8b61180e241c27293ed069e09c44d84a33966a1e1459c46c5889a023c8ca852523c20bbc8d385151236115c0469153079644e4058911d0ba250bc25788e123ba05b459a8b2716522c0c26082c3082213ec5158a3328e229e47d291df16c22cec483894d23c62cbc3eb81e30d89149622682e90b022af43ce88df0a492af6226808f232a2af48d382eb23020f0c1e48b9510062d225cac08f232a447455e91a7064211341e59139011a454c5ca940f095e237c47491e523ba05b45948b37164624a49eb8b3a972b023c8ca8abd234e0bac8c082e90b0247fa55ec44d079644e4174808d22a644740479195281a4794a9f85250fea20348f1832f172a42f455e816502da45ac8ee851317f542f688e91d12a7e47940469153094226e45e28e511666067cb8d916a957b2af41be8b22972b1134174940d0a4a20348e888e92e311496a9f91e5089a0f2c89c82e9011a454c2c0879d281e12bc47490b902da4772226c2e9011e46542c091b705da0bc417a91a7230253c48f043cb811e465495791a7172a47841e5880d08990f2e0479195172a478495791a707960ba42c0879d0a4a46dca0684af09465c248f245258b020ba40479195172a478495791a705e253c48c0444d811e46545ca91e1255e469c1e582e9011a454c88e8581275245ac0cf90bd236e10cc439844d23ca202c3ce942f11ba065c593444d875213cc292844ca17b45ac8e8940d23ca1afc85e8adf27be2bd285ed40d2a7e479429293f3217a2ff29f9d16b23a2479435f911d011e46543fa837f23c60cbc5918b8d27bf06443734b9585ea0bcc5ca53a9811e465495791a707960ba488e93a923020bc48db818b0a26503456f91e52a7e42e43fa837f23c60cbc59153a9811a454c88e808f232a16041e391b710e6592c38d970ca55f0bac1768b95a3020f1c8db43cb811a454c2e88011003a058c07683cb236e05bc95743cba75245ac174808f232a0f1c8c082f305d647848d3940d23ca0f142e88163011a454c1e5809f23a22e54b8c53a9803a00442e8816301da02348a98169255f17748ee5217909258ca601c6db27b92fee5e28a0906852f0624f84a3242d2ede04681c50afe15eca3b8967129e1a2a5dac57f11c257925d9c8e10cc12e56008801d255d2da62bf808d0326065c073865c96c3227c47f4aa78352499252bc08d095e5c52022c91b0b5a1b9c372941506fe0e3c0468bc514124fdc33e8b33157a195c52b8b6917822e5458b8bad28fa09cc9f881d70089295e48d85ad0dca19f49fb8a090cce50541bf838f011a21c45b08a5728fa24d458c8baf17f64fb4a028045874601149254a57ae0e2c2c5d28b8b176e2ed49f883a3099609cc52b8aa6957b504c59b4525923654fc20e85250942128c59b8bb31c964fca292c91b0a4e14941c884db157a4f7ca1293a918062ffc4928c06a84b50a459a53dfa7be5092a48c91b2922127c8305491923654fcb8b838b282a52444dc84ad07095c5e48d953f011a4e5c5fe84ad2172) (ReplayFast.packedGroup 6 0x1604046857b011e115c219818b26da25244ae8b89174a2eac1a483650f8e1d145af418b88ae023404780f726d213745c58b8708e22e5a07bc0f7174903ee0469153223a15fc2bd808f14124da4501869109ba477c0d88b4081ef2e6c2388bae808b1604046808f0762465488e9153008a03dc0b180fb08ae10cc0c58351064207fc5108481090e13a427884ef116a47948b5832d0786108c43193c707a606348ee88bd23c2200c3898798878725d44bd8a0927ae2e22196c18b01f601141d880f702c6023c8ca808d22a610cc88e832103fe288424084ef22d6115c10488728317023c8ca808d22a603ec21980f7008a469c0c591e52a7e0cb41e18a09285e2f121e1cb71174a2eb45e78929128221a45d88ba70cb24e62196c08f232a02348a980fb0866115c022911d0f7e2dc41c388728317469c0479195011a454c07d843308ae03dc0b18045223a0ec42c0857b0316120451081ff063e0cbc8f187ff0f9a28245d2851f129e256c5b441ffa69e0b2a0c5c91b234e023c8ca808d22a603ec2198457008a447481090250ba213a40c5832d03fe0f0c26181af0a490cb607d8457070a023c8ca808d22a610cc88e819f09060cb4292cb8914062d02241c08f232a02348a980fb086603dc88e85810af60c7c19791e30ffe1f341cd8a09120e51145a241ff81f6115c2e890252042023c8ca911d011a454c02284331236062c1c291a701ee16042bd916b078607fc19791e30ffe52bc3e681f11412241cb8e8b4483ff2c240ff841115aa4eec28043c381f6115c0469153223a023c8ca832d86e221ca0ffc08d011e2e24504845314062e6444c8b41036223fa0c5c08d011e2c1c5b8841126d2280c26e8b3f16da067c0d58c0481f703dc0b180450ba246dc2559275094248945c18b0716e6130407d916b242e062c5c0842310c62d241ea81ff234e204415896c1073a2d6c873965900b22dd20ffc5d1008a03dc8db84ab160e12845b9841101f64894260816324ea2e0c90b8b8110c6108c5a4891b09fa28aca38808d22a645ac0c5913901624474047919506a20c845b683490f46590c5c289071f4a477a07dc5d1008a03dc8db84ab160e12845b98411244a13040469153223a073c0cf81e3167e2dec57281c527ee199c5c283c3090503de022808d22a644740479195204240942e880f716422c0c0ff8b39065a46dc24f849316522c9c20884c101f6073c0cf81e3163a2cbc56f81c527ee52443338b3b090747945b083c98d9e2b5405393bb06a213ea07dc0f7008a2c848129021011e465488e808d22a6174458181ff16720cb48db849f1652124c59384c10822485c59b842310c62d2448d84fd145651c407d91a706422c8c1a487a30fee590c59a8b3b06ca1394a018b1e81f7174407b8b03008a2c848129021011e465488e808d22a607fc59c832d236e127c594841109262c9c2609217166e218c2118b49123613f451789b722d60c3440883d5018226e40938977042e03ec596432d811a023c22b8433070a2c9c58f8a090f7e4da4501841516762ca426e8b1d12462c8c0cf81ab17d907fe07b8045011a454c0479195285e49d45938433236d03de022808d22a6447404791950ba20ec4008801d03fe22d4a17832d01ee13a4251940f236e03b40b3816f0866120c8b591dd16e228844a59319269e0e1cb8791a681ef0cb40ff808d22a615fc07b816b02ce05bc89c916b26be477207bd42f008a02348a985d1236e12b45838b7b16e62dc420881e11366052426091e509fa2cfc4708a2f145647744db947102da19140938b7701ee03ec5bc8a890b7a2e142fb83c58cce2d82196c1ff008a174419683c9236e0f14256916b160e07745b943c983fe02348a985d1002200740b5816f22724ca48ee43c5839e50bc022808d22a617448db84ad160e2dcc5b884110292130459f93070786479427e895f145e5c045c043c3923654fca15432d83fe02348a985d100220074251940f236e03b40b7865523b907fe0469153223a023c8ca83c30792246ca9f832d02ce05bc219916b23ba282c8ef81b117c61efc0ff8b44865b0f2448d953f078a0f0c022808d22a644748db832d22d6067c2928bc527ee2cca292c49f1c962b92196d1b7078601140469153065a1efc24f81ff17450cb60e791b70792246ca9f83c5078602348a985d1178a282425c93fd0a4a50d45e7814916660cb42088413162d0cb647b8697011a447404791952042409400b857b033a39443418a8909ce1ee48ef81cd0aa619d407b91c514e6011c4d2809706420cb42954525923654fc5e28a09011a454c5d2814917c50f261e283c30d2e01140469153223a408481285d123ca14944ab8969079246dc36281cf0db21b4c8ee91df02da06c456d8a3303fa2d3a56dcb1916162c6c58b84c7242d0f161e1808d22a644742e883c523ca0f248db85250d8a1b6436991dd23be05b40d889b9160a07f456e49b9a23a02348a983c523ca1b4c8ef81b1039e1a5c8109025146607f4576911d011a454c0d891b723ca0114810902508221a5c57f8ae5169e124c4a98aeb160213044dc96409467073c5a3947d082213f44dcca2f136e010c09380fb2d991b160469153223a17448b58169033e47745da94ad168e07745824525811a454c8f283c9236e01142e887bf12da127c28b8b83160e2e045b8916b0832))))) (q (q (q (ReplayFast.packedGroup 6 0x2e7c060840710aa507a5b9c351070613ec2078b6496c712c432c8b6296e313a40ec8af7011e1a5c4bb84b106362d8c196865b008a58d45ea8617162526d657b891b17f22da456a93bb159e286c3e984e916e22cc41048be512ee12c44da4b71839e130422e8b7083b3246c57b8581011a023c4018bf30f321e6c46f936d11ba2ea40ec8bf5167e25244af8bbb17f22f942608b63039e26d4598845d16d22b3c56a8a1b27762dc6b2384fd029210445a881f516252da644f84c1011e254447e8b8f0f460dc41a449b5839e0234047936d1752227c2608af7040207c45898b51082219b447f8ad52776140427e836508b22cf44c3cb6504a62e7a0ecc08d011e1604401879911be4db45d488dd12362bdc0ec8bbb08262d8c0e78b691662082410081f103322f945898b510182188c07c8045024e2e7c4da8459109e261a5b4cb63039e1304209845d09fa28bc51593e7287e2da4a43881b11112da657b814916a207f40fa8be51626188c8db4b63811a065c598845d28e50766046808f0b02200c3cc88df26da2ea446e879b15ee0e1c4b3894f17ca2fe45ab819714322edc0538b3116a24bf4a29866d162607649374b5797f22f9457b857f011a15ec106820703f62c4c5988b510d22188c0a4866d24c92d4e20b8b9f24162d3e42783bc968f10745a0c86907a12cfe4b0842914252cf622c8b9f10d24f1c5fa845908ba2e7c598804507ae58d40738b3b962618745ea4b27a8f62c9a599c01f002209b48af4b2d88e22ea407d8bf6964f04140a14b23973e023c5be82c308c2463a58ecbf70f0a11a494f4b1b8f0a24e44624b1981be064a58bc47508b62fdca178ba896172ea422b8b9f011a2fdc25b8855113a5002584ca2f13c60a82583d111033e451a582c08f22c20bcc8b84b03811a504256dc61517e92b060c78bb2957b188c558c84f28fd28ce00f801113730abc13449b3a8e2590a4a8c7a9125a227cb28494b811a023c86b90dd08664382439c08d011e2d8a3dcc4e5122d1b1644d88fe8ba3137422a459b8c1218543118bdd17aa2c4c072807f26e914ae047938d062e2df2292c84f077a4ecc27e4487811e0c5c18c801f002209ac88084ab03e62cc2241c08d222a2fac8a5444d803e0044196830d04d90cb600f8011011e09b413583830631062e38d826c81f70234047849b26d903de2c0857b065a469c07b895f129225740c591e30f9a0c7c07d418b81ee257c19691a7223a023c8ca832f031603ee07d88df11c24784164c58923b903ee0469153011e465402291b701f610cc5d28b9b08da2dc41b88aea831744740479195065e25744a4895f011a454c5c98b991722062c8f088df236e03ec2198b88831715ec3eb91d10e8616ba07bc32d234e02348a9911d011e465448d8045089a03dc16489690ffe254440591e323c20cbc0c58b8b170e2e5c5c68b9916da101c42a848705e60ef2164c0f7089a0cb48d3911d011e46540228581003e00442bd879d072a47843a8826d0e8a46043e582f31562478a07bc44d065a469c0469153223a023c8ca80450b0215ec16491e110160c448db8433031603dc1978a090f9a478a164c44d065a469c88e808f232a0b243ff838b17be478a164c44d065a02348a9911d011e465448d80450afe0b240ce819f035e06c4362916b23be2b048f1832f03162e2c5c98b8d09fe1f5c98642c985d2113419691a7011a454c88e808f232a01142c0857b0906062c8db830d2302088416489850796268c8f195390f9a241c8ef4483889a447404791950b0215ec19791e3273a1f2a226c32d234e02348a9911d011e4654022831f031646dc408848312a61b1429282e9061a4604226911d011e465411082c9130a268c55591c5002e15ec2a794cd0076159c873444d863e4474047919523020884164898513462aac8e2911d011e4654395844c8a4b01140479195011a454c18f818b236e16042bd879d096a478426e8525069e1f1c3a291e1011e4654022801f002209948c082f316b61ce49054525863e44740479195008a007c008827b067a09948f1918105e60f2a241c32d234e20444bb8045011e46540469153063e062c8db832d1412254424184b4831710cc0c54483a34e15ec1b885b523a22bec2cd8af4878705a4ad0432d811a454c88e808f232a246c02285810af60d44190832d236e0f0c295848312d214941a487a30f8e0a1c1a29433097e137425b85d1168e1b160cf81b122d61b4c8ef45d1811a454c88e80450ba22ffc5d08c0116a6101cb21819f28ea58f22e8c3650e8a02348a9911d15c62cf4104819f22d514ae022808f232a02348a9911d06420cb48db83c306a22544292834909ca241c1a291df07fa09ec0d881cd168e2cf41b28b528a4b023c8ca911d064216045c58b93172e0d945ae87510f322e3c3bf91e08907023c8ca911d06420d4404691532042409448d804512ee120c8f1834917162e645c68b87172e131c44d840710aa121c1de941f005602c417582210462023c5b694b7062e27b44c0877d00865762243c89b098e27fc9d8898b28e228b456488ff09fa1a7c46144838fe21ff455e91e08787023c8ca911d06420d4404691530b0215ec46f895f129225748f082ef07862dfc5c9849b09620d245d58b350f8e0524143943316a50f0e2c0857b0fca1f648e891e32cf21d0c3e3432d86a2) (q (ReplayFast.packedGroup 6 0x77c5b2835f06a62eec5c785170772029a0efc01f00222df41a5826d0a56023c1628bbb091e145c1ba8b310b9602845c7807906ae2c4c5f981df12de2f92162c08f06c60d541628bf28697023ca1787bf092a2eec59881f306be0d545b28b8f04f603de26e8344807f076457b803f177603dc1a58b7d0792145c25185150142029c09483b9171e0d4c1ab8b6517e60ad42cd941517c90f2657b81d9007e2eec07b834b16fa007c008808f07920e341c8837b04d22fcc5c78b4705862c721e4caf703b200fc5dd80f706962df400f8011011e181413482b516c6029440789868697023c1c3953c81ef00fc5dd81d915ee15fc00f8011011e007407b838706320c5c28b84a7094a09ac05080a7166201e40758b6b0daa198207bc03f1776076457b801f00222df413680f70696145429580a1014e0ee45c7835706a62fcc5b29443282a1ff403c8bc917ca481c589862105f247821dcc08f177a0d245b287fd06c22fca1a5c01f002209b45be808f0c0a2c8c1bd8b8e81ef023c28f85170c0900fe21881d915ee0234274803f16fa116c1a580f7090e2c4c1e4820903fa2cc425983b916a10f265cf840716fa116c260891b0b9607740eb8b3116a251141e483c4890f03dc00f8011007e0d2c1368b9f16fa076448d8af7011e083c24385cb16a2074c59883bb24162d9403c8b6301464d5409e83770b522f740708b8f17922f54161860123290eee0468b0681ef0d2c01f8b7d08b613a42188af7011a2f9430b88cf16a203dc1008b3109660ee60a4914c81ef2bdc21884e9007e2df422d834b17ca185c4678b5109822e7c203891b039e13f451789b727ce5104589821701f203dca0f83bb024e213c905862117ea25445b240f7973e246c0668bd50bbe482c1dc8b6514ae03dca3f8bf494af188c3108bf512a31d6c5e445df803e0044136917b230212d446d85df0c1616f45ee48cf973e004400e81f503e22c4c59884b301d60324899461786962e7c01f8b7d03b2246c2e581db03c62d442438b128b972df45828b32890f101c57b8b03164e2e3c02a807906aa2d9454f827316110d2e01f8b7d08b61304274843103b2246c57b808d008a121c1a58b65081e0d7c27d938d145628b4a1f947114e2172c5f2895116a2185ca56866716c22fe454484e717ba070c3058d6b1625185e1d48581003e07d40f88b130c46188430b860b17ea2f245ea8bdd10f24f1c3a185bd09721bdc467495197ca116c26084e914ae2b6c598820112a22c4c9e38b1b8c462fd256dc19d17ca058c0a482172c8e521c2108bf9113a04b45fb8bd512922b6a52bcbe503b6116c046916512a22cc40a4914492a32f9422d84e9123612bc5fb889d261e4c2c5ea8b8f10de039c1bf83d5084625ea2e5c45b0982246c0468951078a2d440a48b310412295c5fb889d26162e3c1bf8bf30f0a2c6c32088c1032a172c0738bd4878b07f49fb94ad078a2fe24a8d64716ee521a1a5c487007e2df422d84c112362bdc2cd8be5069616a403e80a501460d441bb81cf041207f45c784ff16622d445158149287e2a622cdc41f008a166c5e486130c422f540968b12890f00fc57b801f002209a415a8487071e203c0524487807e004400f8269056a121c5be845b0982246c57b8bf306c613ec515943f28e22544158898692a32d8c1bb8b8f12a24c2c5bbcbf9113a25345fb4b6381421b6c0524987808a2bdc2bd8be50b3616bcb40459b8b361d6c5fa448795ee15ec209841117ea2c4c03c82b10eae1d6c05080a5041e16ba01fc4c103b2246c57b808f007e2fcc1c58319062e115c2438a2f136a13f4203840f130d26d61c5801f0022073ca0a80a117ca07840f18b31162612acac9448783b2023c57b838b062e08c418c8457123651049f3848717ea104c5a78b9f095a20665c58bf6890f07640478af707160c5c118831908ae25745fb848716ca094c5bb448783b2023c57b838b051a121c1ac82c5971e1fdc1a4403f83b22bdc04789b517022d8c51789e3007e0c6c18c823106a20e0c1b88b65171e103c5c2403f95ee07644da8b8116c628aca1f84c1145e51049f389e317122fdc44e8437290e28b453883a30862246c5bc835107060dc45b28b8f081e09cc1628b8b17ea254c5f2930f17aa218452989e328820ba414d82a1005216e440c8855136200fc12380b313ba260a2dcd30f17aa2bdc04688c30c82191c59884ab173e507c06081950bc608040f885b90b7a2c4c5a88bdd27e2048433585ee971721244444b79811e2de418b4b89923625245fa8413170e12b4ae18b9e970f023c18d831904620d441c1837116ca2e3c5c2c27305352e0622b845f08b211745fb8b9f166225344a480452c6a2f945fa8b7b8c462c4a5b1c7d3098210c448d801f0022023c5b98319062e2d8c5b884ab173e09ac54f835d171e1394a014b63811e246c5b98317063212b45b18b9f039e101c27e4b7984622de42568949173e2fd42038b4e96f308c45fb8b7109562dde5cf840710aa0ef25b8c4e9166207cc25b836504a62d925b1c0a1014e15ec880894d00fa16ba4dac7d3098213a40ec891b15ee15ec0478bf916d22b3c56a93b1143629c49dd89b516c62cc422e964716e6052405380a1062e2d44a5686cf12ee16bc03e910096c71304274843103b2246c57b808f16e22f945b18bf708be2dcc18c84ab1616) (ReplayFast.packedGroup 6 0xd7c1b1835516ca2fcc5c7944304f60d245e483450f76183430c83f90a9e2f74a238bd4819f00fc57b808f03b20d2c0678bbb06ea2fd420980fb17ee24d48d8832d06320c5c1628ba909820e2c5c783490f460f245688a2f2c8613f45fc89b509ca2fcc1a281df04f62d921e4c0cf17760dd45fa80fb17ee24d4424841327ce22221c5c23108260d641ae8b6517e6094c4da8525173d0cb601f81d906ea2fd40678bbb01f62fdc49a91b110920d2c57b858100221df43cc832d171e0d645b294430a710cb6047834927ae1e8c5fc84c71136590c7de88c081f7033c5dd837517ea104c0ec803f15ee023c07d8ba907160cb418b83150f2a12b45f98b9f127e213c8d8835d171e09ec1a284e511122fe4556947116d10cb601f81d9019e2eec1ba8bf5071603ec5d484c108260d2c046823104a62e7c5a793b1145a0cb4189879517e624fc8d8921f24b613f41ae81cf033e101a196c34b06ea2fd40678bbb082608c401f81d90716094c5cf8b4f276228b407d8ba909822bdc19684b116620f245f9893f236213f41ae81cf03a6101e5c7873f16a10f2601f81d9019e2eec1ba8bf50716094c57b832d0696104c1188b9f169e4ec451680fb175213044da84fd12822f942d696808717023c5b281df17e61e54880831686eb033c5dd81d9007e0044047801d2a7e2e7c1ba838b1426072425883eb07d210b45898b3101d60d145b280c9171e0d64898438b819e2eec01f953f03b22bdc00f8011011e2fdc1c5875704d60c5c5b28011002e023c3aa87ef100a0d2405380a5171e073c02a80871f12083c49d8be487172fdc01f81d906ea54fc0678bbb15ee160400f80110af6023c5f9879912720c5c162826b16e21d6c15a80a12a5e02921bad53f0b02007c008808f06320c54135842d0eae284c3cc40cf83b200fc57b8581003e0044047837507162fd459f8429169221840678319062a1e643ab826a819f2f545fb8b9f0afe0234008801d091a12945d48b3101e6198c32480cf16d648bc0fd814916a10e2e0ec803f15ee0234047838b094e12342528bf702522ea459883b90426515c9fc941516a22e3c5f981491262480a1dccb3117ee15fc5f286611266191c8f6438b86ea076401f8af7003e0044047831520c24e441358213175237bc26d8b5686eb076401f8af72a7e1efc20e849f17ea2ea4291906109b6084c5ab434b83b200fc57b845706962eec830945d2722084c1068b3117522f945898463173e0114a9f8b1a8697115c0ec803f06ea2e7ca9f838517ea0d2c5b2437588b22cb21a5c08f08ae0c640ef8bf30f2a2fdc22f8935175246c44398359171d077e1b2893f2361076601f8af7070e2eec0ec8bf701f62ea40ef845708b2117459e8b9f16620c3c022953f10d258e4a0b8b3b17e9077e57b838717760dc45c784c307062d94207838b17e60d4401f834b03be2fd449f84fb06ea28bc3be89e3170d077e1a581d917ee2bdc1c38bbb07062d94207838b17e60dc45c78351007e007c008808f10ba54fc135831b0efa0dd4496894317f22f940ef93990cb22cc21bac4c3011e13ec950921f14620cbc55287ea869707645fb8af7070e2eec1b88b8f09860e2c5f9838316ca0d4401f8581002215ec00e84ad09622e7c598834b17ea07240ef8b1301d62fe43e680c9125a1ea4923434b881e213c49f961083bf2e3c2618273081e00fc2c0857b142607241f48b1326fa07743e584f90e8628bc5e489e300b20a820eccaf7070e2eec1b88b8f09860e0c5b28273081e0e2c5f98351007e160404788b512721e640ec84fb145e28ac516944127ce294ca388a7117162b2c5fa8bf92a7e28245cf844d17520e8442a831b113a507c25b80c11616082404c820103e22f945898b51261e03e45ea89b110c216e47f741d98b022bdc1c588b50f320e1c5dd838316ca103c5f98371171e115c22f8ba914122fe45658a01170d00fe57b808f1236076401f8ba914122fe40ef80fb17ee0b141a88383070e0dc41c58b6517762e3c5f9840f04e6131c5658ad115aa278c9dd8b7308ae0c6c118829a858b28245fc80fb17ee226c0478319062e115c2468499092608c45dd8b31173e131c0f9840710aa0ef44ff93b1131651c45168ac92c8613f446089b50fb22fca0efc03f175202340478b7d03be4e449b6887317762fdc5c7847506aa468401f8ba903be4e445dd8b7d10e62e3c1aa808d011e4db45fb8475140651f45048bf912362bdc1a58b9f058a101c1c784fb17e628aca388aca869700fc5d4808d011e077c229882b26d20fa45be801f00220dd413483d083bf2df401f8ba914122fe40ec891b15ee023c22b81df06a214545dd84c7069650bc5fb837516ca103c27d8a2b28e2590c3d183b906fe13745f9834f0f4a0a1c5f843b9869600fc5d48af703b2077c28a8b7d06ea20441ca4375807e2ea4a178bf714122fe40ec8af70b0215ec1c7837717e61f345c787850f5247d21a5c03f175228245fc8af703b2077c28a8bbb098e0d4422b891b011a023c5cf840709f628bc515944128e20b141c7837717e62e3c56587a917ee5944453849d11c2206c22a8b31283e0fe41f480c927820304b888b12858b0d445dd8a0917f2131c48d8b9f080e13ec5179441011a023c5b2920b16a60ef45fa885517ee229c4ae845509ba0e520efcb7d003e00441a5826d0a56))) (q (ReplayFast.packedGroup 6 0x42fa42fcb49105a217c39a876094a310bc5a44a31806215cc9954a198d76280e08e81e69403162c2a649ff93b627b24dbc0dd004526d63b7879a931700ecab0498794fe21124bfc58f2771257647b96d4915b059445649518eea0b8a49dc1652ac5233e40988c38b16158c2d94873983a184467348558baa19349c148198ade1f3e38b946a8f93200498d47c58c72581a3dfc58d0d921cfe2b7962a8c2f15bc9f546058e221e822efc76f05c1172e2b285b98e2214d22cdc0310ace14da295c5630b5d055e0ab94d88a4b0a5401d8029094a017a259c1a90d3e5b32252c98f2632551a243c58d0b6911e62de85f488ab20042b8931a889b06a4ab644098b1a5b6a203c49b05a6137454043c9899a227c21b949b11f90f163e785790f910ee65a793cb2b850e3e05b815887170144a5843758f821f142c1434b913a230a196c851113a1dfc46042c5811a077ea29947283b321bc072959483ab09dc3d38aa883a315fc2bd8a1903ee1a42092c84b01f7105c44440cf899a41c203ec5810af6023c0e88348807f160400f80110af62bdc01f80cf16fa01f407d8bf5024a2d941c6838f06ee2eec5f9879b171e24fc0ea82c303be2ea48c58a0904da2fe43e6942f0f522fdc3c292ea83ab03ec5fa807d15ee04945b2838d17760e3c5f9893f007e023c8cf4125819e2df401f8581011e04940ea81d90f36467c0efc2f323ed076606781d52416049407d8bf5082e01f41a88b7d15ee0e441bf8bbb171e130c58b84fb145e4f9c0ec8ba9285e20620ecc07d06a22bdc1bf8b8f07222eec261812501f62fd420b80cf03aa482c5be8b1709f628aca38943f145e09cc1968be510e200fc04783a305862a641e289b1242606ac5a841d5824a033c008801f051a09a401f918a824b033c008801f051a09a407d8bf5082e21c403e8b7d007e2bdc2c0812529ee1e6c3cf880d07220dfc5dd8b8f128224a4261827317ca2fe49838a0928364df45a88ba90cfa0fa41d1845b17ba075407f86e712fe23a49d88b4116a5049607d8bf5082e01f40678b7d007e2bdc047812517e60e441bf8bbb171e24d44a08929098609cc5fb8be517f216b49838a0911422d445d48ea10746116c1618bd503aa39343738bdd0cb2180c59881d324d9075607d8bf500fa0d4457b81cf041e13e45898d67145d049607d8bf5082e00fc49f8931127a24945dd8bf717ca2fe49ae930709b62284b178bdd16a23a8433380ff14a22f5207dc0cf007e160400f80112a7e09b407d8bf30f3604945fb8b3f10ba284c5dd842d16ca482c8c5892d12862fe45f28a09114259344768659096504962c080cf01f61e6c5f9807d16fa00fc57b857b0f0a04945b2838d06ee1d145dd8b8f17e21f2c49c87a725d504960678b7d01f62fcc3c2803f2a7e2e7c42a847b0b021e6c00f801104da01f41a88af70812482c1de9293140a24e44f28bbb05360dec1398b8e81f700fca9f8b9f00fa0d440678b7d15ee0e3c1c8837f16ca2eec5c7840f241611b413980fb17ee2154b0e40fb807e033c03e953f15ee0e3c5b2920b003e0044136801703922c4c3aa938f179101f6067803f15ee1604008801701f61e6c3cf807d17ea1d5c0e48755100a516203ec07d173e160406780fb0f362df457b81d517ca5054104812508f22cc20eac03f019e2df403e81d523ca160407d879f0f362bdc4a0892717762fe450484db27c62ea49be8b8f0fe60b0c05382070589075603e8b9f0b02033c07d879b16fa00fc57b81d903be2eec236812517ca250430f91b117920d7ca218b64824b073c206884f0b5a07f41078209014a2d445898b3100aa03e406493b5024901f6067858101f61e7c3cd8b7d007e2bdc022953f17ea07545dd81d9065a2f942d6820f014a2c4c31286110c3a2f245ee8bd500fa19545b286dd06be19f48d8892917f10cb601f953f17ea011457b86150c3e18243118bd517922f74589810900f65ada0ecc0a7282a16ac5f2861f1791075601f953f17ea0114067858101f61e7c57b84a303be149a07dc0cf15ee007c00880fb177607645fa81d504da09a402282b503be02820eac1d917ea03ec5dd80cf16fa00fc57b808d011e18140ea80450f7e107425184a117522fdc59881df28ae4fe42948b51171e136c0a482c317f2247492741df842608345bd8be483ab07645fa80fb1776033c01f8af7002200745cf81d5171e4fe45de8213041a081c5b28be5162603ac598920b0c46032491941d58a56023c0678b7d0c0a03ec5dd803f15ee0d5c5f981df092212a45d48b3105860b14a2b85cb282a2d440ea8be4858b2cc45cf808d0022023c00e820d03f62c4c0758b510192052491641df81f62eec29580cf16fa0d4c5b28425011e18140ec8bf5007e2bdc0ef848f09aa14a410983b883bf03ec5dd852b019e2df41a98b65084a0d5c5f9808f0c0a07645fa803f15ee2ea425d82c3040e505491a93e5233d076607d8bbb019e2df401f8af7003e00440478b3f085254fc0948b4904da20ac30281df171e0d4c1ab81d883bf023404793f909ae081c22a84ba81f7033c5be803f003e004407d8bf52a7e09b4295835f06c607665b2875717e503ee0678b7d15ee023404780fb127e25044948bf317ca2fe4a0a81fd14124f5c1048b5117522e3c59882c306aa052492640fb819e2df401f8af7002e15ec04791b123ca) (q (ReplayFast.packedGroup 6 0xc444059416a77323849dc54f791aa5bca90fc189243d4e9e41993a6a9e315dca5092830cc153b6213813e8173175c05c80eca9d700ecaa454d9abbe057a247c48f02c12e1e2b58b86a99b283ca4e4a01809a15ac50054b187fa0fac09f5025861e4092a56c8dd0db23592812c80705621c4c8128c04a7370faca5652f588825b2a1a1c633031e11041a1815f11aa239c01080bd27360b9254cc04d0ad62a623cdd62317f10e7640387a10f3653dc1ce83970ed62cfc97a875ea7eb163436493f4a95f072459f821aa95b0fa41a754a986221e844729530964f18b40c68b2697e710c45f95499846a25f2a4bcd6b1c96113c540876d0f3152462f48fbf8d4623e47df5485862257b2a3fc57d0cc5217e2db94450daa4ce442f9480a8fb20346b554698d9251a25bdc09f16f551ee24b80f2a8ef15b42a6547591d21e7aa39c807131951ae18f828d072951760d896749af3201c6bc545991f219c2a2bc1a913dd04de0168085026e0222a29c42f027d09961328397073a135c28d9624a55f1c7c957544389be072a19ec33d2885511643e88790ec909961d483ad04c94d363ba934ca8870cfc2014827904e221450a54398312597aa1bd31f0f4e571aa1ac6d512ed50be05e8844a8571104b5882df0afa5b22a14ca1316922184331537f87524dfaa12c9992a95506619d9418a82f14541cc4489917213cc244541590220e6aa09c3ab075a0b9a31fc63f0b0550461468392a81b1caca6381150f8e2cf42fb883b122950160268550a8071ca45cf42af855e5b4aa00cf2d0be6154a837c09f20dd4ff636b866097d300ec5f453f990f60f12837c58f20dd4fde2bb85b2a7eb18b4b3b44878da2121a9f9c6d10b6d4fc6099953aa7db21e443d8978a7d7086c0828218a64b20549f549099022164c3959325022a242415553eb813e4f829f2c31f07294c964089324a7c72ff40b053e18db616da9efc99f142259c29bcc13326f14c962c9872b264a1d9408a8051112a100c484c33f12120f129ecc28505014f5e36a9678a797203ca4253c19aba305c2d68d58a77318cc0c48660a1330f1c84c4b438daa2d0a905c18724154afe17392bf286d4ed63649588a49f1a9492753b3832219929d4c441217949ee0c8927aa73b060c8ff5397831a19929c7c4f703d92dc63f18b70a71b41e483d82bc94eb18cc0b048ff91fe29d436053838ef20b829bfc41d08054d7618b8c7ea63b00bc98e5355824205b4069490f8d9a18b448753498866593a9a2c87f10f61a3a996c2bd262e0222995c22705cd4ca64a7937ca61b07641e988690cc925ee470897aa617118c06b5307815a54a2976c96f0a4d481e08e9206a5d727544fd491789b6245a957c31f07894aae11486f691b3236432e52a98c5a579237ec6e90dfa1c8a950c6a923dd4a7e48386cb12f14a4e23883b8a4ff094c20f84ab079d49d69e58bb6a4df0edc75240b5805a04bc05a80eca4db1f9c5b8526588620b3a92dc18502bd493e2f49202a49b0414201524785f650e291dc1910cbd48d617994c8a4671aa4356522f8d761672916c02104c92a5e0b39364944f289c54b52258176100a90fc10501764dba909c4f70d5607a2905c6330cc5481e0b881eca40706843395099816e061484c51ff8c6605725f9c63917e54406ac08582a17f136429050bd8c66563285cc4f303d141c61319582a04b099ca07839ca043004ca8a4fef9802057c05e95329f7b066c5f981969f13144c25e4e4d8afa1e72725c3111af323a43d04d6b8ede0c143cd4bfb91d22fec6b3c3112e2535963cc857d0cb93016403969c98030ebc1d5815e97ff02dc0c28033078e03ca5fec63d2a192fee2be866097f30b94a7582e097ef00840ac4bf58afa1e7a5f9c0b702c12fc62bc879e97db21b41e84beb90fe04442014be591be58ba5f1c87d2c092f7e4be898e97bb23a40c78a0a97b7041409f4bd5878e099a5e9c8352bcd2f3e0b4957a979300cca9b49bb82d226ea1e5c32f07952f1602392ec97871f649554b518aea2d421dcc40d07712f060b18bd292171b4c4854b8b92622e2a5dfc0272cc503a636c80e8977b2134b1b4bbb89c6594a5dcc30f29e12b661d08d648ffb1ff456c4a578612295a5b1c57516c50b7637a82dc88ab027422a4b4f881a2d3a5b0c4cd16c12ede42796ba976b1634b4a47778eee35e25d8c30129512eb6206964897531334b234ba58376525a5a3c4a3168d2e8e3b794ec9743257c0e44b9f8eee5552096c42102592e664349638972f0424a2347098ee21c225cac87f17b52e462bc879c971f25f44c7805e971b52641334b858ad22e125c4c32f03520f2a5c3c58b16e52e162c596ae970304140e54b7d813e4d225bdc58d0da24d225bcc58b0ad616ca5bbc633030619825b9c09d15a92dc627b836a96d7135c1a64b6991d22bda59dc09b16752d9615a808896c7027499642dd915e0b743bd4b578f5219d25a9c69d2ce92d4604e932a9533026c54c4b3da7b21f1a4dcc02f13712cee2c5856b25852cce04795d2966315bc8794b2d8c5a2c9e366865e9647045c06b4b1d9356274a58dc55d29152c5e0c3927e9627159c5f04b0b8ae22f82584c6d50b5d2c1e37c96aa960b18c4a134b038ab25a9257bc6330312198a003c00713a201940694adb8d4a17a43394ad5901a16ca54cc02d2551295e01782b5044e) (ReplayFast.packedGroup 6 0x2bac574845915d900fea8189e91fe232a42cb8c2f14960d44388853907e60fd402986b50b02538418895f3007e023465983f107ce0eac1d490051ff210cc5cd823d16bd292e659823119523f942cb83f307ce0afc05283f307e20d141f383f5200a402c1908a4a996732a42cb8ccb20020fcc1f8834507ce0fd4a899005014a32cc8054ccbae0e4002654c3f3075a0fd41d7808f1952008a659c5650642014c57386b49953014c617c7112a0127a64f48ff094970a5463149e993d200d401890371fca3fd401d8a4b0126267c4c98b1b2045292e1f883e707ea0fccb6d900514960c8481f900b13f71da418894e093d300d401b8031004a01ac1f983f107ce0fd41d583a9075e27a481b8ff120023fd480883b720461574090814117d20d046a29595033a0c7c29789fb1a9240142e68433205659cc7fd4a4b87e60fc41f383f5063e0cbc80289fb8ede504a4f4c0311fc91e5e4f4836888fb00dc136406b80d65b2a1b3cff1033e5bca0d0d71106460cac825406b86ce01ac3cb96d300d60d441f883e7185e14a47fe904503420fd41b396db07e64014525970907560ea447484b703223fd423e84f70d7e49b47778ef513f6195c4ea8ef3019a07b2617ca4b00d60d442cb8803185e029c64f4c2f86ce0fc41f383f52db60fcc802806b08fb0c847f841a187e20f9c1fa83672db60fcc8028a4b1ffa1df4035835107560ea40b196d30c8223a4b5d84b71ff214a40b292a92062071c35481a1185e11f43f8896f207e0c8c71f447d923639147328e6b08fa25b42068e68985f01ac1b38797ada623a43e987df0f2e40fa525c06b06a20fcc1b396db07e20d123cbc7692129194e525859c86cf40440358ffd09de0d441f883e70a42165c1b380a719a10d9e329806b1ffa13bc1d6970d0ede0eac173831f2cd22e8c1a883f107ce1484b84879700d60d442cb83a9014e32a466590011fe208f498f95e906cd194e80a806b1ffa13bcb8683510b2e59a41d6876f07560b9c5d1808f07e20f9c29083f30752029c1a68cd1195232cc2c9879708c64a646658c2f0ca6066c0cb96c9298a055415f8c51200e41240d4907cae23415c190908eae1b01ac7fe901109de0d44b86831507e20f9c2908597075a0ea4b88802f014e33443cb82b504d55c460358ffd202213bc1a8970d07e20f9c2908597015633443ca8ccd00d61f9c82288dd2da55c3e01d9546ae1b40442cb806b1ffa5c241a883f107ce148427780a718f95c2603582e92cd25c241f983f107ce0fd480282ed20215c26174966900d60fcc1f883e707ea4014175818b20015bae3168662831700dc189818aadb70c2cb34c3ad075659a2a3cc3130e2651e291ad311246928660b28a18ab430fcc1f883ad07560b7c17287750699553e2ac954899a30eac1d48465995232cc2328cd0a48f57a4923500798d208f4654406b80d65b2a6c5c3ab075e29d252ac221069f00ac803406b9ffa402c1f983f107ce0fd41d583a92db6553c0a381c31fe240140cf834f2da601ac18888e9097612d40b184e90a2a411435f95a103d20c7c4e78a5526325baa035c147075640442198167168a313c6c5806b21e6064a1a7cff1033e0fc41f383f52db60fcc80281470386165c1d580a3189e10cc808831118960b0c626834f0ed21fd4b8996d2ae0f0c3c0c5554faa9e5b4ab80c0310a6d5bce0ce83ab075e3fc47fc81a902c218e481856eba61202447f280392ac5577e1f883f507560ebc0ac95df1801553e8058ffd2dd65b6c1f883f507560ebc7fc96bb0c66058c0b0819d0396553c7f883f107e60f9c1fa9005207e0cbc04a89a113aa2864811554f8c66553ab13c7692c4d5bae1f983f107ce0fd41d596d31fea42f47fd418b875a0ea40c556db875a0eac1829668ab3b0eb41d4959cada7161481556cd8a86408ab65c587206d52fe1d683af297d5b261d683af005a52fab60c1892d7501ce32b96ba80d701ac03986b4985f0eac1d48c31185e116461956bb8c663002076c0ed084203cab4ad53111c61e82a2ac55d28a943368669184ad03273c0f3525b816e111492d56758aca1f3ab31c30325e949c62c39270acbf16148c1565997c654cab29c58523d1593e2c2964d8b0e47a2b25c587230d592617894c8ac8f00d438888070a7a1764a5456418aee198ab1cd6032c0958de2aa90f2ac6b0b742c1439d85621c4c1ce498184422602986c421261958ce9f389cc92f714544bd56238b0e45c2582c62f1609587646e87a0ac2320443889484944f05c41db82fd1172289ab03d1d72c0b16248e955e7a9061b2c32e89770baa240c42255e58b0a43a2aecc58721d9574e18887111af156566a383d70e3221bc29a55938d7e1f6c2ce558d8bd2522447c8a3f14da19c24c0c0b1086626044f696ea98f331e4b6c8c0eab1302dc92d558386065ac2513c489144e1e2aabdc41705354bd6319818925e953464de94d0aae754cca3a556da9fe0c3c38d80e504cd07fe0ff89a6a407480c456556380621ad2938c58924e155562c291e68f5b19a43d65203a40627164e28a7295472a8ca6455278af2549aa9ec83b11d954e60158171076e0342084c1090bf554de7c98ab31f05401e1db82469ff73fec7fc8402a00b401c8028402aa5f23e47e25529a3220bc48d950cd91f2462a865d0cb219a100a5fdc19117f554569d184b4a82f)))) (q (q (ReplayFast.packedGroup 6 0x5e4658b93972f1f229cb22578daf0e30ecbc5c643186d5e2645e9787988a338c3228cf480330064144815b0aee18e43e594fcae2315242fc56dd88420f4c4158829105e07641d48acca62b4e4407180dd071617f441d85c3279a59124dcc42107a604ec43689b891eb089411388f485c3135420e83a910f655f4a7e937f04564c543ba82e0a0e341c45f642a988420ea420182a91dde09f413c89b781c626daa30c27d28c156d644e84cd2c860f2456782ef2b695a0613d9710aca310ac79580792db956e644f943f28e238fc1919650a6ab009c2e69354ab2b59dc4c747c1833e4af4b4047bdab2a56e2272c57d0d2a1ef43e084e50d9e244abc2c7730b055e0e36793dcaf035e048da4007835255bc0038a02af03161c8de577fa7ea263a07ac04701e95df60d495c8aef72f341e2495186762542bbcc2531189518613c80229113212c444533983da2744530864aa497565c5ca85f50b860582900cdfd0c32386a454c8a9122139b613d834c9c8315bc99c4aa791ba42523f0c7e124962a9c900410b979a139c0e281cb28c2042c0af4839885250a2124c76f05c5090e014805a800b092400282428ddf1bbc11746f59cd639043d48e6c8c7f08bc41f88390dea18fabbbc58b0b055dd626084c319211fb63d488fd0fda5dce5528ad2aee301540a146f385061bcc117576fa6d2113c05b863d2b155db61fb83e9057d32a6190954705d632a2a98c5d90bc254c2432ca8f0f151e3e31693890bba163491d93b50b062194b2a878f11d95dae01a94270a715da601a8c2ea8872c5c85e8187009e510abb3d5f90b955d9609e855d182d5d8e2b7947aabd757ac2ce5761acee15f4a92575f85e652dabaec1a914055d6e36497078b1a16ba069c0b102d6034ab41c7291de558ce31e863b293d4c9e2e085bf02bd43f644e88c111935a0ca4343c1847a0f02462c41f1681206e462881b1191401607f8609036a58cc4454f1990ea103c13a93268a072524a0d44ff8a060f6427f4edd925a3f5271ec47b08d23c625c9c44b257d2db636b85ae96cf15dc2bc88b296bb199c87e900496b72d6c5b68b5d06ae2d9a5b6c36106a62e4a5adcb7f16b60d6c5b64e399c7a3b6471c866f1dc538f676e8e370cd238f276ec66b0cda3b7278dc45b08ea11b478d53619ef24d84b838f76aeb346f48bd82f3231d5d5e1f583fd02855d568de9687234156e602685670062537c042936b0e7a50125c7c0410ab22e3a99ac029052a4cd2acec0312b1f159c02680869ef323dc7bc41d78822075a6bcc3111af148ce0e79232a6670bac9995587816e56e242dc0372b39033642d80cc9c7f133471f54858c6a561a487c80b290906fe0df890e980b0c3c6024b8b882e2e2a5ddc10517750436086958ea16f00fc85b540b90e2502aac5c08d2b1526a601389a8ab0315f4ac057539152160aba8cf090f723f3aba7d51d1089569ea5d832b2b4d3e96058816d1f4952262ad9488ae9b21949da574b8da20282ba4c32129915d1e2ec949eae8b15bc204574390d6178aba0c09914615cfe0d886a125a11c7631980350bba2c5c9af81f90e39241e02389070b2a03d63e687c7063e1c7c07a55018136540298ec04d2639017e014829500bd393e14a8e4e9213159448455d5805257546f9573d94f6003c617573b8aea4ce2b9cc7c7167a5182b9bc4f723815cd62bc8798905b20fc41685e2ae671b5cb98c56f12fd5cbe2c5856325855cb62ee80352d355caea68899c809f013c05d854d02224dbab94c54b022b0454a7c57278b1e4a62b92cbe9033a085410c842702815c8e04d8575101e4f82b90cf7f1ad218947d754cb8026532ab8fd44d2cdd5c7634c971b83624b42b8bc01300320212b8ac01b002a0212b86d70726c25c26b83970c9ef33de49b097072e113de6492892d123e3de2b88c4e306995c3649c8fe2ae0f24fc4949706ae13249448e8f74ae0f24d47f056f387ea210c2fb4a45948a2adab73d6e70125280e3528a02ada705ccad756cb83522fa2b64c55b00825224a71948aa62706c4a6d931313dd5aee31981870cbd496e31e925aa5ab4b5457b553591ba54d2b51c5572ba159e62de854c9f7b3ef4b2d55578c72555a988d311059d56ceafc8582ab2b1644abcc04d0a9e1cf4042523b8d9248ea2e3c8450bb2171aa80c571081153a62ee8b26a9bb15c4a3dc58d2d454f260dd9672a7874f24b14538f8d9e59e2971c52718f94b560c880b728f642f2968c5e929d259ba967c8612b654aa60648bb6a5270844b12852709ae578403d8396878324d494941d783ae58f2066c40b019a0f02936cb910f9941f6808907d1eda24b47e9507d9256250c7bd5011927e24f44928f7084db00cc1e3826ca00f46e4899816d2299401680292e10d364b52802c69d0d4e4b3a77ad0fd25c64b4435992dc9de71dac37b4eef87fa0fac0a04e698c5a53749e18a36949b1f7c99f8a4d0b3939160179579010d38fe44f84369a930d7c27d46818d0219ec2c14bcf8076067c5e7800317d1351635b938e99a321845a44ccb98e231a41ae8c629967161c01f4b9b88662e6a654d31129912d7e18782b10e26099a574c32f2109292e0c196ba93d31da4b1443418aba009c0908340807f40dc7f889e90b2e0fcc1fa83ab0752540c6548a4b06a21c44617853900a61ad42c094e1062257cc01f83830702) (q (ReplayFast.packedGroup 6 0x41c41278be305511d6e0478227136d0f361e6888104622e3406e80e316c60e149bb835103b21084022897104a2573c12d8023262a01bc0a1935b25ee1424687804501ba038c1be82850552430c43f93451b1a42ea1e6cb8d079a038c9bb84210752381443c874f0eb62d243a1851f0a36050c112889100de0a2e1b7828a9c0b2d8c1c28b9fa6ee2e7c5e0c20d18852e7e210814300f6310a5c6c1d908420ea4b6c83d3105220bc4158acc96c72d8c58cc20316312d8e00c8b6301ba037c9c84b63884204fc21083d310525b6400c81d9075207dc1018695aafe05721cbd07125dd0aa6210937f05524f641cb447f82c64c34519438582c64ddc34a874b070a4e24210930d042204fa1c2c0190d2a0e444088813100e0e14478847f2f01224611282688d2b2244210869516231c5c5f648c587fe0fec8178ffb02de404a448c1630032076421083a90562231415d96d907a2366441486651c0a0aaa34ac38508420ea45f186950ebe218c9e38b8d2a7e089428d4695870a4ddc85a8397071301ec97b438582c6108434a82112b9e0e149c4930c870b1084ae7801907121a5428481f70a3e22441c08385146654fc5cf8b1102de40bc5b14b1188422c447fd4b9fa0262d8e9bf8b1182ae1d7a519cb9f200d22460b181d9071e5b6412f88908d2b058c0ec86951622077c331869507120e041c2816326ee076421083a90cca18b46cc9315027e26dc06e824f16c641c45f193c70dca28cc3af4b11884204fc0b1801901ba4e4234ac163003210844348b41281e0c3c06e8695217a057c31e88f28d2b058c2108b41049e1a54187825f281e21a41c48381070a07641d481df17c6197cb0988a5290623b437b8a3382ae146a34ad40f070a4ddc2109315136d0e160b1937700320764210801d0af6005c008857f14660e141c48b110422366470582c516a2198c4348b411742259c12f830f2c4a1b943af88ed09b61a5441d9710962328cc2bf808d02c60764210865f03be147c5888b41061e5ad2588c57f03b2058c32f8a330b02023c5e08b11011a2e7c8dc4b118712076484a92ef04be0c6a519c57f011a058c00c81d91466198c58881df04222f048dc4a33884207649bb857f011a2d04a188d9912ce01fc519874b252550c60b1865f03be147ca7f88f0a84330d461b86191885343e6148c37185a310c139957b082e21346875391871e07dc705537783b24ddc43693912db2038c29d53a79b6e37742348e0288ff11fc6608467191511fe23f846b18f54e469bb886d03b21a4a9c1ccf719ce19bc62b537788420f4c07193769c1713647054b838d1e36348dd4b1196222e0c5d7846716714dde0ec8536a62b01bc6cc514d81c614f2861c87b09b64dfa14cc41705324f4c44550b589ae21f4143937e9c170b840e14e0589b214241c781de9b3308440a14a75833629d40c94d8fa2b2059c8b84b9f973e44a40b7913a973f05aca1049b987a620bc05f497183b222421c5c91d23810c066ef8de5124e37a2170d4d902b10a0e70e8de108d236ea0abc28302ad00662108019055f5b645f681d925dd055e14489b68033135421083a90032148415782e102ae113c419838b060123d6324864719c116d6428877f0f561bf2180d391084213540ab844f10560f4c47a89b682af108426a80190a4223d41808157274e0cdc9c1415789aa0064b1285b502ae25bc21081d911ea148418089b91122096c9c88143288a01bc4db45b58842135400c852111ea0c044dc82af05c24e441d489b70717523c9ad415783b253fc0ec84d50032108429082af05c2055c1c5887b10f223d418089b9079a5894479897106fa52ac0e5857924a50e2ea50925303950abe2108a3501be20ac436813b055e113a170c38b0842135447a93910b6a113c9b4882b05c20f4a2dac38b0842135400c852111ea4e44180833713724e0c17096448717108426a80190a4258949bf93a71052591422783d3146a2c5c9e683010aee15f431c937706f60df45cf838b12ce39348198fff205e404c7f9903b035222f46cb438b973e21ec43f85b51b1a0e2a5cfcfff205e05d4809438ba186161485a40198842135447a821103ee080cb6e80e301ba0e2c6c78019173e36346cc903326fd36668dd81d9042207dcbc88203041a13549c882e12c8a4da445391e71b325e2cbc34d999c2626dc45e828526f647ba1c5c4d527224d14702838b26fd2e7e0ec821103ee5b74bc883cd0406083421084d511ea363c00c8b9f26fe4e9cb22844f279a15dc2be902f2066404c81386991b325e4c9bd97892075366680984d5089e0b4c71c847f1b3250c4807834d05f6418c3f8903a9b33147c19d904711de410c47c8fd4973f363c0ec821103ee5b74bc8813301ba038c101820d0842135447a939107160b84b229369114e36641848b9f223e47748e391e722aa06c42f48c54973f382c0b78b9f2375382e8ac978922992e7e0b791b7222e43848d9855b2e390b861ff83cd07524f342bb88b10c760b844db976f108a097c1448b9e9c0b1f1470294b92c8938163e296f09b334e0c14289b685c315dc2be89b72ede0a149bb401989aa4e4443d8bcd25fe55f44ac82e126fe0b4c16d8019136d363eb6e820303ee135443f931526fd36366c68d8f1c0a19bc70a4d8f8cda19ac7054d8d9b1e36343348d98af272a04453937b11e5) (ReplayFast.packedGroup 6 0x2a940ea87e90fd6165c1ad838508d3310c6d3807901550e16b2e80a7185230fc3a39420865b379c7178dd51c0638747138e2b113e215c3d488fd15a24f9cb2e80fb0c3236a40a1807f1bf10a0e23f8b1907160aa426c875b2186099400c82830df20cb46c78469070a08445cf85270f42246c37e8dc31c4e1e0c8d646fd8dfa1e248d646fd9b8a36fc3d48acb0efe5dcc3f5438583b24e9c42b8d8f0cca0e1437e864323511bf66f38e2f1872370c58882c31c564f1cb4f918c88d300643ad838b08fe2c6413290c305060cb46c781d9274e1bf417d82ed06ae0d4c2348b9f0cca0e1458786431b52311410680790a4e2cae40780aa962318544938b2a961f47a4124919688d3389c2348de28dfb0a0c0ec8019071611fc58c826521861d6c19693a710ae363c15484d9097e10846c386fd1b8e2c3c6dc8211173e36fc1ad8d9b185601e40a14b0f9b86371448e866d0c2a2c3a196c6f903b246845888dbb1b8636dc6e28db11b5a370444e891d238256e455f930f065a365a6ddcddf0f42200c6dd4ddfa34246f4baa969f16c536ee29391c1041a2fb66228c47123a310a588d1a10df2108443193c72d3e1bf45b191bd0f4225ac5a446fda78e08c40ec8dc31b6e37146d688531622366c3a287571b7a36fc3d282770efe1bf2588c35b1b7e30ac4b5820d0a4d0a0e23f8b1907161d6c861826500320a0c8d08b11278e5a7c5f6825b0e92377c6d68d9b06b636fa5f6cdcd1b760d5c1a98e190eae3682588d1a103b210845888de11b9a387c70e8dbb1c360b0c1ab8353123a0f2470c8da10f561d0470b4b1197da096cb4f8b111bbf2d8c38991bc9623370c6db8dc51b6236b46e08d9b10a62474adc8aad01f50a0e23f8b190716006414184211621371e6f28e2b08d237026cbd4091b71363e6e38dd508d236b2687c84d10a638aa587cdc31b8a37043628b0f110d342620b8bbc853b36547168dd31c4a369c067827306b62b443f689e30b2e0a7402a80a899d730dca9f921499cb24cc4908e2c98a718644434c399c26365c3368e2e870b377c1c28e12984f46f48d682ed233511fe23f842101be4bea5cfc21125d92e3661d8c270cda311a595c887161e2d8223fc019055213640ae8159071e076405e863d07f60ea456696d887170aa426c80190842058c1c5821108fe0e3c09f447f8842076400c826521861d6c1c582110a4e25bc4b3816303be51fcb2087cd171a2cac23f82e326560c725c6d5072b9e1e7223fc77d06322e321c5c163055213643ad90c304ca00640ec84210716149c23f838f03be1994b0994a111ba2d044b2932b0f9a0c645958b8d971a2e7c8a4816722c12e7e17a8b9f22b62e0c8a54b9f85ea059c8b18b8322e52e368d08b63231e46fc5c1c7d906463a6a5b1c2ef231d2d762bf865e9657363c8de4b1f8d5a48cc350927291eb08a44224695ab9e4bba23fc38b084204fa1c5c163055213641fd801903b20ea41c596d90d2a11fa452c16311ea5e1a1cbd1a102de452a1c5c01921860aa41fd84d9041a1434452953f0266058c1c781d916560744347838b163e0e5c59c93bd107659542c885f89673058c6608ce32f0e34140a4861524c50e5e323839708d632d465f8b378c2a2cd649992e0872f191c8e092591266052465f438baa7e32e46798cf7072e1a4431b93bd19ea11ac1c5439781ba0764210859100a60e5a595c163071e26e446292f1105e20ec4778b2b1972338462b8cf502921924235925896572c7c3368d0719863424672814908d6185492b4b1f98a6316c62f86150c8a249c97048c5a706231462f866918a926e6a3391ba914b076445292d8918b19ac3368cea914b10840b181d90cca2d041d488a50c5e2b32154c75b2186099400c81d9084214849bf8211041a07dc101882907a20f4c1c782a9044e0b9c4dc961311890aa621082650a424dfc41483d3003207dc101838f0422148c86181d90552404c9a29033118a21fc33288dd2076403c18c82fb1c710aa69a2887910fe0aa23adc2650032076421084d70a42084410681f704061d6c00d8b1f06890aa66c68b8321764194845843305512c7e26b937f10520f4c1c790c31372231433296130f36573c9c449b9a68a21e443f8d8d187242ea3adc42104ca135c9bf882907a60f443ad834492e310844db80232db200bc09d41c783ee13640e3474389ae0a149bf450b884203744dc43cd96ba3bd21c2c4691b710abe48e8e1484cb108413282ae85171b94b7586e684cb0e145b182652a7e0f341458b9e879b4ddc1c48b63070a076461b428b870a2d8c1e6828b26ee1854285828b070a2d8c97b8c3a8a1701ec61d42a99bba379430a8dde851710840ec838516c62e3406e93771b324c5403d8adf072d0996210838516c62e341e6823101ba038c9bb83510a3e050c02a807b00fe01bc14582a90a1625bc4b3826500462c7c59a8b39082e2e2c9e982a284cb038c0ec824f044a099443f8c388a172e341e682a9084207641c28b6326ee147c0a1806f01ba01fc1d4850b136e41c4112851b10222f8a285cb2b0c2a2cba154d37701c6108428f814300fe01bc14581d9070a2d8c154850a85170ea443c874f0a361d0c112828b1121142e1d48e01166e38444db85ff044a382443f851a85534ddc210851f028601bc03f807b0a1603740718b63070a25b44b78b37136e))) (q (ReplayFast.packedGroup 6 0x19940bc8863278e2c944b583d3071e06cc0f98289114a0a0a144c22507ee0a1403e89b68507093c235925902923134624835b18b1093e6338cbd06b632420f9c42104ca033c1fb8521044a080c10881d90cca08341ff8019234207cc23589b70e860a241e288a5198632f464887a9258106ce2108265019e0fdc290820304220764332820d03665e1c8d441b38842099406783f70a4205e443183d3278e0894291896b041a31d406e80e30842099406783f70a4208341ff8aff1a02008c1ad8743194505e62108265019e0fdc290820304220764332820d0032093c0bc8cc10842099406783f70a42083400c8cbf03aa108413280cf07ee148410680190366319a12ec89b0cda134c47f41b38842099406783f70a4208341088019197200641328421019e0fdc2918521039e08340fb8649189e214c48d86151a122ab45578ab7150629c453c86c70d8219b495d842104ca033c1fb85231236148410682710032330c4ac8cbd0fca0d6c3ef88bf1922208485a8723197505e6127842104ca033c1fb852104220754291891b03ee08340d9864910a611ac44e825d158a2afc56493e7287e27240bc83d310da0a7415482831c66049473142a984ca108406783f70a4207dc1068c5a853b132c21c42839a122ef41ec9487029231220bcc1cf018205e40a48c4918ae342462d41b38842099406783f70a4208341088cf50842099406783f70a4207dc1068c5d03aa093c1d1842104ca033c1fb8521041a132c63a801904ca108406783f70a4208340fb82030422076433281b3071e2ce20d9c2650842033c1fb8521041a080c10881d90cca073c291827107a6211c4368645123633ec682812510e20a0c20b8aad275a06cc88f424f8842099406783f70a4208340ec8ce30842099406783f70a42080c10881d90cca083467081d50842099406783f70a46246c290820303ee00640ec8647049e395c7a384cb029211ac44e948724b2287c1c78ac907a6211c12e424f83aa191c2108265019e0fdc291891b0a4207dc00c81d91092093c106891b0c8e212407d8aaf14e232d412ec46b0695093e7188e7909960524235889d11920d2a0eac42104ca033c1fb8521040608340ec8c370842099406783f70a42080c10881d9049e22d433281d50a46246c0fb820d039e0064687825d12b230ec62186430c2a221c5578ab714e229e43638c311882227445f87e525750a0e30a8887275e1b0212ecc3b188622d468781d904b9093e0ea8265019e006421083f70a4208340fb8523040608440ec8c45129e30ec141850a83ab108413280cf07ee148c2908203041a09c41ff8863278e2c944b5896107a608c411281d5049e26dc3a1829d0e9e31146208c2d188e30f42da8c3e853b1c5c3b0424f87ee005c03e937083ab08941448adf136d033e23f8b1907160aa41fd842107520754434940f049e033c14e921b03b20c04141429d884209940ea8869049e033c23f8b1907160764293820d050730dc4268c42849f25845a440cf84ca0754127940f08fe2c641c582a909b20fec86180190752033c14e921b05060c06210814301c607645ac428383b20a0a157c7130ebd0a7613281d5049e033c23f8b1907160aa426c90c300320764293820d050730ec12ecb8d18620e1461b424f8422259c29340cf871611fc58c82651c22033c48d8bc10a4d033e1c582a909b211fc58c90c31c5a00646f2889f0eb6374c21081d5168208c425f83fb04ca0ea406791b12436259471287ed0b2e11a4621828d0539033e6f28e2d1ba636540678acf1436093c2108b4104ba5a7c6e082fb05da0d5c8cf919b1006389212ecd951c5a19b444f8421168208c40ec97790876083483089650539093e8d091c11c7e25941618e251b820d6cbbc8da683ab076400c90c3055213641c5847f1632108414195cf03aa093c12e8de11b22387c6fe8e1b1c1a19b46878b1084bb093c0ea847f16320e2c15484d9218600640ec850d04ba0c041968ce5055e3842286c84b10ae3802285cc31171a10ee61b8c43070b2c44623425d850609741c2432d9c5e0cb4701438588fe2c640ec81d507160aa4210813f041a143467591e4865b30e47098b111c5509760ec84210d29093e0ea84210506573c23f8b190a160e2c15484d907f6430c13281d90752218c9e383d304ba093c1298b49243625ac0a1832d087604246c68384887713640e8868f136e5824037883f0b8636bc3b043858cca0e1496392dd087626dc5798ade8877019c03785b7186a155c96b4385870a26dc0378692870b5c14597432d809a514405392fd12e1075621082832b9e11fc58c838b0552136425f875b2186099400c81d904222e7c293891b12da0cb40ea8dc91b12375c6e98dcd1ba2215c1c28d9d01f62ab4a3886c52c86199c33787a51b96373c08485490ecd0e16129976d00f230b20eac42103b212fcae7832d03aa37846c88e1f1bfa386470d8acb1a1e2b440d293e71b42221c12992012eda01fc6fa41d58842076425f95cf065a21440ea8e251bc6364c71481a51b4a094cbb680791881069644e83a310e209cc20b80fb155a50fca3893ad0d8a590c0d281ad24920c8c21d41d58842076425f95cf065a21440ec842103aa38b41c28dab04e6105c07d835b156a2794bb882a0870b094cbb68079188d07563bf87a915962b445698a8727ce) (q (ReplayFast.packedGroup 6 0xe261c484210032115c251848b0942127c03a82110226246c4b7895b07b20fdc7158e031c5e343c21c8aad087636a41548c531bf110e644f84cd287e51c41c588fd1baa1e9485a8e2287ef22743c288c11a1e212470043898842006422b84a30916128424f80750422044c48d896f12b60f645628abf158e4f9ca1f8aa507120fdc21d889d17160e2c6e990b5087110ee00c891b0422044c03a84a1094638ac1968e0288730d845c587851c4238b43d287ea87ef37045c58dc287132afca3883a90842006422b84a30916128424f80750422044c48d850712de256c1ec83f7071237146cd84cd2c864c0c3d28dbc87ef36a47179303099a227c47e87a51c450e2655f9471287e108400c84570946122c250849f00ea0844089891b12de256c1ec83f71b560e242669643216a1e946d143f7957e51c41d484210032115c251848b0942127c03a82110226246c283896f12b60f6498182a907ee388471684cd0f4a590a1fbcac527ce2124443814300f250821eccdb11bc6379c6f48ddd1bca1e1444d8d0f11822b149f38b8b1b3e0aa46298dda871336ac1c48d9c872f246c07d438b8586132421b4389858638fa19ac361082e0cb45568ab513ea279455283351de242d47a98275054201546cc433586c21ea413984d1066a1fac179957a870b00642518457099a227c14e8ba916c223f40a38667038e1bd473590b50f4a399a196c84d01f50c0644f943f28e20a745d48b6106023962154c07f1b3108be11780190a0e1454108849f0916108409f80e301ba0f1c154828900ee40bc9bf4301828e199c0e3422f8422108409f822f0553084421093fb028508be00c80dd01c6256c4b78211022601d424f848b0946115c21091dd02862d64572822f19123204140860310fe320a144d18323520bac8cb428589b62452140c4d70e860a0203ac07501ca01bc3a7828381c614da0eac76924d906960d29155227605948b6407580de1d3c210813f041a01d2037c06f03aa5ada0f9d1b1116e46b20eac019093e01bc09680e510de075421083a903e604fc282931704fb20dc2f141f3805e07ca12ed319134d06960d293bf225506960b98169225105669c582f9051101be037853482532ad45578a7d149e1c0441185ce80eb218c43c801908420ea45a485170a0e04fc0a1937f055a04da037c019084201bc4318b490a2e15cc0a1406f80ea04a40d2815900de075400c84210286144c8d4406f825201d40d2815903aa46a41c4806f146106960ea84210422366458586e682b30e2400c84a10946074203bc28304560a1416f407582520e240ea80750032127c25084a308420694108807702820f1c13e40778032069428281f7042204a41c4849f0942122c251807f00ee0974810889102b205e6861817926fd097600c849f034a04cc28281f70422073c094838903aa01d4250848b094610841ea882b04b909f61548279991632240e88c8504f22cd212ec2a904ba2454b2d81d118f630ac62582790292498a12ec1d1191632246468c4b190a09e448e825c834b0d44094838903aa01d400c849f0942122c2518421027e050c29480dd078e01fc25f84d909b6135c0ac81a5054e07442ba86e6834b0d440d241298712075403a80190842145c09f814300fe04a413e42a983a20a9e8f482f9230509f624f84a1078e145425181d104f90a96ac4925b2a190a261779176850708ac12782e484fb47a48c191a923ba0be413ccc851912185464041298032108428b813f0a0e14544b7827880fb04a403e8b5a84cb006424f84a310fa099213cc019093e128c3af8be304cb42d49bf815716b604a2127c5810045069663b8c8b18f632246258c8d18c2212448e81a4845f08bc63b84c918f5089648e93aa83ab08940ea821102263b0a117cc77190e322c6448c8d0f52212448f93aa844b07541088421271204ea0eac0190942128c33296b7003212842518665025a127c01781d503e70a9444841d580321284251848b0752430c0ea820d03ee141498b8517273a05e69a2817883ab006425084a30226199203ad50300e906ce1e3822f136d044e21080e5027d01d603a90c30032128c24f8bf50942122c0ea8211041a07dc282851702ba044c9bf817990f221fc4629065219206cc0bc41d5884204ec072914c83a32294bc641b3836607440a48c3b126631120e8ccc1126632e20d9cc57126631720bccc43197e052462d40cf8d5e1a648f94075819e006424f8075112204b429e411397e22fd434840cf8842038ca81814080eb1084067807501c60502067c421019e04b407282a50281033e00c84a3093e1e843ac853a8033099421080cf07ee1484108820d0032044cb8596d904b2076429e411383b209e413e80e301ba044c01180452e062bf430a8af082270a9c9e340198842099406783f70a42080c0fb820d0422148c00c81d9075207540bc88691682503c4a7822501c603741c78113036646ac0f9805103a106ce1c78b27072e46a2089c3f70a4207dc101838f044a148c4b28961129e083410883ff0366074479681f302261a3c2fc8b27107653fc4794113849e0e3c08491bb08ce477c4dc81132c262374173831883e7199c08488c483a35c0c01181d116022d74570866d137106ce1fb83ff050a01f4140417983aa108413280cf07ee148410181f7041a0844291801903b2) (ReplayFast.packedGroup 6 0x27da021c1c707e60fc403b834d02f21f4c1d683ab04b6068440781b305820b9c7f8857d07e220f4489857507e60d3481f832b2da201541cf83ab075207446498089191e32746488ca518c6103cbba845910ea09d471f8a1d13c6010c4d8829f267e08ec119899d001a03f40188537172e325a0e8c32b07560ebc04d81d12b924d040ce906d02c2067c82f41d1934627f41b58ffd09ee41120d9c179100a5b4403b81b300ee08bc0bc8805101e0fcc1f8834d0fa6099482a90592092412c999934f13d62c2c5468a9b0df21d242c487b1293a1e2c82890530d920742132c077045e05e4402880f2da21f4c1329077210e429485693332bc627ac54689f716162a6c1b586f90f62248c3c5426580ee08bc1f8883d02f2203c489880507e60d343e9931f134627f41b582650b5a0c5c74f8e99125e433c84180dd212506860e383f307e201dc1a68179075a0eac13c81a105ce0fc41f38575101e14a404d808904220f8213cc25b02f2071c1f983f100ee0d341f38575101e2014294809b011208441f0941304cb0c5c63b425b903205e2117c1a1213e2ba482641c782f21d3440c81c683a324744908f0a838f0fcc1f38b0b057d06ce1f983f107ce0fd4865909f2102415c85480dd211d06b619596e682f332cc80d4157a63e57a45b840fb8ae24b0a071ccb108b2330206ec321246a53ea03bc7ef0ff242dc03ac587203501be53d800f0aca531c3b985370a7216f4a4f406d899e03e49d64019803201bc97b401980de10840a180190a2e14140fb851301f601bc0368075093e128424584a308425adc0a080e301ba0f1c1c7827903a20a2403b817881f701bc03680190942128cb5b866480df03ec099806f08421c5c9d1413b85de2e0a089c74d0e965c5207dc421003203ec1e3813e81f7108403793a301c604b45f3406d8842084409f806d0422044c00c84a10946108407d8d990ae20a2a07dc0e30422044c29b407da8fe5c4a036c211022601d400c849f0916246c28a896f12b608bc07d81ad00da192409d807d10fa055c7378ed71da63acc7678b8b099a1e944d98aac82af192424f848b0946115c3c281c720d2427412d81731c9a4174ac4905a80fb04ec11780fb00da19240d6895b0032141c28a891b0422044c03a849f0916115c9bf827102ae01540d98785038e096c03e8e791e8e2e2c20b93fe80fb09944248fb700fa2ea47d58a1b216a2b3c5658f0284cb227446090fd158a13349f38fb717163a1a12dc16922c5071e1b083571d063a1c73c8e73109242d4ada87a51cfd06ce7378ed71da63acc5c58417113621242668aad156a2abca3889e514e223f415087d91181055e2108d9882770844089806f08425c2c154828280fb13343d28ba92936590a036c1ad12b60064283851512360844089806f0916128c22b8421075201f45ec8f491f7204ec742930304b65c2c7d680e301ba1e94a3083c926fe0afc160883500da06ca09dc01908ae128c1088113123603ec03e848b1e92256c7dc830113be01d47da849f1daa06b4283842106c2105c0a18055054209c413a937f10fa3eb203ec1ad12b6006448d8075093e122c251842100fa3ad47ac8f5b02760cd473d413b8032128c245807d00ea3d645d785070a2a01bc21083a92606096cb8582a91ea6038c06e8f4128c218649bf82bf10fe50140e38f4c80fb06b44ad896f0032141c28a891b042201d4251807d1fc621340ab937f10fe21f47e38fdb0c0616ec4438aaf149e04ec06085d2838f1504851413b80ea00642518fe3093e3bb4037842127465c2c09d82311d1e01541b082750531055e210813f07fe00642518c07093e3bb4245842101c603740ab9461050201dc7ed8e8f078a3c5c3d3836105864a7203ec1ad01f608bc4ad896f0032141c28a891b0422115c266889f038e2ab414e88fd159e286c5d4816904ca3ffc9bf807d04f60cb203ec0190946127c4b7895b0a0e145403e821108420ffc09f80dd01c6256c4b7821108420a04196c3c522e5099607d822f02da19044b780190a0e1454108842107524c0c1329392853b01d400c84a30f521e9414e832d1e2a42d47ec429d80de00642518421053a3c3c745825b04f60afc03c8cfc853b0ea485a93031ce9071ea1f9471070906b607d822f12b625bc48d8211022601d400c848b0946115c1c481ad155a50fca3881c70c923f841c28f54838f3ecc7a2889f17522d8414e81470cce071c72a43899fba19247d741ad81f608bc4ad896f0032141c48d82110226127c24584a308ae10841d481ad07120e2c1cb86491d020aa413d8f7f26fe21fc443860d1f450e5e4b781ad12363ec474682a918a63e621c5c3970c923b9c7468f111fc23d5498182c307163f5a1cbced11d023c047d98f4526060b0c7d4838b8f560f221c4c01909460844089896f072e06b642688491f6103ee00c84570942246c28a850712de1084251848b093e01d4108811312b60f641c48e251b7e38a4713889d035a2ab44248dff01f636941548c531bed06b62668871074650fca38838b1c7e2ea45b088fd1ba20b040a386670f46071c1a38d9304e209ec0d68da5082e4eb21c4c4210032115c251848b0942127c03a82110226246c4b7895b07b20e246e08db71b863714424889d099a0fdc556947111fa2b2c3d28dad216a36f21fbcdc101f6366c1548c531b69)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13e49d88cdf155e084c4118f9283ef46840e7823d1096105c291891b024a2ad455789e5276255ec1518bb707be015406084f91ac6080c10881f726e637ec7c98e531f1605ac335900489f34aa46fd820719bd0c1e7ce86f9051a0dbc26b8f29047a12746b1885509f239143b387630f760a1c1a38cdf060e2cac8304855847a212c20b8853054627844f393b115722edc08e888c90a7048c08d92751119127621392b90a52115c24e44f9a4d60df43b343db84e63bfc1ed83df078213e47cf845908da3d0c2038ecc8bdf1344262cf43080e3bfa0a4c1d11bf613a434b81cf1ca6085c26288531f1619ac07f85ef1f3a0a2c48d84ff145e28aca2089cb036a05247a1849b092e3b3479483a125e63e543a887391cfa3c647cb45ef81fe19ac4a082a10826182451793e714a617ba429c86717a221fc5cb936b0b7a164494b96550bc600d4a4f853887230e4466f48478ea21e8212ac2d304a9103e20786e9047a21641de8a0514fa1c02420c62d0cc1207e109896f20c117be2f7881f111520feba9963a907b188c9ed8822906f540c0524835955e2eb2418c42919a1208e311888c9043107424f852284bb4d2c12e893a903b51b485f47ed82e605d489947eb9666261a3f4c4c304e6103cabb47c98ed21fbc3e347bd808204840304797900658723adc80311961e6237fc6ff103a1c0a3a3c15923362aec8c347438aee16c2399c27b05311cc618987a08dfb0c4cab9457b91a62394a7f871b0bb223d42bd46f7916a219237acfcb1f9a24d47b546c58db22eca318d53510061b1221fc43f096d15fe2cd85d50bb62c4c0268567006215dc2bf86310cde52fc5e988448d8f00c42b996ab0a6e1c1c38a85d5290653dc33046c5960a57ea360cbd702811a562f486a311f254da349c76f06165c4a33fd483220119be43f887d0a9519b636b852a8ccb204c2b796988a5720142c5852a8ca318bc318949f0a6a176c2bb857d29061ca437b801b0a9d19263fa96308bfb1cc495545d3806e529c38b87090a7a173ea4193c48b770fb41f481ca80fb23a403e45b5806a177496a45818c5a1b2c734865c8af70c4c13643ab85d60eaa1cbc29500520e5a2a4d65525051436139835b2af5142e2b285d50a69141e06f96d889a713640e544d184e60d6414d429190e20a449d684cd955a223a148c2910a024fa444744cb8986485a264c62d1581128608e862a893b246c1dc447f81624d5223ec63902b511ae3fd82bb0132524c0414469830e18cc58b95870395119e1829527158510ee01887bc88730be48d0442385f20e2614a83888813103c6a443f784f60afa1f8cfa11d5d0f665f7969a877f3abc0d880b12b7d0ebe2df8582875b3bf43dc8f9a80a30144399854e87570c8c551439f814239021cec79726650e5e01d8df30717266c99f43898fb25ba21c2c103027d0d9e2b987ce866b14544b9432d8ed21fd46b343018bb62152161c00f0a990ab62b7853885530c3c1ce42a18826074e0e9963c853b138ca6b429989c64932145c86114a10a260189461246d0a0eb28823107710a06431942c84ab054c1df424b84025944795824b04aa040a13cc86308460f5213ac84b0c4a2232132c5bd1c69096e24e95d6847722a4a0d879c8107020c02580492659020e0418085055a4c5a0e6c6a3039908ce05889ba845f1f546c041d18116402a0e6c55b2b19050eb7081e6811732cc80d856f1966406c02183f307e20f9c1fa8ff101165d6c87990311fea050c04e809f1fca3ff40e5898b06ce362c4ce94d11ff5050e65980432036022cbad9031108220f41f983f110860fd446187c90b6e40542fe903f0e6a246436b8ffd0396408c1b385e903a1022e659901b00860eac1d7808b033a0d9c7fe809f08124fdc0b08650811732cc80d808b0a6e00c47f280430286230c2d985b7202a163434b96cd2061050e659901b011614dc0188fe51fe200ec01a8ff5001e40ac02183ab075e027c7fe822f02e6046c0e6858b2b5e27442d7854d206226f433c867f29b605847fc408b996640ac80d80431062210c045809d013e3fc47fe8367045e162c2d786970bc63f9401d8ffd07ce0fd41d483af006a408c0a1812301d6058c0f394d3139d08be7fe83671fe23f941f983e707ea405402989ef134227540e68ff5006a408c0a186b50ab6048c58641cd8076010c0b9811b264656bc34b97072061022e659901b0086210441e83f307e2210c1fa88c30f9216cc9fb9015207e1cd4751858d206224640458c01039a19440e885e92045074672f8e610f4a3972045ccb32036010c2d983f5108615ec46183f31062178c07080350d6a022c02941c78ade14da0d9c57501364fca0d0cf792e1a3df203bc56f0e221d82021c1a1038e010c11790748087071c0d080772136010c17482f30365071e02182e9038e1df4b34803f03a20bac402908883a3071c3be803f045e201483c41c7845e068402182e9038e0be417781d0838f08bc0d0804305d2071c83f422f80860ba41d683a910b61d3423e41d1ab4241ca0e3c2eb2b4242320d9d5a12109010e02181a1902605e2021c043201501de4028178808701dc02140fd993232844938ca480ef3fc40bc873716163f9403b81790fa640fc01d81a10359010e7f8807700860cac81f404380863f940bc87d301fa0da40d0c2951032400207ec03b252a) (q (ReplayFast.packedGroup 6 0x3947c9806d173212b46fd81d92b9e2d047c08f950462213430a8645025101b602b8ecd1f3a033479480e5155e29c47b18f9312823e7c4ba88492382124c2558f431bf6191c1a5405780323e740668f2901ca2ae49dd8aaf14e2271c556943f1ec63e4c4a0841300ae01b47cf8975109247040738dfb092a3d0c260889d270a13ec17788c081cf078432384ff10360d7c3c48e7d02fa096c7ca406d80ae10841d48b991bf607840e984fd09fe394c26184c106be3bfc7a18e7d19be1ccc24b81f520d5015e23a84731f3e2e646fd40199f3a033479480e515724eec7b18f931282104c0738e7d02060064766835f04aa4be472940198206039c73e8f931ec6358c0f18f9d0c46033479480e515724eec55b8989156a27944a08413026a0524275801906ca3bfc7cd805701f2394c0368f4308be3e7c3ca812480db101c0368f9f08ee37ea02bceff05d2104c0958127004e0a4402b83a507460e9c4c18f43130a0b4c1639090829314048d884c31dfe0dc466f41358206039c73e8f931ec6358c0f18f9d0c46033479480e515724eec55b8989156a27944a0841312f225d43ca81250a02130c26084c4824b115c209835109d6006477f8cdf080e3d0c1d1845d1bf60c741188125052204aa092c3e301f20a7c729805503e20282081c0e71cfa3e4c7b18d6303c63e740668f2901ca2ae49dd8941082613f427f84c309820d7c77f8f431d9a124c20389752381039e7c98f631ac6078c7ce8623019a3ca40728ab927762adc4c483a91282104c5e8841f0206094c12682591d9a039c27e81d709fe130c729835106c63bfc7cd827b053a5a043fb90c081cf104c22b847508e609547cf8dfb1ca621a407c80e707a5040e0668f29083e3e4c7b18d6303c63e7431180e515724eec55b89891282104c0818457079e0f445a0886f1f3e25d47c08643166e4e5c93c410389fa13fc1ee84c306a204ac77f805507ed03967b18f931282104c0728d630c46223a072cf6308263e4c4a08bbd1f0221bc5e88421025a07640728457026a39f4092825f1f2a3b34128826306be040c0a9860904e60e147c581f5040216f49b581491416178a0a9c413111d04d67b1841312822ef47c080e52e163e54425888b0c123e2c9ba807919bd03367ce8f631f262504ae18f9d1ec63e4c1258d63019a213c4a08413155e2ae49d893bb077a507c06081351bf607840e984ff09fa394c25f84c309823bfc7a18cdf020a0d440fa8f2b177639f40e18365046e3e6c76682d306921edca62413595724eec7ce824b1ac603344a08413026a4be427f84fb153e394c0e784bf02a504d67ce8413109e033455793b1283e03041de823115724eec1258d63076225045e88351050e073c0ed8cdf1ca60a0c0828e7d06ca0d6409a82371f363bfc7ca8ecd09c62eec3c980a70386163418b815505a90a1eb1e84fd1ca612fc26081ef02a704147a181530385092e066884f1282104c3118abd03c62abc55b8ab9276226249dd83bd283e13fcb1e84fd07ba032472984c3098204ac6fd8eff1e860a540368e7d1d9a0d8c9798f9b0e9a3e52066c94108262f4422b846d08de11c422c8ecd1bf63e7c7a18407114e114477f8e53050e2abc55c93b127764be41a8835906ba337c73e8f9b0f2a0c741188bb70182092c6b180cd1f02196c9b34287957a2ef45588d631f021824070865b10ce0a1a12fcbbd024a3e047ca825f025909ce30481411f1602140268b9684ab11d412a8f9e81cf030407381270c3a3e0212dc0c12e15095622d84731e8637ec106c15309be096a0fdc4ad2ef101b624c82548033105c1a8835306b60d647668f9b19be3d8c24f881f083a3e4cae78f95109600644108527097e135426c81cf041a3d0c7298d63074603e4311940b107900661a98ecd06b23d8c24f841d2b9e3e541ad8f9b19be207c7c98351123601b429083f9053600646b1406d9236049455b8989156a29f455683591ec6212c66f8273082e21c410681fb1ac6394c311806d2cae209414a87008537188c438841509aa135c26c8f431dfe394c1d1827300da1332143c5e30b7a3e2a101c4c309f507de11b83b8826b3ca411e8f9d1096105c1e08f9f040607dc09a42039f3a3ca41e08f9f047a212c20b8457026b0ef41dc8a051236250449f89e51f263e6c20784d11f2e3bfc3dd81351d9a0dcc3ca8202826b3e74794823d077224fc7cd840f1f2e105c42583bd140a27942688eff0f760a1c4a08f93276228b44f9891b06be04d4abd82a307b601540e788531ac657841a382c105fe1df4101ccdf0b5a205a09ac1351ec63ca411e8f9d1096105c14d845704050a6e09a8f631e5208f47ce884b082e07dc101c3bd0772281449f89e51f36134477f837f19bd07de1e08f9f047a105c237845908da37ec7a18ecd080e3bfc26889e71572049448d8941127e3e4c7cd865927dd04d6794823d1f3a1be420b828d026a3bfc139829b13c2279c9d88ab9169e049448d81f707221d9a0fbc4570a4e0f7c6b18427040607dc6fd84d508c63d0a09acf290df20a3409a826706de0c1a09ac4d7047a3e7437c828d0ece1d8c021837d10fa0a1c09a849d24d621546b14135847a0f7c6b18427042204d498b8f93250a4dcc3048f8a860f135c794823d1f3a0c1c1ef8d63084e08440fb8f9308ae129c1dc89331f3d0f7e11e884b082e) (ReplayFast.packedGroup 6 0xa4091826f0682307c5f48c1d132e263c26781a30d9628e48fc8b0304ee2aa45458a15052e221427a83b5083522fe8f0852123c6222c8c08047117e23248d348cb9ad62c1456148c9aa122316ae988c1a32a13348db48bfa682267c4c98437113522968dd84cd2331227e86f88071af235ac87084cd21b9222e290849f2222222c88e91232242540c33590d2913b540c8f8866b21dd226ea8190e68d7f1afc35491f2911b1dbc1859474911744442cb911d0d76155c89191252c02540c09e910b0146434c015811d04de30744c986cb1492564c8934889823647f2436c6c729ee1114372890116cd21963b4950690c705c490948618d762932399c5592a9a57bc399485b89de481a42ac803154d214e30e91b109e646821f7c7110f1a57e41f783ff057e2f8a427c02b05fd21364f8949c907b017c3ef968a905727ac1c84825ab564372411c30308825b1a290c5870a42594a410c10d02c1207e2ec925b293d18563ba85951666185240dc557245d1fb60238ca88f77002c1a74789816e561cac547638b2a42cc92947338ab21cca3add3410656491a290c5850a41126624c83948bdf28e48c091112a4217ba290d5030a42127c8c191dd21d2201c01486bb0aae52f413791e7131e264c524859d0eb647ac3b485952a4a447a3adc253223d1cce35d826f0af61672393c305232d1c062ca96550c291b16aa4857b84a6263a290c5850a421da424f9183235247743f7950321d200a421b8295297a263cb3f91e714721f9c2ca8b030af647b2335c0292979148624f85850a41191e1db80d48a43460c8d4852123ba540c87482952cfd19163938ef28c8716548f3461d89de5cda30ac59520c64d1c2c145efaa4a16548c2457b8e3e5732290d1a90fbe47aa283c3050f3909ae2228b6684530c3ca7f871b0baa57e43cf88d1045107662b982bb00621c5c13496bd04d60c340ec449f893e540cb11449f893e4362280c3130af61e7a247c639091e11f227fc3132d3913f617894b689f33e84a8544eb8aae1a84af59520858f1da43f88906829f0c84a7d899d137a27ac0a7800b058d139e4e0814c89b70edc65744d78b0a49f226ad5f909a3200ca8344c59356035224fc587093d129e43e93f8893f45c42cb8055094e127c26880a3100e1da46b384c522ca08c402a9601212a44ac09e88e322d60edc1eb81211825134624f84c5094e459c0209173221e5424ae99161099a45921dfc16b077d1336178933c89930bc452a44c5894e457c02a859701460aa4b1144c1865e0d0225fc041263228e404992af160512ae316960e894f588c8b184a7093e459c2ac84371326292425f91730ed212ac3e987e7154e45d2255c7690b3a1304255917489831ae48b544bf872e443a25ed6c922dd12ae3f88aa6894f458c24f9167008201542cb80ab22be1c6c9c4912b027a45ac58d81212d92263c56e916f263227a48b99341221d127e2c2916c893b16543e4439d86460a54175839c892b060c331422984d2099c114886f1089124e0bf838e88f7439420fd6c923a10f56437841f07a911d625695ce88e721bc9e8446d8b7a14e401a85e288bb21aca0e445b94025b4458583470e7a4dacace445188a2116c7b686071ed1116e30f860d1ec911467b08f5f0c123d7221cc6570caa12f206dc7d92b4d035606d800301a9039649f80e4886f156499a44198b1a18e43f54417811e1634364858314fe494cac0441588820604209cbf705cd103ea3483f78b1a054a1f5c2fd08710f962f483de87c70b4c1a443df808e12ca1eec3ed27a90f6e15e876687a7080404343d1914e1354248844e879f4624178919c87731304a5a83b884c346f413091ac878321e443d8972877b0d2426e8ba287732274260845f086d0ec623d8ad8875306a496843a78afa587a151c3f505450e8e3b6875a87230bb49a4437f831e1b121bec311279d0dce36584c886cb0bec5b14077900a01da1b1c4751c790a6e496829a86bf18b491d434b8b1a5e0a1a3c5712e0101462c980508687136c9944307811e1d1a061c9db01850bfe178898085ab164ca0642b594960d0a151c3ed28010a7e15a938c853b5114a40429b8fa65c22148c1732abd0a1e3658e68850715f47f7427f8362451213ac5a70dcd09ce26b834684c7106413a425f89ce4df212dc7dd2dd109661f5935884ab0f943914253a63228e4a1b425184fe1cd2126c02917d1092e005824084070a545c741fb8c6e5e120f1c04d009217e20edc3ed28c5075e026947683a700c431a8be12e8614da0b6d151226e05b48e9417d9d8e3b143048eca82ab0234319954282a718b42ed85d50fd50526417953c826b011c0d48091019b55a49b2406d819a01b40ba8171227504ae09581351dc624947704135925624f4775412b9dca3ba44938ede8253321c630835b18ed049e0af802105cd0496a44855b284a290a081c3150ede1e6207cc565298d039e215873281cb104c44493e90405037e27487d306ca332a066c06d225605dc8b6406da2ca1fb48dc4057819211bca0f8a072762262451683dd024d00667ce8f630826033479480e5156a279400c80571d9a01b422b80e71f3e11dc22f8dfb1e86037c51a927f0a0e20ac73e823109a23bfc26e82d3089d039e210845708262e640fd8b411bf639f4118845d0bdd01b602b8ecd019a3ca400c84211f3a))) (q (ReplayFast.packedGroup 6 0x1ae498b93a523ee0ce4a0a44db8132155c29f857300620cc4a9d85370bd22e5c66a446ba9aa072a21bc099057600c42b98c6b011214dc11b812d19550fbe3fd835103a20aec018944508d50ee622492be86531c44403835103a2147ca5684d127da57e2192c6f9292902e62558a37031a02e40de85f8841b444c446911681ff14fc10680ff003a21848079179235e402c19490df0ab201048d38587235a5804192913109d6048458d91ab1322263c4c98bdd00ca28e452491a12cca16741db85ff0d7203548d881630c610ca6a81968c864b1c4480587d30fb646c43cb94ad07de1342142c45f0771047e22188b281ff190c142853f003a083439980ff0b0e047a0a8c6d911ba339c23c85f50c5e197208fc53f003a047c2f7811f0fbe155c023934106562934275899d133e1a5c35c833100ca26f450896d50c5a53a4b3795a511ee1794305868f0d1606740dd8579036a540c8fb913f22b20dcc01580b102a246f498595fc836b43b442a90f0823f1f7c2ab8041107a0e5c1ce86b92246444c89387110ede134207fc7330aae073c2c381a323ea010421b84db2c02263c2f485ed22824c6451c91f12d4a2f748df912505ee024c4f7811f01fe0c9419481b515522a1c4e64733a3c6161c399805509a91cce8738559072e4472321c285041a5c642ab858523d6161c8f4950321d20e5c88f45efa1a6540c89144d591364782142c20d231246042c291832222155c3ef90032002011c52684eb0b0e1ae48c2918723161c4426a9566841b0a1488a853f003a444488e8557041a449c3f386b90b3a29244c9843721a6540c2c0c5872245083688e8585223e444429f87f70db217bc890862d0b2a0a1c5d28a3706e6160494c95670cbe443418e8733222e083488981f1241917be2ab85e90d42136c86995030ae6448c3f28f8c89b710dca719664850b0a14321853f003a01540239503006215ccb5585370e2a1c1c2ea8587007e47848d6903b2906155c2f783310b2a5b8c94c84da8bdf47842ab853f0cce13ac2f486a108f21f9c7c186d923ed136e183831716e912fe2ca8047263228e404989ef063e06743e594b329190a1632182852016437c8d38587235a1da43f795ff212a580447188e922620c54b64808f0eee18548d542858a7e00742cb80a50c86011c2c385ef050a43b43b487ef0e224254b0084d111c623a426d90d4850b161c2cb80a5008e156414a843700521f0c4c7819d263228e40499665063e1794a4688830ed21fbc3889095097e1344468962f050a5db46654883a3c254848f745efa30e460486d87690fde58042ae85ef225a21de4c7948a8c87190c267c585099d21d631a949f2d55190e32195e489b743c487083d70fce136a321c64310c316148d446438ab2161c2c291e923061da43f78e4f131e477451c95252ce2190a42bc6552129206e01086448e474f2436681bb2cb60434abe868e876b0c841a043a5804e5b2a111c6bb043f206c9c3885a8407172406b411f804e02c421b829504060e5c4c8898f0f860e94111821f00ca276451c81af0356571c43a8723150a2a2c5348a15076a047c00280d710ae1bea413d34b033e5caa3ffc02b008e0bfa27cc02b2be90ece02384f884ab10c45e240ff872e00a472782952baa26444c787c3074a088c10f89d9263228e4002931f2cca2c0c1d9832910ee03fc12a473385f20bdc8de43c58676254497f83c48e4327ac0ce82cd0862124a0fdc59503f5179e2938853198914863ff930489eb0c4c5ea441b8b0a106c26790e88837007420d911f093e161c2ac80470e1240bc035859723d21da438d87ef09ea263c5238a592a9e44ecaff94ff212a0c4c2e485d90bc2477442286bb02460e8c450862b23da554c2ce86e70a4e404227ad3192a4a515c32144cfaa06593220dc587003a594c24f85972a06544c0518555055216148f5911f23ba46a40238860866347bca8190ea834747d4a8190ee803b127c29081a30662161c00e43bb88020fec0e19254803b1aec2cb801d0776106c267950322465a8c8f744cfa1d65a8c869441b80aa048c33580a323de1da4b008711027a13443728c1c87774444b519184803b155c35d806b0b2e18b42ca801d2532106c1dd903b2246466c8768221006215cc9fd96ab0a6e44fc38a85d50056533caba91588777540cb0080a321aa04741dd441b8b2a18b494c85570d76165c02a80410052048c05194551322263c4c99319149216743e983bb2246466c5f484bf269608840ce9159001a02b49b78161031255f21ddc9e92c0204f456e401d8b2a461c88887690fde27a4a8180f5003a005c008801f0776028ca2497028663127c29081a30b0e46048f0911d0662477c44d9601035215640148be9023644e2198d11d2ab2226c8a996010ab2559489c41a38b0e148424f806b1116011c45f86bb0aae5a8c0d191f5207640d481c918723de293426791ad21da00c42b993fb2d5614dc89f87070e2a17242ea811d293e226419891f70d96204446695e71206335c7c6837b1f261ea477d43318aae1aecac98a4714924c6451c8a1713de4c7cb6b966f2b8e18ac0d383310bce1c8444188268347068c20d84cf0d76011c2ab8a4d2a061c4444f44cf80521cca20dd5032c02436c8968277804e1cca0d1c5570d76165c81e91892082540c44e96010e22028c8779141027a) (q (ReplayFast.packedGroup 6 0x1da414087ef0eb21c2484a898f11a22c6c7fb884482a314fc33385e92d921a84275913f02a21f9c8a147d1893a00740d1803f0e47529c01b87090e2e14f48f090270baa1da439147558b0e12740d1801d007e0d9c3aa4759834614fc24f801d263228e498f89ef29f659bc18f819d0bca4deca4691988eab529c7f490ed0e6b1da414087090e471fbc42288d12129136e2c3849d003a529c0d1803f22460a0438487690fde42544688ff3108912762c3864309b615640d1801d0e1200fcb8c8585205e46a48f494ff04d2465ca7d8321133e0d04508913b2d4a59c45f7871f23ce243424e45ef921a03d226dc5870b0a43a4a8191e88347068c39081a309b617bc2c39123003a13063e78717176247842b99389233643b4260913e8bdf068cb2741d9ae8215cc00d81d92a75136e0d1964f0b0e0ed600e91ad22460cac3e7871723c215cc9c490ed068244fa114c44502b9068e00e877d007e08a482191250e2616148f581a3061e201cb4a82818baa53fa0d1c01d235e1c4c3be938904d2478c0d19141076a4672114c53f093e0a0400e87130efa00fc01b84db0562201c5f1822889b7007413487132712544c2f780550b2e02941a484db01fa46348d384c1226103f602085590fbe4cfc1958a4d133e327c34b96d51422200c3aa88f72cca03f4650860923c9136e2cb8055014a007413494ff0e261df401f8ff3222a447426d91132bf21b3419184d119321ae489345ef803a06d63be803f294e544ca7f95030baa17bc2aa889b1fd254cc0238bb9036a437c35c8a4c85030074389877d007e14fc01b951329fe540c13485550e46190c3ac830f16be0ac44038bb911222f8c3b6876b0e6a2fbc3af953f121e0a023acc0410b2e02941a488610fbe29341958585193e477440186b923d91c8ea8195e48e03004c8274269aa2600dc389822706121dbc134875929dd1bae8f989e923d912862e684a08d0f1dbc18596b08bff1ae47984437946e12ac0ce85e52e3e27ba194c63325310bfe5ee81830e4503fe3f895ec808b023c19d89510e025dea00ec0452cbe0ca402282ff086e01042ac853f003a03fc36694e9225a17fc8c487fb10aa263c317cb1b230117fe022853f003a0bfca74912d065210dc07f91810682161c19791872a1245da194c04522210bfe02291852cbe011421b91810b0e5b248c396012259085e058816b01b101163178437005201042ac853f003a03fc37585ff0fa2201c022871101de0b1c2ca87692bfe5564a9280f5212a0c444c7890d00ba539c08b853d25de00440cc96270d021a1c10b8387042903be2c291ea808b201c3be80410ab20d440e8862d0d9a2f7419494e92a121c4402288830d720bfc4f487690ec6004400f8af5212a14f432280ef11a257da17fc029237e45048ce948b04420bfc4c7897d22b602b49e4404597ba478c8db9139232a06fc4f49559076e525c0228b9b22a50ca636683288fa317fc375862f086e14fc00e87d12c9d21562ca97608fa301042ac862d0d9a53a43e8858723ea215489f4883808247e48a188558b2a1e5eaca948a8e43161c8fa45ff8dd618bc21b80290082156407f83510a7e00740e885ff100e1c84a8487112e32161481791972d7e133409091b9227652a42ec92ee8e4301042ac88c917ba53a430595090e420d04a45832f131e264c8cf825314925a4a390d133099a44ba2ffd64f0dd618bc21b80290082156429f801d01fe1b34a74858723c244fc090948b17d226444c78993033a019451c8253149259942ce85e50bfe182435c868f23ee204428f83730a3a0f5c8de83b701aa3cdc0b1894914151bae317843701fe14fc00e86eb0c8600a4020855929d21604a84911d224a442c8899559291608849ca8bde8dd7190c21b80410ab214fc00e80ff0b025804305911d224e1ae43ed968f221518be31786eb2aaa10dc2ac80ff0a7e00743cb964f0b0a47aca8495ff232e0ba411091dd2d925224350973f0a8644ec51d872122a91e5eb2795092e3252242c28a43232e2694ae046eb8c5e10dc01480410ab214fc00e80ff0dd6161c8f796012a1244f48ef91990242522c1108be9132200340ce80ad016259cc8ab46eb8dd618bc21b80410ab203fc1a8853f003a07443cb88072c02574ca8487e510aa542cb9f899d2272465405884f890ab454cb6491288fcb1c440c186330fca20f484a84950ed2410cafc483d8c66586c32a90c48fcb18cc0c187112c02585c33085d50bb62344b0d8021107a5b248a08ff70fc920f68f190270fcb191442246eb8c5e10dc02080ff0dd61f94ae9950911491f9602088c9291213ac2f486a1147e290c53689a50ce21ea498f46eb8dd61e5e31784370ab214fc00e858723c25b24b9f913f0e3a45623bbc7d70fb647da399c1b11c8518be31786438b0a447a317c58109b610da305c6d90651136e890911d2c025b248854437886e436ca81964a886f161c26a843721a6579407f90ed2a1243740238711100e14fc00e83512c02574c44f90d521c243bc1db8769036a425435c88e307ae136c19886cd173a27a226dc0470aae59c4b9f8a3b21ae4b4427c8183260d10de2c384372a06594a21bc0ff0a7e00742c384d50aae136c29f801d01fe17bc2b9950307de011c8fa919b086e4cf226dc0990576155c1a881d109b61b342b997412a0654ec66b804b2076) (ReplayFast.packedGroup 6 0x12da0a7c5772c361e6207ac7ef0ed2060c31980f51036586a07fc3b70496036207ac1830c661adc3cc404581fe554c07f89fb01fe1fd400e876901ea01148bf91d32a125384a8190952ab243948ea802923a252f4a4496c90d3217a48b48a3f226e150c53680b702fe0674338961b071e23dc2bb84070f99011600e80f52236011c3b4808d2c5247548da804522d255840d489a113aa05bc8ed814f02e2580489b416f81fe1fd43b48aa6829f1aac85c4045803a1da4046962923aa03fc1a881d10fea1e8c02295030fca4392093c6330a7214d4009865b2c35011631981832a6a06dc3fa876906760c144da950f024e192438787050456111c022887d0e7a100c28c839481eb00748a881a301fe053c0da801d0fea1da40b7859522365384a818711212a00d487291d10a7a156c2f082c7273203d20b7c01d236a47548c991d3223606c4219816f008e139a0d1c0ff036a00740d191b4837f4c5ca9d41b58fea0cec18283c512a24bfca0c81d5036a51ca0a7d601029d068e8bf913723261ffc88d414f8ed2053cb14801d236a068ca03819315be540c05141a38ed2053cb14862d0b2a2b0c00e91b501fe0d440e887f5037e1b349b481a322fe44dc8c9911b23b605ac1db843305e212fc5d58ba71442250c240414fac0203fc00e91b5003a540ca84814f244647ec35490f4829f0074023814e836b5e3c39e8394829f45fc89b884f232503fe0a7955901fd053e39a8713036a1cd400e91510436554438987ef0b0246943b491b508f608c48c9911b05da053a118c22706121e6c3d0421b81fe165400e91a50e6a1da420f95412326446ca7d8321133a27ac290847b05da0b2a07fc01d234a1cd43be91d5043645a411884930b021fbc389875522a2155c8da831317fe06141e3909909fe135427a961901fe561ca3c86df05160acc27b852917ca02aca274557a2d21a7c8d281750aad1d5600e87350e261d540da91b48eab007410d9169092616040b491d50d3e46942abc1352235124e11895510e690ece2938c508463007410d916923aa469439a841f226e446c0239561035226844ea871b0ed212742ab91db10c646d210dc01d23aa406c80f87350ed208c4a8190e5076616043f7870923a2522434c8a3b0a8629840ce909529fe086c5f788b5114e17248da84930c9605bc8a8447b886210cc5d191928767007439a91d52aa208c600e913708f6107c00e913720361cd43b4911b076608c48a843b3803a02c41d9816b0a411cd6a8187ef003a1da48d2917f21ca01048e8855b00be263c51c948923aa1654a92911a8e5b52242ad87219486266402f429f815a5832061c029018509fe0d4827e8463060c31982310ed21fbc52b87090e261e6414f85570d6f238c468942f2c35148629091b48a03011c2804673adf619ca157d0b1215e211214fc87d08020fec43c907b053e0aba2c0c01d23a5030e14a9547094a030c4cf441f803a474c2c09503083d030e061805a883f1fbc3b4801d226e439420f915101624c4c8ea859523a24d542ad9525134d107e00e90e5226e556420f41e989ee1adc0f446a9ad9248822c0c01d223514069ef950a818b03144be441f883e4752260c5e923a1106e36e8cd6876b0c8417596e6873302345a542b18f962cf41a24277811a56b2111c6b10246354a10fc2eb21b903fe8eb80ff23b5086e3b4831329dd06d618994f282a3529c1a881d10e360a0418782b1100e5964a7040fd8e361aa2073c2190436039c1cc40b9a9fe17842ec95330e361402035c133017100762c380fd00d6165c0a881cf043e088c051841b003a14fc15484c081fb01ac2cb8151039e088c0518581083600743909551204901ae2c3859702a2073c10f82230146160420d801d00d61f3c1da9603036a09a41a480fd234e09dc898422386ce0072035c581083605440e7806b003a1cb41114731a1aa522489e421f8b0e106c00e94a70b0205440e7806b1fe64494891871b29fe0a04aa895f90dfa442c88e9117043e2ee488a421f8d761f7c10f472da08647d48d7871b29fe1f9cafc84d123f11c8e013826e8447106c00e94a70b0205440e7806b208647d48d7871b0502554437e914123c6088c8df46a991d21cc22c0c5870b02106c00e94a7006e1aa40a881cf00d6165c81d872306ce1c5cb519603027a43b4051853d23de048c2ea8add2dc51bae64a8359198916062c086a9883619040a881cf003a165c3b4871b29ea12742ab80a710a6149c57689e90e5a1f4c3cc86eb0d52332432a94fe8dd746ac3f386ea8e5b007420d871b29ea05440e7849d0ed2155c29388530b2e029c3f78ccc8aaf0c4ca3a452191d24b9220dc53f02a2073c20d44eb823a44f226ac31301fd05462c38150834706fc28f93ed095628dc94f81bd112a0cf45f5872d0a4105462758047034614fc24f84d50eaa054439a855723de165431686cd29d259dc89f898f0ab32c6c8f04557803a1d540a8873523c2580cb64913e82a300740d181512aa60d9c87644d58ab2155c26a4755ac9e1cd60a881a32aa60072275c01d03460544aa9912289b744a40d8913c893b1fc443241518b0e165c26d875500aa029424e801d294e068c01f87d102a2403c39a91ac82a314fc00e9603007e156402381a3093e0544275913f23de522c2ca862d0d9a5652275c01d2c06156402394a70346)))) (q (q (ReplayFast.packedGroup 6 0x11448d85090e2254241a88c05212a1e842be86dd08a642542be8fe10e22540c43c93c72bf23ce42e5820b0a6a3ddc23895f2840f212c37492810df5038e24a891b008a0074284820701c60b5c10dc21b0c6d0b5e3538cf1070e0ef416b40e3840e011448d8509003a125415186a70efa00fc26b80e30c6d135e6788387088d0f3e1e791be892b0a8c353877d007e246c022801d040e18dc28484a90436038e3888305061e42542be80e308a706841c084d70415038e3b6857d10f24f1cafc85cb092a082c33192c508a6038a254c39909520ef6a81801d167e478c87791cd0aba15941de4637808a03ba284c8a928364252254c4f5070e10b21ccc18b070e33dc48f8cf48317062c76e8f6e840f007402282070dea1c443d0821b8caa0e62103c91b008a08ec151877d007e086ca708711095213d42168509040e37bcb0984d797c657e2254c01d0efa00fc43c95f90733172c8e6421b803a246ca8494e10e221db43d094e711de14642e5885d043604aa151c6a71236011418882a3073212a447c86e50c9112a61cc82a312360114188823b0d4e12a437286f2895300741cc82a31236011435386e32a06161496591090aca4b7c2ae8f8c87330a8c48d804506221a9c31b839911f21b743244399808a18dc07742a3aba6135c48d86e3008a0c4411d87db06221a9c00e91732a121c443d082a323d647340b9976922810a8e1cc84a9167e0a8a1ccc91b07320b5a26bc7db008a073c31b84d68deb246c36e44d7808a135c48d8045062208ec3828939125a1b7428986a712360b5c37a8fd48e0b246c35386dd0a26246c022831104760b5c0c58f6f0deb54241ccca1327360e62379c31111d2393448d865d083a20c422346b789e622ec99c44619ea2118479a4649923619247e784e928361ee4203884707291ab611d8ee284e722a448888ab0b0509661a883230d5a1ee47bb825906a20b0419182731e251ab678989171ded16062c093328d530bdc329c2952dd11946197884d09f919267e789171ed5191686a9133225e18fe01d84cc8c6f246c4748d67031e0c442898f89115254fc0d0458193e21ec22abc1b128ba5bec04b45539d5e5beca2e4525aa66545a290d4b7232d1466a7f94ef1146539a287c61b2e4113fe7078f4f08c63cc227ad07d05ae13d44a0892f1fbd13d616b907d1eee249c7b9449d86424a9a240c18102b90ef67c68f5f125a3e4a151c2a3127a24ac71640df99960ef406f849c877b33341ac8c9e84171974105866284f74dec1de8e6c846309ec973936881eb34046668471195d0116b9e877d008a120407a87090fde1da4118442d89ea10b467f89271a0513d667b8cf3124a33c2273c5772e71128635884a0897f18dc43a44178c5a105a0e9c62d03a5015e0ee8056878f20ec25f418b92720f1a05cc18b01710fbe2b983ee88bb21fc22e44958c661252072c35d01c9127e2ad849e89cb18d4ac2440b8782579a00fc01f0c7d015e205805689ab0d643f444bf90662e4a253c5650ca1127e01387bc8513012c144443b8a5a10ea0acc77d02b10ffe2bc84e48463554ca7f909504d2219c11885d511a221141a2c3ff068908c6022973d04610d161fd8345094d12761ad8c92856754fc50982b304cd124e7c78f5f12520062240c03f2141038e10480e285db46cc8d182ed232111ee10382130cc111968a9816b227110767e5841d1f990d868a891d3226e3e9488d412982520d846388353193d117e67f8d03123a3402223cfcf1f9a248c7b5442d927a24ac683436186c20d5c631441f802648b220ec91d1f9d0e3e1c7841d127e24b4683436386c646d220eccff1252340a1eec3dd29d9101e37a84071fa224fc7b74407927224dc4988f6c878f247c49b8f70871f3334667892519a5038e23280e308be11c46534363a3a605dc89b433d97fa056a16bd07d26c63f2c4948f6a854738444928e1485370a8c16b83631e42118479d41a19ef206849b0829b12623dea151c4e91e360b5a149c4bb097210749d1427b9162113a138c0a90dbe335c0eac6ad0d362c7a07ac0f5008a5cf48e14155a1e644da07ac04501ea5cf48be40f5aa06011407a90e301ea07543be803f2a0601143b487a30b2605547f390d726a21fbc3958b3d0f8e434c19e8a09011e005c2a98a890546437c05282b115f22b84575827104f61c940d58ae315160a4cb5c42a38b261da439587ef0f8e2cf419e80170aa62a2400f8a0902aa435c19682a3129643ac0d88b4486db13c4353865306d903d60ea877d007e0114014973d202e446419f80f523460a547278525131e264c8c893191492023c4f491c91d5e5acc8a7849f0306471431886a1071d0cfe2ae91c481eb011419691190fde405c014877d007e1da419f91c9212a1c44b009509238a44d40908be92d9606c424f80f5229d0cfe3f78045202e1df401f876913d2004400f90950e22238c468853d0c8a57da19ec7690fde418c2c196ad160a1272151c5930ed21fd483193510e560cfc3e482a30aa62434155833d0be2509c3af864511250e66216839883ab5cf40ea43c58d4247721d4c5e50ce10e66188850e871f5a248e7431393a2273c4de931928950c26379802d07310b2e08e862684671ac408e8232858f0c84125c1a92df108c60da91c2843754a48be41d5808a06d62c291c683471ac41d4416f888a) (q (ReplayFast.packedGroup 6 0xf26a7e84b6877b116426091c2870306e421e848086d3023c18b8b7e86c3032479243258c1a35f2169c4a703910a864cd948a853f048c352862684cf27ac11084f9053e0b32122c721291103a6122967504ce101c12280e9203645fc8ed901f21ca47442c491d326a6129c89b837f024246d418e83b7014a31e2133c24501d2062c0558407203645fc80f90e523a245a414a86a50246099c36f9353094e04f456e8c21181e1f6418b94a523b1099e60e8c6d2eae5b7a122c24501d2062c87291c323a25b24b1c913684a3176c23c83d71d4d0916074818b21ca470c020917f0e5a4742100c75d04a21d9a0fccb1d01a9075e72d8d6f035b16ec5ed40e986ce06b43ec80e92a0a4762074c407035a1f640188573031645fc8e191db23b247442f481d7223603742c4919323a603a49fd8be106fe14dc89b8715236a0c741eb8479076e3a9a0ebd1c3031645fc8e885e9035a1f64018857322d21a94053911b035203741ef89ef2326474c4ce89a127f626f44ea8a6d0a6e44dc456867708f2216c8a883c9236a110465b41ad86ce107401885730316101c0fc9505050a47448bf911b23b6476419581ad02660e040eb85772d5614dc15182670e2a07d410085e306c217040ad41ad865600c42b9958f051a0da40d689f913ee002400089d9141e091419287ae850b15cc102959d0b364daca0287392d5508163a896aa83f3101c20e81cf0ae6062c0fc8879203647448e1911b23b617a444a82051f0e3b6c18e831708ae145c7b382851ae233a48e191d12036083c0338201077a1b1c8e94285858218842088fbb12be254c7e18fc5050a131cb1f8f4b14560b4ca388f070656590a102c879006215cc08484790bf614ec1fc87512cf907e6203841d0ae6062c8e891c323b617a422c81091f0e3b6c7e0861f063a18647dd84570a2e3e8c10281f91ece04b47038e5f085a4fa41504459a3a200c422384790a6d114e0339562888f3e1c6b886251f8110761b380310ae60154203960527f62f8429b80a715f60a8c23c8ce9083a1d44b8a8089085e0e1220eccdb083a183467f442d9f82570c7974427825a0f54043441d99b6321c67f8561148a59744478887175a212467c8405195e11d4680440785f245fa1dec0310ae61a642f48fbb021211e40438d770a761d442874399a70217f21c0d36b0b350dbe018804d0ace537cacc900926010ace2b6931c85635b1475542af8c9e0dfc28b93ed094d099e36c837f2d0e0c7476f8ec904ce184c76842678db20dfc18e96871d923b7c31086071a6e4dac76d41158aca1cac2c9811501f109660a2845c847b5bd4975885a84371eeca9c418b831647ba0e4d3a10b05062e2c391d48283046c610405180a20ac2095c59301d24a62071c0cb12360114a8185090256062cb0080e311f2086c47491b50282072435192b324821f7427882591eee4a8ca0782691e720edc94341c99f9e35ec3ee90ff2566048491c41419236072427a84270a460fe40a0421b91f21c4484a8d650eda1dac2ed85d5055e1a8c7e787dd03a2425c38890952bf235920c5c91b079a04ac022891b0a12032c07188f91f9e1f748d240e38196038a095c0cb02561a8c8e8412b8256032c0c588e32ba646d4b009509008a246c28487112a061df410d830f07ae099c47c8fcf1f923cd41598fd309ea0e041b78e891e1a08f428696150dfd0ace59f8a131ee20fa422c8a811ea1099e48d910725a6490c9468121076e352c79a8f3103922494799421b8256032c0c595d3236a5804a84804512361424388877d01c623e47e486ad043613d41e8940f08c1062e1a881d10e2242543d08d650eda1dac2ed85d52bf20abc43c8be30d460e04203412b92360f3406580e311f2011448d85090e2204ac7e4818b06220c3c8da826707022d1c7448f35047a45fa133c91b09ea3dc442e93c711de3cd445384591ea1062e0658711008a246c284812b01c623e4a7086ad0eda062c3888fc912360acc9de826685671c447e4891b0efa086c27a84a304cf3cd411f917e84372cfca9f8f711e6a4bcc42c823f140a29f4381418b8e22246c5af85190566128c27a412b980a1e8418891b501c623e47e78fc91faa062c49888bb07023f4c9448e89278e08f479a40e3808a4762065c91b04ce038c3728045283604ac00e821b11f2340c1048213041e38a47bb8d810dea23a4b0088e30caa53fc2e58fb307ae032c79c846f247d086e00e826701c6011410d40e38d4e04ac67880e3106d0b5ebb496910b950a8e589843b0b35099e84a804512361424388812b01c61df401f82670dca088c36e88792bf253fca3f818f0205099e00e95030d4e246c0228cf1088e10747e7858511f202ac21490950afa11ec9658cd10b95040e08187a084470684109845e8257038c02287e70fb646ba071c6a71236038ca8186e50256028c678412b9236038c37280450a120a8c35382d70fb65424353822309520ef427a842d02560e3413383ce8447542448d822309ea10b41c38519079e04aa111c91b2a062cfc0e49173237e47ac87791e309e6088a16bc0451236142438887a10dca0e62133c71b29fe5544239826684171c643cc40e385460d44353877d007e246c02280e311f21f6ca8495030e2214247e7820b0dea580447186590caa38a441e94ff0b9614d49b683d72be63d5c2318f388417) (ReplayFast.packedGroup 6 0x1c449678766888f235c3d04231889e22bc118443f8bb252121bcc3050ede00dc38d937b29de0de4aae4439900e15942e58c2f2ed21c44188827d001e10dea399679295110561c187a087bf048c8f042d5898a27b2065c5972382032c8dd42ab802614e2037c06f0b26159433782d480df1fec2ca856501f21cac33785f30be201bc3e38b3d121a0aaca4f876085ab1fec2b2890905a90f4ea7f871b2a610926179933c84570c141244021adb60c2c3b7868708820b94010822b045a0d345b583fb07d2138c9f188e52a2a1e7a066c1750d3e0332132c2fb23ad09463ec875a821b18e47de40cd83520334bbe406b80d6010c08695030ae609441e98be10e2a1c1c3a483df102e1054132806b021a09441e99503008615cc5f087150e0e1d241ef8817234a1056a818365238615cc01885370baa2f84383871506ce540c021917f203e475c88d80dd290653dc4229193011e4a6422187b516cd0f7e28b88e106fe1b644ba887b29050f4ea81964f07a50ef63ba841482ab00748e3410d82aa0ef4086415582aa540c1ef410d82aa133ca81810c87bf4694132c58708e105560aa825180d60944ace813104ca1cdc58942658ace0134a0282650b350ef6035859b0baa159c5f0804d04a21cdcace9405026238d2128c74d1625055612891b500d6540c0aa88170ae60ef41e986d906ce2f84168831d0e2a1d241eb83de880f0edc2f48ea687bf474489b917f076e3a94756861f1d5105560aa8251aa060d920aad1b50ae6540c018806b00860ef41e9864106ce2f8429b82d1063a1c543a485d507ae055480f91d122fe4e041db8ea51d5a2dbc306962904a10f4ea819606877b540c8eb93fb2c090eb62c491ca829705ac0d880b128ba27140a5436b8f1a160a1b4c1830896599ca8e4365803a0d862c391ca857b0c84195919c840b46241959110836b0d9461340c98b225b3a055c01d036901aea8180ab235a02ac85b806b040a032415e859b0baa159c5f0886b0afe1f9ca8291f523c240ec891832b0d720d8436685910fd60f7a1b0d1e12a0a47d4151859b0ace246c14291ef11f20eb4ba88213041e19541928ab303410af6b2780c8840b0324055812a8193475c055c3670155030646a94f708ba21f4a0240ab8b0e46942c385730b12101c03587e300620d840558ec9063a406c80f91d30a6e0f4c764831d031e37dc018853717c20304035891b057a357445a80c914160dac79291d507aa56741de40ab8b1201ac3f1840706d200c480d901f23a6474429b80ab040a0f4e0968223831e00c429b85d517c21c1c363949f29ee083c108843f010508160c780310a6e17545f0886b23a2407c80d806b12360f4c026959d0afe2f4c10295cb0d8e53dc19282230d9a2aca1e9c18f006214dc2ea8be1203e406c035891b0e0e1b1ca7b86cd06d60ef48ea436b831e175443588792a7e334438383e70a2221143638439096e110c18b4325888e183c19240ab880e1f8c8da831d015613c445c8ee7167e3afa1b0c58902ab05548e940aba36a0c7445c8ee71dca195405542bd9aba3b247cc84b1095a0d846fb406baa060f4c035846106d642dc00e91cb207647dc02685910ace48742a681d30be6242c39782bd262e5672201c5110a0a100a1e9c06b08c253a4b27436b8b0e01aa086c475256901aea8191a508c2475c8ed86d306d601ac8ec810d2c0a0dcc316859102c6407c80d91b507a644dc0b5915103764f248ff8691002655f42b381530a6d0f4e316935e821b446c19587d92386011cb02810d22a20f4c1b991b487a70f4c0b59136821b1b4c0dd93c9021a257434743d3ac0a18b4369935e80d754141b5911b23ae10dc5d2806b02d90dae88d849523b20cac8eb87d906d616442c491d30c5a242c02680310ace48745f096fd2af21cf41e98dd0892b54141b5d1d72236470c02386d3092a47643ec832b26825b544ce89a311ee2a3c4fe836b236a145c4bb88e12c090dae3ec82fb06d613a44bb88b5160e1e2a24ad11b2c0a10de8e18287086e1554b80406b80d658120c0c1bb0302086223dc6d303764f240c18b77021a08644a7868e80d700b403544758b124ada230d50308c109ee13d959088e7527ca01446180a211848d640b5830e02d2238c01d256111be0b88a0288d715dc1bf446180a2161c8d2445f90fa1542208c5872c090fd60c4863307e900ce0198b1684ff164c39587750821024613f809088b3007488c43f5962e561c5c09098806718cc0468033030e561c235416782ce1a941898a96816b4f34ac380b503950fce1fa83f31fd5107676f8ec90c42181c3098d371db64dac76843df86923c22158c04b053903a62e185c502bd0146028841d01d204ae00e91ca80a314fc20e80e908b2014402a8031009a159cacc857f0b360d9ca8282a3050a109c053812b0fbe47d2095d1f70db20dfc18e82611dca0f7c76480ab8c3e3b7a028c459083a03a402880ab0aca4d4c8b890ed227e046cbb291e080a3116420e90b701d2159415887df23ee40ec8fa812b00de164c3958050856311649a99675083a43b48fb9187227e1b641578295237a0c7413082b088b3593c074442da2e243b44c59122883b161c074427d905209f2208c4e725310f7e7648ee51d56157c5228bac8283336c879855d027a050489c42d580de0b52158ce71076e0ac2074c0e923ad))) (q (ReplayFast.packedGroup 6 0x30d46148bed0aba0a5494844ff8b2e141c27f912300fa0d443b7830b0aca30bc38885cb002a1426446879f0bbe0b9447284dd08da3e9c1a644ff8b2e13fc283c045224513fe89184ff0c8601f4283855d2239141e3b79121224a445cb3a87110fbe4444268829505ee0db489344ff8c8600fc1a044479006111a273c76f0b22023c80697690b96425431a969089cb1a6c3599228898b0d442cb87d30fce014225ac32f2ab608849884473a1aa438486b843f2cd511c65d1937b15861374a8844678c66061c3c4446591ba202c238443fa1ae05ac86a43c79176345a03ec07d078e437a169c5650cde0b4a1e3c07d078e165c022968c822b29ec07c8565001e005c43f8537278604521e3c07d222a01f41e3801d08c90f1e21f83c70b2e01f4052858700fa46bc8d691ab22f200a4807801d234607442b293530e22172c8d391310aba1a840908cd717d25afc32b81b1231a0e648a5443f80fa10fc1e34465acea468a231c18f165910fe00e81d10b0e18b48d1900f235a164415743c780fa21821e2c31f078d01f603e83c5087d0f460c186cd0376596c50583d10431117e11082f3296e00acaa2443f803a438a21cc19f07950f7e0cf8a18878b01f41e28597008a57621e2c1d100fa16148748587078a43b49a985970146436486a813d21ce1aec08e8c1d079f172c40386550a090f169a990ed21de439c86a8fe92cea574c38885cb100e182c86d90e10bb657e43cc90f1076e0f5c32a87db0bfd0f060c183990e2a1b6406543998aca142c29a94030a72176c009974e81b302c401583b702d651944df89ab01b2186c068426785e6099a1c9c43f07310dfe0cf956b2b450d96091888882030edc6a3407d86ca01f201ec03d0bd604021b2c597008a0d94037c1d100dd0c3640388ca82a3264caa541418a26050203ec58500fa05420aac18f061a494428993eb2d6e50f203ec58502aa01f21a0c5910aca19bc15a415583a2161c0aa42b58aca16440a98b330a6e14d400984e5293d05562c88155223e3fcc891862d055f30bc2e580112b6508c60dd939c82ab0554b3a862d0076164411891f523c64624aa0855d0052467411082af22e6048caa68be9132206740cf89eb001a456c056816108fa10c40c483cf05990abe8c485912a824674014855d0c5a00eca7486cd17ba45048df812117d20674348957d273a213c8ad42318c5a00ec2c885970462028c9a9813d055e15748f091812a822312157c5650cde2bbc60b85832ece0f7a118c62d00761644a7486cd0462009c15a8341024215741bf832f17d21f6c0ce868d0be20aba15ad1e1056a46021bfc0270d9a18b401d85910aba0d04090948b065e2fa44c9819d14921a342ce85f10d720abe157919b0c16467a118c23122590ad65ee954111810abe316859124a653943f5815311b247da118d13f17ba55043224155a3d259d421c95090a0d01f62c2807d02a3161c22c8155003a472c0a8917d2ba600748e6803b23661334a84919080fb16140e8858700f9053e36c8811055d050618182b48197129c330865f119a1754239407d8282032c03e814e81fb21fc22f407d8b2e1f4c03e80fd024f1ddc8fa40fd8b2e1f4c03e88e10a2a0f048f0912323de1574b3a9353094e461c89f837f00520484b65917080fb0c4407e8d671c9623a434981270af21db41e28b6900fa063c0c880a30dca0c4428a94170462174425a414f8872593a065c1410196053a093c7a117221e7472683c50cb9032e3e980cb237a448c8fa91ef23c2139c3bb855d0aca59d49a99187227e00a41db81212d9645c428f86d90a3a0f5c79140cb8fa61594a849769185e172c38896750a0a00542ed85d50caa196c46888dd024e0f5c065936d098a0e4c233852487270e4c232855d1e7a118c79144c5931a19bcb4a43c58a1257e20a7c14f2c9d0e4e61d83871bb1053ea8496750a0d05060a08393029e593c28685110b6a13121c9c14f2c9e1444273871d098908c6b8593a327360e4a0a7d5d3087105061188141237a448c8fa919b00761334b3a9186828308c41e2814f0b2e050427f8807185e172c388860b0a0a00542ed85d508ce234429244ff900e5da42e596750c16032c2ed83d70a0a4db432d865509fd141638885cb0aca4254b9a866f2bf1053e1e2814f0b2e05060518565100e050466d855d22d5119e81986a7208d0f1628285072632544c5238555078a1672118c23108ce5424288d15923d2448c8f7803b1d5e267c4c9850fa6a6156489f45098a5a19ba27ac5dd2765119e181950923d2448c2da92f5227e0c7c1a091e0846308c427a8466895b02c40b583b71351119ea849159224647bc7579319148e16742ae91e0846312b41188b1f0c661424233850da54245c2284c6bf22de1a9c8ba4231aa1245c48de91e9224647bc9a9803b227e046c0b8844c83731774b5d414f900e30bc38896750026141c0c1936f2c16053c0dc82308a0f46e488f91eb230618fc8cb4505a23e47ac9a19196895b12b427ad50909cf478435091ee878b0f1490c44adaa1212b426244d78c5e44b2262d1e10aba167452489930983448cb42913e895b1c748f44399959a1c342f0839917dd12a6377802289472e542fb863b02b51256197949c88eb1624876447388e62112238c76f0a0d11862c88b32829f15e40a743df87be45c2227c5650b96) (q (ReplayFast.packedGroup 6 0x24a106c03f0132032400e820785464732064c01d019106fea9583d70bb63b0a08bc7150ae6527c08b81be840b46f489f81192335049e058845e819300fca8180c906c200fc2cd8b130876165c03580a6822f0ce41dc40c986c200fc2cd8b1308760264064962281fb2c4c2cd85d50ace013407e949f119a56640188367084e1c1c2ed851508160a144bd83350cae0f22064c0c90fae00fc15d959d022e03d42cd95990062159c0268367084e2c4c2ea80fd0116527c37c85c9024e448c8c391e1227e1aec01581d522b205bc8de8171076e046406a919b13560ad44e9957123dd046608c84fc82df233428a818902dd032607a8587007e0aecace81170b3656640188567009a0d9c2138b130baa03f4045949f0e0e1724891918723c244fc01581d522b203248cd82b523de06a410291bd03f305c423783b703f10816060830302b1032606482e905e246f4060815883ab24ec58e83de81930cbc1e58aa303521c7c06491ee82b3062422284ba823327fc2644103aa0600fa07cc8f704d503d6267803e81cb118422e40dfa21a0cbc8a4403f8b0e00fa055c0f92de60452052c3510efa056418b834918ee0af4102912500fb0e74889405985f2194a02bc1450bc61dec1d7403f803a00fc02b90e2807f00fc00e8057239500fe2cb8045003a015c8e6807d0fbe016400e8057007e0d4438880a50502529ca8982690aaa405c37e953305da13448e291b3239e464435c968909e20c8cb7b40a5814a007419f40a5803a11641cb917c80b302ac02bc05900ae43b202cd67500ae165c02290ef007e015c06f859700fa0d4405280450fbe434c19580e50692016464f8c770f260c543ca84571946165c03e8351014a01141a48c9b10a21f7c01f805701be190461785650b96142c007801501fa176cb4188451132231c5628a290dfe1bec37483ab21b9039603e87df21a60cac072807d2c0230bc2b28711001e223407e90e721b6435487590e101ea1a8411e80ef21b103d623990ea81df060c1cc40e5acea165c022862d0b2203947f682ae81cb01f4a7280590b2e01141a883490c5a164405287df21a60cac5738c9f06d631da06fc0572bc9016610f90da80af015c077807d007e0d442cb80a501be59d41a88747062e04541a4805918ee4844191922a81bf015cb27405986a20d2463b832b06424a9202bd6750b2e01f41a880a500ae03bc1a88597008a0d2401f8565185e1c442e5800f002a142c2ed80fd2d062114a9988d1074614143cf87d305d20c5422b80e5057a00ec64a96e70aba0a5402c80de81cb0d442cb8045069203942ae8c95041a0c8c89240e5a44e48241ce920e81bf326c60886ff025a0a2c5348c8f106a328202bd67501ca165c03e8351014a03bc02283490aca5da402b86df03aa09c409e8c990aba30740cc832b0646483a02bc5cb2ed2051413e8c2f001e1c442b280e50b2e01f41a880a501de01141a4803f01be5db41ea891901ea04642ae823f00ae200c3a087570dba0f346778ced19e632b4206820680af0f5465780570eba4b3c2a8405780fa33e442c83510e5e1d1415f83ed084a10ac0818ccd071e30841aa8057190e31042588314847f327c40186dd079a326208cc3510b2e01141a48c9519b60af4401911f09ca106a07ac5650b2e01143f387df01ea15748f140f586a232541ab835d18fe331418a851723f1037e1a88597008a0d2406f88030dba0f346368c99052a081206fc3510ece04a406f842919a2145c18a40e581de0394b3a85910b2e01f41a880a5008a0d242b28c2f2ed21c442e5800f027a153c2a6872f0be211b496782d710de0db411f83530aba0d9415f8741080a109464f8cf9184233fc6808caf199a03d40cc887104c60e8426184cb064e2ae408c8a1486cb318c606819906560d94902435398d61d0466d423f8b961594388846d10de5da49678597051a0a5422788030dce08fc22b8353182e33746558cd70c462b621b6c13d00fa0d443e987df0ece066415f8c11084a0d7460a40e5acea165c03e8351014a03bc01f81cf0b220d442cb80450692159461797690e22172c337800f0a9e153439785f30be211b496782d710de03940818741047e115c201836d18d6318c6398c7518d21574265436d852a1bac1a9c55d0b0a4a3a11fc351062a0d4c6358c6518e631bc63a8c610aba08fc1d8435386a20c5414a83530aba46021a9cc9506a631fa081c1cf193e336c67f81031a02157422b840309963332072c71106a2165c02283490fa6040c22b84030b32325466c8cdd01ca33120ccc199024604849184199a48a046c93b40ef80fa0d442cb84ff00760294077836d033247bc26294bb2612024c2168eaf23ea067418f83bd22b113164cf89930b0a143c8f4419981de06621b6c03f033213141b691f5022a594a1b6c3512cea09843299186833300fc1a0964e81df0d442cb80450ede159461787110b960054077830b0a1103be01f8565185e003c07e87112806172cbb482690ede165c022808f033203bc25384d10a16176c2c1884511a25cd43cf87d305d2135c8df91f12312478c8fc82950aba0db226bc03b267e5ba44cf82951326135a077c597008a03bc3ef858523721aa48c14199985e005400785cb2ed21594134876f011e53942c884612aae160c2a6854f09ce28cc5fc81990d0a4b3c40187410f2a) (ReplayFast.packedGroup 6 0xa545218999093d0416bb18285059609941408121004e1b5c2b7972f25861d0c2db83e1101e20140be818f27fa5284a578479020a09c40db9724820b35cc0a381b1020e0414360417d85960a0418e8263077e09c40c181b716ee53c4a5785fb06d21d1c0be42cba3560e5c8c24285aec6434c87390eb21be1b5c2b7972f0b6e438c40788052ce243c48768a4111f22a845e142198dae4ff412f834304310a068d38397230109c68a58397228d099689883972259098e8d0839722f5098636b866480130024132425980120d8a0b6c00902d9095e00491b4848f00248ec423f8012475a11ec00923a108d600490e4846300248b4422d80124542115c0092325085e00491da83ff002488241af80124a2a0d5c0092569060600491d282d7002496b4155801247520a5c00925b504ce0049242824f002489b40ef8012441a071c00924c10346004925e8197002494440c9801245fa05fc0092349014e004901e8033002488d400d8012446c8e8800d29d24754004871d22a214049a991c2801b002488d811721ca00ec80d91d1203e44dc090802700a600645f4805d033a263c98c8093063e0cbc8c98bb1001a4754b6481b123864544253882301910036004917f0d9a18b401d91370242009c02e898f2632024c197919306660c7c51c899117d2067480d901f20321e8c15a95092386475c12995c72cca59dc2f285ed0af21a3c00684e106e646d41db82fd017d0036004823105ce454410e80b1001902fe1a8891b0a3e204428e83d71d563c7c1c18f191ced0066004811721ca474489b8121004e014c88d8019017e470cb3a800922fe475489b80270242407c06495d30a26053c8eb91db0d461f5406591510282464c19782f3092a27c4a6440cb801200eca2e855714d60c7c1978993232601841819410819300242b2917f23aa44dc80d901f0f4646d41db80c90d2e0f3c36c91d723b623e445c87d50ca2464c0a5915101de54ac794941b1e4d032600491d50192201c30580e323b5032600491b50aca47543d191d70192476c47c86a311723e4ca0d8f90819300248bf91b523ae0bf489b83b70aca406c80f851f102214741eb8d471d4a0c6c1e080cb22a207bc39940bf80124754b6490e48033002408b90e523a244dc090802700a600648e196750012164431690e5226e446c01d901b203e45fc15782b523ae464c1e8812722a1014e004911b007646941c5805c8033002408b911b00a61f3c00490e5001245fc29f86cd0c5a44dc01d91d10f4604cc8ed80c90a26063c928846304321984a578b9704be114400c892f0925014e004853f0d9a045c8729137004e4744090911b00a60aa401b87171762475c29e919307a217240aa832f22a246d421982f503fe034a029c009022e14fc366862d226e446c872803b2036407c3d1917f0266476c06495d30a26063c928818108c6475c10c93eb0cc252bc77791510baa14bc12f8053017e02c4a7b93570046117c11691928193002429f91d1236a0324a84919305fe213c8a840c9801246d48ed86cd0c5a009c09091d70faa0bf445c80d1165a19842e485db11da032445389af134e26b41188a95132a45443c5849f01625262068c00905fa0edc01381630306454405884ad01a226bc4d38a9512fa08d43c54133801245fc1a8853f0d9a199c89b802723a2048401d9019203a246c28f8373102211ec28e91b507ae45441db816b095a02c41468297051e03441cd89a7063e4c6451c8aab2b8e06bc0d589b11e3229dc3618f1c822f045c2ba97230dae2cec04d947b0e8608ac10b818d005a04cc9bc93fd16ca532c5a380ea84571e8c88e911922421a548934217813615d436b85b7102651ec59d97230f46085c8e291cf2392468c47c86a306563bec3dc8f92842f026c2ba86d70b6e2014409804328f62cecb918347161600c440c84790e9a1d240428089009604b410b90272272469c8c0822305a20c7493791b6842f1e8c10b822b04460fec8079033069a0cac2f48ef884570c740be83eb04c1085e3d19185219a462c2f486a32a6d045e004911b27f602660048099226d032600483b7042e03248a84099801201ac04c82bb2036407c01881d90ae65d04b55917f2a765c5429b804b0df204b42ea8223022e46d408c9192843f00ec15094ba842b4e84bbb420d8d4656da103d50108b5075686a90d701624384238843f21ba10cc4e18390837b20b412c417f84be1a2a0a6c16302fe45540d8814d155610c4219831f0456465a06dd1872222036c86d4159aa0245b20a4c62d0d921634929808f1666103c0a98583074e063c9da81490bf20fe40de883f2ddd04ae00491c2820706745f940f585d62e22073c51f2be24fb407340c983061b349e481bb015a2c8c10a40c1a36605c489a403fad0e095a004c03f0b0e165c0048045025500fe0049505007d00762e682ca801300742cb803f001201ac06480a7040d0026081803f06ce03d401f803101920024106801d0ae614dc2ea85c92d561c1c9fd808b224a45cc8e6904323c6081c8c49141009a0304a4f811d0056109c0ea915b031205642228387096d002601f8367041a032401f80f5006215ccb5593fb0a6e1be42e4803f207a0154892917323ea41048c491e3237e450435d82fd023a05c41db802b01aa26bc4d389ab13ba4c644e98247000a5b5c903800909aa))))) (q (q (q (ReplayFast.packedGroup 6 0x540c1a38b0b002a457c8b885d50bb61be4383916305f2520c19587d9002e4c7cad58f3f2daa26748b084e911ee2a3c04793a10f16160c45a89230b4616944bb9174802f00e48b591670ab64364a8191710f4608c42aa90f3002a458c3ec910f06562c2c7ff8ffd068e1754a4f881922be0be4a3d916f08f217a400b85b30b6e3c1c76d86d50caa1ee41f18b66802f00e42aa823128f645bc8b591670ab64364a8191710f4643cc00a91630fb2443c1958b0b1ffe3ff41a385d5293e20648af8031008e203c089874d22ea0224b8b808511f21a8c2ab80170b0245141c2916108965474a1c85bb14e90406a3d96d511f245ba069c09d10262de201cd10f1ffa45ac7ff82310ade43cc40c912b22be00e48b888052a061c4486c813d0a6a087c09085db2bf2458c6b3916507ae040201cc2310ade43cc895916b0072162c5a191750faa016486c813d043e04846ae881322c501662b78b0b08b65b4436487372e0d00e6118856f21e644ac8b591670072436410f916310265d6c25e4039a2ce08c440c915f0ade43cc8b587a3068e00548b18ffd1ffe08c40db95ab22de0fdc8b040158ade0aec04e881314620224025804928a60a72006c00d0aaa1e8c00a86d700b200e4402962b2eb616dcb4c85790b16026c87988190e22425429a84d1266e196ca0d847905d2034c87391e5234e460414a825a81a7041404c832b022e156c2f48fbf21e1016600a86d70aaa3fc488e805921a6156c88c858b2e5e20642d7809f22221f4cb169115073a17542ed81412225016688e80150dae1554b918b3b0136449c88c947b22421a8c2f4834708f2339a01cc00d002a00e400a86d70aaa206402c80d30b165cbc9ee85af013e010cb1685d50bb6035c0a0c08f05a5035e3d18349062e1d1c06b80d986560cbc8c640d79d32188430f8d2b05163a7202cd0e723c2460402c96990846469a02cc7d3102601648d340d39032155487987a300fa04b4069809f01ae036404c810506561f6417c81470282156c02396e521e1051e36b880f168611ac18e841c820b099486f40d98dae5c1c1a580430291035e096807d0e8e03642ad882481a704b403e86d70aaa1e8ca3d87430b6e204c407809901ae063c32f821908f2041417c80d302830e2487140d38dae15543a1855b0bd2034a06bc12d063a035a096d0ed0ab6472a06bc09900fa00fc06b80d9a1c60e248d140d78f46156c2f490f111f21a8c7718ab31db10266875855b239101f686d855b22f900e62aa86d7013616dc409804328f62cecb9187a325360d1c5858031103211e43a680850112012c09c812d0072409c89c91a723be47848c0822306560be418e91b701b20edc14c8e9080730d1c40c855501361b5c2db8b0b0e9a02240968031010a00e4089947b167611e42ea929b1026010c3e983e10e865c8c3d1807d0132063c1118219202e411ca48903281331be40188555063a026406b903b040a020ca4f844905c9035e3d1803f01ae0cac06c819d03de025c33086f71339036629987b91c71035e8d885310d463b6204cd13d235647bc8dd82f9076e3aa43038ea680fb461c8c2918b200645f435182230bd20c7401f8ed8802b014c00c823d02f201f411a855b0256129cb3a80c9013230bc15785cb0e2200542ea85db2d062114468850517e21f4c40382e90ca602fa04cc55b025659d4064823f0132108c05f40998ab604ac11f809902aa155487981270242009c01d805301ae095c0a782170faa23e435196d50aa60cbc11681410455035e2aa90f3024e59d4064814701b208b406b817d899a08aa06bd67501920bf42aa90f3024e0edc0bc805307320f0437c82170faa22e447c86a30f162a4454989ab13b6296c1a789450016186406b4147831e060c12b80d904590266b3a80c9007605e402982b5049208aa03ec55500d64fc404c400d801a2cc403e41178f46472480b90150c62473c3ee88f90d465d42083c17f0d19041629891ab1f7e46c2069c6d70f4643c410c8fbe80fb1b5c08b87a3020a041c88e910b21a601f489096c92232162c2b48b4304c2449a03ec09f222a1b5c06991190ad25c1c3e98ff31fe2206415a807d2221034e2c6862d0242009c36b87a30082522c4c8898f00ca28e4b3285e50d1a59b434581f1221a51a450585c904be034c1b99116820f027c0be86d7028e098c3d182810b1615a45a185af0fa6041c0138121043e2fa48d591b1090623e435181d485030994a5d821f133e44d4508873084cb468c89896c92355051e04f814704c7206414041478b1a18b404f86d7028e2f74b158ac30ad20bfc13194bb043e2674899912f105644a20a3c09f028e0e5c10f88192259051e36b81470ad25c1c021858d0c5a494c01d91312916263c98c8093065e0ad48c641478b1a18b4131821f226a051c89f42638076468c89893f510ed05f636b87a321ce437c0be90eb036e438c2c58569168643c4130c8f90d462f1c0eac2731f2506de9ef934082fb437c36b862d0b1a05f45ee962b158615a486e82ff03aa438c3f690da82fb163431690df06561b5c876814721c615a440c90ed21be3fa47f287a321b60be415a8349062e3a520a3c7d90656011c9a096d5133e23dc5088eb10d15041608b826110320412083d13d228623e401d96ff22610416b979763050a041488e91152216446489091112912) (q (ReplayFast.packedGroup 6 0x2c2c38a88f70baa1c1c42293a1290653dc08f403981fa15d402a834716161c542ea86f90e0e03e45a1814f00721f743ec91f6807315d45a1832b0072472c81d903723ee520c27b8f3f0e8e0c1c0e4403996860cac17c803901ae47248f984f71e7d035e3d1862d0d925c1c92980430fd60d2418b80d71d29053e1a3832b200645f480091872316011c3ec84f72daa3cfc86681530e8d03e62ea8b310656163423c80f9029e1f743ec91f7239644fc19886d50bd204740d486a51ade3c1472d8bbb19cd053e2c685790aee05648e583310bd21a940a78ce90b42339a0acc2f9007247240ac80dd233100e619581a92efa5be44ce89a3134213a427b8a8f154229b43c58bc3116a23dc56d8039239d056619591c9206240cc0238251108a5b548dd88d5088623dc45940f98656400c8be9001230e44b48c2804704a221143ec86a50bd2480c8bd88d52daa03e48a340fd80b2469c8d68575039e2cc41a39131023a03f43e987d52eb646c48d5853108f21b540d486a503ad03f65858715201e402c3839483068e1754a4f86f9166244c48bc80f1234e46b42ba87a301fa2d0c2c1965523621de445786bd144e0d248c68747062e46841978e990cae0a4a07ecb0b0e2a403c805870729060d1c2ea949f166244c48d387a30af216348d5853108f206a435292032296053c07e8349231a1d1c18b832f1d2d053e2d285a31f7503f62258b0b0aea053c3a680fd0b6e397c45986d51ca1053eb8a971705ca50e418e414d87ee0d1a05ac6330169050605d929b028105263648840828f57448c241418176027400b81cf0f4615d4069881305760224a588139853a10bc42f411985fa5d6207ec571068e19542db40bb802e006411e80bb017e03f408c82352976267c4c996752c0604ac391812682330d9c07ec0bf047a006406480fd046a00eca5d812300520a54a8c40fda7f6032400c80bf0656073c0538179047a014c3d18127023a03f4115834905d631dc60887ed07960c5c18a812b0352067c2b68155045a555c90f94530f1a1e4409f83e907b503f606481270056047400c80bf039e029c047832b02f2014ca81857300620a8cb55823f0a6e04ac38a87070fb217242ea8251008e520cb6a825d293e4e8412b88f7045a235413585828177005c00c823d01fa08d405d9603024e009cb3a8bb1025608acae0899b04dd02ee11e82350246006406480290176039cb1b8be88177006411a81cf0192046411580a3027a02ea08cc03b065e024c4ce89eb2ebe13f411f95d304ad02ee09380c9047a048c00c817900a604640958139056a0c0c11e801900a6073c0aa81a90d4a302c60e81c50dca238405d4139824e05e4029825702e2567c15a8154823300a4091855b04de2fa4ab28991131e06741168a2304a65424b768c21047e095c40882fd02e20edc244821681fb0d9c00b801927f603f2073c19d033e039a07ed50301f904060b883b705aa13f207ec23f024e03240bc80530f4615cc01896ab0a6e1be438a87070baa520c422810101fa08ac17981190796095c0ce819f045a062411440fd809a00c415d958f02f25aac38385730a6e17540298715108a520c2e4823d06824e840aa92f10352154439b811704ae53dc181844301fa22cc3dc82e2822f04740fc410182f25aac38380310ae614dc2ea80530e2a21142e486f90192049c015823d023a04ac12e95ab045a08ac080825729ee0c0c05d410185fa05c41db80d5135e269c4ee9319069e4c7c10e83c481cf2c5c11640bb88820624b769663287212ec25c84d9066e02ec9bf4017801a060488f916d002e040454c90e901ce46a408b976923d1045e09c8180820306042b4858b23ba1e8c89d80e723520cac08091e9100a2e142d7809b0da21b6c10790e923ce47b409088f90fba350c3dc8d80820306040a082070301039e0c0809f119d005e00691dd22da447c0c091c7002e040407391a92a0643a42ad83970261039e0c08805238e477404f811316f60aa487491e72306522451d8a43137a27ac4d280e7039a47b2073c18116f6479c04f902b0db62df42bc837d2372053427e872701cd04068e391dd22da06048f48117235204040a0d0e90273108c098c819230504068f4916d03025c8c08091ec822f47a48e391dd0302027c409811321d2156c2b78035264a4fcc29b91ed23ce11e43ea959a822715d49f84017801a471c8ee916d223e060489d801721d2156c10f91a9013e044c8f48b7b0552479c8c185e9291228ec52189eb1332127c08b856f0e2214d423c8f84822f060437c823928fa1482089c18123ba44ec8e3855b043e46a4409809f024215bc99293f323da479c3ea85e91aba04247c34017aa0600348b681812e4647b48e3911f23d21f5400b91a923d247740c08101820205648f3410186561f542f488f90d462a74a4e401783025c8c8f685750136471c8ee953b10260aec098813903665a642fd91e7042217a447c839b273e3f12006c00d002d021636494690a92210201cc80f2869005e11880390aaa005c2c58b4322ea443c04291630fba0cac08990d9014200ec080411380b208c2042c2310aaa162c5a191751ffa45ac3d1881301a65d6c2d790d922de1a5c2a988f9228a43cc1e7808d225604f48b88273024208ba00bc0390aaa3ff48b58fff221e08c43d191670ab6011c86c90f31032) (ReplayFast.packedGroup 6 0x1ecc47d81d708ae13ec5178a2d1362271c01e80af016605ea0ebc16300da077c05b80352a3a0f620e5d11f23ce06a45ab418389d20604409818327ca1eba0d9c58b0a9e5ca4007969a830706041748303237201b423b80350f161be4156417f8302204c81591dd205e073c3d191c70ade05fc2ad90e9013a0aec5188347161600542d985b727ee5c5c02580490bc211e438381370dc2146c14e85c70736254c4af84dd16cd05fe8f391dd02df57448e3410da3d205bc874803b024605fc8e3810d0492465a086d1e903020d2c8f687d51026230c01d810d1346267c4d08aa113aa060c0d98993051a090a0d9c1810b1a2ccc2b488130b5e1a5c815902f03660c7c3d7871f0a961d842f8949e8367073c1ca84e903d607b40ce819f02c6455423e942b016e01b20c1d1ed23d20e1c18191b911e213cc45c8f74821b47a48f687d50076073cad19309012645540ce831f0c72555c41191b911e2043417e88b905b63b9a0bfc16f21d200a4091803b0302204c0e787a30ab609bcad58be9131e465c0ce819f263228e412991550126151431c831f0f560d2c2b788231f361384086416f8302163405dc813013a1a2201cc0bb103200e2019c08d0c6600ccb1a90bc82171b549dc4061835205fa01cc0bb002e00e408581cf00c202840a9c8050ade5abc2db8711023e1954b9a410b839e0184050810b223a4444869812302a605bc88c41538cd65d8c890410b8216439c8d3918108464782085c1cf0216048c0a9816f9186010c2c58b312c5a04f42ea85db15ba0b4c18b8747181d054e08581532ec62cc40828281084604b20a9d763028d042e87690df21b60be43ec832b0216162c2b493cb28f643c487584f70495042e876832b0fb20be48718f3f0ade2cc427b947b02a6203c878406180c2042c88e90d3030605bc88c41838ab61efc89085e9291228fc51e829f0b92047e2b785b88217018440681cf0216439c8119027230200ec0c1858b0ad20c34bad962b168646548ef869723ca0cbc110898b0352154cad8899d22a60ba417889eb2886047c8db4183a1ce46048e2818323be262c4ce89eb2a12574c8ca84fd236d060e406858d0d925504bad91950aaa57049fa899d131e27aca7584fd22722fec8db410b80c2042c0b7c58b0ad205bcb15417f833e455a0b7c08b079d047e72588e903120b3c21882928217203408587bf028e00a408f80990ab62cc4ae980c12b3d047e09181cf0f465b2caa68be92392263c0ce819f263228e41299157263e5704b528b1723321eac09e8465060a08ec6c0410ba1b615bc59895090e22574c86a90dd0a6a438408e85c9020101860e787a30216447488890d32246048c08f91210d4a01842c588130ad22d0c89387d511f205bc9a9813c80c344848698029223a1e8c88c855b0bd20104a448a3f1486204c51e89990c520184440828d0ade2cc414e813d07fa17ec6ab410b839e1e8c08f810b0b16204c2b485af16861a5c0bf90e723c2477c8f285530faa23e48a9808d288609cc09e9139023636020bfc11f0216162c4098569168605fc09185af0d2e19bc0e787a31662022c253813d030600a40d9898b0352567cb65899d1342058c4f589d514da07ac0ea81cb23ee154c47c893922b219dc046860104e635b432a8d848397058c0e7975f0faa450c8cf816502e245748e0804f2dda598c19c81ca83ab348c0e481c5172a0444add41b3824615a42c585af0d2e2d0c3d191ef23e61f5458a93c104e636040d98d23033e455c0e48b9502b619640c48d7f117246ea0e4c5690b1615342a58325001e1ce415641b3839e06742dd9309134227540f381eb02c624a4a148d7c83071e8c8c39185231643340d487d51b023944691417f8f4643b487590f10faa23e49a981cf027a435408e816f962a09cc6c04159902a2c22085c11f02b2478487391df1316267c508899313462a844ce81a92302204cb3d81cf0ade2cc409e9139023653ac121828d02de479435587d511f211346918d8102c6042a0b7c9bd23be44e445691530c6647148c095ab232a06a440986d5168616dc2bc817f036611340b78541030505be8e287a30a8e1e940b78d1f1a4a53f4925416fa38a151c38f8765112a565c0b741b382c605c433088e1236d060e4de88ad22a6276403286690f660c7c3c087872b06086c8db416f8f46151c38f87a70f4a1d843b28d3f1aea4e8c281895506e253f4b10816f053646da0bfcd77029e15043d64159823e051c409967b039e15bc598808b027a054c091802900ba04b404c855b1316567c80b9135133a03040b289eb229e5d7c8c896ed2cc650e42dd8339066e489202ec05d1aba5b2c4c782532391054e0e7813d21da438c87590d50bd206a4352811d029e1f5487886d51a42565c6b7414f9ae2565c691414780fa051c8be41418ad25d6a08fc81301fb15bcbad40d789c2208201cc0bb002e0504a8180590072445489187d922223fcc88e8ff1039e1e8c88c8b31068e2c2c88585d50df20474a4f80d7224211e435285e92406443407e912711f2289c88b8189088a1b1c8ff8e510b762f6c6ba40fd901e1b547dd40d79fe63fc4364834b029a449c35e80d681f3054c1a340d7a22a444489182f90f46444c1a4831706463a6201cd50301fa0cac02c80392046409c8c091e1238a1f6402380dd04a25b548ca91b7068e))) (q (ReplayFast.packedGroup 6 0x2d9c26e839a8203040440c810106ce08d2080c01703de0864045809721b2436c7f490d50d62173408e817308ea203430b811f0e2215bca84800f21ba04048708311295251cc3d085bd116a153432590e32b52570210cc09d012e1e8c151801483df005c0f78234839f104411f41af8b1206ba04bc1cf012d02162c6808484275da42274021ad4e008200ec6b1003906ce2b181b280a30d4402841b586a206d20bdc17b2bb9084631d969683b31fcc02241bb8bb6173a0dbc08f0c2905b6b2a88ea812f003440c809681af06ec31c80d6812f003401b8053012e01ac05f8235297626744f5820f047e544c61782690aaa04ac11581b7043e055409387c5017208b41c88256812f05e402980371762076411582350076083c11f830f2a2630bc403855502560f4c09382a12b81020e2d8880f0dc1004e01a82ad103e5a6a006c083002e004c04b800d0ade05b486c820f22e220143888617023e003c01a813d22560484108858b170a14ac2a680e50dc211b42278383088d08468b7916708f217a42ad8d56841f162400b42059026230c2c5856f055a14d4990800f006a0b7c2a692cf06ee4ab2009c09706961634041800d002e457c0b690d90076044c07287112a12185c4029161002600d41978221027a05f489580930afa04844ce899f00ca27ac4c9847f2c9253241678243228a45941748237086208e43d08d4d095e057a0facf99179659544758ea10e2a14d20b6d503022716248b841059012121a041c113012e00341028082819f20249f04083802e05b42b78083020a033c30b811f100a003c01a81f50b16153c2a6872f29f2113c0fcc3ed057d07d600b80cf023e185c01a8145100a1e8cb3d81f908f21a640fa8911041e03441cb81210ab644d2107d0e321e217a43ee952e83eb047c30b803504fa20b42e48013100a1c44195856f0f461b6c60193e12e6a263445a88d711be5a4499f8843133a2984325816314664c9c19e83e303ea3bec782860f1a81033e107858b1806033c1088475297603441cb84231342183c8fb8a6d28b10846875842323dd083eb3d81f904224cfca26820e8423438c21191ca841f522423a41f981320e5c8754105802e020c2b787a3041e185c08f8805001e004401a81050b162e14295854d180609cc10985bd259e46c416b81a0810715bc04d820716160d1ca81972310d61c1c06781ed03f20eb43ee832b2a0600c402382110bd223e42ab867114de29742c48947206e40ec8ac91bd01062ff41c0421180aa1624198416d802e45e48c2869902da436ca5d899f13422844536948922fa162c2b182110c2e58ac00786db0a9a43341d442118ac645e406d871f036505b6a81816c840b025c08980170b1a1b442b785af00861f4c39f9501040a11d410880d1072e108c1ce8121025a40ec8cd8139227d0846368858d0e7e083e0f68016840b1634368873f02d907b62c491ac82fb204c08f94e103da4252089c09702fa044c0e5c0350c2d044e00b809f0226072a0fcc58923ed05f6006809702fa203404f856f0e22047c99296af2e6a51cc0f6c1450622539a0bec097002e05f404f81cb902615bc46193f3264a162487691cb23de07348fb40d7acda035c348417d8f46081c2b8834700624c94a9d8b5110260aec14582b082db16248c34097812e08c209cc565006a14dc29c84612e8d025e0648097027201ac05f823508460e5c11f855b006a30bc0954139802e032404b813903e205e40299646827304e412b81ef046a00eca84817c812f08c400680c9024e025c03580bf039608d204bc0c9002e07bc11a81f1024e07b4a84822b04420cbc18888070b9a05e4029871129c25844a5496190f42085c41788b50d5e025c325816302da0a0c05e843102b6067425a40978076299452f8a63130a4c644d582cf012e11fc218819d090208b20f6c1270242173412b81ed135e261427e9509045507c609c801683df1624a81823e83db096432382568273162411f40d3902600b45a882bb0aea034c04e804b027202220ebd4690bae105a0e5c12101a1060e36b9698801b1904006417f857615d440980d3013a02242db81390dae52c20bdc58f00890346014803b052a546a059c1232aca2efc309837e807b06a406840398d4a1f0200bc0390302206401c911f23ba005c8c1803d235202cc0bd91e72efa267c4c981812a06185c874802500760a54091805a82f706040e7810d8b1a0396a81856f01425aba059d18323ba06048f4842321d202cc8f381a92efa2684536845b15b6471a059d18323d2108c87482a70fb20cac815818106960d1c58591ed0e0e13dc5b88f3f13ee471caf18a0101ca465a01ec0392306477488f8017007a02cc8f381a903022034815902f039e540ca8486170e22047c2b790e9232e003c01280350246567c1e5812500da0ba421b91c6816706042c6880d2056477481781cf2a06542430b8711023e0d2c39f856f21d2465c0078025006a1724b57803b02460cbc89d80930202267c8dc8993295209bc2de94a3238d02be2b88b72807b00e48c191dd223e005c8f4810d0072060400b911f02fe15a42c591dd23ce1a940d4881306a240ac814902f205a073c22d85af21d21b8401d81231316567c48d899d1346267c4d08a8f13d62a844c989d514da5d7c12181eb232e0a34147829703661c7c39481830396) (q (ReplayFast.packedGroup 6 0x2014a81856f01ca047c38880a10b165cd40a985b7105a1b844af8200801b036c0318347161621ac00b86410bc616f4500800d01060d2c10791cb227e47dc9a0811d02e655a46a2400d802e036c041806308b61624358800d0662472c2f480b880c7032c00b40598062280402c806281b700340f7404ba9620d341fc83e9027d012602581cb009102e60d486732ef9012e024800d2a0608d2024c1f10172005c40c80cb068e176458586b1001a006c04b85890092012c3a380db22b2461c21c919a81b7061492d95df2076527a025cb0b068e176400690372076527c025845b066203661f291ca81a302dc0c284412bbe0a9420083fb05c101262c4832b0f460b4418e91bd09de03341e180d100920d2474985270696116c966404996161c1c1a385d90bc215c4ad0804924ba499c833813881a30cac79f87dd06620d2c8fb40cb801a11d201ec19f007902e604181cb028502962c6933a8107005c00d81ec801b02e400680a5010602e406594bb133e264c068954c8197029405c80cb01a3009430b40cb8106048c00b8bcf0036452c05280b900765534b65898f23564c642c6863901262b0c06c40a58172206402a801b012e0284041812301721e8c052832b0ade305c64a95e12eae0d32052c01b0106048c00b8bcf04e2015404b80a1017200ec8bc91ad00520924b65918d235618e42b7834b182e179cb30813c8107155404195130ab6048c05c80550036025c05080a501a22e1403e40a5970a468a041c0b91032048c05c801b012e051406580d10aaa01543d180a101b6461c800900300fa1c7c3ec858b0106153c052854b0272003c03140cb8036156c2aa80b90246025c805803b00aa45e400b80a1235a403c8d182490b16230c041918d0b622ccc407962d02723a840f9813d184902e604b82310196048c02a801b012e02a43d181f101be00dc38d94ff002e02fc029827b0656087c1a48127182202e4070825702ea30b206fc12301be050e00d80be8197048c0a180cb028b190400b41438aaa006ca8980bf01bf034406440cb8aaa1f3c09180df01a206bc06540df803607b40d540838b16020c46140d3817a105a024c049259a429c20c4049811e162c3378bfd0429005615d809d06a20744024945f00290226069817e80c7158cb4d81bd0a71006e03188190036018c0e5801b00c6203400b864101120514091803b2a12078c01480df225e0cbc049899f13265534121826f0aaa0a3489a82130b160b0c30b40df812e022402a813d0036018c4068017028a048c35880570c8200ecb698173028606740fb80df039222d430240df86220dc40cd8d0d1a2a0cbc06f87a92332596cabe8d1883ef05cc2e68055027a20343208123183230240cd8311039222d45c887a10a5a2b520f1c01702461ac402b803b228e44b48bb80272da605cc19791850286024c31c819d133a01944f58291015a002c932816083931ac4091803b0b9a05cc99c864b09d2297c53193191326024ca35824280c7051400b86b10c82006c0458089024600ec02a80970146014c0e4830f06f2544ca7f822b0aaa17241978093133e264c50b94eb00c618ac3138127051a17941e9956d10e6202c13a41c980a6051400b86b101160224091801b0076025c06481e3039208ac1978093133a27ac27e964704ad078e02a80a30c8204f40938c1d02e61b9c604961103350726a84801a828b025c02ec231001b2064006401b8036083c40c823e8037005c044800d02461ac400d805703e2083c81d903722b200d42b7808d016e14e429b87072c66207c5f791bd02ea567c0a191ef033a1634aed816080af05a41bf401b8112015401d800d0246015c0f8805d0aaa025c09e80170d621904045820f227e17340b980b32da645648f7834b23ee078c0a2801b23360cbc049899d134229844ea864b127251ba00dc34b0c72162c40985af118619bc181804b088229fc1028715293e23ac2f880bd0a9615349f1873900361a0c16f837b034105161a5858b102615542d788c3039235a433e882d028a117475092cf03420e3495641e38c82066c47883c72379017600b85890259015e044800d0246005c358809700aa04f40f181370076015c89f84c10b9a05ccb698991132a47bc5308a3d0696192c250893123ed015e04b808900aa04f400b800d0d62048c0f1881300ba15a46ac81370c8204045e7803b0f461f5402b86e122ba462c8a1863900520924aa48be9233e263c0ce93192986208a02bc6b1024615a46ac8b0d0b1604dc320834b03661ca40fb821900ae14dc6aa80250b9a5b2c89e42198e2a236c6ad877f1ac107de28a8d5108ae0b041818d310f0a1e0c6b08d5b129a257c39e8d631abe34a4263840903ee28ac6a3943f092e10d46a7405d801a048c00b86b1012e015409e813700ba08643ea91cb0af6130202ec56f0696017210cc03b239e1b148a1405d801a048c01d8055028e00a402e41e380aa04f400b86410076028c0938c1d182e55243738565131e20440958253184104de09b8d5d1aee16a461041378fa64f042d385ab183904060cd806d1a22344c2d48c088113040400b81ef0c82025c3d180350116185c02484748097163459940498ade00d429b85d9055a1c1c38a8813013a02ec15d8b5116f24fdc2db858d01125c5ca22804b0092078c2e386e1026e0a74482851b1742) (ReplayFast.packedGroup 6 0x206403384a8806f010c0a083f28057013c00183510142390411f804f027a00ac2ca862d023a000c1a880a915ba58a494c807504560bbc0558c0f07760c5c2e9803707e502ae56e835105de0c846078c1106320c5c3db96c1068a174a03ac075022900ae00183510152047411f80ab0fee1b940158c1c815701443f18c20809f02ac04280ab0b1e013c0018351068e15c4a82847900e607148e580cb0f9e193494c83170e8e02fc8f740ab847e013e0568085009d0176364862d276e5bba027c0ab0aaa02b49eb811d00060d44a8283470ff2032c3e786970c9a5c9c18b874700e60714027806100ba38ec0b287e322b902fe0d485e91c6d013e02791c880e7032c1a3808d00e6036a056c0ab000615541a880a7017e18b42ca803106de14dc94c8287025608ac10b82ef015902fe1a880a70aaa0474018836f0a6e11e40958155035217a462a81ad183502ae055858f023a000c1a8857501965cec3e783470c9a4a643a3831716ea34c422980da815b0c840ab40abaa0a000c1a880a7015618b42ca857306ce4a643a3935c81570554ae8812a814713bc45e93388123162489d40858d92032a031c7f91185013e8c891cb015a0bbc27b87e3058d001e2b58a01009e2e54ade84a28007001c00180a1001a46bc72080be8007000c00380bf001a46bc078900b01b5001e0038003001a091c0318b31001a091c06890ef0122450409e802701090246123855510265d6a042c00d048e034487781230d921634aa6898f27ea47342b18d5902b21af48fc407d8d9202340c38b17217a0294b5d808503821114a2383a680c7003412391f100c643ccb9685552ba24732031c00d23e206a435282472282047403190ef027a567c4c580272d92058c0b289a12d9647348ad89d50aaa162c046863303d6056440991f904e6075449f892d1b0634942dd942880c70224123402b8d4a1af40a54007800601f49fd807d08aa5414093811d000600c402981d10256018c2aa8be10a6e1c1c2e485db0baa0d9ca4f9381019200ac12e822d011a53140dd81550352001c08b816310da095a031c12b00c657440aa40638256000c09381d100c6209c11640638062014c046806280fb000c03e963700fa000c048823501ce048c11a9603049a0322048c003166201f6001811900fa43b411f913f206e2004048811502590246013823f2d9653ac8f7898f2eb64fd42b191ca80fb000c051807d03a208d42ad8115025501f605185550006163c40093d70b5e5d6c34b807d0156018408c813d2cf60264048956f1342275453681eb018a453c0b2913480fb000c051855510025d6c09e80ab0b1e023431985830ee24a642aa88010b5e1a5cbad93d7023259ec04c808b035255bcab0881902c626744d0807d13d6275453681eb018a405c8c880c103760bcc1108af7059a53dc21880e90421031604c855b0bd243c433b892d029d028e08c813d000603140e88235024e014c05180272aca53ac56e96cb045a26444c7815514721654ae293c30456306408a8add046a00ec0298127025659bc2e986030192308c27c8279018e304a062c119027a000c40080c501fa158cbad81c500c2347207ec00301fa040208cc11d02464352080d0e3229e559489a40fd900203f42b7897f0d2e57448759157227a048c0b2837e818b2004062810100de438c060959f01fa4722080c58f0c664a64400853f01fa20642b7831b028e0464ae884eb1a61031640080c500de438c080913502460e948e440c590020404023853f03125b042c7808d0c66160c3b89299103215bc0a395d121d640cc89e9199024605440dd94eb044234446aa80c5131d0406b6080b8815b54148e74003800602b48d440e18ff2037c15687150e0e06dc1a240ad83da000e00180ad0302003422a91ea815b000c0068589047e11548fa405daad627ba001c05d23d2017411f805d001a47d4001806f0259000e8768123001a47d4358800322b202b407091ef034601bc8e540e1811a40ec81b80e0815b1ac4876812300064564046800d23ea04f489f84c1026e05cc2e68001132226548f78a6113aa28f40fd80a50c964c8ca37801d033a24e42f283ff0ffa47da02ec4110b120434874805d23ce262c4cf8a11291202b202ec05d0b1243a4086902f1002163c045806f01be471c2ad815280bb1624874810d227601748f396c9015b01bc8e3405d8b12043409890e9027a44ec0138123007620042b78e4100de25fc8e386970ab609bc5f481012aca26444c7819d22aa4c64ae28639263e465c18f82f309f234c4056838300b9037e01a856f01bd054e3b985ee82a300a4013912c8007067c0b489bb03ce000c0a889d2828759ec87185e90965043600680578b1247aa009c6b1001a47c487781a92b3e048c02b817302ea150c8ad9141237e004c8e64089813a5cec04440e18ade00d40fd80df855a5d1c29b40db88aa0d1c2c787f901960c0432697270689034604e94dc819715d44bf40b9811a062436494690ec64f0a04bc199023a43ea041c5e10ff21c1c40f80d10689004e2c585690cde004a031d3c317cd01760ad8161091e1262006c097001a0172024c04919321b3c42940499932324c3678526803715d45a1400d80920032000c5cd02e60474b698001000d003600d809701b60034086800d01b6006c04b87a300c5001e08e800680c7)))) (q (q (ReplayFast.packedGroup 6 0x17600680518b1247d201cc17323d5001e00f800900060d44003803900a2071402e800d012247d48f891f90d4a1f8c03090f280bb007c051800680a306442c6862d06be05241dd85d711c2017402880a10ad251ea02ec62d0d921634083805d2a3e511a028c62d0d9216340a488e1020e5b442b5872900a1028e47086d509e901f68f886a51c8e1b542d691f90fc6392201cc0070322007c0018351217a2c5c08580390922508c0a485ba8073001c92d93a9003e042c85e808d03220024001835100721b24052814900fa1dec16e849b0de21bb4b68826d01421d1c6158c8503c231f201cc00900060d4400393a9069206443199587003e042c58b800d07ea11a45c085bb0e8e0c5c08894290072028c27b81dd254e0c846d640a39d761844760403986a20d246978d2b09ee1272003c009001a450400680090072047400384e9003e000c1a880a30b1a18b405683bb015500e6003801f0012000c1a8800d0c66062408581db107253b40538039023a4502053c10b031218ccb60808d0b1a1b24052814928d2494c08388e7092216f4a23867f02be158c37682aa8073076c0c486330c82115c48b84d32dda05749b7843d091a12442458529084a107c3a38d391a3634ec69e8849034e0892003c009001a001c0539141000613dc00f800906a200e405680a1003e1634004800d0037006c8fc40ada8f61554006915b2aca5374877403980120034041811d22b600e48f840a7801200348a08007003e00240018351001a0474051858d0c5a0eec05380ab814202a60068083023a456c81f819f03ca273c98c8095029a0af2053cc1528f615d409e40a3810602440f289cf22b64af48f84091833e06a4934408382ca456a003c01f0012000c0069141000e13dc08591f8800f0624b60801f0012000c1a8800d023a410c04180a1000e1b243634007803e002400691f10d4a06a40f589cf263227bc8e6858b000d020e0c496c106a2305490f804b027e324c15e96ed2872034c2dd407b82ea1ac408e85cd014501a60068246803f00341238009810601a4004801f00060d4403d80a1112e1874293803d15da57143c7809080f7029c1a8929b161615c49c7861d0a4e02ac0fd973b00f6065c0ef8deb01525c9c3ba80cb0b1e16b433c867b1bda1f1c30687391be101ee2b8938f068e00d41a895c5036a0c6403d80e11d820f9c66840a78b1e0d44b968563271e19bc30e8527015654140fd80a11186010c1c980a6815702341628197165100f61a8803c81530d440da932e80f701ec75b860d0c32189475d8eb9172e34ba03dc07b0b5234bc3118ebc814f0b4418e8351014e028444b861d25c5029e1a896d1009a15ac9c7861d0a4e029c0cb81df1b65029eae283088123065c0ef8c32810700240018351073e002400f929b010647bc2c491e68107000c00f800900d254141a3847925360d44041831d05a202448de80d909de029c964409180060d44034808305a20c7400f80092a0a0d1c23c929b012213bc0538589238d029e05f85e928763aea048d1b907ca46ca041c819001101d60cf8166805700ec01540698012000c1a88069073d01ce0a190ea80d3007c004857100e6000c03495050b1245648e5819f02d20f9418991ef03d24e3c8fb40738012000c1a8839f0012007c94d91e90012000c00f80692a0a15c494d9155205e40ac8e3819f26962684536924f23ce4e3c8f684f70fc60adc8cb84bf2e4d01a61a38b0b06a20614aef808280c301a40308c5680d316a42d58e6480c3169c62c4051829217c4bad804329ed002600481ce80570a5425282428013007c00183510c82014405490f327120184015862d00d2165494c960300120c5c3a382170e961d4c3a78ae5191204a46438375124a3232034d353003d00ae0018351015200aa030c0350bba061c05b85b52416580c07980ed168101469fd801e807b0c640da8c7c801312ac51b811106a2029c3658287146e49ec0e18257103a138c26f800909de48f4998402b80561a940c5402b838a00f4001800d18ae1b9448d8051123600f40e28c5712d2258c4b7895718b631746288c5f109213bc27693aa803f007c89f801f012200ac030800306a202141cf40618056007c001835100c20e7c585834710d6178c2df85bd2e4e280489a8819225e1fb489640618056000c1a8839f0056007ca828073038a0d1c2ea85f5226a44f426d8ff50bd22d3406d404f8b1e0ca2015c127003f0184027801f00560474001835123d20e7c0b98b0b068e15c443581d3271e178cb9385bd140201a46a291f680d3273c98c91cb29f6466a030c23f009f013c00f802b00060d441cf8b0b068e15c443581d3271e178cb9385bd140216240308163034a4c9c8cb8255238d018608e919705de0c848f696a125d62dc2027c02b0821007e015801f23d200048f7401f8056000c00f813d023a0d440508e410dbe307435286b102d5007e015811d00061044585834710d6178c2df85c1003e013c0d28195038a0184685404fae4e2c2c01885710b1e04741a8808d0b060a2402787f92e7620643a383170dde34ac69b824f06b601a4693404fa86603dc0b0401f800600ac2088347161621ac2f185bf2e4e1704018858f06a252c402781a5032a5cec40c8067003e1d1c18b8b210045013ea588347161621ac2f185bf2e4e1704018808d2e76) (q (ReplayFast.packedGroup 6 0x156c43b4025804a0022018c55b2ced0096208802506a201bc095855b0076165400094e90c5a1b343cb8126804b00041f78234801300248f78033006200ec0048001004a2064720809f00aa04b48e59187048a46b2019c009047d00c601880090002390404d90ec8063002400081ff07de01aa012c72b036500262c480250b1e002400087f90ade20646018e4112fe2db48c191ed01361a5c0fe8209205646a48f3902f05f21f8c874803b052a0ed4b739197063e1dd4b93827f0f9a22ac8e38bcd0a86037cb64841309b500be04d80fa804b1044004800100d608d40bc8155022a04ac2ad8501005d00262c480010012027c720400980020d440e881550302009410b86a3001208d408a812b0ab65c6c017c22d0e3a5b24093402582aa00041a881d10db2002411a81150256156c0128501024e06e4116402580a6000409080272d922fa409581b10b2608b40469617003f548c3b881ba80130fbc000400381365cea000c00d000245cc00f80090006008e0e58024803f000c000811322d9006ea8280a100c500260018001008a49c48b84003801a00048b98003000243641188ffd0ff215bc5988819022a5d6c895815122ce45bc090812480070004018950306ce15cca82853704621154065864d2e4e45c48af916722c603748b040018012000c00d80008013000c02281cb000300bc0b180230002000c0068195032623a4004813d012e00cc01c858d0c5a007c9da83bb0a5e14b401e80a115ba160c01b95f8807b203472540398002008c0178009001a025c09e8003032a064c0e280911816574c0504033801a04cc07180b301dd00be0118001001a00e4019802e8073020c8a04033801a008c0048097027a00cc00180010f7e07140488d0a8067008c034402f801a456c8a0823323d5001e2df80068047000c0118025808a163c0ec87690ade57fc720871101ca1cfc84a8383255a257c0be40238006004e022858f03b21da408f88570e7d000600080030026006e0e580688027008c00986390002002400d80030b1a2b0c0068097027a47ac8779141233a1ac401c85cd004e00948e6855b04de04dc4c8898f132a2984b3b89d50c961b3ca37893923f100962c6800d1032158c8c48bb5005647e48d7880d15aa5c1c30b811f001e15342f8867d04264b3c16b838d0341008e00980030f7e006a00fd47b2eb62034050401b801a000412340138002002400d8069001a40fc00991ea80370004004863300d2000c0069043207e43bc8f8898b133e2844a4491cd0b160aba004d5030005001eb48820b0bc5000600195590ed20114046858f0b0618f431d8633000e00240ba950300021ac40ec906321d640c413b8799116a006c04c91c92a4a263c52f826f0c960094a60401b83b201143b487990ac65aa400d96908003000c022959f000201cc86a85630035001e004845700061da4022808d0b1e160c319863b0c7a5564a8191e70006011435281a9000e007c00d89cf00da5d74acf90f8803f076498c8a0d012a19d418f88f702f5002600480030396011200dc769008a163c0ec906326365dac04580a0800f15542b18006801300241a88003008a163c07240098012000c3b48045011a163c2c186332ab2006c00f91bb00da567c00090f6803f000c3b48045011a163c2c1863b03b2418c0e882772952039200dc00900061da4022808d0b1e160c3199559003646ec036959f2205006e0018769008a02342c785830c6618ec0ec906303a209dca5491a88013000c0e88769008a163c0ec906304ee2c2a003c16f23cd000e001800900c1000e001835100360284003801f0012003487791bf024613bc01191f10b1a1b2401786bd279647e2017ccc928b63072011c1230d4a06a44c5956903d5006e0048061003e4a6c011801b000e007c00480030d9218b42c69253001a46fc8a084ef0151008e00d80070012000c006915b237e01d48f8401b800e007c0048003001a00bc00d802323ea47ac8df86b1117a0bec0ba8033007a192a019c17509de29945338a2513ae121408196c2804747d48f591bf00f6450200dc003000e0034004801f004600bc2c686390d92494c81f801b030e075c233401b8b1a450408e80330d7a006a019d1f5237e0bec81f86c906a234cc0a68318805f002400680510046001c00f8009005e00b405b8187162e11a405a80eb0b76043ca968bc9006602042cf8086805f0024006802f0d4a47c2017c007003e0024001800d207e45048df91f102e204d402c91cc804700bc011403d8b920d1a017c00900b9008e003801f00120034011812f23d618cc0c390bd08d2561caef81d715020522011c009001a47ac0018351000e0f74004804b011a007c319802f00e2019c03c86b5007a163436492530046163400691f5237e13bc17d8e9301f20af2011c6c90c661634929808d014a1ad418c831d05b20e140118421017a1c043f5886b2e9900f600f800306a2001c1ee8009035a00348fa91bf23e213bc0d4807c805f007c04680070012000c006804929ba1a941a883dd23764ba427782fb18fa00f418e82b3044e00bc0848385198e10bc3048cce8093000c1a8800707ba0024025801f01461b24024947b199201fc1ac8c6c8147001c00f8009000600340d680a3035247c2051c35118ae1b5430e83b280a301448f540078012001c030c00d23d6) (ReplayFast.packedGroup 6 0x2dfc0b68ee6801f00340058009041e0092006c01b0032002c016803d001e00e4006802705e600941968022801f00b4009800b0f46005c320800f002a00da007c641005a010c005858d000a00ec00c80290ab615bc409834b0b665c1c019800f131e28e4b52871f008a009445b87d503e90116409856f0e22047c03b875d0572334201ec02d0086006c005858d0026001401d856f0176204c01b975b0ab6048c0018589004a072c188813d1a61001e00380448037002c00d8003002e1b24b9880388037002c009801b0b9217340008035038d00b6005809f0059006e01e80450026006c004800a8037006c022402dae8a002a00dc00b0b1a02bc5bd80370086048c358817500361adc019401b8696002a007c00b013a09bc01b40058022001400781150071003e0a280058016158c016858b0006001440988cf0b1200946178711023e003c2a685bd00350016005800500162e14022400581420014022c589004900b6016800b00220162016c00b0ad6162cb67872b007200b40268b5100620044015861717c2116c09c8025062e1cdc013834902750006000910a80870004887403f8002443201ec001222d00ee00091188073000489240378002434a019c001224d00c60009114805700047f940278002444a012c00122450086000912080330004888401380024472008c0011fe1002e00080188007447c000c0110006002c000801723c5004600091e10016000400b91dd0026478a005c0010016009c3208011000f5cc400380228023000401380110042477c004c8050b1a15bc00480e4804300040159181004a00448d3832b006200cc0139503000a072c873967b22723e94061915300424652018c0110002469c0188033004a009c00091b723ca15bc0008027006e439ca5d899d13b20194a89918105ee0a54014811f0396172489c817701fd00de04d8571019d00c6012800111f21a74018832b0fba00f48db4031802200c2019c025002200ec01b8027000200e48f2803303520094008800116a629cc4d2977d234d00e64048038807b251ca668ad6807700048d3916b019a46da01cc76f06162d5201bc011004a000401591a722d6465407a9180804b00048f140118022009c320800123c6390404f802280230004a8190e7004e009401b86410ade072c01c801122d500e61978093133e264c4ce89eb00ca009c00081cb1032047c89c8151230217240b9811b296e016c11b80d4806f00dc0009194806f009c388947c806700048b54025800200ec023802521cd00be720974b2e61006e10982d70829004604f932515aa15e40be400d8b1e1dd4047833b10021f34340973080070004001800d011e1dd4b1482c8800700bc00d8027001a013c001802b000246048ef915321ce3abc0d88029052a26743e189bd0aaa43cc89c97330021006e0068003004e006c018c001234d006e027858f000241bc40087e123be45ac8a990e7269a4c244ce89bd115a44e49c4873b21e5000e0068775011e000cb14802e8007003400080272a0a000c8ef91c522d6011cab0899d137a0b24027929b002244e2006c027003600ac000919523020bcc00691a72e9226144d180032e1e439a006c00106a21624006401b803600be00082c8803700040159181004e465401791a701ba006c8e2402f800200ac8c0919505e6009c8b5877d08aa20048738b31227204f408d802f236e0c6c1db8d2d2a560f5c4348d34805f000422a90e7100200bc8a981652aca02c42aa83f12eb6477a017c00108aa439c01d88012046062405c91df1316099c4ce402b9032009e000823c804b2e1c8e24011a3be45ac4569152801b469c83791dc801716248f040098da25c1a002c617001e20642b78805023e540c2c5852b0a9e15345b686d129f21cbc0fc82128003001400881cb00220024006800110324622000c00d00120044000802f013e46bc01291410b9a002c09080270076001414a802b00b646744c8806508fe456c01091bf02ee191a017c025001a00248a0800b007600440028001170a47342ad96c9291647c44c8858d0da2041403280d708fe456a012c011000a0024000800d004a410c81f91eb0dae17748799389031a52845ae870a804b002c01d8011000a0024000800d23d6450433691cd0ab65b24a45977f23e1002e006800921de540c002c009001a47d40088009001a00148a08b3100ad00160048025001a43bc01d8011024200bc8d78031237e0bec013856f1032462414a83b700b6264403289d9000a090437c800b040614d2018c027024200ec004800d1032462414a802b00b646744c7931900ae00ec0068009207e410c000818f081e47c4984950b033a5bb48ad402f8012003400880010ade204c0c18056804b002400691f5004a0024086402580120044006929b2282002400691f50002004494d8009040e54041a38479001a00940178819037e0c748e691f1231246fc01f8406805f0004008809b0ae21b5c2db8043005e00241039501068e11e4585800d031e11ac36387372156434410690c6804b0224008c06900130024022858f0e7e00240228001000f001c0088616800f011436b858f03b21da42c180250e2214d429c8035000d00962b780448013000400480250da25cc2012c23f000200940358009046a104401d81790b2a0004a74862d022a1b3409581270062))) (q (ReplayFast.packedGroup 2 0x2c992805f0061000e00680070005003600597310d2e163c002803b0026002401085e9002200ac59886d70002010cb649203006e00fc1a3808d003d001e0058641000d00260058019002200ac2c6800d006215bc1a580090066009417c87e3001e00e401787f9010a0d1c5f084bf000621ac94c88b7062e) (q (ReplayFast.packedGroup 1 0xe2000c0090042000c01c8017001615bc002803b002617a400c80410ab659940e68a3f148600cc51e8999000e010c00e829f0002172401a8536800f) (ReplayFast.packedGroup 0 0x2c40c8001006e540c0128003041e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43055 : (runProg 6 (evenMask 217) (s43055,get4 s43055 0) p43055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h38 h70 h71 h98 h108 h116
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s43055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2895,(R (R Z6046 u6 6) u70 70),(R u1 Z3 1)⟩,⟨Z814,Z3564,(R (R Z7061 u71 71) u108 108),Z814⟩,⟨(R u91 Z1392 91),Z4718,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2225,Z5162,Z2225,Z2225⟩⟩,⟨⟨Z188,Z3052,Z6394,Z188⟩,⟨(R u91 Z973 91),Z3780,Z7499,(R u91 Z973 91)⟩,⟨Z1521,(R Z4804 u8 8),Z1521,Z1521⟩,⟨Z2416,Z5386,Z2416,Z2416⟩⟩,⟨⟨Z534,Z3239,Z6827,Z534⟩,⟨Z1122,(R Z4046 u8 8),Z1122,Z1122⟩,⟨Z1631,(R Z4899 u8 8),Z1631,Z1631⟩,⟨(R (R Z2565 u34 34) u52 52),Z5555,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩⟩,⟨⟨Z700,Z3321,(R (R (R Z6952 u6 6) u70 70) u108 108),Z700⟩,⟨Z1238,Z4358,Z1238,Z1238⟩,⟨(R u101 Z1903 101),Z5053,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u38 Z2765 38),Z5760,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z2923 57),(R (R (R Z6073 u6 6) u70 70) u108 108),(R u65 Z31 65)⟩,⟨(R u1 Z836 1),Z3598,(R (R Z7145 u71 71) u108 108),(R u1 Z836 1)⟩,⟨(R u91 Z1423 91),(R Z4747 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2241,Z5184,Z2241,Z2241⟩⟩,⟨⟨(R (R Z400 u70 70) u71 71),(R u121 Z3132 121),Z6570,(R (R Z400 u70 70) u71 71)⟩,⟨(R Z1014 u52 52),Z3824,Z7587,(R Z1014 u52 52)⟩,⟨Z1538,(R Z4823 u8 8),Z1538,Z1538⟩,⟨Z2440,Z5431,Z2440,Z2440⟩⟩,⟨⟨Z580,Z3267,(R (R (R Z6896 u6 6) u70 70) u71 71),Z580⟩,⟨Z1151,Z4130,Z1151,Z1151⟩,⟨Z1653,Z4930,Z1653,Z1653⟩,⟨Z2606,Z5606,Z2606,Z2606⟩⟩,⟨⟨Z728,Z3386,(R (R Z6971 u6 6) u70 70),Z728⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4454,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2045,Z5082,Z2045,Z2045⟩,⟨(R Z2805 u102 102),Z5789,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u121 Z2943 121),(R (R Z6095 u6 6) u70 70),(R u1 Z92 1)⟩,⟨Z904,Z3649,(R Z7265 u108 108),Z904⟩,⟨Z1481,(R Z4764 u8 8),Z1481,Z1481⟩,⟨Z2329,Z5233,Z2329,Z2329⟩⟩,⟨⟨Z459,Z3180,(R Z6652 u108 108),Z459⟩,⟨Z1042,Z3874,Z7676,Z1042⟩,⟨(R u27 Z1554 27),(R Z4847 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2458,Z5461,Z2458,Z2458⟩⟩,⟨⟨(R Z615 u108 108),Z3283,(R (R Z6915 u6 6) u70 70),(R Z615 u108 108)⟩,⟨Z1187,Z4198,Z1187,Z1187⟩,⟨Z1773,Z4972,Z1773,Z1773⟩,⟨(R u116 Z2680 116),Z5670,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z763,Z3446,(R (R Z6991 u6 6) u70 70),Z763⟩,⟨Z1331,Z4542,Z1331,Z1331⟩,⟨(R u121 Z2100 121),Z5099,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2847,Z5832,Z2847,Z2847⟩⟩⟩,⟨⟨⟨Z165,(R u121 Z2975 121),Z6262,Z165⟩,⟨Z928,Z3743,Z7375,Z928⟩,⟨Z1505,(R Z4784 u8 8),Z1505,Z1505⟩,⟨(R Z2379 u102 102),Z5291,(R Z2379 u102 102),(R Z2379 u102 102)⟩⟩,⟨⟨Z498,Z3200,(R (R Z6720 u6 6) u70 70),Z498⟩,⟨Z1091,(R Z3982 u8 8),(R Z7822 u108 108),Z1091⟩,⟨(R u91 Z1592 91),(R Z4869 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2484 u108 108),Z5491,(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨Z670,Z3303,(R (R Z6933 u6 6) u70 70),Z670⟩,⟨Z1214,Z4270,Z1214,Z1214⟩,⟨(R (R Z1844 u34 34) u52 52),Z5019,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u116 Z2696 116),Z5714,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z793,Z3509,(R (R (R Z7019 u6 6) u70 70) u108 108),Z793⟩,⟨(R u27 Z1372 27),Z4638,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u98 Z2163 98),Z5132,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2873,Z5871,Z2873,Z2873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2899,(R (R Z6053 u6 6) u70 70),(R u1 Z10 1)⟩,⟨Z818,Z3570,(R (R Z7088 u71 71) u108 108),Z818⟩,⟨(R u27 Z1396 27),(R Z4733 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2229,Z5169,Z2229,Z2229⟩⟩,⟨⟨Z192,(R Z3074 u52 52),Z6418,Z192⟩,⟨(R u91 Z982 91),Z3789,Z7540,(R u91 Z982 91)⟩,⟨Z1526,(R Z4810 u8 8),Z1526,Z1526⟩,⟨Z2427,Z5402,Z2427,Z2427⟩⟩,⟨⟨(R u91 Z548 91),Z3246,Z6872,(R u91 Z548 91)⟩,⟨Z1128,Z4066,Z1128,Z1128⟩,⟨Z1640,(R Z4903 u8 8),Z1640,Z1640⟩,⟨(R u116 Z2571 116),Z5568,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z707,Z3337,(R (R Z6957 u6 6) u70 70),Z707⟩,⟨Z1242,Z4374,Z1242,Z1242⟩,⟨(R u38 (R u37 Z1913 37) 38),Z5059,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2771,Z5765,Z2771,Z2771⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z2930 121),(R (R Z6077 u6 6) u70 70),(R u1 Z38 1)⟩,⟨(R u65 Z866 65),Z3613,(R Z7166 u71 71),(R u65 Z866 65)⟩,⟨(R u91 Z1427 91),(R Z4752 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2248,Z5189,Z2248,Z2248⟩⟩,⟨⟨(R Z404 u71 71),(R u121 Z3142 121),Z6594,(R Z404 u71 71)⟩,⟨Z1021,Z3841,(R Z7636 u108 108),Z1021⟩,⟨Z1542,(R Z4827 u8 8),Z1542,Z1542⟩,⟨Z2444,Z5436,Z2444,Z2444⟩⟩,⟨⟨Z589,Z3271,(R (R Z6901 u6 6) u70 70),Z589⟩,⟨Z1156,Z4146,Z1156,Z1156⟩,⟨Z1657,Z4942,Z1657,Z1657⟩,⟨(R u116 Z2623 116),Z5616,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z733,Z3413,(R (R Z6976 u6 6) u70 70),Z733⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4490,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2055,Z5086,Z2055,Z2055⟩,⟨Z2815,Z5807,Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u57 Z2947 57),(R Z6114 u71 71),(R u65 Z116 65)⟩,⟨Z909,Z3691,Z7295,Z909⟩,⟨Z1488,(R Z4768 u8 8),Z1488,Z1488⟩,⟨Z2348,Z5264,Z2348,Z2348⟩⟩,⟨⟨Z471,Z3184,Z6688,Z471⟩,⟨(R (R Z1065 u5 5) u53 53),Z3879,Z7784,(R (R Z1065 u5 5) u53 53)⟩,⟨(R u27 Z1564 27),(R Z4852 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2463,Z5469,Z2463,Z2463⟩⟩,⟨⟨Z621,Z3291,(R (R Z6919 u6 6) u70 70),Z621⟩,⟨(R Z1197 u71 71),Z4214,(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨Z1799,Z4982,Z1799,Z1799⟩,⟨(R u116 Z2684 116),Z5678,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R Z774 u71 71),Z3458,(R (R Z7004 u6 6) u70 70),(R Z774 u71 71)⟩,⟨Z1351,Z4566,Z1351,Z1351⟩,⟨Z2117,Z5106,Z2117,Z2117⟩,⟨Z2854,Z5842,Z2854,Z2854⟩⟩⟩,⟨⟨⟨Z173,(R u121 Z2979 121),Z6304,Z173⟩,⟨Z932,Z3750,Z7390,Z932⟩,⟨Z1509,(R Z4788 u8 8),Z1509,Z1509⟩,⟨Z2388,Z5307,Z2388,Z2388⟩⟩,⟨⟨Z505,Z3204,(R (R Z6725 u6 6) u70 70),Z505⟩,⟨Z1095,(R Z3998 u8 8),Z7846,Z1095⟩,⟨Z1606,(R Z4879 u8 8),Z1606,Z1606⟩,⟨(R u57 Z2490 57),Z5505,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z675,Z3307,(R (R Z6938 u6 6) u70 70),Z675⟩,⟨(R Z1224 u8 8),Z4302,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u116 Z1850 116),Z5025,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u101 Z2729 101),Z5729,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z801 u8 8),Z3517,(R (R Z7024 u6 6) u70 70),(R Z801 u8 8)⟩,⟨(R u91 Z1379 91),Z4658,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2175,Z5137,Z2175,Z2175⟩,⟨(R Z2880 u52 52),(R (R Z5956 u6 6) u70 70),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u116 Z2903 116),(R (R Z6058 u6 6) u70 70),(R u65 Z20 65)⟩,⟨Z822,Z3577,(R Z7104 u71 71),Z822⟩,⟨(R u27 Z1400 27),(R Z4737 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2233,Z5175,Z2233,Z2233⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R u116 Z3089 116),Z6445,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z995,Z3813,(R Z7551 u108 108),Z995⟩,⟨Z1530,(R Z4814 u8 8),Z1530,Z1530⟩,⟨Z2432,Z5418,Z2432,Z2432⟩⟩,⟨⟨(R u91 Z557 91),Z3258,(R (R (R Z6887 u6 6) u70 70) u71 71),(R u91 Z557 91)⟩,⟨Z1136,Z4094,Z1136,Z1136⟩,⟨Z1644,Z4911,Z1644,Z1644⟩,⟨(R u116 (R u98 Z2579 98) 116),Z5582,(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩⟩,⟨⟨Z716,Z3352,(R (R Z6962 u6 6) u70 70),Z716⟩,⟨Z1247,Z4402,Z1247,Z1247⟩,⟨(R u101 Z1995 101),Z5067,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2786,Z5772,Z2786,Z2786⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R u121 Z2934 121),(R (R Z6082 u6 6) u70 70),(R u98 (R u65 Z65 65) 98)⟩,⟨Z883,Z3617,Z7200,Z883⟩,⟨Z1447,(R Z4756 u8 8),Z1447,Z1447⟩,⟨(R u101 Z2310 101),Z5199,(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨(R u1 Z411 1),(R u121 Z3150 121),(R Z6604 u108 108),(R u1 Z411 1)⟩,⟨(R u116 Z1028 116),Z3860,Z7657,(R u116 Z1028 116)⟩,⟨Z1546,(R Z4836 u8 8),Z1546,Z1546⟩,⟨Z2448,Z5443,Z2448,Z2448⟩⟩,⟨⟨Z596,Z3275,(R (R Z6905 u6 6) u70 70),Z596⟩,⟨Z1167,Z4166,Z1167,Z1167⟩,⟨(R u98 Z1754 98),Z4956,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2632,Z5634,Z2632,Z2632⟩⟩,⟨⟨Z739,Z3427,(R (R Z6981 u6 6) u70 70),Z739⟩,⟨Z1307,Z4510,Z1307,Z1307⟩,⟨(R Z2059 u102 102),Z5090,(R Z2059 u102 102),(R Z2059 u102 102)⟩,⟨(R (R Z2830 u39 39) u53 53),Z5812,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u57 Z2951 57),(R Z6146 u71 71),(R u65 Z130 65)⟩,⟨Z918,Z3716,Z7332,Z918⟩,⟨Z1496,(R Z4773 u8 8),Z1496,Z1496⟩,⟨Z2362,Z5274,Z2362,Z2362⟩⟩,⟨⟨Z480,Z3192,Z6712,Z480⟩,⟨Z1069,Z3883,(R Z7798 u108 108),Z1069⟩,⟨(R u27 Z1571 27),(R Z4857 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2470,Z5477,Z2470,Z2470⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3295,(R (R Z6924 u6 6) u70 70),(R (R Z644 u5 5) u45 45)⟩,⟨Z1201,Z4230,Z1201,Z1201⟩,⟨(R Z1815 u97 97),Z5002,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u116 Z2688 116),Z5692,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z778,Z3470,(R (R (R Z7009 u6 6) u70 70) u108 108),Z778⟩,⟨Z1355,Z4586,Z1355,Z1355⟩,⟨Z2140,Z5111,Z2140,Z2140⟩,⟨Z2858,Z5850,Z2858,Z2858⟩⟩⟩,⟨⟨⟨Z178,(R u57 (R u27 Z3003 27) 57),(R Z6323 u108 108),Z178⟩,⟨Z936,Z3756,Z7462,Z936⟩,⟨Z1513,(R Z4795 u8 8),Z1513,Z1513⟩,⟨(R (R Z2403 u39 39) u45 45),Z5323,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩⟩,⟨⟨Z509,Z3208,(R (R Z6730 u6 6) u70 70),Z509⟩,⟨Z1100,(R Z4014 u8 8),Z1100,Z1100⟩,⟨Z1621,(R Z4885 u8 8),Z1621,Z1621⟩,⟨(R u121 Z2525 121),Z5530,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z683,Z3311,(R (R Z6943 u6 6) u70 70),Z683⟩,⟨Z1230,Z4322,Z1230,Z1230⟩,⟨(R u98 Z1857 98),Z5032,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u101 Z2738 101),Z5737,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z805,Z3525,(R (R Z7029 u6 6) u70 70),Z805⟩,⟨(R u91 Z1383 91),Z4674,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2207,Z5145,Z2207,Z2207⟩,⟨Z2887,(R (R (R Z6030 u6 6) u70 70) u71 71),Z2887,Z2887⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2914 57),(R (R Z6069 u6 6) u70 70),(R u65 Z25 65)⟩,⟨Z827,Z3589,(R Z7112 u71 71),Z827⟩,⟨(R u27 Z1404 27),(R Z4742 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2237,Z5179,Z2237,Z2237⟩⟩,⟨⟨Z396,Z3105,Z6474,Z396⟩,⟨Z1010,Z3818,Z7572,Z1010⟩,⟨Z1534,(R Z4819 u8 8),Z1534,Z1534⟩,⟨Z2436,Z5424,Z2436,Z2436⟩⟩,⟨⟨Z570,Z3263,(R (R (R Z6892 u6 6) u70 70) u71 71),Z570⟩,⟨(R Z1145 u70 70),Z4114,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1649,Z4920,Z1649,Z1649⟩,⟨(R u98 Z2584 98),Z5587,(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨(R Z722 u70 70),Z3359,(R (R Z6966 u6 6) u70 70),(R Z722 u70 70)⟩,⟨Z1251,Z4418,Z1251,Z1251⟩,⟨(R u38 Z2023 38),Z5072,(R u38 Z2023 38),(R u38 Z2023 38)⟩,⟨(R Z2800 u102 102),Z5784,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩⟩,⟨⟨⟨Z88,(R u121 Z2939 121),(R (R Z6091 u6 6) u70 70),Z88⟩,⟨Z896,Z3642,Z7230,Z896⟩,⟨Z1470,(R Z4760 u8 8),Z1470,Z1470⟩,⟨(R u101 Z2317 101),Z5215,(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨(R u65 Z441 65),Z3173,(R Z6633 u108 108),(R u65 Z441 65)⟩,⟨(R u116 Z1033 116),Z3864,Z7665,(R u116 Z1033 116)⟩,⟨Z1550,(R Z4842 u8 8),Z1550,Z1550⟩,⟨Z2452,Z5455,Z2452,Z2452⟩⟩,⟨⟨Z608,Z3279,(R (R (R Z6910 u6 6) u70 70) u108 108),Z608⟩,⟨Z1176,Z4182,Z1176,Z1176⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z4963,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u116 Z2675 116),Z5649,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z753,Z3437,(R (R Z6986 u6 6) u70 70),Z753⟩,⟨Z1327,Z4526,Z1327,Z1327⟩,⟨Z2064,Z5095,Z2064,Z2064⟩,⟨Z2837,Z5816,Z2837,Z2837⟩⟩⟩,⟨⟨⟨Z161,(R u57 Z2955 57),(R Z6166 u71 71),Z161⟩,⟨Z923,Z3725,Z7347,Z923⟩,⟨Z1501,(R Z4780 u8 8),Z1501,Z1501⟩,⟨Z2371,Z5283,Z2371,Z2371⟩⟩,⟨⟨Z484,Z3196,(R (R Z6716 u6 6) u70 70),Z484⟩,⟨Z1075,Z3890,Z7807,Z1075⟩,⟨(R u91 Z1585 91),(R Z4862 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2477,Z5481,Z2477,Z2477⟩⟩,⟨⟨Z665,Z3299,(R (R Z6929 u6 6) u70 70),Z665⟩,⟨Z1206,Z4250,Z1206,Z1206⟩,⟨Z1825,Z5014,Z1825,Z1825⟩,⟨(R u116 Z2692 116),Z5705,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z784,Z3489,(R (R Z7014 u6 6) u70 70),Z784⟩,⟨(R u27 Z1363 27),Z4614,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u98 Z2152 98),Z5120,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2863,Z5866,Z2863,Z2863⟩⟩⟩,⟨⟨⟨Z184,(R u121 (R u91 Z3029 91) 121),Z6370,Z184⟩,⟨(R u91 Z964 91),Z3762,(R Z7473 u108 108),(R u91 Z964 91)⟩,⟨Z1517,(R Z4800 u8 8),Z1517,Z1517⟩,⟨Z2409,Z5354,Z2409,Z2409⟩⟩,⟨⟨(R u27 Z518 27),Z3219,Z6758,(R u27 Z518 27)⟩,⟨Z1108,(R Z4030 u8 8),Z1108,Z1108⟩,⟨Z1627,(R Z4890 u8 8),Z1627,Z1627⟩,⟨Z2541,Z5543,Z2541,Z2541⟩⟩,⟨⟨Z694,Z3315,(R (R Z6947 u6 6) u70 70),Z694⟩,⟨Z1234,Z4338,Z1234,Z1234⟩,⟨(R u101 Z1896 101),Z5039,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2746 101),Z5750,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z810,Z3546,(R (R Z7036 u6 6) u70 70),Z810⟩,⟨(R u91 Z1388 91),Z4690,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2220 u108 108),Z5155,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u116 Z2891 116),(R (R Z6038 u6 6) u70 70),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u116 Z2896 116),(R (R Z6048 u6 6) u70 70),(R u1 Z5 1)⟩,⟨Z815,Z3566,(R Z7067 u71 71),Z815⟩,⟨(R u91 Z1393 91),Z4722,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2226,Z5163,Z2226,Z2226⟩⟩,⟨⟨Z189,Z3064,Z6398,Z189⟩,⟨(R u91 Z977 91),Z3784,Z7503,(R u91 Z977 91)⟩,⟨Z1522,(R Z4805 u8 8),Z1522,Z1522⟩,⟨Z2418,Z5387,Z2418,Z2418⟩⟩,⟨⟨(R u91 Z541 91),Z3240,Z6833,(R u91 Z541 91)⟩,⟨Z1123,Z4050,Z1123,Z1123⟩,⟨Z1632,(R Z4900 u8 8),Z1632,Z1632⟩,⟨(R (R Z2567 u34 34) u52 52),Z5556,(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩⟩,⟨⟨Z701,Z3325,(R (R Z6953 u6 6) u70 70),Z701⟩,⟨Z1239,Z4362,Z1239,Z1239⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z5055,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2766,Z5761,Z2766,Z2766⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u57 Z2926 57),(R (R (R Z6074 u6 6) u70 70) u108 108),(R (R u65 Z34 65) u97 97)⟩,⟨(R u1 Z840 1),Z3599,(R Z7147 u71 71),(R u1 Z840 1)⟩,⟨(R u91 Z1424 91),(R Z4748 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2242,Z5185,Z2242,Z2242⟩⟩,⟨⟨(R (R Z401 u70 70) u71 71),(R u121 Z3136 121),(R Z6576 u108 108),(R (R Z401 u70 70) u71 71)⟩,⟨(R Z1015 u52 52),Z3825,(R Z7605 u108 108),(R Z1015 u52 52)⟩,⟨Z1539,(R Z4824 u8 8),Z1539,Z1539⟩,⟨Z2441,Z5432,Z2441,Z2441⟩⟩,⟨⟨Z583,Z3268,(R (R (R Z6898 u6 6) u70 70) u71 71),Z583⟩,⟨Z1152,Z4134,Z1152,Z1152⟩,⟨Z1654,Z4933,Z1654,Z1654⟩,⟨(R Z2616 u52 52),Z5610,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z729,Z3388,(R (R Z6973 u6 6) u70 70),Z729⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4462,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2046,Z5083,Z2046,Z2046⟩,⟨Z2806,Z5792,Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u121 Z2944 121),(R (R Z6096 u6 6) u70 70),(R u1 Z99 1)⟩,⟨Z905,Z3651,Z7270,Z905⟩,⟨Z1482,(R Z4765 u8 8),Z1482,Z1482⟩,⟨Z2341,Z5237,Z2341,Z2341⟩⟩,⟨⟨Z462,Z3181,Z6656,Z462⟩,⟨Z1044,Z3875,Z7680,Z1044⟩,⟨(R u27 Z1558 27),(R Z4848 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2459,Z5462,Z2459,Z2459⟩⟩,⟨⟨(R Z616 u108 108),Z3284,(R (R Z6916 u6 6) u70 70),(R Z616 u108 108)⟩,⟨Z1189,Z4202,Z1189,Z1189⟩,⟨(R (R Z1787 u33 33) u39 39),Z4975,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u116 Z2681 116),Z5671,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R Z771 u71 71),Z3447,(R (R Z7001 u6 6) u70 70),(R Z771 u71 71)⟩,⟨Z1344,Z4546,Z1344,Z1344⟩,⟨(R u121 Z2102 121),Z5100,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2850,Z5833,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R u121 Z2976 121),Z6274,(R Z166 u8 8)⟩,⟨Z929,Z3745,(R Z7377 u108 108),Z929⟩,⟨Z1506,(R Z4785 u8 8),Z1506,Z1506⟩,⟨(R Z2380 u102 102),Z5292,(R Z2380 u102 102),(R Z2380 u102 102)⟩⟩,⟨⟨Z499,Z3201,(R (R Z6722 u6 6) u70 70),Z499⟩,⟨Z1092,(R Z3986 u8 8),(R Z7826 u108 108),Z1092⟩,⟨(R u91 Z1596 91),(R Z4874 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2485,Z5493,Z2485,Z2485⟩⟩,⟨⟨Z671,Z3304,(R (R Z6934 u6 6) u70 70),Z671⟩,⟨Z1216,Z4286,Z1216,Z1216⟩,⟨(R u98 Z1845 98),Z5020,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u116 Z2697 116),Z5716,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z796,Z3510,(R (R (R Z7020 u6 6) u70 70) u108 108),Z796⟩,⟨(R u27 Z1374 27),Z4642,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2166 u108 108),Z5134,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2874,Z5872,Z2874,Z2874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2900,(R (R Z6054 u6 6) u70 70),(R u1 Z15 1)⟩,⟨Z819,Z3572,(R Z7093 u71 71),Z819⟩,⟨(R u27 Z1397 27),(R Z4734 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2230,Z5171,Z2230,Z2230⟩⟩,⟨⟨Z193,Z3075,Z6432,Z193⟩,⟨Z985,Z3792,Z7543,Z985⟩,⟨Z1527,(R Z4811 u8 8),Z1527,Z1527⟩,⟨Z2429,Z5410,Z2429,Z2429⟩⟩,⟨⟨(R u91 Z550 91),Z3247,(R (R (R Z6884 u6 6) u70 70) u71 71),(R u91 Z550 91)⟩,⟨Z1130,Z4078,Z1130,Z1130⟩,⟨Z1641,Z4904,Z1641,Z1641⟩,⟨(R u98 Z2573 98),Z5569,(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨Z709,Z3339,(R (R Z6958 u6 6) u70 70),Z709⟩,⟨Z1243,Z4378,Z1243,Z1243⟩,⟨(R u101 Z1985 101),Z5061,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R Z2775 u53 53),Z5767,(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z2931 121),(R (R Z6078 u6 6) u70 70),(R u1 Z43 1)⟩,⟨(R u65 Z868 65),Z3614,(R Z7170 u71 71),(R u65 Z868 65)⟩,⟨(R u91 Z1428 91),(R Z4753 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2249,Z5190,Z2249,Z2249⟩⟩,⟨⟨(R Z405 u70 70),(R u121 Z3143 121),Z6596,(R Z405 u70 70)⟩,⟨(R u116 Z1022 116),Z3854,Z7637,(R u116 Z1022 116)⟩,⟨Z1543,(R Z4828 u8 8),Z1543,Z1543⟩,⟨Z2445,Z5439,Z2445,Z2445⟩⟩,⟨⟨Z590,Z3272,(R (R Z6902 u6 6) u70 70),Z590⟩,⟨Z1158,Z4154,Z1158,Z1158⟩,⟨Z1658,Z4952,Z1658,Z1658⟩,⟨(R u116 Z2626 116),Z5618,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z735,Z3415,(R (R Z6977 u6 6) u70 70),Z735⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4498,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2056,Z5087,Z2056,Z2056⟩,⟨Z2824,Z5808,Z2824,Z2824⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u57 Z2948 57),(R Z6118 u71 71),(R u65 Z117 65)⟩,⟨Z910,Z3694,(R Z7300 u108 108),Z910⟩,⟨Z1493,(R Z4769 u8 8),Z1493,Z1493⟩,⟨(R Z2352 u45 45),Z5269,(R Z2352 u45 45),(R Z2352 u45 45)⟩⟩,⟨⟨Z472,Z3186,Z6702,Z472⟩,⟨(R (R Z1066 u5 5) u53 53),Z3880,Z7785,(R (R Z1066 u5 5) u53 53)⟩,⟨(R u27 Z1565 27),(R Z4853 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2464,Z5470,Z2464,Z2464⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3292,(R (R Z6920 u6 6) u70 70),(R (R Z640 u5 5) u45 45)⟩,⟨(R Z1198 u71 71),Z4218,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨(R Z1812 u97 97),Z4984,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u116 Z2685 116),Z5683,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R Z775 u71 71),Z3460,(R (R Z7006 u6 6) u70 70),(R Z775 u71 71)⟩,⟨Z1352,Z4574,Z1352,Z1352⟩,⟨Z2129,Z5107,Z2129,Z2129⟩,⟨Z2855,Z5847,Z2855,Z2855⟩⟩⟩,⟨⟨⟨Z174,(R u121 Z2980 121),Z6308,Z174⟩,⟨Z933,Z3753,Z7399,Z933⟩,⟨Z1510,(R Z4789 u8 8),Z1510,Z1510⟩,⟨Z2389,Z5308,Z2389,Z2389⟩⟩,⟨⟨Z506,Z3205,(R (R Z6726 u6 6) u70 70),Z506⟩,⟨Z1096,(R Z4002 u8 8),Z7852,Z1096⟩,⟨Z1608,(R Z4882 u8 8),Z1608,Z1608⟩,⟨(R u121 Z2516 121),Z5507,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z677,Z3308,(R (R (R Z6939 u6 6) u70 70) u108 108),Z677⟩,⟨(R Z1225 u8 8),Z4306,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z1851,Z5026,Z1851,Z1851⟩,⟨(R u101 Z2732 101),Z5734,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z802 u8 8),Z3519,(R (R Z7025 u6 6) u70 70),(R Z802 u8 8)⟩,⟨(R u91 Z1380 91),Z4662,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2177,Z5138,Z2177,Z2177⟩,⟨(R Z2881 u52 52),Z5994,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u116 Z2904 116),(R (R Z6060 u6 6) u70 70),(R u65 Z21 65)⟩,⟨Z823,Z3578,(R Z7106 u71 71),Z823⟩,⟨(R u27 Z1401 27),(R Z4738 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2234,Z5176,Z2234,Z2234⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R u116 Z3093 116),Z6446,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1000,Z3814,Z7565,Z1000⟩,⟨Z1531,(R Z4815 u8 8),Z1531,Z1531⟩,⟨Z2433,Z5420,Z2433,Z2433⟩⟩,⟨⟨(R u91 Z558 91),Z3259,(R (R (R Z6888 u6 6) u70 70) u71 71),(R u91 Z558 91)⟩,⟨Z1139,Z4098,Z1139,Z1139⟩,⟨Z1646,Z4914,Z1646,Z1646⟩,⟨(R u116 Z2580 116),Z5583,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R Z718 u70 70),Z3353,(R (R Z6963 u6 6) u70 70),(R Z718 u70 70)⟩,⟨Z1248,Z4406,Z1248,Z1248⟩,⟨(R u101 Z1996 101),Z5069,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2792,Z5773,Z2792,Z2792⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z2935 121),(R (R Z6084 u6 6) u70 70),(R u65 Z69 65)⟩,⟨Z885,Z3618,(R Z7208 u108 108),Z885⟩,⟨Z1455,(R Z4757 u8 8),Z1455,Z1455⟩,⟨(R u101 Z2311 101),Z5201,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨(R u1 Z417 1),Z3155,Z6610,(R u1 Z417 1)⟩,⟨(R u116 Z1030 116),Z3861,(R Z7660 u108 108),(R u116 Z1030 116)⟩,⟨Z1547,(R Z4838 u8 8),Z1547,Z1547⟩,⟨Z2449,Z5445,Z2449,Z2449⟩⟩,⟨⟨Z602,Z3276,(R (R Z6906 u6 6) u70 70),Z602⟩,⟨Z1168,Z4170,Z1168,Z1168⟩,⟨(R u98 Z1758 98),Z4959,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2639,Z5635,Z2639,Z2639⟩⟩,⟨⟨Z742,Z3432,(R (R Z6983 u6 6) u70 70),Z742⟩,⟨Z1318,Z4514,Z1318,Z1318⟩,⟨(R Z2060 u102 102),Z5091,(R Z2060 u102 102),(R Z2060 u102 102)⟩,⟨(R (R Z2832 u39 39) u53 53),Z5813,(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R u57 Z2952 57),(R Z6150 u71 71),(R Z139 u71 71)⟩,⟨Z920,Z3719,(R Z7336 u108 108),Z920⟩,⟨Z1498,(R Z4775 u8 8),Z1498,Z1498⟩,⟨Z2365,Z5276,Z2365,Z2365⟩⟩,⟨⟨Z481,Z3193,(R (R (R Z6713 u6 6) u70 70) u71 71),Z481⟩,⟨Z1070,Z3884,(R Z7801 u108 108),Z1070⟩,⟨(R u27 Z1572 27),(R Z4858 u8 8),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2471,Z5478,Z2471,Z2471⟩⟩,⟨⟨Z647,Z3296,(R (R (R Z6925 u6 6) u70 70) u108 108),Z647⟩,⟨Z1202,Z4238,Z1202,Z1202⟩,⟨(R Z1817 u97 97),Z5005,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u116 Z2689 116),Z5700,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z780,Z3471,(R (R Z7010 u6 6) u70 70),Z780⟩,⟨Z1356,Z4594,Z1356,Z1356⟩,⟨(R Z2141 u34 34),Z5112,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨Z2859,Z5851,Z2859,Z2859⟩⟩⟩,⟨⟨⟨Z180,(R u57 (R u27 Z3012 27) 57),Z6350,Z180⟩,⟨(R u27 Z941 27),Z3757,(R Z7468 u108 108),(R u27 Z941 27)⟩,⟨Z1514,(R Z4796 u8 8),Z1514,Z1514⟩,⟨(R (R Z2404 u39 39) u45 45),Z5331,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩⟩,⟨⟨Z510,Z3209,(R Z6736 u71 71),Z510⟩,⟨Z1102,(R Z4018 u8 8),Z1102,Z1102⟩,⟨Z1622,(R Z4886 u8 8),Z1622,Z1622⟩,⟨(R u121 Z2529 121),Z5533,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z684,Z3312,(R (R Z6944 u6 6) u70 70),Z684⟩,⟨Z1231,Z4326,Z1231,Z1231⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5033,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u101 Z2740 101),Z5747,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z806,Z3531,(R (R Z7030 u6 6) u70 70),Z806⟩,⟨(R u91 Z1384 91),Z4678,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2214,Z5150,Z2214,Z2214⟩,⟨Z2888,(R (R (R Z6032 u6 6) u70 70) u71 71),Z2888,Z2888⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2915 57),(R (R Z6070 u6 6) u70 70),(R u65 Z26 65)⟩,⟨Z829,Z3591,(R Z7113 u71 71),Z829⟩,⟨Z1420,(R Z4743 u8 8),Z1420,Z1420⟩,⟨Z2238,Z5180,Z2238,Z2238⟩⟩,⟨⟨Z397,(R u57 Z3106 57),Z6482,Z397⟩,⟨(R Z1011 u52 52),Z3820,Z7573,(R Z1011 u52 52)⟩,⟨Z1535,(R Z4820 u8 8),Z1535,Z1535⟩,⟨Z2437,Z5427,Z2437,Z2437⟩⟩,⟨⟨Z576,Z3264,(R (R (R Z6893 u6 6) u70 70) u71 71),Z576⟩,⟨(R Z1146 u70 70),Z4118,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1650,Z4922,Z1650,Z1650⟩,⟨(R u98 Z2586 98),Z5596,(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R Z723 u70 70),Z3382,(R (R Z6968 u6 6) u70 70),(R Z723 u70 70)⟩,⟨Z1252,Z4422,Z1252,Z1252⟩,⟨(R u38 Z2025 38),Z5073,(R u38 Z2025 38),(R u38 Z2025 38)⟩,⟨(R Z2802 u102 102),Z5785,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u121 Z2940 121),(R (R Z6092 u6 6) u70 70),(R u1 Z89 1)⟩,⟨Z897,Z3644,Z7232,Z897⟩,⟨Z1473,(R Z4761 u8 8),Z1473,Z1473⟩,⟨(R u101 Z2320 101),Z5218,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3174,(R Z6636 u108 108),(R u65 Z443 65)⟩,⟨(R u116 Z1034 116),Z3866,(R Z7667 u108 108),(R u116 Z1034 116)⟩,⟨Z1551,(R Z4844 u8 8),Z1551,Z1551⟩,⟨Z2453,Z5456,Z2453,Z2453⟩⟩,⟨⟨Z612,Z3280,(R (R Z6911 u6 6) u70 70),Z612⟩,⟨Z1178,Z4186,Z1178,Z1178⟩,⟨(R u98 (R Z1762 u97 97) 98),Z4964,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u116 Z2676 116),Z5661,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z754,Z3441,(R (R Z6987 u6 6) u70 70),Z754⟩,⟨Z1328,Z4530,Z1328,Z1328⟩,⟨(R u57 Z2067 57),Z5096,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2839,Z5819,Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R u57 Z2956 57),Z6188,(R Z162 u8 8)⟩,⟨Z924,Z3727,Z7352,Z924⟩,⟨Z1502,(R Z4781 u8 8),Z1502,Z1502⟩,⟨Z2374,Z5285,Z2374,Z2374⟩⟩,⟨⟨Z485,Z3197,(R (R Z6717 u6 6) u70 70),Z485⟩,⟨Z1077,Z3891,Z7811,Z1077⟩,⟨(R u91 Z1586 91),(R Z4864 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2481,Z5484,Z2481,Z2481⟩⟩,⟨⟨Z666,Z3300,(R (R Z6930 u6 6) u70 70),Z666⟩,⟨Z1208,Z4254,Z1208,Z1208⟩,⟨Z1827,Z5015,Z1827,Z1827⟩,⟨(R u116 Z2693 116),Z5707,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z787,Z3491,(R (R Z7015 u6 6) u70 70),Z787⟩,⟨(R u27 Z1364 27),Z4622,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u98 Z2160 98),Z5128,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2867,Z5868,Z2867,Z2867⟩⟩⟩,⟨⟨⟨Z185,(R u121 (R u91 Z3038 91) 121),Z6372,Z185⟩,⟨(R u91 Z967 91),Z3763,Z7474,(R u91 Z967 91)⟩,⟨Z1518,(R Z4801 u8 8),Z1518,Z1518⟩,⟨Z2411,Z5361,Z2411,Z2411⟩⟩,⟨⟨(R u27 Z522 27),Z3231,Z6762,(R u27 Z522 27)⟩,⟨Z1110,(R Z4034 u8 8),Z1110,Z1110⟩,⟨Z1628,(R Z4892 u8 8),Z1628,Z1628⟩,⟨(R (R Z2562 u34 34) u52 52),Z5544,(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩⟩,⟨⟨(R Z696 u6 6),Z3316,(R (R Z6948 u6 6) u70 70),(R Z696 u6 6)⟩,⟨Z1235,Z4342,Z1235,Z1235⟩,⟨(R u101 Z1897 101),Z5041,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2748,Z5751,Z2748,Z2748⟩⟩,⟨⟨Z811,Z3548,(R Z7045 u71 71),Z811⟩,⟨(R u91 Z1389 91),Z4702,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2221 u108 108),Z5156,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u116 Z2892 116),(R (R Z6040 u6 6) u70 70),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u116 Z2897 116),(R (R Z6050 u6 6) u70 70),(R u1 Z6 1)⟩,⟨Z816,Z3568,(R (R Z7075 u71 71) u108 108),Z816⟩,⟨Z1394,Z4726,Z1394,Z1394⟩,⟨Z2227,Z5165,Z2227,Z2227⟩⟩,⟨⟨Z190,Z3071,Z6402,Z190⟩,⟨(R u91 Z979 91),Z3786,(R Z7505 u108 108),(R u91 Z979 91)⟩,⟨Z1524,(R Z4806 u8 8),Z1524,Z1524⟩,⟨Z2420,Z5388,Z2420,Z2420⟩⟩,⟨⟨(R u91 Z544 91),Z3241,Z6860,(R u91 Z544 91)⟩,⟨Z1125,Z4054,Z1125,Z1125⟩,⟨Z1635,(R Z4901 u8 8),Z1635,Z1635⟩,⟨(R u116 Z2568 116),Z5559,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z703,Z3326,(R (R Z6954 u6 6) u70 70),Z703⟩,⟨Z1240,Z4366,Z1240,Z1240⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5056,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2768,Z5762,Z2768,Z2768⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z2927 57),(R (R (R Z6075 u6 6) u70 70) u108 108),Z35⟩,⟨(R u65 Z859 65),Z3603,(R (R Z7153 u71 71) u108 108),(R u65 Z859 65)⟩,⟨(R u91 Z1425 91),(R Z4749 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2243,Z5187,Z2243,Z2243⟩⟩,⟨⟨(R (R Z402 u70 70) u71 71),(R u121 Z3137 121),Z6590,(R (R Z402 u70 70) u71 71)⟩,⟨Z1018,Z3829,Z7630,Z1018⟩,⟨Z1540,(R Z4825 u8 8),Z1540,Z1540⟩,⟨Z2442,Z5433,Z2442,Z2442⟩⟩,⟨⟨Z586,Z3269,(R (R (R Z6899 u6 6) u70 70) u71 71),Z586⟩,⟨Z1154,Z4138,Z1154,Z1154⟩,⟨Z1655,Z4936,Z1655,Z1655⟩,⟨(R Z2619 u52 52),Z5613,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z731,Z3390,(R (R Z6974 u6 6) u70 70),Z731⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4470,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2047,Z5084,Z2047,Z2047⟩,⟨Z2811,Z5793,Z2811,Z2811⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u121 Z2945 121),(R (R Z6098 u6 6) u70 70),(R u1 Z100 1)⟩,⟨Z906,Z3658,(R Z7276 u108 108),Z906⟩,⟨Z1483,(R Z4766 u8 8),Z1483,Z1483⟩,⟨Z2342,Z5243,Z2342,Z2342⟩⟩,⟨⟨Z466,Z3182,Z6678,Z466⟩,⟨Z1053,Z3876,Z7703,Z1053⟩,⟨(R u27 Z1559 27),(R Z4849 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2460,Z5465,Z2460,Z2460⟩⟩,⟨⟨(R Z617 u108 108),Z3285,(R (R Z6917 u6 6) u70 70),(R Z617 u108 108)⟩,⟨(R Z1195 u71 71),Z4206,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨(R (R Z1788 u33 33) u39 39),Z4979,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u116 Z2682 116),Z5676,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R Z772 u71 71),Z3449,(R (R (R Z7002 u6 6) u70 70) u108 108),(R Z772 u71 71)⟩,⟨Z1345,Z4550,Z1345,Z1345⟩,⟨(R u121 Z2106 121),Z5101,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2852,Z5834,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R u121 Z2977 121),Z6276,(R Z167 u8 8)⟩,⟨Z930,Z3747,(R Z7378 u108 108),Z930⟩,⟨Z1507,(R Z4786 u8 8),Z1507,Z1507⟩,⟨(R Z2381 u102 102),Z5294,(R Z2381 u102 102),(R Z2381 u102 102)⟩⟩,⟨⟨Z501,Z3202,(R (R Z6723 u6 6) u70 70),Z501⟩,⟨Z1093,(R Z3990 u8 8),(R Z7832 u108 108),Z1093⟩,⟨(R u91 Z1597 91),(R Z4875 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2486 u108 108),Z5503,(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩,⟨⟨Z672,Z3305,(R (R Z6935 u6 6) u70 70),Z672⟩,⟨Z1219,Z4290,Z1219,Z1219⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5021,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u116 Z2698 116),Z5725,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R Z798 u8 8),Z3512,(R (R (R Z7021 u6 6) u70 70) u108 108),(R Z798 u8 8)⟩,⟨(R u27 Z1377 27),Z4650,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2170,Z5135,Z2170,Z2170⟩,⟨Z2875,(R (R Z5954 u6 6) u70 70),Z2875,Z2875⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z2901,(R (R Z6055 u6 6) u70 70),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z820,Z3574,(R Z7095 u71 71),Z820⟩,⟨(R u27 Z1398 27),(R Z4735 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2231,Z5172,Z2231,Z2231⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z3076 u52 52),Z6438,(R u101 (R u65 Z238 65) 101)⟩,⟨Z989,Z3810,Z7544,Z989⟩,⟨Z1528,(R Z4812 u8 8),Z1528,Z1528⟩,⟨Z2430,Z5413,Z2430,Z2430⟩⟩,⟨⟨(R u91 Z554 91),Z3251,(R (R (R Z6885 u6 6) u70 70) u71 71),(R u91 Z554 91)⟩,⟨Z1132,Z4082,Z1132,Z1132⟩,⟨Z1642,Z4907,Z1642,Z1642⟩,⟨(R u98 Z2577 98),Z5571,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨Z710,Z3341,(R (R Z6959 u6 6) u70 70),Z710⟩,⟨Z1244,Z4394,Z1244,Z1244⟩,⟨(R u101 Z1986 101),Z5065,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2783,Z5770,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z2932 121),(R (R Z6079 u6 6) u70 70),(R u65 Z63 65)⟩,⟨(R u65 Z875 65),Z3615,Z7175,(R u65 Z875 65)⟩,⟨(R u91 Z1429 91),(R Z4754 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2304 101),Z5191,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨Z406,(R u121 Z3144 121),Z6598,Z406⟩,⟨(R u116 Z1025 116),Z3858,Z7638,(R u116 Z1025 116)⟩,⟨Z1544,(R Z4831 u8 8),Z1544,Z1544⟩,⟨Z2446,Z5440,Z2446,Z2446⟩⟩,⟨⟨Z592,Z3273,(R (R Z6903 u6 6) u70 70),Z592⟩,⟨Z1160,Z4158,Z1160,Z1160⟩,⟨(R u98 Z1752 98),Z4953,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u116 Z2627 116),Z5625,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z737,Z3417,(R (R Z6979 u6 6) u70 70),Z737⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4502,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2057,Z5088,Z2057,Z2057⟩,⟨(R (R Z2827 u39 39) u53 53),Z5809,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u57 Z2949 57),(R Z6122 u71 71),(R u65 Z118 65)⟩,⟨Z911,Z3696,Z7320,Z911⟩,⟨Z1494,(R Z4770 u8 8),Z1494,Z1494⟩,⟨Z2356,Z5270,Z2356,Z2356⟩⟩,⟨⟨Z475,Z3187,Z6704,Z475⟩,⟨(R (R Z1067 u5 5) u53 53),Z3881,Z7788,(R (R Z1067 u5 5) u53 53)⟩,⟨(R u27 Z1566 27),(R Z4855 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2465,Z5472,Z2465,Z2465⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3293,(R (R Z6921 u6 6) u70 70),(R (R Z642 u5 5) u45 45)⟩,⟨(R Z1199 u71 71),Z4222,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R Z1813 u97 97),Z4985,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u116 Z2686 116),Z5685,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R Z776 u71 71),Z3463,(R (R Z7007 u6 6) u70 70),(R Z776 u71 71)⟩,⟨Z1353,Z4578,Z1353,Z1353⟩,⟨Z2130,Z5109,Z2130,Z2130⟩,⟨Z2856,Z5848,Z2856,Z2856⟩⟩⟩,⟨⟨⟨Z175,(R u121 Z2981 121),Z6314,Z175⟩,⟨Z934,Z3754,(R Z7416 u108 108),Z934⟩,⟨Z1511,(R Z4792 u8 8),Z1511,Z1511⟩,⟨Z2392,Z5312,Z2392,Z2392⟩⟩,⟨⟨Z507,Z3206,(R (R Z6728 u6 6) u70 70),Z507⟩,⟨Z1097,(R Z4006 u8 8),Z1097,Z1097⟩,⟨Z1614,(R Z4883 u8 8),Z1614,Z1614⟩,⟨(R u121 Z2519 121),Z5508,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z678,Z3309,(R (R Z6940 u6 6) u70 70),Z678⟩,⟨(R Z1227 u8 8),Z4314,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u116 Z1854 116),Z5028,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u101 Z2734 101),Z5735,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z803 u8 8),Z3521,(R (R Z7026 u6 6) u70 70),(R Z803 u8 8)⟩,⟨(R u91 Z1381 91),Z4666,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2179,Z5140,Z2179,Z2179⟩,⟨(R Z2884 u52 52),Z6024,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2905,(R (R Z6066 u6 6) u70 70),(R u65 Z22 65)⟩,⟨Z825,Z3579,(R Z7107 u71 71),Z825⟩,⟨(R u27 Z1402 27),(R Z4740 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2235,Z5177,Z2235,Z2235⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R u116 Z3096 116),Z6452,(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1001,Z3816,Z7570,Z1001⟩,⟨Z1532,(R Z4816 u8 8),Z1532,Z1532⟩,⟨Z2434,Z5421,Z2434,Z2434⟩⟩,⟨⟨Z560,Z3260,(R (R (R Z6889 u6 6) u70 70) u71 71),Z560⟩,⟨(R Z1142 u70 70),Z4106,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1647,Z4917,Z1647,Z1647⟩,⟨(R u116 (R u98 Z2581 98) 116),Z5584,(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩⟩,⟨⟨(R Z719 u70 70),Z3355,(R (R (R Z6964 u6 6) u70 70) u108 108),(R Z719 u70 70)⟩,⟨Z1249,Z4410,Z1249,Z1249⟩,⟨(R u101 Z1998 101),Z5070,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2794,Z5778,Z2794,Z2794⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R u121 Z2936 121),(R (R Z6089 u6 6) u70 70),(R u98 (R u65 Z70 65) 98)⟩,⟨Z887,Z3619,Z7215,Z887⟩,⟨Z1468,(R Z4758 u8 8),Z1468,Z1468⟩,⟨(R u101 Z2313 101),Z5208,(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩,⟨⟨(R u65 Z434 65),Z3158,Z6612,(R u65 Z434 65)⟩,⟨(R u116 Z1031 116),Z3862,Z7661,(R u116 Z1031 116)⟩,⟨Z1548,(R Z4840 u8 8),Z1548,Z1548⟩,⟨Z2450,Z5452,Z2450,Z2450⟩⟩,⟨⟨Z603,Z3277,(R (R Z6908 u6 6) u70 70),Z603⟩,⟨Z1170,Z4174,Z1170,Z1170⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z4960,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2646,Z5637,Z2646,Z2646⟩⟩,⟨⟨Z747,Z3433,(R (R Z6984 u6 6) u70 70),Z747⟩,⟨Z1321,Z4518,Z1321,Z1321⟩,⟨(R Z2061 u102 102),Z5092,(R Z2061 u102 102),(R Z2061 u102 102)⟩,⟨Z2834,Z5814,Z2834,Z2834⟩⟩⟩,⟨⟨⟨Z141,(R u57 Z2953 57),(R Z6158 u71 71),Z141⟩,⟨Z921,Z3722,Z7338,Z921⟩,⟨Z1499,(R Z4776 u8 8),Z1499,Z1499⟩,⟨Z2367,Z5281,Z2367,Z2367⟩⟩,⟨⟨Z482,Z3194,(R (R Z6714 u6 6) u70 70),Z482⟩,⟨Z1072,Z3886,(R Z7802 u108 108),Z1072⟩,⟨(R u91 Z1580 91),(R Z4860 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2475,Z5479,Z2475,Z2475⟩⟩,⟨⟨Z648,Z3297,(R (R Z6926 u6 6) u70 70),Z648⟩,⟨Z1203,Z4242,Z1203,Z1203⟩,⟨Z1818,Z5012,Z1818,Z1818⟩,⟨(R u116 Z2690 116),Z5703,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z781,Z3472,(R (R Z7011 u6 6) u70 70),Z781⟩,⟨Z1357,Z4598,Z1357,Z1357⟩,⟨(R u98 Z2148 98),Z5113,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2861,Z5852,Z2861,Z2861⟩⟩⟩,⟨⟨⟨Z181,(R u57 (R u27 Z3014 27) 57),Z6354,Z181⟩,⟨(R u27 Z945 27),Z3758,(R Z7469 u108 108),(R u27 Z945 27)⟩,⟨Z1515,(R Z4797 u8 8),Z1515,Z1515⟩,⟨(R (R Z2406 u39 39) u45 45),Z5338,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩⟩,⟨⟨Z511,Z3210,(R Z6740 u71 71),Z511⟩,⟨Z1104,(R Z4022 u8 8),Z1104,Z1104⟩,⟨Z1625,(R Z4887 u8 8),Z1625,Z1625⟩,⟨(R u121 Z2532 121),Z5535,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z687,Z3313,(R (R Z6945 u6 6) u70 70),Z687⟩,⟨Z1232,Z4330,Z1232,Z1232⟩,⟨(R u116 Z1863 116),Z5035,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u101 Z2742 101),Z5748,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z808,Z3536,(R (R Z7034 u6 6) u70 70),Z808⟩,⟨(R u91 Z1385 91),Z4682,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2217 u108 108),Z5151,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2889,(R (R Z6034 u6 6) u70 70),Z2889,Z2889⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u57 Z2916 57),(R (R Z6071 u6 6) u70 70),(R u65 Z28 65)⟩,⟨Z830,Z3593,(R Z7115 u71 71),Z830⟩,⟨(R u91 Z1421 91),(R Z4744 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2239,Z5181,Z2239,Z2239⟩⟩,⟨⟨Z398,(R u57 Z3112 57),Z6484,Z398⟩,⟨(R Z1012 u52 52),Z3822,Z7576,(R Z1012 u52 52)⟩,⟨Z1536,(R Z4821 u8 8),Z1536,Z1536⟩,⟨Z2438,Z5428,Z2438,Z2438⟩⟩,⟨⟨Z578,Z3265,(R (R (R (R Z6894 u6 6) u70 70) u71 71) u108 108),Z578⟩,⟨(R Z1147 u70 70),Z4122,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1651,Z4927,Z1651,Z1651⟩,⟨(R u98 Z2587 98),Z5601,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨Z724,Z3384,(R (R Z6969 u6 6) u70 70),Z724⟩,⟨Z1253,Z4442,Z1253,Z1253⟩,⟨(R (R Z2036 u8 8) u39 39),Z5074,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R Z2803 u102 102),Z5787,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u121 Z2941 121),(R (R Z6093 u6 6) u70 70),(R u1 Z90 1)⟩,⟨Z898,Z3645,Z7233,Z898⟩,⟨Z1476,(R Z4762 u8 8),Z1476,Z1476⟩,⟨(R u101 Z2322 101),Z5221,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3178,(R Z6645 u108 108),(R u65 Z450 65)⟩,⟨(R u116 Z1035 116),Z3868,(R Z7668 u108 108),(R u116 Z1035 116)⟩,⟨Z1552,(R Z4845 u8 8),Z1552,Z1552⟩,⟨Z2454,Z5457,Z2454,Z2454⟩⟩,⟨⟨(R Z613 u108 108),Z3281,(R (R Z6912 u6 6) u70 70),(R Z613 u108 108)⟩,⟨Z1181,Z4190,Z1181,Z1181⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z4965,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u116 Z2677 116),Z5665,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z757,Z3443,(R (R Z6989 u6 6) u70 70),Z757⟩,⟨Z1329,Z4534,Z1329,Z1329⟩,⟨(R u121 Z2093 121),Z5097,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2840,Z5820,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R u121 Z2973 121),Z6248,(R Z163 u8 8)⟩,⟨Z926,Z3729,Z7367,Z926⟩,⟨Z1503,(R Z4782 u8 8),Z1503,Z1503⟩,⟨(R Z2376 u102 102),Z5287,(R Z2376 u102 102),(R Z2376 u102 102)⟩⟩,⟨⟨Z488,Z3198,(R (R Z6718 u6 6) u70 70),Z488⟩,⟨Z1086,(R Z3974 u8 8),(R Z7818 u108 108),Z1086⟩,⟨(R u91 Z1590 91),(R Z4865 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2482 u108 108),Z5487,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z668,Z3301,(R (R Z6931 u6 6) u70 70),Z668⟩,⟨Z1210,Z4258,Z1210,Z1210⟩,⟨Z1836,Z5017,Z1836,Z1836⟩,⟨(R u116 Z2694 116),Z5709,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z789,Z3495,(R (R (R Z7016 u6 6) u70 70) u108 108),Z789⟩,⟨(R u27 Z1365 27),Z4626,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u98 Z2161 98),Z5129,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2868,Z5869,Z2868,Z2868⟩⟩⟩,⟨⟨⟨Z186,(R u121 (R u91 Z3040 91) 121),Z6382,Z186⟩,⟨(R u91 Z970 91),Z3776,Z7477,(R u91 Z970 91)⟩,⟨Z1519,(R Z4802 u8 8),Z1519,Z1519⟩,⟨Z2414,Z5381,Z2414,Z2414⟩⟩,⟨⟨(R u27 Z528 27),Z3233,Z6806,(R u27 Z528 27)⟩,⟨Z1113,(R Z4038 u8 8),Z1113,Z1113⟩,⟨Z1629,(R Z4896 u8 8),Z1629,Z1629⟩,⟨(R Z2563 u52 52),Z5547,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R Z697 u6 6),Z3317,(R (R Z6950 u6 6) u70 70),(R Z697 u6 6)⟩,⟨Z1236,Z4346,Z1236,Z1236⟩,⟨(R u101 Z1901 101),Z5051,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2753,Z5752,Z2753,Z2753⟩⟩,⟨⟨Z812,Z3550,(R (R Z7046 u71 71) u108 108),Z812⟩,⟨(R u91 Z1390 91),Z4710,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2222,Z5159,Z2222,Z2222⟩,⟨Z2893,(R (R Z6042 u6 6) u70 70),Z2893,Z2893⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u116 Z2898 116),(R (R Z6052 u6 6) u70 70),(R u1 Z9 1)⟩,⟨Z817,Z3569,(R Z7082 u71 71),Z817⟩,⟨(R u27 Z1395 27),Z4730,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2228,Z5168,Z2228,Z2228⟩⟩,⟨⟨Z191,(R Z3073 u52 52),Z6414,Z191⟩,⟨(R u91 Z980 91),Z3787,(R Z7539 u108 108),(R u91 Z980 91)⟩,⟨Z1525,(R Z4809 u8 8),Z1525,Z1525⟩,⟨Z2424,Z5389,Z2424,Z2424⟩⟩,⟨⟨(R u91 Z546 91),Z3245,Z6861,(R u91 Z546 91)⟩,⟨Z1126,Z4062,Z1126,Z1126⟩,⟨Z1636,(R Z4902 u8 8),Z1636,Z1636⟩,⟨(R u116 (R u98 Z2570 98) 116),Z5562,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩⟩,⟨⟨Z704,Z3331,(R (R Z6956 u6 6) u70 70),Z704⟩,⟨Z1241,Z4370,Z1241,Z1241⟩,⟨(R u38 (R u37 Z1908 37) 38),Z5058,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R u38 Z2769 38),Z5764,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z2929 57),(R (R (R Z6076 u6 6) u70 70) u108 108),(R u1 Z37 1)⟩,⟨(R u65 Z862 65),Z3604,(R (R Z7156 u71 71) u108 108),(R u65 Z862 65)⟩,⟨(R u91 Z1426 91),(R Z4751 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2245,Z5188,Z2245,Z2245⟩⟩,⟨⟨(R (R Z403 u70 70) u71 71),(R u121 Z3138 121),Z6592,(R (R Z403 u70 70) u71 71)⟩,⟨(R u116 Z1019 116),Z3830,Z7632,(R u116 Z1019 116)⟩,⟨Z1541,(R Z4826 u8 8),Z1541,Z1541⟩,⟨Z2443,Z5435,Z2443,Z2443⟩⟩,⟨⟨Z588,Z3270,(R (R (R Z6900 u6 6) u70 70) u71 71),Z588⟩,⟨Z1155,Z4142,Z1155,Z1155⟩,⟨Z1656,Z4937,Z1656,Z1656⟩,⟨(R u116 Z2621 116),Z5615,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z732,Z3412,(R (R (R Z6975 u6 6) u70 70) u108 108),Z732⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4486,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2054,Z5085,Z2054,Z2054⟩,⟨Z2813,Z5799,Z2813,Z2813⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2946,(R (R Z6100 u6 6) u70 70),(R u1 Z101 1)⟩,⟨Z908,Z3689,Z7292,Z908⟩,⟨Z1487,(R Z4767 u8 8),Z1487,Z1487⟩,⟨Z2345,Z5261,Z2345,Z2345⟩⟩,⟨⟨Z469,Z3183,Z6684,Z469⟩,⟨(R Z1063 u5 5),Z3877,Z7782,(R Z1063 u5 5)⟩,⟨(R u27 Z1560 27),(R Z4851 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2461,Z5466,Z2461,Z2461⟩⟩,⟨⟨Z618,Z3288,(R (R Z6918 u6 6) u70 70),Z618⟩,⟨Z1196,Z4210,Z1196,Z1196⟩,⟨(R (R Z1791 u33 33) u39 39),Z4981,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u116 Z2683 116),Z5677,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z773,Z3452,(R (R Z7003 u6 6) u70 70),Z773⟩,⟨Z1350,Z4562,Z1350,Z1350⟩,⟨(R Z2112 u97 97),Z5103,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2853,Z5837,Z2853,Z2853⟩⟩⟩,⟨⟨⟨Z172,(R u121 Z2978 121),Z6284,Z172⟩,⟨Z931,Z3749,Z7389,Z931⟩,⟨Z1508,(R Z4787 u8 8),Z1508,Z1508⟩,⟨Z2382,Z5305,Z2382,Z2382⟩⟩,⟨⟨Z504,Z3203,(R (R (R Z6724 u6 6) u70 70) u108 108),Z504⟩,⟨Z1094,(R Z3994 u8 8),Z7836,Z1094⟩,⟨(R u91 Z1598 91),(R Z4876 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2487 u108 108),Z5504,(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨Z674,Z3306,(R (R Z6937 u6 6) u70 70),Z674⟩,⟨(R Z1222 u8 8),Z4298,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u98 Z1848 98),Z5022,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u116 Z2699 116),Z5728,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R Z799 u8 8),Z3515,(R (R Z7022 u6 6) u70 70),(R Z799 u8 8)⟩,⟨(R u91 Z1378 91),Z4654,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2172,Z5136,Z2172,Z2172⟩,⟨Z2879,(R (R Z5955 u6 6) u70 70),Z2879,Z2879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u116 Z2902 116),(R (R Z6056 u6 6) u70 70),(R u65 Z19 65)⟩,⟨Z821,Z3575,(R (R Z7100 u71 71) u108 108),Z821⟩,⟨(R u27 Z1399 27),(R Z4736 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2232,Z5174,Z2232,Z2232⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),(R Z3077 u52 52),Z6442,(R u101 (R u65 Z239 65) 101)⟩,⟨Z992,Z3811,(R Z7546 u108 108),Z992⟩,⟨Z1529,(R Z4813 u8 8),Z1529,Z1529⟩,⟨Z2431,Z5417,Z2431,Z2431⟩⟩,⟨⟨(R u91 Z555 91),Z3257,(R (R (R Z6886 u6 6) u70 70) u71 71),(R u91 Z555 91)⟩,⟨Z1134,Z4090,Z1134,Z1134⟩,⟨Z1643,Z4908,Z1643,Z1643⟩,⟨(R u116 Z2578 116),Z5579,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z713,Z3351,(R (R Z6960 u6 6) u70 70),Z713⟩,⟨Z1246,Z4398,Z1246,Z1246⟩,⟨(R u101 Z1987 101),Z5066,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2784,Z5771,Z2784,Z2784⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z2933 121),(R (R Z6080 u6 6) u70 70),(R u65 Z64 65)⟩,⟨Z878,Z3616,Z7182,Z878⟩,⟨(R u91 Z1430 91),(R Z4755 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2307 101),Z5192,(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨(R u1 Z408 1),(R u121 Z3149 121),(R Z6602 u108 108),(R u1 Z408 1)⟩,⟨Z1027,Z3859,(R Z7653 u108 108),Z1027⟩,⟨Z1545,(R Z4834 u8 8),Z1545,Z1545⟩,⟨Z2447,Z5441,Z2447,Z2447⟩⟩,⟨⟨Z593,Z3274,(R (R Z6904 u6 6) u70 70),Z593⟩,⟨Z1164,Z4162,Z1164,Z1164⟩,⟨(R u98 Z1753 98),Z4955,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u116 Z2630 116),Z5628,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z738,Z3418,(R (R Z6980 u6 6) u70 70),Z738⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4506,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2058 u102 102),Z5089,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R (R Z2829 u39 39) u53 53),Z5811,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u57 Z2950 57),(R Z6138 u71 71),(R u65 Z129 65)⟩,⟨Z914,Z3708,Z7331,Z914⟩,⟨Z1495,(R Z4772 u8 8),Z1495,Z1495⟩,⟨Z2361,Z5273,Z2361,Z2361⟩⟩,⟨⟨Z478,Z3188,Z6706,Z478⟩,⟨(R (R Z1068 u5 5) u53 53),Z3882,(R Z7797 u108 108),(R (R Z1068 u5 5) u53 53)⟩,⟨(R u27 Z1570 27),(R Z4856 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2469,Z5476,Z2469,Z2469⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3294,(R (R Z6923 u6 6) u70 70),(R (R Z643 u5 5) u45 45)⟩,⟨(R Z1200 u71 71),Z4226,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R Z1814 u97 97),Z4992,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u116 Z2687 116),Z5689,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z777,Z3469,(R (R Z7008 u6 6) u70 70),Z777⟩,⟨Z1354,Z4582,Z1354,Z1354⟩,⟨(R Z2138 u34 34),Z5110,(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨Z2857,Z5849,Z2857,Z2857⟩⟩⟩,⟨⟨⟨Z176,(R u121 Z2982 121),(R Z6321 u108 108),Z176⟩,⟨Z935,Z3755,Z7439,Z935⟩,⟨Z1512,(R Z4793 u8 8),Z1512,Z1512⟩,⟨Z2401,Z5318,Z2401,Z2401⟩⟩,⟨⟨Z508,Z3207,(R (R Z6729 u6 6) u70 70),Z508⟩,⟨Z1099,(R Z4010 u8 8),Z1099,Z1099⟩,⟨Z1620,(R Z4884 u8 8),Z1620,Z1620⟩,⟨(R u121 Z2523 121),Z5510,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z681,Z3310,(R (R Z6941 u6 6) u70 70),Z681⟩,⟨Z1229,Z4318,Z1229,Z1229⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5029,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u101 Z2736 101),Z5736,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z804,Z3524,(R (R Z7028 u6 6) u70 70),Z804⟩,⟨(R u91 Z1382 91),Z4670,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2193,Z5141,Z2193,Z2193⟩,⟨(R u116 Z2886 116),Z6027,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2909,(R (R Z6068 u6 6) u70 70),(R u65 Z24 65)⟩,⟨Z826,Z3586,(R (R Z7111 u71 71) u108 108),Z826⟩,⟨(R u27 Z1403 27),(R Z4741 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2236,Z5178,Z2236,Z2236⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R Z3101 u108 108),Z6464,(R (R Z326 u5 5) u39 39)⟩,⟨Z1003,Z3817,(R Z7571 u108 108),Z1003⟩,⟨Z1533,(R Z4818 u8 8),Z1533,Z1533⟩,⟨Z2435,Z5423,Z2435,Z2435⟩⟩,⟨⟨Z565,Z3262,(R (R (R Z6890 u6 6) u70 70) u71 71),Z565⟩,⟨(R Z1144 u70 70),Z4110,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1648,Z4919,Z1648,Z1648⟩,⟨(R u116 (R u98 Z2583 98) 116),Z5586,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩⟩,⟨⟨(R Z721 u70 70),Z3357,(R (R Z6965 u6 6) u70 70),(R Z721 u70 70)⟩,⟨Z1250,Z4414,Z1250,Z1250⟩,⟨Z2011,Z5071,Z2011,Z2011⟩,⟨Z2797,Z5782,Z2797,Z2797⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R u121 Z2937 121),(R (R Z6090 u6 6) u70 70),(R u98 (R u65 Z71 65) 98)⟩,⟨Z894,Z3620,Z7227,Z894⟩,⟨Z1469,(R Z4759 u8 8),Z1469,Z1469⟩,⟨(R u101 Z2316 101),Z5214,(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩,⟨⟨(R u65 Z437 65),Z3172,Z6618,(R u65 Z437 65)⟩,⟨Z1032,Z3863,Z7664,Z1032⟩,⟨Z1549,(R Z4841 u8 8),Z1549,Z1549⟩,⟨Z2451,Z5454,Z2451,Z2451⟩⟩,⟨⟨Z605,Z3278,(R (R Z6909 u6 6) u70 70),Z605⟩,⟨Z1175,Z4178,Z1175,Z1175⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z4962,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u116 Z2674 116),Z5647,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z751,Z3434,(R (R (R Z6985 u6 6) u70 70) u108 108),Z751⟩,⟨Z1324,Z4522,Z1324,Z1324⟩,⟨(R Z2063 u102 102),Z5093,(R Z2063 u102 102),(R Z2063 u102 102)⟩,⟨Z2836,Z5815,Z2836,Z2836⟩⟩⟩,⟨⟨⟨Z149,(R u57 Z2954 57),(R Z6162 u71 71),Z149⟩,⟨Z922,Z3724,(R Z7346 u108 108),Z922⟩,⟨Z1500,(R Z4777 u8 8),Z1500,Z1500⟩,⟨Z2368,Z5282,Z2368,Z2368⟩⟩,⟨⟨Z483,Z3195,(R (R Z6715 u6 6) u70 70),Z483⟩,⟨Z1073,Z3887,Z7803,Z1073⟩,⟨(R u91 Z1584 91),(R Z4861 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2476,Z5480,Z2476,Z2476⟩⟩,⟨⟨Z660,Z3298,(R (R Z6927 u6 6) u70 70),Z660⟩,⟨Z1205,Z4246,Z1205,Z1205⟩,⟨Z1823,Z5013,Z1823,Z1823⟩,⟨(R u116 Z2691 116),Z5704,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z783,Z3475,(R (R Z7013 u6 6) u70 70),Z783⟩,⟨Z1358,Z4610,Z1358,Z1358⟩,⟨Z2150,Z5114,Z2150,Z2150⟩,⟨Z2862,Z5864,Z2862,Z2862⟩⟩⟩,⟨⟨⟨Z182,(R u57 (R u27 Z3015 27) 57),Z6366,Z182⟩,⟨(R u27 Z954 27),Z3760,(R Z7472 u108 108),(R u27 Z954 27)⟩,⟨Z1516,(R Z4799 u8 8),Z1516,Z1516⟩,⟨(R Z2407 u39 39),Z5348,(R Z2407 u39 39),(R Z2407 u39 39)⟩⟩,⟨⟨Z512,Z3211,Z6753,Z512⟩,⟨Z1106,(R Z4026 u8 8),Z1106,Z1106⟩,⟨Z1626,(R Z4888 u8 8),Z1626,Z1626⟩,⟨(R Z2537 u97 97),Z5538,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z690,Z3314,(R (R Z6946 u6 6) u70 70),Z690⟩,⟨Z1233,Z4334,Z1233,Z1233⟩,⟨(R u101 Z1895 101),Z5038,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2745 101),Z5749,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z809,Z3545,(R (R Z7035 u6 6) u70 70),Z809⟩,⟨(R u91 Z1387 91),Z4686,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2219 u108 108),Z5153,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u116 Z2890 116),(R (R Z6036 u6 6) u70 70),(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u57 Z2917 57),(R (R Z6072 u6 6) u70 70),(R u65 Z29 65)⟩,⟨(R u1 Z833 1),Z3596,(R Z7127 u71 71),(R u1 Z833 1)⟩,⟨(R u91 Z1422 91),(R Z4745 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2240,Z5182,Z2240,Z2240⟩⟩,⟨⟨Z399,(R u57 Z3118 57),Z6486,Z399⟩,⟨(R Z1013 u52 52),Z3823,Z7585,(R Z1013 u52 52)⟩,⟨Z1537,(R Z4822 u8 8),Z1537,Z1537⟩,⟨Z2439,Z5430,Z2439,Z2439⟩⟩,⟨⟨Z579,Z3266,(R (R (R Z6895 u6 6) u70 70) u71 71),Z579⟩,⟨Z1148,Z4126,Z1148,Z1148⟩,⟨Z1652,Z4929,Z1652,Z1652⟩,⟨Z2594,Z5604,Z2594,Z2594⟩⟩,⟨⟨Z726,Z3385,(R (R Z6970 u6 6) u70 70),Z726⟩,⟨Z1254,Z4446,Z1254,Z1254⟩,⟨Z2044,Z5076,Z2044,Z2044⟩,⟨(R Z2804 u102 102),Z5788,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u121 Z2942 121),(R (R Z6094 u6 6) u70 70),(R u1 Z91 1)⟩,⟨Z901,Z3647,Z7239,Z901⟩,⟨Z1477,(R Z4763 u8 8),Z1477,Z1477⟩,⟨Z2325,Z5228,Z2325,Z2325⟩⟩,⟨⟨Z455,Z3179,(R Z6649 u108 108),Z455⟩,⟨Z1036,Z3873,(R Z7671 u108 108),Z1036⟩,⟨Z1553,(R Z4846 u8 8),Z1553,Z1553⟩,⟨Z2455,Z5460,Z2455,Z2455⟩⟩,⟨⟨(R Z614 u108 108),Z3282,(R (R Z6914 u6 6) u70 70),(R Z614 u108 108)⟩,⟨Z1183,Z4194,Z1183,Z1183⟩,⟨Z1765,Z4971,Z1765,Z1765⟩,⟨(R u116 Z2678 116),Z5668,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z760,Z3445,(R (R Z6990 u6 6) u70 70),Z760⟩,⟨Z1330,Z4538,Z1330,Z1330⟩,⟨(R u121 Z2096 121),Z5098,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2841,Z5822,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R u121 Z2974 121),Z6258,(R Z164 u8 8)⟩,⟨Z927,Z3742,Z7372,Z927⟩,⟨Z1504,(R Z4783 u8 8),Z1504,Z1504⟩,⟨(R Z2377 u102 102),Z5288,(R Z2377 u102 102),(R Z2377 u102 102)⟩⟩,⟨⟨Z497,Z3199,(R (R Z6719 u6 6) u70 70),Z497⟩,⟨Z1089,(R Z3978 u8 8),(R Z7821 u108 108),Z1089⟩,⟨(R u91 Z1591 91),(R Z4867 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2483 u108 108),Z5490,(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨Z669,Z3302,(R (R Z6932 u6 6) u70 70),Z669⟩,⟨Z1212,Z4266,Z1212,Z1212⟩,⟨(R (R Z1842 u34 34) u52 52),Z5018,(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R u116 Z2695 116),Z5710,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z790,Z3508,(R (R (R Z7017 u6 6) u70 70) u108 108),Z790⟩,⟨(R u27 Z1371 27),Z4634,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2162,Z5131,Z2162,Z2162⟩,⟨Z2869,Z5870,Z2869,Z2869⟩⟩⟩,⟨⟨⟨Z187,(R u121 (R u91 Z3041 91) 121),Z6390,Z187⟩,⟨(R u91 Z971 91),Z3778,Z7489,(R u91 Z971 91)⟩,⟨Z1520,(R Z4803 u8 8),Z1520,Z1520⟩,⟨Z2415,Z5385,Z2415,Z2415⟩⟩,⟨⟨(R u27 Z531 27),Z3234,Z6821,(R u27 Z531 27)⟩,⟨Z1117,(R Z4042 u8 8),Z1117,Z1117⟩,⟨Z1630,(R Z4898 u8 8),Z1630,Z1630⟩,⟨(R (R Z2564 u34 34) u52 52),Z5550,(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩⟩,⟨⟨Z698,Z3319,(R (R Z6951 u6 6) u70 70),Z698⟩,⟨Z1237,Z4354,Z1237,Z1237⟩,⟨(R u101 Z1902 101),Z5052,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2764,Z5757,Z2764,Z2764⟩⟩,⟨⟨Z813,Z3563,(R Z7056 u71 71),Z813⟩,⟨(R u91 Z1391 91),Z4714,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2224,Z5161,Z2224,Z2224⟩,⟨Z2894,(R (R Z6044 u6 6) u70 70),Z2894,Z2894⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43055 ok43055)
