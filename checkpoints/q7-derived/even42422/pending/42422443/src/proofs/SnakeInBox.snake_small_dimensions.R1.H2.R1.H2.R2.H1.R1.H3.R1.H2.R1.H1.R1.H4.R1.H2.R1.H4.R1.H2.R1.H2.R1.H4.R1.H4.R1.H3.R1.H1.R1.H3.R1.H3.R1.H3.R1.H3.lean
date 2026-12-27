import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s17169 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 13289021510) (lf 286727) (lf 286727)) (node (lf 33539064504349) (lf 10737975328) (lf 33539064504349) (lf 33539064504349)) (lf 9150634525732254580904) (lf 3277149)) (node (node (lf 51129505521691) (lf 1044931877552914444) (lf 51129505521691) (lf 51129505521691)) (node (lf 1630279) (lf 8560289146082511536176) (lf 1630279) (lf 1630279)) (lf 70926083956785) (lf 9371720695450234617886)) (node (node (lf 15503532199) (lf 720654008121032718) (lf 15503532199) (lf 15503532199)) (lf 46734814781461) (lf 17114833147) (lf 9150666030031676768320)) (node (node (lf 106114751766697) (lf 10334978068) (lf 106114751766697) (lf 106114751766697)) (lf 70925010329633) (lf 9482770506747171700928) (lf 1112492471583473678))) (node (node (node (lf 1171471) (lf 78066667864076) (lf 1171471) (lf 1171471)) (node (lf 139100905906333) (lf 96762392346660) (lf 139100905906333) (lf 139100905906333)) (lf 110016824881924623630630956) (lf 3162479)) (node (node (lf 121506840682651) (lf 130849266237452) (lf 121506840682651) (lf 121506840682651)) (node (lf 745551) (lf 655428) (lf 745551) (lf 745551)) (lf 2023669) (lf 9150666016837537234984)) (node (node (lf 12483674284) (lf 990869989521391630) (lf 12483674284) (lf 12483674284)) (lf 14832853203) (lf 141304224653533) (lf 9298185951520720978006)) (node (node (lf 33538661720085) (lf 557076) (lf 33538661720085) (lf 33538661720085)) (lf 59930430971941) (lf 3162383) (lf 96760446189588))) (node (node (node (lf 5436088333) (lf 108856348934156) (lf 5436088333) (lf 5436088333)) (node (lf 12819226783) (lf 130849266335780) (lf 12819226783) (lf 12819226783)) (lf 110621361578709332567834702) (lf 3309953)) (node (node (lf 122606352326799) (lf 14764703756) (lf 122606352326799) (lf 122606352326799)) (node (lf 7315497029) (lf 129755660517446) (lf 7315497029) (lf 7315497029)) (lf 2007157) (lf 8855446056262632734764)) (node (node (lf 15906250925) (lf 78070694838286) (lf 15906250925) (lf 15906250925)) (lf 139103322218653) (lf 9445881521099734106334) (lf 9372081032898448162936)) (node (node (lf 1466519) (lf 720660608143589402) (lf 1466519) (lf 1466519)) (lf 131407143526599) (lf 3457321) (lf 96760446189604))) (node (node (node (lf 1261038684137005078) (lf 1071944679626637324) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 141300197728433) (lf 108863462883376) (lf 141300197728433) (lf 141300197728433)) (lf 62129856946281) (lf 7379508363183486566428)) (node (node (lf 123708011454621) (lf 693632409685622798) (lf 123708011454621) (lf 123708011454621)) (node (lf 6375989263) (lf 1071984262045827152) (lf 6375989263) (lf 6375989263)) (lf 974951) (lf 9298059832039456702516)) (node (node (lf 16040452263) (lf 1071934784022380558) (lf 16040452263) (lf 16040452263)) (lf 105785658228184424664121374) (lf 70926889590849) (lf 120958292295692)) (node (node (lf 12953526441) (lf 1071941381092147226) (lf 12953526441) (lf 12953526441)) (lf 66528037642313) (lf 3293509) (lf 96762392371248)))) (node (node (node (node (lf 4764852231) (lf 120952453726259) (lf 4764852231) (lf 4764852231)) (node (lf 35738221977629) (lf 1044923081460154400) (lf 35738221977629) (lf 35738221977629)) (lf 7449976939) (lf 3211615)) (node (node (lf 51129237069837) (lf 891816085010481164) (lf 51129237069837) (lf 51129237069837)) (node (lf 117661570236615) (lf 999902477678051388) (lf 117661570236615) (lf 117661570236615)) (lf 132507192074417) (lf 9298185920734395400222)) (node (node (lf 57727649128485) (lf 720654011073822734) (lf 57727649128485) (lf 57727649128485)) (lf 16376307922) (lf 17114816699) (lf 9372062987713613070400)) (node (node (lf 8855301943827497320616) (lf 96760244764692) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 123710025212065) (lf 9482761497348356702400) (lf 98415820800014))) (node (node (node (lf 113811198828687) (lf 78069889089548) (lf 113811198828687) (lf 113811198828687)) (node (lf 9298023808194401632412) (lf 12616957988) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 110016824881924623227781164) (lf 3391859)) (node (node (lf 52229017165851) (lf 990900775847247884) (lf 52229017165851) (lf 52229017165851)) (node (lf 1695949) (lf 140746078945348) (lf 1695949) (lf 1695949)) (lf 2007219) (lf 8412526040109193527340)) (node (node (lf 15704998062) (lf 1152999578522648590) (lf 15704998062) (lf 15704998062)) (lf 1810525) (lf 139104127525053) (lf 9298240000213807661152)) (node (node (lf 134152768102578) (lf 655380) (lf 134152768102578) (lf 134152768102578)) (lf 134706081112293) (lf 3293461) (lf 16576544788))) (node (node (node (lf 46732801155093) (lf 127550328307724) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738221944865) (lf 15838576676) (lf 35738221944865) (lf 35738221944865)) (lf 140203907735787) (lf 6346391613663047041048)) (node (node (lf 8191210140077751713934) (lf 15972810764) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7315496973) (lf 8707908146763358076998) (lf 7315496973) (lf 7315496973)) (lf 7852564565) (lf 9150666019036560490540)) (node (node (lf 1433647) (lf 1044913185855406094) (lf 1433647) (lf 1433647)) (lf 9298167940976811278492) (lf 9408965512754617893054) (lf 135800021008396)) (node (node (lf 9076653869361316282518) (lf 792718202181648410) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1908841) (lf 3473717) (lf 135802974158884))) (node (node (node (lf 85231410240267290920763402) (lf 108856349065228) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197630113) (lf 990888681219424304) (lf 141300197630113) (lf 141300197630113)) (lf 70926084202601) (lf 8412616103305648078876)) (node (node (lf 1008911880453079196) (lf 846754799297921038) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13893165199) (lf 129757136912476) (lf 13893165199) (lf 13893165199)) (lf 2023655) (lf 9372026952319524274228)) (node (node (lf 131403384938639) (lf 127552879132686) (lf 131403384938639) (lf 131403384938639)) (lf 140202699612375) (lf 70926621089889) (lf 135805658841100)) (node (node (lf 16711622809) (lf 87966299226144) (lf 16711622809) (lf 16711622809)) (lf 108807456308923179341512744) (lf 3293511) (lf 16577331248)))) (node (node (node (node (lf 1646761) (lf 130849266335795) (lf 1646761) (lf 1646761)) (node (lf 68723570810909) (lf 127554087092256) (lf 68723570810909) (lf 68723570810909)) (lf 1941739) (lf 3490145)) (node (node (lf 33537319477261) (lf 1044938474622779404) (lf 33537319477261) (lf 33537319477261)) (node (lf 1646665) (lf 12617121852) (lf 1646665) (lf 1646665)) (lf 141303419347121) (lf 9371810772940340330536)) (node (node (lf 11879653543) (lf 8707583856803861233678) (lf 11879653543) (lf 11879653543)) (lf 1108003719927611542) (lf 70926889492573) (lf 8412679177889687191624)) (node (node (lf 1080969475564863656) (lf 140746078584852) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1153045214564941984) (lf 3514795) (lf 990890333842407438))) (node (node (node (lf 113261375897743) (lf 999877188910170124) (lf 113261375897743) (lf 113261375897743)) (node (lf 8523341855) (lf 120952453627940) (lf 8523341855) (lf 8523341855)) (lf 9298240007368016167116) (lf 3449251)) (node (node (lf 86441664369572614550765582) (lf 1153030364848504844) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1925327) (lf 1071986461069115460) (lf 1925327) (lf 1925327)) (lf 2023603) (lf 7822284272944942678060)) (node (node (lf 59926672416805) (lf 96766553096206) (lf 59926672416805) (lf 59926672416805)) (lf 105181121531399715726983244) (lf 9445872510601273245884) (lf 9372081019704308629600)) (node (node (lf 417831) (lf 129749620490260) (lf 417831) (lf 417831)) (lf 134156258156770) (lf 3195163) (lf 84667764465690))) (node (node (node (lf 1237015) (lf 84667764260876) (lf 1237015) (lf 1237015)) (node (lf 96718788228421268019740704) (lf 1071978764487606308) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 140203907735727) (lf 9150359763266782461976)) (node (node (lf 88521357631641) (lf 1071977664975962124) (lf 88521357631641) (lf 88521357631641)) (node (lf 5436465223) (lf 15838576720) (lf 5436465223) (lf 5436465223)) (lf 16712114389) (lf 9298185929530488422446)) (node (node (lf 11879702671) (lf 891790796914212878) (lf 11879702671) (lf 11879702671)) (lf 53332690034775) (lf 70927023841345) (lf 103366105989132)) (node (node (lf 8120639541) (lf 891797393312874522) (lf 8120639541) (lf 8120639541)) (lf 66527500754985) (lf 3326269) (lf 2023460))) (node (node (node (lf 102265185861787) (lf 127550328438796) (lf 102265185861787) (lf 102265185861787)) (node (lf 9445602263833815416992) (lf 1071953475720052784) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 62129856716849) (lf 9371954881531346681884)) (node (node (lf 55528894308389) (lf 1044913185855012878) (lf 55528894308389) (lf 55528894308389)) (node (lf 1071978770998018190) (lf 140753461313646) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 13872496543863466164280) (lf 9372026955618059157562)) (node (node (lf 4362477615) (lf 8191345238716696985614) (lf 4362477615) (lf 4362477615)) (lf 8265145767599913156766) (lf 116061638510497148659695712) (lf 720654009127665678)) (node (node (lf 12819341499) (lf 792721499911225376) (lf 12819341499) (lf 12819341499)) (lf 128108608659657) (lf 3293515) (lf 108863664209988)))) (node (node (node (node (lf 122891) (lf 15570722920) (lf 122891) (lf 122891)) (node (lf 106115557187757) (lf 8781695102167609573408) (lf 106115557187757) (lf 106115557187757)) (lf 68726792478821) (lf 3195245)) (node (node (lf 51129237020685) (lf 557068) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729796874309) (lf 108857020432452) (lf 57729796874309) (lf 57729796874309)) (lf 1153054011731837104) (lf 8486529186987256873000)) (node (node (lf 15637815465) (lf 846754799298052110) (lf 15637815465) (lf 15637815465)) (lf 6241869851) (lf 114852675792889672658288700) (lf 9298185943824139583560)) (node (node (lf 417811) (lf 103358656905236) (lf 417811) (lf 417811)) (lf 128658297356515) (lf 3244301) (lf 1062947927880466446))) (node (node (node (lf 3288604687) (lf 1152999578522468364) (lf 3288604687) (lf 3288604687)) (node (lf 17114341567) (lf 120952453726244) (lf 17114341567) (lf 17114341567)) (lf 9298226494919463764140) (lf 3219847)) (node (node (lf 122606352326811) (lf 127550328799244) (lf 122606352326811) (lf 122606352326811)) (node (lf 6241787981) (lf 1071965570347958342) (lf 6241787981) (lf 6241787981)) (lf 1859795) (lf 8855392013067104190508)) (node (node (lf 59927477723173) (lf 846754800640425998) (lf 59927477723173) (lf 59927477723173)) (lf 139103322218715) (lf 141304358887615) (lf 9372081021903331885156)) (node (node (lf 1515687) (lf 1153042459476590612) (lf 1515687) (lf 1515687)) (lf 131407277777123) (lf 3490079) (lf 806241101060374560))) (node (node (node (lf 14429659287) (lf 87965493886988) (lf 14429659287) (lf 14429659287)) (node (lf 141300197744817) (lf 891809487940780080) (lf 141300197744817) (lf 141300197744817)) (lf 9372026984762365821102) (lf 7379454319987958022172)) (node (node (lf 123705863954585) (lf 1062977062656868364) (lf 123705863954585) (lf 123705863954585)) (node (lf 6375989319) (lf 1071977664975962192) (lf 6375989319) (lf 6375989319)) (lf 16443547829) (lf 8855274923874838855732)) (node (node (lf 105015240155279) (lf 990869989521752078) (lf 105015240155279) (lf 105015240155279)) (lf 52232909938719) (lf 70927023743073) (lf 417804)) (node (node (lf 12953526453) (lf 108861986488346) (lf 12953526453) (lf 12953526453)) (lf 62129454227497) (lf 3178821) (lf 140754065293348))) (node (node (node (lf 119859250970779) (lf 96761587040268) (lf 119859250970779) (lf 119859250970779)) (node (lf 11953868503918762827842) (lf 129754184122416) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 62129722499121) (lf 7822194193255813709854)) (node (node (lf 10773348927599370608674) (lf 6936669404126758780942) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 5839167571) (lf 1153058410315284664) (lf 9298167925027583557696)) (node (node (lf 91882494649641645491191848) (lf 9445777878926756741134) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 70925010329693) (lf 141304224751857) (lf 792711603165724686)) (node (node (lf 1548349) (lf 8781442900588476366880) (lf 1548349) (lf 1548349)) (lf 132506789388457) (lf 3293521) (lf 2023492))))) (node (node (node (node (node (lf 286739) (lf 655411) (lf 286739) (lf 286739)) (node (lf 68723570860085) (lf 1071944679626932256) (lf 68723570860085) (lf 68723570860085)) (lf 9150666052579047833768) (lf 3293533)) (node (node (lf 15944730714125) (lf 1062946276330831884) (lf 15944730714125) (lf 15944730714125)) (node (lf 98530627489893313900199942) (lf 8781695110963702595632) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 141303419363565) (lf 8855301933377975222302)) (node (node (lf 15503581351) (lf 6493974567954688507918) (lf 15503581351) (lf 15503581351)) (lf 51132995510293) (lf 16980598971) (lf 9298239982621621616704)) (node (node (lf 132503030833321) (lf 87966299193364) (lf 132503030833321) (lf 132503030833321)) (lf 70925010313297) (lf 9482770506747171569856) (lf 98415820701710))) (node (node (node (lf 2080497671) (lf 78067741605900) (lf 2080497671) (lf 2080497671)) (node (lf 7084401006900703232156) (lf 11811553316) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 110016382146554406048989228) (lf 3285391)) (node (node (lf 121508719730843) (lf 140746078846988) (lf 121508719730843) (lf 121508719730843)) (node (lf 876623) (lf 120952453726276) (lf 876623) (lf 876623)) (lf 2056437) (lf 9372026945722454507560)) (node (node (lf 15704899756) (lf 1044913185855143950) (lf 15704899756) (lf 15704899756)) (lf 16846135515) (lf 141304224653501) (lf 9150621006130030886998)) (node (node (lf 93091568007182266614972436) (lf 130849266237460) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 57731139018789) (lf 3178773) (lf 12013043732))) (node (node (node (lf 5436219405) (lf 5368872972) (lf 5436219405) (lf 5436219405)) (node (lf 17114325167) (lf 140746078945316) (lf 17114325167) (lf 17114325167)) (lf 110620845065368920025317422) (lf 1026930672914726923)) (node (node (lf 122608365609119) (lf 14898937868) (lf 122608365609119) (lf 122608365609119)) (node (lf 5167947789) (lf 130855172161606) (lf 5167947789) (lf 5167947789)) (lf 8121131093) (lf 9150593961442522431532)) (node (node (lf 15906349229) (lf 9530015758) (lf 15906349229) (lf 15906349229)) (lf 9298167940976811344076) (lf 9445881521099734106302) (lf 98415820259340)) (node (node (lf 1564823) (lf 87971265249306) (lf 1564823) (lf 1564823)) (lf 131407143297191) (lf 3506473) (lf 98418102239268))) (node (node (node (lf 10805780631) (lf 96760244764684) (lf 10805780631) (lf 10805780631)) (node (lf 141300197728417) (lf 8191246178216592326704) (lf 141300197728417) (lf 141300197728417)) (lf 70926084202605) (lf 8855247889082935050268)) (node (node (lf 864779649745649816) (lf 720654007852498958) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 7449731087) (lf 1153049056546455632) (lf 7449731087) (lf 7449731087)) (lf 974935) (lf 8855392017465150701620)) (node (node (lf 12819226767) (lf 1152999578523009038) (lf 12819226767) (lf 12819226767)) (lf 123710025195735) (lf 70926889525345) (lf 127555362160652)) (node (node (lf 12953526425) (lf 9445777885523826507802) (lf 12953526425) (lf 12953526425)) (lf 66528037642281) (lf 3342661) (lf 98418102501424)))) (node (node (node (node (lf 9666409167489918418951) (lf 120958292295760) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 68723839311925) (lf 1062937480238071840) (lf 68723839311925) (lf 68723839311925)) (lf 7449960547) (lf 3277151)) (node (node (lf 51131384569883) (lf 12616957964) (lf 51131384569883) (lf 51131384569883)) (node (lf 126457663258823) (lf 1044938474622844988) (lf 126457663258823) (lf 126457663258823)) (lf 141303419363505) (lf 9298239963929923944478)) (node (node (lf 57728185999397) (lf 87970459942926) (lf 57728185999397) (lf 57728185999397)) (lf 16376365269) (lf 16846119099) (lf 9372081002112122585152)) (node (node (lf 1080961229026328744) (lf 5369004052) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 141302345490593) (lf 3162371) (lf 12013649934))) (node (node (node (lf 11678236815) (lf 78070694395916) (lf 11678236815) (lf 11678236815)) (node (lf 9298023808193998979228) (lf 999902477677985828) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 139104396091627) (lf 3252619)) (node (node (lf 52229017165839) (lf 999907975236206604) (lf 52229017165839) (lf 52229017165839)) (node (lf 1794253) (lf 15838576708) (lf 1794253) (lf 1794253)) (lf 2056439) (lf 8855247897879028072492)) (node (node (lf 1417261) (lf 6936768483318561112078) (lf 1417261) (lf 1417261)) (lf 68725987057755) (lf 9445872513900345131228) (lf 9372026976508780085344)) (node (node (lf 134153036538034) (lf 120952453726228) (lf 134153036538034) (lf 134153036538034)) (lf 1099008067021611234) (lf 3408153) (lf 135805524606996))) (node (node (node (lf 10182836931263069331474) (lf 130849265844236) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 70922862567473) (lf 15972810788) (lf 70922862567473) (lf 70922862567473)) (lf 140203907735783) (lf 6641602569237720039448)) (node (node (lf 1318945) (lf 17180917772) (lf 1318945) (lf 1318945)) (node (lf 15906611405) (lf 14764703824) (lf 15906611405) (lf 15906611405)) (lf 7852433461) (lf 9372026947921477763116)) (node (node (lf 11142328850567662002190) (lf 1062927584633323534) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 9298154428528259072156) (lf 2105473) (lf 98417028366348)) (node (node (lf 1515577) (lf 96767358402586) (lf 1515577) (lf 1515577)) (lf 66527500755045) (lf 3359035) (lf 12013142052))) (node (node (node (lf 85232590831888008332066826) (lf 5369004044) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602264933595545776) (lf 999895880608383024) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 62129856913489) (lf 9150485866255372320796)) (node (node (lf 1008911880453079192) (lf 78070694445070) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 16040845519) (lf 140752253354076) (lf 16040845519) (lf 16040845519)) (lf 2023639) (lf 8855301948771138011194)) (node (node (lf 8781505959783715618958) (lf 129751902421006) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 122610245099679) (lf 70926621089857) (lf 140754065293324)) (node (node (lf 9150449853405299277976) (lf 10737713184) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 108807751488355205353373736) (lf 3162443) (lf 990888681219186736)))) (node (node (node (node (lf 13490266265) (lf 130853897093200) (lf 13490266265) (lf 13490266265)) (node (lf 95507501207548606221221916) (lf 129753110380576) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1958123) (lf 3514795)) (node (node (lf 51129505521677) (lf 1071960072789655564) (lf 51129505521677) (lf 51129505521677)) (node (lf 44535120453701) (lf 129754989428796) (lf 44535120453701) (lf 44535120453701)) (lf 141303419314353) (lf 8412616109902717845544)) (node (node (lf 15637749927) (lf 8781370833098833657870) (lf 15637749927) (lf 15637749927)) (lf 1108007568553853078) (lf 70926889492541) (lf 8412724213885960978504)) (node (node (lf 434227) (lf 96762392346644) (lf 434227) (lf 434227)) (lf 140752589668512) (lf 3490055) (lf 1112510063769780238))) (node (node (node (lf 2214715405) (lf 1044913185854963724) (lf 2214715405) (lf 2214715405)) (node (lf 12953575611) (lf 130849266237476) (lf 12953575611) (lf 12953575611)) (lf 9298240007368016167084) (lf 3473785)) (node (node (lf 88521357615255) (lf 655372) (lf 88521357615255) (lf 88521357615255)) (node (lf 1925339) (lf 13288210502) (lf 1925339) (lf 1925339)) (lf 2056419) (lf 8412580083304722071596)) (node (node (lf 33538393350157) (lf 8560081961807954444302) (lf 33538393350157) (lf 33538393350157)) (lf 105180088500219139439820828) (lf 2089087) (lf 9150621013826612281444)) (node (node (lf 417815) (lf 130849266335764) (lf 417815) (lf 417815)) (lf 134156258181349) (lf 3244315) (lf 135800021450778))) (node (node (node (lf 2080579607) (lf 10334978060) (lf 2080579607) (lf 2080579607)) (node (lf 106115691421873) (lf 1071984262045827108) (lf 106115691421873) (lf 106115691421873)) (lf 140203773452463) (lf 9297933715856727310360)) (node (node (lf 106113677910173) (lf 1153042459476590604) (lf 106113677910173) (lf 106113677910173)) (node (lf 6376005711) (lf 15972810832) (lf 6376005711) (lf 6376005711)) (lf 16712114357) (lf 9298239972726016966702)) (node (node (lf 16040468655) (lf 108861181181966) (lf 16040468655) (lf 16040468655)) (lf 69825498701911) (lf 70927023808625) (lf 12013043724)) (node (node (lf 3825541145) (lf 84667764604954) (lf 3825541145) (lf 3825541145)) (lf 57731273269289) (lf 3350935) (lf 135805256138788))) (node (node (node (lf 119857371906203) (lf 129749620129804) (lf 119857371906203) (lf 119857371906203)) (node (lf 565315) (lf 120958090969136) (lf 565315) (lf 565315)) (lf 70926084186217) (lf 8855464061865049227292)) (node (node (lf 10773132750418941878306) (lf 1152999578522517518) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 6510223433) (lf 9445804944504986124382) (lf 6510223433) (lf 6510223433)) (lf 141303956283625) (lf 8412616123096857378880)) (node (node (lf 4362477613) (lf 9445732842930482954254) (lf 4362477613) (lf 4362477613)) (lf 9371954918371161129118) (lf 116061638510497148122693696) (lf 806232303759261710)) (node (node (lf 105016045559963) (lf 792721500716531744) (lf 105016045559963) (lf 105016045559963)) (lf 132506789404873) (lf 3178833) (lf 12013142084)))) (node (node (node (node (lf 221195) (lf 16577790056) (lf 221195) (lf 221195)) (node (lf 106115557187741) (lf 9445804910420125663264) (lf 106115557187741) (lf 106115557187741)) (lf 68727060930661) (lf 3244397)) (node (node (lf 51131384569877) (lf 120952453627916) (lf 51131384569877) (lf 51131384569877)) (node (lf 15638012103) (lf 13288128580) (lf 15638012103) (lf 15638012103)) (lf 1153054011731804336) (lf 8855464068462118993960)) (node (node (lf 15637881001) (lf 78069889269774) (lf 15637881001) (lf 15637881001)) (lf 8255168603) (lf 139105067180253) (lf 9150666034429723279432)) (node (node (lf 1482931) (lf 1062952873400696852) (lf 1482931) (lf 1482931)) (lf 1876069) (lf 3260685) (lf 1071934784022142990))) (node (node (node (lf 5436088335) (lf 2416082956) (lf 5436088335) (lf 5436088335)) (node (lf 12819325103) (lf 122052099571748) (lf 12819325103) (lf 12819325103)) (lf 9298240007367613317292) (lf 3416479)) (node (node (lf 88521357582479) (lf 129749620490252) (lf 88521357582479) (lf 88521357582479)) (node (lf 7315529805) (lf 120959567364166) (lf 7315529805) (lf 7315529805)) (lf 1859763) (lf 9150539918246993887276)) (node (node (lf 59926403915789) (lf 103363622961166) (lf 59926403915789) (lf 59926403915789)) (lf 139103053766869) (lf 141304358756543) (lf 9298276037806919712880)) (node (node (lf 1515671) (lf 1071984262045827092) (lf 1515671) (lf 1515671)) (lf 131407277777095) (lf 3227941) (lf 98417028661280))) (node (node (node (lf 14429708439) (lf 87966299193356) (lf 14429708439) (lf 14429708439)) (node (lf 141300197744801) (lf 96762392510512) (lf 141300197744801) (lf 141300197744801)) (lf 9372026984762097385646) (lf 6641602571436743295004)) (node (node (lf 123708011454623) (lf 1071984262045827084) (lf 123708011454623) (lf 123708011454623)) (node (lf 7449731143) (lf 1044957166320730192) (lf 7449731143) (lf 7449731143)) (lf 16443416757) (lf 8855301945472603127860)) (node (node (lf 131404458762415) (lf 999877188910710798) (lf 131404458762415) (lf 131404458762415)) (lf 69825364418591) (lf 70927023743041) (lf 1466380)) (node (node (lf 12416622761) (lf 10335420442) (lf 12416622761) (lf 12416622761)) (lf 66527500738633) (lf 3195205) (lf 846773490995847216))) (node (node (node (lf 1286173) (lf 96762392346636) (lf 1286173) (lf 1286173)) (node (lf 11953940561512800755778) (lf 130853695766576) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 70926084153425) (lf 7895981169550786134046)) (node (node (lf 10773348927599370633253) (lf 693632413309550606) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 14430150867) (lf 1121531563521933496) (lf 9371954901322555981888)) (node (node (lf 132503030849709) (lf 84664811470868) (lf 132503030849709) (lf 132503030849709)) (lf 53332690051105) (lf 141304224686273) (lf 806241099852414990)) (node (node (lf 35738222026805) (lf 8707709967489032486944) (lf 35738222026805) (lf 35738222026805)) (lf 136904835899561) (lf 3178845) (lf 122057803939908))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1466448) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 68723570860061) (lf 10738073632) (lf 68723570860061) (lf 68723570860061)) (lf 9150666052578913616040) (lf 3342685)) (node (node (lf 51129237069845) (lf 1071953475719790604) (lf 51129237069845) (lf 51129237069845)) (node (lf 98531217785703672605851654) (lf 891816085010546748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132507192107185) (lf 8855446048566051340318)) (node (node (lf 126455515512999) (lf 6936696425724523053070) (lf 126455515512999) (lf 126455515512999)) (lf 64327135043605) (lf 17114816747) (lf 9372026958916594040896)) (node (node (lf 132504104607917) (lf 1062937480237678612) (lf 132504104607917) (lf 132504104607917)) (lf 12987084341976450695200) (lf 9482770506746634698944) (lf 135799216046094))) (node (node (node (lf 3154370575) (lf 792711602964119564) (lf 3154370575) (lf 3154370575)) (node (lf 9298023808194401697964) (lf 999895880608120868) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 110016824881924623630434348) (lf 3309935)) (node (node (lf 121508719763613) (lf 108857020432396) (lf 121508719763613) (lf 121508719763613)) (node (lf 876635) (lf 122052099571780) (lf 876635) (lf 876635)) (lf 2007267) (lf 6862999537914772619308)) (node (node (lf 128655344124076) (lf 1062927584633061390) (lf 128655344124076) (lf 128655344124076)) (lf 14832853147) (lf 141304224522429) (lf 9298185957018279116896)) (node (node (lf 103366442524850) (lf 108857020432404) (lf 103366442524850) (lf 103366442524850)) (lf 59930162274341) (lf 3227925) (lf 5369126932))) (node (node (node (lf 5436219425) (lf 163852) (lf 5436219425) (lf 5436219425)) (node (lf 17114325151) (lf 14898937892) (lf 17114325151) (lf 17114325151)) (lf 110621361578709332567638062) (lf 1026937269984591883)) (node (node (lf 8191210140627843104918) (lf 15570108428) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7315628109) (lf 140750776959046) (lf 7315628109) (lf 7315628109)) (lf 8121131061) (lf 9371954890327439704108)) (node (node (lf 130304812916909) (lf 990869989521653774) (lf 130304812916909) (lf 130304812916909)) (lf 8265136760400524181660) (lf 9445881521099733975230) (lf 12012650508)) (node (node (lf 1368215) (lf 84667764342810) (lf 1368215) (lf 1368215)) (lf 9076870068535266394310) (lf 3506479) (lf 103366105989156))) (node (node (node (lf 12416458905) (lf 103358119837708) (lf 12416458905) (lf 12416458905)) (node (lf 106115288670369) (lf 8560181059691454447664) (lf 106115288670369) (lf 106115288670369)) (lf 62129856946257) (lf 9371756723147742019612)) (node (node (lf 1008894837821505688) (lf 78067741655054) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14966972615) (lf 1153052355081388112) (lf 14966972615) (lf 14966972615)) (lf 2040055) (lf 8855446060660679245876)) (node (node (lf 16040583343) (lf 120955809267726) (lf 16040583343) (lf 16040583343)) (lf 123710025195679) (lf 70926889525313) (lf 135805256138764)) (node (node (lf 16711688377) (lf 9445804907121590779930) (lf 16711688377) (lf 16711688377)) (lf 62129453998121) (lf 3162439) (lf 11811577904)))) (node (node (node (node (lf 1384601) (lf 135804450734160) (lf 1384601) (lf 1384601)) (node (lf 35738221912093) (lf 1071944679627030560) (lf 35738221912093) (lf 35738221912093)) (lf 8255299691) (lf 3318163)) (node (node (lf 18143888187405) (lf 990895278289027084) (lf 18143888187405) (lf 18143888187405)) (node (lf 126458200129735) (lf 108864268189756) (lf 126458200129735) (lf 126458200129735)) (lf 141303419347177) (lf 9372026940224896368670)) (node (node (lf 10920940896786378440740) (lf 8117288046444081840142) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 1761367) (lf 2072701) (lf 8412670170690432434248)) (node (node (lf 1080969475564880044) (lf 122052099211284) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 141302345474209) (lf 3318163) (lf 16577052686))) (node (node (node (lf 13825720463) (lf 9529573388) (lf 13825720463) (lf 13825720463)) (node (lf 4362592303) (lf 1071960072789655588) (lf 4362592303) (lf 4362592303)) (lf 139104396091565) (lf 3375481)) (node (node (lf 52228882915351) (lf 1044943972181000204) (lf 52228882915351) (lf 52228882915351)) (node (lf 1925325) (lf 17180917828) (lf 1925325) (lf 1925325)) (lf 2023651) (lf 9150395803058917769260)) (node (node (lf 33538393350181) (lf 792711604306575374) (lf 33538393350181) (lf 33538393350181)) (lf 68725718605853) (lf 9445872513899808129212) (lf 9298276029010826690656)) (node (node (lf 466995) (lf 122052099571732) (lf 466995) (lf 466995)) (lf 129757943210210) (lf 3490073) (lf 792718200235491354))) (node (node (node (lf 10182981046451145187346) (lf 792718200033984524) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 70922862567457) (lf 1071977664975962148) (lf 70922862567457) (lf 70922862567457)) (lf 132507192058031) (lf 6862963498122637312024)) (node (node (lf 4362346527) (lf 999920069864292364) (lf 4362346527) (lf 4362346527)) (node (lf 15839494349) (lf 14898937936) (lf 15839494349) (lf 15839494349)) (lf 16980582645) (lf 9372062976718496792620)) (node (node (lf 11879702695) (lf 1071934784022282254) (lf 11879702695) (lf 11879702695)) (lf 9298167940976408625308) (lf 70927023841401) (lf 12012781580)) (node (node (lf 3825639465) (lf 8560081968405024210970) (lf 3825639465) (lf 3825639465)) (lf 57731273498697) (lf 3277117) (lf 16576544804))) (node (node (node (lf 85232590957988797898440714) (lf 294924) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9445602264933595545760) (lf 1044931877553176624) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 70926084202577) (lf 9298059818845317169180)) (node (node (lf 1008911880453062808) (lf 9529622542) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 14966972559) (lf 130856782774366) (lf 14966972559) (lf 14966972559)) (lf 2039929) (lf 9298059835337991585850)) (node (node (lf 1450033) (lf 130851414065166) (lf 1450033) (lf 1450033)) (lf 140202699579551) (lf 70926620958785) (lf 98415820308494)) (node (node (lf 1531963) (lf 1044923081459793952) (lf 1531963) (lf 1531963)) (lf 132506789404901) (lf 3195211) (lf 999895880608145456)))) (node (node (node (node (lf 13423149208) (lf 135805658841168) (lf 13423149208) (lf 13423149208)) (node (lf 95509714816837451367415836) (lf 8781641058972081029152) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1925347) (lf 3309929)) (node (node (lf 51131384602653) (lf 108856349327372) (lf 51131384602653) (lf 51131384602653)) (node (lf 57729259987013) (lf 140750105870396) (lf 57729259987013) (lf 57729259987013)) (lf 1153054011731837160) (lf 8855337967672552390696)) (node (node (lf 12416589993) (lf 9445453619753585475598) (lf 12416589993) (lf 12416589993)) (lf 1794139) (lf 70926889361469) (lf 8855464086054305038408)) (node (node (lf 483379) (lf 11811553300) (lf 483379) (lf 483379)) (lf 15504023779) (lf 3178765) (lf 999877188910473230))) (node (node (node (lf 3288457229) (lf 1062927584632881164) (lf 3288457229) (lf 3288457229)) (node (lf 12953575599) (lf 990900775847247908) (lf 12953575599) (lf 12953575599)) (lf 8855504637150434525356) (lf 3506553)) (node (node (lf 88521357615247) (lf 120952453726220) (lf 88521357615247) (lf 88521357615247)) (node (lf 128657491869900) (lf 990900775847329862) (lf 128657491869900) (lf 128657491869900)) (lf 2056403) (lf 9371810775139363586092)) (node (node (lf 59926672416781) (lf 8707655914397899292686) (lf 59926672416781) (lf 59926672416781)) (lf 105181121531399715726917660) (lf 70927023726687) (lf 9150666049822886068324)) (node (node (lf 1515699) (lf 140746078945300) (lf 1515699) (lf 1515699)) (lf 1892455) (lf 3277083) (lf 1112518860668239898))) (node (node (node (lf 5838725143) (lf 87963346403340) (lf 5838725143) (lf 5838725143)) (node (lf 106115691421857) (lf 1153049056546455588) (lf 106115691421857) (lf 106115691421857)) (lf 9372026984762366017742) (lf 9371810764144247308312)) (node (node (lf 123705863954589) (lf 1071978764487606284) (lf 123705863954589) (lf 123705863954589)) (node (lf 7449747535) (lf 17180917840) (lf 7449747535) (lf 7449747535)) (lf 16980549813) (lf 9372026949020989390894)) (node (node (lf 97318524477583) (lf 8781541969884674048014) (lf 97318524477583) (lf 97318524477583)) (lf 53332690001951) (lf 70927023808609) (lf 16576446476)) (node (node (lf 8120639529) (lf 1071941381092048922) (lf 8120639529) (lf 8120639529)) (lf 66528037642341) (lf 3440961) (lf 129754385448996))) (node (node (node (lf 981886983952629915) (lf 130849265975308) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 581699) (lf 122057602613296) (lf 581699) (lf 581699)) (lf 62129722695761) (lf 9372026939125384740892)) (node (node (lf 10773348923201055662114) (lf 5903651735997144842254) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7583965257) (lf 9445804950002544263272) (lf 7583965257) (lf 7583965257)) (lf 141303956185273) (lf 8855446067257749012544)) (node (node (lf 4362477609) (lf 8707908115977032499214) (lf 4362477609) (lf 4362477609)) (lf 1843297) (lf 116061638510494949099438144) (lf 78068748419086)) (node (node (lf 12685107355) (lf 96767761055776) (lf 12685107355) (lf 12685107355)) (lf 132506789404841) (lf 3211601) (lf 16576544836)))) (node (node (node (node (lf 3020136461) (lf 1112518865231642718) (lf 3020136461) (lf 3020136461)) (node (lf 139100906021021) (lf 846773490995822628) (lf 139100906021021) (lf 139100906021021)) (lf 68726792429613) (lf 3309933)) (node (node (lf 51131384569869) (lf 122052099473420) (lf 51131384569869) (lf 51131384569869)) (node (lf 15570903238) (lf 999907975236206660) (lf 15570903238) (lf 15570903238)) (lf 1153054011597586608) (lf 9150611973642008690728)) (node (node (lf 1044936280432255142) (lf 78070694576142) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 6376087579) (lf 141304224719069) (lf 9372026963314640552008)) (node (node (lf 1532083) (lf 108856349327380) (lf 1532083) (lf 1532083)) (lf 55531981545509) (lf 3293453) (lf 1071955127135223822))) (node (node (node (lf 5436219407) (lf 96760244633612) (lf 5436219407) (lf 5436219407)) (node (lf 12819325087) (lf 127550328799268) (lf 12819325087) (lf 12819325087)) (lf 1957999) (lf 3473789)) (node (node (lf 122606352326807) (lf 130849266335756) (lf 122606352326807) (lf 122606352326807)) (node (lf 5436448781) (lf 122059079008326) (lf 5436448781) (lf 5436448781)) (lf 1728691) (lf 8265105209906579554348)) (node (node (lf 59927477723149) (lf 8117414147233648443406) (lf 59927477723149) (lf 59927477723149)) (lf 121510733455517) (lf 140204578824415) (lf 9372063014101892137072)) (node (node (lf 1564851) (lf 1153049056546455572) (lf 1564851) (lf 1564851)) (lf 131407277777063) (lf 3309861) (lf 87966299349024))) (node (node (node (lf 1253401) (lf 10737680396) (lf 1253401) (lf 1253401)) (node (lf 106115557171377) (lf 11811717168) (lf 106115557171377) (lf 106115557171377)) (lf 9372022478413690945710) (lf 8855211860285916020764)) (node (node (lf 106113677893785) (lf 1153049056546455564) (lf 106113677893785) (lf 106113677893785)) (node (lf 5302181903) (lf 1071978764487606352) (lf 5302181903) (lf 5302181903)) (lf 9298276040562678857908) (lf 9371810779537410097204)) (node (node (lf 131403519221903) (lf 1044913185855504398) (lf 131403519221903) (lf 131403519221903)) (lf 105785658228184424664186958) (lf 70927023611969) (lf 974860)) (node (node (lf 12416622745) (lf 990876586591518746) (lf 12416622745) (lf 12416622745)) (lf 66527500738601) (lf 3227973) (lf 98418102403120))) (node (node (node (lf 18143888236557) (lf 11811553292) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953940565910847266882) (lf 140749300564016) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 70926084153393) (lf 8264916051025648255006)) (node (node (lf 3154452519) (lf 84671925010446) (lf 3154452519) (lf 3154452519)) (lf 14698602707) (lf 8389615707) (lf 8855464081656258527296)) (node (node (lf 132503030849705) (lf 792718200033984532) (lf 132503030849705) (lf 132503030849705)) (lf 70925010329681) (lf 141303956250817) (lf 846754799298174990)) (node (node (lf 35738222026781) (lf 8781496943784004911136) (lf 35738222026781) (lf 35738222026781)) (lf 136905372803273) (lf 3195229) (lf 129754385449028))))) (node (node (node (node (node (lf 2617368583) (lf 2023504) (lf 2617368583) (lf 2617368583)) (node (lf 35738221977645) (lf 999887084515360800) (lf 35738221977645) (lf 35738221977645)) (lf 1925227) (lf 3162463)) (node (node (lf 33537051025421) (lf 103358656905228) (lf 33537051025421) (lf 33537051025421)) (node (lf 127008023060679) (lf 990895278289092668) (lf 127008023060679) (lf 127008023060679)) (lf 141303419363561) (lf 9371954882630858309662)) (node (node (lf 1384489) (lf 720654010268516366) (lf 1384489) (lf 1384489)) (lf 14765695186) (lf 17114816731) (lf 9298276011418640646208)) (node (node (lf 864788446912544936) (lf 1071944679626637332) (lf 864788446912544936) (lf 864788446912544936)) (lf 141302345490653) (lf 9482770504547611443392) (lf 78070694699022))) (node (node (node (lf 81605370723245044522893318) (lf 846754799297871884) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 9298023808194401697948) (lf 103358656905252) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 110016824868412175078228012) (lf 3482023)) (node (node (lf 1302559) (lf 13288128524) (lf 1302559) (lf 1302559)) (node (lf 99740291233317385855844362) (lf 130849266335812) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 2007251) (lf 7084360466799689891884)) (node (node (lf 15704998060) (lf 1071934784022020110) (lf 15704998060) (lf 15704998060)) (lf 14967070875) (lf 139104664527069) (lf 9150666047623862812768)) (node (node (lf 1098981675520925874) (lf 13288128532) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 130307766132963) (lf 3277077) (lf 12013142036))) (node (node (node (lf 1812111379) (lf 122052099080204) (lf 1812111379) (lf 1812111379)) (node (lf 1581121) (lf 15570108452) (lf 1581121) (lf 1581121)) (lf 110621361578709332299202606) (lf 1144046255204073483)) (node (node (lf 8191210140627843072142) (lf 15838576652) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 6241755149) (lf 8781650087062056714310) (lf 6241755149) (lf 6241755149)) (lf 8389566517) (lf 8855464070661142249516)) (node (node (lf 129754989985965) (lf 999877188910612494) (lf 129754989985965) (lf 129754989985965)) (lf 9298167940976811344028) (lf 9445881518900173848766) (lf 98416625664012)) (node (node (lf 2023575) (lf 990876586591158298) (lf 2023575) (lf 2023575)) (lf 9076870068535266394278) (lf 3309873) (lf 12013043748))) (node (node (node (lf 101165808427158) (lf 4563697676) (lf 101165808427158) (lf 101165808427158)) (node (lf 141300197695649) (lf 11811815472) (lf 141300197695649) (lf 141300197695649)) (lf 62129856946225) (lf 7379535384781250838556)) (node (node (lf 8265006124671624773784) (lf 792711602964168718) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 16040714439) (lf 122060555403356) (lf 16040714439) (lf 16040714439)) (lf 2089207) (lf 9298239976024551850036)) (node (node (lf 16040452239) (lf 122055320911886) (lf 16040452239) (lf 16040452239)) (lf 140202833862815) (lf 70926889394241) (lf 130849266098188)) (node (node (lf 16711622825) (lf 846764694902702112) (lf 16711622825) (lf 16711622825)) (lf 66527500509225) (lf 3260743) (lf 12013928496)))) (node (node (node (node (lf 1646745) (lf 129754385449040) (lf 1646745) (lf 1646745)) (node (lf 33538661785629) (lf 1153009474127659040) (lf 33538661785629) (lf 33538661785629)) (lf 16040960235) (lf 3342687)) (node (node (lf 51129505521685) (lf 999902477677985804) (lf 51129505521685) (lf 51129505521685)) (node (lf 126458200178887) (lf 8560181066288524214332) (lf 126458200178887) (lf 126458200178887)) (lf 132507057856689) (lf 8412526037910170271784)) (node (node (lf 10920940896786848227366) (lf 8191075022739054264334) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 1108007568553951382) (lf 70926889607229) (lf 8855392028460266979400)) (node (node (lf 1080969475564880040) (lf 130849265975316) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 140752589668572) (lf 3326211) (lf 990869989521514510))) (node (node (node (lf 13825851535) (lf 990869989521211404) (lf 13825851535) (lf 13825851535)) (node (lf 4228341791) (lf 5369266212) (lf 4228341791) (lf 4228341791)) (lf 132507057627309) (lf 3408249)) (node (node (lf 52228882915343) (lf 1071965570347876364) (lf 52228882915343) (lf 52228882915343)) (node (lf 1794255) (lf 1071978764487606340) (lf 1794255) (lf 1794255)) (lf 2023635) (lf 9297969755648862617644)) (node (node (lf 26941055082509) (lf 792711605111881742) (lf 26941055082509) (lf 26941055082509)) (lf 68725987057693) (lf 9335178535360133824700) (lf 9372063005305799114848)) (node (node (lf 516147) (lf 127550328799252) (lf 516147) (lf 516147)) (lf 134155989721314) (lf 3162395) (lf 98416626008090))) (node (node (node (lf 10182981059645553156114) (lf 84666958954508) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 70922862469153) (lf 1153042459476590628) (lf 70922862469153) (lf 70922862469153)) (lf 140203907735759) (lf 8412490000317058220056)) (node (node (lf 2214830105) (lf 1044956066809085964) (lf 2214830105) (lf 2214830105)) (node (lf 1695823) (lf 15570108496) (lf 1695823) (lf 1695823)) (lf 16712114405) (lf 8412616113201252728878)) (node (node (lf 12819243183) (lf 1152999578522910734) (lf 12819243183) (lf 12819243183)) (lf 1826911) (lf 70927023841393) (lf 98418102239244)) (node (node (lf 3825639449) (lf 846761396904886298) (lf 3825639449) (lf 3825639449)) (lf 66527500755017) (lf 3309885) (lf 1466404))) (node (node (node (lf 102815008792731) (lf 120952453365772) (lf 102815008792731) (lf 102815008792731)) (node (lf 9445602264933595480224) (lf 1062946276331094064) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 70926084202545) (lf 8855392004271011168284)) (node (node (lf 29140078338083) (lf 990869989521260558) (lf 29140078338083) (lf 29140078338083)) (node (lf 16040714383) (lf 140752387571806) (lf 16040714383) (lf 16040714383)) (lf 13872528070710259515448) (lf 9298239979323086733370)) (node (node (lf 3288719401) (lf 140747018862606) (lf 3288719401) (lf 3288719401)) (lf 9371954918371161194702) (lf 70926084087873) (lf 135799215652878)) (node (node (lf 11585104751533025091634) (lf 1071944679626670112) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 136904835916005) (lf 3260747) (lf 1062947930162167856)))) (node (node (node (node (lf 106507) (lf 140754065293392) (lf 106507) (lf 106507)) (node (lf 95509714830349899516968988) (lf 8781650066171335786528) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1941613) (lf 3178861)) (node (node (lf 33537050976269) (lf 5369266188) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729796874311) (lf 8781695117560772362300) (lf 57729796874311) (lf 57729796874311)) (lf 1085498367919587504) (lf 9150485872852442087464)) (node (node (lf 128105521225897) (lf 792711602964299790) (lf 128105521225897) (lf 128105521225897)) (lf 6376104027) (lf 68726792364093) (lf 9150611991234194735176)) (node (node (lf 417827) (lf 1044931877552914452) (lf 417827) (lf 417827)) (lf 15772459235) (lf 3195149) (lf 1044913185855266830))) (node (node (node (lf 5435940877) (lf 1071934784021839884) (lf 5435940877) (lf 5435940877)) (node (lf 12953575583) (lf 655396) (lf 12953575583) (lf 12953575583)) (lf 9298240007368015970476) (lf 3187075)) (node (node (lf 105014166282395) (lf 122052099571724) (lf 105014166282395) (lf 105014166282395)) (node (lf 5436448837) (lf 999907975236288582) (lf 5436448837) (lf 5436448837)) (lf 2056371) (lf 8412616112101741101100)) (node (node (lf 33538124849165) (lf 846754799835119630) (lf 33538124849165) (lf 33538124849165)) (lf 105181121517887267174711324) (lf 141304358887647) (lf 9298240002412830916708)) (node (node (lf 1564857) (lf 15838576660) (lf 1564857) (lf 1564857)) (lf 61029942616135) (lf 3326235) (lf 792721498770374688))) (node (node (node (lf 10671562903) (lf 792721498568917004) (lf 10671562903) (lf 10671562903)) (node (lf 106115691323553) (lf 103365904662576) (lf 106115691323553) (lf 106115691323553)) (lf 8855513644349823500462) (lf 9372026936926361485336)) (node (node (lf 106113677910169) (lf 1153043558988234764) (lf 106113677910169) (lf 106113677910169)) (node (lf 5436465167) (lf 999920069864292432) (lf 5436465167) (lf 5436465167)) (lf 16443547861) (lf 7379535397975390371892)) (node (node (lf 131403519221927) (lf 9530114062) (lf 131403519221927) (lf 131403519221927)) (lf 69825498701855) (lf 70927023808577) (lf 12013142028)) (node (node (lf 8120639513) (lf 891797393983979546) (lf 8120639513) (lf 8120639513)) (lf 62129454227529) (lf 3506497) (lf 135805658841124))) (node (node (node (lf 119859250954395) (lf 846773490995822604) (lf 119859250954395) (lf 119859250954395)) (node (lf 55531042054213) (lf 127555160834096) (lf 55531042054213) (lf 55531042054213)) (lf 70926084186193) (lf 6641602572536254922782)) (node (node (lf 10773348927599102173218) (lf 693632410356760590) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 101553901350691461298487368) (lf 9445854497302812360888) (lf 9150593972437638709312)) (node (node (lf 7583703081) (lf 8781695092272004923406) (lf 7583703081) (lf 7583703081)) (lf 53332690051153) (lf 141304359002305) (lf 98415820439566)) (node (node (lf 9224227824150620029082) (lf 8191147090228696973344) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 132506789388489) (lf 3244369) (lf 1466436)))) (node (node (node (node (lf 9887797121271134789642) (lf 1153057310265835630) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 106115557138605) (lf 96761587040292) (lf 106115557138605) (lf 106115557138605)) (lf 110016824881924623630630988) (lf 3342701)) (node (node (lf 103914654638235) (lf 127550328700940) (lf 103914654638235) (lf 103914654638235)) (node (lf 876621) (lf 1071965570347876420) (lf 876621) (lf 876621)) (lf 111830139851395718072385586) (lf 9150620980841263448104)) (node (node (lf 12550791341) (lf 9529753614) (lf 12550791341) (lf 12550791341)) (lf 14967087323) (lf 141304224719037) (lf 8855446078252865290324)) (node (node (lf 1482805) (lf 5369266196) (lf 1482805) (lf 1482805)) (lf 59930430971973) (lf 3326221) (lf 1152999578522771470))) (node (node (node (lf 3288604685) (lf 4563566604) (lf 3288604685) (lf 3288604685)) (node (lf 17114325179) (lf 129749620490276) (lf 17114325179) (lf 17114325179)) (lf 61030076833839) (lf 3383707)) (node (node (lf 105014166282383) (lf 140746078945292) (lf 105014166282383) (lf 105014166282383)) (node (lf 6241755205) (lf 127556637229126) (lf 6241755205) (lf 6241755205)) (lf 9224480056518695862450) (lf 9371909854331165917228)) (node (node (lf 12685025453) (lf 8560136005003482988558) (lf 12685025453) (lf 12685025453)) (lf 139103053766813) (lf 140203773386943) (lf 9372081028500401651824)) (node (node (lf 1466535) (lf 1153052355081388052) (lf 1466535) (lf 1466535)) (lf 128108608413863) (lf 3424553) (lf 98417028759584))) (node (node (node (lf 10330428900450345598996) (lf 999887084514967564) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106115557105825) (lf 1044931877553078320) (lf 106115557105825) (lf 106115557105825)) (lf 1974385) (lf 7379481341585722294300)) (node (node (lf 123705863938201) (lf 1153052355081388044) (lf 123705863938201) (lf 123705863938201)) (node (lf 7449862223) (lf 1062977062656868432) (lf 7449862223) (lf 7449862223)) (lf 991351) (lf 8412616116499787612212)) (node (node (lf 11745419407) (lf 1062927584633421838) (lf 11745419407) (lf 11745419407)) (lf 105784551419033653416149022) (lf 70926889590897) (lf 2023436)) (node (node (lf 16711622837) (lf 1044919782925271066) (lf 16711622837) (lf 16711622837)) (lf 57731139051561) (lf 3260741) (lf 891809487940640816))) (node (node (node (lf 33537319477275) (lf 999895880608120844) (lf 33537319477275) (lf 33537319477275)) (node (lf 11953940565911115702338) (lf 8191345257408394657840) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 62129454063665) (lf 9150359766565317345310)) (node (node (lf 6912548903) (lf 9445426598155821203470) (lf 6912548903) (lf 6912548903)) (lf 1744981) (lf 8389615675) (lf 9371981922920320254016)) (node (node (lf 132504104607919) (lf 84667764260884) (lf 132504104607919) (lf 132504104607919)) (lf 53332689952801) (lf 9482770506747171700960) (lf 846775145766289422)) (node (node (lf 68723839311931) (lf 87966299488288) (lf 68723839311931) (lf 68723839311931)) (lf 132506789159081) (lf 3244381) (lf 130853897093188))))))
set_option maxRecDepth 524288 in
private def p17169 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2c4c1984bb18a420e341a482b308612ebe1348190975b2c2c13d4bab85ca0a2a584c41316112c0e26c81a68b2704c42048593160503d658580f48b2718742c94b29874a09fa2a1c39f165114261608278847f142411f854296070e945814435859610d25a2c59f003d2c0e2048b028227044c5a24ba982a22e2a5ccc2df0b1d2d560168b55005d2de65cc801e9687057c5a14b5584822d521bdc37b16f12e9e0a4802e974b0c74035463b85b618ea1ddc2e707752e8e0a68b009727134c5c94633815e18ca5d0c14d02452e7e06082ed005905a61778169173b2c740164b9b871a0d225ccc62704f5181e02380830c0d2e5e2908436972b050421a44b9878e12e41874b7585b62dd25c9c1df09f12e4619183250c512e3e208814102452d960418b64970b0afc5c24b8d85d200ba5c5c1410232123c0c54b89859614842184b87874609ea5c2c30304f12dfe5bf8430970708fc284854897030e541e34b7f8a1a0cda5bec5df0a5a013a5bdc31900d92de618b8332960301945804b7587460a545ba4b778bca17625bac27b076e17642f2828496e708ec3144b7184d20e2c0c68191029e184c03180bd16b92dbe18f82e5161d2db629b836e96d70bbc59a4b69808e02140354b678a1607da5b2c04700d52d8e184834a8833106419b4b0985d62c22077c42306d22c1a002c04f01de00125b0c2b308a92d7e0a9818e96bb09a40754b5b829e07225acc119031d2d2e134848b031d2cc604c801e960f0c0c13f4ac78a6e1612320c04700d918ee1db82848c730c743194637829a072231ac2b1024518861de810487770eec1454613822204540e444a785d200b2227c273094d070e22781c28c1b005c583453f85d614fa303c01b0c6909e6139827884fb09cc13e427f84e609fa13dc27304f513be26f84ee89e3137c2784069803601a2036c01b00d90a1613a828480d7006c03541a38326068a013c019004d0a0e13a8282803f005c00f42d985b20b4456345d385d62cc2002c5d3000917462e985d08b6f174c2db45eb8c7217aa005c6130015127e31d849e8be3183432045cf8c1a173a2c7c6370b1d162e31b858a8bdf18dc31045ed8c6e181a153c5ef054d17ae2f682a68b2717c4153458f8bd60a9a005c593001500162c780048b17162c0024b2985822d2a1fdc1e707f50db6273836c963f139458f4b1b89d22c6a2a0c4e70a81152627385488a87139c2a144fb89ca13ea27bc4e509ed151e2738546878b13a41e243c789d20f1a271c4eb09c50c3e275830e862713ac189416985de05a2258c4b11651138626f84e08c470ba4582460b8c46182a319c0170106011c319801e897f0c8c25f4b5785520abc1a24b5582aa0722312c60d0c492d4e29a844482bb0bbc0ae4b5184ae056c0c74b4f881211125a6c2eb063e0e241b84b4b84f62d261b48422967b046400a4add8826054c091416982d200ba25fc321097d0b6659e82d905b62b725a3c0a700592d1608d81c880ff2d14048807e968b216c04389c08b6318e42d84415882a04a2279c4f30b11165e31c859695ef067457b46018c02188c2ef4b4382c607220fbc19d047a07da314c19d03ed0c462758310893f18a424f4b418826116259fc167165d16e630985b880ff01fc428462b807e22f22d2c62b0b4916be2d786370bb10ad620a82b491cf0c7c4734b3d958e2ae416f8ab6958f0b541698ac696770c9c03a453f8a7e0dca59cc41305692cde1bc83348b9b188c2e6459f8ba6167a59ac167005d17f631c85fc96670c7c1b94b31863e14dc1c38372965f104c0944b2d85560aa4595c4eb09ce0dba594c1bf09760f1a253c4a704f52c9e05280ec82bb057401745b58c4616d2592c48b08b12c8e12d826703912bf657e84249643162422885828b8f18342e34b0f85962c3a58ec0bb017e0722583c2c9003e2bf4211461d8c1a1872532cacd12ce00dc4614a5f837606dc06448e787120d2239dc5db0be913e627284f88c3318e430c463f89ca2c1a31ac31d015e01aa2edc6390bb518ce035863195fe1652313c59f0ba6178a2e5c63f0b9518564738993006e20f22eec03713fd17565368a650526297a2c8c4e503ce16421fdc4e507f613da2d6c4d50351140627385010a8107560ea84df0b59170631385c08b7f01842a8c5510c6906ae0cd81aa8b5b043c27885c10c4e18ca2d3c5d50c6216fa2c8c4cd09ed16360ab81c88aa316442d641a78336069a0d4c19b035107be0ca81ee8a63177c296c6230b4d12961928072834b066c0d243b38a62128c29643ad89ca2c72138c3ad094a0eca137c271036e09ba2a2c6fb0e5615ac39745078e021cec2a8873c894f17841f484498b1a18521b4c61b061718ac2ee41c389d6112415a82fd06d2141c18781c30a890c1e18384a706152c7e0f384fa963b07a427d4b1b82060e541e3436d80b60db4122830f096a151258cc15308ad2c5e160839f08452c562cd8b138c461802588c27305820e9413d4b0f88220ad2586c27304f603e4585c5e10b7b18342de41f383e602dc0384b09864e0ad2583c4cd09f12c160a8802e8bcb18dc2f24b0388ce108a2d0c6370b412c0603181c895ff18dc2d74afd8c3a18342ce4afb8b3216ee31585ba8c23184c308445b85d6116a57cc4e90202072257bc23f0a1207da391c1e301ba019a271c059061d138627084e30e45) (q (ReplayFast.packedGroup 6 0x59c02b80c8801b071c073805100be098c2c485831642139c29c844b16020034082405f81ce0c94191805f00a20f5c12d81d1038e2cbc0b084af160107be210829f085107460b280e700a20c8c192834700be03741eb41c7833a2cbc0b38153038905960528525068d051e05282630a4a089a073c0e70642051c052852506120d1a0a3c0e700a207a427d848709ca0c9415982af02ca0fbc22b845502a62bdc093814702ce071425f4147874e051a0e2c5bb0d4105961598165097e0674597812702a6051c290845282cb0ee41cc40e780a212a428e84d1099e0d1c22980a501ce13941598101028e048a080c16102ca2c02073c0510a3a13441a380dd0952139415982af02a6122c5a5858508ae040429c8b0081cb0e941d0889e80bf2bdc119858280a307141578325064603940528b35067e01ec18f831501ce014402f833b08a60ea411e406b85820e7c14c827a80bf0acc095812680a30c9419180e5014a039c15582af05662cd419f8051025604940a9805f038e086202fc483081d01460e282af064a0c8c07280a5166a0cfc19e807b063e01ac028826902a603ac5e28b2e80a308640a3861500a2017c0e881ef006e245c0d0892a83df21dc0d0886283a32a440d08a2080bf051c02f80eb178a297c0d286af0d4e1a940ff8a5680bf099c0d284dd0d5e1aa42be841a80a3130425484a10196152c26c84cf07c203ac1198b2f02c22c8c028805f03a2192c35681d703dd07460e881cf00921aec0f7c55100c1074632986510c9a0744277820309fe08bc31685cb03dd017e33b867f0cf219240eb804900bd0f860698bc507ad01ae18a82ab0906114c207839b0752050403541c5855e0acc19280e5014a2cd419f807b063e0c540e28b2f02a60f8419d812708a604ac1cd86970d4212fc1d3806b87ca21e443d8881104a21fc41e884d056e0a64057804704f616bc03543e587ca24bc499892d057a0a645bc43e5806e264c53589c907ca296a350c7e30ef600dc3a74697864a0c7c18a823d074e12fc2ddc6ed006a010c3c4423d87361a5c11e85bb0d411bb63ab803d0e851a8644b803d105116ee350803d152221ac45b8851117206840578047021201ac07d85bb0b651a86413882b104620cc15b82990342042413d869b961603ea34bc39b006a010c48e893911d625740d08109128203ec16186338b7a167400f4415874e12fa1f0c78d100e00f43f4433b8566039405281c5024e2cbc0a98146838b0c9419180e5014a039e5e2823301d503960728bd501cd0396192831f01ca297c0e2833b16ce098c292822b068e0f0626d81a8867707141598126838f071c1f08876847b208401e8842843308644418835007a22ea10cc21914de00dc49a4219808600d44af41c7827a04ec50e41c5863e0c9407281c50432297c11e8b2f019205840a981c1038e04740768263028e148422983a7048212fa10ccb67043203b20e2c32501ca0acc0e2812717aa2d9a0e2c0e5064a071409f8153178107165ea81c484fb21c41d288d8838b071415584151762051a0e2c0e5063e0c9411e80c9038e070452f82b3055e090425f8395038a121c1d3845702a6047c0a382630a4a06a411341c5863e0394192823d0192071c0e08241097e0e54157805b07820e6c09581c5014e0acc31984570292054c1388521068e0bfc18a801505220cec13e4633890609c2120c51d09ae0d1a11ec241047a2cba20ac48709160714567833b92d200f453b41c5863e0c940728a5f055e0f2419d83470a4a14745b3841508a203240e081c5038e12fc59783c102a60474319869587920a72319c3c905660abc27d80ed0aee15ec22a839507a911461208b2e86770cec226c321061109f622684510bb209f452d8941006a225a228c5a115fe0f7447d88eb16ca20aa1eec00905ba009a1e0c3c1051d080610882010dd90cee19d80e5064a0c7c15784d117aa2d9c228826704b609a40648b2f07ba016c0e283c9051e0a7408e801488a30c945b383d78b0616242288b2e87ab0f5c1ea441b88361aaa229c2b30556120c218444d93ae22944d28a99156e25441f2c2c30c650f8e15982af09d2139c22a43e18272218a1eec453089a15fa1ecc299052e2a6a1ebc3d907ba0f941eb869c87bb0f6435083df0e690f661f083e707b61a6a1eac3d507b21c541ee871a87b30f641f1871687ab1a5434b83d50d2510562758325063e016c0648b67037a090420a84be81cf0c8c19281671782039c1198b3e97b3102416a858e964b14dc592445d8bea176c5c2434d850e1172142c00905090d1e1a382ab06992f5e29a836095fb0b2457e801e894b097c0c6437181421292141c00905050c9e19380b906e12da618c8b688c03104409343378c020cda302c5d10c092f5613180ec97a716dc3024bd18b2a007a5e7c2790c020cca5e6c0b500592f2e09f818697930adc13c4bc7853a005220cc41904fd01de0fa80768877151c2a081b7094613e2219c433055a10ea081c103078d169e08785a704a10eee14d83ba963f161c2c284cd163d08ce119862880bf130c02f85518aa213ba257c4a1095e0c225e2c06f03ed103e2078436966f0c5c59b4bc386ee0bda22dc53708b52f065b38b2e977f140c0934bbd870611b417b4bbb85ee2ee6195841e976f041458e45c98b8217225dac38716db0bac5b64bb3854e) (ReplayFast.packedGroup 6 0x172e20485ca8c93178430e81ee81eb0e9407a462d874a0e7c4f646158aa22c421c3c537070e161a2e7c3a50b69172e1d281310cf1170e16882d314c516d620486788b670ba41f044418c2e17bc22040038006013a2c9c2730b250dee30e8426811f023c181837a8b5f16bc45940f7803603da2d8c1f5045116be43e804510b9169e45c82951149162e0488097130515f658a801e866b0c6404483348a63097c11542ab85560acc21b44e3894e02ec5aa43e189d213ac147433b859610cc19d843886bf27f404e8a14867b007c313827882b30564179c0bf00550b160d68014854f2e142d78b6881832e340ac815501820ba40d6829b05160a2400a84e909c612f4580421584be09a454a411784ca045c0c84213828a14a421941b3970a189c33f41b188222e520d7ca1b06fa285a0d6cb8d02b2129c174815d02320454008828b051212c402d8af8833305142294197855219da0cac2d508d60bda0c9c2d301ef0c742c740f388220544092406d8822054419e400b8c2a002c3c38043001601b430a81410ef1002e179806d06be01040cc806d025606540c982c3054e06cc07b8141001614c42868215003d002e0cb82cb00da04ac0d681b1035e06540c982c3082205045cf87ed05a614c400f85cb058a16742cb800b073616f42e785f5052610c4079821308be169c1f082f68a63025c3d0435f82821f82153c1410fb506ce0a087c08333050c036419785e6065c1af814100d9065e03680f782821922005c273002e065c0cc85950b1616742de806d025618540d981b10016170c3e081ad03620b1408780f280db1854036878701ee185403680430ef101b617982a701ee1f6c3548531033206541618b9f0fda01cc3d68087063a01b42da859b0ca2007a039c0a100e514c617986a901ee0d7e3f587e10a621eb431685b30b4a15f43d042a7854e0bce0218802854f03dc35486ab0a520b2c05288e70fda06640ca82c3002e1f8435687ad063a0a9c03680830f410a9e16982730b6616d42d8830b054e18242038439073609ec148829305e60d7c3ef46ad814a01ce19280b500e51aae07b87e500861aac40487b10c5a16cc2d2857d0f491aae354809f016a01c2298c0b5094e1f7c14985310f411aa63548043007e1ef2354c0f70c931edc02087e08c67049c5b981228b970b0c09b86330b9515ee25184b3075d14ee275805b03910b1616181370c66192207bc615058a1e1c30a82c500821dc416186a90af61aac3cb82990d5a09ec2f0830b0b7a17dc07b877d0c921dd207bc2d5053211ac17b80f709221e7c29d837d0f1e1e54357c2cb0a52029447346ad87461dd207bc197032618f43ba810707462eb407b46ab8326123c08c81910c7a1dd413482650efa1e7c09b846d034a1aaa354c615058a01043b8819703260b0c24281530eea2e2c0c6879704be0a641d1877d026e2c32353c2df16a50b162088151024505fe09f817e81df0b1407740e78106039a352c2bb17b11a861658bb08a770b545de437387160dca006c38d00190b760a1853a845f08dc117428585ba0a120a3c2c3028d05961c681648d2f0b04594467f858e2cc233cc2c1169209ea1e0c1dd07810fee26783fa8af715ec3cd4677856210da0bfc0a303ea0cf40bf82288ca705340a78b0088a70b2c229463d84be06422e0c5c10c79194609981370f81193619280a10691192e06c83708aef14a42bb45cd882210da038c1f500e115f618185cc8a6302645c285310af918b6044862c8c93065c0c983a3026e03e231dc153031918c60a9833c8c5b06640ca8b7a8c2b00dc40140b7816e095c07445cd8332064c04c804e868b0c7c1c483448b97065c0c980f88afb06640c98303009d15ee3b38037102103ce0cb819301e515de19280a30695154639d82f683e7027c0f94543827e07c40a781208a7710440f8812489ff02fc089444f876e113a27dc293162110d6208843489e7104c2448b1889df104409140f581ea09ea26ec31717311366139854289ab0a5c31d422f81ae08ba269c4d5034d13061218546890f2bec07c4483810e025c4c044598a4a0d220d4c1db09b206a20efc4d303bd09b611b826c83bf077c27d445783be134c0d34215842a17342cd44558706232a229c529086d11464ab803514cd10ae26883ac86e714ec061837280eb0c94051807488530eb4076407583ea01d21afc2e9094e0a24053830d06bd10860ee81a4806317e40188625054a110220dc0090c75103e0ab8b0087df04dc00f405d80ba0dd407543e5822a044458e802a87c7097c59343e18426159c10a43d7816601ca1dcc1db034900c617485f90be618942f6836106ba029c1868031051e05241da844687330354253436784c6097c24d433f85aa0adc5c2873b17790cf60fa812486770b2c159842b06950c862f0861d083d0c4602d830e81830304253428395be0a4c564425b812e02344fd423d863e0b941b7423385d20a22117c1e304d9074616e8282838f0d9c122854682cf059c48d8923073e24920b3c16707460e944ba416792960e844a4416186222eac187414785820adc45d410185860af43f940e7808e01b4318801e819306740cd814680bf2b04555829315a1014628e84f2801b00340e3805105660abc02f85770af60f8c080845880bf0144006852500be0cfc074405f864a0c7c5b38451165e))) (q (q (ReplayFast.packedGroup 6 0x25c47288f311d60e94289847703dd03e623186a881eb03d447481b3127903d604b809d11dd016e23185b480a3025c00f40018002014402d813b148e0a6451b405b80a2000418c81cd05320e7c02d848b08be0b0c5698409162e26a451b861b01de1834170830b159601ec13f840507d1016e0e68299073e09a41488519146e201440382e100b6018c03280f5163e184c29c824515a603a4204846106d103d61cf8a3705c2201c402841704e209a40c8818f07aa0e541d68ad301ea1334204846106d203e2170c9a9058609cc1c5838d159a2b2c01382e10cfe0264181832c80b7005408a811104d20b0c0768b5d163e01ec02d801f15a6167420484610c3a2c5a20cc51905262afa196c419065914761d28a4680b7091417385370512016c18784bd0a751466567829515650da603d860c8633000402889690532255a087c4e509ce161a028c0010586005c139810f08be122c0288369025604ec09e8037081a2904548827b08120b8c2f085d90b1e187420f850d09fa28e426e83191476131c4e244fd871a0f8c05284ed02c90da613482c3006e103413d86790bc2178c204861d0b3e07bc00f850d00f60d1c548813f045207d43764347812e26ca028c10f0916117c00084170586005c139816704f617842ec830b0c3a17dc1b4812b027604f4493891d124624642048051032a107c49083750a1a0f8c052834709db0f042984369882e00040b3810f0916117c33c840912d9073601b8ace821f000413482c3021e0734095813b032206340838149006e103451e827b02a61784520861d0c4a112420482e308c22d3c20f83eb0a6614342768580839b00dc0e6838d09f90736161840d04f6178c2cf801f00f609a40e680ed01d20da427ecacb036626a21b4c2c3081a09ec2f1859f003e01ec07c850d0a4a14741b48a91075a102404b85870f4e1ea44d982450c262d7a087c00104d2105c161816704f61784185861d089217dc27e812b027606440c6891d1246041c0a98927032a0dd408744fd8586105c000816704f6178c2cf8269003e13f428c838d0b1b25640d988ea8a3301ec07688eb0366025c4ac8a910a4a03e227ec2c3082e00040b3827b0bc6167c00f807b061617dc2f0861d04e209a403a84fd08ea13640f787150546143417b8375065e03b407481cd0b0a004c03280f9048a173c0c744fd84d225dc0a9818d027e24fc04b88f0898f02e404f81f5167510162868525084e2a4430f8097168907360e680ec81f303e41a3439596a216321acc13b123908460a98404839b015c074410f881211841f5841f09da14342c440f988561622028c409032a2ee4352400184d2105c249811916b206442d78793146e1e440008291002a03d41c68051029e0e54272814d100a2c0207ac3a502560b0c1398ad308120b8c01385e3065a167c3ca89aa804f1a5c003cacb060626a2000c791146e0e941348493023206440958b5902920f242a5816d0586005c1398b110bc217642f185bd0b42167c00f807b06b20ca41c6814f01da03a4053865308120b8c1b4858f004e13f4000800701ea03e40e684c70422043c2e085188ca7204c40a8ba286b30b0c13484930232064409585e30b3e007c03d85d90bca16845ac8149002e09cc329879707ba074405380e907161e6c16d876706b22b5a329c119058609cc14d80150f361024171832d10162034329479b95b206cc4d9479795722ad420482e306591e5600f8097027e2a423c9c9570b5f00dc13484930232064409582c3123e0e943c8896d08121194476842301de183404b861b12ca24ec18585af02c91e46134849302322d7a196c0170bc217642f1861d0b1e167c213832d003d1e3e204846508451e1e4ab877d8526254a202c13f03190e562028403072a0ec2279c3b509e51d9e16185e30b3e007c2ec801704e6102416d832d06d1173e3c887930c6d03be04c830301de19fc20cc2a50b362c4c2cc830b058210622c9c34306920bfc03d833c88cf0c94051834882270f04115401b803629e400d81130586299c51183a50276119c1488299052629dc53082e907760a2c53d83b508ca0b5420484230c2e17bc5d3844288cf04ec1d2807516d629ea177c04113e901d623285b48037173c5688767173e173c08982c3026a2b343be89a900360bbc01680a7016a18e44ed401b959a04d400b8ad30036164c204846713b60c5c30680b51596025c03a8a908efb173c1d28a368ef7020c07b8bd08ef326bc4ef863915b51dd65058771874a27a23b3c5cf022600fc50247358812118458b471b873e0b0c2308295089d1c5e04c851115f91bb61618ae1136627841cf808316f110361d2839f14790c6e206831b0b1d1aee05283468d5b0c2c5c344d988ea13622e7c043022516be17f86968037006c2c9831d1599164e1608a37159a164c56940f785be03da089c113116514fe1c4831f0a7d164e16f859288f311942e7433386320c0c042833287d30bfc1a341138b5e0fa4148829905261d7c3ad88c5114e02fe174828b094e0efc05f80bb02262c0400a43e988f221f21dbc3b707d1172e1698bc288f3231c5b584791192172c4364369858209ec1b484268ba3085c2e885e285b7102416d858e847308e42a346ab81520c741b0465180361942354c4090849064e00d81928a5f14bc2c0467781ee2142328c3190d49) (ReplayFast.packedGroup 6 0x39c38a40ef8a6a118c204812b05860df41ca85f50bf2176c31285f104f61a9c20e81490ae6091c0c3406981de0c54000856700d212b600080c102ba12b22b3c0c1173e0faa2a1c12b0a1305440c540ef800205745cf83150a220da40d980ef131e26cc23b83d481df1444161801704e6102402d80f9074a185c26e80ee862b00040ae831506d2109e0008b9f01820fac21384ad95a6110e1498ac2884f0b0c1398409084e2b2c4d4877b00e6276a213c2c304e60a4c55d89a700e61dec4ec43eb959a0a4c55e4315800205741b48001173e030416c831514962bb41f5847715a50fae588830b0bee0b0c1ca8ad2862b00045cf82d90586016c23183a5148a0c541ca8a36862b14d402d83a508c6102400082c3002e09cc2fa85f90be6165c30c85db0bd6189407b801f01f2142418a844500f6143417f8149005e00ac15480b50696271a1d8c62300010e561be82f686d304f409d812b00020464514825f02a2061a1acc3a5073e295213bc2c30cfe189c58341f39602184c0bfc13f02fd04561d2839f14a503be528898d08c61c5a071c2290b5a088a034c2df01c500061b48001072a103456a806908e62b3a034c35904ee0b0c1d8806907d604541ac851905ce0a4414583c309d209dc03d89a901de020c56589db064a0f5c0f943eb86b201a428c82e705220a2c1e184e904ee0b0c00a806300ca07cc1d8c01f0b3a18740f78513066a2a420f9c80513520724041809713b607cc548439586d20d640348291167a018c032848902322d44403880503920e54310436980d20a641d8806906b200dc1dd878686b30fac5698359027e0fac54883690002109c2318ad4884f102413b82c30846187c2cf801f012e26a21b4c40904ee00041d28a4308c60da44c54401806e247a1acc27700d2000420b8359092a09c4200840d0d8e1094570847315c91096230846315c5100614c840108ee119457a4401882e09c428e86c6876300dc4b4435986b20fac56983a504ee01a41488001082e0b0c20484270846185c30f859f003e01ec4ab82e307622a44200809713691006548827708120da44d443b18bde0a4412f842502322cf40c38543029205342218b01076a128425684e507621002213c45f08c6045c08c8b3d0c7a064403189b51522069439180970342196a1f5c359074a0fac01b896c87d709dc00082c3002e09cc20484650f1e185c30f86a50b3e0c5400f803700f625bc4768369010624ec03b88fc86b3160448f427780d209dc14c813b146d09de13b813d027628a213bc13b06b2291a071c51108120b0c00b827306f20c5c26e8bb30c2e09dc071435980d204ec095829104be1f3c3e88119002a061c03180650a8618da170c14907b905fe0a6818681c71024231841e80d305fc000806906b20b0c071803702ce09ec2f1859f003e178430e82e11522025c4da8473068f144c0f742e1806e038c0b38359066a0b0c13d85e10c3a1cd42f1859f003e0b841a38a9085c30b0c13d85e10c3a1cd420b8271082e0b8457243598586038c01b816704f6178c2cf801f06b2097c1f5435981c600dc0b382c304f6178c2cf801f06b20cd41f5ca91012e26ba1acc2c304f6178c2cf801f06b20fac02d8a95012e26f21f5c9bb012e2a5a1acc2c304f6178c2cf801f00f6178430e8ae10812016c21389bd0a1a020c09f822903ea278a071c037027a038c12f8a9081c7038c0958adc81c70b0c20b8271006e04ac09d80e304f6178430e8449148e105c5218495148211cc0c886fd0812041c20f856107d50cd609f8adc85c311cc108c495027e1b1a0b3c3a501cf0e7c52340e3873e04ec523406982fe105c00082c302ce09ec2f085e30c3a167c03480e704be0b8400f833512c6117c20b81670422038a19ac07b04be07bc286813f045207d447d808311d50b86034835881cf01a4161841702fe059c13d85e10c3a00042d880e712c611cc4ae40e783de258c2898a9081c711cc02d897680d30b0c20b817f02ce09ec00080690b620b8449d4069800205fc2d782c3082e059c13d830b0bee178c2cf85e10c3a09c412f8069003e108c0f7832d00f60a94286813f0d6608a42b381ed03ea23cc07388fe80d300040bf85af0586105c0b3827b0bbe2c4c2ec8aff04e204ac09d892911ca007403480a5013e248447b851107060cd2034c25f0cd219cc24a8153082618c4092818711ee07b4009804701c6029c03445b5882618c22d8c13b027a24622d7c47508ee25e2196c42305460bda0bfc17f065a04ec2c0c037146d10960cd819d0445101604b809d13710fa652781b313210c6622f831882ff05fc1968001080905fe1f4832d006e160454882c3006e16bc2f0861d02fe1e6c231840900b610941d28511147105fe16185e30b3e007c01b85b508be16c41d283d500b619e428689b3080e020c0bf89e08b6301ec2f0861d04be262c520808308122714212850d027e16c22dac1190631160628982c30b5e178c2cf801f012e262c4d9846307a90fa61968119006e16041f48a908b5f2c4451b4581891200dc2898b5f048e28dc4d48b11012e06842e844cd88c610241b44405806e2b521f4c25f027e122431d43d5874a192458843698a26025c57e432d865a04ec48f432d823200044ab891f074a2c4403a82e112da24ec2448319827e18f2170c2c30bc6167c00f85e10c3a)) (q (ReplayFast.packedGroup 6 0x9841d884231212243448a833f122501d616183ed11da109c2f1859f095a01d2213cb8512c9016e16782c305ba0e6c13d85e30b3e016c21384a10872007c151c93b026e0a8a213c2cf00b60b0c16e839b04f6178c2cf83a9074e109c256801f00f6025c041877f0f0223e425f84aa895b24ec09b891e884f0ea41d382c30eda1dbc21388e9097e007c03d808711c212ae1eb848f171605040a6814f022e0722250c8eb0082238a21cc08d012e2412213c05b11d204dc472441d977e18ca206c03700662812202c141086d0fb608c848f028a18f21b4c01f0b320c2c1afc1ef04f50d26161832d813a15f4171c515166d0b76165848f03610b3e1678013006e2b42167c01312d50a8e1b4890083df0e6c0d841af829e0b7207ac2570321033e29482cb0871016e247841103310146171831d015e2f5a009c0510026000416180cf00b6057407a8a91035e024400f85990616103413d40f58082016c0ae80cf0026000416180f5073e1074035847509b217842f1830b054618742cf85f702a207bc00f82f7005e143403d835f06ea0aa4157834881eb01440008a1080b7033c02880130586016c07a8a910122007c2cc830b04f60e7c019895c81eb010402dc0cf00a2004c00082c300b628241cf82cf04f5016e067805100260004161862d04f6178c01b805b0b3e007c04b88e2819f004c09d813d15220104009800113cd01d607a801e80b7010401b890480a3004c00082c300b601441968a3700a3010402d801300020b0c028832d09550146067815d00b6004c00082c309562c441d285e300ea167c4fe8051130d033e20280cf00b6004c16183ed06d210121f6cb110bc6167c00f809115210cbe2498a41152203e4521432d96220b3e2f1859f003e055e2c58a90819f010406740ef82ae0fb2067c00100d300dc485405b8232004c095813b027a016c0ae8b0502a228b416782ed03162a44515849301de2a5202dc0010276004c09e89e7006616c2009c2c30002109c250805b00d20cb4206827b0bc6167c00f808d019e04fc206841704e2057435b864f002612b2196c15d035f282420e8a0c80d3010402d84a102ba109c00082c30c5a09ec03a85e10bc60c2c4f78a190c3a167c2fb847502a2007c1ea832d005e14341ba832f05520abc2c98a1480b701a402d84a1084e0b0c0d7827b0bc6167c00f808d027e04640ae84ad9366102433c845f0a1106be1d28a3700d3010402dc4a1084e00040d7813f0ee204640ae8a0d00b6283c0a88068835f04fc08c84a102ba109c00082c3095a09ec03a830b0bee0544017806903160b3c176845f035e0bda256c001074a27aa255c00113d5100e27484e50805128621382c3095612840b38033008212b413d44a1895604fc2138001058618b413d85e30b3e007c2508a09130610740418a0d0b6a2702250c13f084e000401b84a111c6104c041863111e912b647585e3011a2d12255c119027e109c2568369006601041d883a512c2102402d86790956258a256c119027e109c00084170762128450687750812016c33c8a0f0957117c1308190894300dc48084791225109e213847382562c140a8863484a7053c129818688c7104c58c4427880a00cc211c04112ad1016000890b006e28121f6c15b03910ec6244815303150da6019804112390c5631f84f909a20d2a0f5c9a7151a1334562418d82a62cba073c153168101a6249826103110006000806901ce2e340c6800101ce00ac05a806905220574161801704e62cf41b484270ace035c5ac84ad08be102426e86170b2a108c00f867f074a02244bd418d862a1462034c00101ce00ac05d802f0562056420b806904d207ac0c7818d04d2118409f861309ca043c1c6846283d701a400080e7005e0ac40f583590306048a1acc269005602d401782b1171a05640ae8187027e04a40fb84ab09660d641e2810486b311845808bc680d30fb400080e7005602d405381eb02ba2e7c03482c306b20ec413d8af313ca176418e8aff16ca26fa1f6c00101ce00ac05d802f05622e340f5815902ba105c095813b08c20fb42a1818704d212521f6c1070c261f5c3e4871b0fa507ae07381eb07d309a42498b5883d70004034811901ce11cc01580b5005e0ac415782a902ba07ac5ac825f01a6036c09481f70a060d241f48ad508f22bc20f5c0690002057408c80e708e6128401580bb016a00bc15882af055205640f58105024604a41f983ed027e07dc59e8a950a06034406c834907d210141d286688943128440b41eb88c2072413281ea89431f6423c881e83d704640c3813f08c22c040e48b3d07fa04a40f581f7094606aa239c12b027a08540c34463894212ac273852e88c306740944425813a021c4ee441d88120e7c2308678876310241ac8075084a19e208ac0bb0971039e0a8800080d301a400080e7022a0a44162c519042305640ae82e90b662e34162828b02aa12c45804115822a039c034800102ba152c20b8271081a016c5708a4108e60f54289821115210456000815d01ce04f4548825f025601a42a58001082e12540a8818c81cf11dc034854b0002105c18a80e702ba12541d8829d04e2045438a431585220a640d6c4191036206417482c500ca138a07cc51301f1039e03484770a96105c21e84950812039c02d84d90a39039e20b8271000204ec2a181ad053a) (ReplayFast.packedGroup 6 0xd661ac835f0dee156c397435f8ab215bc38443598ad615a42a986fa865f0cbc575837715a90d46533887d067700dc498432f86f20df4565432b95de2b341c18ae6861300dc3c542dd8eb600dc18482dd0f310c26013875b00861f9a176c2e905150b7613081c485b300dc3c142cf8a521aea164c35708890b16013801a854704ac1054283833a2cfa105c19d0c0106a60d4804500861d2a0ffc20b03fe1b620d4c1a9050600dc01d874a8353009c0d442838ee601043a1418d833a063212dc25b0fed09860ce81410c0106a63dc80410e9d057616382c3154505661608282820317d42ed835e81830ea420a40798526004a037c2c30351017e165806e804f017c01387f880bf009c0ae80790ffe017c03c802702ba188c54f405f80f2009c0ae89a302ba009c03c88a102ba009c03c8a3305022a9c0208a03018204ec5588ba900bd03060ae80270082280c5cf8aaf057a054401580a7016a18e44ea4079804e030403c86230fe101e601387c70f461d4c01387f3020201e43fd8b9f00821eea03cc275033a009c0ac87af00821eec05a802d055e01e20acc19d02b203cc3fe4159881204ec3bd40f3828203ca06bc08707dd017e0ac815d160a0544158802b07ca02d41ac81eb0252017c24a8629031e12cc13283c5176d03061308b9f004e03043118151153a00ac4ce8a99112a11cc05380b5057a18e44e840c184c203040ae828102a20f9414e801506b22e3c24a80d685070b2415d8896836312440d841558b6e183a06ac297076d016602c83128183009c44c826102aa046401380c101aa0a0a060c2610232035413081550546009c16280c1173e268423282c908122ab4266871715122a14543827500e61dec4e742c5933e2a442668aa884c30984013889884c309840138aa0854f0e4c3954283827a04ec5134261804e01045004155804e2ea455540d584be035206bc1591602055406b405d812e0684243801e804f0174013886c80bb01740ae8027119101760f581470506098402e82a71622176420483a503d609c45cf802704e60574311815105b20a7401580bb016a0c4c38882c5116e03dc42842c584e6102458885d9074a09c4321858f061617dc2f0861d08ca11e420f82f70e2a04ac09c850d06560d4424a888f09fa233202ec261173e009c139815d0232030416c82a708122c442ec8151005602d402e8677116d0176130802b016a2c4418585f70bb210245cf802704e6119423c885305ee04ac09c80f70ca20dd402e888f07c62332153c1eb004e231a151c15107d1098613082ed160909861308283804e22cc01382930c46229a130c027116607ac013815d01fa217446188c706fe119430a42118e921d1c0e441eb82a22e3a0f4c73b170d078e1d1844e83bb0a6446241d58b4e0a4c14c88ac839b146414c841883530adc15f88b482af2e1c46240fd85aa0b4c46a408d8842005202bcb8707461a6a013c05701fa009c046825f023203560a88bca804f009c009815701aa06a4524813715250356239808d00e6056401382c3160a054415482af056200ac0948629096a128c28183090b2603541a541ad88f60e520abc057175203f6311829c81af00ac06b818e818b2c0c269843280530abc0148078811b188c02b829d1752009c0098a1300822b4202bc47300ad017601580d7030d015e02b8b9f004e004c1618b0502a20ac40158461014e02d402e83e5171e20743da86390f55017602b8151005602d458282b1055e0aa40ac8027002a03645c7805c80af054402b40678d5a28da02bc02f00ae0ac4095812280af2e3c02b80270026284c033815680df14a423340678586023400f85990616010451f8b8715bd015e0a88057023200540ac8027005e00ac15482af056202d406b80d9030e2d64095848f00bb004c161805f025218a428185930351015e0a88119002a0f240138013005e00ac0e682ed00ae123c03381b703d2077406282b102da017c094805d00de19ac32f86590cc2131407e81d482af26c40208984804f0544013829907922e3428c4027804e188c20c402782a2009c01782b100bf04fc09140278c462ea41488119002a06b4161815d00be0544017802b039a0ac4176805709260e4c033822f036e061c062812b03c604a40ab806f003e16742cc861d06160cbc01382610d2d078e14981eb08850736015818f00ae078c03341ad8522084400081cd175206b212dc293100106b614881ac84230f2414c82c4839b0734060805e839b0a441088282835326dc0d98ae8812300245ba405d84b62614048899a809b2e142ef8b130a5a0c0c15380470666029c02e804c80b706a402d81cc84c30bfc5ab41a980b625a20c5c27b04f20e6c17f833a80eb029412f81450a5208ac10981a90c79016e03a840d00b501d602d82cf07da01d40c58261036600dc5654261806e2a4409b8a36831700dc4d44075859e0fb402d848f05860b2c03a818b006e2a4404b836883170b2c1f68119091e04ac08b818b03220b7412b83a7075200dc5488137082205343e587cd086e072425f851b0c6602841eb4075859e016c01b87a70f520fb4548807505860b741cd83a7075209ec25f85e30b3e007c03d8087095625fa03ac3ed006e2a4409b898a80b70b3c02d80750942108c03a82610545108e2c681b300822432130c0750232123c0a284a10322)))) (q (q (ReplayFast.packedGroup 6 0x226a272c2970965138e013883689bb009c4b244d9804e25b226acb1f175d134e0a08adc88ab115446044bf897e231a252c027124110d60a284a4819f033c21a44d182c60bca030c5ab00c1133604e82e28927124c5d744398826054c21c44c38a420f6c111445b8916116a25fc4771195033e0608b0e80ef0c9403b40a38822050c0674077814601da25dc027123d09261248a7d049a295a25bc1d90349109e48d8027143d09261248426842f04b40d08515042d07c614c8b86824b07c40b18124876304ac1d843b990ba12dc01b8027121502361dc808c896f217425ac04313e912c6485803d13e9070620881c081cf039c5848af689530c7c5da40e785d6039a159c0271285000e2d28002837f0acc0df4487807a20b2242c9db1352255c5668607116506a624281a9008600d44ff801b121106a624289f3035227c2242c033008200fc49782c514b51166041801e88a72d0c06c802a888b098c2c44443827211e2214c293114d001e0038aa0883b006c43c4039807200d442d441590f600cc4f943e590ba0ede01d882c85fb2a8c01b894484b7029412d4151891605420ebc55b076d04360eb810c813f0bf404f405d826e01721e6c2bf179d0ede22f83e481ab11ac06a431b85be0c6a1d3c5b90b8905ae1db83a6824705ac09143ab85ba1fca1cac03712990dae01a896286d30b0c2c94147828e0564555408590a2210c04288b48277291c09d813911210c4604b83ee86130b4c1ca41ad85a606b217dc47b14f90be617c82fb0d8a154c36142fb8ab215a436642f98d921b2c2aa86c084a31044218422d94ee009c4b441d394f2009c4b5410d898613c2024c1d3021a172402441e182e208b4128418183c2060413542d987f610ca151c1d70b7e13c210fc1d9043e09aa141c7270e52158437a425b871a1162111c369091a088a112c4d10851020e112808313b508960418225006e009c47e423b8a92160a112c0830086272a111c0c10d4102ee05d84fe83c704240f142118822050c229420b896a128c2858b62818f06ec0db80c6839f057c277409f86d60c42038c09f00e106d620481b4838b222c54880370086121a0e0c41d086d06fe1cd8b88837b12345cb41b585aa11945dd86a48353006c255419d83ca13da0cdc4c305f2127a0b0c2fb02c106361f88501086d05f616b82d5106d054613481ce827b068434740c9819209840a8802702fa04f411d8756827b110c000813c82fb1e24184874282a31d4c064802705b21fca09ec033088903263f182dd082e0322090c3c5082a1c2a064c4cd0389013602681210f86048402680c90fde063409d874e82430634095820b0242063422181310e9904860c68135025e0a8c3ea40c985460632026c26108860634095819d090a01343a6812102a20c22026c18d088604f424281a9033a04ac0cd825f0446027c03d8283044a15e412d848b0962032415d84a909760eac0df81bd036a070409d87630ec21d14108812102fa0f34026875284b7110c0c6825b090b1f2c09d875684b7124c221818d025606a4141825a827b121409d813d0f89096e0d4818d04b612163a681390ea10a0e12f828284b704ec00087c6831b0634013825a850712dc254819d0336089411180a50a55096e12d875704b61e240c6826108860634019844500021fca12dc3090eb508ee16e81a900021d6a004c00909a9088611080ec831b06343f3880505ba105c11d828300361ffa11dc23b04b60b742428479007a1dda242c03d0f05096e16e841700361fda11dc1a9052212145cf825b047608ca242c03d0f150a0e01e879c831b0a0c24284bf031a071225fc027099912162dd84bf0086134a141c4850505134e16287f2899b0b143ee44cb8a260f5225fc2c50ea50a0e14181c4897b00ec4124237846e08d401544b98082241a259c1d5113d12b6021835089570104021803712050e163088384865f242c498804512ad0cae197832a87cf009c41981a312910f7e41b803b10c101fe03f8a9087b71394273857e87a700cc2ee43cd87a60f341ef83db0d3d0f4e1f383cf07a61a721f3c69907ce1cca250c31706ee026415e829306062f3a03cc2c304f5004e5488013110e009c01b893680272a4403c84a10026222a250c29705322a1203cca8b151e01e444843f18a0a15021adc6d3004a1a2a1abcb1f031d0cce3208bd30665076e0ed84d286ab0fc45c0435386a61af433e835b0d890d4e1aa867b06a61a021aac35506ae1afa187c3c50a0e0c3c382448794ae009c49d43c58a660f121b4c2cb06d1094e09f825286670afc199447385761e3a233c2b90b9501b609f806c8093132c024415d857a0572230c0c30a7d113e15f8b06888b06a43df444385ba203a018c2df00610b6e1da830d0a6e2db41758b6084eb09d416d443985d62c92213c24f1529108e09585cc883f144428b8a94883325c453f803511990ede1db8aaa882b0c3c28383e5861e0f921e2c4150a0e0c3c1e244158aa6156c2a7870687cb15943a0430f8ad6155c18743c58aa61534381430f8ac21cfa12aca5d14e60c0c4ca423b838212f418740e3836e095411d80e2873f12cc319427d873e09f21dbc13b026a287a1d3caab10f204c4433439f873e0e8c439408f857e023a1b4c52117350d7e2bd8430817302e41b841cf87162b1a0d1c02700b501260e780490345) (q (ReplayFast.packedGroup 6 0x8160f781fd808622620f7c10100f2152c02e81ef033a048c0d682cb056e11b41be85350e56084452b81fd03e20c242fa85f90bb617c413d839b082210c42868339068215cc33a820906961ba20fec399171a129c33a80db0e0a08340fe86cb023e1bc20f8c29314c107be0918a5c83af063436541ad8a8e1304179401d803a19d20cec10108da0df429a854b00ba0e3c0aec1210e56091c280843b050504060f7810100ba05720ccc23704d5057602188c88247009c03c410180f201740138a7a80f304044ab8079020213d203cc10100f2299a090c72b04721bd2080c079082a00f403c803710f903661c7872a80f301e445980790246036444c815d11860174090854b119211b429a82f9033211b415b82cb0201066614881c5011a06b4422410182020c220aec89911860adc06fc1f111890366436807980ba048c09082cb0a9601e454880df058605741e4805b052228dc17c8b3d00ca06642a580a1064a0dc418a822f01b2075a0ccc4e507de165457f848482bb01e4566854b024601e402e8121152205740f781370596067429a82070a96048c03c805d0242037c0ae81ef0a6a0b2c0ce82c3040a14d402e8121152204dc2a582cb033a0662103c19912b9081654881370a3626bc05083250342025c1a58664833311a40cc41ef80ba2b4a0edc1a106222bec07d415d80f228da06fc0791541033e0a080ce80f3048c03c815d14ca0f2402d829100ba04841be81db08da100401b8119011a071447681a1012e1b9406f866283b7017401b84d882bb081402e8079024604842a5815d072a11b429a8037126e04dc17c8198835b0684374407980ba048c0ed8079006e259a03cc2bd02da01e40f88037045901e615e82cb148e0a640d685f50bb607bc03c41db83b6081601b894683b7152c165819d024205741ca846d0a6a00dc49b8137033106761f885410a020d7a0ccc1410d9505760b6819c8243152c2948199014a051412f853107e22e4c090412383b622cc0ed8acd03b601bc102812302ba2a4456582df0a6a05b4064831706f206e41a482c70a2a24743e6812b0c0617ec2ff86250be217b41858361004a081c523805b02322e2c1488191046a053426d420788d215c422383cf079609ea091c20503b6152c02e8ad9148206e40918a90840b076c0378aa3145e05741028a9083b72994103806f0a9601741be88c908da14d40ed82e710de07c4467838f0e560be611c84c116b10b9e0ae805d0a96081c464853508da0df41c781c50e561454280872883b701742a58207119214d4236837d113620a40ae88870a2a076c2a382450a0213041ad41db910e1cac39f814103b6038433a809b107d076e365819103b61c12103ca65006e05b40ae820705ce13720f8c29909a607c2173c4bb037224ea103c03700de067417e8937040b04dc196415d8a960174091c25f086a0fb4260812302b9076e10381db0dd106e609b8348833b109c01b88668247051409185910c79048e02e819d024606e411c838f00ba0bec102844b02860be417384a9025e14aa173c37d070610620dcc38f05cd048e0ce805d028610cc26783af09ee0e5c0dc81b70245067602e814504be10cc2bd85410242133c0ce43598086121a0ebc35903ae0f142b6855d0e790f160eb83590e0a155438042fb85f611ec212415d86560e3c0eb406f82ba01bc1e2889688f711a423e8a7085f7120417d846d15050ae615c847a8963159425e433d85860cf2163c2c7099907c615b81f0837b0b2c0de419b89be066a06fc0df00290fee05e80ea8407092c101419d833a0fea102c727040a1ca21fdc3fb0321112e2258379070629aa225ca7f06fa29a2173c32b050508162a6872a83870b9c22581c3051d027604e8a9083f707ec101c6eb0db6080c38142018962080436b82050dc10a0e14184e70e5a15ac37c44e78aca158c2af86f6897b153c2b186fa896319b433382030cc10db6173844b06da0a3a255c51911651096536851d117100e601c81ff896212ac02284bc83f707fc37381fb0ddd022e0458a90813b027445a809b1085027604e80971355022e212808b116912a645a84a9116d0f1615e84e6861f14dc1c5858683af0d642a287270aae1bd2090c3c502420c3c0eb855f0e11062e095818a8a730c341ae43d392b200cc45a426d87a62502063c0c704d914be14c8a768a5700d448e452792b209dc475451d806a257228dcadb13be02bc3bc43cd84ee26a21abc09907990bee23f82fa865f054441c4259826e146a01cc039065d056e0ad853904b20d5a1e6c379062e0f32269c73b03590f3618183cc80bb2dac26984ac80070684188805d0006166228dc3a309fb0b0c5bc44ad89fa100e256882d080613f223dc38308f60bda28cc03512ad13f627e8956825b0424096850b8342015a284c03f112d141e4e1803f10a1141602283b88a07010c4164415905a010c4984403807a0d421e9c3d3112d03be08c8b3d16a2100c0318065160203bc31040398072105210bc09b0496145459b8605042d13fe09b8a2089fb299c27ac0351165136e5808b3c8117022c428434b859606ac26d852706951396041808712fd0c161808305093d12a61bc88be88b7027404c8998877b0a4c44c4387859615da087c46104d2043c25485d3070e02f427a80ef0a760ef422d428185021392273c2b70572) (ReplayFast.packedGroup 6 0x2e342538103013e0ad2063c2cb15aa0e3429080330c9a2a444ed8133010e025414881cd08220bb45c68b1b171102ae5508acb159e28dc09783a3079902a60cb81330a462a4204ac52105960da40df84fc812714bc52e408f83e22972040c5d5052e0a6452c407980f2020452e408b89d20a32040c07900360d4203cc08100f207f2040c079154101fe44b838d014a098c074899f014e02d431c89d280d3225c517801702b22a4403989d3063a035c034859480f301fc03c801b0a0501fe01e80788073006c01c407d85fe000a03cc01b095501b601e896a80d309d45b58aa6806b00d448e83a50a4d017e1bf885c80670e340528263006608940b240539706089a019c38d0a4a1112001c097000500c6098813510d500a60188029003a00cc50388b7007e29aa019c031005200cc020804510fd00ce00e80310052217c02189f6806300a40298031116e00cc013895a806300a402980310082014e00e802910be281c01b8027121d00c601d8027106100a6018806d059601a41c08029003a152c02e80930a6a01e402f8a9104de092403e887b0066014a03ec54b08de1c142a38b8307e2022a029c54b049209bc497805300ba1bec2a384c1048a00aa02fc05300bd01e600e802900d201b401880930a6a0e042a5805d042209bc124807910f6214423780a902420334382407980520074034806d006201e4049807d042201fc09582df0a6a0e04161801f0b2a17b43558507139101f604985350596152c02e818d04222a4413782490d6a1c1423784ff10f501e601880690052142452d4031804e00a4034806d003a152c1c9814100ba01e4548810d0a6a093416583810a96063401886fb00fa0204415407d806604dc48e40798a9601741c081230a6a0e4c165854b028a063429482ab042601f41a1873109ae157c258872f04ba13e2036c069070200a400e854b00ba0e440368a9100f20364137808f15b211bc534408f849a0e042a585150df2140437d8535011d020605580c70d0d01e603c8069005201b4548806f0102009c1e9408181020b7c29a8381062e025417185fb0bda0d840558027105606e448e408180ba2b6445e81b9148101e60348029003a152c1c8805d01b60202036c02900d200742a5839100da01740498535070201e4049846f14cd024e02e808f8c5629c2040c3810a96296c553846f049e14d4090406d803a152c1c88069070200a402e814500da047c03ec54b02421cac123850109820a0c16c818880db040400e854b072201a41c0802900ba047c0918469011e01f445a81af00da03cc2a388510102037203ec3810a96017404981af00da03cc2a389dd00fa0372049c3810a96017404981af01e6151c06ec0dd0ce1023e16f81450702017420881af024a22d4415831701560d8430485fd011e210a092c54b0a8e0e441c0803312b2257404986710232049c10d819082470174086411f8a6a043645e8033004e2582080c01d0052036a06ec21b043a12c439840db804e09b2034c01d00522812029c54b072500c60c686c4805300a400e85048053007401880530052152c02e888510ae14d406d4029804e014c0348031003a00a206dc39306fa152c03c40298282152c1be805d07be14d41658028819b071c341406980620df400e854b00ba0e440298069004e27d4066888481b309bc12486f4819b14d403cc72b0242151c12280cd0d0901a61be854b07be14d40ae4053803a00c402e846d00a6009c442405388da0f7a018c01d0062009c1774031803a01040344029831a0a9a00ec01d159a0074461804300f200740f58a74803b152c02e81010062036c237801d04222a44086801d0422036402e854b020214d406d846f0062007406e802904222a4412582c3021a28bc548870500a6267a06ec01d00e601e2014c01d0202036c23780310a96017401482111522043406cc1010a6a00c406d846f1522092c3828a9110d6210c029c1a1096e1ba2014c01d0596040406d846f006214d403c854b00ba00a4548813303ae0434548824b08de0b7c29a854b0e0a139454881330196007c33a859d01ba034c31286570d1a014c11b816d030209ac10f86a303ca1ba40b7873d098a111c1e882a2811714040db8203160610c2014c211003b036c01880291522092c00e810108de14d42a5805d09520e3c0904029803a036c018810100f2152c254846f0a6a036200ec10101b611bc018853500f2152c02e801d1522022c08680b5152204cc3658bcd0056047c014408b803a2a44125846f0a6a152c02e808b021b151c5c182390a8214040db84a3034e080a045c08b0cea1c14070832b0e55007623785350a96017400e8411028604942a386cb025e28e200ec46f0a6a152c02e83790822050c09285470e561b2c00e80e102e61c1206cc05d0822050c092854701b1036e018812314cd00c603c854b00ba06b40ce8205056e07bc080846d06fa105c16e853500f21cac018804308521c7414e83c90422043436a802b02e2036c382410d8a6a11b415b8043061217cc2fc862504e6191c18d85ed0be217d42ed837d05be05240b1815f0d4e0a94205835d0ebe1d644458b010496195c2ba8bc9021a066c317403188da0df416f82e9005e052401882f70522129c144809f161d00c6174846d06fa0b7c29a85f90be600c431285ed076a1a9c14782a50a71))) (q (q (ReplayFast.packedGroup 6 0x160c00b81e7013e0054147829106aa226401582b7108a2314436812d111500ae43588b91522210c1d181090279007e005804f0062007c015889900061344026801b0146050c1fb83f9039e00543af8b008057013c00f800b1132000c1e4845f00361234459888b173e232c15b842916d606b412588451192230c1be853506121d643ae85f50bf2176c2f88bc904f615cc2ba84c90602143c43681a1073a127c31784f1039606940cc86dc803f013c5b58031000600f424b805700162264001845f009e2dac00588b303aa0adc015801f118a04b4436402b91222224449803510c9007e03d884a8017010c0058aa0802f06ac22b81a503b2128c11d400b80860b0c034804f173e00c4001804d001602ac17484a7007a2f340538057152204cc2728779003e166403c8066801701a402784d10062000c026802d0016028c0a183f707f2073c00a88071601002e0278b6b173e000c034802d091a06b41e4800b15a600ac14883f307fa0ffc0078b9f152204cc56682c304e6005c01880cb00e6139400f833d09fa165418d8ad5049614d401781bb03960c4c27082c309ca007c2cc85a5146e276c4d4839d008e18e40d08305009602b4030402f834a066436e86910dfe195407880ff009100ae0018a9102660134018848d100e2e7c5668b6b15a606b4161802b005e01940318452805f2e7c0018a91026600c456682c308be0054083811b07ea01cc0cc84e5003e16742ca85c704e6276c07b8ad5049614d40bc843f0dfd00ae001848d173e00bc02c806300ca2dac5cf848d035a1344026802b085a073c1a98b01014e02d43d986390f5100ae165864d100e10441658b43005604a4068820b0c5100be001804d002a046c0cc80eb100e02ea016c0690062000c01e8057006201a4001803d0a420e34165804f09a22dac5cf8a91026601e414e8369011a0abc1918b91005e00b42a4820102be034c0688583002a079c08e4069809e2dac001804d092e1264055804300620b140b58aab028e2e7c5528a9900fe01a203ec64b0029015e165838d014a028c12d816504821132027c359095500c60188057113100c6018804f00862302027c04f003601745cf806f0062000c026805701fa0214055807900f902160278b9f00360174018805701fa01bc001845f010a123404e809311ae211c06e88aa813b22bc46a884b052611742334085809e2e7c00d805d0062015c07e806f03aa01f603e88c280f7212442080351075015e0218030809f0d64018caa1000600c42a5803d00de12ac00d8b9f009e210c45a88b709520c5c208886b042e2a440a1812703da07d442880850665013e5cf805d009a02ac0278a910286015c51d83eb025e26b40d98ad680af2e7c2a581ad06560e3c569853501ae1b12027cacb02660d24566403d893a017424d40319542000c01e80310036123456a40319166000c01e8031091a0daa01ec4ab1166035c5cf80790006006c02e849b00de0c1c003803d06ce148c19e807b028608a4358822b03ea05d40cf804f0106015c4d740798036017414881cd171a08cc17684a702be045201ec01b00ba000c04e833d052207340668b8d05da0ba4156842f02be0f1c5e6839e806b0a540f1403184320b140188034800700f403c8003173e00a201ec03d06a10376149833e807b03cc01e8043000601e406e801c81e701e4001801d173e12aa06ecb9f1059036e1be8931173e29d206cc2d705a620c2063c2bb05a20a4c2a884fa81830b04190844e817f059c1388736812b179414282db03a100ce14c8968800700cc0018b9f06a100ce0018033173e0d62044c5850b122bdc0ef81fa809f28e404489c48067299c4598003173e1462001c00310fa00cc0018079009e025444c82b7082e0b74165875f1196211405f838d0a4201ec05280a11116214c0238411171221b41cd80c103420d0c17f8b7d04fd02fe3af82231195025600188990006230c037800300f2017402780fd082e0b7401984870156024e214807d918223244228377170a11c42a84033800621f40018899009e000c03c807d03ba0adc16588cb118a148401988451116104421b886d02560424285407d9186077446288c108fe119c22e8844809f22cc001c079000601f4049804f14fa297420b82dd0156023c05f838d098601ec04a812b082206f205fca75082e0b740558a7314c212844ca40ab853616cc05f4093800601e4055804f14fa29740198a5701260e3416585210c9a120c21180948157000c03c805d00862974054ca7504aa024c5e4830b0bee0af453b8a7314f60ddc0ca407d86a2013e021800394ce2b3403c8451015602a402e841700fa0eac5548aa70fea088c1c6852100f6029405089d3133e011c18e8a9102660b7c3fa841707560b2c517825103420e6c1d480c103560d0c17f8003009e0a7c2d485a30b7a189457f80fb16ca05dc0b782c90dc901f603c8ad500ba0e3416585210c9a0f6c1618273100a2b4c4ed89a90446029454881330c721dec0538407005a2e2451b82af073601f41a140a9959a2a84228807915aa01bc02e8acb15a60c5c05489db1352031c06bc12f146d031e18b82730c721dec0538407005a0aa406340a9979a26a415482b1018e04ac05440c78606026400f82770b360e6c5898b7e815711440558aa100f2017406340cd85220734176823305d2) (ReplayFast.packedGroup 6 0x7e40ee837506fa004c3af886d1196110c02c826911921434044815b02a6003405083d70c26063a012c0091185006e0b28525027e044c1f1401386fa21b4465844309162322004c0090026006c201401f800627d2009c0090026011452e401380062802007c38315590026045800902da032400f82e507c2003c08c829b05160efc12984da801f22640ee800f00120c1c034801304e6009c15d827d04e22f2432285e10bb2177c185861d162617dc0da88c9010e115404282f705420b5c0168330803f002444c800f003e046409f84930c7a115422f88a7018e21b200fc429053a09f4138806900a5004e00788c08013022c0078899002600241dd81dd003e0bac21e80cb059a05b41a7815308722ce413e827108aa0ecc20f80850da202fc39281c306c60d9439c87210d1208c402a802502960e9c058401f911a233c23a843910de018446940098012004c44c800f059a054c21c83b3083e007c24480e7165d007e214829d04fa09c438c4009819605b400440139132003c460801305ea0714464886d0a2e211420483a50181004e46481c5088621b2007c00f002600e442c81ff008a1072009c08b001f003c00983bb000609c421c8085113209f40ee846105ca0f840b680c915ba007c13281850e2a118c1e18287039202f45a6401f88c20b941f0816d01920e2400f81110c262c041fd401f82a6104c23082e507c205b4064818f003e2c041e18104803f0b941c4801501d60db41a6823c801f000c00982e507c205b40648389173e0c7c15d817d001e0a6c08c828b076a0efc26d825701860dcc0748b33014a14cc11f82431116063c0c3845f025604a420388c91196110407c400f918a004c001816d0192003a009c00302da032c1948008801f000c17283e10712003c12f83e3014a018c07480c303e5003e43682bb11320a645c385e10c3a071409c87351191002606483b9173e002422f846508ea11dc17a800f0026226c41788a910de234c588838b0061004e175847708ca117c5cf8003071221b40098057021e228c41c8b110bb2179427982848027000c21c8084801f234400183891142138c3b488af11b621d446f8b1104d20fa42ec81490b420f74053814d029e03ac00784da80130ee406480090026007c4374031812a176200fc0130006226c45484fb0bc2187419a8439111a234c09c801e80270bac001831f07121184595803110da004c08c8489021e03bc148804d04be0f8c207818e809b000c08c889907620f540e285131195004e001889f09660cd421c80130276132c46e403180060f24138886d009a0cd443683c900060c7c1758389173e004c01881d500d60f542ec850d0a2617940a88839116207440a98b2f061a2d341b783270a7a07da018c0030792004c43683a1112a20fc14b8030809b0f240018139066a004a004c3b90192002402680031136234446788a910de031c1498479023211540958492809b21b44628b9f009a023444a8081085211e2046c04d0119023e129817f09b502361de889908f22322026c00302320e2409581391116097c1f180a5030e038c0a68b01095e2cb4026400987722e7c00182bb011a002444d88d1105e02444544009946229342528009146902361e4827107722e7c001834f07120234072808f0d2a0f6438a86b70e2612540c1818502f6152c34986f30d9e042c0f083850bad023e1e48271000604ac09c801307c6029414e83d90e2a12540b2852509d902364338875104621a4004c06b16ee0022043c48b04be054418780870a3e0eb2043c08704be05441c582208117009c1f24087891609a429b838b09a9021623a847711b902064aa8037115d01fe013882c80f7050424881b1175e0e6c08380d480f301041db407391820ddc4614069908a0c0c4604067814a0514294853107c60f04167402f8a42124401740618a26016609c83d480af0e24457810f1161014e183870c809b02941a2404b891e033a024c8c30326214a00bc041002d00f6275808a805f1044202402d8a1a1444197401792220174489400b8a2e0afc1d2869700161784152837a80170afc19b86968007002c52e804900ba00bc5cf800b00060134016803d009602ac00b8052809700f401682b7009200bc5cf80210016000c22f85c3011e012c2468a7d01b60bdc2fa85970bb626545e482ff04aa21f41c38529014a062c22c404b807a00b4024805d005e2e7c005804b00a702a443e404b802e00ba01ec00b10fa000c017804900ba015c02680ab007a2e7c03c82e9179a002c52b802d0152014c0254057805a002c02b887d0016000c024848d14fa00bc5cf85c314ae0adc010845f011e036c17b85f50b2e26541888a2280af002c43e804900ba00b40178b9f001626540408003007a295c0548053859614841c68097173e015c15b80531445015e54082591449014e04b864d026e09641b489cd055e2d1c31c404b932e26244be808704b1012601782c50016297201ac0af008e01440aa8ba4805f00bc005887c8063068414e808d0dbd00be016800b067500b60058a6680570a2c146816116ad007e1d28346802f000c01e852504c60594052838d009a2e7c07684af00ca10ac1e0816900a6160a005c031000601340278b9f16d61344005801f0b662e3405582e9094e057c01e8497161e2e74580838d0a42015c19182670a92)) (q (ReplayFast.packedGroup 6 0x40048107023200bc00f801d002e071400280750d5e019c03b8491005a0dd40198083006a0082002c0090232007c083801d002e07141d18031000200bc0b680c904e600440038099089e09dc2ec85df0bc606bc57f852d000a184c01980b300e100260008273005e00c400e80150022001c04c814100260084004829103460d5c0d98b8504b200b42ec85df0bc607142638aff0a5a00140194015803a00c4000802f0032002600a806500c6002200cc2c30522068c5c383c90bb2178c14e8aff0b3e0c440e28b6f00ee00b43038032802f0b0c1d1813703b5003e00c8024801b005c013800b001e000c01f800c80330174015800b0036002c0178001081900261308008800b0064023800516d10026208814109de2e845ad400580460012003c009000d00ce00489da80630024403402f80122b42016c009159900ae0048aa0805300244d4402580122b4a010c00915a9007e0048ace803b002451b40178012255a008c0091595003e0048a66801b0024502400b9166002600480430059002600480170016010400e400b801200340124009805a01040168009004e000c25a4009805a0104004800b00590026007802d001a12e41a78011001a0024001848f023205040148baf129d003e0168041005a003c005c4ad00560044006800902320504005890b00220464004848f053600f420b82dd01ea136a007c02100120044016800d0f0a241c4a289471236000c1f6801f091e04640a0845b126e003c4a78191026e11b432e80e10d81008601084ad069e00241658011001a123c017802912dd00ae00883c90772000c019805a804300b40208021005600441e48009091e016c0198b6f005200c2019c00d0ef900ae008800d120e00ac4a3402d805a011400bc017004e21f2016c017004e008600183b8802f003441640118022008400b80270082000c004805d008627e200bc00d002200240108417002e000c0068011004b002402e84d8804300840088025008a009c001800900ba2182012c021004e0044004805d11090086008800d0012017441b401f80420022008c01100860044022801102da000c42e40118022010443e802700f2004600f800d004e0094016890b00120034013803307ce11ac15b82d509761e344b28011170e299418585f7057225bc010c491004100b6006802712160024006802700660f9c15b802d09762e1c2f1830b0b3e17dc0ca837500ce24ec18888ec806300241658027001a00bc5b78972805b003403f4025804e00344a1401d8012017400189f8802712445d7400d807600dc006885d0026002402e801d08d6232200ec45f118a0024001814100520072009c00900ba004c46440218012000c0a0841705ba2dc2009c46b08da117c00480030282004c00ec119175e232a009c0090006050420b82dd0eca2dc446e4011856e0a64010400d8022217400680130012000c44c801d05360fb42478b3d10da0c1c03484210dc607140d08844803b0b5c006889900e601bc0ee82f70bea176c0ab886c801b002400182cb004a123c00e800c804b00240018899056e0b2c017886d1186037c4654013802601bc03982d7113210a417b85f50bb601a413c402183d2119a009c0030012017401082f10026123c00e80090596105c16e804b005e1daa009c0250012017400940258012017401082f10006105c16e8755112a227402580090006017445082cb113e0a0420d85e90bce11243058b0f00f60c94451884f06fa0142008c02500222174172829b05160efc1f08009082e0b740018119091e136c12b814f031d0046012885d005a22640ee8009000601bc16b830700d209e418585f705ee1154248870f002205045d7402d96de0022012c3b9004a22640168003001201a40a08003060e0024247811907da124c0c881170d72115444580c50e3e1b8c070820f0cdd00b6012802b80120b2c001848f07da050405c81c0804b002402e889900270adc43688a7118a0244464400d805e232a004c009001a0b140368009002600dc0e940138012231a006caab00130024020800900260094162800d1215009600080028027004c02180088037000c0d4401380120104006801313e2009c4834013801a0acc001400d806e002644c82c5095a2264162882d00760022005c3bf029a0412004c85d0036002400680730232226416280d91182002c18c886d0ebe05b4064801305220092005c89910da07140058844803700244618899058a20b400681190012226416280d9003600ac22f8477042a064409f888a8057222c052825f0ebe05b4064802b05360092015c86d085200ac4538b1106ea0df42ec80e91196168405382e107d100ae214801310d9006e00680091132006c23284bf0f22232200dc86d0272006c46483bb114e031c1be87911195006e1d2875f02da032413982bb081211e423984290c2e006c024402584be0464047401b85362cf40318119014201f401580b7077e136a005c1390606026c005400d91320b14027800c80270aec30a400d91320b1400480d905760774006807300260c2c2fb801b05ed0036012889901920b142568899058a002406c800d003711d4462400d83ba00341db8030801b077415d800d005a0dd41be81c51196029412f801a80630aec02f861510a900360ee82bb001a00b617b85f50bb6004e588886c801b) (ReplayFast.packedGroup 0 0x6800b005210340158003001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17169 : (runProg 6 (evenMask 217) (s17169,get4 s17169 0) p17169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4565 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h44 h66 h68 h85 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17169 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6574 u44 44) u108 108),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1506,(R (R (R Z7446 u44 44) u98 98) u108 108),Z1506,Z1506⟩,Z2697,Z3746⟩,⟨⟨Z675,(R Z6978 u70 70),Z675,Z675⟩,⟨Z1765,Z7678,Z1765,Z1765⟩,Z2879,Z5221⟩,⟨⟨(R u91 Z971 91),(R Z7068 u82 82),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2126,(R u121 Z3132 121),Z5747⟩,⟨⟨Z1238,(R (R (R Z7181 u44 44) u74 74) u108 108),Z1238,Z1238⟩,Z2445,Z3312,Z6128⟩⟩,⟨⟨⟨Z300,(R (R Z6884 u70 70) u74 74),Z300,Z300⟩,⟨Z1546,(R (R Z7504 u82 82) u104 104),Z1546,Z1546⟩,Z2775,Z3818⟩,⟨⟨Z701,(R (R Z6999 u70 70) u98 98),Z701,Z701⟩,⟨(R u37 Z1879 37),(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2930 121),Z5412⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z7089 u82 82),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u101 Z2307 101),Z3198,Z5826⟩,⟨⟨Z1324,(R (R (R (R Z7250 u44 44) u74 74) u98 98) u108 108),Z1324,Z1324⟩,Z2554,Z3382,(R Z6185 u74 74)⟩⟩,⟨⟨⟨(R u8 Z368 8),(R (R Z6908 u70 70) u74 74),(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u91 Z1596 91),(R (R Z7544 u82 82) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2827,Z3891⟩,⟨⟨Z759,(R (R (R Z7016 u44 44) u70 70) u108 108),Z759,Z759⟩,⟨(R u37 Z1911 37),(R (R Z7779 u44 44) u108 108),(R u37 Z1911 37),(R u37 Z1911 37)⟩,Z2946,Z5490⟩,⟨⟨(R u85 Z1125 85),(R (R Z7129 u98 98) u104 104),(R u85 Z1125 85),(R u85 Z1125 85)⟩,Z2371,Z3258,Z5872⟩,⟨⟨(R u91 Z1385 91),(R Z7299 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2632,Z3512,(R Z6353 u82 82)⟩⟩,⟨⟨⟨(R (R Z590 u4 4) u44 44),(R Z6944 u70 70),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1647,(R (R Z7653 u44 44) u108 108),Z1647,Z1647⟩,Z2860,Z5117⟩,⟨⟨Z819,(R Z7037 u74 74),Z819,Z819⟩,⟨(R u37 Z1973 37),(R Z7813 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 (R u27 Z3014 27) 57),Z5615⟩,⟨⟨(R u85 Z1187 85),(R Z7150 u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2406,Z3277,(R Z6078 u70 70)⟩,⟨⟨(R u91 Z1425 91),(R Z7375 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2664,Z3639,(R Z6461 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z6605 u104 104),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1512,(R Z7464 u104 104),Z1512,Z1512⟩,(R u37 Z2703 37),Z3752⟩,⟨⟨Z680,(R Z6983 u70 70),Z680,Z680⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7692 u98 98),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z2892,Z5301⟩,⟨⟨Z1002,(R Z7074 u104 104),Z1002,Z1002⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),(R u121 Z3144 121),Z5751⟩,⟨⟨Z1249,(R (R Z7203 u74 74) u82 82),Z1249,Z1249⟩,Z2465,Z3316,(R Z6138 u104 104)⟩⟩,⟨⟨⟨Z346,(R (R Z6891 u70 70) u98 98),Z346,Z346⟩,⟨Z1550,(R (R (R Z7515 u44 44) u82 82) u108 108),Z1550,Z1550⟩,Z2779,Z3835⟩,⟨⟨Z728,(R Z7003 u70 70),Z728,Z728⟩,⟨(R u101 Z1889 101),(R (R Z7747 u98 98) u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2934 121),Z5437⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z7094 u82 82),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,Z2329,Z3204,Z5848⟩,⟨⟨(R (R Z1357 u74 74) u82 82),(R (R (R (R Z7265 u44 44) u74 74) u104 104) u108 108),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,Z2578,Z3418,(R (R Z6204 u74 74) u104 104)⟩⟩,⟨⟨⟨Z475,(R (R Z6913 u70 70) u74 74),Z475,Z475⟩,⟨Z1620,(R (R (R Z7549 u44 44) u82 82) u108 108),Z1620,Z1620⟩,Z2834,Z4922⟩,⟨⟨Z776,(R (R (R Z7020 u44 44) u70 70) u108 108),Z776,Z776⟩,⟨(R u37 Z1915 37),Z7791,(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R u57 Z2954 57),Z5503⟩,⟨⟨Z1148,(R Z7133 u98 98),Z1148,Z1148⟩,Z2379,Z3263,(R Z6040 u70 70)⟩,⟨⟨(R u91 Z1393 91),(R Z7335 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2647,Z3568,(R Z6368 u82 82)⟩⟩,⟨⟨⟨Z639,(R (R Z6950 u70 70) u82 82),Z639,Z639⟩,⟨Z1652,(R Z7661 u104 104),Z1652,Z1652⟩,Z2864,Z5151⟩,⟨⟨(R Z827 u72 72),(R Z7042 u74 74),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 Z1997 101),(R (R Z7820 u44 44) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 (R u91 Z3040 91) 121),Z5649⟩,⟨⟨Z1193,(R (R Z7154 u44 44) u108 108),Z1193,Z1193⟩,Z2420,Z3281,(R Z6096 u70 70)⟩,⟨⟨(R u91 Z1430 91),(R (R Z7403 u82 82) u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2670,Z3649,(R (R Z6468 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z183 66) 68),(R Z6621 u104 104),(R u68 (R u66 Z183 66) 68),(R u68 (R u66 Z183 66) 68)⟩,⟨Z1519,(R (R Z7470 u44 44) u108 108),Z1519,Z1519⟩,(R u101 (R u85 Z2736 85) 101),Z3762⟩,⟨⟨Z685,(R Z6988 u70 70),Z685,Z685⟩,⟨Z1818,(R (R (R Z7705 u44 44) u104 104) u108 108),Z1818,Z1818⟩,Z2900,Z5372⟩,⟨⟨(R u68 Z1021 68),Z7079,(R u68 Z1021 68),(R u68 Z1021 68)⟩,(R Z2220 u108 108),Z3172,Z5762⟩,⟨⟨(R Z1253 u72 72),(R (R Z7214 u74 74) u82 82),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R Z2485 u104 104),Z3337,Z6146⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6896 u70 70),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u27 Z1572 27),(R (R Z7525 u82 82) u98 98),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2800,Z3861⟩,⟨⟨Z749,(R Z7008 u70 70),Z749,Z749⟩,⟨(R u101 Z1896 101),(R Z7766 u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2938 121),Z5455⟩,⟨⟨Z1108,(R (R Z7111 u44 44) u108 108),Z1108,Z1108⟩,Z2350,Z3210,Z5852⟩,⟨⟨(R u27 Z1368 27),(R (R Z7269 u74 74) u104 104),(R u27 Z1368 27),(R u27 Z1368 27)⟩,(R (R Z2592 u82 82) u98 98),Z3443,(R Z6261 u104 104)⟩⟩,⟨⟨⟨Z512,(R (R Z6924 u70 70) u104 104),Z512,Z512⟩,⟨Z1631,(R Z7559 u82 82),Z1631,Z1631⟩,Z2841,Z4963⟩,⟨⟨Z804,(R Z7025 u70 70),Z804,Z804⟩,⟨(R u37 Z1959 37),(R (R (R Z7800 u44 44) u104 104) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2975 121),Z5575⟩,⟨⟨(R u85 Z1177 85),(R Z7137 u104 104),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2383,Z3268,(R Z6058 u70 70)⟩,⟨⟨(R u27 Z1398 27),(R Z7353 u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2656,Z3604,(R (R (R Z6376 u44 44) u82 82) u108 108)⟩⟩,⟨⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z6955 u70 70) u82 82),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1658,(R Z7665 u104 104),Z1658,Z1658⟩,Z2869,Z5177⟩,⟨⟨Z898,(R Z7049 u74 74),Z898,Z898⟩,⟨(R Z2009 u104 104),(R (R Z7832 u44 44) u108 108),(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R Z3076 u44 44),Z5704⟩,⟨⟨(R u8 Z1209 8),Z7158,(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z2430,Z3285,Z6109⟩,⟨⟨(R u85 Z1475 85),(R Z7424 u98 98),(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2676,Z3668,(R Z6534 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z6638 u44 44) u108 108),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1528,Z7484,Z1528,Z1528⟩,Z2758,Z3811⟩,⟨⟨Z689,(R (R (R (R Z6994 u44 44) u70 70) u98 98) u108 108),Z689,Z689⟩,⟨Z1830,(R (R Z7733 u98 98) u104 104),Z1830,Z1830⟩,(R Z2909 u104 104),Z5403⟩,⟨⟨(R u68 Z1034 68),(R Z7084 u82 82),(R u68 Z1034 68),(R u68 Z1034 68)⟩,(R u37 Z2285 37),Z3181,Z5777⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7238 u74 74) u98 98),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R (R Z2537 u81 81) u97 97),Z3375,Z6158⟩⟩,⟨⟨⟨(R u8 Z361 8),(R Z6900 u70 70),(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u91 Z1586 91),(R (R Z7540 u82 82) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2804,Z3868⟩,⟨⟨Z754,(R (R Z7012 u70 70) u104 104),Z754,Z754⟩,⟨(R u37 Z1907 37),(R Z7774 u104 104),(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u121 Z2942 121),Z5477⟩,⟨⟨Z1113,(R Z7120 u104 104),Z1113,Z1113⟩,Z2358,Z3246,Z5862⟩,⟨⟨(R u91 Z1380 91),(R Z7282 u74 74),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2621,Z3465,Z6302⟩⟩,⟨⟨⟨(R u91 Z548 91),(R (R Z6936 u70 70) u98 98),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1641,(R Z7643 u98 98),Z1641,Z1641⟩,Z2856,Z5078⟩,⟨⟨Z810,(R Z7031 u70 70),Z810,Z810⟩,⟨(R u37 Z1969 37),(R Z7806 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2981 121),Z5594⟩,⟨⟨Z1182,(R Z7146 u104 104),Z1182,Z1182⟩,Z2395,Z3272,(R (R (R Z6073 u44 44) u70 70) u108 108)⟩,⟨⟨(R u91 Z1421 91),(R (R Z7363 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2660,Z3632,(R Z6400 u82 82)⟩⟩,⟨⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z6972 u70 70) u98 98),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1734 u2 2),(R (R Z7670 u44 44) u108 108),(R Z1734 u2 2),(R Z1734 u2 2)⟩,Z2875,Z5213⟩,⟨⟨(R Z908 u2 2),Z7057,(R Z908 u2 2),(R Z908 u2 2)⟩,(R u57 Z2067 57),(R Z3101 u108 108),Z5736⟩,⟨⟨Z1223,Z7169,Z1223,Z1223⟩,Z2438,Z3301,Z6121⟩,⟨⟨Z1500,Z7432,Z1500,Z1500⟩,Z2686,Z3694,(R (R (R Z6544 u44 44) u98 98) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1507,(R Z7451 u98 98),Z1507,Z1507⟩,Z2698,Z3747⟩,⟨⟨Z676,(R Z6979 u70 70),Z676,Z676⟩,⟨Z1787,Z7683,Z1787,Z1787⟩,Z2887,Z5264⟩,⟨⟨(R u91 Z980 91),Z7070,(R u91 Z980 91),(R u91 Z980 91)⟩,Z2135,(R u121 Z3138 121),Z5748⟩,⟨⟨Z1240,(R (R Z7194 u74 74) u104 104),Z1240,Z1240⟩,Z2449,Z3313,(R Z6130 u98 98)⟩⟩,⟨⟨⟨(R u8 Z305 8),(R (R Z6887 u70 70) u82 82),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1547,(R (R (R Z7505 u44 44) u82 82) u108 108),Z1547,Z1547⟩,Z2776,Z3823⟩,⟨⟨Z707,(R (R Z7000 u70 70) u98 98),Z707,Z707⟩,⟨(R u37 Z1880 37),(R (R Z7742 u98 98) u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2931 121),Z5414⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z7091 u82 82),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,(R u101 Z2310 101),Z3199,Z5829⟩,⟨⟨Z1331,(R (R Z7255 u74 74) u98 98),Z1331,Z1331⟩,Z2557,Z3412,(R (R Z6194 u74 74) u98 98)⟩⟩,⟨⟨⟨(R u8 Z369 8),(R (R (R Z6909 u70 70) u74 74) u104 104),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u91 Z1597 91),(R (R Z7545 u82 82) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2829,Z4565⟩,⟨⟨Z760,(R (R (R Z7017 u44 44) u70 70) u108 108),Z760,Z760⟩,⟨(R u37 Z1912 37),(R (R Z7780 u44 44) u108 108),(R u37 Z1912 37),(R u37 Z1912 37)⟩,(R u57 Z2949 57),Z5491⟩,⟨⟨(R u85 Z1130 85),(R (R (R Z7130 u44 44) u98 98) u108 108),(R u85 Z1130 85),(R u85 Z1130 85)⟩,Z2376,Z3259,(R Z6030 u70 70)⟩,⟨⟨(R u91 Z1388 91),(R (R Z7300 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2639,Z3514,(R Z6354 u82 82)⟩⟩,⟨⟨⟨(R u68 Z596 68),(R (R Z6947 u70 70) u82 82),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1648,Z7655,Z1648,Z1648⟩,Z2861,Z5123⟩,⟨⟨(R Z824 u72 72),(R Z7038 u74 74),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u37 Z1974 37),(R Z7814 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 (R u27 Z3015 27) 57),Z5621⟩,⟨⟨(R u85 Z1188 85),(R Z7151 u104 104),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2409,Z3278,(R Z6086 u70 70)⟩,⟨⟨(R u91 Z1426 91),Z7394,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2665,Z3641,(R Z6462 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R Z113 u4 4),(R Z6606 u104 104),(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z1513,(R Z7465 u104 104),Z1513,Z1513⟩,(R u37 Z2712 37),Z3754⟩,⟨⟨Z681,(R (R (R Z6985 u44 44) u70 70) u108 108),Z681,Z681⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z7693 u98 98),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z2894,Z5308⟩,⟨⟨Z1004,(R (R Z7075 u44 44) u108 108),Z1004,Z1004⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),(R u121 Z3150 121),Z5752⟩,⟨⟨(R Z1250 u72 72),(R (R (R Z7207 u74 74) u82 82) u104 104),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2471,Z3317,(R (R Z6142 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R (R Z6893 u70 70) u104 104),(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨Z1552,(R Z7517 u82 82),Z1552,Z1552⟩,Z2781,Z3854⟩,⟨⟨Z733,(R Z7004 u70 70),Z733,Z733⟩,⟨(R u101 Z1891 101),(R (R (R Z7751 u44 44) u98 98) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2935 121),Z5439⟩,⟨⟨Z1095,Z7107,Z1095,Z1095⟩,Z2332,Z3205,Z5849⟩,⟨⟨(R (R Z1358 u74 74) u82 82),(R (R Z7266 u74 74) u104 104),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,(R Z2589 u82 82),Z3433,(R Z6224 u74 74)⟩⟩,⟨⟨⟨(R Z480 u2 2),(R (R Z6915 u70 70) u74 74),(R Z480 u2 2),(R Z480 u2 2)⟩,⟨Z1621,(R (R (R Z7550 u44 44) u82 82) u108 108),Z1621,Z1621⟩,Z2837,Z4953⟩,⟨⟨Z777,(R (R (R Z7021 u44 44) u70 70) u108 108),Z777,Z777⟩,⟨(R u101 Z1939 101),(R (R (R Z7797 u44 44) u104 104) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2956 57),Z5505⟩,⟨⟨(R Z1172 u21 21),(R Z7134 u98 98),(R Z1172 u21 21),(R Z1172 u21 21)⟩,Z2380,Z3264,(R Z6042 u70 70)⟩,⟨⟨Z1394,(R (R Z7336 u44 44) u108 108),Z1394,Z1394⟩,Z2649,Z3589,(R (R Z6370 u82 82) u104 104)⟩⟩,⟨⟨⟨Z640,(R (R (R Z6951 u70 70) u82 82) u104 104),Z640,Z640⟩,⟨Z1654,(R Z7662 u104 104),Z1654,Z1654⟩,Z2865,Z5154⟩,⟨⟨(R Z828 u72 72),(R (R Z7045 u74 74) u104 104),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 Z1998 101),(R (R Z7822 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 (R u91 Z3041 91) 121),Z5659⟩,⟨⟨Z1199,(R (R Z7155 u44 44) u108 108),Z1199,Z1199⟩,Z2421,Z3282,(R Z6100 u70 70)⟩,⟨⟨Z1446,(R (R (R Z7404 u44 44) u82 82) u108 108),Z1446,Z1446⟩,Z2673,Z3661,Z6469⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),(R Z6622 u104 104),(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1521,(R (R Z7471 u44 44) u108 108),Z1521,Z1521⟩,(R u101 (R u85 Z2742 85) 101),Z3763⟩,⟨⟨Z686,(R Z6990 u70 70),Z686,Z686⟩,⟨Z1819,(R (R Z7715 u44 44) u108 108),Z1819,Z1819⟩,Z2903,Z5376⟩,⟨⟨(R u68 Z1025 68),Z7080,(R u68 Z1025 68),(R u68 Z1025 68)⟩,(R Z2221 u108 108),Z3173,Z5768⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7230 u74 74) u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R (R Z2486 u104 104) u108 108),Z3347,Z6148⟩⟩,⟨⟨⟨(R u8 Z355 8),(R Z6897 u70 70),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u91 Z1580 91),(R (R Z7529 u82 82) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2801,Z3862⟩,⟨⟨Z751,(R (R (R (R Z7009 u44 44) u70 70) u104 104) u108 108),Z751,Z751⟩,⟨(R u101 Z1901 101),(R (R (R Z7769 u44 44) u104 104) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2939 121),Z5458⟩,⟨⟨Z1109,Z7114,Z1109,Z1109⟩,Z2351,Z3211,Z5854⟩,⟨⟨(R u27 Z1369 27),(R (R Z7270 u74 74) u104 104),(R u27 Z1369 27),(R u27 Z1369 27)⟩,(R (R Z2593 u82 82) u98 98),Z3445,(R Z6264 u104 104)⟩⟩,⟨⟨⟨(R u27 Z518 27),(R (R (R Z6925 u44 44) u70 70) u108 108),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1634,(R Z7562 u82 82),Z1634,Z1634⟩,Z2850,Z4964⟩,⟨⟨Z806,(R Z7026 u70 70),Z806,Z806⟩,⟨(R u37 Z1960 37),(R (R (R Z7801 u44 44) u104 104) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2976 121),Z5582⟩,⟨⟨(R u85 Z1178 85),(R (R Z7138 u44 44) u108 108),(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2388,Z3269,(R (R Z6062 u70 70) u98 98)⟩,⟨⟨(R u27 Z1402 27),(R (R Z7354 u98 98) u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2657,Z3613,(R Z6388 u82 82)⟩⟩,⟨⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z6956 u70 70) u82 82),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7667 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2870,Z5179⟩,⟨⟨(R Z904 u2 2),(R Z7052 u74 74),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u8 Z2029 8),Z7848,(R u8 Z2029 8),(R u8 Z2029 8)⟩,Z3089,Z5711⟩,⟨⟨(R u8 Z1215 8),Z7166,(R u8 Z1215 8),(R u8 Z1215 8)⟩,Z2432,Z3288,Z6110⟩,⟨⟨Z1476,(R Z7426 u104 104),Z1476,Z1476⟩,Z2679,Z3689,(R (R Z6538 u98 98) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z6640 u44 44) u108 108),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1529,Z7488,Z1529,Z1529⟩,Z2764,Z3813⟩,⟨⟨Z690,(R (R Z6995 u70 70) u98 98),Z690,Z690⟩,⟨(R u68 Z1854 68),(R (R (R Z7734 u44 44) u98 98) u108 108),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2910 u104 104),Z5404⟩,⟨⟨(R u68 Z1035 68),(R (R Z7085 u82 82) u98 98),(R u68 Z1035 68),(R u68 Z1035 68)⟩,(R u37 Z2290 37),Z3192,Z5783⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z7245 u74 74),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2541,Z3376,Z6161⟩⟩,⟨⟨⟨(R u8 Z362 8),(R (R (R Z6903 u70 70) u74 74) u82 82),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u91 Z1590 91),(R (R Z7541 u82 82) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2805,Z3875⟩,⟨⟨Z755,(R (R Z7013 u70 70) u104 104),Z755,Z755⟩,⟨(R u37 Z1908 37),(R (R Z7776 u44 44) u108 108),(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R u121 Z2943 121),Z5478⟩,⟨⟨Z1114,(R (R Z7121 u44 44) u108 108),Z1114,Z1114⟩,Z2361,Z3247,Z5869⟩,⟨⟨(R u91 Z1381 91),(R Z7288 u74 74),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2626,Z3491,(R Z6310 u98 98)⟩⟩,⟨⟨⟨(R u91 Z557 91),(R (R Z6938 u70 70) u104 104),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1642,(R (R Z7644 u98 98) u104 104),Z1642,Z1642⟩,Z2857,Z5089⟩,⟨⟨Z813,(R Z7032 u70 70),Z813,Z813⟩,⟨(R u37 Z1970 37),(R Z7808 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2982 121),Z5604⟩,⟨⟨Z1183,(R Z7147 u104 104),Z1183,Z1183⟩,Z2401,Z3273,(R (R (R Z6074 u44 44) u70 70) u108 108)⟩,⟨⟨(R u91 Z1422 91),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2661,Z3633,Z6449⟩⟩,⟨⟨⟨Z671,(R (R Z6974 u70 70) u104 104),Z671,Z671⟩,⟨(R Z1735 u2 2),(R (R Z7671 u44 44) u108 108),(R Z1735 u2 2),(R Z1735 u2 2)⟩,Z2876,Z5214⟩,⟨⟨(R Z909 u2 2),(R Z7060 u104 104),(R Z909 u2 2),(R Z909 u2 2)⟩,(R u121 Z2093 121),(R Z3102 u108 108),Z5737⟩,⟨⟨Z1231,(R (R Z7174 u74 74) u82 82),Z1231,Z1231⟩,Z2439,Z3305,Z6122⟩,⟨⟨Z1501,Z7441,Z1501,Z1501⟩,Z2688,Z3742,(R Z6550 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z6602 u44 44) u104 104) u108 108),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1510,(R (R (R Z7461 u44 44) u104 104) u108 108),Z1510,Z1510⟩,Z2699,Z3749⟩,⟨⟨Z678,(R Z6980 u70 70),Z678,Z678⟩,⟨Z1788,(R Z7688 u98 98),Z1788,Z1788⟩,Z2889,Z5294⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z7071,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,Z2137,(R u121 Z3142 121),Z5749⟩,⟨⟨Z1242,(R Z7199 u74 74),Z1242,Z1242⟩,(R Z2458 u44 44),Z3314,(R Z6132 u98 98)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R Z6889 u70 70),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1548,(R Z7507 u82 82),Z1548,Z1548⟩,Z2777,Z3824⟩,⟨⟨Z713,(R (R Z7001 u70 70) u104 104),Z713,Z713⟩,⟨(R u37 Z1885 37),(R (R Z7743 u98 98) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2932 121),Z5431⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z7092 u82 82),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u101 Z2311 101),Z3200,Z5841⟩,⟨⟨(R (R Z1354 u74 74) u82 82),(R (R Z7257 u74 74) u104 104),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,Z2560,Z3415,(R (R Z6201 u74 74) u104 104)⟩⟩,⟨⟨⟨(R u8 Z373 8),(R (R (R (R Z6910 u44 44) u70 70) u74 74) u108 108),(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u91 Z1598 91),(R (R (R Z7547 u44 44) u82 82) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2830,Z4597⟩,⟨⟨Z773,(R (R (R Z7018 u44 44) u70 70) u108 108),Z773,Z773⟩,⟨(R u37 Z1913 37),(R (R Z7781 u44 44) u108 108),(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u57 Z2950 57),Z5493⟩,⟨⟨Z1136,(R Z7131 u98 98),Z1136,Z1136⟩,Z2377,Z3260,(R (R Z6034 u70 70) u74 74)⟩,⟨⟨(R u91 Z1390 91),(R (R Z7312 u82 82) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2641,Z3542,(R Z6358 u82 82)⟩⟩,⟨⟨⟨(R u68 Z608 68),(R (R Z6948 u70 70) u82 82),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1649,Z7656,Z1649,Z1649⟩,Z2862,Z5126⟩,⟨⟨(R Z825 u72 72),(R (R Z7039 u74 74) u82 82),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 Z1995 101),(R Z7817 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 (R u91 Z3029 91) 121),Z5634⟩,⟨⟨(R u85 Z1189 85),(R (R Z7152 u44 44) u108 108),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2412,Z3279,(R Z6088 u70 70)⟩,⟨⟨(R u91 Z1427 91),Z7397,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2666,Z3642,(R (R Z6465 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z181 66) 68),(R Z6608 u104 104),(R u68 (R u66 Z181 66) 68),(R u68 (R u66 Z181 66) 68)⟩,⟨Z1514,(R Z7466 u104 104),Z1514,Z1514⟩,(R u37 Z2714 37),Z3756⟩,⟨⟨Z682,(R Z6986 u70 70),Z682,Z682⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z7698 u44 44) u108 108),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z2896,Z5309⟩,⟨⟨(R Z1013 u4 4),Z7076,(R Z1013 u4 4),(R Z1013 u4 4)⟩,Z2170,Z3158,Z5755⟩,⟨⟨(R Z1251 u72 72),(R (R Z7210 u74 74) u82 82),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2477,Z3326,(R (R Z6144 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),(R (R (R Z6894 u44 44) u70 70) u108 108),(R (R (R Z348 u67 67) u69 69) u72 72),(R (R (R Z348 u67 67) u69 69) u72 72)⟩,⟨(R u27 Z1558 27),(R Z7520 u82 82),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2794,Z3858⟩,⟨⟨Z737,(R Z7005 u70 70),Z737,Z737⟩,⟨(R u101 Z1892 101),(R (R (R Z7753 u44 44) u98 98) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2936 121),Z5440⟩,⟨⟨Z1106,(R Z7108 u98 98),Z1106,Z1106⟩,Z2339,Z3208,Z5850⟩,⟨⟨(R u27 Z1362 27),(R (R Z7267 u74 74) u104 104),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R (R Z2590 u82 82) u98 98),Z3437,Z6245⟩⟩,⟨⟨⟨(R Z481 u2 2),(R Z6920 u70 70),(R Z481 u2 2),(R Z481 u2 2)⟩,⟨Z1622,(R Z7555 u82 82),Z1622,Z1622⟩,Z2839,Z4954⟩,⟨⟨(R u8 Z785 8),(R Z7022 u70 70),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R (R (R Z1957 u70 70) u98 98) u104 104),(R (R (R Z7798 u44 44) u104 104) u108 108),(R (R (R Z1957 u70 70) u98 98) u104 104),(R (R (R Z1957 u70 70) u98 98) u104 104)⟩,(R u121 Z2973 121),Z5507⟩,⟨⟨(R u85 Z1175 85),(R Z7135 u98 98),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2381,Z3265,(R (R Z6046 u70 70) u82 82)⟩,⟨⟨(R u27 Z1396 27),Z7339,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2650,Z3602,(R (R Z6372 u82 82) u104 104)⟩⟩,⟨⟨⟨Z643,(R (R (R (R Z6952 u44 44) u70 70) u82 82) u108 108),Z643,Z643⟩,⟨Z1655,(R Z7663 u104 104),Z1655,Z1655⟩,Z2867,Z5155⟩,⟨⟨(R Z829 u72 72),(R (R (R Z7046 u44 44) u74 74) u108 108),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 Z1999 101),(R (R Z7825 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z3052,Z5670⟩,⟨⟨Z1201,(R (R Z7156 u44 44) u108 108),Z1201,Z1201⟩,Z2427,Z3283,(R Z6102 u74 74)⟩,⟨⟨Z1447,(R Z7407 u82 82),Z1447,Z1447⟩,Z2674,Z3663,Z6473⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u72 72),(R Z6624 u104 104),(R (R u68 (R Z192 u67 67) 68) u72 72),(R (R u68 (R Z192 u67 67) 68) u72 72)⟩,⟨Z1525,Z7477,Z1525,Z1525⟩,(R u101 (R u85 Z2745 85) 101),Z3799⟩,⟨⟨Z687,(R (R Z6992 u70 70) u98 98),Z687,Z687⟩,⟨Z1821,(R (R Z7717 u44 44) u108 108),Z1821,Z1821⟩,(R Z2906 u104 104),Z5378⟩,⟨⟨(R u68 Z1032 68),Z7081,(R u68 Z1032 68),(R u68 Z1032 68)⟩,Z2276,Z3174,Z5775⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z7231 u44 44) u74 74) u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u121 Z2516 121),Z3372,Z6149⟩⟩,⟨⟨⟨(R u8 Z356 8),(R Z6898 u70 70),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u91 Z1584 91),(R Z7533 u82 82),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2802,Z3863⟩,⟨⟨Z752,(R (R Z7010 u70 70) u104 104),Z752,Z752⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z7770 u104 104),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R u121 Z2940 121),Z5463⟩,⟨⟨Z1111,Z7115,Z1111,Z1111⟩,Z2353,Z3219,Z5857⟩,⟨⟨(R u91 Z1378 91),(R (R Z7271 u74 74) u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2594,Z3446,Z6284⟩⟩,⟨⟨⟨(R u27 Z531 27),(R (R Z6932 u70 70) u82 82),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1635,(R Z7563 u82 82),Z1635,Z1635⟩,Z2853,Z5011⟩,⟨⟨Z807,(R Z7029 u70 70),Z807,Z807⟩,⟨(R u37 Z1961 37),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2979 121),Z5583⟩,⟨⟨Z1180,Z7143,Z1180,Z1180⟩,Z2389,Z3270,(R (R Z6064 u70 70) u98 98)⟩,⟨⟨(R u27 Z1403 27),(R Z7360 u98 98),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2658,Z3616,(R Z6390 u82 82)⟩⟩,⟨⟨⟨(R Z668 u69 69),(R (R Z6957 u70 70) u82 82),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7668 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2871,Z5189⟩,⟨⟨(R Z906 u2 2),Z7053,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u8 Z2030 8),Z7851,(R u8 Z2030 8),(R u8 Z2030 8)⟩,Z3096,Z5734⟩,⟨⟨(R u8 Z1218 8),Z7167,(R u8 Z1218 8),(R u8 Z1218 8)⟩,Z2435,Z3289,(R Z6113 u82 82)⟩,⟨⟨(R u85 Z1481 85),(R (R Z7427 u44 44) u108 108),(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2680,Z3690,(R (R Z6540 u98 98) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u8 Z261 8),Z6680,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1536,(R Z7501 u82 82),Z1536,Z1536⟩,Z2771,Z3816⟩,⟨⟨Z691,(R (R Z6996 u70 70) u98 98),Z691,Z691⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z7736 u98 98),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,(R Z2911 u104 104),Z5405⟩,⟨⟨(R Z1037 u82 82),(R (R Z7087 u82 82) u104 104),(R Z1037 u82 82),(R Z1037 u82 82)⟩,(R u37 Z2291 37),Z3196,Z5785⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7248 u74 74) u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2551,Z3378,Z6162⟩⟩,⟨⟨⟨(R u8 Z363 8),(R (R Z6905 u70 70) u74 74),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u91 Z1591 91),(R (R Z7542 u82 82) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2806,Z3877⟩,⟨⟨Z757,(R (R Z7014 u70 70) u104 104),Z757,Z757⟩,⟨(R u37 Z1909 37),(R (R Z7777 u44 44) u108 108),(R u37 Z1909 37),(R u37 Z1909 37)⟩,(R u121 Z2944 121),Z5481⟩,⟨⟨Z1115,Z7122,Z1115,Z1115⟩,Z2362,Z3251,Z5870⟩,⟨⟨(R u91 Z1383 91),(R Z7289 u74 74),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2627,Z3495,(R Z6317 u104 104)⟩⟩,⟨⟨⟨Z565,(R (R (R Z6939 u44 44) u70 70) u108 108),Z565,Z565⟩,⟨Z1643,(R (R (R Z7645 u44 44) u98 98) u108 108),Z1643,Z1643⟩,Z2858,Z5098⟩,⟨⟨Z815,(R Z7033 u70 70),Z815,Z815⟩,⟨(R u37 Z1971 37),(R Z7810 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2998,Z5607⟩,⟨⟨Z1184,(R Z7148 u104 104),Z1184,Z1184⟩,Z2403,Z3274,(R (R (R Z6075 u44 44) u70 70) u108 108)⟩,⟨⟨(R u91 Z1423 91),(R Z7371 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2662,Z3635,(R Z6454 u98 98)⟩⟩,⟨⟨⟨Z673,(R (R (R Z6975 u44 44) u70 70) u108 108),Z673,Z673⟩,⟨(R Z1736 u2 2),(R (R Z7672 u44 44) u108 108),(R Z1736 u2 2),(R Z1736 u2 2)⟩,Z2877,Z5215⟩,⟨⟨(R u27 Z941 27),(R (R Z7061 u44 44) u108 108),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u121 Z2102 121),(R u57 Z3111 57),Z5739⟩,⟨⟨Z1234,(R Z7176 u74 74),Z1234,Z1234⟩,Z2443,Z3308,Z6125⟩,⟨⟨Z1503,Z7442,Z1503,Z1503⟩,Z2690,Z3743,(R Z6558 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1511,(R Z7463 u104 104),Z1511,Z1511⟩,Z2700,Z3750⟩,⟨⟨Z679,(R (R Z6982 u70 70) u98 98),Z679,Z679⟩,⟨Z1799,(R Z7691 u98 98),Z1799,Z1799⟩,Z2890,Z5297⟩,⟨⟨Z989,(R Z7072 u98 98),Z989,Z989⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),(R u121 Z3143 121),Z5750⟩,⟨⟨(R Z1248 u72 72),(R Z7200 u74 74),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2464,Z3315,(R Z6137 u104 104)⟩⟩,⟨⟨⟨Z326,(R Z6890 u70 70),Z326,Z326⟩,⟨Z1549,(R (R Z7512 u82 82) u98 98),Z1549,Z1549⟩,Z2778,Z3830⟩,⟨⟨Z724,(R (R (R Z7002 u44 44) u70 70) u108 108),Z724,Z724⟩,⟨(R u37 Z1888 37),(R (R Z7746 u98 98) u104 104),(R u37 Z1888 37),(R u37 Z1888 37)⟩,(R u121 Z2933 121),Z5432⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z7093 u82 82),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,(R u101 Z2317 101),Z3201,Z5847⟩,⟨⟨(R Z1355 u82 82),(R (R (R Z7258 u44 44) u74 74) u108 108),(R Z1355 u82 82),(R Z1355 u82 82)⟩,Z2568,Z3417,(R (R Z6202 u74 74) u104 104)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z6912 u70 70) u74 74),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1606,(R (R (R Z7548 u44 44) u82 82) u108 108),Z1606,Z1606⟩,Z2831,Z4717⟩,⟨⟨Z775,(R (R (R Z7019 u44 44) u70 70) u108 108),Z775,Z775⟩,⟨(R u37 Z1914 37),Z7789,(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R u57 Z2953 57),Z5495⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R Z7132 u98 98),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,Z2378,Z3262,(R Z6038 u70 70)⟩,⟨⟨(R u91 Z1392 91),(R Z7314 u82 82),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2642,Z3550,(R (R Z6362 u82 82) u98 98)⟩⟩,⟨⟨⟨(R (R Z614 u74 74) u108 108),(R (R (R Z6949 u70 70) u82 82) u98 98),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1651,(R (R (R Z7660 u44 44) u104 104) u108 108),Z1651,Z1651⟩,Z2863,Z5128⟩,⟨⟨Z826,(R Z7041 u74 74),Z826,Z826⟩,⟨(R u101 Z1996 101),(R (R Z7818 u44 44) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 (R u91 Z3038 91) 121),Z5648⟩,⟨⟨(R u85 Z1190 85),(R (R Z7153 u44 44) u108 108),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2418,Z3280,(R Z6093 u70 70)⟩,⟨⟨(R u91 Z1429 91),(R Z7400 u82 82),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2667,Z3647,(R (R Z6466 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z182 66) 68),(R Z6618 u104 104),(R u68 (R u66 Z182 66) 68),(R u68 (R u66 Z182 66) 68)⟩,⟨Z1517,(R Z7467 u104 104),Z1517,Z1517⟩,(R u101 Z2729 101),Z3757⟩,⟨⟨Z684,(R Z6987 u70 70),Z684,Z684⟩,⟨(R (R Z1817 u67 67) u97 97),Z7701,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2898,Z5346⟩,⟨⟨(R Z1014 u4 4),Z7077,(R Z1014 u4 4),(R Z1014 u4 4)⟩,(R Z2219 u108 108),Z3162,Z5757⟩,⟨⟨(R Z1252 u72 72),(R (R Z7213 u74 74) u82 82),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R (R Z2482 u104 104) u108 108),Z3327,Z6145⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),(R Z6895 u70 70),(R (R (R Z349 u67 67) u69 69) u72 72),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨(R u27 Z1565 27),(R (R (R Z7523 u82 82) u98 98) u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2795,Z3859⟩,⟨⟨Z739,(R Z7007 u70 70),Z739,Z739⟩,⟨(R u101 Z1895 101),(R Z7761 u98 98),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2937 121),Z5441⟩,⟨⟨Z1107,(R Z7110 u104 104),Z1107,Z1107⟩,Z2345,Z3209,Z5851⟩,⟨⟨(R u27 Z1367 27),(R (R Z7268 u74 74) u104 104),(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R (R Z2591 u82 82) u98 98),Z3441,(R Z6254 u98 98)⟩⟩,⟨⟨⟨(R Z484 u2 2),(R (R Z6922 u70 70) u98 98),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨Z1626,(R Z7556 u82 82),Z1626,Z1626⟩,Z2840,Z4960⟩,⟨⟨(R u8 Z788 8),(R Z7023 u70 70),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1958,(R (R (R Z7799 u44 44) u104 104) u108 108),Z1958,Z1958⟩,(R u121 Z2974 121),Z5545⟩,⟨⟨(R u85 Z1176 85),(R Z7136 u98 98),(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2382,Z3266,(R Z6054 u70 70)⟩,⟨⟨(R u27 Z1397 27),(R Z7343 u98 98),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2655,Z3603,(R (R (R Z6374 u44 44) u82 82) u108 108)⟩⟩,⟨⟨⟨Z647,(R (R Z6953 u70 70) u82 82),Z647,Z647⟩,⟨Z1656,(R Z7664 u104 104),Z1656,Z1656⟩,Z2868,Z5161⟩,⟨⟨Z888,(R Z7047 u74 74),Z888,Z888⟩,⟨(R u101 Z2000 101),(R (R Z7826 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R Z3075 u44 44),Z5703⟩,⟨⟨(R u8 Z1207 8),(R (R Z7157 u44 44) u108 108),(R u8 Z1207 8),(R u8 Z1207 8)⟩,Z2429,Z3284,(R Z6104 u74 74)⟩,⟨⟨(R Z1469 u21 21),(R Z7409 u82 82),(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2675,Z3666,Z6482⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z6628 u104 104),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1526,Z7481,Z1526,Z1526⟩,Z2753,Z3810⟩,⟨⟨Z688,(R (R (R Z6993 u70 70) u98 98) u104 104),Z688,Z688⟩,⟨Z1824,Z7728,Z1824,Z1824⟩,(R Z2908 u104 104),Z5379⟩,⟨⟨Z1033,(R Z7083 u82 82),Z1033,Z1033⟩,(R u37 Z2278 37),Z3178,Z5776⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R Z7234 u74 74),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u121 Z2519 121),Z3373,Z6153⟩⟩,⟨⟨⟨(R u8 Z357 8),(R Z6899 u70 70),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u91 Z1585 91),(R (R (R (R Z7539 u44 44) u82 82) u104 104) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2803,Z3866⟩,⟨⟨Z753,(R (R Z7011 u70 70) u104 104),Z753,Z753⟩,⟨(R u37 Z1906 37),(R Z7771 u104 104),(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R u121 Z2941 121),Z5467⟩,⟨⟨Z1112,(R Z7118 u98 98),Z1112,Z1112⟩,Z2354,Z3245,Z5858⟩,⟨⟨(R u91 Z1379 91),(R (R (R Z7275 u44 44) u74 74) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2600,Z3449,Z6301⟩⟩,⟨⟨⟨(R u91 Z544 91),(R Z6934 u70 70),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1640,(R (R Z7636 u44 44) u108 108),Z1640,Z1640⟩,Z2855,Z5053⟩,⟨⟨Z809,(R Z7030 u70 70),Z809,Z809⟩,⟨(R u37 Z1962 37),(R Z7803 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2980 121),Z5588⟩,⟨⟨Z1181,(R (R (R Z7145 u44 44) u104 104) u108 108),Z1181,Z1181⟩,Z2392,Z3271,(R (R Z6070 u70 70) u104 104)⟩,⟨⟨(R u27 Z1404 27),(R Z7362 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2659,Z3618,(R Z6396 u82 82)⟩⟩,⟨⟨⟨(R (R Z669 u69 69) u73 73),(R Z6971 u70 70),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1726,(R (R Z7669 u44 44) u108 108),Z1726,Z1726⟩,Z2873,Z5209⟩,⟨⟨(R Z907 u2 2),(R Z7054 u82 82),(R Z907 u2 2),(R Z907 u2 2)⟩,Z2032,Z3100,Z5735⟩,⟨⟨(R u8 Z1220 8),Z7168,(R u8 Z1220 8),(R u8 Z1220 8)⟩,Z2437,Z3294,(R Z6114 u82 82)⟩,⟨⟨Z1496,Z7429,Z1496,Z1496⟩,Z2685,Z3691,(R (R (R Z6542 u44 44) u98 98) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R Z272 u2 2),Z6712,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1537,(R (R Z7502 u82 82) u98 98),Z1537,Z1537⟩,Z2774,Z3817⟩,⟨⟨Z700,(R (R Z6997 u70 70) u98 98),Z700,Z700⟩,⟨(R u37 Z1876 37),(R Z7739 u98 98),(R u37 Z1876 37),(R u37 Z1876 37)⟩,(R u57 Z2929 57),Z5409⟩,⟨⟨(R u85 Z1070 85),(R (R (R Z7088 u44 44) u82 82) u108 108),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u101 Z2304 101),Z3197,Z5798⟩,⟨⟨Z1307,(R (R (R Z7249 u74 74) u98 98) u104 104),Z1307,Z1307⟩,Z2553,Z3380,Z6165⟩⟩,⟨⟨⟨(R u8 Z367 8),(R (R (R Z6907 u70 70) u74 74) u98 98),(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u91 Z1592 91),(R (R Z7543 u82 82) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2819,Z3881⟩,⟨⟨Z758,(R (R Z7015 u70 70) u104 104),Z758,Z758⟩,⟨(R u37 Z1910 37),(R (R Z7778 u44 44) u108 108),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u121 Z2945 121),Z5487⟩,⟨⟨(R u85 Z1123 85),Z7124,(R u85 Z1123 85),(R u85 Z1123 85)⟩,Z2365,Z3257,Z5871⟩,⟨⟨(R u91 Z1384 91),(R Z7292 u74 74),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2630,Z3510,(R Z6318 u104 104)⟩⟩,⟨⟨⟨(R Z588 u44 44),(R Z6941 u70 70),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1646,(R Z7648 u98 98),Z1646,Z1646⟩,Z2859,Z5105⟩,⟨⟨Z816,(R Z7036 u70 70),Z816,Z816⟩,⟨(R u37 Z1972 37),(R Z7812 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 (R u27 Z3003 27) 57),Z5611⟩,⟨⟨(R u85 Z1186 85),(R Z7149 u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2404,Z3275,(R (R (R Z6076 u44 44) u70 70) u108 108)⟩,⟨⟨(R u91 Z1424 91),(R Z7373 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2663,Z3637,Z6457⟩⟩,⟨⟨⟨Z674,(R Z6977 u70 70),Z674,Z674⟩,⟨(R Z1737 u2 2),Z7673,(R Z1737 u2 2),(R Z1737 u2 2)⟩,Z2878,Z5219⟩,⟨⟨(R u27 Z945 27),Z7067,(R u27 Z945 27),(R u27 Z945 27)⟩,Z2117,(R u57 Z3112 57),Z5746⟩,⟨⟨Z1236,(R (R Z7180 u74 74) u104 104),Z1236,Z1236⟩,Z2444,Z3311,Z6126⟩,⟨⟨Z1504,(R (R Z7445 u98 98) u104 104),Z1504,Z1504⟩,Z2692,Z3745,(R Z6562 u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17169 ok17169)
