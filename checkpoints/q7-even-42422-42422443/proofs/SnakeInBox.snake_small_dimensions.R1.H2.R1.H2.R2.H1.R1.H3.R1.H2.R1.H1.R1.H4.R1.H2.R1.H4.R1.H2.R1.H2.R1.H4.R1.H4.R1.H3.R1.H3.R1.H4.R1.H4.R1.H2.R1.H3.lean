import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s22879 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 139650056749061) (lf 90119) (lf 90119)) (node (lf 12953329823) (lf 1144040761403949110) (lf 12953329823) (lf 12953329823)) (node (lf 17114325151) (lf 1022435875957178438) (lf 17114325151) (lf 17114325151)) (lf 2056431)) (node (node (lf 10403029131) (lf 139653412855910) (lf 10403029131) (lf 10403029131)) (node (lf 15637881001) (lf 139653279121508) (lf 15637881001) (lf 15637881001)) (node (lf 14564270279) (lf 7010483405318030360596) (lf 14564270279) (lf 14564270279)) (lf 7986798647)) (node (node (lf 7748434236364146507923) (lf 1026907583170691102) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 1022399588180606988) (lf 1466419) (lf 1466419)) (node (lf 1531272257522516036) (lf 8560172045895129923620) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3277089)) (node (node (lf 12684845205) (lf 837768492777685044) (lf 12684845205) (lf 12684845205)) (node (lf 101717107974313) (lf 1022408385615937568) (lf 101717107974313) (lf 101717107974313)) (lf 122060287901856) (lf 3359063))) (node (node (node (lf 1204363) (lf 102263507550266) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 131953878204474) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 5903624714399380570126) (lf 13356277955) (lf 13356277955)) (lf 1957999)) (node (node (lf 774698310208405636) (lf 810734799982854174) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538393350181) (lf 131955757334604) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 6936696430122569564182) (lf 44535388872717) (lf 44535388872717)) (lf 2089211)) (node (node (lf 118208171548823) (lf 819749695282135084) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538930286613) (lf 1022399588314824718) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 8191327247407931654200) (lf 118211661586583) (lf 118211661586583)) (lf 3457325)) (node (node (lf 18144022454295) (lf 1026919677798547508) (lf 18144022454295) (lf 18144022454295)) (node (lf 11584834534455804051498) (lf 1022408385884373028) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 130307766132933) (lf 3375461))) (node (node (node (lf 188423) (lf 17046274053) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 139650459713594) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 6936669404126758780942) (lf 1630279) (lf 1630279)) (lf 132506789224625)) (node (node (lf 2214731791) (lf 837756398149779486) (lf 2214731791) (lf 2214731791)) (node (lf 8707709974640019669132) (lf 1144039663502917710) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 113813078204559) (lf 7010483408616565243930) (lf 113813078204559) (lf 113813078204559)) (lf 3383707)) (node (node (lf 3825475609) (lf 1026926279700283436) (lf 3825475609) (lf 3825475609)) (node (lf 9002839869819446395028) (lf 1022413882368851988) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 52232909905947) (lf 3473723)) (node (node (lf 34636696838159) (lf 927847088569040950) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115557187757) (lf 1022420481317765168) (lf 106115557187757) (lf 106115557187757)) (lf 9076870068535266394278) (lf 3473779))) (node (node (node (lf 1253509) (lf 1026938371845161046) (lf 1253509) (lf 1253509)) (node (lf 7046766631) (lf 117660629778516) (lf 7046766631) (lf 7046766631)) (node (lf 8486430125394151096454) (lf 8191183109130111352846) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2023651)) (node (node (lf 14027071633) (lf 86867459014686) (lf 14027071633) (lf 14027071633)) (node (lf 167129056116752) (lf 131955757367382) (lf 167129056116752) (lf 167129056116752)) (node (lf 14027448465) (lf 7010591498306157215776) (lf 14027448465) (lf 14027448465)) (lf 3178773)) (node (node (lf 50031738707987) (lf 8486529189186280128556) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015777091763) (lf 1022439171270885398) (lf 105015777091763) (lf 105015777091763)) (lf 17114587295) (lf 3375437)) (node (node (lf 122608365592719) (lf 1144027567264219190) (lf 122608365592719) (lf 122608365592719)) (node (lf 140200686117051) (lf 1022425979681292348) (lf 140200686117051) (lf 140200686117051)) (lf 1049465172316979368) (lf 3539325)))) (node (node (node (node (lf 548875) (lf 837769595174993974) (lf 548875) (lf 548875)) (node (lf 1581217) (lf 105565599203386) (lf 1581217) (lf 1581217)) (node (lf 106115691421857) (lf 1022439175163199568) (lf 106115691421857) (lf 106115691421857)) (lf 1859755)) (node (node (lf 13624270987) (lf 17047617543) (lf 13624270987) (lf 13624270987)) (node (lf 3959775267) (lf 113255335444556) (lf 3959775267) (lf 3959775267)) (node (lf 15638012101) (lf 8191183112428646236180) (lf 15638012101) (lf 15638012101)) (lf 17114783927)) (node (node (lf 10182836929063844724740) (lf 8486529181489698734110) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3691405347) (lf 1022408384273760268) (lf 3691405347) (lf 3691405347)) (node (lf 52232775721031) (lf 7305766428382346068006) (lf 52232775721031) (lf 52232775721031)) (lf 3457315)) (node (node (lf 1548443) (lf 105565196484660) (lf 1548443) (lf 1548443)) (node (lf 106115288703145) (lf 1022420480244023328) (lf 106115288703145) (lf 106115288703145)) (lf 811075) (lf 3490135))) (node (node (node (lf 1597587) (lf 131953878687802) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 1080977172749467706) (lf 55528357437477) (lf 55528357437477)) (node (lf 8338874188302428700867) (lf 8559955861018387841038) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175194319)) (node (node (lf 81605370651179753903570950) (lf 864791194616905758) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 90673421238059478307651620) (lf 139653278367820) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531337228) (lf 8191075027137100775446) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1148555360443678942)) (node (node (lf 118209782210711) (lf 8486322023603420708908) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363464596172608782356) (lf 1022408384407977998) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8191327264458147414166) (lf 8191327249606954909756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3309873)) (node (node (lf 18144022421519) (lf 139650057060404) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399648939) (lf 1022424878559035428) (lf 103916399648939) (lf 103916399648939)) (lf 8707908163813707907236) (lf 3506533))) (node (node (node (lf 1237127) (lf 131955220848718) (lf 1237127) (lf 1237127)) (node (lf 10847144912192706764806) (lf 1144040761672384570) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 98530627489893313900199942) (lf 8191048001141289992206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1085498367919390896)) (node (node (lf 3288473613) (lf 105563720089630) (lf 3288473613) (lf 3288473613)) (node (lf 11879637135) (lf 1026938369496236116) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092566125297862) (lf 8191093043734633545754) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3260681)) (node (node (lf 10805780631) (lf 139649520074796) (lf 10805780631) (lf 10805780631)) (node (lf 31339772796951) (lf 1022431474555158548) (lf 31339772796951) (lf 31339772796951)) (lf 1558295504352788506) (lf 3350935)) (node (node (lf 86441664369572064459407374) (lf 1026926280371372086) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685107373) (lf 1022435874480783408) (lf 12685107373) (lf 12685107373)) (lf 7047274597) (lf 3375481))) (node (node (node (lf 1384593) (lf 139652339130454) (lf 1384593) (lf 1384593)) (node (lf 3825606697) (lf 16107700308) (lf 3825606697) (lf 3825606697)) (node (lf 1646665) (lf 8560136005003482988558) (lf 1646665) (lf 1646665)) (lf 2056371)) (node (node (lf 1543675923) (lf 927828390294700062) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 1144040763551432790) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 7969849211738563002400) (lf 1728595) (lf 1728595)) (lf 3293461)) (node (node (lf 10671579275) (lf 6863008549512073887796) (lf 10671579275) (lf 10671579275)) (node (lf 101717107859607) (lf 1130491477735243802) (lf 101717107859607) (lf 101717107859607)) (lf 140202699514015) (lf 3440975)) (node (node (lf 8191210140627843104910) (lf 139650191228982) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575583) (lf 1130525564877914172) (lf 12953575583) (lf 12953575583)) (lf 893003) (lf 86870478913566)))) (node (node (node (node (lf 1138821) (lf 963870384875814966) (lf 1138821) (lf 1138821)) (node (lf 3422855203) (lf 1035933479894564922) (lf 3422855203) (lf 3422855203)) (node (lf 106115288670369) (lf 1044959922616074328) (lf 106115288670369) (lf 106115288670369)) (lf 893029)) (node (node (lf 1155085) (lf 864785697058684958) (lf 1155085) (lf 1155085)) (node (lf 1400995) (lf 139651801792588) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769540) (lf 5903651740395191353366) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 974953)) (node (node (lf 12147925139) (lf 1144040759793336350) (lf 12147925139) (lf 12147925139)) (node (lf 12148170899) (lf 1022421578413490188) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 7010609525898806263864) (lf 52232641372183) (lf 52232641372183)) (lf 3260709)) (node (node (lf 1319053) (lf 1026926280237154356) (lf 1319053) (lf 1319053)) (node (lf 864792845495992472) (lf 1022424878290599968) (lf 864792845495992472) (lf 864792845495992472)) (lf 1859779) (lf 3359067))) (node (node (node (lf 172037) (lf 12886007898) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 1035930175722389562) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042054213) (lf 6936651389728249266190) (lf 55531042054213) (lf 55531042054213)) (lf 1958119)) (node (node (lf 13892722831) (lf 819741999640264734) (lf 13892722831) (lf 13892722831)) (node (lf 97318390243469) (lf 963883575726997582) (lf 97318390243469) (lf 97318390243469)) (node (lf 61029271347279) (lf 8191201127926667378710) (lf 61029271347279) (lf 61029271347279)) (lf 9408965512754617893054)) (node (node (lf 7896026205551489900678) (lf 837764093791649836) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103916265447573) (lf 1022424877082640398) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 8560289168072744091736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408183)) (node (node (lf 52229017165839) (lf 864793395250806838) (lf 52229017165839) (lf 52229017165839)) (node (lf 9224218816401005428890) (lf 1044959919126413348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 61029942616103) (lf 3506535))) (node (node (node (lf 335889) (lf 117656670355540) (lf 335889) (lf 335889)) (node (lf 12282290339) (lf 117660629778508) (lf 12282290339) (lf 12282290339)) (node (lf 118211393167559) (lf 7010483402019495477262) (lf 118211393167559) (lf 118211393167559)) (lf 811059)) (node (node (lf 5436219409) (lf 105563720204318) (lf 5436219409) (lf 5436219409)) (node (lf 855780697633505422) (lf 126450683035732) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8781650092566125265038) (lf 7305766421785276301338) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3195149)) (node (node (lf 14563877013) (lf 94564040474668) (lf 14563877013) (lf 14563877013)) (node (lf 31339772698647) (lf 1022405086409916438) (lf 31339772698647) (lf 31339772698647)) (lf 52232909938719) (lf 3227973)) (node (node (lf 105014166282383) (lf 100061195894838) (lf 105014166282383) (lf 105014166282383)) (node (lf 12685058221) (lf 1022421581366280248) (lf 12685058221) (lf 12685058221)) (lf 132506789404901) (lf 3187075))) (node (node (node (lf 1646761) (lf 17046757466) (lf 1646761) (lf 1646761)) (node (lf 11879653543) (lf 131955758202966) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 8191327224318187470862) (lf 5436416069) (lf 5436416069)) (lf 9224480056518695862450)) (node (node (lf 1812127763) (lf 963857187447930910) (lf 1812127763) (lf 1812127763)) (node (lf 16174817457) (lf 131956831207514) (lf 16174817457) (lf 16174817457)) (node (lf 6107586627) (lf 6789194542823244169252) (lf 6107586627) (lf 6107586627)) (lf 3293463)) (node (node (lf 102815008776339) (lf 819754094268170292) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361651925142) (lf 1022420479841370138) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1826977) (lf 3244369)) (node (node (lf 1297054836638023696) (lf 1026920777310224438) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 105015911309471) (lf 1022435875420307518) (lf 105015911309471) (lf 105015911309471)) (lf 614443) (lf 86870479028254)))) (node (node (node (node (lf 1138823) (lf 131953609588743) (lf 1138823) (lf 1138823)) (node (lf 11476967587) (lf 102260219150394) (lf 11476967587) (lf 11476967587)) (node (lf 869299194036617376) (lf 6936804511016068513804) (lf 869299194036617376) (lf 869299194036617376)) (lf 892973)) (node (node (lf 9887797121270329483268) (lf 1144008873955655710) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12550758539) (lf 16106815564) (lf 12550758539) (lf 12550758539)) (node (lf 6107521035) (lf 7305604289999667413014) (lf 6107521035) (lf 6107521035)) (lf 860217)) (node (node (lf 47832447049751) (lf 8412526040109193527340) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824099) (lf 1022435872064864268) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038389123694614) (lf 8560136028093227171896) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3227943)) (node (node (lf 1548437) (lf 139650056945716) (lf 1548437) (lf 1548437)) (node (lf 1531963) (lf 1022435873407041568) (lf 1531963) (lf 1531963)) (lf 57731139018789) (lf 3490139))) (node (node (node (lf 1220741) (lf 17047224327) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 1080981570796044346) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 109964384813188) (lf 8191029986742780477454) (lf 109964384813188) (lf 109964384813188)) (lf 132507191877809)) (node (node (lf 13892837519) (lf 864793393640194078) (lf 13892837519) (lf 13892837519)) (node (lf 6936768500368374268044) (lf 8486466157483194499150) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300559) (lf 8191327228716233981974) (lf 114912858300559) (lf 114912858300559)) (lf 3260675)) (node (node (lf 5972893719) (lf 1144016571476688940) (lf 5972893719) (lf 5972893719)) (node (lf 103915996881045) (lf 1022439170734014478) (lf 103915996881045) (lf 103915996881045)) (lf 12691760790363645214744) (lf 3309881)) (node (node (lf 52228882915351) (lf 8486340043499488362550) (lf 52228882915351) (lf 52228882915351)) (node (lf 4094124085) (lf 1022424878693253158) (lf 4094124085) (lf 4094124085)) (lf 108203214782563847118798918) (lf 3482023))) (node (node (node (lf 1253511) (lf 17046339589) (lf 1253511) (lf 1253511)) (node (lf 1384489) (lf 113262583251022) (lf 1384489) (lf 1384489)) (node (lf 127007486173379) (lf 8560009904213916385294) (lf 127007486173379) (lf 127007486173379)) (lf 2007267)) (node (node (lf 14026940559) (lf 139650862923806) (lf 14026940559) (lf 14026940559)) (node (lf 1071961176731336846) (lf 139653278367828) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1513254010118275088) (lf 6789140497428692369440) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3162383)) (node (node (lf 7969822190145161576596) (lf 1144031964639707180) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 93696104730989123407855654) (lf 1022424877619511318) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 17114587351) (lf 3227975)) (node (node (lf 122606218076303) (lf 7896134305132256542774) (lf 122606218076303) (lf 122606218076303)) (node (lf 174826577149982) (lf 999900278990553144) (lf 174826577149982) (lf 174826577149982)) (lf 132506789388457) (lf 3416479))) (node (node (node (lf 1812045835) (lf 131956697260132) (lf 1812045835) (lf 1812045835)) (node (lf 12416524453) (lf 16107700314) (lf 12416524453) (lf 12416524453)) (node (lf 7047094345) (lf 8191048004439824875540) (lf 7047094345) (lf 7047094345)) (lf 974951)) (node (node (lf 14161191059) (lf 963857187716382750) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 139654084722788) (lf 132503030833297) (lf 132503030833297)) (node (lf 117661905731730) (lf 7969822192339821985828) (lf 117661905731730) (lf 117661905731730)) (lf 3522847)) (node (node (lf 10805797005) (lf 837768491838160948) (lf 10805797005) (lf 10805797005)) (node (lf 1515577) (lf 1022431474957811738) (lf 1515577) (lf 1515577)) (lf 1777873) (lf 3391829)) (node (node (lf 158331889188880) (lf 8486529194683838267446) (lf 158331889188880) (lf 158331889188880)) (node (lf 140200551866527) (lf 1022431477776384068) (lf 140200551866527) (lf 140200551866527)) (lf 2056429) (lf 139648581034014))))) (node (node (node (node (node (lf 155655) (lf 139650057412660) (lf 155655) (lf 155655)) (node (lf 12953329817) (lf 139654084345910) (lf 12953329817) (lf 12953329817)) (node (lf 9371810785588751548574) (lf 1022439174492110918) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1958091)) (node (node (lf 11476770955) (lf 139653412872294) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 131956831944806) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 8191075026037589147668) (lf 15638012103) (lf 15638012103)) (lf 7986667575)) (node (node (lf 1220629) (lf 1035914782559649822) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 1022401787203895308) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522515988) (lf 6789194543922755797030) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3293473)) (node (node (lf 1269909) (lf 8486340042399976734772) (lf 1269909) (lf 1269909)) (node (lf 101717107974297) (lf 1022413883174158368) (lf 101717107974297) (lf 101717107974297)) (lf 1859683) (lf 3408215))) (node (node (node (lf 1335435) (lf 963872583764852794) (lf 1335435) (lf 1335435)) (node (lf 29140078338083) (lf 139650459598906) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624713411) (lf 7010429358823966933006) (lf 13624713411) (lf 13624713411)) (lf 7449927759)) (node (node (lf 1171471) (lf 810734800385507358) (lf 1171471) (lf 1171471)) (node (lf 26941055082509) (lf 139652338729036) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531386436) (lf 7010483406417541988374) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2056379)) (node (node (lf 100615985488019) (lf 7600878308063751618604) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638464533) (lf 1022401787338113038) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976533143) (lf 8560289150480558047288) (lf 122609976533143) (lf 122609976533143)) (lf 3211569)) (node (node (lf 18144022454287) (lf 131953475616820) (lf 18144022454287) (lf 18144022454287)) (node (lf 11584834534455803985946) (lf 1022413883442593828) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 130307766132901) (lf 3391845))) (node (node (node (lf 319495) (lf 17046741068) (lf 319495) (lf 319495)) (node (lf 10846928731713944436742) (lf 8486529196882861523002) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 47834058006599) (lf 7010456380421731205134) (lf 47834058006599) (lf 47834058006599)) (lf 1085498367919587536)) (node (node (lf 3288473615) (lf 8486340030305348829214) (lf 3288473615) (lf 3288473615)) (node (lf 8707709976289488437388) (lf 1144040763014561870) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439694991) (lf 7305631313796454940698) (lf 122609439694991) (lf 122609439694991)) (lf 3178761)) (node (node (lf 5972959257) (lf 139650863038508) (lf 5972959257) (lf 5972959257)) (node (lf 9002857884217955877012) (lf 1022418280415428628) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1558297154224275530) (lf 3506491)) (node (node (lf 52228882882575) (lf 105565330767926) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953559227) (lf 1022424879364341808) (lf 12953559227) (lf 12953559227)) (lf 8781695141208057757862) (lf 3506547))) (node (node (node (lf 1384581) (lf 1035945571099918422) (lf 1384581) (lf 1384581)) (node (lf 3288670245) (lf 12885639252) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 7010609502809062080526) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2023635)) (node (node (lf 14027202705) (lf 1026907583170576414) (lf 14027202705) (lf 14027202705)) (node (lf 167129056083984) (lf 139652338761814) (lf 167129056083984) (lf 167129056083984)) (node (lf 16174948553) (lf 8191183119025716002848) (lf 16174948553) (lf 16174948553)) (lf 3195157)) (node (node (lf 50031738707979) (lf 1144039661221216300) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015777091751) (lf 1130525562327777302) (lf 105015777091751) (lf 105015777091751)) (lf 140202699579599) (lf 3440973)) (node (node (lf 7010483411371519295630) (lf 100061598613558) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575607) (lf 1022431477239513148) (lf 12953575607) (lf 12953575607)) (lf 1080992019110232232) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 105565331169334) (lf 286739) (lf 286739)) (node (lf 12953329817) (lf 963875885856505914) (lf 12953329817) (lf 12953329817)) (node (lf 106115691389105) (lf 1044959922079203408) (lf 106115691389105) (lf 106115691389105)) (lf 1663147)) (node (node (lf 11476885643) (lf 17047617671) (lf 11476885643) (lf 11476885643)) (node (lf 3959775243) (lf 963883575726948428) (lf 3959775243) (lf 3959775243)) (node (lf 14564335817) (lf 7010609506107596963860) (lf 14564335817) (lf 14564335817)) (lf 16577781975)) (node (node (lf 10182981044251920580612) (lf 1080989265498505246) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12282405043) (lf 1022413881831981068) (lf 12282405043) (lf 12282405043)) (node (lf 52232775720983) (lf 7674701309857208188966) (lf 52232775720983) (lf 52232775720983)) (lf 3178789)) (node (node (lf 10805747853) (lf 105565196550196) (lf 10805747853) (lf 10805747853)) (node (lf 106115288703129) (lf 1130506871300915232) (lf 106115288703129) (lf 106115288703129)) (lf 811043) (lf 3539287))) (node (node (node (lf 1597603) (lf 139650460065850) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 1144027567532654650) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 5682272792713718054926) (lf 1613893) (lf 1613893)) (lf 1974511)) (node (node (lf 9961593097067841052678) (lf 819741998700740638) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 90673421238057828838834188) (lf 131956831207500) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1695823) (lf 8560009908611962896406) (lf 1695823) (lf 1695823)) (lf 1148555360443678910)) (node (node (lf 6715326495144419672198) (lf 1080963977670213676) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11363464594523139899412) (lf 1022413881966198798) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076798002144061571222) (lf 8560262131081817030716) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3375413)) (node (node (lf 34636831121431) (lf 1144039661758087220) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224227824150620029098) (lf 1022425978070679588) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9003056068993060733092) (lf 3408231))) (node (node (node (lf 1368199) (lf 131955220865102) (lf 1368199) (lf 1368199)) (node (lf 12282306727) (lf 139654084378682) (lf 12282306727) (lf 12282306727)) (node (lf 98531217785703672605851654) (lf 8559982882616152113166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1085498367650955440)) (node (node (lf 5435957261) (lf 927847086958428190) (lf 5435957261) (lf 5435957261)) (node (lf 12819243151) (lf 1035945568885194836) (lf 12819243151) (lf 12819243151)) (node (lf 8191291231262545068174) (lf 6936804518712649908250) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3293449)) (node (node (lf 12416393367) (lf 8412643133699505373228) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930791) (lf 1022435872601735188) (lf 34638441930791) (lf 34638441930791)) (lf 12765570287405265141786) (lf 3547567)) (node (node (lf 88521357615255) (lf 1035933479626129462) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557138605) (lf 1022439173015715888) (lf 106115557138605) (lf 106115557138605)) (lf 57731273498697) (lf 3408249))) (node (node (node (lf 1646737) (lf 126452897726554) (lf 1646737) (lf 1646737)) (node (lf 7046832169) (lf 17047224404) (lf 7046832169) (lf 7046832169)) (node (lf 5436416071) (lf 7305766415188206534670) (lf 5436416071) (lf 5436416071)) (lf 1859795)) (node (node (lf 1812111379) (lf 8486430102297896402974) (lf 1812111379) (lf 1812111379)) (node (lf 12953460905) (lf 139654084608086) (lf 12953460905) (lf 12953460905)) (node (lf 5839167571) (lf 8191210140623480274976) (lf 5839167571) (lf 5839167571)) (lf 3162391)) (node (node (lf 12550660251) (lf 864791196093300788) (lf 12550660251) (lf 12550660251)) (node (lf 105015642742935) (lf 1022408385213284378) (lf 105015642742935) (lf 105015642742935)) (lf 1144036915261587614) (lf 3457359)) (node (node (lf 8191210140627843072142) (lf 8412679167994082541622) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114341567) (lf 1044959920737026108) (lf 17114341567) (lf 17114341567)) (lf 892971) (lf 86870344761374)))) (node (node (node (node (lf 1204357) (lf 1035927978913873974) (lf 1204357) (lf 1204357)) (node (lf 3422871587) (lf 131954281758778) (lf 3422871587) (lf 3422871587)) (node (lf 7121298999747529801888) (lf 1044959923018727518) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 7315693645)) (node (node (lf 9887652990688889487364) (lf 774706003366477854) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1532075) (lf 117653516222540) (lf 1532075) (lf 1532075)) (node (lf 5302231115) (lf 6789095455934860443670) (lf 5302231115) (lf 5302231115)) (lf 7986815065)) (node (node (lf 12147957909) (lf 139654084149278) (lf 12147957909) (lf 12147957909)) (node (lf 12550856883) (lf 1022424876948422668) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151174) (lf 7674692312553558081592) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3309861)) (node (node (lf 1548449) (lf 139650863104052) (lf 1548449) (lf 1548449)) (node (lf 833265998702641304) (lf 1022425977802244128) (lf 833265998702641304) (lf 833265998702641304)) (lf 1859747) (lf 3391835))) (node (node (node (lf 303109) (lf 16107700359) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 131953878270010) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042086981) (lf 7010438366023221690382) (lf 55531042086981) (lf 55531042086981)) (lf 17114718415)) (node (node (lf 10671480971) (lf 8412535039611866890270) (lf 10671480971) (lf 10671480971)) (node (lf 130304007577765) (lf 113255738146894) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104501263) (lf 7305766419586253045782) (lf 52232104501263) (lf 52232104501263)) (lf 3162371)) (node (node (lf 7896026205551422750854) (lf 7896044227642150830124) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134702859493557) (lf 1022425976594284558) (lf 134702859493557) (lf 134702859493557)) (lf 1777753) (lf 3424567)) (node (node (lf 52231030448159) (lf 837769591349788726) (lf 52231030448159) (lf 52231030448159)) (node (lf 9224227823600260169882) (lf 1022413883576811558) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 65427989127239) (lf 3359083))) (node (node (node (lf 598033) (lf 117653516222471) (lf 598033) (lf 598033)) (node (lf 15503515811) (lf 12885639244) (lf 15503515811) (lf 15503515811)) (node (lf 127007486189767) (lf 7305631307199385174030) (lf 127007486189767) (lf 127007486189767)) (lf 1666396739890462770)) (node (node (lf 9731956877) (lf 1026926278760759326) (lf 9731956877) (lf 9731956877)) (node (lf 1071961176731369638) (lf 16106864724) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8781650092016033906830) (lf 7969849208440028119066) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3244301)) (node (node (lf 12416458905) (lf 139649520140332) (lf 12416458905) (lf 12416458905)) (node (lf 30239992635415) (lf 1022408384944848918) (lf 30239992635415) (lf 30239992635415)) (lf 52232909873183) (lf 3342661)) (node (node (lf 87421577519247) (lf 963870381587398710) (lf 87421577519247) (lf 87421577519247)) (node (lf 864795044787683500) (lf 1022424879901212728) (lf 864795044787683500) (lf 864795044787683500)) (lf 132506789404873) (lf 3219847))) (node (node (node (lf 7379454317793767374980) (lf 1035953267547095140) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12416524455) (lf 139652339597398) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 8560289127390813863950) (lf 5973286981) (lf 5973286981)) (lf 16443547829)) (node (node (lf 5570256915) (lf 86867459080222) (lf 5570256915) (lf 5570256915)) (node (lf 16174686353) (lf 139653412601946) (lf 16174686353) (lf 16174686353)) (node (lf 6107586579) (lf 8191147092427720228900) (lf 6107586579) (lf 6107586579)) (lf 3326231)) (node (node (lf 102815008776331) (lf 1080963978207084596) (lf 102815008776331) (lf 102815008776331)) (node (lf 9076626847213796245654) (lf 1022421579353014298) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14967054545) (lf 3260753)) (node (node (lf 1297054836638023696) (lf 1035927976699183158) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 140200551866551) (lf 1130525565012131902) (lf 140200551866551) (lf 140200551866551)) (lf 13355938164704931299370) (lf 1035914784774340638)))) (node (node (node (node (lf 1204359) (lf 139650191630390) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 963872580610654266) (lf 12013838499) (lf 12013838499)) (node (lf 869298094524989600) (lf 8191183108030599725068) (lf 869298094524989600) (lf 869298094524989600)) (lf 16175177957)) (node (node (lf 9731940491) (lf 6715425577628246376478) (lf 9731940491) (lf 9731940491)) (node (lf 1417261) (lf 17046339660) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 7969687076654419230742) (lf 13893198019) (lf 13893198019)) (lf 729145)) (node (node (lf 84022336846697872777953286) (lf 8486313016404165951532) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 1022439170599796748) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 8191210153817619808312) (lf 119311441748167) (lf 119311441748167)) (lf 3309863)) (node (node (lf 1548429) (lf 1144027567130001460) (lf 1548429) (lf 1548429)) (node (lf 34638710399003) (lf 999887084851019808) (lf 34638710399003) (lf 34638710399003)) (lf 13134568226422340206660) (lf 3539291))) (node (node (node (lf 1351813) (lf 17047224455) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 1144031965579231290) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 8559964868217642598414) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132507057856721)) (node (node (lf 7600770206283894702214) (lf 837756397210255390) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8707709976289488486564) (lf 1144031966921408590) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609573945543) (lf 8560289131788860375062) (lf 122609573945543) (lf 122609573945543)) (lf 3293443)) (node (node (lf 2214797333) (lf 105564659613740) (lf 2214797333) (lf 2214797333)) (node (lf 6936804533563976614036) (lf 1044959917650018318) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14564384969) (lf 3359035)) (node (node (lf 34636696870927) (lf 1080966177364590646) (lf 34636696870927) (lf 34636696870927)) (node (lf 4094124077) (lf 1022425978204897318) (lf 4094124077) (lf 4094124077)) (lf 108203214782563847118798886) (lf 3359091))) (node (node (node (lf 1384583) (lf 17046741076) (lf 1384583) (lf 1384583)) (node (lf 2751782949) (lf 1026933977623855182) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044291) (lf 7010510423617259749390) (lf 127008023044291) (lf 127008023044291)) (lf 2007251)) (node (node (lf 11879456909) (lf 927828389892030494) (lf 11879456909) (lf 11879456909)) (node (lf 1071961176328683662) (lf 131956831207508) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 14027448521) (lf 6936714450018637217824) (lf 14027448521) (lf 14027448521)) (lf 3211535)) (node (node (lf 1269787) (lf 1026915279752085548) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855638) (lf 1022425977131155478) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14967038111) (lf 3260743)) (node (node (lf 105014031999119) (lf 927841584836886582) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691405495) (lf 1044959920468590648) (lf 106115691405495) (lf 106115691405495)) (lf 1080992019110461640) (lf 3441021))) (node (node (node (lf 2885787659) (lf 139653278638180) (lf 2885787659) (lf 2885787659)) (node (lf 15637749925) (lf 17047224410) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 6051252713483388846100) (lf 7047159881) (lf 7047159881)) (lf 974935)) (node (node (lf 10403111059) (lf 8412679154799943008286) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607913) (lf 139654084739174) (lf 132504104607913) (lf 132504104607913)) (node (lf 48933972369429) (lf 8560118002699601379364) (lf 48933972369429) (lf 48933972369429)) (lf 3178785)) (node (node (lf 12684894363) (lf 7600896326860307644468) (lf 12684894363) (lf 12684894363)) (node (lf 3825655861) (lf 1130525562596212762) (lf 3825655861) (lf 3825655861)) (lf 1777825) (lf 3424597)) (node (node (lf 12953329823) (lf 1080989267109118006) (lf 12953329823) (lf 12953329823)) (node (lf 12819292319) (lf 1022435875822960708) (lf 12819292319) (lf 12819292319)) (lf 1941707) (lf 963864887317676076))))) (node (node (node (node (node (lf 548871) (lf 139650056749063) (lf 548871) (lf 548871)) (node (lf 1319065) (lf 105565599137850) (lf 1319065) (lf 1319065)) (node (lf 106115691421881) (lf 1044959921408114758) (lf 106115691421881) (lf 106115691421881)) (lf 1958059)) (node (node (lf 13624254603) (lf 17047617541) (lf 13624254603) (lf 13624254603)) (node (lf 3959791659) (lf 139653413339238) (lf 3959791659) (lf 3959791659)) (node (lf 14027399365) (lf 7010501419716539875348) (lf 14027399365) (lf 14027399365)) (lf 17114783975)) (node (node (lf 46732801122323) (lf 131951999270942) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959857203) (lf 1022405085738827788) (lf 3959857203) (lf 3959857203)) (node (lf 1531270608053633044) (lf 8560081975002093977638) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3359011)) (node (node (lf 12684845197) (lf 1080966177230372916) (lf 12684845197) (lf 12684845197)) (node (lf 106115288719529) (lf 1022418281220735008) (lf 106115288719529) (lf 106115288719529)) (lf 827491) (lf 3424599))) (node (node (node (lf 1597579) (lf 963872583899070522) (lf 1597579) (lf 1597579)) (node (lf 55528894275619) (lf 7896134307331279798330) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624729795) (lf 7969660050658608447502) (lf 13624729795) (lf 13624729795)) (lf 16175194343)) (node (node (lf 43432789811215) (lf 1080962877219045406) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538393350157) (lf 17046388812) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124497688531386380) (lf 7305631311597431685142) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 25502253116)) (node (node (lf 118208171532435) (lf 7896026213243641315372) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538661720085) (lf 1022405085873045518) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116066455) (lf 8191210156016643063868) (lf 135804116066455) (lf 135804116066455)) (lf 3244337)) (node (node (lf 34636831121435) (lf 139650057011252) (lf 34636831121435) (lf 34636831121435)) (node (lf 11584825526706189451290) (lf 1022418281489170468) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 9003074085041039229124) (lf 3424613))) (node (node (node (lf 581639) (lf 17046274055) (lf 581639) (lf 581639)) (node (lf 10847144904496058220550) (lf 1144039662160740410) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 56630687899719) (lf 7305604285601620901902) (lf 56630687899719) (lf 56630687899719)) (lf 1085498367919587504)) (node (node (lf 5435957263) (lf 1080966175753977886) (lf 5435957263) (lf 5435957263)) (node (lf 11879669903) (lf 139654084542542) (lf 11879669903) (lf 11879669903)) (node (lf 122609439662223) (lf 7969714100451206758426) (lf 122609439662223) (lf 122609439662223)) (lf 3211529)) (node (node (lf 5973155865) (lf 963864884029259820) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424645268) (lf 1022420479438716948) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1558297154224275482) (lf 3522875)) (node (node (lf 52231030431767) (lf 963875885588070454) (lf 52231030431767) (lf 52231030431767)) (node (lf 103916399665325) (lf 1022425978875985968) (lf 103916399665325) (lf 103916399665325)) (lf 9076870067985174806694) (lf 3539315))) (node (node (node (lf 1646725) (lf 131955757736022) (lf 1646725) (lf 1646725)) (node (lf 3825541157) (lf 125357211287636) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489772093574) (lf 7969840194643703595022) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 2023603)) (node (node (lf 7674638256168252850316) (lf 131951999156254) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1369121227708629008) (lf 8486529212276024311894) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 16174948497) (lf 7010609512704666730528) (lf 16174948497) (lf 16174948497)) (lf 3227925)) (node (node (lf 10404224882845061103626) (lf 1144040760732860460) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015777091735) (lf 1044959918186889238) (lf 105015777091735) (lf 105015777091735)) (lf 122609976598687) (lf 3457357)) (node (node (lf 8191075032088930599054) (lf 1026920777310175286) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691372703) (lf 1022435875286089788) (lf 106115691372703) (lf 106115691372703)) (lf 1080992018976014504) (lf 837756401035460638)))) (node (node (node (node (lf 548899) (lf 105565331185718) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 105565599252538) (lf 2617548835) (lf 2617548835)) (node (lf 106115557171377) (lf 999917871176597592) (lf 106115557171377) (lf 106115557171377)) (lf 9224444023323630321834)) (node (node (lf 13624369291) (lf 6641602572536254922782) (lf 13624369291) (lf 13624369291)) (node (lf 1417387) (lf 1035941170838618188) (lf 1417387) (lf 1417387)) (node (lf 15638077641) (lf 8191201126827155750932) (lf 15638077641) (lf 15638077641)) (lf 16577781943)) (node (node (lf 83418980840614172431630340) (lf 1144039660281692190) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550840499) (lf 1022418279878557708) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 8560118009296671146032) (lf 48934106488855) (lf 48934106488855)) (lf 3195173)) (node (node (lf 1319061) (lf 963875885453852724) (lf 1319061) (lf 1319061)) (node (lf 7084382990303170461848) (lf 1022421579755667488) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 1876195) (lf 3178841))) (node (node (node (lf 7158066364012550996100) (lf 113262583668814) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 963872580610719802) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55530505150531) (lf 5903633721598635327502) (lf 55530505150531) (lf 55530505150531)) (lf 17114718439)) (node (node (lf 9731956875) (lf 7600878300367170224158) (lf 9731956875) (lf 9731956875)) (node (lf 97318390292645) (lf 139653412601932) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232238784583) (lf 6936804516513626652694) (lf 52232238784583) (lf 52232238784583)) (lf 1148555360443547838)) (node (node (lf 7895918115861830975622) (lf 1144014372453400620) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973740197) (lf 1022418280012775438) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 8560289152679581302844) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3424565)) (node (node (lf 52229017165847) (lf 1144040761269731380) (lf 52229017165847) (lf 52229017165847)) (node (lf 9224227824150620029082) (lf 1022431475628900388) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9003074083391570215076) (lf 3424615))) (node (node (node (lf 1630343) (lf 139651802243150) (lf 1630343) (lf 1630343)) (node (lf 15503532199) (lf 113262583201868) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821732469624815622) (lf 6789122473134578204686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1085497268139327664)) (node (node (lf 3288604689) (lf 105563720155166) (lf 3288604689) (lf 3288604689)) (node (lf 16040468623) (lf 131955757334612) (lf 16040468623) (lf 16040468623)) (node (lf 8781587041621250719886) (lf 8191183115727181119514) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3326217)) (node (node (lf 14563877015) (lf 1144027566593130540) (lf 14563877015) (lf 14563877015)) (node (lf 34638441930775) (lf 1044959918052671508) (lf 34638441930775) (lf 34638441930775)) (lf 1826911) (lf 3359043)) (node (node (lf 88521357615247) (lf 131954281726006) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953559221) (lf 1044959919931719728) (lf 12953559221) (lf 12953559221)) (lf 7047258185) (lf 3424633))) (node (node (node (lf 1384601) (lf 16107233370) (lf 1384601) (lf 1384601)) (node (lf 7046897705) (lf 117660629811286) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 8191210130727875624974) (lf 5973286983) (lf 5973286983)) (lf 1859763)) (node (node (lf 3422724115) (lf 1080977170870419486) (lf 3422724115) (lf 3422724115)) (node (lf 16174686377) (lf 131956696973402) (lf 16174686377) (lf 16174686377)) (node (lf 6107603027) (lf 8191327234213792120864) (lf 6107603027) (lf 6107603027)) (lf 3211543)) (node (node (lf 12550627475) (lf 819754093328646196) (lf 12550627475) (lf 12550627475)) (node (lf 7010591510958326464662) (lf 1022413882771505178) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1827033) (lf 3490127)) (node (node (lf 8191210140077751713934) (lf 1080981570527608886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117023) (lf 1022424880303865918) (lf 140200686117023) (lf 140200686117023)) (lf 811083) (lf 86870478979102)))) (node (node (node (node (lf 1335429) (lf 131953609588741) (lf 1335429) (lf 1335429)) (node (lf 87650737709102135901454371) (lf 139650863153210) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 869299194305118368) (lf 8191093036038052151308) (lf 869299194305118368) (lf 869299194305118368)) (lf 7315693613)) (node (node (lf 9887797105876965343236) (lf 8412490003615593103390) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1400971) (lf 6040485964) (lf 1400971) (lf 1400971)) (node (lf 6107537483) (lf 6936669408524805292054) (lf 6107537483) (lf 6107537483)) (lf 7986815033)) (node (node (lf 810731505810817156) (lf 864790096044785708) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282388643) (lf 1022425976460066828) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 7969840217733447778360) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162407)) (node (node (lf 12684796045) (lf 98961684267060) (lf 12684796045) (lf 12684796045)) (node (lf 864792845495894168) (lf 1022431475360464928) (lf 864792845495894168) (lf 864792845495894168)) (lf 1876069) (lf 3440987))) (node (node (node (lf 565253) (lf 17047224325) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 139650459664442) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 7305586271203111387150) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2089199)) (node (node (lf 113810124955787) (lf 1080963976730689566) (lf 113810124955787) (lf 113810124955787)) (node (lf 103915728511117) (lf 131955220447310) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465414) (lf 7969849206241004863510) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3195139)) (node (node (lf 1677910037) (lf 8412553061706957799468) (lf 1677910037) (lf 1677910037)) (node (lf 101716973625493) (lf 1022431474152505358) (lf 101716973625493) (lf 101716973625493)) (lf 5973401685) (lf 3522871)) (node (node (lf 17044242358287) (lf 7600896327959819272246) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548349) (lf 1022418281623388198) (lf 1548349) (lf 1548349)) (lf 65427989127207) (lf 3457387))) (node (node (node (lf 79791760605869320014184452) (lf 117656804573268) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15503646887) (lf 16107700300) (lf 15503646887) (lf 15503646887)) (node (lf 127008023060679) (lf 7969714093854136991758) (lf 127008023060679) (lf 127008023060679)) (lf 2023669)) (node (node (lf 10805715087) (lf 1035933478015516702) (lf 10805715087) (lf 10805715087)) (node (lf 1071953479747289230) (lf 17046388820) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1712209) (lf 8191210137324945391642) (lf 1712209) (lf 1712209)) (lf 3260685)) (node (node (lf 14563942553) (lf 963864884297777196) (lf 14563942553) (lf 14563942553)) (node (lf 34638307581975) (lf 1022413882503069718) (lf 34638307581975) (lf 34638307581975)) (lf 52232641437727) (lf 3162439)) (node (node (lf 105014032031895) (lf 100061598548022) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564735) (lf 1022431476971077688) (lf 1564735) (lf 1564735)) (lf 132506789404841) (lf 3375485))) (node (node (node (lf 1138699) (lf 1035953267681312868) (lf 1138699) (lf 1138699)) (node (lf 15637749927) (lf 125357211287642) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 5903633724897170210836) (lf 7047028805) (lf 7047028805)) (lf 16443539636)) (node (node (lf 10134659219) (lf 131951999221790) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833321) (lf 17047617626) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134467) (lf 8560081973902582349860) (lf 14430134467) (lf 14430134467)) (lf 3162395)) (node (node (lf 837756402512576650) (lf 1144014372990271540) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9076653869361651826838) (lf 1130507970409906202) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14967054497) (lf 3342673)) (node (node (lf 158331889238040) (lf 131953609883702) (lf 158331889238040) (lf 158331889238040)) (node (lf 12819325087) (lf 1044959920871243838) (lf 12819325087) (lf 12819325087)) (lf 1958125) (lf 131951999639582)))) (node (node (node (node (lf 1335431) (lf 105565599621178) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 102260621803578) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 8191201122429109239820) (lf 4765294659) (lf 4765294659)) (lf 16175177901)) (node (node (lf 11610988683) (lf 6862999530218191224862) (lf 11610988683) (lf 11610988683)) (node (lf 24741897609229) (lf 117653784674380) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 8191048005539336503318) (lf 13893197963) (lf 13893197963)) (lf 7047159865)) (node (node (lf 84023517438318590189256710) (lf 1144013272941756460) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 1044959917515800588) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 7969876246530466807864) (lf 135804250415303) (lf 135804250415303)) (lf 3375405)) (node (node (lf 846764701211852940) (lf 963869282075836468) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 33539064487979) (lf 1130525562998865952) (lf 33539064487979) (lf 33539064487979)) (lf 13134568226422340206628) (lf 3318163))) (node (node (node (lf 1613957) (lf 117656804573260) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 1035930175722438714) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125357547602052) (lf 5903651735997144842254) (lf 125357547602052) (lf 125357547602052)) (lf 132507057856689)) (node (node (lf 1187857) (lf 7600896314765679738910) (lf 1187857) (lf 1187857)) (node (lf 8707655931444491223180) (lf 131955220496462) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858267791) (lf 6789122479731647971354) (lf 114912858267791) (lf 114912858267791)) (lf 3416479)) (node (node (lf 3825410069) (lf 105564659679276) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759972) (lf 1022405086275698708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14564384921) (lf 3391803)) (node (node (lf 52228882915343) (lf 1144016572147777590) (lf 52228882915343) (lf 52228882915343)) (node (lf 4094074925) (lf 1022431475763118118) (lf 4094074925) (lf 4094074925)) (lf 108203214782563297027211302) (lf 3391859))) (node (node (node (lf 1646727) (lf 17046339591) (lf 1646727) (lf 1646727)) (node (lf 3288670247) (lf 131955221332046) (lf 3288670247) (lf 3288670247)) (node (lf 127008023109831) (lf 6936804512115580141582) (lf 127008023109831) (lf 127008023109831)) (lf 2007219)) (node (node (lf 14026940557) (lf 86867056361502) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 139653412601940) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 8191093047033168429088) (lf 132505178595529) (lf 132505178595529)) (lf 3244303)) (node (node (lf 50029859659787) (lf 131952938795052) (lf 50029859659787) (lf 50029859659787)) (node (lf 93696104703966975552176150) (lf 1022431474689376278) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 17114587343) (lf 3293511)) (node (node (lf 122606218043535) (lf 8412643139197063512118) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575611) (lf 1022421581634715708) (lf 12953575611) (lf 12953575611)) (lf 1080992019110461608) (lf 3473789))) (node (node (node (lf 1812062219) (lf 139653278654564) (lf 1812062219) (lf 1812062219)) (node (lf 12416589993) (lf 1035953271506518116) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 6789122476433113088020) (lf 13490512069) (lf 13490512069)) (lf 974903)) (node (node (lf 12013723795) (lf 1080981568916996126) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607889) (lf 1022395190134030348) (lf 132504104607889) (lf 132504104607889)) (node (lf 46734814781461) (lf 7010609514903689986084) (lf 46734814781461) (lf 46734814781461)) (lf 3211553)) (node (node (lf 1319067) (lf 837768492375031860) (lf 1319067) (lf 1319067)) (node (lf 11511025036863824265240) (lf 1044959918455324698) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1712289) (lf 3473749)) (node (node (lf 1319071) (lf 1144039661892304950) (lf 1319071) (lf 1319071)) (node (lf 17114325175) (lf 1022439174357893188) (lf 17114325175) (lf 17114325175)) (lf 1941675) (lf 131952939163692))))) (node (node (node (node (node (lf 155659) (lf 139650057429044) (lf 155659) (lf 155659)) (node (lf 1319057) (lf 927847088837476410) (lf 1319057) (lf 1319057)) (node (lf 106115691421873) (lf 1022435876628267088) (lf 106115691421873) (lf 106115691421873)) (lf 1859787)) (node (node (lf 10403045515) (lf 17047617669) (lf 10403045515) (lf 10403045515)) (node (lf 3020251147) (lf 17047617728) (lf 3020251147) (lf 3020251147)) (node (lf 14564270277) (lf 7010591491709087449108) (lf 14564270277) (lf 14564270277)) (lf 17114783959)) (node (node (lf 46732801155093) (lf 139648580665374) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959873587) (lf 1022407284762116108) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 8560118003799113007142) (lf 1761367) (lf 1761367)) (lf 3424547)) (node (node (lf 1269901) (lf 1144016572013559860) (lf 1269901) (lf 1269901)) (node (lf 106115288719513) (lf 846764697520144416) (lf 106115288719513) (lf 106115288719513)) (lf 843875) (lf 3473751))) (node (node (node (lf 1335443) (lf 102263507599418) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 8486430117691059191866) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161600707) (lf 8191020979543525720078) (lf 14161600707) (lf 14161600707)) (lf 17114734831)) (node (node (lf 9961376916589078724614) (lf 1144013272002232350) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 33538124849165) (lf 131956696973388) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124496039062568972) (lf 7969714098252183502870) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 140204310257855)) (node (node (lf 118209782145171) (lf 8412535047308448284716) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464596172608782372) (lf 1022407284896333838) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 9076798002144061571270) (lf 8191237177614407335996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260721)) (node (node (lf 52229017165851) (lf 131953475665972) (lf 52229017165851) (lf 52229017165851)) (node (lf 11584834533905444192282) (lf 1022420480512458788) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 9003074085041039229092) (lf 3457381))) (node (node (node (lf 1171591) (lf 17046757452) (lf 1171591) (lf 1171591)) (node (lf 88859811120682653817520134) (lf 1080990366889197626) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687948871) (lf 7969687072256372719630) (lf 56630687948871) (lf 56630687948871)) (lf 8892402629997261095088)) (node (node (lf 2214731789) (lf 1144016570537164830) (lf 2214731789) (lf 2214731789)) (node (lf 12819243175) (lf 117653784674388) (lf 12819243175) (lf 12819243175)) (node (lf 131406606491791) (lf 8191075029336124031002) (lf 131406606491791) (lf 131406606491791)) (lf 3227913)) (node (node (lf 10268893333) (lf 94564040409132) (lf 10268893333) (lf 10268893333)) (node (lf 1499191) (lf 1022424877485293588) (lf 1499191) (lf 1499191)) (lf 1558297154224209946) (lf 3244351)) (node (node (lf 52231030431759) (lf 105565330817078) (lf 52231030431759) (lf 52231030431759)) (node (lf 12685107381) (lf 1022431476434206768) (lf 12685107381) (lf 12685107381)) (lf 1908841) (lf 3252619))) (node (node (node (lf 1253521) (lf 139652339114070) (lf 1253521) (lf 1253521)) (node (lf 7046766629) (lf 126456722931796) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489704943750) (lf 8191201123528620867598) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056419)) (node (node (lf 1204243) (lf 139648580550686) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 1144039664039788630) (lf 12953460909) (lf 12953460909)) (node (lf 1080978823360086160) (lf 8191201133424225517600) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3277077)) (node (node (lf 10671579283) (lf 139654084263980) (lf 10671579283) (lf 10671579283)) (node (lf 135802505339063) (lf 1022405086678351898) (lf 135802505339063) (lf 135802505339063)) (lf 140202699579551) (lf 3490125)) (node (node (lf 8191210140627843104918) (lf 131953609834550) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200686117047) (lf 1022439173821022268) (lf 140200686117047) (lf 140200686117047)) (lf 893027) (lf 105563720572958)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064484294710) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1026926280639807546) (lf 2885984291) (lf 2885984291)) (node (lf 106115557171361) (lf 1022439175700070488) (lf 106115557171361) (lf 106115557171361)) (lf 1941613)) (node (node (lf 7453250302387237781643) (lf 6862963501421172195358) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550774955) (lf 131955220398156) (lf 12550774955) (lf 12550774955)) (node (lf 15638143177) (lf 8191210134026410508308) (lf 15638143177) (lf 15638143177)) (lf 16577650871)) (node (node (lf 10182981059645284720644) (lf 1080990365010149406) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12148170915) (lf 1022420478901846028) (lf 12148170915) (lf 12148170915)) (node (lf 65427317907527) (lf 8191201142220318539824) (lf 65427317907527) (lf 65427317907527)) (lf 3227941)) (node (node (lf 12684894349) (lf 105565196599348) (lf 12684894349) (lf 12684894349)) (node (lf 864792845495992488) (lf 1130507970812559392) (lf 864792845495992488) (lf 864792845495992488)) (lf 1892579) (lf 3211609))) (node (node (node (lf 106501) (lf 12885590023) (lf 106501) (lf 106501)) (node (lf 88255274414891845003001860) (lf 102260621869114) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042021443) (lf 6789077437138304417806) (lf 55531042021443) (lf 55531042021443)) (lf 16040911055)) (node (node (lf 10671497359) (lf 7896026205547059920926) (lf 10671497359) (lf 10671497359)) (node (lf 103915728511141) (lf 17047617612) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523106831) (lf 8191183113528157863958) (lf 44535523106831) (lf 44535523106831)) (lf 1148555359906676926)) (node (node (lf 7896026202252887867526) (lf 864793394579718188) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916265447589) (lf 1022420479036063758) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061472918) (lf 8560226103384309628990) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3473717)) (node (node (lf 34636831121423) (lf 139654084329524) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224227824150619963546) (lf 1022439172210409508) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 65428391796839) (lf 3457383))) (node (node (node (lf 204817) (lf 139651802259534) (lf 204817) (lf 204817)) (node (lf 127005875314855) (lf 12885590092) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821735768226848774) (lf 6936696425724523053070) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 974931)) (node (node (lf 5436088337) (lf 963875883977457694) (lf 5436088337) (lf 5436088337)) (node (lf 12819193999) (lf 139652338729044) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125297806) (lf 8191201130125690634266) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3178765)) (node (node (lf 12416393365) (lf 963864884029325356) (lf 12416393365) (lf 12416393365)) (node (lf 65425170178103) (lf 1022401787874983958) (lf 65425170178103) (lf 65425170178103)) (lf 52232909938767) (lf 3195205)) (node (node (lf 105014166282391) (lf 139650863120438) (lf 105014166282391) (lf 105014166282391)) (node (lf 12953559213) (lf 1022420481854636088) (lf 12953559213) (lf 12953559213)) (lf 7047258153) (lf 3449251))) (node (node (node (lf 1646745) (lf 17046741082) (lf 1646745) (lf 1646745)) (node (lf 11342766245) (lf 1026938375670366294) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 8560145012202737745934) (lf 7047028807) (lf 7047028807)) (lf 1728691)) (node (node (lf 5570207763) (lf 1144027565653606430) (lf 5570207763) (lf 5570207763)) (node (lf 12953460881) (lf 139653278367834) (lf 12953460881) (lf 12953460881)) (node (lf 6107619411) (lf 8560289137286418513952) (lf 6107619411) (lf 6107619411)) (lf 3277079)) (node (node (lf 12550627467) (lf 819754093865517108) (lf 12550627467) (lf 12550627467)) (node (lf 9076653869361651925158) (lf 1022418280818081818) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1827025) (lf 3211601)) (node (node (lf 1318945) (lf 1144031965310795830) (lf 1318945) (lf 1318945)) (node (lf 12819325111) (lf 1022431477373730878) (lf 12819325111) (lf 12819325111)) (lf 811051) (lf 963857190736281630)))) (node (node (node (node (lf 1597573) (lf 131953610235958) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 927843783054819386) (lf 11208532131) (lf 11208532131)) (node (lf 869299194305052832) (lf 8191147079233580695564) (lf 869299194305052832) (lf 869299194305052832)) (lf 893005)) (node (node (lf 81000834017446539126980612) (lf 1080958479172468766) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550758563) (lf 126450682986572) (lf 12550758563) (lf 12550758563)) (node (lf 6107553867) (lf 7010456384819777716246) (lf 6107553867) (lf 6107553867)) (lf 860249)) (node (node (lf 1237015) (lf 810742496027377708) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 1022431474018287628) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215052822) (lf 8191201146618365050936) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3211559)) (node (node (lf 1220749) (lf 963869282075770932) (lf 1220749) (lf 1220749)) (node (lf 864792845361676440) (lf 972865487086747680) (lf 864792845361676440) (lf 864792845361676440)) (lf 59930430971941) (lf 3473755))) (node (node (node (lf 1155205) (lf 17047224453) (lf 1155205) (lf 1155205)) (node (lf 6641602578041397330052) (lf 8486466146488078221370) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 7969669057857863204878) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1958095)) (node (node (lf 13892706443) (lf 1144014371513876510) (lf 13892706443) (lf 13892706443)) (node (lf 103915460010125) (lf 139651801841742) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644899552838074382) (lf 8191210135125922136086) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3227907)) (node (node (lf 2214797335) (lf 8486340038001930223660) (lf 2214797335) (lf 2214797335)) (node (lf 134702591025317) (lf 1022435872199081998) (lf 134702591025317) (lf 134702591025317)) (lf 48934106603545) (lf 3227961)) (node (node (lf 34636696870935) (lf 7896044233139708969014) (lf 34636696870935) (lf 34636696870935)) (node (lf 33539064504365) (lf 1022420480646676518) (lf 33539064504365) (lf 33539064504365)) (lf 57731273252903) (lf 3285391))) (node (node (node (lf 1187975) (lf 8926216276) (lf 1187975) (lf 1187975)) (node (lf 8486322021408760414342) (lf 17047224396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118211393151171) (lf 8191075022739054264334) (lf 118211393151171) (lf 118211393151171)) (lf 2056437)) (node (node (lf 11879456911) (lf 131954281529374) (lf 11879456911) (lf 11879456911)) (node (lf 1071961176731369614) (lf 131956696973396) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1513254010252492816) (lf 7969885237237047148570) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3326221)) (node (node (lf 14564139161) (lf 8412679162496524402732) (lf 14564139161) (lf 14564139161)) (node (lf 65425170161703) (lf 1022420479572934678) (lf 65425170161703) (lf 65425170161703)) (lf 14967038159) (lf 3211591)) (node (node (lf 105014032031887) (lf 139650191163446) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576148511) (lf 1022435875017654328) (lf 34638576148511) (lf 34638576148511)) (lf 132506789388489) (lf 3391869))) (node (node (node (lf 1006739467) (lf 131956696973319) (lf 1006739467) (lf 1006739467)) (node (lf 11879653541) (lf 126456722931802) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 8191029990041315360788) (lf 5973352521) (lf 5973352521)) (lf 2023543)) (node (node (lf 10403094675) (lf 139648580616222) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607917) (lf 1144040764490956900) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 7010591500505180471332) (lf 14430134419) (lf 14430134419)) (lf 3277083)) (node (node (lf 10805797013) (lf 864793395116589108) (lf 10805797013) (lf 10805797013)) (node (lf 9076653868811560468630) (lf 1022424877887946778) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14966988961) (lf 3375445)) (node (node (lf 158331889238032) (lf 139650191278134) (lf 158331889238032) (lf 158331889238032)) (node (lf 17114325179) (lf 1022425980218163268) (lf 17114325179) (lf 17114325179)) (lf 1941731) (lf 139648581017630)))) (node (node (node (node (lf 1597575) (lf 102263507484730) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 1035930175722324026) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97322144410151951708749891) (lf 5534689832924518449166) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 15906676909)) (node (node (lf 11611021453) (lf 864790095105261598) (lf 11611021453) (lf 11611021453)) (node (lf 33538124898317) (lf 1035945568885194828) (lf 33538124898317) (lf 33538124898317)) (node (lf 113263322349706) (lf 6789122477532624715798) (lf 113263322349706) (lf 113263322349706)) (lf 1693418338057388088)) (node (node (lf 84023517546404981246148614) (lf 864791195556429868) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33538930286629) (lf 1022398488803180558) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441649815) (lf 8191246182614638837816) (lf 119311441649815) (lf 119311441649815)) (lf 3440941)) (node (node (lf 1302559) (lf 98962086985780) (lf 1302559) (lf 1302559)) (node (lf 33539064422427) (lf 1044959918857977888) (lf 33539064422427) (lf 33539064422427)) (lf 13134568224772871192612) (lf 3514795))) (node (node (node (lf 122887) (lf 125351037075463) (lf 122887) (lf 122887)) (node (lf 8412526040113757855876) (lf 131953878319162) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125357748953220) (lf 6789095451536813932558) (lf 125357748953220) (lf 125357748953220)) (lf 132507057660081)) (node (node (lf 1140973581) (lf 7896044219945569435678) (lf 1140973581) (lf 1140973581)) (node (lf 8707709976289488486540) (lf 139651801890894) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609573945487) (lf 6936696432321592819738) (lf 122609573945487) (lf 122609573945487)) (lf 3514795)) (node (node (lf 5972893717) (lf 105564659728428) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424759956) (lf 1022407285298987028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 119311374549144) (lf 3440955)) (node (node (lf 52231030431771) (lf 105565330702390) (lf 52231030431771) (lf 52231030431771)) (node (lf 106115557187765) (lf 1044959919260631078) (lf 106115557187765) (lf 106115557187765)) (lf 9076870068535266394310) (lf 3424627))) (node (node (node (lf 1187973) (lf 17046757460) (lf 1187973) (lf 1187973)) (node (lf 3825541159) (lf 139651802726478) (lf 3825541159) (lf 3825541159)) (node (lf 7896134315035445444742) (lf 7010591488410552565774) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2056439)) (node (node (lf 11879587985) (lf 963857187447865374) (lf 11879587985) (lf 11879587985)) (node (lf 1369121227708629008) (lf 17047617620) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 16174948559) (lf 6936804522011184791584) (lf 16174948559) (lf 16174948559)) (lf 3260687)) (node (node (lf 50031738740763) (lf 139649520189484) (lf 50031738740763) (lf 50031738740763)) (node (lf 93696104730989123407757334) (lf 1022435872735952918) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14966972575) (lf 3342663)) (node (node (lf 122608365592727) (lf 1080977172481032246) (lf 122608365592727) (lf 122608365592727)) (node (lf 106115691405471) (lf 1022424880169648188) (lf 106115691405471) (lf 106115691405471)) (lf 8855486620552901755048) (lf 3506557))) (node (node (node (lf 9597722763) (lf 131956831477862) (lf 9597722763) (lf 9597722763)) (node (lf 15637815465) (lf 131956697727076) (lf 15637815465) (lf 15637815465)) (node (lf 14027399367) (lf 6936696429023057936404) (lf 14027399367) (lf 14027399367)) (lf 7986798679)) (node (node (lf 14161207443) (lf 1144031963700183070) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827363070096) (lf 1022398488668962828) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 48933972254741) (lf 8191201135623248773156) (lf 48933972254741) (lf 48933972254741)) (lf 3244321)) (node (node (lf 10403094669) (lf 7896044232040197341236) (lf 10403094669) (lf 10403094669)) (node (lf 106115288719541) (lf 1022407286104293408) (lf 106115288719541) (lf 106115288719541)) (lf 14564335777) (lf 3490133)) (node (node (lf 10805829785) (lf 1080990366620762166) (lf 10805829785) (lf 10805829785)) (node (lf 140200551833759) (lf 1044959921273897028) (lf 140200551833759) (lf 140200551833759)) (lf 1958115) (lf 139649520541740))))))
set_option maxRecDepth 524288 in
private def p22879 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c10a46cb8e0a085202ac6cd00a91b1636580548d871b1402a46b98d860152007c6b9001d1aee35d800e8d6f1adc00746b58d6a003a71ec4330c26129c04882c10442167a2cec5850b39167e2c2859e884b01342124e2f808e38ba6f4c0491bd1381e3508e069b6f011c6db4e058b1e38121c8c6a3072137263518dc89b9f0a346e74d9f8d42367a3ebc6a10fad36ae31a8daa9b331a846cc4d75809235d26cac58d1b29360601c8d809aef1a8c6bb4d6d84de35b26a7c6a11a9d095e025825688c701342314467809a119a230c04d08c1117e026845e88cb013423246ad8d421ab2355c6a10d551abe35086ae8d531a8435446b18d421ac2699c6a11a6508e601d823887671a8c1d9421f8b26087a214c591085117162c785c4825b0124096412f809204ba099c049026504c602481308177011c05d40a1806e028208ac039022904ae024812a8b4f16342d345ab8b1a16aa2e1c58f0b8517062c785c08b7f163c2df4237807608da11fc03b047d08ee01d823a847b00ec11e4439807a10e221ec03d087910ee01e843a887f00f421f43ab8d460eaa1d6c6a307590ebe35183ae87631a8c1d845a98b1a16a22d6c58d0b5912e602384b89c5700ec7154e158c3a385271dc3bb0e77057c39d83a29c731a8471c46b38d66003a71cc55d0d5138de2318591084e19c271ac671020238c214cc60905320a5c3388e3389ea13dc0164e318c12181c0478d908973036425c8e2e884b10942304e2f811202ea716c61504560aa26a1c55b1a85337666e8c830646338a715c05b003a08ea714c04900960dda713c2010831389617b82c29aa318446a84e238e5e1c863dc87209c43125c69b4e1f807200ec5a28ba706462f3a70ec039006e067270dc62909be134270cc62909be19223b5c7b90ed5146e28d86709c2f0c9c3d3c7a70f721cba70ac03700760ba414682bc9c271e943e7871e9c2318143244d4b9a96194a707c22b174d38361658bec9c17096c5df4e09858a0b2c1d94df180aa37c404c4e078c4e1aaa702c6250b81380e31484df0c85380631582f10c891eb63d687cf0ed137fe189836e9bfb1ee43d34dfb8abe1602363c7c70d8e01523b8c4d70ee201526fcc7a50f9e1f6a6fbc14b00e537863c686eb8fa21baa497c1531bc11ef63ec87bd0ca524566fb892f077224526fbc3bb077a25da6aec0cd03f11e3e3c786e38fa61b8a368c6d11aba0b926fac91d1be70ee449c4df19bca1b126f7c6ff03f137b6023804b05a937ae074811c9bd305340954d799af21b42399c7cf0e651efe3e787bf0ca51b663e886d89bcf1dbc6f2c7d30da1378e0aa8de181be01ca6efc0e100e537763bb85028e071ca40fc879d0e051dc636387c70ee1376e17c80728e1f1f1c3874dd989ca01ca6ebc15700e537560fd8dd385e210626e8c2fd05f601ca6e7c2e91b9b18ac16b4dcb86ee0dbc07d814b025937260b5839187920e426cbc6a10c6a365a6e3c30702be34fc2a287458e8a1d2c3cd4dc58d421a1431686aa9b5336a435547858f9e1e123b6c79f0ed9370e07180729b831d2c3a24dbf85ce0b5a3d7c7b90f5d34ee2b08d3a9b7b0c1c1eb83a09b77351c3ea4d898b0e36226dcc25505a936de06b80ba9b6b111c2dc4db384fa0e5a37ac7d10de936c638086c98d92015239bc7c70e6d36be1e186628e731e7439c4dad89de14526d5c6a307ee1aba6d4c66507551ed631586488be71ed42f947d78c4e1aa235ec6bd0fad364e35182931b25369e149860c9b4b1a8c14983f70c6a1ac433283b29b4702e4267466382d6198a3c8c7e30f21368622e8d349b3f189c35746638d460c4c1f883ac8a5f1a3c09483768a5314bc33185289b3b127424d802c8b7b161c2de4d9b8b1e18bc22e868b0b89366634386a89b2f0fdc3554d9584ea09bc2d347b384160e1c20a46c18d821ecc2f94d9387ba0eba3ccc2f1082d1afe35f87988f271f643c94d918b22164c01647658f721d926c7c29305ad3636347812906e1362e33785309b13111c2de4d878f5e1ee43c34d858be61e5c3dc87b48ec313ac28944a58a8612943c887e30ec1360e3c887e30fa9360607a81149aff18c46a946c98f6e1b221c6c03b04de085c11d434586ca0e3219dc33b0cba0d126bec13b01d604240fa8d7b8dc635e63e986fc9aef0c341d54d7582561a3c0964d7386160dc269ac68d1a6935c6332866f0a4d35be01c814f00e535b610b82389ad70cfc19d86731ad309ec2f04d678d460a3c3064d6582ae123c6b1c04b04e601ca6b0c6350805357e134837c9abb1f4c3914d5b809a120c0394d598b1e1a8434286709aaf05dc0bd83429aab062c0c783428e1b1f4c3864015809600526a9c26f0096085c12b401584ae005403947558fa21d526a8c7d50d491cee39d87430d821afc3ea87990a8e17a43524d4f8c6a0fac3554d4d9a9a1a943ea86c10e761eec1d085ef0ca535362f385eb0ca60e846a5c7bf0f9e1cfa6a2c3df1a89352631b84d29a8f1f8c39d41ed825207b26a2c6a3051e0f041d74d3d8b0a185469e4d43825214aa6a0c79109da10cc36087770a0116962c685a49a7f057c1d3473d8fb21cf269ec22b0b3d0e4614783ae871f0e44036838e9a771a841f686ae9a730c1c1d24d3789da150a1d1c15f074534d62c7863104aa1712699c6890d611776033806d05fd176e2ed80710bb9) (q (ReplayFast.packedGroup 6 0xf1c1868e7a951f0d6405285590aba3a4454785430f2a1e147488a7114d21a0c7544e738526365c3dc866503120eca55ac5450a8e13b424b8ab486b30d647558af49cbb367430646538e6a194a5cdc2e708350d6673a83591c7e244a452c6ad0d5e19947444359814a3aac7398eab014a19f473a8adf09da08241e18aaf0f9a1e5435f87330f0a3aa45758e5d15da2b144d788a50c5e1174181837b0d161714384824117360d740d583589cf318bc73c4eb38ce61692758c5ed0a853a6e30c8e9a9d5f1814756c3b303120eaa755ce751c7d3a8e03f802c9ceb145457a85151cea02944898aeb02321a0c56f8aaf0f9a1e543c28ea29ceb145473a8af49d4b0b9c20b4e758a2a029473a89131ce7292c56f84ed0cfa39ca73ac5570a2a15c41e18ac51cbb2b7c5578aed1c42185c4d786bf0fbe1a941de89671ca70b9c1ee841695db0f7472e48e58c2e2aba452c9af15f61ec61818e988a2b15642ae80a5114a241457081190d061ec451f83d7060e2b4c2758d4d076a0eec1dc895d134e14d428a87830f161de43de87350a0616141ad810315da0de411a833a8f631a0c4828119157a0f846e28af10c46111c47285bd0f621e2428c84eb15a5391e30b86a491cb0f8412086351a9e0a4c33282db05a6391c1d948a5814a3a4454785430f2e1e5435f876b0f5e1f7c75288fd11da23d447286831cea185c46286a5060e0eec1dc87bf112e22942c2890b0c3e19cc11a85ad0a6a10ac7294ea58f0a3a440528ea70cfa3a92754c1190a6a1452753c3c307c21ee273ac8fd0d060f846e2890f0c46111c25b85bd0146090473a4ea59ce628cc51c81191d4714d46d64ea18c2e393a74fc14702553a7611a85a69d370ef43524e998b0e1a043df4e978a8e151424a84ef15412a3e24b8495151d39761498e5c9b7b0a141dd8dbc9ce7057c1838e72996b06840d28cb49b6336c40f84e95823236b2739c7c30a8a17bc7394e938c160afa748c4ef09da2b32747c1190d0636b2746c14d02613a2e32a865d0d563a2630283aa8f7318d414987b89d0f054c1ca4e69879239a265cccb9035231c2742c14902553a0e11a861f0b593a0631b860c9cff13ac2804e7d851e0eaa73dc293076122d61478d76814b029445a8e55140539e622e84c89cbb0efc6bb4e558d0a18b43544e4387ba396a4f6cdfd0b35279e1e18d92916b279c45a45138882144a4f3c55d140526ee10d8236916b029472e856b1c86371240cc7890e1102b614a80ad05ad20561048580814b27d405289bb1ca902964ff8815103222d44ef85531cf227b405289e69cf326ec7208a028e9310d43a48054937726ec5014e7782b6364a4ddc54d13fe22d42ac855d13da27d44ef867f09de125c3118447139a084c2dc85bd0d2e090428987870f061dac3c984b70a96028c0af89bb07d639d631a829305b539ce35f87089ce310cc7294e6f8d7a1f2a736c52b01f6052c0954e6b8502177a734c28f07611db614085e28a6f0f1c1d84213892e13bc3d587b10f261db43c4854b096e06d428c40a5888e188c24b84ef0cfe161c69b87970f2a1dac3d787850f7e12dc25a87bb0b7a144c052847904c2084c29b86c58d8a1c6c1214e678f2634da732c2d705b20a4412b4e6389de14d469b8e618a26397e3c287949cbb15645014e5b85260eaa72cce4f0a8d395e2e487d38c261f4a72aca030c66390c3574d238d361a5c6914d319a623482729c92f0f9939463c987cc9c9f360c3524e4d8c321a92725c2931c930f0c1d54e47810e36da722c0870175390e1f589cc85df0bbc17580729c8318d46cc4e3f87d638ee31a86ae9c73166c2808e258efe1ea2704c76b0f2d37c63198d989a631a646984deb89de372e24a85429b8f18cc71c4db584ee08fa6d4c27f0bbd350e24b8542925f14043ba87948fc700a409542e58d8a1ca417247d98a52149c27b812a8fa710cc2cd47d18c221a923b4c7690f0a144a265c60309951f3e2b686a88f9b125469b47c7805e37c23e2c2851c751f0e1eb8dc68f8338a46e547bb8cfe36d23dcc6a11b511ede3478d428f4b1a8c70447a3808237aa3cfc61d1c491e7613e892e868b052c1a2459b8b0a166a084c031021116e62c385b8845f00cc117422d806608b221ac035086910de01a8436812f00bc04b4093805e024a04ac02f012902660178098823f010408f411d8082047208dc04102350436018810c814f00fc05340a9807e02a2055c03f015509160218244848f010c12342438086090a087c031021d09260218248821700c4085444b808a112a226c045089911260228448889f011422745bb8b0e16ea3bcc7d90ef11e063ec87a28e0b1f8c382441f8fc6107a365c7e30d951dce3f18780801f1edc00747118f6e1c4236ac7b70da91c9e3db87268dbf1edc36f475b8f6e1dca3acc7b70eb51ade3e386b68ea31f1c3a847198f8e1c62372c7c70dc91d2e3e387588e6b1d2c39a46f98e961be23c4c79f0f111dfe3cf877e8ecf1e7c3b345f38f7217ca10ac7b904291b363e786cc8ef71f3c3e6472d8f9e1cb23bac7cf0ef51d4e3e787a48e931d243a9475f8e921dd23a7c7490ebd1ca63ce87288e371e7438d47138f3a1c4a35ac7d30d691d363e9874e8d671f4435947158fa21c52329c7c50ca51c263e186528e0f1f0432947058f76194a20fc74d083d085638482148d9b) (ReplayFast.packedGroup 6 0x39bc34f42b9857217f41614fc78de611327e2c15707253f0e24184629f83055c247853e8843108423e84389f2f032c25080949df701e404a4671826a3bec7cb436782ae0e521b0c36706c219c23fcc27b1ab51fde3fc87f700e53c2e0228f0a9e07004c00d8072866f004400c8072865b0cdc19686708f57379478145bd8f7a1eac2de4fbf865a08ea7dec2810bc13bfe09d8efe810b020c042860c842f09bc10b4fbb836a029a054c1b501513be60188ef8889710742db844a85f3187417c4fb9829a3b426f8c6370991158e2b18df09f6f186c7014fb5858a0b343064fb38a1a04727d8c0dd010a02827d7c0eb0646042256dc25f15b51e3e085878f0a713eb607d8de89f57096c106822e9f5313147224efd826a03a40dc8efc9af707cc6bd810a9f4f01f40534fa58a1a2d927d1c0871b213e763048f9c9f4301240258ef496870f5c46c4b3f967e2e945e7832516853e7e0608b349f3b0b0477982be9f372cf409f8b988133128406580989f3304d47cbc0e902352b6e1a5837c9557163c2e48aab08662b6a7cac1011b213e267c28bff08e2302a705cf891c162ec27c9c3251d2d2d2e0a1813b16953e46373810a9f1f031c7c6c07901253bce2c685931de53e2e06880c316692cfe7c58b45063e2cfa7c5c32106462e9a773c38f1dce0e527c4c26704c22e827c3c03500662ea27c2c47908ea2fe27c1c0c7019e2c5a781c6e31e053e0619a8c029eff19047354f7d80de01c41cb4de1823a378429c49919316264421989889af335e40f94f7b88d61b0a7bcc58d0b1e0a042f0806f072d300e2c6859318053dde6a3872a97ab2f545e984a116193dd625e84609ee716645c84f71826e04727b7c157072d2b2e2c6858f159617245644f6d8cc219ac2c785910a5a14ac25d84609ed73dac34b869917ad3dae5ed869b18213da624785e09ecf17c42a44f658b1a164c13d823a9c73184c2198e389ec72e4427f8b989ec312fc77b42f985f219227afc48508753d7617a82810c893d6601c8f58981f198433683fb06e1300e13c823a96c3300c607850d16c13d6e17486449eb303dc0408d909eaf111c6024e9d8ce63a727aac38d042e187c2d24f53829a147c0974f51829a147c240853e8a4b108421d45218a4214943384f4f84e6095a6c0c1471b01085e10b82369e9b0c6414b83aa9a1f16b413d85a4983b307467f82a31a1d3d2e31f86390c193d26277854a9e6310cc7984ea19d4237aa326cdd10c9719342fa864a8f77161c3dd4f47829604c27a2c45d0d16149a6f7c6c71bdd3d0e339823507960cf27a0c565025214a279fc31307553cf62e886250c8507fe0ff8f3b8a7a16026ccc6271b313ce634b85009e6f17cc3834f358aba3952799cdfd0f2d3cc62cd84a31e5f1d9c3d44f2d891210fa795c28507413ca6332833c9e4f08d430f82ba86230c44088833e9d3b187c74e40ff825e03fc07e86709e4b18c41694f2382120df439c86e89e4316dc1224f1f829609cc1b483929e3b1c541214ef99df21b0a78dc48f0bc23c642d645a18912168278cc5e31e2f186c2f04f158af219223a7c6730b591bce3a786f289a3040c19184ff06822682265c4cb09a13c4e31686b09e2301c403783949e1f18d416586ae9e1b18d420086ae9e1711bc3634f098d121ab26c5c68f0252362c2974f078d1a18c412a85c086eb17ec30582ba86db0dd4332836c9ddb04fc074850d023d16862d0843a81a7034c7764f0581d2042a781c109000e024a780c70f0da6024a77fc0eb02153bf63d18efb8dda3be6371810a8e271c4c374424786a2083412343f382120fcc08e4ef780fe034c05d4ef58cda19841b94ef384ee08ea778c27904713bbe35189149ddb01fc0504eeb860e3532054c07d01513ba612e82489dcf053c1a14ee586ca04c2771c4ef09d62b5276ec36502960e5276bce330a553b3e080802c9d2f08341164e73856208e2578cb4d064a2ec20e4c4af03912af61898ed6934f052409843f38dc61bb21acc35907e62bd228ac1b518a10fce1ac819f0ae215642ae8abd14f20f8428a83131d9e0fcc73e89a70f56257435e8e9a8f830fdc73943f395c20c4c34483f31dba3a5c6e287c10c422bc4120867f1b113b861fb82931b2e19941d94edf86260f6c1d64ea989d63aa276ec31307e62a3c74b4edb8c263aaa76cc6d50dcd3b5e1f7829307653b5624a84a68f730fdc3dc4ead86260fbc7564ed384aa0dda6f3c6851b2d025e06584d91bce025a768c0fb02593ae6181835a9d5b0a4c7564e978d120fcc3554a8f8c0a0eca1acc359151e2a1a748c31307b60eaa55ac62f0d1611742df48e5845616722a1c3030f7d0d6647283590a8515162f883a68a873ae42ab8e910a8a150c0af849514410d660cf835907b60c4c55a855707860eb40ad8e96956b0f0c1d6815b15693b3e1ed837f077e1052763c17d082923960cf8359151e15c476386bf0fbe3b3c47286a49d9f292c1da83b907c610541bf89ae9d8f067c1ac8e4b86260f6c7254e7d878239f2547cec7068e067c5474ecd8cf21efa765c28d057d3b2614682d69d8f067c762c0a51d871a241fe86350d553b0606380989d7f057c1d24ebd814a3aee3448d4e9d732ad40af8a331c4228a275bc22b064d3abe1f983130d123abc3554eb589da1512547c359151e2a1a755c4330b3d3a2611a83429ceb))) (q (ReplayFast.packedGroup 6 0x1ed26eec4eb0a6a1c146ee4d8d87ca363284ccda30c160b5a755c6131d561f4c11085c71fca191284ac4331e721f4a712cd470f41318e0d88c629b83174432247e188661f4c7128e7e8e870e1c10184188747057c1d187431b821afc3f09094a12f0f3c17b8416a12b1a942f4901aa1270bc416850918c0a0afa847c61b0b49423617382bf1dee3b22824c587209141ae1e1906aa1170f34844c37f08293b7e1e18edea10f36040ce4f25851a0b9c7924ebf9a8e3afa842c6590b1a35b419e50458d120f9c7034651862a41122d6c3071a6213ac3288782887316b421c5083890a1322212c53109021092840c03b00720d0a803c147200d10863128420846b187c11a41ed87f607b2210c5d108421692328c73d0ca141fe3468e049ae70fec6b94da78c56369a7fec62b1ff941f6295852909ea118283dc587092e412283cc6a10c6a369a2b3c5670d59194632887bca0ef05ac55e5075861a0f1c72d5073890a10fa838c15f2055396e1fb8e5aa0df0c2c0898383067d41b631685bea047121c21f44018d0e18d42b384008b5b00f401d85ac8873408c21c506b82d60eb2834c635080310043584e7189da39c2281c4eb0a0540fe2c38623092e17ca766c1e91b023a26069819c8e9f161c7664235846a1d3c81f8e88a0cf1dd42c287d308661efc349850085331a3c14c5065829636ca82cc30720b1418e12a8af2a0c318bc2df503b89d640ea328c5ef0ca20e8282cc4eb20b114de1868536a0bf0fd41d7505d87ea4042825c4332095416e2a78e208e1f1c3c3698f8ca0b31a0c6a650578b8e3c1a82ac04b009a1712775c67d1dd5414e2a98e20a05313b48144d7980f2031c6bc505181d60422827c031006a141281dc58720754136712859ea097141476a810301220672769c3fb1da53cbe7978ed48e1314043bf8708a093188c36050478ab604a40f35045862e00b2821c25506dd4106346825506e540fe21581030a093fce7f9902aa07b1cfc2a485ed0f7d40ee33f87bea07318b434285c08a0714d428150378f2a1e6c3df8dc10bde0e9a817c44704261eea794cee71e5140a624b85489d3b12548174cab99de31640e18caa8913163430f8e8320521222699c03b006e0ae22d3c63507fa34ca21cc74f0872169a244ce831d3a10e62448438a06b00a40ba4e898ce63a22819c2532065150e33e8542a0671a2c702503181b60282817cd8520553fde65381c318a93f4e6278ca10386339a64fc0fb1fa5320e211849e98eb31d465881b1186131d60d681a918cd30be6178ce3193e070c6264c2f9fee32bc0d88c2e984332f467181b9193d22d663a8c83038630821e2c3c5116940b62a987cc8e631cc41ad502b89da40aa71ecdfd0eca38f2815c4950a9140a6211860ca04f108c21e502584fa0e52811c23100593f661f78fd8a0430fd46bb501f82a2045222dc04d08b600b280ec14d02593c9612a8f249da71a34769501b89da152280cc049008e07aa574c54f15d52b0e5798ae90a9e2b0a80bc0bb1cc940561698db705b536566ca8256a02735c46f485308f1314fc0a6815706d916f63418587088e16f438483550f121462808c55f017207a2687c5ad1a1e08da1f8c31307e20eca6d1c6371b45403e14983f50765403617b900b8c3a1922794c6551e5140264f483d711ed35de1498d76a00f03d40964e418ab23902802c2210b3b18442ce50039dce0cf2800c61d051e0aea7ffc62b051a0ba430e82d3071a0aea7fec28d0c3a18327fdcd351e0e120c22f4e59892a39626ecc4e31bb13fb610083e9082d3cae18283b71e553eee13f8fec8b7b161c2de4d7b827635ea791c13d1e45084e2a982129cc719ec73142998d460a6271bc04d1c6d129624a84a49e3701f47dd4ea985023c6a698c6831d51348e6918d309afb00c46be410f827a043a6efc0491bbd3ebe09e8fae889711d42254fb382723eca7c9c25b1f253d7630e8f5c9e4309847904f19891e3c620ffc55b03fd0d662a683589ca70f04729441f8b12107a366c58b0d9908562c582148d97162c3654fbf890e14fa7d4c2791f7d3e761408fc49d2f096c74b4f3d8bee3e720ecc1d91f511eee31187ba9dcb186c79e4e7384ee39ca3d1c14b1dc9149609a87a288fb11f42924f138d0a3c4a741c6731d0535b601d8d6c9ff318dc05c82da9fef06a40d68c609feb1d0c35f85488f1f04fc3c74ecb85d23b2a210c4210b7d3fce3a283a49e870c2c1bf8f429fe31a342e24dd784fa375a7f7c277046d179624686410bc93fb66e885e2856301c403582b11ce6008c0504eb3846e3acc11c42ff80e201ac31582fe9fd7036425f81d91c893fa62fd84ce8ea318dc26644358c3a191a002c0350ea21b1c0028434821f0c8c0874fe783463e9a7f2c5f50c0a0aea7f1c0dd01410236046808b0c19179613f85e49fc3185c24a84a29bbf05246ef4fdf8d0e381a7eec63508021aaa6b3ce691ace3f6e0b7816d1b212aee24984a291ff11fc23042d985b223fc477854f120d0b6616c8abb0aa62b8a16cc5550aa22afa168c2d90c0a0b4273ec31307b639f27ecc3131cb53f5e1788dcc8ce303a43384f05826a3c127eac52302593f4e0a5836502553f466f28efa9f9f186c2d34fcd841a090a6bccd7901293f2e24080729f9300bc0678137034201046d84f6183ba3d827cbc0791f2d39be14682ba8587) (q (ReplayFast.packedGroup 6 0x2a0453d84df14d613b453b8a6d0b8e17247018a8514ae17f455a8e710a6e29cc2a8816b11b129de18683c70a6614d453985570b0205f473d4231906e20ec47c8a15150e0d1c53b8fb70bb2186c339858d061a0f1c3518ee704620a4c73d816d1cb929de339861b0b1a0c341e3883b106e0cf418882311b3a1cf2536ca6b150238e452b495d831a16024aac2931d01240e277854f1a8523e60908a6a91df153c75045f3892a17ca472c3b913250bd617a8b96912f19b4842473d8d46369a35ac0c31e35194e1f18f248bdf0f7c83545ed8c2a239210dc21b1f5113461bc84d08b7b0e2457045ad879e2e6a2c4c2e71cdd07ee0fd841289531854472822b1c2d0e7e2b087d6811302246414125883619241c490be82430494090839f0c4e34ec69f82090cfa0c1c6a783eb1c7e0bc434290970a9a105c1da85e721c2185c35287db0952427c2d68954895323e481d8902873f049409081ff041219f472083eb1c7e15342f68309073e0eec4ae90d9112d0e7e33e83070b5a179c4824309879e3a920ffc6351a7504862de8125068e18ac178812103fe2a944838617213e257c1e7861d051a403415d82bf1c3213540488ef709520b548628aee83ff19f418384ed21b2239c30b84950e0e243430d8dc11c32244447785870c463a6479b87950fb640ac1cf86a4824304942de82f1041219f418383e92156429c1da83cd0242395c32987070c2e1a943ed87d50e9e1efc6a385ef1a72056c80881ff15de370457941ff8bce2b0c6e08ac10a9e2b9a090c5bd024a429c1da90ab07d20bc431582090ab640641848aa510de257c30b82851c9a1f743ea8dfd0eca351c0ff8d3915de056c30d81e70f6a191409085d91bb10c262ad85bd024a0bc41f48e2706f2429c1e683b52156082433e8307068e13b432986170d4a1f6c3ea87750e661d3c3df87910612413c86585892056056c0b1816103ce1ad408b81210e2e0d741c982590489194e4cc89491d361f6c3a787bf155a16146e08aa88b7b2bd433e90d9122613b45578889110a0494104830707d242ac4b38285077639342f38ff30fb61f542a6815b02c6058439687330e9e1efc18481e70b12045c35986bb0df61c6c0fa8b87079a26bc1bd832706ba089c12241259dd60494819867d1a7e29b427586270d420c1c329854d0aba16f452988d10e0e427c2d68a75127e0ee41468489131d16f6275867d060e436439e88cb07aa16f46e288d48ca719f469f8a6d060e39546cf87d707aa1954332873d14ee23442c390591bba194c1da83b902060de419f898e8e7b13ac33e830721b2416446483b507720eec383889f11221cf44694a6d94da43644675033a1a60492775c1250cfa390453884eb21a64352092c67d060e295c5438617024a29cc27585352152438c53d85e70d4a153c3ed8a5f2076137c7728a84824b29ec52b8617150e19f418384ed21b21c1c46c8a8103fa156c41b830721c63bac35283d50fb604942c5874f150a174481e903308b5438e1da83b90776264c39e89428ca70c1c27581190ca5438647085ad1539437e1bd8992a1bb0f3485350db87d21e62384c3d10e791c1e2c287090866184c38350ab879e42aa2f3c4ed1d621a942f385e90f7e1e5469b50d989da4332836c68520d916b61eb867d0b59435e3428d4ea1ab235c8668a788ca7194c1ad4ae184f60cea2f6c8fd0bda2b8284fc619213d434e2b08f0c9ac31aa46b086ac957f01bc55f50d18c4e4032289c6851caa41b42a685129caf13b42758ae29a9302e46a44abf80ce139a55dc2851fe5159e34383ed0acd07fe438886f0fa610cc72b85c715e62ad455f8abb09aa07fc32550cf894613542c050cd87ae0e9a865c67d00860104402837b06b942a6540870914ad366630e8ffd051a38541748ded0c8a192485483749a7f15646cc43f381d20fca21ac2e908691cf61748d3e8a8b1cf43c985449eb718743158f5aa19318a42664e5d8c5239726f0c1391bc115162a2854a9b9f12e46e750c79dee0b541c690c59b82354a861c0490242376273cc4df0b02106c70c864b0bf639e478cc2811e3143060699031093a133a85fc38b1bb142f617890bb87d2389a85cc28d0c560ba416950b785d2386285ac62b05a927b61f482d28e0f1c1c34b89eca167034436150b1a01a19142ea8dd8a15f0a3416a50ad8412106a159c2ad05661832855c2e71fd942a613d8dd88b8718942e141ff8ab607fc2c0853b1ba1429e1788fec8e13161421987088b1705a405981e8824b059c09281e68613162c1848704a14b051c0974eb986f63ae2728ce950aa239443c144398ce610e281ec6250d1617442df4e958cfa14d42a88e94874f0c1c0af9061207a0e9a851c5511bd6397c74a413381fa04ca850c61d0c8936ee6dd83a0895318742198eab0f521d9c254509f877636f46ddcdbb0d4937063128dc0a13b15442f64f678e5a0c9a6dfc6351b7d3d7622b84289e4f172430a87a6972f09e47f28f5c83ef16242c58b97001e07da758c7db0faa1efc3c88eb083ef1c040fac1f5009e07da2dec6230b79370630d8dc09a97354c1694d3f851a3c9a1d3cf67074d17b61eb830709da057c830854b0be217b46a58d3ea0c30f5c183815f206d384e7098e2c8d1b1a34830509b85ba0de420c47a7845623943d3832a9eef0c14142822b074a3ddc19547b585e2) (ReplayFast.packedGroup 6 0x16ec33986110dee0ed4104832d02ba2bd2339c7d30f421e4430886f70ce60eec44c907112bd19ce308820902ba290232dc121077624b232bc3bb128516ee118861104222bb40798a57139e1bdc1da8fd882bb13b43e9849514ee38e43d4854d0ece1dfc0ae89b887ff120c23043338c3a3b2a126c24d148e0ffc126c333042208c432d8a57049a273c5398ac31c7213b453d44558dee295a1ffc3cd040208c4308833307fe0844560832d13ae26f43b5892c86670ffc19980f287ff2abc1268aeb0cba2a1c22d8a03024217bc525424d842208c429a87e0842316ec2e382310ce60c7432a86571242189470290550b7e0ffc220847d0422216c34886990d2e29ac38388f7049a082c1c581251ada1154567853d1a3a166467c44559dc6154473086f8849b216c1268ab708a62e6a126c4ab049a193424084550ad62052126c24d1bb11c1e18e82310cae24841ff8211066629aa108c43309da18442e786910d2e1c1c280877d0eee1dd46fe87650f221f6c76d8fe11daa40ac352821101960a9c387822c924318442e48aad15ba13b421986970a022a143be87751bfa1d943ed8edb147a248476a46578462172432b8af292431a9415389648caf2b5411886550b8e38142e48a7b0cae2bb452046578242418c4fb45bb8b8e08c456f85c915f62a1c7838aed1406048452543ff87fe2a6c5ec8a230242275c2dd8a5687ff195c1ff892111b90ffe4ea8c8307fe3712641c9d50cae37141f388c893ab195c5ec8921115722ec09088aa9243158472a465797b234e432b8a1d024227546418a528caf34e45ec86551caa37142a686571a9e281232bc3d5033e08c4308812102be1f1475a86bf0fbe1a941da83fd137e029432b89209a7319546a78a4e99070f9c6e24bd99bce2bb452b4b9b89be19325cbc0b109952e1e31484c895c30aac06482a8958714cc3db4ac187ca422253bc7cd1ce21e5c34b8dfd0fa529b6312861d1a6642c20fdc3e903f529262a98a36948f19742f7498387ca389a32bc209065b19cc32d86590cae195430e82f71a66106c19683890716260c7f28dd909c6191482a85e094870eec3524a3d8c3a0bdc1e58eaa853b17c414e44c18c16130416d41258c3a0bdc1e58124946f393c7104a31a06e152a513c3e11c0d287e341909c9423178432549b989da10cc28249838c3a3f9432449378cb619542ad85308f370f1c810476b87761bda3a3c6551a9d1c2633f902e8df315446f546f78fa637e435246bb89da412a199c20107d20ccc86d463785e20f3420b443987da10e2118c2310ce619545328d4f15b116ee1bf83e30cba195482145a5879a42b22b2c20107ca422a2a3c3cd0a87082420a43ad877e0eb2252c3e1077e3a2a118c6730caa12945408aed046213ee1f183d8894b3b0c6a78d97141e04844e443338666375222dc37f1b1911461fc84398ac21ab2211c56102a90f66104908a846327f40908a4481bf291c11884231486186c51880df118610e451b84eb149219ec29a8a11208a26e469887830ee61e4c3bc86bd0f920f6428185010caa1994081842b0b4a171c2eb869f06f20dec4c18e831ad624dc1da8e4c846308c451b84399a7e2922118c54d0846290c06f88c30a0e15545248a2704623eda211ca3101be230c5088a491a7e411451b89b909d6108c74a8a3c884728c43c387831bfa1de484a8a1e87b328c469f8dc7146e28f451384eb1a850a7614e84a686bb1f347998eda86531204231429f81f60a1e043817481bf037c523415587fe3c2206fca490c4e34ec508408b82521a3c2b2863701720fec0f681eb01be0a1c128824b02aa3b5c7a0852b0116114433782d70f3a0dc20aac15500e6120424584ca850f0fec2b28d8b0a5e3fe422b82950ca1037e05c863701c2037c84c424588a2132a118c5d10c3618a426f8e191e1e132c267849b1f85089e03b80a684470f241a941c98fa610cc797415d8a6613fc86740f394f607244c9830321be295c30b8231107220d447c8a150cfa0a7c1da83c90d4a250c3ed8a770e5a1ccc5408329064e089c111815d11b205ac1fa900f06320c6c079854d03fa079c08b835b06ba0f643a38a6b0e3213b43a7824481e723bc53986170d4a1f542498837107220d472c8eb101e613c42118075050e41245428a8708b640f2211c00f0dee05920aec6170d4a1f543c887db0ef61ccc3ee876b092619f42a9902d1cb23ac4079815d09e2003c35d86e70e36042c782813f06b60d7434f81bb048a16c479084b6853f08c447c8a1506a623642a9829e86a70a4c0b5905e853f29ac0e489930606437c1a3838f14ae08c42768e210f2e1e546fe854320ce1d3c5ec8a81150a2a1c2b78ee48393295c11884930c2e12ac41d883711f2285433e83c709f637f43d78293204235dc29b88d907aa056c0b6816f0aa6364472c85470f2a1e6c3ba86f9150e29b4535909515021c24339861b158210e44a1873d150a108c2c386230e9e169474e85c7053e16e42dd84a506a60722560c6730c36174439e8c830b4913ee11888f9142a1e5c27d8a6d89da29aa27dc3c7092e0a4c810853711b2056c2a9854a8463297c33e8a8709be08c486f8993060629b44a18e9b077a29dc3ed8a810e5a1dec7db8ee50652171c542869f0e9e13ec5354a779d360ef41158f670fb529b630e90b684632a1c47c8a150462)))) (q (q (ReplayFast.packedGroup 6 0x17dc1bf83351762365c58e82c1054e250a6cbc83b0072182433685930b223d641d88a150776250c088809d00590ad615a81851b1b2af41e94d77961e2f7c2508be29adb16342c8843c9ad720dc6ec4d498c221bda5d5c181117a02b430485f718063de45d583d3122a2faa460ce150ffd121e06c8648830323046b581811a9219b432c8d6d090d2c8e5a78b2303522d9a15ec66b0c1219b42fb85930b220af40ca809d030a3b3a243cd6b118206046a486090bee121c6b58837118206046a48fa11aee0f4a6a4c66d0b1a196419e8d49150106066b588c11f421824336858d0bee19646418181067a2a0441b8993167e03d46c88d89174e08ac4a1809d058136264c988370bfe181c33685f711ca0ef450a8d671285060605682e91ad623047d0866d0cb23ab41e983d9068206040888195147a38c26c3cfdb076135ae10480ad1a730f8c6e948c1815a16342c988c104ee0ba411c48c1815a17fc2fb8d3904f623021e5c3cb0835352630485f70576264c4e58942918716342c9803b04ee376c11c451f8b1e164428f8462917b171c05685ff0bee19142c68d490b1e21ec46185c7117a02b26a4c8c30b8e02b42c6858f1a3a352445ec8bd1ad63daa6bbcfdb157935b60cc83409ad7320c0a68fa10bfe17dc6e8848b0c8535262e380ad1a7317fc2fb86449a3b172444048c38b8e02b42ff85f7118619124e5c3bd1c1d230e1bc85c7015a19842ff866d0b1a17dc2c782dd04fa33e41bf838705ee102c4588643118638a44e5887b1bb1272e2e480df12ca0ef44e54cf98b1a163c45e4c838cc219b41b882c71de9303e7b98b7e97b318242fb8bab85d20af25cdc03304ca37ba561c5ff0c0e19b42fb8d6695830c141dc832695072a0c4c94a8d968213fc5e14a8384562ec23f0ca8114d629cc3f08a5687ff163c2c883fe94bb05f41d84a47959e2adc2a78ad4947b198433682cb05920dba157c58d0b260abc518c2770471272e1828285045638b4711832692431544750448783360af2056ca870b1a2be42c78afb0c1217dc2c98209015a3a4452589cb08360e141bf848704762482514c2bf13ab0c4404e8d90939718240568e911496163457c858f15f619b42c9865905d60b9c11c8967090e0cf44d783b71c1d121e1bc837f135e17241db8305095102b62c7858d0bb6163457c858f15f602b41bf8c03135e17245d8822b079e259a056cf6b015a0f8c240848b090e275448982090b1a2be444588870b1e2bec330866d06e217245cf89cb17e927562c68af91116221c2c78afb0cc217fc30386090cda0f946c68c0f06de2bac0918d9101660b5c26682e7158a35b42238bab180a16645fb49cb835e069459d8b7d0a2f03ec7d140ad9116221c2c78afb0cc217fc304866d0b26164429989cb13aa09041f18371022e053403982ef015a0b5c01680af0162049c4898ac515d6155433f85bb088e361c28b49d58cc219b41f1836e939b147c26449cb87c60824330866d06de09c420c49218576259a461c3850bee18242ff8e91081a1914460c649117f123435e48bd950a172454048b1935617244d648af8bfa181432248ad892a125c52648498bea3fa21f8c16b07e1205602c805d0a7d18b6316868520a91fe6240848b09911f266d1870f1a911e4e2ae8e3a8f1700ec3fc402989023d4c28f802908bd1e1e024804d0a611de6425884900591dce33290128ed703d474f4767809a3f2a1d6c30d07591d1e2ae8e3e8d5b156435644b7892e240c70484b68e6b068c63645698ad23c32387c47f08c51c1e1f58dd28df30c146dd45bb8cfe16ea35ec58f0b1a1782348cdfd0bd90c6613d8238852f0c6414b83b28cab05541a1833f04f23a1a2ddc6231b11144e0b589e68a070f7c6e4445b810200b21ecc155007600e41a0435f81e6273a1a4c8b9024222a2196c8ad024222f2126c8bf024222ba0aec15d139508c6185845a84230f9c784415d8242037a0aac3d90d2205540ae86551b2e0934090832d1419055612686910242057432a8dc702aa16ec275867b0a6a08c42c2835f0422416c24b854f0f2a398c3c2877b0f7e111c6d683490d3e171c28988c311aa289c487421182aa232c10888bc86bf09343488121046218440ae86551b8e16ec08c85511d2a29dc3c387830f161dcc6fe87930ef21af439a87c920b6140c3528103076a1be41af8a5d042228a237cc3790d32401419d435f8caa057470383d50c4e371c2dd867b049a14d4118835f0d3e09042e385c90b822a32348c15d0caa055405287d70a9a08c4126832d138e29dc4df4155849a057432a8691073e1584228815509491a460ae8655087119ce2e48a82894b12944e645bb87b209340ae86551c82365c6a7859b941604844e244a58242284a218c8c1024222c21eccec302b90e8e21885cd0b3509361d1832d14c6125c1268a0902ba195431a8fdd119a057c2a98ec31c821aac4e18a6107aa19f418384ef14610e8e196815d0caa371c52c432d8e8e0572126d07502b90846252815d82ba29ac576815d14d608441188a35079a08241968953050a0eec5358209079a1844178841708360f541bf8dbb060e27a2108cadf02bb09342dd815d155e239c52b8a230242275c10483d9079a2a9419683d512920a141dd83a282bb16ec118824d04221f4c3d0879102ba236450a907114f505761188211049a) (q (ReplayFast.packedGroup 6 0x2f3c4c98807178209a405683e90ed62d1409e88051002163437285cb0d8e2fac23481210d7a043403680e703a9201e17889ae8b9720044d585cb0d8d1e06188843b179e02b4336858d0b1e164c32c8351176e095c6a98275067a22c45f5431188760dec5e741d58256067c0ea81cf03b62dc45c48b2f01823e9c0f8c6d90df607c20fdc04900961e0208ac43b0b1a07ec188801b00b238ac4038115167d0c460fd87cb015a182433685f70b1e36241888f3d1c860b9c15d8d531eca27b44ea8987030e2bc2579c15f13512bc62c688a70b1e26a40af88b116f9275621d858d077229142e4883986f62f6a188c66d169907ee3e5843b015a19b432c833d10720d7c2c9858d0cb210ec336833d13aa08e4038831903022bc4056858f0cb210ec336833d1aa60cfc1ec85ff0c12164441a83111b220b540fd8087016e1dac463846114522bcc0d082091acd2bce5a98b650b6e2d6a4f6c5ff0c1227b2578c9d5073202b432dc3bb0cb5275621d86090bee0b9c4ea82be94532dac5a7835116dd275633683d90cb2275241cc0ad0b1e354c2ff86090b1a164c02d8047107608e417382d48fc30ba454347cb8b1e2a1421d80ad0cda19643e58bcf17ba0fa43f08839067e225c488c76b0f0120e62c789650b1a2bdc2c9823d1c1e26b23f0c58f122210ec5e7866d1c86037c4408883015a17fc30485f70b26164417382bb057e354c5db82d506a201fc5ab802d01f62dc40af8af28f97163c3368e4301be2204441843b0c1217dc32c83bb077225944d682e714511e065ab8351176d11565e88bf50d3606542478bf0887b2f3c5f5869b032a123c5f2443b88761154304866d10722bc45f5843d08160eac3f0883908aa2bc421d843d081619b430483ab0cb20b9c0c0834317622fac0568be0887b20e422a8af117d617dc21e853308760de405685ff0c1216343228bcd17560e246c382bb04422be42ce87810f96280c33e869e9b0f16342c9823917620a844b34bab88aa2bc441c8beb0bee10ec304866d18060aec5a6ce431b592bc621d84550bee2b0e7008ac2887b10f457883c308752bc621d866d1c8510f622a8bab158616342c88af1087a2ffa578c45517562b0c6088af11f022d3427f8ade95e311545d58ac3182218242fb883915e2361c0cb82c09b0f361c41cc0ad181e10ec2ff8609081a20e26c3c45517562b0c5d880ad18222fac5788be18cb60a9c0cb8b1c9757115421d85f71c0110ee22a80ad0b1a16445d58a8717c201bc21d4d6b8ab61daa6b3cb93170216dc5cf4cf988ea11ec5fd4c0f8b1e164c7a74be796262c6427f8afe975733e45d54be18bfe17dc8128644975711542fb8a870bfe191413e80ad06ce11542fb8a870bfe191413e80ad0c863c445ff858f0b2230441ca8e03029e052c2308b4d16ca3db460284ff0a1a2b3a578cbeb0cda19641a18af1169a13fc4d24afb9ec62cf2561c58d15f2163c2e48afa951b02b41af4a839406292c0908ade91cb303c5cf417382e205cc6c848bd951a2f2241cc40505a520d6304866d1b0d1f861738dac8f6f25d41dc89bc890f17fc30485f705e6121c16a46718b1a163c2468f7e8cb724e432d895288ab163c2c685db050222fc05685e100de0e542fb87b48663275c54d812114450af62f68e251e5508a614088be832b09fc35e41818b1a164c51840b5975a2c1c2508ba8815b163445e81951502184405683b508aa29aa056c181016a0a0405685ff0bee22fc32480b503020a042c7858d0bc2120c45f8195117a17fc303822914be13242ab8a7314d614d43f04229845216342c780b503020a042f0848f0906065445e80ad0cc219ac30482bd11b20cc4539852d06ca3cfc50a83bb05d2250a198c58f150a188c33c902f14f50af605a81810502163c2c685e1091e120c0ca8a850cd61edc5398447180214d45354229815a0ba40ca858d0b1e02d40c082810bc2120c45f8f790cc217fc303866d0b26196418c83430452297c3a884c905920b2c05c8557200e0dda114c1950b1e20e441a858d150202d40c08281117e1784234848f17c62f942418be11286164c18c8ba704520af45c484ad0ae22f9a15ec0cf028637ba0cac181016a0a0405685f7117e1ed205ac181117a02b430480b5032a0dfc6d38beb1d2236b20cac0b5030222f42c68a81128606546018a82832b20ec0c08195015902d60c080ad0bfe181c33685f7057a20ec41b8d6701690af630485f706fe0bdc6d38c03057502d60c080ad107602d40cac381070617fc2fb8d6b0c8502d650a88bd11ca2fac05a8b7d030a2eaa05ac8bd142a23945f580b5173e063c5d540b5917a06545a680eb02b62fac0c08c030b1a2a04308883710760a6c1a3813b0662236405a8b65057a19c408d82b50dee1bb458e8de51d8102d641b858f150a20ec45e86070c12164c2c88129024629cc016809d011e02d42338f5714bd0cc60d281a117ea0d945b24195830202b46cb8da7032a02b40c08d971b4e22f41988c031762163454089930456250c41d80391585369e2ff85f7081a19120cac1811b2e0cc40ca8baa9b2f060445e80ad0c1219b45f58d971806369c0bf83b11b5a371c6e4c8e5142936b66d68df49b8f18242fb82f7057536b61de83bb130d369e45e818118062ec45f586090bee2c7416082a7128624747488df29b2f22f45f581810c12) (ReplayFast.packedGroup 6 0x102c81240b1917e2fb40a5832f1772010c01885ff0c12163c2c882dd04ba0b540ed81310256008451489cd00d602c406a80d908c22e445fc8bf702763dea4e6c32f029622fc5f686090bfe0b7416a81db026204ac0108a291772097402180310b1a163c4e68b9102761b0c2348a8c939b052c19788bf17da18242ff82dd05aa076c0958021017604c45148bb904ba010c01886610aae27345fd87d9027e12f4361847717f127362ab85ff0c0e15fc4e64a298cc202f406880cd01762fe45c884bf097a15fc3ec4a039f7a3e22461c0d105c522fe1ea86610bfe0f163558074865f2ee433085ff14060d940f8832f027604fc5c8857517f50cbe1b28bed068e1c5c018858d0b261e2c45f8bff100e2444121820d175200ec601827904720cbc1e28bdf11862cc406180bf1585230e024858f0b22145c5bb839b01be16dc5fb84c50a46119a45fc8c3029601241a380430e2e28a4140858d0b2600ec03988bf08d22fe436180cb01a22b0e5898e7317851e2e028825b04ba09845d48bc317fe0abc3c548c3829601242c6858f00d62b0c12d825d04c22ea45e18bff118639aa561c0bd00d6010c2c6858f0d862a364038fbd17fd28a67e68ba894070d1c5dc80430e2e1bb401886610cda199c2c7865916b20ddc09a80e91f32047c28386e5178609741948bfd107201ac05e8e370d862fdc2228ee8907320e45018b3103522e4241cca03172203340d086c316ee3fac5fc81d910710ca6283858f0b22142c2888bfb06522fda501c5750aee2fec5fc847721651b9637281a9036a27b65c889d582fa2dda4e5c27d0b1e164c12b82c706d20b241a38bed16b22cc40e08f989223010c13086c29163010c0208bb906d22d623c5c1030dfa07e45c88153082236cc336858d0b1e19641a185db05d206021cac15308220e5217cc5930b1a09e411c85ff0b1e11a44588bff0ce239ac17c8bf90f1620e2458ccf91f0a11bc071876717ed229e0658bf88d8b010c5d48f87041a1b1241cc46b17ed201e2348cf908de1f8628f8bf68f9719b432c82af067e3bca3d2c455032a123c34d8bfa8dcb0b2c59846b1831e2f7a22ac69917fd10f60ca82e3178510ee7c08c03168e0c7409d81088673060414d809283f738dc5fb41f18d6201d20e7c0c1019a2caa0b9c5f71c021ed413a88be829307ec0d081a3164102b65aa80f5168101d6546814900ea0f5421d80ad039e090437281730879073e03a83d5015a07c40e78311151a10ec71341f1951a01d41ea80ad0dca05cc5df41cf8b1a01d40a484550f4a2a340f883d5087602b43e588a706721f840e788988fc302b403a83d503e20ce454686090bee1f823e5c075151a07c41ea80ad0c1217dc19c87cb0fc30b9c1e782ba8f9702b403a83d503e211540a483d70672261c2c687a5151a10ec0e789388f4b29141eb890c88ab2a3403a83d50c1219b4724434d808e012c16d43398bfe18242c78d531de60b4a0f8c07507aa10ec05685ff0c1219b42c7865903e211541698d53068202b42ff807507aa1824169810d029210ec0b9841917b608041a6833888ab07c403a83d508760b9c1e6845483e301d41ea80ad0bfe18242c781f11aa60b4c3f0818083e302b43d2810d062207c23d2c43b0cda19641a083d9029201d41ea85ff0c120b4c16d804701ee1e940888d9101661e065a18a148dcb17fc304858d0b1e0434169848785e2176a0e7c22b02e6073a22ac5ff0c1219b432c8897067a0604169443d97b60d2c5df41cf974a2ec41a5810d1741052621e81cf05e2052221ec0ad139d073e03a83d5015a17fc30485f705a60434322814880eb02b403a89cf039e02b42c6807513fa10ec2ff86090cda17dc32c843d0292191432488bf04f60aec19e892d139625d221ec3b5015a163403a89fd0b1e28042e4861113ae1bdc4f441cf80ea10ec0e7840708a9073e05686590b1e28042c689fd087619b42c985c9087a052417b82fb125a08e41de833d12e905260568a0280eb02b42c6858f00ea073c1af840705e205cc0a4445597a21a6422a43398ed62d92188c58f0b2609c412b41cf839e03ca0eac3d91005073e05681cf02e607520e7c075039e0ed41ee8311079a261c48e8307022b186408a4311879e01d20fdcb51036a2c920ebc6090bfe37b4335866d0b1e164c2c88d5306720b5416984030166076c0eb8ece83e317fc2fb8645150d073e0e78a8d063a01d421d858d0b260f0c1e78a45047a24e4115837b174903de01c85930b22021c07b802c83ab17fc30482d3021a2fd20e7ca8d0c1217fc056817300ea0f3c0f8810d05aa163421d90bb03aa17dc2c785db0f6a386424388bf017639140368021025628a40af81ce83e310ec41c41d591320af448641cf92be0af457741738bee171c56141498bb62fd208ac2851b7504362c7859304ea095a03ac7cb022a2f7421d8bcf03f601d40868e1f10690436056843b021a2f3c0fd880310690436336860907622f3c0fd858f0cb20f6419e833f02e6354c488407588762f3c0fd80ad0cda19643c08b57021a0f6419f876b01ea067c0e781db1b222e245978075028203040f880a6821b0c443c08b5708762f3c056898713260fa43b588a7168a04f44038bc1021a03345c4814903aa03ec5798b70821b10ec5e783110f022d5c4c98807178209a44c3810d0b971c94171410d8876))) (q (ReplayFast.packedGroup 6 0x2e445e18007030e2c4a003c0cd01aa024c003843b1752098c16f407d82fa02a203bc0a9001a1b8c2c6859300ee2c4c01b80811ce606145d48bdf064a05e45c8813b0212039c0748d9100922d6203bc0a9001a379409a8087166201dc049829b03022ea41538bdf016204d40068de5010e2cc403b8093053601f40c08ba90ce22ffc13380ab01ba1b8c01885ff0c1204ec08480e916b2201c36386c90dba1bbc11389cb014e0b6a043c135015601f43388bff0152003437180470486021c5d4826702a62e4409d810901ce03a46c88b5900c2074c403812b05920d1c3628bb882a719b432c81530822355c6d94135815601f407180a9001a1b8c330866b009e031c05f810917222cc407380e902a607347f5808716b202ec096857f097a149a058c17b172102ae03e867117fe02ac0ab869717f502ae18e8c0317520c945ef840d1b6502a605480ab172200345bb80eb00fa1b8c0ec8108815300346f28b7701522c4c09a80b11785076609f857f17f504d606480d51f1902c60558b91063a300c5d4832517be103c0a98db281572ddc0548b1301d600343718de502763e3c09a8109053603545ef831d178610346c6838e81532ddc07580dd00fa003437180b1172204ec084831d18062ea405480ab04c6099c5e1867117fd02a603e858f0b2211a4029822917fe201c2378b5903f62fdc37784610dbe12ac25e80a91661037602188b1181e2ee2058c0b117860374358813581d600343718109063a0c946018ba881bb054c03e80dd006e0034386813f026a2fec5ac848b1ac6377c5dc82791752063c5ef82a11f2502c603e803701d60034371827d0162042409f813517f62d642458dde8163164c2c68e7317520c9435840ab96ee03ac00686e3172204ec084831d18062ea41928bdf01562f0c20682b5071d02ae5c8813b16ee00c406686c70dba02ac7f38b30815700c45c8813b019a2ddc01b807d020619ac33685930b22011c03f802d02023d845fe81a71b6101f6006870d006202ac5dc8043026201f45e1825d03b22e4409d80b10d8e172a0ecc07d1786003438680ab177204c46f281d903222c4a0ecc0d51f1a275206ac58d0b260a6c1518ef1175101f6006870d01562ee40988de501aa2cc403e8b1300ee07645c88093053606040f08ba883b30354598807d162601dc006870d01562ee4098804301623794018813b06722ea412d86c70dfe07cc0d78bed014f067c37281a316b2327c5bb407d81aa2cc4006870d01562ee40988043016200c42c685931ce62ea412d81d9030a2ddc03e818f172204ec0d186c70dba029a0ecc5930b1a39cc5d480d504fa02ac5dc800d0e1a1b8c08185ff0c1219b432c8bdf06860c947c9829b206202045bb80eb021204ec09a8b9116b210441a282da81ab003438680ab177204c4371804704862ea406a8b910276076401b807f1b22039c0cd8bdf05af0c9408441d981562ee4006870d0262090c5d480b101aa2e4409d8b1303b22f7c2068ba904b60b2c5f686c5068e0d545ac814b2049090e023827d001a37942c685930076300c11c8e73063a0a6c58987ab1f1a04d45bb851716b10356006870d01562ee45d480d5162607860c98bdf03b30a9c7c940d5831e034c06a8bde82632fe42c6859301a2031406580cf17862cc45898b91031e39cc0698bdf1752035614d8f92815702c45fc80ab01a203145e182c9166102c623481e0815702ac607836916b204d445880310d8e1b2439286ef1396230c5e140ab981e0d8c5f6836916b216342c980b10de21bbc39486df01aa2f0c1648b310382089c0558b13095612bc7398bf717520ffc1338bfe81ab09cc2c6859304c62ea411c829b05c102c6607836317da0da45ac83470bfe18244e58f9917860b5c0e281ab036e098c1358bfd17222ddc5d48bff01aa076401d8bf71aca3bb45fd400d8dda0034607836906c60d1c5ac8bed1f3206ac0db89ec801b2ee40588b59026a1e2c01880430dda07ec361832f026200345fc413181a2033c5e18b9104fa0e52006c13116261bb405881fb16b22ee438b87570486122c23f848d17f62fdc5ff850d1e4216dc006844c848700dc5dc80b116b204d43c5803100861bb40fd86c301d2040c330866b0cda199c2c7865904862fec7b68e3717ee3bb47d9835517da1b945e180cd01862e44598804700fe05e47ca4243977202c45ac81350f1600c402186ed03f61b0c12183290ae62ff2121c0e9026a149408f835517da1b945e180cd0afe2e420fdcb590b1e164423481e104522ffc2378bf708c2118c25d84bd0a0e2ff459881c30a4904c65dc80b116b204d43c580430062198433686670b1e1964121813100de055c0a98bfb1722031c36181e108da3db40fd42438db601ac05e86c303c203640708b31172206a411341e18b1a163c5014131977202c45ac81350f1603a402180310bfe18240988bc305a6090c59880c90d8611a437686610cda199c2c7865905ba047428383291c6e2ff45fb81e108d611142218bf9097e23aa16ec0c90e4620e45fe81b9035a2ddc5c8817b17be0a9416f424381921b6c11381c310722ff2098c0b116b21b6c0988b31017e089c0e086e517d904c67068bb901622d6409a878b00861c5c376803106aa090c7cc820d036e07145d48b7717fa00ec17c8feb114e1b0a058c8bf17da02c45e1814b065e) (q (ReplayFast.packedGroup 6 0x1cc0a78b1e839f030459080030b32001c02880bd0b1a163c08e8b29089616dc3ae88750e36375c1238b2c823b012c1888dd7190503360278053019902c6001800701ba03040568b3b0b2616347398b270b3202f4026800b08fe04dc25d80b10182001c056800301ba2cec2c9858d1ce62c9c2cc847f026e147c59b8003023a13fc0cb8b1e823b163426f8ad681632ce401b81ef0cc219ac2c68b210a5606b46eb8c83165a0c445948351116607940b380b0822f12f409b40ad830e011c01b807f1b22001c33081171b6e047405641378b1e164447f411d9ec241a403a4117800e12fc33085ff059607c2056c66b0cda02b206ec48d01b90336066811c82071bac37d81f4819b1bbc3ac8448800f0334067866b0cda073c09b8bc7008e01fc01b8d91000e045c0c380ad832e0402003c047006e01fc6c880ad16aa001c7b08b6d1796069c0818eff0dc61bf40fa4103808e00dc03f8d91015a040c001842b0af222f20ecc0c71dfe3b6477d41d781d6068c6bd418f85962fba0bdcfd10d85054e0758ef8827709ac131826917623e045ed4077809201da09bc0cd018e2c2a09ac143026e2d7a098c04500862eea08fc14117ad043e0678f9e821b30447d28c0481ef2e345bf82c9170208340738b3d0cd619b45a8810106aa061478e8b890dc20b5a076cb1509662c6a06ec58d0b1e19046d440d586d2303a001cd6d000502ae32485da815317fc2c685f70b1e176c0ca8648814f2d8405385090a162d6a053cc010a222d7a003c04901f602c2001c003168e060c0cc818d032e2ddc5ef8b911626001c7c78de50dfa029c0a18bfb0ada2ff40d381f4814f000c5a3818d1722065c589818316ee06645ef80071f1e379437e80c703f10206330866b00920134296407d808e3a8a03bc0f51b2100c602380f68017163c2c8870e800f0a6c15382a5175206045e140038006001c5e9810304d209945e187cb1751000e03b8bf9000e2f4c09e800316b203a40188b1300fa0424373800b0e2203440988bc31772320c188407d800e2f4c2c68593063a0c8c1908ba917be0adc11e403180062d64074804100ee2fe40038bd3027a040c018858d0b26032c0058109063a0c8c5d487cb1eca08f45e18f890151002e074804117f2001c5e9813d0062163c2c886e10dce1bac36484691f1211ac5fb84630a0e047c1a38351021a2ee2001c07717f2001c5e9813d0062012403e80810dce029c0018b31007e1b0c38680ab17520c8c7d7810916ee039c005822d01622c4c153818917bd02c62c98591006e116a055c07717f2029c03e800717a604f40018b3101021b9c081866d0cb202ac18e833f021203ac0c48b768157001c08187cb178600fc5e9813d006216342c9823d01530a6c172400380ee2fe405380810dce01f4024800717a604f4018858d0b2602a45e18003175200ec28b8b7701d6042418e8321071a3d9411e8bdf17722ffc14d82b712222c4c6f280868007020437380a9178601dc5fc80a700fa01240038bd3027a00c41918faf02122ddc001800b0a2e1b0c01b870d16260a8c11640a98092001c5e9813d02061f2c5d483231f5e04245bb80e70a2e074c0308a3d0255029e0038bd301a21e945e1408180ee2fe4388808101a203140988bc316620b245dc408180ee2fe403e800717a604f401886c9008a2fdc040848109062fec34e8bfe810300c403b8bf900fa001c5e9813d0d9201145fb875b0b1e164423084ab09ad01f6234847708d61f845fd4077800e2f4c09e8103006219b432c807d00ee2ddc0758081063a0d0408487cb0dc21b9c5e186d90e4e029c598803f01861b2423486b516b210f44038bfe814f01dc5bb80eb000e2f4c09e8081063a04243748739020619b432c83410f960cfc1ec807d0c12163c79183471aa62ee456d835117da2d640ed80a7172210244d385371c82075a053c07716ee03ac0038bd301020c74081866d0cb20d0409e81090dc61bf43e58d5d1785020603b8b7701d6001c5e9807d027a020408486e70e4e029c5c880a91786033417140a9800e1e945e940a7800e2f4c3d280a7175201dc5bb80eb000e2f4c09e808102121b9c36a8bc301522c4c151808681532f0c0538ba900ee2ddc075800717a604f404081090dd21ce43738711015202ac15086b08157001c5e9813d0b1a163c48c891b1d2e17245dc8bff1abe0d1c08640a9814e18242fb818f0575029e0038bd31eca1152043c0790192024a040c07716ee001c5e9807d027a040c01886610cd619b4333858d0b1e164c2c8865906460c845d48bdf00761f2c11d8f651c5608f41c682b7178601c45ff829b17722c4c06480431f1a1b4c3638f0b100e2fdc7ba8e3480ef01dc0be8b9080ef001c5e9813d020601dc06680c701822f0c5898b310f9600dc0c280471fd6145c59f8bfd16b20ca40d683f280fb16342c7825904da09a45ff8bc30c8212342ef4077800e2f4c09e81f9000e2f4c09e81030062160c2c6858f0dfa1bfc38086e30e4e01dc5d487cb178609a403e831d0212000c34c86c717fe11a46b4407d800e2f4c08187cb178609a42c68593047a0a6c16f40778dfe1cdc37e870d0dc604f401882650646043c084837d0006002c07780ed0cfa1b1c116822f0e0a18543d083a2801b12ac224400780ee2f0c03e8b91019a04ec381800d1bca01dc03e80a90dc6) (ReplayFast.packedGroup 6 0xdc039885b00fa00dc03980b100a2153400b83fb0252031483b85a70186362c297846106020c2c1cb82010ca6079c0ad8843105621bc3ff8dad1575030e2a680c3002e0fec09480c50a661a3c01d803d0b4e09542308531126e13a4754803b007a16ac421887b1a3a38e2062c68f06e20db4337825508c214c2028c07d016204a41fd854d01720142061c68f025214ac83e866f1da502f62f683b71c2502c603e803700e602c42a685a7017a21bc433854f109902f62a685a7017a02fe78385d1110d02f605c8017007600f423187c91c3617ec2f185a8816301f401b80730a9a169c058801708c6219c437854d0a9e213405c84cb09be221a058c3fb002e153478386311a6a09547fd84c10172368c2f282d0815b14d434f407f85ce34ca03ec03700e615342d3807d00fe02c42a685a70aa6213441b85a71b4202b444340b18a9a169c3fb40ad85e2137c70c8f170c9501fe3fb855110cd01f62a685a710dd014e0aa830b210100de2a685a7008e013401b884f0996137c44540378a9a169c0238049006e1fdc1fd805183fa07aa027c04b008e182c30182da806f154c438403182e20c6c807400d8c263cc2005c007001a002c0c88b50801700340cb800d030e002c0068037000e013c05e8003085619ac336858d0b26040403e8031167a2c9407480c501862e545c1848b1ce6037408e8b7f11ca2e040cd8b89064a04243898faa80630644006400b801a014c028807f0322001c027800317322cf45928b6709fe03a4062814902162e54370803100161bac7d98b9280ff164c2c68e73000610ac32c80070cda05e40c28b99167a2dfc5928b89068613fc19280c513422e5406e88e480a3164c006858d1ce6001c02780510cd619b403e810102f20b2c07b4053800e014c5c18b99167a030c06880e9164a2e5408b8b930a1a02c2029c00d0cd619b40bc810100fa014c0568b370a1a01fa056c507018a030c5e38bc9001614345e2407f96562ccc0568f8a80a7014c03f80c3163e03a40588b3680fb00dc2c9859100f902c6029800309fe1e3a03fc00308562f245a088bd01d21e3a018c6610cd601fc296400d801a00c42bc80cb000e19842ff8b950aea00e635480748063003406580070cc219ac018852d0a56155c09b8571172900c60068007006200e405f80b10afa2d4205fc57d173102c606480bf000e013c02980030b1a163c2be8b2517062e4c06e82c9083a14346b3844d153e2b943aa84330f1a14e201cc031001a02fc06580070bfe181c5ca8b5d166a301c0fe85711812132402980bd019a39145bc4031801a02fc06580530006163c2c8800b1f86119c5ae8b35180e302c2628c090a1600e40668b7900622d2427f8aca8073181c2c785910f91003600386610bfe2c140068b150162039c58b80c515fa00e406740e78afe02b2067c00d162a02c40038b0500a615ec001842b16362c04330866b0b1e164458c852b0a163f0c58e80cd160600c45f38aca819b142c001858d01e206e46f088fb0866237a058c0070ae22c12056c00b00ff11fc7b6403983a207c2006cb010cc219ac220803900fe153429885110a9a2bfc0748003083a11040038b05085600340cf80cd095a03b458b8afd0afe07345f38efd160500360038b050af61444001841d009e014c05e842b17ce2c6447885390372070c3c68b0315fa1d540068e4480ff001c5828571163500e6003818d1609001e0298003018e0304003807f1f062bf406e82c9163a2c2408b8b15083a16dc01c8b01015a2c0c07881a1016211343798f708163045c58a85110a1a2c6c2b98b18815b000c08b8b15083a00c47f58aff163606b42888fc70a4900e6063807f000e3e0c06e8b1d01822bf41648b09022e2c542db80ad008e145c01c40ad800616342c7803b015a21ca01cc07f018e001c0608afd05922c247c180dd163a045c58a85b70c1219b42c78b0300722c3c1d880df07360b2c58840ad8b322c1a01cc0ad007201dc03f80c7000e030457e82c916123e0c06e8b1d022e2c542db80030b1a163c1578b070b3202c42038a7c81632c0c2c6858f162206940598908815b031c03f8b03000e030457e82c916123e0c06e8b1d022e2c542db80030cc217fc2c6858f015a0abc583859905962c440d2890903ba07c2056c1ef033901fe00380cf017a16342c980371ce602b4087819b175a011c03f82c917c62ef4058810316f2039c03b82cb16922fbc19281a51af9040e2c9858d1ce62eb47ac8b491f260a6c05040e7819e02b45ae8b790342040c06780ad000e043c023803700fe364407382c9177a013c08d8355031d02c606780ad0b26001c2c68e73175a043c1648bbd041a011c01b807f1b22039c0cd804f0e161c44373814716ba02c40c7414797c600dc03b82d7169102c602883551e3902b606080ad01622cdc00380dd0d2e2cea058c48b016202f433084e70ae61f5c03a40b1815a02c42ff860709a615cc01b80ad0b26001c2c68e7301822c9c05881cf009212ac599800301ba2cec2cc8053017a19b432c8b3709b6076c594827101aa01cc596814709a22c7a0edc003083a166422587570e1a1d347d58437063a13fc6c08b1e839f12ac0608b3309b603045908003083a001c06e8b3b0b32014c05e858d0b1e073c59b8f6d0a1a112457288610eae16dc3a68b29086e0c4413884ff1906))))) (q (q (q (ReplayFast.packedGroup 6 0x118e1dc888e80ef29f45378a5b00ee29d200ac01518f631f418f8c7e83eb008c0fa426584c60992230c02520691166265848108b1109600182b916162f045e6837d1745004e212801283eb009c0ba4101820207d222dc1b1185511663198421899e132c24d84628027004c2108c3d038232420d5c1a1035606b466a4455995e069c649426384d6098c134825919f5099612c8264811b0234016425984b23d5412e426584ca09b467a444d80861f1a00ac01506420c8c66d421d843a0b6a225cc9b0356334a1d1c0470745112619b80a0884b108421281af035630aa222c23901e5110e102820700e5087610e8d5302e10b4e2fe82d288830084050443f836206a465d443d836206a463b425d887a10fc135825d1a0d10fe21e8d0304c2343221ec25f04da09a4682443b86420c9467b414182822e6a14cc31305310be618d81da83ab0f7472181d51e9a0be205ec305076e02f484d84a8886f313c65f81b51941109664b8cc10352310a210c421037606940db8c2c8843004c0d181a1186500de00b80370342069c61c4017884200dc00b4421987a32440e18cc6800311c4000441d89de3984481441189de4332207c28d0b1a187c3064409884a090a1ffceb51b0639321f9c219046d00de0d1803687b3111c3de87830ec1087610e8256874f333463c832319910e8e06b8072873711f4841843e872b350481542a189c2136c039403d983a00f415082a7182d00f601e8c14871b349c64684ff1a510df615383558b320d0203fc9a512a601fc51a434d8bfa17d41a64351993a06a4624434593660c0c4bc42cf859e12e4306434399fa34441918c8a86830d044b1430f861e08e21a0c3430ab2255c4ad834321a615741a043439c7e25021a0c4ef1296125c44a85530682152c0ad815f126a279c4a0434186821e543c2867b09de154c08c90610a3224d422383f71b8a25821a0cec3124d0cfe646832319fd0cf613d828101e50ce63e483fb0c1607ec1288ff880a70c14029412384aa048a148c30b02f1048e3178ff108b202e41fd82db052a0a44154802d02463b4a197c27702f10ca61dc815b0199021604280a0849f093c2ea907e85c7184417187d085f30c6c0fd42ef8d024362076c61b0aae137c7018e190bae03b479d820a85cb0cac71182aa85c737e401980350b3d0b8650283b9131101de33f84470c46153c24b84ef0ed212d2008c01100ed0b7e008883485bb00443b3408b8022022a16bc0110c9904960088124856f004472e42b58022430a154c0110ca10a660088298853b00446ec42718022375a123c0111f75090e0088ed684770044719422f80220bba114c0111c69089e0088e30841b00443ce420b802237420fdc0111b3907d60088d9083e700446ad402d802200b2039c01100e507c6008848b1b8507be17b8a6c83cb155c73c41e18a9e12da0eec3b90df1076e337877283af17ac14e41d58d46255205ec2850179074630c8a42839f188c38441c98c2607220e6c5511d1d06461db8f76816f127405b418f8d0e1ab20c2c4f51eb900261f5800882f70554837417982aa0cf20b8c1550685054e0aa833e828f055433a413785ee0f04800412f851a423208ec1551aa9046e30d8420818b2aac0014009851a36fa002c011091e09fc6f140018942001436980950002002406240e9894203a208bc8b907762242087c62b0f6a0bc42fe8dec821306bc0d58c3882071f3479987d281ef131c261860c81e705541a04087854a021a017c02f02f5030606081d681e316e43d684b481db00441058dd081d3031c77d40e785ce3b241688d7f1fc901fe56c807f017f02fc2f640dd876e0a14182822b0c2a1f743ed87d51bfa1c843968d471a7a0aa45708ac106560e9423a8269027a054a03fcad904560374396807e81bb1a6456040b7852a02dc04740cf802201246fb40cd9c9e406a062c035094211c43a440c387763a8205fc75300ff1f6c74d407d87863a42032c6171c9e1f32031c4331d3637e469e406187ba017e1e1841680a716143df405189de2064747403d854a33ca01dc6171cb100de0de81b51951005e62b81b91859005666c832519bd004e66085151945004600a8011006e004c18e807d06fe20da009c0110026230444340138022216c00a8037002620ac40183b50076005c05f8880802f0c14031806100be019400b86790bce21ba01dc0150026004442d80371056200c1828619076a00ec01e806300ca21ec2c2822b1aa2014c03f88810bc2347433c80511a0101fe43d8619076a3c1c2e386f71085014e79387a720ae2202009c015002200dc4158053002620dc03f87ff050a200c1828e9b0faa351c1d2815b04123872009c013106d01f6401830b03a9004e1da805300fe200c1db87fe8023005403e80130022434c0ba407d802a01f44108ec3101e0c1c33e80610026019472090d3025e14fc42887eb07ae046442b84ef02be154464d85450d361cc2058c4ef07ae19f41d3407d9d863904869807d0242434c761863500be0044031880b102e0fac3a382f11b8a405a03ec80910461f9433e8535103e428c413405189fa1c1200ac0511dc20fdc75786350526018402f801100c601940b58dc50d5e00542ae901480a30144725883680a301444f383c300c60184576839307ba3b1a028c0f3103500de40d885b024220aa00bc54d0b4e) (q (ReplayFast.packedGroup 6 0xaec0808279019e077c24885230f45023e16f866d0b1a164c26c8e7302e2177404789151b662f9434d8bce8bbb19b42c685931ce605c4001809d0202419459f899089b3000c2ff858d0bee1924262408f80de134c2ee4055800610ac2c68d7708ea2a9a01ac035028a07e4380875b09b21a6201ac003006a01546f7875f09b22e52008c6070c12004407a8a3d011d1af62ff858d0bee163c32486b58bb63daa08ac3bb0229029e05386b4854719b40a98f3d000610ac5e08b45174e2c3c6bb82a3179d0df6001858d18262c6c1be8bae88eb000c5d3859917d5098623a826d04c22ed223acbdb04be2efa017c00317d62c3c5b88475005d13a60018be3161e03a45b8444981b61122098c0030b1a13a2096c19f025a052201fc03f059204c234fc47d0006163434f409980063e3404c8b788d77000c21585f70b2609e475940d1800e2e540688b828d6b000c2c6883d10aa10cc43044738c1219b41d88d81122a047c23946b1800600d43618def1bca2e545b38f97160911ce5c48b7116ae0684001842b171235dc5878d7916e103d66b580f4828b2dfc12d8b8082872e240a18be4827319b40b886090bee0aec48a41359702097c5c2411f826a04e2022c145023e2e6201fc045007e2cca238c00308e211cc603466796963e6a114c2cb0cc2199c0a482290fda1fc403287e88d5b000c2158afa8d5309ec0bc469f96fe2e24582837d173d05160a28143170904e65cc813916a10106021804116a51a665de825b17591a4602e805b0d790dce13a83728987189c32944bf898618a425f8fb50c910bae0908a0684af0bac12b45a18c3616847af864a890b0bf430285fd041614dc3218485211d1a3630d8d0e8ceb227c1bd88a88cbf192c14090450c4e371432f86528ce719c434d8d188ce31a6434b8d148cbf01bc0388392835332540d48c408ca7192c78b864884af095c16d46518d1e0dca326c2dd0a5519062e28a40872f0e4c1f283968c6718ac25e8f148a3b19f428e45bb8bfa38421aac6291092192201ecd2d19fe349c01e83548a3b19e450042438a520134121451b8a3a146a21dc5bb14550c7e21d8c85063e321a10dc21b076118961bd89b08c07267c4c0812112e117ee1429048817b02f415e45e589de13b453045df93160dec4e145d9931e0dec4e341e18a9e188c0f0459b8b3629822e5c9c70242298a05ec3d50179171609089f68ae7125c24a8a1688a704844ed439b949e04844df4339a04e0e6a141c5d308a5052e0a580fe83c3111c2c384ef1a86078419c879701460a0c3d7857305b516fe54d812113ad16ee55b812113c116e631882530b8916ae1f68d9e8b5313bc33d854f088e350c20e87970f5e1a5c3dd4339892e361448140c7888e031a091c1230671160e17885bb0f7609042e3857f85a638022b9c2410b75114e229868c8a973f1420a43ad87be0eb22a2c62b05d2402a19fc33f1a2d14e62fd86030c85145e65f81b919411426284851719d5149e28c8cc1038a3242240c2f72141112e3398a7e846f09e411b41b78896331467481b7194d0cd619a839684d3149c29281b7187103260648269090114de2ec85d700e5086610c8a308a5b12e431f8fb48a4f06ec2924481854a1b44043446388c61202284c5170a1114966368cd5036a32da28fc30b02a5069628f81a50e69147e66a81af1891145e28b81ab193a06cc64b4519837206fc6514517834a068465b451583460684618444b996a112a288c89f077222e2231c3bd08c5143621e8c2688df0bc4030441398da32dc0d48cea881f1a8c1ee82e71c86104c15c846f08d6103c10d436d85920db2285c37f1b01142666381b719510dc632f866906e1093612688f089fb0a4c1ee8fd6896b186425a40e5813e039227ac387070a01ca274c93d068210cc49d44e798ae07046544323918e22dc09088f685470c8c151891689c30f7c0f344db89962842269c5ff0bee02a432144a5894a29a2230c1571b6502360fa846101f60232268c6250baa16fa265c48f0916192a263c68f1ae513165348a7f086629521d4c047009a132a15bc31b07520ada260c9011146018c44944bd85da0bcc03944bb8bf6180c32444b780ca236c4718611146d12d6308834081bb1f7406e86908967000c2158f89173e302c58e8b7d1f922d92255ce2f1f69115e22b802c89530b1c81c445b837a31421a8c1fb1be100de01b8c53194a06d46614037806e31140d48c98806f068c0d08c34802f00dc00b8351035a116a131c263173a2da40df8b8e8003032c00043f998ea3f4a17cc56107f100de0ad8036853f0c4c17c41d383a60a7a0c2c49b0309114630986ba81e318ac6cc40c78c4603c2017c0c7005d098e13181a703662dd2131cbf3034a2dea12cc25904c5087e305821f03f50b4e2fa82d2861f085c4dd836e847f09dc187823e88333f1420c426584ca32aa1fcc3f908a21abc3328a8e893b125406642579d86095a240c88d07762272114c6590cda19ac114414982922c8a21fc977131604844b54265887e099461d430f82a60c3c19d41018cda19ac080415d82ba299a07ac0f5214909960d68c7280db01c4036406780d6019c29f406d80da14fa131c26504c633c41338d0c88fb17dc30482c086eb354c1ba446f8bf63a4a235c5f5212111a678986350b4e352a19bcf03066e05d2233c1fb0999) (ReplayFast.packedGroup 6 0x25fa0b7c1cf207625ec18189b482db0f0c1ee89e71c863d340b6816f08ae0a7a005c00b15e907566a48aee81ab19f475c400b950e035400581d5155d077e0af830507721a9406687d50be23afa0eacadf1226185c24a84ed1496057c83880cd0f2e1e541dd83b91bfa1dd44d78967212a3d0c57c40d59506002e5438ead0015034654d89a512a60ef401d400b95da0f0c56f800b01a2364c72183dd0cca19bc736841480170e6448980d5014a2bac4d783030aa214d4606800a837723dc54d89a5159e254c1de89208357137c6fd41238abe126c09141a5873628120cac55d0b01056604781590d2e1db4132418185ee0f2a0b9c293023d0566047869b185d036606c8e448297102c20683aa8003000428d41498002052a0a2c0010a59050e00082b6811b000404640ff800203fa0a0c00103a904ee00082ce810b000404240f7800203da09cc001056503c600080f0826b000439e4131800241e2096c0011ff9049e0008360823f00047a5411180021482086c0010c19040630c8617129103d61c4838b053903a617589c081c72ae44ec8ab105de289206bc127048503561ac8a4a81a30d6448940ab800218a42fe860b0155033e2fe86050c8503261f08dc50c6a0a4c12b8d8e818b241447e88ed0b52243a05ac62b086902ae25f84cc81532bd42a88aea814f0ee46a4405580aa233204fc6710ce634aa04ec13705ee0f04147821b0835026628688b4812f000406b84aa811f023c7fb81b1035a30da047ccb919d9021e28b81a7035a325201fc509007e149c0d58c96810306cc293406f80de01d40df81b3038e30f203ac06f034a331c0dd8c5680df01bc03a845b198101d60d381b1188501be0d28cea80ab14d44674051948a352451a404591ce23dc6a4890c8087056c134404187520d4201fc1a70a3100e61e0840e806b04a4263402f855a0862008c7870811002e3418050800f153c20e40018002013402486610cd6001c3c38815014d001e000805d0ada15bc26980810d220134024858d0b1e219443c887f0b920432001c0e3091609c2000c5ff000219842b780388003000433085ff0f9e01d2000c6610bfe00042b88038800311c4001808f000206640c18043005e001c067800b172a2c1434f8b670942060403c829b012d002e020800788e217fc2c6858f0bb606542c0900d02e6120c0c0803f000e011400880d5001605143584007832a120c01f858f0b1a17fc2ed900d030205cc2c08471006a002c08f86b1000e051201ac50b01e9001e003800308561ac401a81f9016a1bf412d8de516122dac0748bbc805f010c00081830332023c238800300aa00bc022806f05363cf40888227059209840438b95160a2e0406584a10899021e04780010332060c0218055005e0106003804080df19b40c0817908e5010602284710b020044641831104c20104358402f85be000c21586610cda164c2c88f81029e09f46d9902508fa1a7c088802d044e0b2416583a31c160ddc24880b31faa00bc1be8117034e06cc5b9402f8d3e000c215858d1aee050c23a883f005d015623881950b02120c01f8055008a00440058c8306221ac409a86b100de16342c981f901aa1bf418c8de505360262037cb0d04be2c2202ac19500de027c8124043800206640c1808f00aa02ac0548043160a2e245b38b8301922e12021c0450c1217dc15f80d108e207e437e8de509d2027444b825d0d62010c5848bb3010e2daa04ec5f70bfe191c0688003085619646c08259013902a6055858d1f02109409d85f70bfe191c0688581082e02741b280f4813b11c42c6811f09661ac4062887680ab00040cc808f015601547c086bc80ab17dc2ff86470c120afc2c6858f084a0154098844b054a2c72000c08f00020b7c054809d025a033c2ff85f70c860402096c58d0b1e121a04ec08f00020b7c0548003085619b404e81530f963cf448a8b3f17ca35dc5a284ff132902760478001013a17fc2fb864300061634262409d8b1a163c2ed8333013902a62fb80a9015617fc323841707d603061f18a82815717fc2c685f70b1e02aa054c6090bee0afc336858d0b2602a40a9823d122a0a8a054c6090bee0afc2ff809d0c8e1aec09c8054813b19b42c68593063205c47bc4001811e027415780c1081a3dac3338471000616342c780a90bb6120c0b9803f01aa2e5458286ad028a000206ac0030856001c01a80b502822f52060c09d0312023c0608f6b055e19b407980d507a63b8403a40d58b1e16345ec85da818316042a683b50cc217fc2fb827d0182190c54386ab0ac23b7411440c181523c4404fcec300e9027626c86610bfe1af420283c4811f066c0cb818705be19b42c685930b02023c04e8e7301b605c404f903101a600840a480c101aa105408081df09a6118c037812d0ab201d206ac0d30b1a164c73980db206200840a485ff0c12102c06a82da8183000c5c48be5168a2dc459784ff0181052633681710b0215342ff858d0bee164c0a480cf02b22cfc64181010c860bec0f984670c0601d469d8463096e2282080c58d0b1e1ad2067c6610bfe102c1e2409f85ce023a04ec58105be17fc304858d0bee163c32486bd082e176c04e80d3013e052406a82d4813f19b42c7858d0bfe17dc32485db0d7a1aec0b88fed0b1e16342ed846308ea242a04ec003085618242fb809d013e))) (q (ReplayFast.packedGroup 6 0x31617887b507c6105c325861b076a171c0ea8aa480ef01c4005807701570dfc69c4077801601c42b7854d00ee02ac2b58629201a03141ed8084818b0bc41f18417076a019447380ad820236b40328a2303be2662055c1ab1b5e0f9484b8097820236b412c4077801601c42b7807707c615bc2b58629201a34e417887b5082e0b4c30d818906d20adc0db853515c50216351807d078617f405585bb0f66380c17d82fd03e501de1f2909715c6031485390bd05e20ed41bc864b0d4a171c3ed877b0cf602b2038c16f001603340ca8d3f00ee1a1472a839f0a9a15bc86b81e11caa1534342815502363714038830d0a8a02142e384a90c95021612e81a50b3601940818117141e02c44e440718d0a055408d8d590f821514042842709f2117c01380f900e23c4422240859caa1a1483684d10a9a055408d85450b7212d418c825d010a0ed411e84b6810b0554801407782de002c06681951a7e021426a856f0fae1994076807714c6298453385a914b101de86982cf0f82166c07181a500ca0ed403b8097022d01de27688ad034a34dc3cb87950eca1dd47f08235086614d403b40ed89c60f3407a85a501da054a042c00b019a34fc2c0854d0ac2021408981e194c61f044e188cd0a8a166c2778a090f860a1449e4113801603340b783eb0c6d021606687c10016033469f81950b0215840fc82cf049a153404283d50a8a025c032823d0bd6186439d8930812f044c04b859a82270afc1dd89b0812f34c450f87830ae6399a042c00b019a34fc0ca816f0b0215840fc82cf049a189c3508e070a8a153404283b5043102163328677010a0abc2cd866502aa025c2fe81130c960b4c6a982751e51044e17982ed022614d40db41138306391410e40978c8619241568097002502162a6861b0c8619242eb82f3097a0214089819d02b63ad43ca878503c20afc86c8d311265078630c83ff0776078211ec0650d4a08f43ea42af8ed63d1c0a942ad830607d418c8170849b15343e088ab00ca151408b41f9819a002c0b785811a9e0f34353879883b3186c29b864282df002c06681951a7e0b1416f816f03b2434c0fc8e550ade3b9415989c2832b137c0ca41d9858a05bc2ef82df21a60e3c69f824d0b02138c23281f919c6348468f846d055a345c0c48199033633346448c1b03b203ac750878e855b367c31386a10f820baa0fcc1f911d2153c478424d9a7e15bc2a682ad0f82233412681a482df0b1416f90d31a7e05bc72a85810fae367c26f867705c21f0407182ae85c3189c35087c105d6038c17042eb876a245430e82e9025a04ec1ba90ae82df15340b787c1055f0bac10cc065034905be2ae856f0a9a1f043138d3f04a6019410c8ee5055e05bc170c5e700ca0c1c1a2416f89da0b8448a85111b96187486c879502de190a175c43f077226c216fc2c5059f1f0412e42c59c7e15bc162424d9d4200ec0af8a2c81c7038c126854f065905be2e3816e858b1c1c1f582f10cbd0afe49489230b52249215bc4c111c10ace5278a63056622844ce80b10f8225f2159ca630f82185c12985451d421a944a78a2d10a6037456442af8d061a0454f421985c2151425b84b50432292450b42ad8f82094e2a28914819b0d7c066825311ee002c156846f14690ab64f4909f055e254a129c0cd0016094c86e8149035610ec51a8a9b134a429c1dc818911de0ab456740cd8016094c159846f019903b6089820a819b0cc419184950c2e03b44de815f019a0eec157892c81db0c8c0908e5114760bc415780ed079a16940f280f514561ed42a9861b056b29dc52240ed9272185c4c38dad00c6292452280ed14550ace005825302920acc86e83310c2e12540d5843b0f6e23bc06689ef02b60ab2159c00b0356052421d833104a6048485383b503120f3447782ad1475094e129835e848f186c7db85d11c32175c123425380162b54237864083c705ac82e404189ee094c020414987861a8c0b583df04b617bc1d78417082a156c32e8665058a05240f142af8c3a0bdc70c83cf214e18ac1468333024a431c15d42ad85e20fa485e855b0b02079c15a8f1f050215fa028c0511445078606f8a0b03c2281a152d08703cd0a7e14f85448547241c4fb895f213e290214fcdcf025909a651a900904c328d44a987c511ed097e529893f131e018c53a40c58c32185c4a3400b8016434c062425d8b962832118cad3147e04844fa41f782d60be2062caf50016031412e8a87155e185c24a8adf14960f941188aeb03ee0a14184896684630f941189047065226ba0fbcaaf0c2e2b7c27688851112292c0cf8565135e14d433d830507723fcc352816102c61f6c0fb87be843715342ad8565146a269410d8ace84bb3ab4062425b82d613841e183df1a8a0eb476640c5818a2a1a12cc065146e2a42062c00b0a262a0a005c00b1d86031400580a5120a29e45698121147e0f0c1f083591149031600580c51c823b0c052825794d2295409088d71ca228e41ac8daa847b1e448298a4c84530ed43dc40c580163b0c0528229018a08f409088c51442394451c423d959a28cc05888f4818b0f0c1f08dc5114a1e4c1ac80c48453156434385631caa160455f87d908fe23fc3f1907c81c715442a980e2844f048444d421b87723a8210cc1df12da287c4cb41f98aa2154c558416f89da037c0b789b70f62) (q (ReplayFast.packedGroup 6 0xdc26f884f108e21c42a78a770b5221f4441804d009617442e14037821e222c087803721a60164027862d008e012402e87f500ae0564104883280af1fd4414862d10fe013400d80190ab221944368175088e073c0af869719ad00de02c804f0c5a006c00c887f00ae15642b0857510ca1fd40ba8447006d015e027810d10660fb410480570fe901660dd801f003a006400d877880af067c02c8057008e012402d805d066e005a086c04f021a04c40dd801b0032007400f877900b618b402e85e300b2015c0268047009206dc3fa818f034232cc63581b5066e33420d0c5b70341063e0c7862d0036006402480df10c63b0c409811902ea21ac0af8c96834331bc2578d2e8263063c0ea404f87ee013a086c3d5021a013e027834d026104361ea804f009a011c3a8884b10520f5402786350d420d34086828d0c5a21fc3fe80c310d9043e0e6810f03420134023860b2192069441641b7809a012c02381b6839b043c0e681a5107507366cf8fdf0c5a07340f081d50fe616a43f841e18ac21fba0e6cd9f039a0a4c0d041cd833e016402b80470092016c02e83370ae2004a087c10f1a7e07541fb83eb1a7e20c476181cd0fce2074058880c83ab016402e856103fa14fc2c041cd8fde0fdc2a28ec3104a1fec84f8810821f043c41d41bb8aba0ea20dbcc5b1a1212bc68541a58096011c84941a18096011c31582da806f01340238049006d066682286270c5a011c02d82f107d639920cacc2108aa06b40d08ccc825f2ad42478d9b04ea1a2c31790550a7a0a845cb807281ef26341bd89c480131a8431a83eb00120a34173812f01ee11a415d4141999606e4656413b9962068467341278c2e127207dc0fb1d09046e53d854f14e5044e2b6811282071f343ca877506ba0c944dc40f980ee154447340f3880e0f4a06ac11901a9039e1df8e90819b16f413d818b0571030e24b86190bf61f540e840ad8ba2381410b8fce80ef2a8455180cd128a01dc545874714a101de0568a1b050a1864551807711be030c344868513a62a7c6de8741207e2a72066caa30d4201dc14f83eb14a1030e5518d4f14a102b652883c315462a8451386651cb502ae27e87b5012f12e409a403987ba00e407381411ded01de8698aa280a3014469c82f1070a0e1c14e87b501da192c78c807680a30d7c03a80710a7a14ec2bc820b05ae171c23783230af21ed430d854508de014419882a30876154c13480650cb60332028c5790f6a186c307854508de07941da83cd0d4a1f543c8833105460144838807e80eb030c76180ad00ea2a1a040c08111b101d603a856f01863ab42a680ad0a8a025c03ec657142901d605688d90c5602ac2c084df05b2030c07980750c3a0ccc174828d030e3bdc16a8ec906d603e203ac0f3018602ac756862b0b02137c16c84e5015a01d40ad818301b2040c48a8be907f2023430d807c82070c2c0a9817b07020a7203ac62b05b2040c803819d1f62034c0508075052a0d941b5851f05aa24545f4811e820718ac16c803f002e03e405d85f90c3618ec0128021028e13e40938d2281e702ac05680f281f300fc00b813b16c62e740d08b7a81e70ed42c084df05b2025a055c0c31d5a15e42b680ad018603cc46c80ab0a8a18ac036806701f2040c0c18fb903ea0fe448a830b02e205ec0ec82388207005c803901d0882067207cc54500ce034c72280bb033a0084803901f0616046a055c5450c560604055853f062e0c540a881fb099e034c143819c81e715140cc818907a603cc46c40ab8c56019c0b78103030209c482080ab059603e20c0c48f0a721fe2081c62b00da040a079c30b0a8a18ac033811b029a40740b7853f03b2009c01082d9099628c405d807506ca03ca08dc11b002d05be0a68f510a7e2e1c2478538823718ac036803f0596040e32584cb0ca63f0482040f985921e22056c0c3015a411410880d18ada002a056c0c31d5a030c06880f912260f8c1848af5015202b40dd40f987c6422a068c0c301a2139427184f51a710346068807780ee1602076c2f10f6a0f8c12a82d281a3034406140e38c52133a068c57905e234e47e0864a818701c406180d101da235c2b685791b5601b472a80c51b3e233421888ab0a8a0b2c08b845901c60192076c07101a2030c07680a504ae29e2076c56d1caa01b41b385791d1a1f5c6cf80c50cca36ac1658017030606240a9825307f103461af80c380e2030c03683c315da0f742a540c3818601c42b68e3f1505030e03880c300da034206ec64b1f82106a061c0710af215b429985451c7e0a8c061832281a30bc457683dd0831031626584c28103020453d4061845e0182061c0c301a203741eb80c481bb09a42a88ace81a3288c51d85511bd6397c0e640c5860e287c08a8958818726f44eb89ef125a1544061407d896a245435287d50f2201f412f85e5115a1522055c6290841025e0428a6a81031544539403f8a12020401f4007888e001a042ca7b00ca295a03eca65131620bc50480dd127901de2b78071001601dc04b8ad501560f6c03e80850ad502ae2a680ab06fe422c0c083d504c102ae2b785450a9a23dc51a815f01a1025e6d78ad504362a6a03bc071001602ac00580710ade01dc2ab807d0a9a03142a28096819b0ad451140c58ade031203ec07d07860f6c30282990b761ecc0a382fd03b1) (ReplayFast.packedGroup 6 0x13b42cc859707721a943ed87750a020c14031c4ed0d261c12007c07b060a00342c280630bd601e40078a9b09da1c141dc86a50fb61cb4055400f80f21e440318289051617c42f5807b060a003404a885d10b20ee403f87dd0fb637f4396859f06560c9c216813d001e03bc0758548801f003c7c840958b0a13b421987050d26059a031c07b00c613b406380950faa01fa04ac06309da031c309849510b2217427984f100f60c1400685851a8e1b041dc81dd0d4a0e943ed81630e5a2b04195826d027a042c37087150d661b2c2d8834b0491018e03d83050b0a01e4031870480f301e403d407f8772391a03cc3b91aa1018e03d830500a600346a38079077218441d086a500c61f6c1a7872d158101e633b800d0b0a125430986c10b5e184c2c284950d82188403d8791060a00342e383b91c8e152417187dd0fb605840b18dfd0e5a3b6c2cf832b064e217456e842d027a042c2e086e10482085435940639536275c30881df11ce171c7838aad20f62abc06a8a9080a7003403d85950b0a027403f84ed00c621144208949144618541158305076e0a142e680531c5a2b84155826b014e01e404a81070da60cac0c887190e5e1cac0b08dfd1a8e1c142cf8f2b085e1adc365835701f1014e1db8305045613b438f872d00a602ae34a8326814f0a141db83050456185427686c70d721b4c38a80a7020a02ac155871f0e3a1d4c39680531a8e0c9c1d28f2b02c60d3c07c859f0d9a10bc35940f98b6a0922055c0790129029e14283b7060a08ac30a819105ca058c04a4079876e01e424c81a480c7165404e807f00f6018c04e8939001a165403f85c70b9204844b28f0712590276053809d078600342e3807b041202ac4a980f90206153412d88990aa2154c4ac894d156a17244b240f98c261a9409387dd0fb6056c3b2877508a102ae03d80a7013a0824031851300a22b7a053c07b1536252452b83c30412029c3318148814f0f0c73b8e9b0faa1e44473905315220ef41ff854d026203e204eca6b00f6018c4a140458aae044c7a2400d80f6003456f80c714d602fc4a9861d008a0ee451a85030155011605f8953079e187430986a50fba37f42ce82210b1100360068aaf00f602fc4a480451446295c30e859504120bdc09b809d1c3208840ad8a910b3a3ccc814404580f602fc4a486110b2a0ee40ef804514ae0f3c853400d80f61f4c3a987db1d361f4c3d4877f137204140e487a10f2240ac03c84ed1c721254006847701963e3436786d70dea1d7c26b902d014e059203dc5851332269424a861309da06ec03d81c90fa638e400680cb0f421ea423b87910efe40ac4dc813f00f203ac82886e10dce1bd43ad86d50126135c81684b102ca0a14360407b9332184c24a89a5086606dc25187630ea613b403d877d212906de4d2899900f61e5c815877d137204fc82886e3086613b4280847b100220140db85cf0d8506de4d28999086613b403d877d0c26032c76a87630ea6425203dc9a50c2610cc24a8dfd0eca3b6c2518ed504ce032c23c81c100f6075c78081b68383269421986130eca3b5424a84a3019637f476d81bb100220142c285f30962135c3b8876f1bca04fc3bb87750f221f6c80d86a5054e3e3209fc4ed086626e409f8500837729dc4d241b7841e075c11641a589da0a141828ff507490686295866f0ca106662b8856d00e1037e1f58dc501be188c22382130b05063e1f58d9e82eb13ac2c3867f07b1059e826850082470d8c1484119870208cc14840d5851a0ba41fd80b91b99031e0638a970cf2293c54c862b15360fac69f8d3b0e8e2a4c46e8a890c46111c2c182130011031e54c80c71a7e2a6a063c0c715361a141cf40c7818e2a2479a8a9a818f00245498a9b1d861a1424b88dd0aa213bc33d89d1018e28640af90611e91031e5138a4e80b70fec0fe84df0abe016c8088da302ce048a004cad315aa002406a8a63208a278c1e680c68013298c56a80d5145e063c4f18307018e00244a8867d15a6434c69f88f3158e36f41eb81190e7e1ccc1ad837902e9063e7618ad480130024569417587d6151a004cad521a6187400440d581aa1ee456a40d58786298a063ca2f15aa267c0ba80c712a23cac39f873315a634fc3138ac71a76035447940c7952a2b4c69f862705ee18748688481158e34ec70c84d50b8e1a0c4798ab30926155406390d715a105d61eb90d311e505ce1e38fd88227155c089412f809e194a089c45d025d006600c81128073006401c405180320142091c019024505b600c81d882b300641234143803218ca030c01900c103d600c80f480e300640384131803205b203ac01900e9000e00c8002824b0064242411f803214da087c0190285023600c808c821b006425e40c98032087a045c019088501ce00c81f0800b0064002405d803207ba02dc0190115016600c812480af0064154404f80320a72026c0190475012e00c820c809300641054047803235ba016c019005900de00c8072803f070464e401d835a314200dc49f023d00660268019003a20ca00cd0d3009200dc26f86a10036006400f849f02ea05cc025804707ee0b42024c037003a011c024804f0fce15f400b404f8ade00da00ec1990412006c00c801d008e01241f580c921a605d400987f4809b00dc2b78037009a012402788690af214a2027c85f1116)))) (q (q (ReplayFast.packedGroup 6 0x187417a812f1c32013c01b83970076039200ec1c300390166043813b199d00ee77b82cd08d5001e09085350cf613ac06e86a100b200ec2e5816f077605a400388a902be154475a903707aa0a7a003c5610ad23954074800702b9016605289f50ac215a472a89df000e27fa01dc0dd02ca052409085350cf6189c0ba83b5077605a4868809105ee00ec02c40dd82ca0524090867b0a0e2a0c1af85c502260ed41dd816905ee08242d280f501ba01c2089c4eb0a0e179c6a6854d0aa2153c1ea8323087608040d584df0c52019c0c0811282cb19ec27583b902f22a0c1af85c51a9a08241ea90970b7e04040b2812682f30ee409085350cf613ac0b78175014a27d42b485e70a9e277a0bac18f0a9a15742f3845302ea435c4f9416f8b9612942f386271a9a15341ea86ae82cb04840ad83050772141c0b28a8306be17142f3815f0a9a153c19182090876079c03884df02dd05966e2816520761f6c352416593e627fc2f3854d1b3d05260bc814900ea082421f41498292059431381a082cb05940c8812112e506464c281490c4e06440d0cd3b087d06464b4817912fe22740b286031ca225e20bcc19102f205220c8c1490d0e34fc21c84a482cb05240b281910ace262a0c8c14902ca05e634385591c7e35820b2c97d133a05e40b2896f12fa19f4208800882f3262c0a483ed0ac2367c4d14149930e25d409089a4808b052475e4041808a366c22e8557008105a6496892b1a7e247c3138d3b041201d2026c3fb0a5e09440268169016607b2007c00f135505de2f6806281ff1e044e740cd829a03fa01dc203019a00ea0b3c5fb0fa9059611388a082c73ef41b985e082c30824028414b8ae203420a4c8c5024223d20a0c085208a0662003c67f000d006671f8ec3003104fe1f1830880c314ec29e806080bf082402f40e1841201c2029c61705861a92021c0531f5a01c201dc48d01c200da00fc0430076007c6244137878e05dc09b413d827a30fc66681b1197904f609e8c4d034e318209ec1a3037a338a09bc30d0ca904966668c61036a32ba089c1130a8d039e1a0800f12bd018e03189eb13f634fc4fe406393e227f40318e3f1391018e4f285350cf627f42ae89dd000e27e486b89c8805f018c01781250b7604dc0738130826f01c4092c02f061a018c2dd83b10c96060c0a9833d15da04f2017c02f061a060c73d402f861a05540a98171026e052c1c58125005d04de1868153020e04dc09ecfd906cd04de0318131810a1602031c57d00c6045e7ec807082270e2c1c48036821f02143eb4063861a018c0a9817102ae09e4027406382a2018c027407385021aa2031c30d0216054403990210c560a4c16a80631cf5042e139826f02f101ce039810784fa0cba082c381070600da02ac8d9020e234c02a85c911aa233446484330209015608388d3119a232446b84330fa623643d48d3f0efe233c02a8e7e820b041472a410791a2043c46c86a1119218d41468489020e1f543c8810a820f391c0838510821f2364464810b0d7e1f7c7238107022d042e4648495119a406c3e6815b0a9a169c6d28348820f08a47234105919a15742ac88d11196233c2f2905b0f2a1dd402a850082072bd40078af881f729ec2a98a5e806700cc0e281c7037e30aa07cc6311b71026645a843d183e06b404c40ef8282345a075c33b02e20c2c1b340d7801e2aa2065c61d0581009e01080270d1e035a063c283049e022a042c1990ae215b4005856f0a9a031c06580d514be29ac0428a571c4213b430b8a770f2e1e545408ee5150a1d3c81f839d1d5a285206ac5710ada002c2ab81ab00e9032e0cc85710ada002c53d80c7884634fc03a40ab809608247be40a79e5a41cc325409d8d1e068204ac669021d024e0fe81e28123189c24040198ae2006201ec2b900790046026801080ff0c7c1a1407b8cde199432681da8003000426440798b460c62031c4df01b1014e0e580fa80771494019c033037a06e461940339886070c64b400f801a014c0078a35006629aa006c03b09da10cc006805300c63ce41e4828f0866184c24a84ed0b8e16143be87771bfa1d9471e87911db63b542fa902b044202440ad82b91cd20e44180866506261c1416385c10a39018e029803b0866184c0078a15079e018c3be8dfd0eca3b6c76a822101221e7c5254063807601ec2768053001e01e4815815b142a0f3c219850500fe1d8c3b287530fba018c76d407f8412114203cc4330f2e1e5435f8dfd0eea1f7c76d850500c70c94723403b801e014c5118a5700670824729400f801a01ec007859700661f541dc86a480670034007859900f608942cb803300a60a6c3c88079092a018c42e8095077201fc01d8dcb0fba05840b184f101250256031885d00f60034029800f00f2351c2cc82250b2e00cc182829b0b0a027404a870509e213cc2a08495060a0ee403f83a50fba0a2c049c7650d6e128c25386d30196024a04ac85d092a1e44327807f0a921f740b081630eca128c2538479019602547c6409d80c6217403d800d00a6003c03c84950f221664112859700660c1414d858509de1c1403f850f0a921f7420f816102c61d9435b84a3094e1b4c0658f8c80c701ec006800f00f213b42cc80630a021dd43ed807e812b1b4c3a586b7083e12b42d9844e80c701ec00683050b0a018a03cc5851536) (q (ReplayFast.packedGroup 6 0x1afc3ef80ee815317e430080a881df07440c8834081d7065c0cd82b101d5021e0cf83d3122a021c0ce40d78326297202ec11301a643040df4019803201248698a5700160174077830501ad03be005810300b9035e0fe800b00720174552831d01ea252407781150b7e035c54883d50e86056207ac00b00ba07f418483e50b7d03be1dc803912920404142811503a20f543ee87db039a40fc3968379155a3adc0bc8aa8803303bc00c80f4820716fc27d899881eb08240cf80508077082401d85ac81df018452b40118d1e0604128824b048600447b78371025903b61f18209024200e40e68743070a013c2c080ed03560702071c9151fb2038c1af40e5809201c40cc8de90329038e3e08914818b03040714087a00e0392005c3dd001500ee1c3803a80ef0bfc0b64061a1a61f04030818d00ee01841028209009239042b8810f0afa05f40c985a70cca195481289a7000e072448a80ee80ef018410480491c82040c2b8810f0afa05f40c985a70cca06a402f8655134e01dc48a800701dd019e0a0813b006d018603080670306169c03880671c823a340248087002e054416581ab0a7d019e72085a700e23a3472a8049010e019c00b82cb00da15e406240679c7e39042d380711d1a05743328e550092021c0c4806d00ce0d9c0a98007185e0b2c72280c10189007600e80f48237345c68881c51959045e06080fa812b309c0da8c768067046c52f401d812a007461981b11945007e019801e82130c8468d40f58212104a078c3c90d4603d410280f081eb03d41e4811681eb03d4066812102c9042608484e68027012477b817f002500fe01f81e7009103de6308321184d025600e81b3038e30b2022c17702d1001e1af87c1008a001c33a85df0732052404a85d8800f0d7c2ef840103ee03dc0a48625060a001a022c6250291002e022800a81d303a400540418082002a03dc07b001500ee01d800a805300a400540498092002a00dc01b001505860b0800a81230244005407980f2002a017c02f0015043e087800a81bf037c00540b5816a002a04cc0990015073e85a800a839b374c00540cb8196002a04bc0970015031e063800a814f029c00540cf819e002a02dc05b00150146028800a839734e4005416d82da002a0acc1590015050e0a1800a81db03b400540c5818a002a071c0e300150296052800a8393151400541c38b42002a0e0c653001506fe1aa800a837b16ec00541bb8a72002a08fc11f001505160a2800a837312ec00541b79b9a002a086c10d001506b626d800a8357132c00541a9a016002a0d2c8af00150686847800a83233d6c005418f8666002a0c2d0bd001503c6078800a830342e400541799b82002a096c12d0015013e027800a82eb4034005416f9ffe002a0b5cdd50015059678a800a82bf3864005415d8fae002a0a7c5d10015052e2eb800a82831754005413b8ba6002a09bc2f3001504d631f800a825f18f4005412b8c72002a090c62b0015044e314800a8207189c00540f58c3a002a068c61b00150336174800a8183137c00540b989ca002a058c2ed001502be271800a815b191400540a98c86002a02fc64b00150116178805e80730bc4005c045003201147208a7100161f04509400b8072002c022819f01623b12052c629030100760e2801c81330bc44c1407ba0ee00a2032c14f01e901860a0814a809b04ac03d400b801623d48698ade806b00d42a1403980720d1c1188af51d4e29e2022c00b15bd00e64fa80391d762bd201cc9f51d8629ea01ac04d0835002e01a800b0f8228fc0438045033e0ff4030400b810e002c022819f0f8200e45388a3907ce018609080a4807301140cf8039143e3b1201cc7c1010e0fac5094035950e00e4576803480732bd4022800b015226bc04a8a4b007239f476f896702b60ef41ff4039808a2bd44d7809514960f0c1048103001602a457584eb033e029434183031d623a6c4b3861f007100d61e6803506fe2a0a005c00b00c201941e6837f00690196030800b1c8201944d78e41008a02547258a4a812b057c0ef83b9060a17ac2f483a50e8a406a032ce4115e901867208a86801739045438209001608247208061150500d601a8542808b011454390d311ad0116022851303fe2a0c52581ff0aca26bc1dc83e504022bd40688aaf024e01940ad904703d202e404a4045808a1f044894045808a244a04acae9158900b62ad81fd07f600b2044c0950112319c0d78d24812b339462781c719cd024e7508065159d02260d98c62809b0bc401ac3eb07ba0302018c03107f100365678ae3001a2b9a018cc2f06420262016c30b006a04a4347852f009a09cc1c181eb0a6214ac05782dc805305ac35180310a260fd41a982230f36403c14b865d0cca19bc04480930326021403881e70b16408c2bc80cd029a00a4016853b021a12ec21440898cca19741fa862b05261a34056861b1b2a04d404a808905b503d613c833481d33df470c84df0096015623081308093015400c81608077012484b83cf0075039621b85150351037e01781371ce903762ab83390309024626e824480f3192c03c86488083137c02040879d86066471d407785023a1a017c3c7005d0176511805d1176021c03b867b140a288450e809101be285a048c7471409021e69f8a2080bb158451085ab140900ee104841b00ba) (ReplayFast.packedGroup 6 0xe400e4015800a00543478016803b05140984015863a360401c8085033e001c0028001002a06240378263028a02d41648dff07a500560038005063a005413b80cd061d006e0018007001a0c746c08039010a028c00d806f0312022400e801f038e32041908ce0803f00046778ce30d3a33b200ec1b1035e0424647401b8072021418e80cd00361a8c77780f3171606c45f4401b800a000c0cf80cd063a360401c8085001a001c00e81b1034604c409a812b00360e9c756808c803b00e409880cd00720c7400d811719b9006e06082771fde0fcc01580230035005e0cf8074801b000c0a6800d0a760432006c003029a067c01c8005063a3b4480e8021010a01946db801d019a0fbc8188086800f00e418e906480070c7400380170072000c05580548007001c00b827d0072067c18e80b9015e04d40018027012e03341e9800c8007005c00380af0096000c01c8001010a099434b808e802f001c0028001002e069404981b6802f000402f819f018202e40138ef7017600940118005157a0484003800900020c740c880ad07a6245411b80d10386005c2bb81170079005e0428058801b011c0458e88801300140008387070a013c02f4007800e067c0008009002e007c006805f004f030406c401f83960012006c001000e002400b8005063a021401f8191001a0fbc1e9400d81c60162004c00505960db2003c007007200340428008801b15f40038039033e001400081bb004e00a403680c50af605f40c6801f001a0b1c04e8199067e0e9c19080948053001c01c8084804f000418e8191040a081c13b8037007201dc6da40078002001c00bc57d00bd001e003800980da005c0c18030800f02140eb8005800a0c740048007071e0004042805f019e06ec054802703fa064c0be818d009200a41d780ff1a36344403f80fb122a044c09c402983fa01240be8207040a02140bb82cb01ae02c4062800d063601340994027863a00241c78007010a0004002805f019e009c01481d503560592014c0290092039409e819501fa0b2c1d94027863a001403885330002017c0048085000e0e3c0c48183004e03c40148049008600c407182cb0235009e0c3818902b60064004831d000a001c1c78001016a245405281d11832344c276902b094224ba002c57d0009003607d81248013000401c805f041200162bc807080030014104800d00020e1c0ab8070800300341408379000a082401c80010b8e0c741c9804f1c96006401381bf0202014435283e50faa105c3c88189208e00bc0048581034215346e581530cf614d40294027850201841c9400d800a06140b08005863a00140e28165060a00340138e470031009e0a7817f0fb61d3c0e884ed014900360e280cb0b8e00646a480a4800b07440008159036a03c407a83bd0c3241dc0248a490149000600c800503a20304002800d026207f402480010aa23a841dc802702c900362bd8005091e000400681d1004f0004283800501e203d41de8ea100f60202006c50701820c7429f806502a2157c0e480c1122a0f4c02e80a5033a07440ad8126800b000406081130b8e00e40ba815f0c1e03440068e4b063a06fc7258005068203bc14280eb0412141c750854d03ba01d42c083d5005e05aa002c209063a001405e80e6801b00e40af80d10412030408981750002171c18e80e11f3a073401a83d5076a0f0c0068169017e018a006c6830606009c075800d01dd009e1818683000a0af4081800d89de3532002c0bf0301000600c86170002030408985c7063a06d401c80e102ea08240af85331f3a034401a83b50d4a00343ee867d0009003630b86a500a61f741bd80059bfa0112000c0c1063a000401c812f001a0014098848f0a7a050a002c039025e03a42ab827f0182044c1028207011600140b681f30122009c4ae81931be235c416482cb02de08fc064400d800200e40ae4001801a03040af81bd03720fc472583130182000406b81308003034418980c1022600042ba80c70992051c088806480031a8c060811301aa01d40a38000801b065c060815f0372016c068831d001a034406081130aae010406e814700ba21242648111062e015c14380b68223120c34780d10bf204440b141978182044c0d440b3852a02cc0db41718336065c0b8402d805a01220ebc209039504fe007815480c3082409f400980c200220eac061139d00ce0308032822f018408b400d80c2003207dc06101f50586030816080fb018403e400f80c2003a07fc06101fd07460308a7a81cf018407341c580c23722028c06100a1020603080808203018408041bf80c236b20dac06106bd06ae03088f88343018472b419980c20b620c0c061127105fe0308a8482ef0184201416580c228520aec06114e505660308a5e82ab01844d4415380c22b8a0a0c061133504ee03089ac825b01844c3411580c2264a087c0611239040e030895e81eb01844a140ef80c22912075c06115dd032e0308a80814b0184535409386c6073a036c1930312005a00ec049003a3ee4037406580da030403a8575014a022a004c009148e024a017c1570af63f042998579019e017c01c827d0a7e11847df80610ada0554017801914d629ec05281a1142a03ac077806500661f3473886bf06821f7c0e8406587a2067403280ca81df017c01c8a6b14f628540ad83952056))) (q (ReplayFast.packedGroup 4 0xed40da817b0616017c08f806700e608e47b4811d026100560018009076a05ec09082d50496048c02780788023034c0da8fe3014206f40358069024203e40e0400d820a147a004c003036a05cc0e880090a0e06d400c8ea10102016c019400982ca05740e880190c2e000c35287d50f2206d405290710059001e02781c8800b05cc06f4003822a00060018049063a001c042800507f607f403d8001019a0f4c48a81370b160284152815b0032029409381d08003000c0248007000a0fec059807b063a071400086bf00321f7c72340018006012400381d100f600141fd80011e0e016c18e816502b205fc48180c302ba03d42ad81290021001e002803900120262001c001000e017c001831d1b02001c0028001018215e42b7812101da3ab40c880ad07a6245405280d101f6029c1c640078006003400380010af615f40c98039063a02d4071809e801b000c003831d001a360400d8015059600040668039010a005c09e801d18b21a7462a401d802e00e4042813d00020074639869d18e100760d38c4b0d3a311a00bc189002e062401c8005063a31747568914802f000400b8c290d3a309200bc0010642319434e8c68802b0c746c08039010a001c00a801700de062404480f70366308c1908c5e802f00e4042819f002e1a8c0e98262802f) (q (ReplayFast.packedGroup 3 0x1c000800f02f204ec24b812d037e043c726861902cd00260058002800f00140038003079a105c1f48160800f082400140058072000e0018009000e001403e4007800e00241da818e800f00241da8003036a05ec0068119000d00360018009076a06d40bd830b001a40c406d81070046112402782ff02da08e40b8400d800600241da81b502f60c2c008809b001a07f4009805f0262047c03380730359004e0018009076a004404180d3036a05ec185804f0216073a006c0030022020c04d80210046034c00483b5036a05ec1858015002e0304057804f001a0414085818b002635d41b740178022026c01180030012) (ReplayFast.packedGroup 1 0x4003800500060502002c005000e00040af80d1027d000e003800100120524003800102aa00040018007000a003c005803b015e052c02f400b800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22879 : (runProg 6 (evenMask 217) (s22879,get4 s22879 0) p22879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h60 h62 h64 h78 h87 h110 h112 h124
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u106 := (R u112 (R u110 (R u78 Z2387 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u60 Z3265 60) 62) 64)
  have u56 := (R u64 (R u62 (R u60 Z3275 60) 62) 64)
  have u32 := (R u64 (R u62 (R u60 Z3277 60) 62) 64)
  have good : Claims4 f s22879 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4309 u63 63),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u112 Z794 112),(R Z5502 u63 63),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u87 Z1599 87),Z6634,(R u87 Z1599 87),(R u87 Z1599 87)⟩,(R u117 Z2743 117)⟩,⟨⟨(R u65 Z206 65),(R Z4706 u63 63),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1016 68),(R (R Z5642 u32 32) u63 63),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1853 68),Z7073,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z3014 57)⟩,⟨⟨Z436,(R Z5030 u109 109),Z436,Z436⟩,⟨Z1235,Z5962,Z1235,Z1235⟩,⟨(R (R Z2157 u46 46) u58 58),Z7544,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3472⟩,⟨⟨(R u78 Z684 78),(R Z5332 u109 109),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1422,Z6298,Z1422,Z1422⟩,(R (R u112 Z2505 112) u128 128),Z3716⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4382 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R (R Z5528 u56 56) u102 102),Z864,Z864⟩,⟨(R u65 Z1689 65),Z6886,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2806⟩,⟨⟨(R Z277 u102 102),(R Z4942 u106 106),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1087,(R (R Z5676 u56 56) u102 102),Z1087,Z1087⟩,⟨Z1937,Z7192,Z1937,Z1937⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z526,(R Z5090 u102 102),Z526,Z526⟩,⟨Z1300,Z6034,Z1300,Z1300⟩,⟨Z2230,Z7724,Z2230,Z2230⟩,Z3531⟩,⟨⟨Z706,(R Z5376 u106 106),Z706,Z706⟩,⟨(R Z1469 u61 61),Z6350,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2598,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4509 u63 63) u102 102),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z917,(R (R Z5565 u63 63) u109 109),Z917,Z917⟩,⟨Z1765,Z6922,Z1765,Z1765⟩,Z2904⟩,⟨⟨(R u4 Z339 4),(R Z4971 u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1127,(R Z5742 u63 63),Z1127,Z1127⟩,⟨Z2016,Z7298,Z2016,Z2016⟩,Z3341⟩,⟨⟨(R u4 Z563 4),(R Z5121 u32 32),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1338,Z6122,Z1338,Z1338⟩,Z2308,Z3594⟩,⟨⟨Z722,(R Z5432 u32 32),Z722,Z722⟩,⟨Z1528,Z6454,Z1528,Z1528⟩,Z2661,Z3839⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4600,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z980 4),(R (R Z5608 u32 32) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1814,Z6989,Z1814,Z1814⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z378 68),(R (R Z4994 u102 102) u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R (R Z1206 u23 23) u32 32) u56 56),(R (R Z5792 u56 56) u109 109),(R (R (R Z1206 u23 23) u32 32) u56 56),(R (R (R Z1206 u23 23) u32 32) u56 56)⟩,⟨(R u112 Z2065 112),Z7435,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3412⟩,⟨⟨Z618,Z5178,Z618,Z618⟩,⟨Z1368,Z6222,Z1368,Z1368⟩,(R u112 Z2437 112),Z3671⟩,⟨⟨Z751,(R Z5463 u63 63),Z751,Z751⟩,⟨Z1583,Z6542,Z1583,Z1583⟩,(R Z2716 u124 124),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4314,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u112 (R u78 Z800 78) 112),(R (R Z5511 u32 32) u106 106),(R u112 (R u78 Z800 78) 112),(R u112 (R u78 Z800 78) 112)⟩,⟨Z1635,Z6662,Z1635,Z1635⟩,(R u117 Z2748 117)⟩,⟨⟨(R u65 Z214 65),(R (R Z4719 u56 56) u63 63),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u53 Z1041 53),(R (R Z5653 u102 102) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1860 68),Z7125,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z3038 121)⟩,⟨⟨(R Z461 u14 14),Z5042,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u57 Z1250 57),Z5978,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2194,Z7598,Z2194,Z2194⟩,Z3483⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z5340 u32 32) u102 102),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1431,Z6310,Z1431,Z1431⟩,(R u57 (R u53 Z2524 53) 57),Z3722⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4408 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z877,(R Z5538 u56 56),Z877,Z877⟩,⟨Z1706,Z6899,Z1706,Z1706⟩,(R u117 Z2835 117)⟩,⟨⟨Z303,(R Z4953 u32 32),Z303,Z303⟩,⟨Z1098,(R (R Z5697 u63 63) u102 102),Z1098,Z1098⟩,⟨(R Z1950 u46 46),Z7199,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R Z3258 u128 128)⟩,⟨⟨Z538,Z5097,Z538,Z538⟩,⟨(R Z1311 u58 58),Z6050,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2237,Z7760,Z2237,Z2237⟩,Z3550⟩,⟨⟨Z710,(R (R Z5396 u63 63) u109 109),Z710,Z710⟩,⟨Z1478,Z6370,Z1478,Z1478⟩,Z2609,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4538 u56 56),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z942 u23 23),(R Z5580 u63 63),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1787,Z6929,Z1787,Z1787⟩,(R Z2909 u128 128)⟩,⟨⟨(R u4 Z346 4),(R (R Z4979 u32 32) u102 102),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u87 Z1161 87),(R Z5755 u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2024,Z7317,Z2024,Z2024⟩,Z3355⟩,⟨⟨(R u68 Z577 68),(R (R Z5137 u63 63) u102 102),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1344,Z6146,Z1344,Z1344⟩,(R (R Z2320 u46 46) u61 61),Z3613⟩,⟨⟨Z731,(R Z5437 u32 32),Z731,Z731⟩,⟨(R u78 Z1534 78),Z6474,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u60 Z2668 60),Z3858⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4620 u63 63),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z987 4),(R (R (R Z5613 u32 32) u56 56) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1818,Z6999,Z1818,Z1818⟩,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z389 1),(R Z5002 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u87 Z1212 87),(R Z5810 u63 63),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2083,Z7456,Z2083,Z2083⟩,Z3418⟩,⟨⟨(R u78 Z627 78),Z5313,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1375,Z6236,Z1375,Z1375⟩,Z2447,Z3683⟩,⟨⟨Z755,(R (R Z5472 u63 63) u106 106),Z755,Z755⟩,⟨(R u87 Z1587 87),Z6560,(R u87 Z1587 87),(R u87 Z1587 87)⟩,(R u53 Z2724 53),(R Z4076 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4336,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z819 1),(R Z5516 u32 32),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1649,Z6682,Z1649,Z1649⟩,(R u62 (R u53 Z2758 53) 62)⟩,⟨⟨Z228,(R Z4908 u32 32),Z228,Z228⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5662 u63 63) u102 102),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1865,Z7173,Z1865,Z1865⟩,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨(R u78 Z472 78),(R Z5050 u63 63),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1271 121),Z5994,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,Z7688,Z2207,Z2207⟩,Z3493⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z5346 u32 32),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R Z1443 u124 124),Z6318,(R Z1443 u124 124),(R Z1443 u124 124)⟩,(R u121 (R u117 Z2550 117) 121),Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4440 u32 32) u109 109),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z899,(R Z5546 u106 106),Z899,Z899⟩,⟨Z1726,Z6907,Z1726,Z1726⟩,(R u117 (R u87 Z2845 87) 117)⟩,⟨⟨(R u87 Z317 87),(R Z4958 u109 109),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1114,(R Z5708 u106 106),Z1114,Z1114⟩,⟨Z1985,Z7254,Z1985,Z1985⟩,Z3263⟩,⟨⟨Z544,(R Z5103 u102 102),Z544,Z544⟩,⟨Z1326,Z6070,Z1326,Z1326⟩,⟨Z2241,Z7846,Z2241,Z2241⟩,Z3574⟩,⟨⟨Z714,(R Z5418 u32 32),Z714,Z714⟩,⟨Z1498,Z6394,Z1498,Z1498⟩,Z2620,Z3791⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4554 u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z954 87),(R (R Z5589 u32 32) u102 102),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1796,Z6937,Z1796,Z1796⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z4983 u32 32) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u87 Z1176 87),(R (R Z5763 u106 106) u109 109),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2028,Z7363,Z2028,Z2028⟩,Z3373⟩,⟨⟨(R u68 Z587 68),(R (R Z5149 u106 106) u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1349,Z6174,Z1349,Z1349⟩,Z2414,Z3635⟩,⟨⟨Z739,(R (R Z5444 u102 102) u106 106),Z739,Z739⟩,⟨(R u78 Z1543 78),Z6498,(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2693,Z3866⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4648 u63 63) u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1002 68),(R (R Z5621 u32 32) u56 56),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),Z7028,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u1 Z398 1),(R Z5012 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u87 Z1217 87),(R (R Z5828 u56 56) u109 109),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R u57 Z2100 57),Z7501,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3428⟩,⟨⟨Z637,(R Z5319 u109 109),Z637,Z637⟩,⟨Z1390,Z6254,Z1390,Z1390⟩,(R u112 (R u110 Z2484 110) 112),Z3691⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5482 u109 109),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1591,Z6582,Z1591,Z1591⟩,(R u53 Z2735 53),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4355 u56 56),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R (R Z5522 u102 102) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1657 u128 128),Z6829,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u62 (R u53 Z2762 53) 62)⟩,⟨⟨(R Z254 u14 14),(R Z4920 u63 63),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u117 Z1069 117),(R (R (R Z5668 u56 56) u102 102) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1891 53),Z7181,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨Z512,Z5082,Z512,Z512⟩,⟨(R u121 Z1279 121),Z6010,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2215,Z7695,Z2215,Z2215⟩,Z3501⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z5362 u63 63) u102 102),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1447,Z6330,Z1447,Z1447⟩,Z2576,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4467 u32 32) u63 63),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z913,(R Z5555 u56 56),Z913,Z913⟩,⟨(R (R Z1760 u102 102) u106 106),Z6914,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,Z2895⟩,⟨⟨(R u87 Z327 87),(R Z4966 u32 32),(R u87 Z327 87),(R u87 Z327 87)⟩,⟨Z1123,Z5720,Z1123,Z1123⟩,⟨Z2007,Z7284,Z2007,Z2007⟩,Z3323⟩,⟨⟨(R u4 Z555 4),(R Z5114 u63 63),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1331,Z6090,Z1331,Z1331⟩,(R Z2264 u48 48),Z3586⟩,⟨⟨Z718,Z5426,Z718,Z718⟩,⟨(R u62 Z1507 62),Z6418,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2634,Z3830⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4585 u63 63) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z970,(R (R Z5598 u32 32) u106 106),Z970,Z970⟩,⟨Z1803,Z6944,Z1803,Z1803⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z367 68),(R (R Z4990 u32 32) u63 63),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u87 Z1180 87),(R (R Z5778 u63 63) u106 106),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R (R Z2056 u48 48) u56 56),Z7400,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,Z3382⟩,⟨⟨Z595,(R Z5164 u63 63),Z595,Z595⟩,⟨Z1363,Z6202,Z1363,Z1363⟩,(R u112 Z2433 112),Z3645⟩,⟨⟨Z746,Z5455,Z746,Z746⟩,⟨(R (R (R Z1577 u23 23) u32 32) u63 63),Z6521,(R (R (R Z1577 u23 23) u32 32) u63 63),(R (R (R Z1577 u23 23) u32 32) u63 63)⟩,Z2705,Z3875⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4680 u56 56),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z5628 u32 32) u56 56) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),Z7065,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u65 Z422 65),(R Z5021 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,(R (R Z5859 u56 56) u63 63),Z1224,Z1224⟩,⟨(R (R Z2131 u106 106) u109 109),Z7517,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,Z3467⟩,⟨⟨(R u78 Z680 78),(R Z5328 u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1394,Z6270,Z1394,Z1394⟩,(R u112 (R u110 Z2491 110) 112),Z3708⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5494,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1595,Z6606,Z1595,Z1595⟩,(R u117 Z2739 117),(R Z4120 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4310 u63 63),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u78 Z796 78),(R (R Z5505 u56 56) u63 63),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1602,Z6642,Z1602,Z1602⟩,(R u117 Z2744 117)⟩,⟨⟨(R u65 Z207 65),(R Z4708 u63 63),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1023,(R (R Z5643 u32 32) u56 56),Z1023,Z1023⟩,⟨(R u68 Z1854 68),Z7079,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z3015 57)⟩,⟨⟨Z440,(R Z5031 u109 109),Z440,Z440⟩,⟨(R u57 Z1239 57),Z5966,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7567,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3473⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z5335,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1423,Z6302,Z1423,Z1423⟩,Z2507,Z3718⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4386,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z869,(R (R Z5531 u63 63) u102 102),Z869,Z869⟩,⟨(R u65 Z1692 65),Z6892,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2818 53)⟩,⟨⟨Z281,(R Z4944 u109 109),Z281,Z281⟩,⟨Z1088,(R (R Z5679 u63 63) u102 102),Z1088,Z1088⟩,⟨(R Z1945 u46 46),Z7193,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z531,Z5091,Z531,Z531⟩,⟨Z1302,Z6038,Z1302,Z1302⟩,⟨Z2233,Z7730,Z2233,Z2233⟩,Z3546⟩,⟨⟨Z707,(R (R Z5378 u56 56) u106 106),Z707,Z707⟩,⟨(R Z1471 u61 61),Z6354,(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2599,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4510 u63 63) u102 102),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z938 u23 23),Z5572,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1770,Z6923,Z1770,Z1770⟩,(R Z2906 u128 128)⟩,⟨⟨(R u4 Z340 4),Z4974,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1128,(R Z5746 u63 63),Z1128,Z1128⟩,⟨Z2018,Z7300,Z2018,Z2018⟩,Z3351⟩,⟨⟨(R u4 Z564 4),(R (R Z5126 u32 32) u63 63),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1339,Z6126,Z1339,Z1339⟩,(R (R Z2316 u46 46) u61 61),Z3595⟩,⟨⟨Z723,(R (R Z5433 u32 32) u106 106),Z723,Z723⟩,⟨(R u78 Z1529 78),Z6462,(R u78 Z1529 78),(R u78 Z1529 78)⟩,Z2662,Z3840⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4604,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z982 4),(R (R (R Z5609 u32 32) u106 106) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,Z6992,Z1815,Z1815⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z379 68),(R Z4996 u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R (R Z1207 u23 23) u32 32) u56 56),(R (R Z5795 u63 63) u109 109),(R (R (R Z1207 u23 23) u32 32) u56 56),(R (R (R Z1207 u23 23) u32 32) u56 56)⟩,⟨(R u112 Z2073 112),Z7441,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3413⟩,⟨⟨Z619,(R Z5182 u63 63),Z619,Z619⟩,⟨Z1372,Z6224,Z1372,Z1372⟩,Z2444,Z3674⟩,⟨⟨Z752,(R (R Z5465 u106 106) u109 109),Z752,Z752⟩,⟨(R u87 Z1584 87),Z6546,(R u87 Z1584 87),(R u87 Z1584 87)⟩,(R Z2717 u124 124),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4318 u32 32),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u112 Z803 112),(R Z5512 u32 32),(R u112 Z803 112),(R u112 Z803 112)⟩,⟨Z1637,Z6666,Z1637,Z1637⟩,(R u117 Z2751 117)⟩,⟨⟨(R u65 Z218 65),(R (R Z4720 u56 56) u63 63),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u53 Z1043 53),(R Z5654 u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1862 68),Z7128,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z462 u14 14),(R Z5043 u56 56),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1265 121),Z5982,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2196,Z7599,Z2196,Z2196⟩,Z3488⟩,⟨⟨(R u78 Z689 78),(R (R Z5342 u32 32) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1432,Z6312,Z1432,Z1432⟩,(R u57 (R u53 Z2525 53) 57),Z3724⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4418 u63 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,(R Z5541 u63 63),Z882,Z882⟩,⟨Z1712,Z6901,Z1712,Z1712⟩,(R u117 (R u87 Z2836 87) 117)⟩,⟨⟨(R Z306 u23 23),(R Z4954 u102 102),(R Z306 u23 23),(R Z306 u23 23)⟩,⟨Z1101,(R (R Z5698 u56 56) u102 102),Z1101,Z1101⟩,⟨Z1977,Z7200,Z1977,Z1977⟩,(R Z3259 u128 128)⟩,⟨⟨Z540,(R Z5098 u56 56),Z540,Z540⟩,⟨(R Z1313 u58 58),Z6054,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2238,Z7761,Z2238,Z2238⟩,Z3563⟩,⟨⟨Z711,(R Z5407 u63 63),Z711,Z711⟩,⟨Z1495,Z6374,Z1495,Z1495⟩,Z2610,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4540 u56 56),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z948 87),(R (R Z5583 u56 56) u63 63),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1788,Z6930,Z1788,Z1788⟩,(R Z2910 u128 128)⟩,⟨⟨(R u4 Z347 4),(R Z4980 u32 32),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u87 Z1163 87),(R Z5756 u106 106),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2025,Z7343,Z2025,Z2025⟩,Z3357⟩,⟨⟨(R u68 Z580 68),Z5142,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1346,Z6150,Z1346,Z1346⟩,(R Z2321 u61 61),Z3620⟩,⟨⟨Z732,(R Z5438 u32 32),Z732,Z732⟩,⟨Z1537,Z6482,Z1537,Z1537⟩,Z2669,Z3859⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4632 u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z989 4),(R (R (R Z5616 u32 32) u63 63) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),Z7002,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z392 1),Z5007,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u87 Z1213 87),(R (R Z5813 u56 56) u63 63),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨(R u57 Z2086 57),Z7458,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3422⟩,⟨⟨(R u78 Z628 78),(R Z5314 u32 32),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1384,Z6242,Z1384,Z1384⟩,(R Z2453 u109 109),Z3684⟩,⟨⟨Z756,Z5475,Z756,Z756⟩,⟨(R u87 Z1588 87),Z6562,(R u87 Z1588 87),(R u87 Z1588 87)⟩,(R u53 Z2725 53),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z825 1),(R (R Z5517 u32 32) u56 56),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1653,Z6702,Z1653,Z1653⟩,(R u53 Z2759 53)⟩,⟨⟨(R Z249 u14 14),(R Z4913 u109 109),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5663 u102 102) u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u53 Z1874 53),Z7177,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u78 Z478 78),(R (R Z5053 u56 56) u63 63),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1274 121),Z5998,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2210,Z7691,Z2210,Z2210⟩,Z3495⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z5351 u32 32) u63 63),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R Z1444 u124 124),Z6322,(R Z1444 u124 124),(R Z1444 u124 124)⟩,(R u121 (R u117 Z2551 117) 121),Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4456 u32 32) u56 56),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z901,(R (R Z5547 u56 56) u106 106),Z901,Z901⟩,⟨Z1729,Z6908,Z1729,Z1729⟩,(R u117 Z2846 117)⟩,⟨⟨(R u87 Z321 87),Z4960,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨Z1115,(R (R Z5709 u106 106) u109 109),Z1115,Z1115⟩,⟨Z1995,Z7258,Z1995,Z1995⟩,Z3317⟩,⟨⟨Z545,Z5106,Z545,Z545⟩,⟨Z1327,Z6074,Z1327,Z1327⟩,Z2242,Z3575⟩,⟨⟨Z715,(R Z5419 u102 102),Z715,Z715⟩,⟨Z1499,Z6402,Z1499,Z1499⟩,Z2621,Z3801⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4555 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z956 87),(R (R (R Z5590 u32 32) u102 102) u109 109),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1797,Z6939,Z1797,Z1797⟩,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R u68 Z361 68),(R Z4985 u32 32),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u87 Z1177 87),(R (R (R Z5764 u56 56) u106 106) u109 109),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2029,Z7365,Z2029,Z2029⟩,Z3375⟩,⟨⟨(R u68 Z589 68),(R (R Z5156 u63 63) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1355,Z6182,Z1355,Z1355⟩,Z2416,Z3641⟩,⟨⟨Z742,(R Z5445 u102 102),Z742,Z742⟩,⟨(R Z1548 u126 126),Z6502,(R Z1548 u126 126),(R Z1548 u126 126)⟩,Z2698,Z3868⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4674,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1004 68),(R (R Z5624 u32 32) u63 63),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),Z7034,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u1 Z405 1),(R (R Z5013 u106 106) u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u87 Z1218 87),(R (R Z5831 u63 63) u109 109),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u57 Z2102 57),Z7509,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3430⟩,⟨⟨Z639,(R Z5323 u56 56),Z639,Z639⟩,⟨Z1391,Z6258,Z1391,Z1391⟩,(R u112 Z2485 112),Z3692⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z5483 u109 109),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1592,Z6592,Z1592,Z1592⟩,(R (R u53 Z2736 53) u61 61),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4366 u63 63),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R Z5523 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1658 u128 128),Z6836,(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u117 Z2780 117)⟩,⟨⟨(R u78 Z256 78),Z4937,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1076,(R (R (R Z5671 u63 63) u102 102) u106 106),Z1076,Z1076⟩,⟨(R u117 Z1909 117),Z7183,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨Z514,Z5083,Z514,Z514⟩,⟨(R u121 Z1280 121),Z6018,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,Z7702,Z2217,Z2217⟩,Z3505⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z5372 u63 63),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1450,Z6337,Z1450,Z1450⟩,(R Z2581 u58 58),Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4468 u32 32) u63 63),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z914,(R Z5558 u63 63),Z914,Z914⟩,⟨(R Z1762 u106 106),Z6915,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2897⟩,⟨⟨Z329,(R Z4967 u102 102),Z329,Z329⟩,⟨Z1124,(R Z5724 u63 63),Z1124,Z1124⟩,⟨Z2008,Z7290,Z2008,Z2008⟩,Z3325⟩,⟨⟨(R u4 Z557 4),(R (R Z5115 u32 32) u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1335,Z6094,Z1335,Z1335⟩,(R u112 Z2273 112),Z3589⟩,⟨⟨Z719,(R Z5427 u56 56),Z719,Z719⟩,⟨(R u62 Z1509 62),Z6422,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2635,Z3833⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4586 u63 63) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z973 4),(R Z5602 u32 32),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1805,Z6962,Z1805,Z1805⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z372 68),(R Z4991 u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u87 Z1181 87),(R (R Z5779 u56 56) u106 106),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u112 Z2061 112),Z7401,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3384⟩,⟨⟨Z599,(R Z5166 u109 109),Z599,Z599⟩,⟨Z1364,Z6206,Z1364,Z1364⟩,(R u112 Z2434 112),Z3647⟩,⟨⟨Z748,(R Z5456 u109 109),Z748,Z748⟩,⟨Z1580,Z6526,Z1580,Z1580⟩,(R Z2713 u124 124),Z3876⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4690 u63 63),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z5631 u32 32) u63 63) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),Z7068,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u65 Z424 65),Z5023,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1226,(R (R Z5865 u56 56) u63 63),Z1226,Z1226⟩,⟨Z2140,Z7520,Z2140,Z2140⟩,Z3469⟩,⟨⟨(R u78 Z681 78),Z5329,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u60 Z1398 60),Z6284,(R u60 Z1398 60),(R u60 Z1398 60)⟩,(R u112 (R u110 Z2493 110) 112),Z3710⟩,⟨⟨(R u78 Z787 78),(R Z5495 u56 56),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u87 Z1596 87),Z6610,(R u87 Z1596 87),(R u87 Z1596 87)⟩,(R u117 Z2740 117),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4311 u63 63),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u112 (R u78 Z797 78) 112),(R (R Z5509 u32 32) u102 102),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1633,Z6646,Z1633,Z1633⟩,(R u117 Z2745 117)⟩,⟨⟨(R u65 Z208 65),(R (R Z4717 u56 56) u63 63),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u53 Z1032 53),(R (R Z5646 u32 32) u63 63),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1857 68),Z7086,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z3036 121)⟩,⟨⟨Z450,(R (R Z5032 u56 56) u109 109),Z450,Z450⟩,⟨(R u57 Z1242 57),Z5970,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7576,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3477⟩,⟨⟨(R u78 Z686 78),(R Z5336 u56 56),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1425,Z6306,Z1425,Z1425⟩,(R u57 (R u53 Z2512 53) 57),Z3719⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4388,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z873,Z5533,Z873,Z873⟩,⟨(R u65 Z1698 65),Z6896,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2833 117)⟩,⟨⟨Z290,(R Z4948 u56 56),Z290,Z290⟩,⟨Z1090,(R (R (R Z5686 u63 63) u102 102) u109 109),Z1090,Z1090⟩,⟨(R Z1948 u46 46),Z7195,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩,⟨⟨Z532,Z5093,Z532,Z532⟩,⟨Z1305,Z6042,Z1305,Z1305⟩,⟨Z2235,Z7738,Z2235,Z2235⟩,Z3547⟩,⟨⟨Z708,(R (R Z5381 u63 63) u106 106),Z708,Z708⟩,⟨(R Z1472 u61 61),Z6358,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2607,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4511 u63 63) u102 102),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z940 u23 23),(R Z5576 u63 63),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1773,Z6925,Z1773,Z1773⟩,(R Z2907 u128 128)⟩,⟨⟨(R u4 Z341 4),(R Z4975 u56 56),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u87 Z1158 87),(R (R Z5749 u56 56) u63 63),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2021,Z7302,Z2021,Z2021⟩,Z3352⟩,⟨⟨(R u4 Z566 4),(R Z5129 u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1340,Z6130,Z1340,Z1340⟩,(R (R Z2318 u46 46) u61 61),Z3596⟩,⟨⟨Z724,(R Z5434 u32 32),Z724,Z724⟩,⟨Z1531,Z6466,Z1531,Z1531⟩,Z2665,Z3841⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4608 u56 56),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z984 4),(R (R Z5611 u32 32) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1816,Z6996,Z1816,Z1816⟩,(R u121 Z2938 121)⟩,⟨⟨Z384,(R (R Z4998 u56 56) u102 102),Z384,Z384⟩,⟨(R (R Z1208 u32 32) u56 56),Z5802,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u112 Z2076 112),Z7444,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3415⟩,⟨⟨(R Z620 u14 14),(R Z5186 u63 63),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1373,Z6226,Z1373,Z1373⟩,Z2445,Z3675⟩,⟨⟨Z753,(R Z5467 u106 106),Z753,Z753⟩,⟨Z1585,Z6550,Z1585,Z1585⟩,(R Z2718 u124 124),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4320 u32 32),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R Z5513 u32 32) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1643,Z6677,Z1643,Z1643⟩,(R u117 Z2752 117)⟩,⟨⟨(R u65 Z219 65),Z4905,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5658 u102 102),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u68 Z1863 68),Z7134,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z3040 121)⟩,⟨⟨Z464,(R Z5046 u63 63),Z464,Z464⟩,⟨(R u121 Z1268 121),Z5986,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z7641,Z2198,Z2198⟩,Z3489⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z5343 u32 32),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1441,Z6314,Z1441,Z1441⟩,(R u121 (R u117 Z2538 117) 121),Z3725⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4428 u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z885,(R Z5542 u106 106),Z885,Z885⟩,⟨Z1718,Z6902,Z1718,Z1718⟩,(R u117 Z2843 117)⟩,⟨⟨(R u87 Z310 87),Z4955,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨Z1103,(R (R Z5701 u63 63) u102 102),Z1103,Z1103⟩,⟨Z1982,Z7238,Z1982,Z1982⟩,(R Z3260 u128 128)⟩,⟨⟨Z541,(R Z5101 u63 63),Z541,Z541⟩,⟨Z1316,Z6058,Z1316,Z1316⟩,⟨Z2239,Z7766,Z2239,Z2239⟩,Z3566⟩,⟨⟨Z712,(R Z5411 u63 63),Z712,Z712⟩,⟨Z1496,Z6378,Z1496,Z1496⟩,Z2611,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4550 u63 63),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z950 87),(R (R Z5587 u32 32) u102 102),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1789,Z6935,Z1789,Z1789⟩,(R Z2911 u128 128)⟩,⟨⟨(R u4 Z351 4),(R (R Z4981 u32 32) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u87 Z1165 87),(R (R Z5757 u56 56) u106 106),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2026,Z7350,Z2026,Z2026⟩,Z3359⟩,⟨⟨(R u68 Z581 68),(R Z5147 u63 63),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1347,Z6162,Z1347,Z1347⟩,Z2401,Z3621⟩,⟨⟨Z733,(R (R Z5439 u32 32) u56 56),Z733,Z733⟩,⟨(R u78 Z1538 78),Z6486,(R u78 Z1538 78),(R u78 Z1538 78)⟩,(R u60 Z2680 60),Z3860⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4636 u56 56) u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z990 4),(R (R Z5617 u32 32) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),Z7006,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z395 1),(R Z5008 u56 56),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u87 Z1215 87),(R (R Z5824 u56 56) u109 109),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u57 Z2089 57),Z7480,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3424⟩,⟨⟨(R u78 Z631 78),(R Z5315 u102 102),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1388,Z6246,Z1388,Z1388⟩,(R u112 (R u110 Z2481 110) 112),Z3686⟩,⟨⟨Z757,(R Z5477 u56 56),Z757,Z757⟩,⟨Z1589,Z6570,Z1589,Z1589⟩,(R u53 Z2731 53),(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4353 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z833,(R (R Z5520 u32 32) u63 63),Z833,Z833⟩,⟨(R Z1655 u128 128),Z6803,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u53 Z2760 53)⟩,⟨⟨(R Z250 u14 14),Z4915,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R (R Z5664 u102 102) u106 106) u109 109),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u53 Z1879 53),Z7178,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z490 u106 106),(R Z5075 u32 32),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1276 121),Z6002,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,Z7692,Z2212,Z2212⟩,Z3498⟩,⟨⟨(R u78 Z695 78),(R (R Z5353 u102 102) u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1445 u124 124),Z6326,(R Z1445 u124 124),(R Z1445 u124 124)⟩,Z2560,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4465 u32 32) u63 63),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z908,(R (R Z5550 u63 63) u106 106),Z908,Z908⟩,⟨Z1734,Z6910,Z1734,Z1734⟩,(R u117 (R u87 Z2847 87) 117)⟩,⟨⟨Z322,(R Z4962 u56 56),Z322,Z322⟩,⟨Z1116,(R (R Z5713 u56 56) u106 106),Z1116,Z1116⟩,⟨Z1998,Z7260,Z1998,Z1998⟩,Z3319⟩,⟨⟨(R u4 Z548 4),Z5109,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1328,Z6078,Z1328,Z1328⟩,(R u60 Z2245 60),Z3579⟩,⟨⟨Z716,Z5420,Z716,Z716⟩,⟨Z1500,Z6406,Z1500,Z1500⟩,Z2622,Z3806⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4556 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z961 87),(R (R (R Z5594 u32 32) u56 56) u102 102),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1799,Z6941,Z1799,Z1799⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z365 68),(R Z4986 u32 32),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u87 Z1178 87),(R (R (R Z5767 u63 63) u106 106) u109 109),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2030,Z7367,Z2030,Z2030⟩,Z3376⟩,⟨⟨(R u68 Z590 68),(R Z5157 u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1358,Z6186,Z1358,Z1358⟩,Z2419,Z3642⟩,⟨⟨Z743,(R (R Z5446 u102 102) u109 109),Z743,Z743⟩,⟨Z1553,Z6510,Z1553,Z1553⟩,Z2699,Z3873⟩⟩,⟨⟨⟨Z175,Z4676,Z175,Z175⟩,⟨(R u68 Z1006 68),(R (R Z5626 u32 32) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),Z7038,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z5017 u56 56) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1221,(R (R (R Z5834 u56 56) u63 63) u109 109),Z1221,Z1221⟩,⟨(R u121 Z2123 121),Z7510,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3441⟩,⟨⟨(R Z651 u109 109),(R Z5326 u63 63),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1392,Z6260,Z1392,Z1392⟩,(R u112 Z2487 112),Z3696⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),(R (R Z5484 u56 56) u109 109),(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨(R u87 Z1593 87),Z6594,(R u87 Z1593 87),(R u87 Z1593 87)⟩,(R u117 Z2737 117),(R Z4108 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4372 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R (R Z5524 u102 102) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),Z6845,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2783 117)⟩,⟨⟨(R u78 Z262 78),Z4938,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1082,(R (R Z5672 u102 102) u109 109),Z1082,Z1082⟩,⟨(R u117 Z1913 117),Z7185,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u60 Z3072 60)⟩,⟨⟨Z515,(R Z5087 u63 63),Z515,Z515⟩,⟨Z1288,Z6022,Z1288,Z1288⟩,⟨Z2223,Z7707,Z2223,Z2223⟩,Z3527⟩,⟨⟨(R u78 Z699 78),(R Z5373 u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1452,Z6340,Z1452,Z1452⟩,(R Z2582 u58 58),Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4480 u102 102),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z915,(R Z5561 u109 109),Z915,Z915⟩,⟨(R (R Z1763 u102 102) u106 106),Z6917,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,Z2898⟩,⟨⟨Z334,Z4968,Z334,Z334⟩,⟨Z1125,(R (R Z5728 u56 56) u109 109),Z1125,Z1125⟩,⟨Z2010,Z7296,Z2010,Z2010⟩,Z3331⟩,⟨⟨(R u4 Z560 4),(R (R Z5117 u32 32) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1336,Z6110,Z1336,Z1336⟩,(R u112 Z2275 112),Z3591⟩,⟨⟨Z720,(R Z5430 u63 63),Z720,Z720⟩,⟨(R u62 Z1518 62),Z6426,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2639,Z3835⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4587 u63 63) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z976 4),(R (R Z5604 u32 32) u56 56),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1808,Z6982,Z1808,Z1808⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z373 68),(R (R Z4992 u102 102) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1182,(R (R Z5782 u63 63) u106 106),Z1182,Z1182⟩,⟨Z2062,Z7408,Z2062,Z2062⟩,Z3385⟩,⟨⟨Z614,(R (R Z5168 u56 56) u109 109),Z614,Z614⟩,⟨Z1365,Z6210,Z1365,Z1365⟩,(R u112 Z2435 112),Z3649⟩,⟨⟨Z749,Z5458,Z749,Z749⟩,⟨(R u87 Z1581 87),Z6534,(R u87 Z1581 87),(R u87 Z1581 87)⟩,(R Z2714 u124 124),Z3877⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4692 u63 63),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1013 68),(R Z5638 u32 32),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),Z7071,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u65 Z427 65),(R Z5025 u56 56),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1228,Z5954,Z1228,Z1228⟩,⟨Z2145,Z7522,Z2145,Z2145⟩,Z3470⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z5330 u106 106),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R Z1415 u32 32),Z6286,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u112 (R u110 Z2495 110) 112),Z3712⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z5498 u63 63),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u87 Z1597 87),Z6618,(R u87 Z1597 87),(R u87 Z1597 87)⟩,(R u117 Z2741 117),(R Z4176 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4312 u63 63),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u112 (R u78 Z799 78) 112),(R Z5510 u32 32),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1634,Z6654,Z1634,Z1634⟩,(R u117 Z2747 117)⟩,⟨⟨(R u65 Z212 65),(R (R Z4718 u56 56) u63 63),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u53 Z1033 53),(R (R (R Z5649 u32 32) u56 56) u63 63),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1859 68),Z7119,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z3037 121)⟩,⟨⟨Z456,(R (R Z5035 u63 63) u109 109),Z456,Z456⟩,⟨(R u57 Z1248 57),Z5974,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z7586,Z2189,Z2189⟩,Z3481⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z5339 u63 63),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1426,Z6309,Z1426,Z1426⟩,(R u57 (R u53 Z2518 53) 57),Z3721⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4390 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z5537,Z875,Z875⟩,⟨(R u65 Z1700 65),Z6898,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2834 117)⟩,⟨⟨(R Z302 u23 23),(R Z4951 u63 63),(R Z302 u23 23),(R Z302 u23 23)⟩,⟨Z1093,(R (R Z5694 u56 56) u102 102),Z1093,Z1093⟩,⟨(R Z1949 u46 46),Z7197,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3256⟩,⟨⟨Z535,Z5096,Z535,Z535⟩,⟨(R Z1310 u58 58),Z6046,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2236,Z7745,Z2236,Z2236⟩,Z3548⟩,⟨⟨Z709,(R (R Z5393 u56 56) u109 109),Z709,Z709⟩,⟨(R Z1473 u61 61),Z6362,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2608,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4512 u63 63) u102 102),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z941,(R Z5577 u56 56),Z941,Z941⟩,⟨Z1782,Z6927,Z1782,Z1782⟩,Z2908⟩,⟨⟨(R u4 Z345 4),(R Z4978 u63 63),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u87 Z1160 87),(R (R Z5753 u106 106) u109 109),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2023,Z7304,Z2023,Z2023⟩,Z3353⟩,⟨⟨(R u68 Z574 68),(R (R Z5130 u102 102) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1341,Z6138,Z1341,Z1341⟩,(R (R Z2319 u46 46) u61 61),Z3609⟩,⟨⟨Z725,(R (R Z5435 u32 32) u109 109),Z725,Z725⟩,⟨(R u78 Z1532 78),Z6470,(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2666,Z3854⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4618 u63 63),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z986 4),(R (R Z5612 u32 32) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1817,Z6998,Z1817,Z1817⟩,(R u121 Z2939 121)⟩,⟨⟨Z387,(R (R Z5001 u63 63) u102 102),Z387,Z387⟩,⟨(R u87 Z1210 87),(R Z5806 u63 63),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R Z2079 u102 102),Z7450,(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3417⟩,⟨⟨(R u78 Z626 78),(R (R Z5189 u56 56) u63 63),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1374,Z6234,Z1374,Z1374⟩,Z2446,Z3677⟩,⟨⟨Z754,(R (R Z5469 u56 56) u106 106),Z754,Z754⟩,⟨Z1586,Z6558,Z1586,Z1586⟩,(R u53 Z2722 53),(R Z4072 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4330 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z5515 u32 32),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1644,Z6678,Z1644,Z1644⟩,Z2753⟩,⟨⟨Z225,Z4907,Z225,Z225⟩,⟨(R u117 Z1058 117),(R (R Z5659 u56 56) u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1864 68),Z7142,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z3041 121)⟩,⟨⟨(R Z466 u14 14),(R Z5047 u56 56),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u121 Z1270 121),Z5990,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2206,Z7649,Z2206,Z2206⟩,Z3491⟩,⟨⟨(R u78 Z692 78),(R (R Z5344 u32 32) u109 109),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1442 u124 124),Z6316,(R Z1442 u124 124),(R Z1442 u124 124)⟩,(R u121 (R u117 Z2544 117) 121),Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4431 u32 32) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z888,(R (R Z5543 u106 106) u109 109),Z888,Z888⟩,⟨Z1720,Z6906,Z1720,Z1720⟩,(R u117 Z2844 117)⟩,⟨⟨(R u87 Z315 87),Z4957,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨Z1113,(R (R (R Z5704 u56 56) u63 63) u102 102),Z1113,Z1113⟩,⟨Z1984,Z7245,Z1984,Z1984⟩,(R Z3261 u128 128)⟩,⟨⟨Z543,(R Z5102 u32 32),Z543,Z543⟩,⟨Z1325,Z6062,Z1325,Z1325⟩,⟨Z2240,Z7785,Z2240,Z2240⟩,Z3568⟩,⟨⟨Z713,(R (R Z5414 u56 56) u63 63),Z713,Z713⟩,⟨Z1497,Z6390,Z1497,Z1497⟩,Z2618,Z3789⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4552 u63 63),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z952,(R (R (R Z5588 u32 32) u102 102) u106 106),Z952,Z952⟩,⟨Z1790,Z6936,Z1790,Z1790⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z352 4),(R Z4982 u32 32),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u87 Z1169 87),(R (R Z5760 u63 63) u106 106),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2027,Z7359,Z2027,Z2027⟩,Z3372⟩,⟨⟨(R u68 Z586 68),(R Z5148 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1348,Z6170,Z1348,Z1348⟩,Z2412,Z3633⟩,⟨⟨Z737,(R (R Z5442 u32 32) u63 63),Z737,Z737⟩,⟨(R u78 Z1540 78),Z6494,(R u78 Z1540 78),(R u78 Z1540 78)⟩,(R u60 Z2681 60),Z3861⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4646 u63 63) u109 109),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z999 68),(R Z5619 u32 32),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),Z7007,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z396 1),(R Z5011 u63 63),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u87 Z1216 87),(R (R Z5827 u63 63) u109 109),(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨(R u57 Z2095 57),Z7486,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3427⟩,⟨⟨(R u78 Z633 78),(R Z5317 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1389,Z6250,Z1389,Z1389⟩,(R u112 (R u110 Z2482 110) 112),Z3690⟩,⟨⟨Z758,(R Z5480 u63 63),Z758,Z758⟩,⟨(R u87 Z1590 87),Z6578,(R u87 Z1590 87),(R u87 Z1590 87)⟩,(R u53 Z2732 53),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4354 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R Z5521 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1656 u128 128),Z6826,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u62 (R u53 Z2761 53) 62)⟩,⟨⟨Z251,(R Z4917 u56 56),Z251,Z251⟩,⟨(R u117 Z1067 117),(R (R Z5667 u102 102) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1885 53),Z7179,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z493,(R Z5076 u102 102),Z493,Z493⟩,⟨(R u121 Z1277 121),Z6006,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2214,Z7694,Z2214,Z2214⟩,Z3500⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z5354 u102 102),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R Z1446 u124 124),Z6329,(R Z1446 u124 124),(R Z1446 u124 124)⟩,Z2573,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4466 u32 32) u63 63),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z911,Z5554,Z911,Z911⟩,⟨Z1736,Z6912,Z1736,Z1736⟩,(R u117 (R u87 Z2848 87) 117)⟩,⟨⟨(R u87 Z323 87),(R Z4965 u63 63),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1119,(R (R Z5716 u63 63) u106 106),Z1119,Z1119⟩,⟨Z2003,Z7262,Z2003,Z2003⟩,Z3321⟩,⟨⟨(R u4 Z551 4),Z5110,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1329,Z6082,Z1329,Z1329⟩,Z2246,Z3583⟩,⟨⟨Z717,Z5422,Z717,Z717⟩,⟨Z1505,Z6410,Z1505,Z1505⟩,Z2623,Z3823⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4558 u106 106) u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z967,(R (R (R Z5597 u32 32) u63 63) u102 102),Z967,Z967⟩,⟨Z1802,Z6943,Z1802,Z1802⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z366 68),(R (R Z4987 u32 32) u56 56),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u87 Z1179 87),(R (R Z5775 u56 56) u106 106),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R (R Z2055 u48 48) u56 56),Z7378,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3380⟩,⟨⟨(R u68 Z592 68),Z5159,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1359,Z6194,Z1359,Z1359⟩,(R u112 Z2432 112),Z3644⟩,⟨⟨Z745,(R (R Z5453 u63 63) u102 102),Z745,Z745⟩,⟨Z1565,Z6514,Z1565,Z1565⟩,Z2704,Z3874⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4679 u56 56),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1008 68),(R (R Z5627 u32 32) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),Z7050,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2999⟩,⟨⟨(R u65 Z418 65),(R (R Z5020 u63 63) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1223,(R Z5856 u63 63),Z1223,Z1223⟩,⟨(R u121 Z2125 121),Z7513,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3446⟩,⟨⟨(R u78 Z679 78),(R Z5327 u32 32),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1393,Z6262,Z1393,Z1393⟩,(R u112 Z2489 112),Z3707⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),(R (R Z5487 u63 63) u109 109),(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨(R u87 Z1594 87),Z6602,(R u87 Z1594 87),(R u87 Z1594 87)⟩,(R u117 Z2738 117),(R Z4118 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4374 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,(R Z5527 u102 102),Z859,Z859⟩,⟨Z1680,Z6884,Z1680,Z1680⟩,(R u117 Z2786 117)⟩,⟨⟨(R u78 Z268 78),(R Z4939 u32 32),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1084,(R Z5675 u102 102),Z1084,Z1084⟩,⟨(R (R Z1919 u102 102) u109 109),Z7191,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,(R u60 (R Z3076 u58 58) 60)⟩,⟨⟨Z517,(R Z5089 u32 32),Z517,Z517⟩,⟨Z1299,Z6030,Z1299,Z1299⟩,⟨Z2224,Z7715,Z2224,Z2224⟩,Z3530⟩,⟨⟨Z705,(R (R Z5374 u106 106) u109 109),Z705,Z705⟩,⟨Z1455,Z6342,Z1455,Z1455⟩,(R Z2585 u58 58),Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4491 u102 102),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z916,(R (R Z5562 u56 56) u109 109),Z916,Z916⟩,⟨(R (R Z1764 u102 102) u106 106),Z6921,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,Z2901⟩,⟨⟨(R u4 Z335 4),Z4970,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1126,(R (R Z5731 u63 63) u109 109),Z1126,Z1126⟩,⟨Z2012,Z7297,Z2012,Z2012⟩,Z3337⟩,⟨⟨(R u4 Z561 4),(R (R Z5119 u32 32) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1337,Z6114,Z1337,Z1337⟩,(R (R Z2292 u106 106) u124 124),Z3593⟩,⟨⟨Z721,(R (R Z5431 u32 32) u102 102),Z721,Z721⟩,⟨Z1527,Z6442,Z1527,Z1527⟩,Z2660,Z3837⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4588 u63 63) u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z978 4),(R (R Z5607 u32 32) u63 63),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1813,Z6983,Z1813,Z1813⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z377 68),(R Z4993 u102 102),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R (R Z5785 u56 56) u63 63) u106 106),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u112 Z2064 112),Z7434,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3386⟩,⟨⟨Z615,(R (R Z5171 u63 63) u109 109),Z615,Z615⟩,⟨Z1366,Z6214,Z1366,Z1366⟩,(R u112 Z2436 112),Z3651⟩,⟨⟨Z750,(R Z5460 u56 56),Z750,Z750⟩,⟨Z1582,Z6538,Z1582,Z1582⟩,Z2715,Z3878⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4696 u56 56),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1015 68),(R (R Z5639 u32 32) u56 56),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1851 68),Z7072,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z428 65),(R Z5028 u63 63),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1234,Z5958,Z1234,Z1234⟩,⟨Z2151,Z7528,Z2151,Z2151⟩,Z3471⟩,⟨⟨(R u78 Z683 78),Z5331,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1421,Z6294,Z1421,Z1421⟩,(R u112 Z2498 112),Z3713⟩,⟨⟨(R u112 Z791 112),(R Z5499 u56 56),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1598,Z6622,Z1598,Z1598⟩,(R u117 Z2742 117),(R Z4186 u63 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22879 ok22879)
