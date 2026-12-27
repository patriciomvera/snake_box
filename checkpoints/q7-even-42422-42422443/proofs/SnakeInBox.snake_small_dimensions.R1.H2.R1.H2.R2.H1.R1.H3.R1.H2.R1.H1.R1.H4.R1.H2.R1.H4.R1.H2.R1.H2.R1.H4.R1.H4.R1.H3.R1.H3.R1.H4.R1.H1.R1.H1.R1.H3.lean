import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s41164 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8121032761) (lf 7674638256163890004000) (lf 90117)) (node (lf 105014166282383) (lf 138549069406332) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221977645) (lf 100067638165556) (lf 35738221977645) (lf 35738221977645)) (node (lf 14832804037) (lf 6936804511016068513804) (lf 14832804037) (lf 14832804037))) (node (node (lf 1253509) (lf 3162383) (lf 7674728330355460833316) (lf 1253509)) (node (lf 127005875314855) (lf 13825515598) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691389089) (lf 138550948364346) (lf 106115691389089) (lf 106115691389089)) (node (lf 120960977551514) (lf 8117360104038119899150) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 14026940559) (lf 3211577) (lf 8560289146082511536176) (lf 14026940559)) (node (lf 8707709976289488486564) (lf 125354929586222) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028805) (lf 119861129461846) (lf 7047028805) (lf 7047028805)) (node (lf 65427989127207) (lf 7969840197942238478356) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 10268893333) (lf 3318163) (lf 8191345275000580702288) (lf 10268893333)) (node (lf 34638307581975) (lf 6862999537914772619308) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232238784527) (lf 999902478013808700) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315693613) (lf 8117414151631694954518) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 1597573) (lf 8389369917) (lf 7674692299359418548256) (lf 1597573)) (node (lf 8191210140627843104910) (lf 8926396462) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139101174472877) (lf 126455917625396) (lf 139101174472877) (lf 139101174472877)) (node (lf 122610110881991) (lf 8560172032700990390284) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 10403029131) (lf 3293463) (lf 7010609516003201613862) (lf 10403029131)) (node (lf 7046832169) (lf 15301927012) (lf 7046832169) (lf 7046832169)) (node (lf 13356277955) (lf 119859653066816) (lf 13356277955) (lf 13356277955)) (node (lf 16980353229) (lf 8117504219226196017166) (lf 16980353229) (lf 16980353229))) (node (node (lf 10403111059) (lf 3178821) (lf 8560226100085774745656) (lf 10403111059)) (node (lf 26941189365801) (lf 927841589400289334) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107537483) (lf 15301738596) (lf 6107537483) (lf 6107537483)) (node (lf 57731273498697) (lf 8560226080294565445652) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1270064576834265106) (lf 3260777) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 31339772813353) (lf 125355869110316) (lf 31339772813353) (lf 31339772813353)) (node (lf 131406606491847) (lf 5903624713299868942348) (lf 131406606491847) (lf 131406606491847)) (node (lf 8523735143) (lf 8191345243114743496726) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1155205) (lf 8523817073) (lf 7674737335355692335136) (lf 1155205)) (node (lf 1335331) (lf 1135007170716205110) (lf 1335331) (lf 1335331)) (node (lf 69823216672815) (lf 112162400469046) (lf 69823216672815) (lf 69823216672815)) (node (lf 136903762043093) (lf 6493929531958414721038) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 11611021453) (lf 3195173) (lf 8191345251910836518950) (lf 11611021453)) (node (lf 3959791659) (lf 125351842578439) (lf 3959791659) (lf 3959791659)) (node (lf 125907840311491) (lf 9371927886321861476428) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699612319) (lf 6936696429023057936404) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 14295670933) (lf 3408207) (lf 8191246184813662093372) (lf 14295670933)) (node (lf 97318323159184) (lf 13691502668) (lf 97318323159184) (lf 97318323159184)) (node (lf 51132458688525) (lf 9298276031209849946212) (lf 51132458688525) (lf 51132458688525)) (node (lf 136904835915945) (lf 8560009908611962896406) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10805797005) (lf 3424627) (lf 10805797005) (lf 10805797005)) (node (lf 136901614297257) (lf 1144016568389681198) (lf 136901614297257) (lf 136901614297257)) (node (lf 62127843418129) (lf 8559964867118130970636) (lf 62127843418129) (lf 62127843418129)) (node (lf 7583965233) (lf 7674674281662374150170) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 139269) (lf 3482023) (lf 8117360116132747804708) (lf 139269)) (node (lf 99517413531813) (lf 12885991488) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356228129) (lf 7527136375461634375738) (lf 35738356228129) (lf 35738356228129)) (node (lf 51133398278219) (lf 8117288046444081840142) (lf 51133398278219) (lf 51133398278219))) (node (node (lf 927828394321764486) (lf 3408175) (lf 8560145030894435418160) (lf 927828394321764486)) (node (lf 90673421238057828838834188) (lf 864785697058848812) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 127007486189767) (lf 126457662455886) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731139018789) (lf 6936768486617095995412) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 6715326495144419672198) (lf 3227993) (lf 8191327250706466537534) (lf 6715326495144419672198)) (node (lf 11363464594523139899412) (lf 1026940572411920474) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 114912724033677) (lf 990879885596262432) (lf 114912724033677) (lf 114912724033677)) (node (lf 614443) (lf 7674638250666331865110) (lf 614443) (lf 614443))) (node (node (lf 14832279693) (lf 3539325) (lf 14832279693) (lf 14832279693)) (node (lf 94905178115550791936065562) (lf 1135024762163740718) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1744981) (lf 7231862344203410636812) (lf 1744981) (lf 1744981)) (node (lf 1745077) (lf 7010501426313609642016) (lf 1745077) (lf 1745077))))) (node (node (node (node (lf 155655) (lf 16712016089) (lf 8560081971703559094304) (lf 155655)) (node (lf 105014032031895) (lf 11543085061) (lf 105014032031895) (lf 105014032031895)) (node (lf 11658630518499585720364) (lf 9371783757939645825076) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 990910679573102740) (lf 8191183108030599725068) (lf 990910679573102740) (lf 990910679573102740))) (node (node (lf 1384593) (lf 3293455) (lf 8191345250811324891172) (lf 1384593)) (node (lf 8486322021408760414342) (lf 14228168788) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115557105825) (lf 1144016568390123578) (lf 106115557105825) (lf 106115557105825)) (node (lf 68725718605909) (lf 7674692289463813898254) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 11879587985) (lf 3326265) (lf 8191201146618365050936) (lf 11879587985)) (node (lf 8707709976289488437388) (lf 819754098831573044) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490512069) (lf 136353804124246) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563297027211302) (lf 7231979442191768993812) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10805780629) (lf 3424613) (lf 8560289170271767347292) (lf 10805780629)) (node (lf 93696104730988573316399126) (lf 7084387488397454164012) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 100949364644900102929465358) (lf 972881979761164350) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 8117423158830949711894) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 1597575) (lf 2089087) (lf 8560136014899087638560) (lf 1597575)) (node (lf 1297071879269580816) (lf 138547391594542) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 16980091053) (lf 139650057355316) (lf 16980091053) (lf 16980091053)) (node (lf 122060287959238) (lf 8560226075896518934540) (lf 122060287959238) (lf 122060287959238))) (node (node (lf 11476787339) (lf 3244315) (lf 7305766428382346068006) (lf 11476787339)) (node (lf 12416524455) (lf 1089648) (lf 12416524455) (lf 12416524455)) (node (lf 1613893) (lf 136352327729216) (lf 1613893) (lf 1613893)) (node (lf 69825364451415) (lf 8560280120191559106574) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 46732801155093) (lf 3293509) (lf 8560280143281303289912) (lf 46732801155093)) (node (lf 62125695688745) (lf 864793393640243258) (lf 62125695688745) (lf 62125695688745)) (node (lf 13758980291) (lf 15435956326) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642341) (lf 6493947550754970746902) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12550660251) (lf 3391851) (lf 12550660251) (lf 12550660251)) (node (lf 66524816023605) (lf 139649520484396) (lf 66524816023605) (lf 66524816023605)) (node (lf 8781650092566125297862) (lf 6789068428839538032652) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735087) (lf 7674566195271317061658) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 1105927) (lf 8389599297) (lf 8191291205416773091360) (lf 1105927)) (node (lf 11476967587) (lf 12483338298) (lf 11476967587) (lf 11476967587)) (node (lf 106115691372703) (lf 117659958689846) (lf 106115691372703) (lf 106115691372703)) (node (lf 136903762026697) (lf 8117243010447808053262) (lf 136903762026697) (lf 136903762026697))) (node (node (lf 1171471) (lf 3162407) (lf 8117396151526836600880) (lf 1171471)) (node (lf 11611234443) (lf 1117019160485757030) (lf 11611234443) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 136353133035596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140202699514015) (lf 7674566191972782178324) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 10256777027746147745798) (lf 3211601) (lf 8117540273311982485564) (lf 10256777027746147745798)) (node (lf 3691421747) (lf 1026933975342153806) (lf 3691421747) (lf 3691421747)) (node (lf 51132727140365) (lf 1144052852273938544) (lf 51132727140365) (lf 51132727140365)) (node (lf 9150634525732254580904) (lf 7674584207470803320854) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12684845205) (lf 3252619) (lf 12684845205) (lf 12684845205)) (node (lf 136902151184537) (lf 1135012667535654958) (lf 136902151184537) (lf 136902151184537)) (node (lf 12396716465226405969936) (lf 8559982881516640485388) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 811059) (lf 8560145018799807512602) (lf 811059) (lf 811059)))) (node (node (node (lf 204817) (lf 3178761) (lf 7674674287159932289060) (lf 204817)) (node (lf 8412526037914533249156) (lf 105562042662976) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738222010401) (lf 9371810782835944980538) (lf 35738222010401) (lf 35738222010401)) (node (lf 104576584825608357357961290) (lf 7674584203072756809742) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 2214731791) (lf 3178801) (lf 8191237171017337569328) (lf 2214731791)) (node (lf 95119232770189) (lf 981879287370694700) (lf 95119232770189) (lf 95119232770189)) (node (lf 7896134315035445444742) (lf 139651802185806) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13134568224772871192612) (lf 8117360107336654782484) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 7896026205551422750854) (lf 3359067) (lf 8560289153779092930622) (lf 7896026205551422750854)) (node (lf 12416622757) (lf 15302115428) (lf 12416622757) (lf 12416622757)) (node (lf 121509793800333) (lf 846773495223779376) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941675) (lf 6936804516513626652694) (lf 1941675) (lf 1941675))) (node (node (lf 990879889287708812) (lf 3473791) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 104466222637226) (lf 15301640238) (lf 104466222637226) (lf 104466222637226)) (node (lf 51133264076821) (lf 7010510422517748121612) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147447) (lf 8191093047033168429088) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 548875) (lf 136904768684216) (lf 7305739403486046912544) (lf 548875)) (node (lf 122608365592731) (lf 94566926385196) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472891) (lf 9298023803242437673012) (lf 139101174472891) (lf 139101174472891)) (node (lf 52232775721031) (lf 8117414146134136815628) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 1646761) (lf 3227925) (lf 7010555472807673069606) (lf 1646761)) (node (lf 2751782949) (lf 14362386518) (lf 2751782949) (lf 2751782949)) (node (lf 869299194305118368) (lf 918839884616663104) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1567320846287667276) (lf 8117423154432903200782) (lf 1567320846287667276) (lf 1567320846287667276))) (node (node (lf 1204243) (lf 3473723) (lf 8191210153817619808312) (lf 1204243)) (node (lf 25841409253391) (lf 963869286907691060) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027399365) (lf 125358956118106) (lf 14027399365) (lf 14027399365)) (node (lf 131407143297191) (lf 8191210134026410508308) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14563942553) (lf 3359079) (lf 14563942553) (lf 14563942553)) (node (lf 105015642742935) (lf 7527136367765052981292) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609573945543) (lf 5460875833932270125068) (lf 122609573945543) (lf 122609573945543)) (node (lf 16980484269) (lf 8191237156723686408214) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 1335443) (lf 17114710238) (lf 8117423164328507850784) (lf 1335443)) (node (lf 1297071879269580816) (lf 12080021509) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 35738356244527) (lf 7084387493895012302902) (lf 35738356244527) (lf 35738356244527)) (node (lf 1777753) (lf 5903624714399380570126) (lf 1777753) (lf 1777753))) (node (node (lf 1155085) (lf 3211553) (lf 8560145025396877279270) (lf 1155085)) (node (lf 15637749925) (lf 16643981319) (lf 15637749925) (lf 15637749925)) (node (lf 55531042054213) (lf 9298194946625347829824) (lf 55531042054213) (lf 55531042054213)) (node (lf 1576329145188302934) (lf 6936651393026784149524) (lf 1576329145188302934) (lf 1576329145188302934))) (node (node (lf 10182981059645083369476) (lf 3227975) (lf 8560145037491505184828) (lf 10182981059645083369476)) (node (lf 35737416605713) (lf 1135009371282964538) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698537163) (lf 16643981424) (lf 14698537163) (lf 14698537163)) (node (lf 66527500738601) (lf 8191048005539336503318) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12550627467) (lf 3539307) (lf 12550627467) (lf 12550627467)) (node (lf 94300641405253634983526424) (lf 9372062976718496792620) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8781650092566125265038) (lf 7674512144379207122956) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718415) (lf 6936714446720102334490) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 581639) (lf 1729451534196801600) (lf 8560280130087163756576) (lf 581639)) (node (lf 29140078338083) (lf 102262098051079) (lf 29140078338083) (lf 29140078338083)) (node (lf 140200551866551) (lf 126456051843126) (lf 140200551866551) (lf 140200551866551)) (node (lf 1117012018962530456) (lf 8559982882616152113166) (lf 1117012018962530456) (lf 1117012018962530456))) (node (node (lf 81605370723237347941498886) (lf 3309863) (lf 7231970450385677025328) (lf 81605370723237347941498886)) (node (lf 1417261) (lf 139646433361925) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 9298185946023162839116) (lf 1630279) (lf 1630279)) (node (lf 1144036915530023070) (lf 8560009907512451268628) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 87421443301523) (lf 3375445) (lf 8560289152679581302844) (lf 87421443301523)) (node (lf 1482805) (lf 14228373588) (lf 1482805) (lf 1482805)) (node (lf 100344827939107644646129676) (lf 936826796073680910) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007725) (lf 6789149499130388987926) (lf 1007725) (lf 1007725))) (node (node (lf 14832607387) (lf 3187075) (lf 14832607387) (lf 14832607387)) (node (lf 9150418326558640242840) (lf 1144026463994478638) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 941365585509941392) (lf 6936696424625011425292) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2040037) (lf 8117504225823265783834) (lf 2040037) (lf 2040037)))) (node (node (node (lf 598041) (lf 3293449) (lf 7674692301558441803812) (lf 598041)) (node (lf 30239724216359) (lf 1135012668140126272) (lf 30239724216359) (lf 30239724216359)) (node (lf 35737953509409) (lf 116560715481146) (lf 35737953509409) (lf 35737953509409)) (node (lf 104576584825607806998102042) (lf 7305658328797149446158) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 3288473613) (lf 3424565) (lf 8191246178216592326704) (lf 3288473613)) (node (lf 130304007577765) (lf 1135001674701570092) (lf 130304007577765) (lf 130304007577765)) (node (lf 8486466157489704943750) (lf 125358553464916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241445) (lf 7231952420594004721684) (lf 15638241445) (lf 15638241445))) (node (node (lf 3825410071) (lf 3490139) (lf 8117504248913009967172) (lf 3825410071)) (node (lf 1499191) (lf 16912728188) (lf 1499191) (lf 1499191)) (node (lf 8707854109071898132620) (lf 972878681226281016) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130857723052202) (lf 8117396137233185439766) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 990895282853150860) (lf 98966650806324) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 104466155389082) (lf 16912449582) (lf 104466155389082) (lf 104466155389082)) (node (lf 12544182333624451366932) (lf 6789194529629104635916) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986798679) (lf 7010510433512864399392) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1007675) (lf 8560118000500578123808) (lf 77978150488493595035746308)) (node (lf 122608365592719) (lf 105562042269742) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100906021037) (lf 117659824472116) (lf 139100906021037) (lf 139100906021037)) (node (lf 65427317907527) (lf 8560145011103226118156) (lf 65427317907527) (lf 65427317907527))) (node (node (lf 1812045835) (lf 3162391) (lf 8560081975002093977638) (lf 1812045835)) (node (lf 3288670245) (lf 14630838362) (lf 3288670245) (lf 3288670245)) (node (lf 1597507) (lf 8486430120989594075200) (lf 1597507) (lf 1597507)) (node (lf 16980353243) (lf 8191237152325639897102) (lf 16980353243) (lf 16980353243))) (node (node (lf 5570207763) (lf 3350935) (lf 8117450199120411656248) (lf 5570207763)) (node (lf 91277957943850287122169870) (lf 98966650617908) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638077641) (lf 138553095848026) (lf 15638077641) (lf 15638077641)) (node (lf 130857387475110) (lf 8560172037099036901396) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 50031738707987) (lf 3539303) (lf 50031738707987) (lf 50031738707987)) (node (lf 855785096552431766) (lf 9371864818334892130348) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122609573945487) (lf 6936615359831718608908) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584211047) (lf 8117504223624242528278) (lf 7584211047) (lf 7584211047)))) (node (node (node (lf 106501) (lf 140203706269886) (lf 7969876233336327274528) (lf 106501)) (node (lf 12953329823) (lf 100064484524086) (lf 12953329823) (lf 12953329823)) (node (lf 69823350956079) (lf 7600923349557583544374) (lf 69823350956079) (lf 69823350956079)) (node (lf 12691900403601495457816) (lf 8191020979543525720078) (lf 12691900403601495457816) (lf 12691900403601495457816))) (node (node (lf 9887797121270128132100) (lf 3326241) (lf 8117504232420335550502) (lf 9887797121270128132100)) (node (lf 8560118009301034123428) (lf 17046741118) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 97926681115941660810297348) (lf 116561923440716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140202699612375) (lf 7674539170375017906196) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 14295408787) (lf 3375437) (lf 8191237177614407335996) (lf 14295408787)) (node (lf 106114751766697) (lf 1135012669817847872) (lf 106114751766697) (lf 106114751766697)) (node (lf 8043708269824413548682) (lf 139654620758136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108807751488355205353373736) (lf 6936696430122569564182) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 102815008776331) (lf 3457393) (lf 102815008776331) (lf 102815008776331)) (node (lf 136901614297269) (lf 12214255662) (lf 136901614297269) (lf 136901614297269)) (node (lf 62127843434573) (lf 6493929530858903093260) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194641) (lf 7674638252865355120666) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 1630343) (lf 3260675) (lf 6789194542823244169252) (lf 1630343)) (node (lf 88253503491431971867082756) (lf 1135009369739460666) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1144019871287689398) (lf 139650191573046) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1794139) (lf 6936696425724523053070) (lf 1794139) (lf 1794139))) (node (node (lf 113810124955787) (lf 3440941) (lf 8117414165925346115632) (lf 113810124955787)) (node (lf 33538393350157) (lf 1144052852273938439) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217785703672605851654) (lf 116562057658446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811075) (lf 7674584206371291693076) (lf 811075) (lf 811075))) (node (node (lf 100615985488019) (lf 3424599) (lf 8117459209618201296958) (lf 100615985488019)) (node (lf 31339638464533) (lf 1135023664934125652) (lf 31339638464533) (lf 31339638464533)) (node (lf 121509793849541) (lf 846761398985261082) (lf 121509793849541) (lf 121509793849541)) (node (lf 909387) (lf 8191102048734865047574) (lf 909387) (lf 909387))) (node (node (lf 12684894349) (lf 3416479) (lf 12684894349) (lf 12684894349)) (node (lf 34638710399003) (lf 14227767342) (lf 34638710399003) (lf 34638710399003)) (node (lf 114912656949392) (lf 8560009903114404757516) (lf 114912656949392) (lf 114912656949392)) (node (lf 2072789) (lf 6125057710773940551712) (lf 2072789) (lf 2072789)))) (node (node (node (lf 1253511) (lf 3244301) (lf 7674701308757696561188) (lf 1253511)) (node (lf 88859811084653856798556166) (lf 112157702848519) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691421881) (lf 125356808634426) (lf 106115691421881) (lf 106115691421881)) (node (lf 122610245001371) (lf 6936768483318561112078) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 5436219409) (lf 3424567) (lf 8560226095687728234544) (lf 5436219409)) (node (lf 130304812884133) (lf 116558836432942) (lf 130304812884133) (lf 130304812884133)) (node (lf 5973286983) (lf 138552693194836) (lf 5973286983) (lf 5973286983)) (node (lf 15369543845) (lf 8560117993903508357140) (lf 15369543845) (lf 15369543845))) (node (node (lf 5972893717) (lf 3342685) (lf 8560289157077627813956) (lf 5972893717)) (node (lf 34638441930775) (lf 138549069316208) (lf 34638441930775) (lf 34638441930775)) (node (lf 44535523139599) (lf 891816086956720188) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194637) (lf 7231970436092025864214) (lf 7584194637) (lf 7584194637))) (node (node (lf 122606352326811) (lf 10604290160) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311931) (lf 1144040757645852718) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510599237781) (lf 7674638245168773726220) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147497) (lf 6789194540624220913696) (lf 8121147497) (lf 8121147497)))))) (node (node (node (node (node (lf 155653) (lf 8120901689) (lf 7969786161343779700768) (lf 155653)) (node (lf 122606352326799) (lf 837764092583575559) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311925) (lf 9297978767246163886132) (lf 68723839311925) (lf 68723839311925)) (node (lf 121510330671253) (lf 7010591487311040937996) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 1384581) (lf 3211535) (lf 8117504231320823922724) (lf 1384581)) (node (lf 127005875298467) (lf 13825531982) (lf 127005875298467) (lf 127005875298467)) (node (lf 106115691323553) (lf 139650460008506) (lf 106115691323553) (lf 106115691323553)) (node (lf 122060489179290) (lf 8560081961807954444302) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 10805715085) (lf 3227961) (lf 7674692312553558081592) (lf 10805715085)) (node (lf 8707655931444491223180) (lf 126454441230382) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973352521) (lf 125358687682646) (lf 5973352521) (lf 5973352521)) (node (lf 57731273252903) (lf 8117414150532183326740) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10805780631) (lf 3342687) (lf 8560280156475442823248) (lf 10805780631)) (node (lf 65425170161703) (lf 7084360466799689891884) (lf 65425170161703) (lf 65425170161703)) (node (lf 43435743043599) (lf 1044938474623098940) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501005) (lf 8191201127926667378710) (lf 8389501005) (lf 8389501005)))) (node (node (node (lf 1138823) (lf 14020088513050138345532) (lf 7969840204539308245024) (lf 1138823)) (node (lf 8191210140627843072142) (lf 7516569607) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980123837) (lf 12080513076) (lf 16980123837) (lf 16980123837)) (node (lf 122610110881943) (lf 8560181039900245147660) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 11476770955) (lf 3326231) (lf 7969840207837843128358) (lf 11476770955)) (node (lf 7046897705) (lf 15436128358) (lf 7046897705) (lf 7046897705)) (node (lf 13624713411) (lf 125357211287616) (lf 13624713411) (lf 13624713411)) (node (lf 1135028616763703500) (lf 8560226076996030562318) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 84672462880915) (lf 3195205) (lf 8117540271112959230008) (lf 84672462880915)) (node (lf 35737416622125) (lf 12215107638) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107553867) (lf 136354743648356) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642343) (lf 8191345242015231868948) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1270064576834265098) (lf 3309929) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 66524279136309) (lf 11543642156) (lf 66524279136309) (lf 66524279136309)) (node (lf 122609439662223) (lf 6051198665889813790732) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449927759) (lf 8560280124589605617686) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1220741) (lf 8523817025) (lf 8117459193125526880288) (lf 1220741)) (node (lf 2617548835) (lf 864793391962521658) (lf 2617548835) (lf 2617548835)) (node (lf 106115691405495) (lf 9371864823832450269238) (lf 106115691405495) (lf 106115691405495)) (node (lf 119311441764505) (lf 6936651389728249266190) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 13758505101) (lf 3227941) (lf 6936804530807277813808) (lf 13758505101)) (node (lf 3959808043) (lf 1135032459349426276) (lf 3959808043) (lf 3959808043)) (node (lf 117111747322053) (lf 125358016593996) (lf 117111747322053) (lf 117111747322053)) (node (lf 140202699579599) (lf 7010483405318030360596) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 7822230218758660702340) (lf 3440975) (lf 8117504244514963456060) (lf 7822230218758660702340)) (node (lf 105564995944592) (lf 1135019266887614540) (lf 105564995944592) (lf 105564995944592)) (node (lf 51132727140421) (lf 9372081021903331885156) (lf 51132727140421) (lf 51132727140421)) (node (lf 1117020816129425608) (lf 6789140491931134230550) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 12684894363) (lf 3473779) (lf 12684894363) (lf 12684894363)) (node (lf 136902151184565) (lf 918839882200645678) (lf 136902151184565) (lf 136902151184565)) (node (lf 12396576851988690042896) (lf 6493947545257412608012) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 111225344864161882050265136) (lf 8117414153830718210074) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 204805) (lf 3514795) (lf 8560081973902582349860) (lf 204805)) (node (lf 125905692598437) (lf 12886007872) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592313) (lf 7600923351756606799930) (lf 4362592313) (lf 4362592313)) (node (lf 51133398278171) (lf 8191075022739054264334) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 927828394254614662) (lf 3440943) (lf 7305793455477668479024) (lf 927828394254614662)) (node (lf 97318390292645) (lf 927836091842150444) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023060679) (lf 13825343566) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930162274341) (lf 7231916391796985692180) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7895918115861830975622) (lf 3277145) (lf 8560262132181328658494) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 1035947771666677850) (lf 103916265447589) (lf 103916265447589)) (node (lf 130306960662733) (lf 846766896543399972) (lf 130306960662733) (lf 130306960662733)) (node (lf 109412288176133264657432618) (lf 8117360108436166410262) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14832607381) (lf 3383707) (lf 14832607381) (lf 14832607381)) (node (lf 94905178124557991190806554) (lf 1144031961552699438) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 48933972369429) (lf 7674584201973245181964) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523817079) (lf 7305649331493499338784) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 548871) (lf 16712016057) (lf 6936804522011184791584) (lf 548871)) (node (lf 122606218076311) (lf 11543814188) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557187765) (lf 7527136372163099492404) (lf 106115557187765) (lf 106115557187765)) (node (lf 1761367) (lf 8560117989505461846028) (lf 1761367) (lf 1761367))) (node (node (lf 1646737) (lf 3326223) (lf 8560280132286187012132) (lf 1646737)) (node (lf 1035927981128999046) (lf 14228185172) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 106115288670369) (lf 9372080998813587701818) (lf 106115288670369) (lf 106115288670369)) (node (lf 68725718605901) (lf 7969840194643703595022) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 14027071633) (lf 3359035) (lf 8560136028093227171896) (lf 14027071633)) (node (lf 34637904994343) (lf 837768497341087796) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027399367) (lf 138552827412566) (lf 14027399367) (lf 14027399367)) (node (lf 131407277777095) (lf 7674701299961603538964) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12416393365) (lf 3457381) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091751) (lf 102266124582956) (lf 105015777091751) (lf 105015777091751)) (node (lf 100949364644899552838074382) (lf 972891875365814352) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676941) (lf 8191210135125922136086) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1204363) (lf 8523604031) (lf 7231979448788838760480) (lf 1204363)) (node (lf 158331889188880) (lf 138547525812270) (lf 158331889188880) (lf 158331889188880)) (node (lf 9298023808194401697964) (lf 8486529193584326639668) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 122060287959190) (lf 8191345237617185357836) (lf 122060287959190) (lf 122060287959190))) (node (node (lf 13624270987) (lf 3277083) (lf 7674701309857208188966) (lf 13624270987)) (node (lf 15637749927) (lf 917511) (lf 15637749927) (lf 15637749927)) (node (lf 55531042021443) (lf 138551351017536) (lf 55531042021443) (lf 55531042021443)) (node (lf 69825364451407) (lf 5903633724897170210836) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 10182836929063844724740) (lf 3342661) (lf 7674701321951836094524) (lf 10182836929063844724740)) (node (lf 62126769446959) (lf 927843788423544890) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698520779) (lf 136354877866086) (lf 14698520779) (lf 14698520779)) (node (lf 62129454227529) (lf 6936669408524805292054) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14698143899) (lf 3441003) (lf 14698143899) (lf 14698143899)) (node (lf 66524279119897) (lf 1026915280557473836) (lf 66524279119897) (lf 66524279119897)) (node (lf 8191291231262545068174) (lf 6936642381429482881036) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449731119) (lf 8117288053041151606810) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 122887) (lf 8389533761) (lf 8560226086891635212320) (lf 122887)) (node (lf 11476983971) (lf 12483354682) (lf 11476983971) (lf 11476983971)) (node (lf 140200686117047) (lf 9298122883533751631926) (lf 140200686117047) (lf 140200686117047)) (node (lf 136903762026649) (lf 8191029986742780477454) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 43433863536651) (lf 3211559) (lf 8191183127821809025072) (lf 43433863536651)) (node (lf 12550758563) (lf 1135033558861054054) (lf 12550758563) (lf 12550758563)) (node (lf 8412670170696942895236) (lf 138552156323916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1144036915530088654) (lf 7969714097152671875092) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 84023517546404981246148614) (lf 3244369) (lf 8191327249606954909756) (lf 84023517546404981246148614)) (node (lf 3959857203) (lf 1035941174596911182) (lf 3959857203) (lf 3959857203)) (node (lf 51132458639373) (lf 846753702403866636) (lf 51132458639373) (lf 51132458639373)) (node (lf 1117020816129196200) (lf 8117306065240637866006) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14832328853) (lf 3408249) (lf 14832328853) (lf 14832328853)) (node (lf 7084382990303170461848) (lf 1144019866924613678) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 114912858317001) (lf 6051252709085342334988) (lf 114912858317001) (lf 114912858317001)) (node (lf 679987) (lf 8560172040397571784730) (lf 679987) (lf 679987)))) (node (node (node (lf 335889) (lf 3211529) (lf 8117396144929766834212) (lf 335889)) (node (lf 8412526040113556504708) (lf 105560632983559) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362575929) (lf 112162668904506) (lf 4362575929) (lf 4362575929)) (node (lf 104576584825608357357961242) (lf 8191093037137563779086) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 3288473615) (lf 3211569) (lf 8560172052492199690288) (lf 3288473615)) (node (lf 103915460059277) (lf 11544018988) (lf 103915460059277) (lf 103915460059277)) (node (lf 8486430125394151096454) (lf 1144027563506401358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307766132933) (lf 8191147083631627206676) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1253401) (lf 3391835) (lf 7674737355146901635140) (lf 1253401)) (node (lf 12416622741) (lf 15436333158) (lf 12416622741) (lf 12416622741)) (node (lf 8707854109071898132676) (lf 936845486160740400) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958091) (lf 7231952421693516349462) (lf 1958091) (lf 1958091))) (node (node (lf 990895282853200020) (lf 3539327) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 104466222637210) (lf 15435874350) (lf 104466222637210) (lf 104466222637210)) (node (lf 48933972254741) (lf 7305658327697637818380) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 8560027928508030550048) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 286739) (lf 1024123) (lf 7674674284960909033504) (lf 286739)) (node (lf 105014031999119) (lf 94565516541959) (lf 105014031999119) (lf 105014031999119)) (node (lf 103916399665325) (lf 112162266251316) (lf 103916399665325) (lf 103916399665325)) (node (lf 65427317923927) (lf 8191201122429109239820) (lf 65427317923927) (lf 65427317923927))) (node (node (lf 7379454317793767374980) (lf 3277077) (lf 7305703377987562766374) (lf 7379454317793767374980)) (node (lf 3288670247) (lf 117656670568534) (lf 3288670247) (lf 3288670247)) (node (lf 869299194305052832) (lf 9298077853035035983936) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 14832853205) (lf 8560145012202737745934) (lf 14832853205) (lf 14832853205))) (node (node (lf 1543675923) (lf 3506491) (lf 8560145035292481929272) (lf 1543675923)) (node (lf 34637770711055) (lf 981883685417205812) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564270277) (lf 126458467762266) (lf 14564270277) (lf 14564270277)) (node (lf 130857454854342) (lf 8560145015501272629268) (lf 130857454854342) (lf 130857454854342))) (node (node (lf 14564139161) (lf 3408231) (lf 14564139161) (lf 14564139161)) (node (lf 104465954168998) (lf 7600923344060025405484) (lf 104465954168998) (lf 104465954168998)) (node (lf 131405666967751) (lf 5903597691702104670220) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906480301) (lf 7674737329858134196246) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1597587) (lf 17114710206) (lf 8560145022098342395936) (lf 1597587)) (node (lf 1297071879269580816) (lf 12080685108) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 69823350956091) (lf 102266795671606) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526426882133) (lf 6493920524759159963662) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 9887652990688889487364) (lf 3244321) (lf 7305793449980110340134) (lf 9887652990688889487364)) (node (lf 12416589993) (lf 16912449541) (lf 12416589993) (lf 12416589993)) (node (lf 55531042086981) (lf 1135012667536048192) (lf 55531042086981) (lf 55531042086981)) (node (lf 1576329145188302926) (lf 7674521155976508391444) (lf 1576329145188302926) (lf 1576329145188302926))) (node (node (lf 10182981059645284720644) (lf 3260743) (lf 7674728343549600366652) (lf 10182981059645284720644)) (node (lf 62126769446957) (lf 918839887703670848) (lf 62126769446957) (lf 62126769446957)) (node (lf 13893197963) (lf 16912449648) (lf 13893197963) (lf 13893197963)) (node (lf 108807456308923179341512744) (lf 8559982887014198624278) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14698111115) (lf 3285391) (lf 14698111115) (lf 14698111115)) (node (lf 94300641436780481776779288) (lf 9372080991117006307372) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 8781650092016033906830) (lf 8191020978444014092300) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211049) (lf 7231862351899992031258) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 1171591) (lf 3162371) (lf 8560289137286418513952) (lf 1171591)) (node (lf 55528894275619) (lf 102263641997370) (lf 55528894275619) (lf 55528894275619)) (node (lf 140200551866527) (lf 12214730806) (lf 140200551866527) (lf 140200551866527)) (node (lf 9150562459341049888920) (lf 6051252710184853962766) (lf 9150562459341049888920) (lf 9150562459341049888920))) (node (node (lf 9961593105863934074886) (lf 3326247) (lf 7305757426680649449520) (lf 9961593105863934074886)) (node (lf 26941055131661) (lf 139646433361927) (lf 26941055131661) (lf 26941055131661)) (node (lf 47834058006599) (lf 1144026463994773580) (lf 47834058006599) (lf 47834058006599)) (node (lf 1144036915261587614) (lf 6493992585651732906004) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 100615582834835) (lf 3424597) (lf 7305793463174249873470) (lf 100615582834835)) (node (lf 33538661834773) (lf 1026937273877037140) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912724082885) (lf 846758100450377748) (lf 114912724082885) (lf 114912724082885)) (node (lf 893003) (lf 6936723451720333836310) (lf 893003) (lf 893003))) (node (node (lf 10805747853) (lf 3219847) (lf 10805747853) (lf 10805747853)) (node (lf 9150449853405433495704) (lf 13825065006) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 941365585509941392) (lf 7674566187574735667212) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2040021) (lf 8560226083593100328986) (lf 2040021) (lf 2040021)))) (node (node (node (lf 598057) (lf 3326217) (lf 7969840206738331500580) (lf 598057)) (node (lf 30239724199971) (lf 1135012668274344000) (lf 30239724199971) (lf 30239724199971)) (node (lf 4362543153) (lf 117660227125306) (lf 4362543153) (lf 4362543153)) (node (lf 122610379350219) (lf 7674593210272011567118) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 5435957261) (lf 3473717) (lf 8560181059691454447664) (lf 5435957261)) (node (lf 103915728511117) (lf 102265185058862) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646665) (lf 126458065109076) (lf 1646665) (lf 1646665)) (node (lf 128108474179749) (lf 7674674278363839266836) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5972893719) (lf 3539291) (lf 8191291225207982391364) (lf 5972893719)) (node (lf 31339772796967) (lf 17046945918) (lf 31339772796967) (lf 31339772796967)) (node (lf 8707854107422429315212) (lf 972878682836893752) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 8191183113528157863958) (lf 1941613) (lf 1941613))) (node (node (lf 88521357615255) (lf 1294469) (lf 88521357615255) (lf 88521357615255)) (node (lf 1548349) (lf 17046683694) (lf 1548349) (lf 1548349)) (node (lf 12544200348022960848916) (lf 6936768482219049484300) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986798647) (lf 7674593220167616217120) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 1138821) (lf 2072701) (lf 7010609512704666730528) (lf 1138821)) (node (lf 7010483411371519295630) (lf 116557292929070) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980091067) (lf 8412679166894570913844) (lf 16980091067) (lf 16980091067)) (node (lf 52232641372183) (lf 7674728317161321299980) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 2885787659) (lf 3211543) (lf 7674674288259443916838) (lf 2885787659)) (node (lf 3825541157) (lf 119855693824090) (lf 3825541157) (lf 3825541157)) (node (lf 4765294659) (lf 9298086860234290741312) (lf 4765294659) (lf 4765294659)) (node (lf 139103053717709) (lf 8560172033800502018062) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 1812127763) (lf 3547567) (lf 7969885253729721565240) (lf 1812127763)) (node (lf 91277957943850287122137102) (lf 1116991674238566452) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15638143177) (lf 139652607492186) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 8560181044298291658772) (lf 1908841) (lf 1908841))) (node (node (lf 50031738707979) (lf 3178857) (lf 50031738707979) (lf 50031738707979)) (node (lf 104465886920854) (lf 116559775957036) (lf 104465886920854) (lf 104465886920854)) (node (lf 131405666967695) (lf 7674485122781442850828) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523751535) (lf 8191291199919214952470) (lf 8523751535) (lf 8523751535)))) (node (node (node (lf 172037) (lf 8523849849) (lf 8117450185926272122912) (lf 172037)) (node (lf 106113677910161) (lf 100063074762759) (lf 106113677910161) (lf 106113677910161)) (node (lf 34638576148527) (lf 105565330604086) (lf 34638576148527) (lf 34638576148527)) (node (lf 103972048106303450790821912) (lf 8559955861018387841038) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 9887797121270329483268) (lf 3359011) (lf 8191291208715307974694) (lf 9887797121270329483268)) (node (lf 1400875) (lf 17046683655) (lf 1400875) (lf 1400875)) (node (lf 97926681115943859833552900) (lf 9371900864724097204300) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 122610245099679) (lf 6051252713483388846100) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 117110136283283) (lf 3440973) (lf 7674737350748855124028) (lf 117110136283283)) (node (lf 106114751766673) (lf 927853684028194892) (lf 106114751766673) (lf 106114751766673)) (node (lf 1679437) (lf 139654889193596) (lf 1679437) (lf 1679437)) (node (lf 136904835916005) (lf 7674566193072293806102) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 120409073901723) (lf 3482023) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288719529) (lf 1144014369366392878) (lf 106115288719529) (lf 106115288719529)) (node (lf 44535523155985) (lf 6936651388628737638412) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584161873) (lf 8117360110635189665818) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 139271) (lf 3293443) (lf 6936768495413189017636) (lf 139271)) (node (lf 88255274378863047984037892) (lf 918839886025949248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1144019321196298398) (lf 9298194941127789690934) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 52233044189267) (lf 7305631307199385174030) (lf 52233044189267) (lf 52233044189267))) (node (node (lf 711647915559436422) (lf 3457325) (lf 8191201142220318539824) (lf 711647915559436422)) (node (lf 33538124849165) (lf 810742501530304556) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217821732469624815622) (lf 117661569302606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811043) (lf 8117306064141126238228) (lf 811043) (lf 811043))) (node (node (lf 118208171532435) (lf 3473751) (lf 8117504245614475083838) (lf 118208171532435)) (node (lf 33538661720085) (lf 14362591318) (lf 33538661720085) (lf 33538661720085)) (node (lf 112713566560397) (lf 792721501991600160) (lf 112713566560397) (lf 112713566560397)) (node (lf 909355) (lf 6789194535126662774806) (lf 909355) (lf 909355))) (node (node (lf 14832377997) (lf 3441021) (lf 14832377997) (lf 14832377997)) (node (lf 32439015923739) (lf 1135023662652096558) (lf 32439015923739) (lf 32439015923739)) (node (lf 5839167571) (lf 6789140486433576091660) (lf 5839167571) (lf 5839167571)) (node (lf 2072757) (lf 6493992592248802672672) (lf 2072757) (lf 2072757)))) (node (node (node (lf 1384583) (lf 3260685) (lf 8117423166527531106340) (lf 1384583)) (node (lf 88859811120682653817520134) (lf 1135019265209892940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691421873) (lf 126456320278586) (lf 106115691421873) (lf 106115691421873)) (node (lf 122060556427466) (lf 7231916388498450808846) (lf 122060556427466) (lf 122060556427466))) (node (node (lf 9731956877) (lf 3473719) (lf 8117540266714912718896) (lf 9731956877)) (node (lf 130303739076749) (lf 117658348077102) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028807) (lf 139652204838996) (lf 7047028807) (lf 7047028807)) (node (lf 1062977070777794724) (lf 7010609506107596963860) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 3825475609) (lf 3162463) (lf 8117504250012521594950) (lf 3825475609)) (node (lf 65425170178103) (lf 1135043456143425656) (lf 65425170178103) (lf 65425170178103)) (node (lf 52232238784583) (lf 936852083230507068) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194605) (lf 7305757412386998288406) (lf 7584194605) (lf 7584194605))) (node (node (lf 88521357582479) (lf 10604306544) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504365) (lf 138546787516462) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564368581) (lf 8117360102938608271372) (lf 14564368581) (lf 14564368581)) (node (lf 66528440295513) (lf 6936768493214165762080) (lf 66528440295513) (lf 66528440295513)))))) (node (node (node (node (node (lf 548869) (lf 66527500640313) (lf 8117360113933724549152) (lf 548869)) (node (lf 122608365609119) (lf 864785695381127212) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723839311917) (lf 7084387492795500675124) (lf 68723839311917) (lf 68723839311917)) (node (lf 14832803989) (lf 7231952416195958210572) (lf 14832803989) (lf 14832803989))) (node (node (lf 1646725) (lf 3244303) (lf 8191291207615796346916) (lf 1646725)) (node (lf 819747502366670982) (lf 113258624057422) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 106115557171377) (lf 9298185936127558189114) (lf 106115557171377) (lf 106115557171377)) (node (lf 1810525) (lf 7674674275065304383502) (lf 1810525) (lf 1810525))) (node (node (lf 11879456909) (lf 3277113) (lf 7969840217733447778360) (lf 11879456909)) (node (lf 8707709976289488486540) (lf 10604118062) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047094345) (lf 126458199326806) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798918) (lf 8191201126827155750932) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12416393367) (lf 3514795) (lf 8560289163674697580624) (lf 12416393367)) (node (lf 93696104730989123407855654) (lf 98967589650476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232104501263) (lf 936853182742134846) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389500973) (lf 8560136009401529499670) (lf 8389500973) (lf 8389500973)))) (node (node (node (lf 1204359) (lf 16980353213) (lf 8117414157129253093408) (lf 1204359)) (node (lf 8191210140077751713934) (lf 9060614190) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 136351522422836) (lf 12685058221) (lf 12685058221)) (node (lf 119311441649815) (lf 8117504218126684389388) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 13624254603) (lf 3162395) (lf 8117414160427787976742) (lf 13624254603)) (node (lf 11342766245) (lf 15436144742) (lf 11342766245) (lf 11342766245)) (node (lf 13624729795) (lf 126456722931776) (lf 13624729795) (lf 13624729795)) (node (lf 1826911) (lf 8117540248023215046670) (lf 1826911) (lf 1826911))) (node (node (lf 1220629) (lf 3227973) (lf 8560262128882793775160) (lf 1220629)) (node (lf 26941189365777) (lf 1026920781202620470) (lf 26941189365777) (lf 26941189365777)) (node (lf 6107521035) (lf 138553766936676) (lf 6107521035) (lf 6107521035)) (node (lf 62129454243913) (lf 8560280123490093989908) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10671579283) (lf 3342697) (lf 10671579283) (lf 10671579283)) (node (lf 66524816023607) (lf 136350985551916) (lf 66524816023607) (lf 66524816023607)) (node (lf 131405532684431) (lf 6124985642184786214924) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449927727) (lf 8560289131788860375062) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 1351813) (lf 8523751489) (lf 8560181050895361425440) (lf 1351813)) (node (lf 87650737709102135901454371) (lf 954865381221548037) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 106115691405471) (lf 113261912113206) (lf 106115691405471) (lf 106115691405471)) (node (lf 136903762043081) (lf 7305586271203111387150) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 13758734477) (lf 3260709) (lf 7305739412282139934768) (lf 13758734477)) (node (lf 11611234467) (lf 126452763590758) (lf 11611234467) (lf 11611234467)) (node (lf 125908377247941) (lf 126457528238156) (lf 125908377247941) (lf 125908377247941)) (node (lf 122609976598687) (lf 7231844334202947633172) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 1237015) (lf 3457359) (lf 8191291220809935880252) (lf 1237015)) (node (lf 105564995911824) (lf 1144026466142371916) (lf 105564995911824) (lf 105564995911824)) (node (lf 59928820162629) (lf 1144040757645934694) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117020816129425576) (lf 6936714444521079078934) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14832378011) (lf 3506547) (lf 14832378011) (lf 14832378011)) (node (lf 136901614280873) (lf 927847081589604398) (lf 136901614280873) (lf 136901614280873)) (node (lf 101553901283135817486237712) (lf 7010456379322219577356) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 8191201130125690634266) (lf 974947) (lf 974947)))) (node (node (node (lf 335877) (lf 3547567) (lf 6936804524210208047140) (lf 335877)) (node (lf 6641602578041397330052) (lf 1026926277083037760) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356162593) (lf 105565599039546) (lf 35738356162593) (lf 35738356162593)) (node (lf 51133398212635) (lf 8560009904213916385294) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 1187857) (lf 3457327) (lf 7674728336952530599984) (lf 1187857)) (node (lf 97318390292621) (lf 954857689606422572) (lf 97318390292621) (lf 97318390292621)) (node (lf 127007486173379) (lf 136353267253326) (lf 127007486173379) (lf 127007486173379)) (node (lf 13134568226422340206660) (lf 7305703368091958116372) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 7896026202252887867526) (lf 3293529) (lf 8191345265104976052286) (lf 7896026202252887867526)) (node (lf 103916265447573) (lf 119857371545690) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510062301325) (lf 846767996055027750) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958125) (lf 8191147084731138834454) (lf 1958125) (lf 1958125))) (node (node (lf 14832607373) (lf 3408255) (lf 14832607373) (lf 14832607373)) (node (lf 105016045559963) (lf 14630469678) (lf 105016045559963) (lf 105016045559963)) (node (lf 51132995624981) (lf 8191093036038052151308) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147495) (lf 7674584212968361459744) (lf 8121147495) (lf 8121147495))))) (node (node (node (node (lf 155659) (lf 16711884985) (lf 7010591498306157215776) (lf 155659)) (node (lf 105014032031887) (lf 1026915281966759980) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187757) (lf 7600923348458071916596) (lf 106115557187757) (lf 106115557187757)) (node (lf 52232775721043) (lf 7231970430594467725324) (lf 52232775721043) (lf 52232775721043))) (node (node (lf 1384601) (lf 3178773) (lf 6789194543922755797030) (lf 1384601)) (node (lf 1035927981061849222) (lf 1035944471588290644) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7121298999747529801888) (lf 112163071557696) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 68725718556749) (lf 8117414147233648443406) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 14027202705) (lf 3391803) (lf 7674701319752812838968) (lf 14027202705)) (node (lf 26941189316623) (lf 918833290633904180) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564270279) (lf 139652339056726) (lf 14564270279) (lf 14564270279)) (node (lf 131407277777063) (lf 7969849205141493235732) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14563877013) (lf 3506533) (lf 14563877013) (lf 14563877013)) (node (lf 105015777091735) (lf 9297996777246626889772) (lf 105015777091735) (lf 105015777091735)) (node (lf 114912858300615) (lf 1044949469739376720) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906676909) (lf 7674728322658879438870) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1335435) (lf 115457101795695841518534718) (lf 7305766425083811184672) (lf 1335435)) (node (lf 158333969637400) (lf 139646432821255) (lf 158333969637400) (lf 158333969637400)) (node (lf 1564735) (lf 1144013269855240244) (lf 1564735) (lf 1564735)) (node (lf 118761685827734) (lf 8560280119092047478796) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 11476885643) (lf 3326235) (lf 8117423167627042734118) (lf 11476885643)) (node (lf 11879653541) (lf 1106032) (lf 11879653541) (lf 11879653541)) (node (lf 46734412161093) (lf 139650862661696) (lf 46734412161093) (lf 46734412161093)) (node (lf 69825364418639) (lf 6493929535256949604372) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 10182981044251920580612) (lf 3162439) (lf 7969849227131725791292) (lf 10182981044251920580612)) (node (lf 35737416605737) (lf 981886983952089146) (lf 35737416605737) (lf 35737416605737)) (node (lf 13758980235) (lf 138553901154406) (lf 13758980235) (lf 13758980235)) (node (lf 62129454227497) (lf 7674539171474529533974) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12550627475) (lf 3457387) (lf 12550627475) (lf 12550627475)) (node (lf 94298575369917379513745432) (lf 1135001672419770412) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 8781587041621250719886) (lf 7010429357724455305228) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718439) (lf 8191075029336124031002) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 188423) (lf 8121098305) (lf 8117540257918819696672) (lf 188423)) (node (lf 93469629776035) (lf 1026922976333217797) (lf 93469629776035) (lf 93469629776035)) (node (lf 140200686117023) (lf 119858981978166) (lf 140200686117023) (lf 140200686117023)) (node (lf 1117012018962530504) (lf 6493947546356924235790) (lf 1117012018962530504) (lf 1117012018962530504))) (node (node (lf 9961448974183116652550) (lf 3227943) (lf 8560118009296671146032) (lf 9961448974183116652550)) (node (lf 12550758539) (lf 1135033558995271782) (lf 12550758539) (lf 12550758539)) (node (lf 8412670172895966150788) (lf 139651667968076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1004422578034032798) (lf 8117288049742616723476) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 10256777044238889312262) (lf 3260753) (lf 8191345264005464424508) (lf 10256777044238889312262)) (node (lf 3557187619) (lf 1135020366399242318) (lf 3557187619) (lf 3557187619)) (node (lf 59928551661581) (lf 846754801915494414) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117020815994978472) (lf 8191093041535610290198) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 12684845197) (lf 3449251) (lf 12684845197) (lf 12684845197)) (node (lf 9150449853405433594024) (lf 13690830894) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 114912858316945) (lf 6493974566855176880140) (lf 114912858316945) (lf 114912858316945)) (node (lf 13651140118577370775602) (lf 8117459189826991996954) (lf 13651140118577370775602) (lf 13651140118577370775602)))) (node (node (node (lf 598033) (lf 3227913) (lf 8560118002699601379364) (lf 598033)) (node (lf 8412526040113757855876) (lf 105562176880704) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738221944865) (lf 9371864826031473524794) (lf 35738221944865) (lf 35738221944865)) (node (lf 104576584825608357357895706) (lf 6494001589552452780046) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 5435957263) (lf 3309873) (lf 7674737344151785357360) (lf 5435957263)) (node (lf 103915728511141) (lf 1026915283644481580) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486466154191170060422) (lf 117661971955796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307766132901) (lf 8560081965106489327636) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1677910037) (lf 3440987) (lf 8191246189211708604484) (lf 1677910037)) (node (lf 12148056213) (lf 1294448) (lf 12148056213) (lf 12148056213)) (node (lf 8117504253868195217548) (lf 936845487771353136) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958059) (lf 7305739397988488773654) (lf 1958059) (lf 1958059))) (node (node (lf 990895282853200012) (lf 3309953) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 855787295844155546) (lf 917550) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 51132995510293) (lf 7674593209172499939340) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800663) (lf 6494001599448057430048) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 548883) (lf 1040507) (lf 8117396142730743578656) (lf 548883)) (node (lf 122606218043535) (lf 1135001673023848492) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685107381) (lf 113261777895476) (lf 12685107381) (lf 12685107381)) (node (lf 52232775720983) (lf 7674701295563557027852) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 1138699) (lf 3293461) (lf 7674638259462424887334) (lf 1138699)) (node (lf 3825541159) (lf 117655261069319) (lf 3825541159) (lf 3825541159)) (node (lf 869299194036617376) (lf 9371864829330008408128) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 139103053766861) (lf 7305793436785970806798) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 1812111379) (lf 3522875) (lf 7674728341350577111096) (lf 1812111379)) (node (lf 61026049777679) (lf 12080889908) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638012101) (lf 14630649946) (lf 15638012101) (lf 15638012101)) (node (lf 130857454854310) (lf 7305793440084505690132) (lf 130857454854310) (lf 130857454854310))) (node (node (lf 7969822190145161576596) (lf 3424615) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 104465954168982) (lf 105564659515436) (lf 104465954168982) (lf 104465954168982)) (node (lf 114912858267791) (lf 6051171644292049518604) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135037413527748780) (lf 8117459187627968741398) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 1597603) (lf 17114579134) (lf 7305793446681575456800) (lf 1597603)) (node (lf 10805829785) (lf 12214902838) (lf 10805829785) (lf 10805829785)) (node (lf 35738356211759) (lf 9371783759039157452854) (lf 35738356211759) (lf 35738356211759)) (node (lf 12691900403601495457864) (lf 7231790287708884205582) (lf 12691900403601495457864) (lf 12691900403601495457864))) (node (node (lf 9887797105876965343236) (lf 3277089) (lf 7969876236634862157862) (lf 9887797105876965343236)) (node (lf 15637815465) (lf 16912523388) (lf 15637815465) (lf 15637815465)) (node (lf 97926090784102505085681668) (lf 1144019866925006912) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1576329145188270158) (lf 8559964871516177481748) (lf 1576329145188270158) (lf 1576329145188270158))) (node (node (lf 10268876947) (lf 3293511) (lf 7969876248729490063420) (lf 10268876947)) (node (lf 91880723694654925561987088) (lf 12886196288) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698504387) (lf 17046683760) (lf 14698504387) (lf 14698504387)) (node (lf 108807751456828358694338600) (lf 6493974572352735019030) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14698373275) (lf 3375473) (lf 14698373275) (lf 14698373275)) (node (lf 94300641436780481642561560) (lf 12080021550) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1712209) (lf 8559955859918876213260) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 6936768489915630878746) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1237127) (lf 3195139) (lf 7231871364596804927524) (lf 1237127)) (node (lf 55528894308389) (lf 1116994971229945914) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200551833759) (lf 136351656640566) (lf 140200551833759) (lf 140200551833759)) (node (lf 1117012018962432152) (lf 6493974567954688507918) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 9961593105863866925062) (lf 3375405) (lf 7674692308155511570480) (lf 9961593105863866925062)) (node (lf 33538393350181) (lf 1135043454465704056) (lf 33538393350181) (lf 33538393350181)) (node (lf 56630687948871) (lf 9372062994310682837068) (lf 56630687948871) (lf 56630687948871)) (node (lf 827491) (lf 6936714443421567451156) (lf 827491) (lf 827491))) (node (node (lf 118207768879251) (lf 3473749) (lf 7969876249829001691198) (lf 118207768879251)) (node (lf 33538930286629) (lf 1035944473131794516) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510062301387) (lf 846759199962005526) (lf 121510062301387) (lf 121510062301387)) (node (lf 892971) (lf 7305658333195195957270) (lf 892971) (lf 892971))) (node (node (lf 12684894357) (lf 3375485) (lf 12684894357) (lf 12684894357)) (node (lf 9150449853405299277976) (lf 1135020364117164078) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 114912791199888) (lf 8117288045344570212364) (lf 114912791199888) (lf 114912791199888)) (node (lf 2039989) (lf 8117540254620284813338) (lf 2039989) (lf 2039989)))) (node (node (node (lf 79791760605869320014184452) (lf 3178765) (lf 8117414159328276348964) (lf 79791760605869320014184452)) (node (lf 56628540203047) (lf 13691297868) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362543137) (lf 119859250413626) (lf 4362543137) (lf 4362543137)) (node (lf 122610379350171) (lf 8117315068041846112270) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 3288604689) (lf 3522869) (lf 8117504237917893689392) (lf 3288604689)) (node (lf 130304812916909) (lf 112160789856302) (lf 130304812916909) (lf 130304812916909)) (node (lf 4899528773) (lf 14227996756) (lf 4899528773) (lf 4899528773)) (node (lf 15906676901) (lf 7969822183543728963604) (lf 15906676901) (lf 15906676901))) (node (node (lf 2214797333) (lf 3195229) (lf 8560226106682844512324) (lf 2214797333)) (node (lf 31339772796951) (lf 125354929684580) (lf 31339772796951) (lf 31339772796951)) (node (lf 8707854109071898083468) (lf 855787289937690684) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194661) (lf 8560117995003019984918) (lf 7584194661) (lf 7584194661))) (node (node (lf 88521357615247) (lf 1294471) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026805) (lf 1035953265466703918) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510599237829) (lf 7231916387398939181068) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986667575) (lf 8191102054232423186464) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1204357) (lf 8389501021) (lf 7231970441589584003104) (lf 1204357)) (node (lf 8191075032088930599054) (lf 1089582) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953559221) (lf 119858847760436) (lf 12953559221) (lf 12953559221)) (node (lf 103367511432038939215151174) (lf 8117450174931155845132) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 1812062219) (lf 3227927) (lf 7969822193439333613606) (lf 1812062219)) (node (lf 7046766629) (lf 15301640197) (lf 7046766629) (lf 7046766629)) (node (lf 5033730115) (lf 116561118134336) (lf 5033730115) (lf 5033730115)) (node (lf 14832804045) (lf 8117459183229922230286) (lf 14832804045) (lf 14832804045))) (node (node (lf 10134659219) (lf 3359043) (lf 8117504242315940200504) (lf 10134659219)) (node (lf 91277957943849737030778894) (lf 1135006072748081204) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1663051) (lf 9372081016405773746266) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 8117504222524730900500) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1270046982567772170) (lf 3211625) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1515577) (lf 117659287601196) (lf 1515577) (lf 1515577)) (node (lf 122609439695047) (lf 8559928838321111941132) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584211023) (lf 8560226081394077073430) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 303109) (lf 8523849841) (lf 8191237162221244547104) (lf 303109)) (node (lf 12953329809) (lf 100064618741814) (lf 12953329809) (lf 12953329809)) (node (lf 69823216705591) (lf 9298023804341949300790) (lf 69823216705591) (lf 69823216705591)) (node (lf 12691900403601495359512) (lf 5903633721598635327502) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 11610988683) (lf 3424547) (lf 8560226090190170095654) (lf 11610988683)) (node (lf 3154485291) (lf 17046757502) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943860034904068) (lf 117661435084876) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 140202699612367) (lf 6493974571253223391252) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 12147957909) (lf 3457357) (lf 7969885255928744820796) (lf 12147957909)) (node (lf 864788446778294416) (lf 954875281792467020) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 51132458688581) (lf 9298194966416557129828) (lf 51132458688581) (lf 51132458688581)) (node (lf 128108608659625) (lf 8117288050842128351254) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 8043618172539877081226) (lf 3359091) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288719513) (lf 918836583665713198) (lf 106115288719513) (lf 106115288719513)) (node (lf 62127843434569) (lf 7674521151578461880332) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584161841) (lf 8191147086930162090010) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 204807) (lf 3326211) (lf 7305703376888051138596) (lf 204807)) (node (lf 88255274414891845003001860) (lf 954868683044978752) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 1135007169977909302) (lf 1581121) (lf 1581121)) (node (lf 52233044189259) (lf 7674566188674247294990) (lf 52233044189259) (lf 52233044189259))) (node (node (lf 7600770206283894702214) (lf 3522861) (lf 8560136023695180660784) (lf 7600770206283894702214)) (node (lf 90673421238059478307651620) (lf 819749700785061932) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217821735768226848774) (lf 119860592590926) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876069) (lf 8560027921910960783380) (lf 1876069) (lf 1876069))) (node (node (lf 118209782145171) (lf 3178841) (lf 8560226103384309628990) (lf 118209782145171)) (node (lf 11363464596172608782372) (lf 117658348290134) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 121510062301381) (lf 828750299010629664) (lf 121510062301381) (lf 121510062301381)) (node (lf 811083) (lf 6936768487716607623190) (lf 811083) (lf 811083))) (node (node (lf 14832607393) (lf 3473789) (lf 14832607393) (lf 14832607393)) (node (lf 94905178124558541550665770) (lf 1144030862041055278) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6107603027) (lf 6936714439023520940044) (lf 6107603027) (lf 6107603027)) (node (lf 1876181) (lf 6789140497428692369440) (lf 1876181) (lf 1876181)))) (node (node (node (lf 1646727) (lf 3293453) (lf 8191210142822503530532) (lf 1646727)) (node (lf 88859811120685952419553286) (lf 1144026463994478597) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 106115691421857) (lf 12483166266) (lf 106115691421857) (lf 106115691421857)) (node (lf 122060556427418) (lf 7674638246268285353998) (lf 122060556427418) (lf 122060556427418))) (node (node (lf 10805715087) (lf 3522871) (lf 8191345257408394657840) (lf 10805715087)) (node (lf 130304812884109) (lf 119857371365422) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436416069) (lf 1144030862041284692) (lf 5436416069) (lf 5436416069)) (node (lf 1892455) (lf 7231970434992514236436) (lf 1892455) (lf 1892455))) (node (node (lf 5972959257) (lf 3244383) (lf 8560226107782356140102) (lf 5972959257)) (node (lf 31339772698647) (lf 11543101484) (lf 31339772698647) (lf 31339772698647)) (node (lf 44535523106831) (lf 972880880249536572) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501029) (lf 7674692293861860409366) (lf 8389501029) (lf 8389501029))) (node (node (lf 105014166282391) (lf 136350046150776) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570860085) (lf 139646433361966) (lf 68723570860085) (lf 68723570860085)) (node (lf 119311307415701) (lf 8191147079233580695564) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528440295481) (lf 7231916398394055458848) (lf 66528440295481) (lf 66528440295481)))))) (node (node (node (node (node (lf 90119) (lf 13872496543862660726840) (lf 8191147090228696973344) (lf 90119)) (node (lf 87421577519247) (lf 918828887084204039) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810925) (lf 102266661453876) (lf 68723570810925) (lf 68723570810925)) (node (lf 14295802005) (lf 7674674273965792755724) (lf 14295802005) (lf 14295802005))) (node (node (lf 1253521) (lf 3260687) (lf 8560226089090658467876) (lf 1253521)) (node (lf 1035920284480454790) (lf 113258758275150) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115557171361) (lf 1135009369001164858) (lf 106115557171361) (lf 106115557171361)) (node (lf 51133398294605) (lf 8191183109130111352846) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 14026940557) (lf 3309881) (lf 8117414170323392626744) (lf 14026940557)) (node (lf 8707709974640019669132) (lf 138549069316142) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047159881) (lf 14362214486) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798886) (lf 8560136008302017871892) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14563877015) (lf 3375461) (lf 8191345279398627213400) (lf 14563877015)) (node (lf 93696104730989123407855638) (lf 9371756731943835041836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 100949364644900102929465414) (lf 936853184352747582) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315497005) (lf 7674701301061115166742) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1335431) (lf 139104060407996) (lf 8191201133424225517600) (lf 1335431)) (node (lf 1318945) (lf 136348502523950) (lf 1318945) (lf 1318945)) (node (lf 16980091061) (lf 138550545711156) (lf 16980091061) (lf 16980091061)) (node (lf 122609976533143) (lf 8191291194421656813580) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 10403045515) (lf 3195163) (lf 8560136018197622521894) (lf 10403045515)) (node (lf 11879653543) (lf 917509) (lf 11879653543) (lf 11879653543)) (node (lf 111063963566275) (lf 12885819456) (lf 111063963566275) (lf 111063963566275)) (node (lf 52232909938767) (lf 8191345238716696985614) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 46732801122323) (lf 3260741) (lf 8191345261806441168952) (lf 46732801122323)) (node (lf 62125695688749) (lf 1035927980457377846) (lf 62125695688749) (lf 62125695688749)) (node (lf 13893214411) (lf 139653278580836) (lf 13893214411) (lf 13893214411)) (node (lf 62129454243881) (lf 8560289130689348747284) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10671579275) (lf 3359083) (lf 10671579275) (lf 10671579275)) (node (lf 35737953542169) (lf 138550008840236) (lf 35737953542169) (lf 35737953542169)) (node (lf 131406606491791) (lf 6493920523659648335884) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523735119) (lf 6493974574551758274586) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 1613957) (lf 8389599345) (lf 8117504229121800667168) (lf 1613957)) (node (lf 11208532131) (lf 12482723845) (lf 11208532131) (lf 11208532131)) (node (lf 140200686117051) (lf 116560447045686) (lf 140200686117051) (lf 140200686117051)) (node (lf 136903762043033) (lf 7674521152677973508110) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 7527046280383705464964) (lf 3309861) (lf 7674674293757002055728) (lf 7527046280383705464964)) (node (lf 12550774955) (lf 126451354222599) (lf 12550774955) (lf 12550774955)) (node (lf 7822338331541218279556) (lf 13691125836) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140202699579551) (lf 7305631310497920057364) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 10256632912558071889926) (lf 3178833) (lf 8560226102284798001212) (lf 10256632912558071889926)) (node (lf 864788446778294416) (lf 13825720398) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 44535388872717) (lf 9298276032309361573990) (lf 44535388872717) (lf 44535388872717)) (node (lf 1049465172316979368) (lf 7231862349700968775702) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10403094669) (lf 3539315) (lf 10403094669) (lf 10403094669)) (node (lf 136902151184553) (lf 12885426222) (lf 136902151184553) (lf 136902151184553)) (node (lf 12396716465226540187664) (lf 7674539165976971395084) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 811091) (lf 8117423161029972967450) (lf 811091) (lf 811091)))) (node (node (node (lf 598021) (lf 3383707) (lf 7231952429390097743908) (lf 598021)) (node (lf 8412490009117514285188) (lf 1035933476337795136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738222010417) (lf 9298023806540972556346) (lf 35738222010417) (lf 35738222010417)) (node (lf 52232909840411) (lf 6493992582353198022670) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1140973581) (lf 3522863) (lf 8117450194722365145136) (lf 1140973581)) (node (lf 103915460059301) (lf 963864888861179948) (lf 103915460059301) (lf 103915460059301)) (node (lf 127008023109831) (lf 138552290541646) (lf 127008023109831) (lf 127008023109831)) (node (lf 13134568226422340206628) (lf 7674638249566820237332) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 7896026205551489900678) (lf 3342681) (lf 8560280146579838173246) (lf 7896026205551489900678)) (node (lf 101716973625493) (lf 1135026963469008986) (lf 101716973625493) (lf 101716973625493)) (node (lf 130306155323533) (lf 846773493613166640) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941707) (lf 8560081966206000955414) (lf 1941707) (lf 1941707))) (node (node (lf 846764701211852940) (lf 3441023) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105015911211163) (lf 1135026961187029038) (lf 105015911211163) (lf 105015911211163)) (node (lf 51133264076869) (lf 6936723446222775697420) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147479) (lf 8117306070738196004896) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 286731) (lf 136904835801273) (lf 7231952427191074488352) (lf 286731)) (node (lf 122606218076303) (lf 1026915279751708679) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953559227) (lf 105565196386356) (lf 12953559227) (lf 12953559227)) (node (lf 48934106587159) (lf 7674692288364302270476) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 1646745) (lf 3195157) (lf 6936768496512700645414) (lf 1646745)) (node (lf 1384489) (lf 1117009264881107028) (lf 1384489) (lf 1384489)) (node (lf 869299194305118384) (lf 8486421113790339317824) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1567303803656110156) (lf 7305766415188206534670) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 7674638256168252850316) (lf 3440955) (lf 8117423177522647384120) (lf 7674638256168252850316)) (node (lf 34637904994319) (lf 927840489888661556) (lf 34637904994319) (lf 34637904994319)) (node (lf 15638012103) (lf 1144031961552912470) (lf 15638012103) (lf 15638012103)) (node (lf 128108608413863) (lf 8117423157731438084116) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12416458905) (lf 3539301) (lf 12416458905) (lf 12416458905)) (node (lf 101717107859607) (lf 9371783753541599313964) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912858300559) (lf 999920070199853148) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484301) (lf 8117450180428713984022) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 1597579) (lf 140203773386943) (lf 7674701306558673305632) (lf 1597579)) (node (lf 158333969637392) (lf 864790093427638324) (lf 158333969637392) (lf 158333969637392)) (node (lf 35738356244535) (lf 9372080995515052818484) (lf 35738356244535) (lf 35738356244535)) (node (lf 122060220711062) (lf 8560289126291302236172) (lf 122060220711062) (lf 122060220711062))) (node (node (lf 13624369291) (lf 3178785) (lf 8191210143922015158310) (lf 13624369291)) (node (lf 12416524453) (lf 16643981317) (lf 12416524453) (lf 12416524453)) (node (lf 55530505183301) (lf 9298185939426093072448) (lf 55530505183301) (lf 55530505183301)) (node (lf 1576312102422495310) (lf 6789077440436839301140) (lf 1576312102422495310) (lf 1576312102422495310))) (node (node (lf 83418980840614172431630340) (lf 3211591) (lf 8117423179721670639676) (lf 83418980840614172431630340)) (node (lf 62125695672361) (lf 12483543098) (lf 62125695672361) (lf 62125695672361)) (node (lf 13893198019) (lf 139653412798566) (lf 13893198019) (lf 13893198019)) (node (lf 66527500738633) (lf 8117261029244364079126) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14698111123) (lf 3506539) (lf 14698111123) (lf 14698111123)) (node (lf 94300641436780481776877592) (lf 1144008871808729132) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 8781650092566125297806) (lf 7231790286609372577804) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911055) (lf 8560009910810986151962) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 319495) (lf 1729451534465302592) (lf 8191345248612301635616) (lf 319495)) (node (lf 1351717) (lf 102263507779642) (lf 1351717) (lf 1351717)) (node (lf 105015911309471) (lf 125356540198966) (lf 105015911309471) (lf 105015911309471)) (node (lf 977398781112287384) (lf 8117261024846317568014) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 9961593089371192508422) (lf 3260711) (lf 7010609521500759752752) (lf 9961593089371192508422)) (node (lf 837764100167843978) (lf 138547391594608) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8412670172896167501956) (lf 8486529206778466173004) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1144036915530088606) (lf 8191075026037589147668) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 10256777044238822162438) (lf 3342673) (lf 8560280145480326545468) (lf 10256777044238822162438)) (node (lf 3959873587) (lf 981901277603250260) (lf 3959873587) (lf 3959873587)) (node (lf 100344827939109294114947140) (lf 936826794463068174) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893027) (lf 8560027923010472411158) (lf 893027) (lf 893027))) (node (node (lf 14832328845) (lf 3473785) (lf 14832328845) (lf 14832328845)) (node (lf 9150449853405433594008) (lf 112157702848558) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 114912791199944) (lf 6789122472035066576908) (lf 114912791199944) (lf 114912791199944)) (node (lf 2072825) (lf 8560181047596826542106) (lf 2072825) (lf 2072825)))) (node (node (node (lf 335897) (lf 3260681) (lf 7231970443788607258660) (lf 335897)) (node (lf 1368103) (lf 1116998269630611520) (lf 1368103) (lf 1368103)) (node (lf 4362575905) (lf 113262180548666) (lf 4362575905) (lf 4362575905)) (node (lf 104576584816600607743361050) (lf 7010510423617259749390) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 2214731789) (lf 3375413) (lf 8117459201921619902512) (lf 2214731789)) (node (lf 97318390243469) (lf 1035922482899238956) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466157489772093574) (lf 119860995244116) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638241477) (lf 7010591491709087449108) (lf 15638241477) (lf 15638241477))) (node (node (lf 2214797335) (lf 3473755) (lf 8560181070686570725444) (lf 2214797335)) (node (lf 846777897163456660) (lf 16644292728) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8707800064226900869260) (lf 846777891659677752) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1663147) (lf 7674674279463350894614) (lf 1663147) (lf 1663147))) (node (node (lf 990895282450497676) (lf 8926396423) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 103366643761306) (lf 16643981358) (lf 103366643761306) (lf 103366643761306)) (node (lf 12544200349672429731908) (lf 8191102043237306908684) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8523800631) (lf 6789149504627947126816) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 548899) (lf 1007707) (lf 8191183119025716002848) (lf 548899)) (node (lf 122608365592727) (lf 1144008872278605868) (lf 122608365592727) (lf 122608365592727)) (node (lf 12685107373) (lf 116560312827956) (lf 12685107373) (lf 12685107373)) (node (lf 48934106488855) (lf 8117423153333391573004) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1006739467) (lf 3326229) (lf 8117360117232259432486) (lf 1006739467)) (node (lf 7046766631) (lf 1117010363385823237) (lf 7046766631) (lf 7046766631)) (node (lf 869298094524989600) (lf 113262583201856) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 14832853197) (lf 7674728318260832927758) (lf 14832853197) (lf 14832853197))) (node (node (lf 3422724115) (lf 3195197) (lf 7969876246530466807864) (lf 3422724115)) (node (lf 91277957943850287122169894) (lf 1035926880945750068) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564335817) (lf 136354072559706) (lf 14564335817) (lf 14564335817)) (node (lf 127558852591782) (lf 8117450179329202356244) (lf 127558852591782) (lf 127558852591782))) (node (node (lf 1269787) (lf 3457383) (lf 1269787) (lf 1269787)) (node (lf 101167352037526) (lf 9298023798844391161900) (lf 101167352037526) (lf 101167352037526)) (node (lf 131406606508239) (lf 6493893502061884063756) (lf 131406606508239) (lf 131406606508239)) (node (lf 1957999) (lf 8191246163922941165590) (lf 1957999) (lf 1957999)))) (node (node (node (lf 7158066364012550996100) (lf 140203706269886) (lf 7674728328156437577760) (lf 7158066364012550996100)) (node (lf 10805829777) (lf 12214919222) (lf 10805829777) (lf 10805829777)) (node (lf 69823350956087) (lf 7527136373262611120182) (lf 69823350956087) (lf 69823350956087)) (node (lf 12691760790363645214744) (lf 7674512145478718750734) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 81000834017446539126980612) (lf 3293473) (lf 7674737338654227218470) (lf 81000834017446539126980612)) (node (lf 15637881001) (lf 16912539772) (lf 15637881001) (lf 15637881001)) (node (lf 97926681079912863791333380) (lf 113263388508236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610245099727) (lf 6493947549655459119124) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 12147925139) (lf 3342663) (lf 8117450201319434911804) (lf 12147925139)) (node (lf 91882494649641645491159056) (lf 1116998271308333120) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698504331) (lf 138555109113976) (lf 14698504331) (lf 14698504331)) (node (lf 108807751488355205487591464) (lf 6789122477532624715798) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 102815008776339) (lf 3408241) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115288719541) (lf 837769590141796398) (lf 106115288719541) (lf 106115288719541)) (node (lf 44535523156041) (lf 5903633720499123699724) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584210993) (lf 7305703371390492999706) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 1368199) (lf 3227907) (lf 7674593222366639472676) (lf 1368199)) (node (lf 55528894341157) (lf 1135009369605242938) (lf 55528894341157) (lf 55528894341157)) (node (lf 864796144299327646) (lf 138550679928886) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1117012018828214424) (lf 6789122473134578204686) (lf 1117012018828214424) (lf 1117012018828214424))) (node (node (lf 113810124972175) (lf 3391789) (lf 7969840213335401267248) (lf 113810124972175)) (node (lf 26941055082509) (lf 1135043454599921784) (lf 26941055082509) (lf 26941055082509)) (node (lf 98530627489893313900199942) (lf 9372081008709192351820) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843875) (lf 7231862348601457147924) (lf 843875) (lf 843875))) (node (node (lf 118208171548823) (lf 3490133) (lf 8117450202418946539582) (lf 118208171548823)) (node (lf 33538930286613) (lf 116558836662356) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912724082829) (lf 936831192509579286) (lf 114912724082829) (lf 114912724082829)) (node (lf 909411) (lf 7674593214670058078230) (lf 909411) (lf 909411))) (node (node (lf 14832378005) (lf 3391869) (lf 14832378005) (lf 14832378005)) (node (lf 1531963) (lf 1144027563506122798) (lf 1531963) (lf 1531963)) (node (lf 114912791167120) (lf 8191075021639542636556) (lf 114912791167120) (lf 114912791167120)) (node (lf 2072805) (lf 8191345245313766752282) (lf 2072805) (lf 2072805)))) (node (node (node (lf 1187975) (lf 3195149) (lf 8560136017098110894116) (lf 1187975)) (node (lf 88858040197222780681601030) (lf 112159112429644) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362477601) (lf 9298140900131284402234) (lf 4362477601) (lf 4362477601)) (node (lf 121510733373595) (lf 6789194530728616263694) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 5436088337) (lf 3408183) (lf 8191291214212866113584) (lf 5436088337)) (node (lf 130304007577741) (lf 113260301500462) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416071) (lf 136353669906516) (lf 5436416071) (lf 5436416071)) (node (lf 130307497435301) (lf 8117396136133673811988) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 3825410069) (lf 3244381) (lf 8191345268403510935620) (lf 3825410069)) (node (lf 34638441930791) (lf 1135033560538775654) (lf 34638441930791) (lf 34638441930791)) (node (lf 1695823) (lf 882808887701962812) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 7010609507207108591638) (lf 8389533805) (lf 8389533805))) (node (node (lf 105014166282395) (lf 125354929872996) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026797) (lf 1135033558256893998) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832836821) (lf 7305703363693911605260) (lf 14832836821) (lf 14832836821)) (node (lf 2039929) (lf 8560036935707285307424) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1335429) (lf 8389500989) (lf 7305757417884556427296) (lf 1335429)) (node (lf 8191210140627843104918) (lf 1105966) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953559213) (lf 125356405981236) (lf 12953559213) (lf 12953559213)) (node (lf 103367511432038389123694614) (lf 8191237151226128269324) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 9597722763) (lf 3277079) (lf 8560118003799113007142) (lf 9597722763)) (node (lf 3825606697) (lf 15301910628) (lf 3825606697) (lf 3825606697)) (node (lf 97322144410151951708749891) (lf 117660629778496) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16980353237) (lf 8560181040999756775438) (lf 16980353237) (lf 16980353237))) (node (node (lf 10403094675) (lf 3490115) (lf 8191291218610912624696) (lf 10403094675)) (node (lf 1450033) (lf 837769596852715574) (lf 1450033) (lf 1450033)) (node (lf 5302231115) (lf 126459138850916) (lf 5302231115) (lf 5302231115)) (node (lf 66527500755045) (lf 8191291198819703324692) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1270064574753816586) (lf 3228009) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 35737953558581) (lf 119858310889516) (lf 35737953558581) (lf 35737953558581)) (node (lf 113813078204559) (lf 5534689831825006821388) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 8117540252421261557782) (lf 7584210991) (lf 7584210991)))) (node (node (node (lf 565253) (lf 8523849793) (lf 8560172043696106668064) (lf 565253)) (node (lf 864779649745617040) (lf 1135007170581987382) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 69823216705583) (lf 9371810780636921724982) (lf 69823216705583) (lf 69823216705583)) (node (lf 12691900403601361141784) (lf 6124994650483552600078) (lf 12691900403601361141784) (lf 12691900403601361141784))) (node (node (lf 13758472331) (lf 3178789) (lf 8560262118987189125158) (lf 13758472331)) (node (lf 3020251171) (lf 125353251962980) (lf 3020251171) (lf 3020251171)) (node (lf 117111747289283) (lf 119860458373196) (lf 117111747289283) (lf 117111747289283)) (node (lf 122610245034143) (lf 6789122476433113088020) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 14295441557) (lf 3490125) (lf 8117459208518689669180) (lf 14295441557)) (node (lf 105564995944616) (lf 981896879556739148) (lf 105564995944616) (lf 105564995944616)) (node (lf 42336231399437) (lf 1144039658134306916) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915977) (lf 8191075027137100775446) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10805797013) (lf 3391859) (lf 10805797013) (lf 10805797013)) (node (lf 136902151184567) (lf 12482723886) (lf 136902151184567) (lf 136902151184567)) (node (lf 62127843434513) (lf 8191029985643268849676) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 8560081968405024210970) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 598023) (lf 3416479) (lf 7674638258362913259556) (lf 598023)) (node (lf 125905692565667) (lf 12885426181) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356228145) (lf 1144014369366868022) (lf 35738356228145) (lf 35738356228145)) (node (lf 52233044189211) (lf 7969714093854136991758) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 927820697673220230) (lf 3359023) (lf 8117423173124600873008) (lf 927820697673220230)) (node (lf 90673421238059478307651596) (lf 837764099294576684) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821735768159698950) (lf 125358150811726) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930430971941) (lf 6789194534027151147028) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 118209782210711) (lf 3211609) (lf 8117540274411494113342) (lf 118209782210711)) (node (lf 11363464596172608782356) (lf 14631026778) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 130306155323589) (lf 846764697520144416) (lf 130306155323589) (lf 130306155323589)) (node (lf 811051) (lf 7010555464011580047382) (lf 811051) (lf 811051))) (node (node (lf 12684796045) (lf 3506557) (lf 12684796045) (lf 12684796045)) (node (lf 94905178124558541550600218) (lf 14362001454) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6107619411) (lf 7010501415318493364236) (lf 6107619411) (lf 6107619411)) (node (lf 1876149) (lf 6936714450018637217824) (lf 1876149) (lf 1876149)))) (node (node (node (lf 1187973) (lf 3326221) (lf 8560145024297365651492) (lf 1187973)) (node (lf 88859811120685952352403462) (lf 1144026463994478599) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691389105) (lf 136351925076026) (lf 106115691389105) (lf 106115691389105)) (node (lf 999920078253801626) (lf 7969786151448175050766) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 11879456911) (lf 3178809) (lf 8560280138883256778800) (lf 11879456911)) (node (lf 6936768500368374268044) (lf 1294382) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973286981) (lf 9372081013107238862932) (lf 5973286981) (lf 5973286981)) (node (lf 65427989127239) (lf 7674692292762348781588) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 5973155865) (lf 3277151) (lf 8191345269503022563398) (lf 5973155865)) (node (lf 65424767508503) (lf 1135001672419229740) (lf 65424767508503) (lf 65424767508503)) (node (lf 61029271347279) (lf 990895278759051324) (lf 61029271347279) (lf 61029271347279)) (node (lf 7315693645) (lf 7969840199041750106134) (lf 7315693645) (lf 7315693645))) (node (node (lf 122606352326807) (lf 138549069389948) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570860077) (lf 1144052852273938478) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564368533) (lf 8560081960708442816524) (lf 14564368533) (lf 14564368533)) (node (lf 8121032793) (lf 7305703374689027883040) (lf 8121032793) (lf 8121032793)))))))
set_option maxRecDepth 524288 in
private def p41164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ae227922aa5d7205c40a8d1ca5d3339c3568d0a9fcf40ec3708fe6a5cf339c3558d18a5cb064c1e552e39fd23b3c1ac90169d8f3b24718857d1d8d4b8603d802704d14b7e02a805707354b7636b87a50fe609d4383490b82ee47c2433c86712154b6e90c8316a5b31df436a8813130e23bc4ea86e906c217b441152d78b1a477296ac8f311b726ec46d52d38a46462a8c9c2c323254b4618f8316928b26ec4a252c784ae4b1a967c34b06b94b3640c82c308760f72965c35d1317262c4dd88f2a5930b041fb924ea58f1b543c08323057a100437382dd258b26244e688d8a587239448851a9a3521f32960c45513fd486e3d287f304ea486c18d48df93c6237a94cd29900e94afe03a929901754af61df844307254aee1df844907254ae61df844909294ade3b68302a56b26ec4c548818096274444080cea56722d411852b18b8e08c44a689b3116921b64e4886d00e922e64a7822b123222e2932c5c724ca01d2934c07524d20962957c989139a276a956c18501254aae310862504454aa693e863ca54f257444cc9d1113149ce0c79272937f27644df87cca54b30145c483fd170530161ff840718094a8e115927ba4f62272950c95f111f274c447529f9a361a2c666496192c2272494b529d87fa2e2a5c3cb8707fa2e3a94dc4ff0c7d4a6693b886aa52f22cc119529599de1a3465f52938d161a2465c52918226052266dccdb19d21a9c6864cdb8d521aac66d528f9a3633743568d00a51b32843448c9ca5173464665868719f14a260c38160a50f34ec43bcd190d52342a0d1c1a310ed300e1a5834f180523e64e688f8938327344e087cca50b27244b05283915e4a064e88880a4ff08ac93ec96124f727244595279916608aa908c7f10c3a48443824949929249de4e98876a4eb0644939c109012549c60858092a4df21dc4e9889a9543013444d8148953f2a7c5508092a4db11dc118526b80ea096c934c8c110d5499e8ca88f690df01d44378962a4cb21b44e4894a9187272446152638202024a930c1930125497e1628036a31f06a420b918ea4bb245448d8972a4b71eb44195259821208fa4acc9cd12b126a63ce85b90ec626a42c35257821a024a92ac91b1229494e47d89979376265a902c763240a2442901c819087a480a928c5d513a9493e40c842f2405484e36b9212a49b1354382524b88860fc2924c5150125490692083eea347468c4135247915e22964e888a4a48b22d4921c86f00e949063b78680a47f22cc481c9c9120548f6207923a935326a44ec8940920f260448349d78e1e1d22433c86711a926b64d6876290bf217c4eb523b8352194291bc793246d48e61638417246f0314182496993c625a291ac41b24671e3c3508826a46304840b44651889e0faa326c64d011e19421a1c45310710cfe1a18089067d48be2298834a45b06ec90f522b82be0e6a299c5330a5e00da384c6d70e1148a63d784e70e31489e293890c934f219c4d38762a44b1d8c18b89a913b223824b8c76313aa278c4d3486390c625c2911c0c5060d25ae4ec896aa44314b42948036a43f1aec341493d937624f2486c79323a1239e2ee86870cd121860af83948b071b5c486891110be21844708993135a0c7438485830ec5219643288e6a43b119c1c2521b8e0e48664718995939a265290bc2c3062d485615e8327062d0f3e1e78762a42713543845211932e26ec4ad520f8eda483622183e8a41704141a25209905a47dc18b52078ec625bc902c9bb1359480e1a783dca4030b0c1a783e2a3ff1aec0af862ea3fb1f043dd9100a3f725a44f189d491cb26ec47251f9902a0b0c21f831d105a47de47289bb13d147d608e8142850b015c14251f388be0eb28f8c3b300ea2414437c9b310dd47be25084ea8e1b015c3868286a3db0114152824704d147ae02b82a7050947a60ba8115025608b48f3c88f0347274c45841a1834600340d051e581de08a28f1c7c10b8d47868f08ff9054640228f0c29f054240628efc0430316024a8e2c70f0a1e47128eec7110ee1476e12382670fbe09928ecc24704cd475e1b787d50fbe0ac43a451d580ae0b141435035a06a13dc27a9036a06b410427e9034a3a7474c82284f5207d474e27d8501206916762ce84a509d113c62ce84f0a3a30b1c3b851cf8326146c8e351cd8f5e472e29387709fb33f647fb82911fd53f6614b829d1fb1472602082fb0ace031a8e2c0572389471e02b82a901254716144803509d9470e28591c18b22175a8dfc0590a1e024a8dec7bd0f82412a8ddc3d30faa0f2a460c9d3118146e60c7823f236f12042458487219d24b602b82a705151d4e4e8892c8cdb204c485891310ce218c4ea89710cda1d4c41151b5858e0c1c0e783eea3670f1c1e48092a363146404951af902a1fb42ed91ad8e9e208c4ea8867121626f41ee875f0f991d3e3a7875523571f341ee91a99382273448751a5888a46928d3c0870c9d17564f1890a8b9f173c04585d4a34b0b1c20683eca3231b543c09190a3471da41f451a1913a2724442519f828207aa8cec52b0d011ade35b919b8a6219ea8ccc6b70a621a0a8cbc9e5232b2764486519386960f728c8c2570dd1463e16383eca31b22044e88946879f27644d443cd879e02341e6518b902e177434486688e8b128428487d10fa6132a278c4a509e11d0e3a180910e89) (ReplayFast.packedGroup 6 0x308a9a7c7af269d4e063c29380a71f1e0c663538d885a20d29c5c34926fd4e263c18822a70f1e0c98b5385830205829c1c83b1a61494e9298384a703101c411537f8dae1fcc4e0537d9a624dee41d8d34a6f30b341f65245a48a08a29bbc86d11094dd63d88832a6e71dbc1825371830e059a9b7c8f50f994db629386cca6d70aa4145536990661db41f453678fba14242645365831e0f4a272c4e5006d4d8e04385d8a6c3105c99242f985f21dc29afc18302c118762ed861ca6bb021c32b535b8a564d2a9acc5130ca94d5e29586970d014d5620d83eaa6a702a40715351858e0fa29a7c4e70b514d363d68830a6971e4c0628570a693246c4a5534789661dfc4b792b50dc94d161ce8490a68706d42079240a683255c4ef533f894213a299ec4b30bde153c99dc93d12a9486e2ef863324354ce63d6850d0a361c4a99bc7ad0e321c4c155874ca66b0aac1425333896a24ac03a461d8c661872998c9d10b594cbe43189aaa43712cc90d532d814e036a995c121265306140b053278326195a992c2c707dd4c8e15b874aa6430acc1e5518b8bbe18cc8c5931f8c3a25644b6531d814e038a476c86b11da0cda98dc71f24031dfc900521b8d0e486c473531993ca25ac4735317a3f6208a98ac78510454c4e42a8882a623052c44c885ca4130234323920910214c3e05380dca61b108c413530b86960f8a984c6e5260f17bc982c95713194c0e08080e0a5f31e3c41352bf8c421952948c5df0d1614843345273855a09b2932c5dd249b148c334522386760ce4049521b8bde254c4b6521582420582908c2b524131f443a3520189661b928fcc77d104547ce15a874aa3c71ec441849439286256430e51db81fe03822d5c76b0b5546b625084eca3270f3c4c94c0590a62172473c52111cd160e3d5858293db014493249e380724afa4d4c51f1351276640a920893a7204c8d649d180a64be24e6c6d724211d4602291da8e9f1d443a749c98dae486a4e3c7f12499271614f91f293871ea48fc49bd8a06478a4ddc405180926e640c91929367013494849b1856649ca4d6c79f242926863c99222933f10ec90048e7902e239a1efc81907bd1b9636a86e4825700ec09547058dae1c1212dc03d04b5097601e825c84b300f412c44bb807e12ea25bc03f096d12d601f84b4897300fc25c40b7807202da05cc039017102ce01c80b2816b00e405a40bb807202ea0a5c04d029505260268148829f01340a7414d809a05320a3c04d028d04be01d812e819b012c06640d180960342067c04b019d035602580d481a7012c0694279809e09e213dc04f04f509de027827684ff013c13f4133807604ca25ec03f097909f6027827c826300ec098412d807604b226cc05109b1136e02884da89af014426b44df80a2137a26ec05109b91c1e36b870691af276446b491d93c62472439c9e310e521c64f188709323278c4c8485993662162493c9b3124d233e4d988ce918b26cc462487b936621ea4c2c9b31341221e4d98886929b26cc4a64933936624ca42bc9c910ad24c64e4899e924b272449248cd9392233244ec9c9113922464e488909237272449848fd923623f247ac91b11e9237648d88dc893f261424f4957930a255a49fc985127d26964dd89ac931326ec4dc4245939a0912478c9cd11e1254e4e68952930727344c449199232260a4bcc91912f124ae48c892a934724644d249679232259a4a7c919129d24de48c8936930326044d148ed930223b2468c98111a1231e4c088c6935f26044f6485593a621524bac9d312e9248e4e98922922f274c48b48a793a6229a429c9d110a525ee4e8897a9193274446447cd938e1f324d5c9c50f99247e4e187cc923b26f43e6476393621d8a45ec9af0ec522ee4d58762893f247c24f4873923a127a122c8bd048921c645d824480eb21cc03a486b90e201d2434c86b00e9217643480748033217400c485990b2006242dc85b0031215e42b801890ab215400c530189661dfc2a880b1060e093c3744915922a246c4f5882c87bb20641ee43e390320f8a1f0c81907c1208e4098822905b20544164671902e19c2334c8170cd119ae40b866a8cdf205c33746e78daa1b9a374c6d50dd14bbe02c92eea513015494452398f2648e2386c2a70e194bfe1528284a3eb010c8fa51ef80b247ba918c055246113c602c84f08b3b01642ce51d9854a47628e2c2ab2389472608391c8850f015c143428980ae0a22146c057051913b602c84ec89d7016427544e980b213a2277c05909dd0a2e02b828a84cf011413346958d2a467206fc05301bd038e02980e282c701540b1416580aa05920b4c05502d1059e02a816681c3014c07040db80a6036a06ec05301b9031e02080c68287010c0a1416180aa0582132c04504c909b6022826c84d30114134426b808a09aa264c0470991131e02384c6899b011c26644cb808e132a267c047099d31de4098c76a5d7204c97552e1808a4b823a2c0470e89214e4298018a5fb204497dc7d30c9d499627b9264a5f3036c05492f781561dc25fdc0750256223c4354bad8f7a1f0485e4b7f975a2dfc5e48327172d2dfe195833316fd2eb66598bfb06462eb297ad08f21860df47ae52f3a5e6402c2398ffaa5e711d423b90c2a5e307c40f580a1018d4bbe2c684a509d531de40b881918ed4bb63c0825705b9)) (q (ReplayFast.packedGroup 6 0x554e45795519132051aaa7c3a51801553638f87231a41552e2ea88eeaa931654275554782de0522aa2c927113d550e0c983d4a6131dfc2599308aa831664a03553f930221aaa9ed277016554ee36486c70a2e522c2eb55398a22132aa9bc5112a6b041c2b085d8a913041ca445533820e1742a98c6ad168d54be047808d0e8d54b668b86c116dd54ae28c9529821a175aa93c1b3035e00daa92c7b10d9220e2a91c6a918e5275e28789d690df21bc31b552189f2126c2f584db0c76547e4998962aa3b061c3128164aa37061c312850d0ca5275e15589d6aa3312842655517924e258aa8ac6f90995544e4589511911e04aa8fac18123e9543e12382648e2f0a9c15a8716aa1b0b2c1f453358e324cd4389550b8f260c1aa84c105021a15baa83c1b50d2e4902a82c0fd2659540e3b78682aa03177c33854e38966538aa7fc52b0cf553f60188268a70f4a443459386938f1b5c4e354fb8306058aa7cc7bb0b0d53de2238832a9eb00c414248bf853a22faa79c6b9107153c60c28166a45b139c31441bba45a06ec3b783f0a9df104490648eb850e0e4a19ac0f1066a02cc93b88eaa9db0ccc16e52cf87524b3aa75c9a711a953a64d2891ea6df50041a4936ea9cf4ad44b754e5a9c21542a71c6e50a9e538649f898ca9bf0ac413654dd86922472a6dc4d51399536616083dca9af091c14254d58e521b92a69c191021608faa68c71d0dc9533e1dc8394a99b058c22a8164a9972e6c5cf8689174d53262e785d9020216ca0aac1550c55531e1898276a98b0d6412c54c389ae530649b888aa97f03b405a8879123615f426b54bd805a52ee07e94b983f6036aa5bc1870c4a058aa5ac5eb022604ba2bac7650ed615ba2b6c5750ece15b245cc0f71172170aa59c2cb07dd52c609594af875a52b64838894a95713d424d812d28f212d2a54c5950ba1529e00380b4a94b0614154838f07a1528e1c0870304f5472e26584c70f16472aa50c03901e62172a4fc6eb0abe1322a4ec0ef00720134089949ba84e21a2a4cc7690ede15c2a4ac18f01fa49222a2c5190bb10056039806f00d6526411988b11166223c4919495250a04b42a2863f002a046408b87e7123a12e44c386e6a93301cc037806b12c3258431b549786ce050aa4ac07300de223c491812d002a12d2a38c51b28e1524e49b88a28b6317ac24d84b48b5716ac2d84f9780a201347cb526b8f5a20e261ac439086210d461a48bf809e00f4121926b04f2232445f885d0e56096aa29d453117d52463a5948f811a1952a46c10d0bb1522e0438654a91315942ec5487820e175aa42c5570bb14f1604693c4a907051c0098276a90351e4096547f856a2042586c357161951f60d5867ca8f71d943b58570a8f324ac44b547783221952935c03d0e4a1c749355475812202242eb54738e3a12daa38c80f0e9551be1568306a8db0784183546b89f621b22abc5570ace1dc2a34c29b007a01340b89242a8cf0adc28d880f0e9951960bc81130c2e052aa31c06900d620141d85461a5f61952a2fc16d022604b4a27d44f019d517627985d8a8b70c9c5755459932e247aa2bc0fb28ab027c06f5453919209e29fcc0fb27f151469f5812d289f2244442544d8de6132aa25c1012893165406f5447822604b21b6c2b100620db4a22c6f104d1510e379874ca87301b403984f3287121f6038806d00e60964463889510fa04aca20c00d016550d6038806d001e004ca1a543fa8360962a1ec80f0cad50ee305864ea873132c26386dd0a76096c4618879017550de23983b4a86b02cc9e3d3c7025950ce08a812ca863221c4bf542f80da01cc186809704f202dc93b88caa85b02a406f542b936650a644d9427911e04b2a12c65f281d508e00680b4a843506c099541f84ba507613d88c9117d506e4638894a8330df4121827aa82f12848d6873b0995502e04b940aa82b49dc4415413907632aa9ebc12b27ae0522a08c09701a1502e067940b1105503e08d819f02922274454540d8dde17ec265540ba4ee02d2a04c0990166067c4528874a80f027c07d80dca80b14c435f8682a8070ab4134540186920e7c1ae53ff82de4fac08d8885113a05229fec24304ba09ec36e86fd0e9149260239248a7f71bcc26753f9813e031a9fbccf30d12344a9fac6a91a214fce8d489b898971fa43f38c4aa7e31fd41a789d2a7df046c0a353ed81d603a480053eb813a033a9f4c0f701da39529f3c03b007e00f476b53e5831e08fa9f1c37107a54ef62f4812ca54b21ac4c08738a35b14248d64b81848609624ddd2a513760fe42018b8099674ef465953e18306059a9efc0fd01c14f763d793db85061c629ecc12b27af223c44d53d58f5220b29e9c3591b9d4f4620893cf88860faa9e6c447081e0faa9dac451276a4eda9e5c45107d54f263bf9394a78f21ec44953c5810e0d129e1c5210aa14f066118d2104ae2e8a9dfc12102c54ef69dc8d48a77720fc69a53b9907e34ca9dbc45110654ed63b683f093b31ea44ec53b38f5e139c38953b18f522fb29d7c2570dcd4eb61a489c0a7571d841f153a988860efc9d3c40f09214e961fe89b8a74710349a853a1885a20ca9cfc44708224da29cec34b18454e6e07780baa733095c1ae4bab8efa1e145d553978bba19aa9cac4b30dd1105620a83eaa727217c411458b8a461eac2c553918faa) (q (ReplayFast.packedGroup 6 0xa8c0a383b3120e2282098c1310a36145c86a90dd0f762db2098c1311eba582411c95c921b60814867957706e20de41c090c3211e0aa4b0d864926c9586e3e99476aaef58a47da96092b92436c1018e79013a04c47ae811b0bc250a477081d30bf217f46f990d921a2039c2a595fd281621e42bb889d124a586c0388146a85305b4a149576ab93582411c82372c523ed40988f5d023606442f095c903ae076c7708df302da0264096888d11322294abb89b3033e067430d86a721a61434b1f90cf0402587c73c563f86f20e0421790c3211e29848e355c9ac1208dcb148fb502623d7408d81910bc2436432f95c90082074c770816d2b2204b430d888d21a62264452850d2aee067c04e8e790402433c1bc83812186471c84755c9ac523ed486c865f02623d7408d85e11be607bc04c85fd033e434445488ab0a965724492887b0c3657f4869806d01e6039cb0d90d52c7b165473c4131ac12064409881d30bf217f409c8df321b243440b1854b046e07fc0fd90db1cf258c407390d5281658e628b96358aee175a098d6291f6a58240c885e11dc258d46f9810303b643640988167047e58e4acb93750d021dac29888330da54dd636693750d9d58ee2a194aaac7343647da90db0cfa197c5af563781b639e2098c11503fe07ec11c81fd21b639e4867865f013a067c45488ab1122221c098812d06a201a40bb95db2186423c1c782a9079558d6b1480b10bee07bab19c5170bb158c607385472c5f1604a055629ac1206440e081c5037e37ccb148f5d277f07cc9df56299dc243642f0811302da04b4449887b2c5243540798549016a025404b8e7901fa58b60fa80daac57144c049562983221f4cb0256278aee166473c9625812e039c067561f81ce517ab0ed32d1cf1585605a853b0bb1583e08085d6ac1722c411556098bee582291fc229247e0ecab04c5ff2c1e433c7fd90d92c3a436cb0485e11dc207c40f580412c3e08acac69617115e00347ae9281030e585473c95dd21aa145c08385fb2c164342b0fc0e501ee03a486a8e790a2e58547ae8113025a223444c814706f20e04861908f0326471ab07cffb2c3a436cb0f80e501de03dc0748df321aa39e404f960f03d658541068f5d16b6037430d859521a5583e86d90d9031a071cb078fb50cfa3d7432f8d010c36434cb11c59528a9587e7fd96090bc217fc7fd8ee103d65634b0b81111eba061c1048162ac3b3fecb048ffb2c3e435428b961d01ca03a473c96218b32175ab0ed61f21aa145c86c8ffb0bc208acb0e88af116222cc0c685fd2502248c4ba89030caa4344b10853b0a9637cc0e395331f6a15dc2cc93eb1cf158862f0868f0cb2588425a961b0936164486956218fee145c039850109ea4374869880f0b2213bc86192f30d9a1b2c92d870f0766085c97a561fa1b23fec2f080f7045622c445a8923129a58742fe90d10a8613f4b0d85770b8558767fd8ee103d6585caf18f5cac3712d424c849b21a6586628684e8ac2f044cac65615840e5732b09c5770b2a434c24d96118c36135ab07c11d0426058ab06c2b1237d582e01f88b1111e49dc4579281116604b4af28111001200340898fb52bfa3d746f9805502c608240208093040e433c1478e792bb621b4847850105564372b04c1750bfe3b82b03c2b707a9581628b8654a8d70144a355603803a009404956018036008c04955e38416578aaffd4ad026557f62a580b4abf7145c08585d0abf3128c26455f7937e264c38455f58a2e175aaf9c5170b22188427455f18ad217d426355ef80a2126c99955ed80e60b5ca1a825b1186231443c88930166003409655eb86d6050aaf4c7af0e29579e08385610a8957960ba94328147028c0528770abc7188cae655e18a2e061c311864eabbf1bcc26455dd8b02033aa26c5152899576e18980ccaa1f0a94a8755d98afa033aaebc0890122031c01784c6a93700eca4d55d5807605e4281949aaba7126c38184d8aba3083499655cf812e151c05b55cd830e4efaae5c0410206024a2c7c58f0b361dc2ae4c11b0a960264a07819f00d222ac43d80b4ab8f13d424d84d7096a5716491892eab871ec441c529587ea10c44dc52938d86478a945d293252a4a2a949d293251557063eb86a2ab7f167c2d28770ab7b0454addc5ed295556e610593beab6f185c0a455b5822a0d6409555b385ae02daa21c515288549f6115927d0c6d56c637891ecab5f061c3118162ab5b013c27d870310d6234413d55ab811a024430384cb0066050aad4c0350062132c0478142ab4f022c04484cb2b4b00d413455a382de046c9518146ab4304540bc85e92b3f04b4aced2a10c6d566e0909288ab33168c27451a78116469aacbc44b2b2b1b3c36985310d01564e148824304b956460b6958f822650aaac6c22b23ce04b2ac5c5090b464cfa8d8c10d23615626143802d01bd561e01f84ff24855616288855d0c06131aac1c09d0199560610c89d0a7ff03a49ff557f98ca10f42198c3aaafb1d4c26c557b86ae05dc095557982da55de0898146aaeb145ca46557386b62e02ab8c38f051155be449812caadb03ecab5c09f01b555a60779567813202caab2c18d0bf2195a934c24324d1558e0c9850d0cad558644f8148aabf269448883e0aabb022404383d4aab7023c04883d4aab305249538636aaaf02ccaaac1a30455) (ReplayFast.packedGroup 6 0x547ae807300de044486b86170296228c4b395530bc218dab2fc12d1dc1554e08880151eba0dc403786170296227c49986f520b60a44847829d21ba01cc14780312cbe554c868565f8066597628a86ef0995596e2b4963f1be558d628a84caa5af143c27652a98326146c32a46f586e200547ae806f051e044401892a921ba0da413487d10fba1be486886f50c16052c44f893325ae58d4b29d5630c5d58d630590dd052e423c039828f0c42434caa9c49b09b61bf414352d79146259c305807300de435cb1a90d90bce1ffc31d46f5a55200c4147836904d21be486886dd0fba1bd43e8826521ba0a5c8478371002a3d74039806f0222193486b955321a6051c018828f04d21be486886dd0dea1f4413280730066226c491963521b2179c25e85430a9643546f9850b05d213b496b84e8ac6b2264457889b111e01bc08896351dc217ac096563580de01ac147818b07aa075c22e82291ff5554e24d86170296226c44f8923126612e426d85e70bd61bf486c8ee123aa078418252a986d24aa2a13c193101e146c32952a9851e00c4a22423baaa608a200ac28f04760054861838f211e0a5c14890dd2b2e416a00ac23b002a0a5414d82a3211e416cad890dc84770a3cb2990c3030a58d41e883cb2b8e435ca1390d104764aa411e828f004a00c492490dd053a416c37c8268acb3009400e851124e14aa622e87f700e601bc0358ffb255208ca11dd42721a20a3cb2990c3030a58d4ae390d7079611740908fb500de01ac088860b02ce08ec7fd84930426085c1148e7921b622bc04e9281114a033c353819e8477182c0b396550476434c2849602a84f0a3cb2990c3030a58d4ae390d707a21fdc08e8ee100e601bc2f5863f2ca6430cb1a8185051e047477095c721ae17ac0378111284d595e31d9427a84e257ab2ac60b0c22059c0ff90daaca70a3c01882952ca30a1484755c7901a0f42a88d511125d005608e96350fbe571c86e90c3052a423c3ea83511dc201bc035811102a605641c890cf002a3fec230812b2c9f479c114401585360a3c3a6808b002a592e22e823eac6b571c86e828f2c6a0e3c84795970522416ab1ad635211e0a441b4905aac6b0a3ca7a55c7851e00c414b82a3211e430c1c78284802b1c6c039806f022235a46b3850f0a32146c28a90d321aa435c86885eb025e224c49385b10a86151c86c8df303b600547fd559780620da4a2253658512423a454c5e10bd6131c868425189421424263413183221a141288f5d2bc607fc31181310c9a059c8d3823f101a565c2474251a1a206441288ee1115217b40b681132c8e145c28690d52c76434a128c68521a206440e981bf1be63ed42a5809904a2591c28b850d21aa15b486980f32bb239e41018b4084a3074c6f981bf1f6a026408d90d10a96010c342803f0c16188486984f50936592c73c820304a2145c2b68b4084a303f4868849b09ea37cc0c882510cae17849b295c72c6a4352b25c04d01ce033405a88791236227442b84db029e090413986fd06e20a3484742518fee013401f805301fa080c049823f23660a3c22e90c302e20524450889b120e49dc4918855076a02e425b824104a20d4416886dd04d6416ab23c1310c9d22a6b2388a910f2044c0b68125028a182c4d988a11136241c447812d025617842f485ed21ae43440c880470a26195c3fb964b1cf2014c07e8203012608fc14783c708ba430c1d9835925ea0a9482d564b8c42434cb21964b1f6a07046f980e7016a5764067853b21aa59362bb95faac97590c31090d30a261a140cb819f03de1a1c081964b01da43542b08b410d8a57eab25d5d9019e43542bb96498ac21742b23c11302da224444e812d029217842f485ed0c16435c8689645832250c6289864e8d6703b42c0865f019e50c43595643812e02746f9964183823ed2b14c1031be603f473c8097021643540df961f1f6a21d408d88a5033d587e0eb964121b1563e079854701694d962f093650c1604c486b86170c223d7486d818303fe56e40b18fb5022204747708179025a224c43d958f21b2076c6f980f3013202d42a3860121a1563e9b2860b0262435c30b8f5d0306184486d81ff02c60474770817902221784096889712ce56e40b3805509ee1a143f081ef0c1218fc08187d32b1e200c3ff90c32c0e4372ac7d5970ffe437492483bb05560e4a9b2c5e12c52435cac781311eba188c86d857b26ca587c86c562989ee1784b14964321b2075c0e28ee11f6a5674a19562982e658a47ae56438c6e257c93b888f2c823b84ad0812d1f6a00340e08df301e6152405a564183a606fc6f98fb501e61524b1fc099016958a627b85e100d258a486b81791dc2074c0df81d71be63ed486c8549013202d443c887f250a253c4bc86350b92211c34856298262188c86d857b26ca58a486c53658bc217d40ed90d11be64d94ae356298bc2587eb0f95c98bf64342ac7c5e12b924364b0f90d10bfa3b840b685e12b924364b0f90d10bfa563c770561f89ee126c2a1961f096a15dc2be857b124a39e486d887901fa080c06e9407012a37cc07980b4ab9317840eb85f503b63b848688df302265722b0bc1752c2d587e2a195c68d871b0cae1561b89ee135ab04c16f25460522ae4c16d26ca52aaabbc2b701254d962a4854721b217d48684131ac1204c4b0d464982e2)))) (q (q (ReplayFast.packedGroup 6 0xc4b0591d721aa1464049818702a2054c86b85eb2cfa526c0749636acfb014402790d32cca423a8ebc2891eba3b8407b967921ae061c28d91d6acf303dc0ba81112cf1582e770817528920444045808701ca582c86a91d721ae59e62f5958ca3af3b841448f5d02ea512400a81111012475c2f0949b0caa014431290d2a3af0a247ae880928923b8401d80150062546c32990d30c16188c028959721b62174a2291d70af61d4c37e84dcac170394043808b02ea005408881011cf2012ca4d85e10bd6435cacec8090cad51261448f5d09e65674869965121a213fc86b818726231894a3042899dc20444015828921a6143cb2890d1262213fc27e90d721aa59cc7fd960b289205b427f90d7003a044427e90d50a1e59cc7fd960b237e59ec44d802b006259dc6f991c92cf216342c9877105d259f2b3cc50f0bad59de04b84acac1713f486a806d02da04040838e791be6025cb0584ad80da49dc44780b5095a04b2b39c1910216580a988c28921a65944868850f1dc205b4026803b002a009401896732cee021c072885d10da226443c93112cf23fecae5810b01fa37cc86a8e792b9e0b44b3ec2650fbe099a988c80f26220dc41b483d0acef05b4026803b002a00748df967b113e59dc921567b83223fec0c9967982220514aa381470c160dc48e292f4acef06447fd850f01ee03a486a8e790b2a175ab39d67321ad5126a248e78aceb021cae5810b1be6151c86a56738de20a24869965121a2143c770816d028a0444018826906a252d444688992ce6475c38792f5028d59ce018966f86d209a2b28c031006659ba144cee1006200ccace828921ae5944b38d0d12cdf513437987e104d159b607990d4aca305b40888031093617ac37a94b506a209a436e84b906d6248237ac111111a0dae44c95b6851356741b58ee102da013401d80150062146c37a90d10936598442e82890ea609a43f0836923ae1bf43ea965109b559861b88145004a007401880e52cc2024a144c6dd0936146c1b8816d009a051401d80150062217403a8753125612e42f0966d2cde0a24a1e92f4acdf146c37e873b09b6182c329566d86e20514b30c193050a4bd2acec4f909ea435c37a90d086d73b840b6804d007600541b590d70a361bd4868849b2622430cace966d0c36436cb3780751256598436e84b90bc2193c32681910fee4bcc8f8566180625984134566f8056009400e80e5012606447fd80ef01ee03a46f990d51cf2166406e9533041e14ec2b28fb52b7a4362b36c49b0a36013400a8111004a00740a5889f1266490c26b80e50aee024c0c88ffb01de03a4b31cdf328aa39e2acec49b0a36013400a8111004a0074305814b2b3a226c44f86fd124624cc92184d701ca15dc04981910c8e3fec3a480ef01ee1b746f990d5096e14eca9953118a36013400a81110326203cb0192a901ca182c98856619dc20dac86b86f521a2126c28d816d02221f841b491d70faa1bf4ace96518c161932acec14b12c3524c26d46f580660db62fd944c86d705b408880310066519444d888f06d64344a2686f30bc209a41a8812e86d7519444d888f02da2584a5a86dd06a209a200ac031051e01cc00a8f5d06d6430c14d82a320b6437437a850f0a36145486990d721a20db4770959d06a20e8413486dd12c10db61b590c30546437414d836d20b51bd61b590c30546437414d905b06da1bd2aa2c025003a03ec09a809292c317ac24d94652a8a12e237ac9610de954460c895ca92c300cc1b590c30536416c15190dd12c251348688ee1052a423c00a8f5d00e601bc088835123ae1f5437e870f21a6126cace90d70c9a182ca8884da92c31f8437ac03106d6430c15190dd0536416c147944486d700c4b28803106d61bd414781391dc225848699665211e0a4482d87e12889258637a80151eba0a3cb3083512cd2435c30b828f0dea59a486b836b0bc201cc037806b022225843fb965692c359a486b83d1079a063c22e89611ff559861b585e1002a3d74039806f022204bc44b89672cc24344b3190d70c2e18dab31c51500665032b30c36b0dea00547ae828f2b3a435c3f09668a647203cb35436b86d63b84b31966106a24c8c86980151eba00cc3ea87df2c6a4344ace90d7032659ae28d865686d70dacb30559d8c2e01cc03794b50bd65672b28c6f52ca1545ea8b8636acd3064c40783d0acc34c8c86986f5002a3d74039806f00d60a3c01880332ca2202c1e883cd011e064c0c5818f08ba435c7708ffb0c2e511482d8291211e0a2437e966909965982b34c6dd0dde434424d85eb2ccf136cae284b8aca30a3cb285323a646202cb3156658e1e0a22b31c6f5051e00c4b28d0dd052e5942a89d5130455598686885eb12c14c8eab190d70dea01bc035828f26460f441e6808f0316063c22e8ee11ff6598cb3080151eba0444b3290db0c2a551ab32c03309d215dc00a8f5d00de01ac14781110062566473c8147046222bc94080d304e25942b31c0151eba01bc035860b1366598644c9553915e08ca991c3690fbe416c148829d211e275c86e46f58dea416c148829d211e4374aa9870f0a1e202c99155538dea416c14e90dd1016434c37a905b053a43741b880151eba01cc037828f022200ccaa981930a364aa4305814b113e503449990d10936136c37e87490fba195aaa9d0d306e2) (q (ReplayFast.packedGroup 6 0x16c40888025003a00c42e280e501de598407480931be6051c73c81931136430c447812b06a20d6482d91c904ca0ba42c794548b8b3b840a990dd09f601442d8803b002a1712ab8c5b102a64374770803b002a12f47fd80f728d622cc27d80510222490c449812b06a208cc22e92f3032620341ea45c590ba2264088814706e2014400a815321ba13ec2d88ee10076490c44984bd1ff60444095924506a211741cf92e5218512f62d8815321ba3b8400a8025003a06449fe90d50a0a17147ae804d2ae2434c25e95cb012637cc07280fd294239e4940857d2957025c06744bd8222144c86895c701e637cc25e94aaab8f141401d8015022251aca4d88790bda43640ed81c51be63ed404c958ea957076ca5585ed21b155c62e28f5d009a054c86e93fd21aa14140c885b1002a009400e850d2b96024c6f980e501fa528473c9281012e52b4aee90daa95b14340c8862128c117160c885c521a61bd628693108b8b04847da815321ba4ff486a8505032216c4770803b002a0444012801d006601442e290d10a26572c0498df301ca0264a35949b10f2178405a853b098d171602881211f6a141401d80150b8a37cc04c80f32532563a2e2c1211f6a12f4ade96708b63054c86e8ee1006205ac038817502da05e40bb8ffb1eba435c86181211f6a16c46f980990dea434465c90d30936171486a93fd8a2e59ca65cc50d0c4a275e40686548deb00cc28985fb101a132c32987df02ba571a2e2c5472b1e21e449284b70dba1b84b37905a8b633b840b68f5d02ee430c0bc90d702ea3fec034807102d6054c86e802b004a00c408195cb0a1a144c28b90d321a243540aa84bd0b621d4c4a387bb0b8916c624d95d309b2423c37e9570897b150cb3841558aee15ec2be90db1cf2085406e41539dc200940aa815302ea05e47fd944921ad054e0aa960b02a6416c770803b002a0444012801d0dea12f486b851b0b62024c32a80e501f6041c3058e7921aa1d244d98f5d024218947da90d3013a13dc9bb95d88e93226c447812d0bc2195a2d8c0252892146c00a81110062061c0c990c306b204ac4468893119223142d8874906e20a123a4c1112186005497994b08b63423c97a93fc897b1bd40aa960b1dc20054088801d00664b5c096888d11262324493965d197214eca5690d109fe561c2d884bd096a434c36e80170a1e46fc4eb8749211e1bf413d95d51ff603a407b8e792c464352aeac183031e4bd265ccee12c16055401992d7022218c400a961d21aa575407b8ffb03b6436465c850f0a2a434cb1d90d0997305540ed90d92cf643443048543197158760aa8ee12c1600cc96b965d022204b444980150a32580cb3d90d12b0e5a04b1b961cad03060c0e08122ac3b3fec0f580e9034a5872b1bc02b03b6073c7fd812301d20544b1b567b8066131cb3ac7dd0991597600a811101ca041caea90d4a95b044401992d7025a225c4b3960b002a00942b090d52baa140c07680e501ee39e431b92491ff6182c0c18f5d293b185430b90db2b16434a96bc5e129391bd60aa815320b63b8401986f50bc24b5c86b949d8bd617a486890d90a2a15a426352d78fee005408880252892203c97990c306b204aca5683b48deb1fdc0aa815320b63b8400a8111004a04b444a89070dea435ca24880f25e6430c954c35907691bd60888ee1025a225c4b387f702aa00cc37a90d10a2a18fc31c84f90a06182c86990d525ae158439d84c88deb3b84088812d112e259c3fb929a82ab3b8408880331be6597495490d702f204b444b896702aa1fdc3e987d12c6a4a6c86841559dc2582c6f9965d2552435c0bc967b022204b444980152cea5274b0190d702f203bc07980e71ff6435473c818302aa1bd4869567b802a044427985192cda526ab3ac11102f204b4449960b002a0394a4ed58721a21bbc3a652a9ac1600540888025003a00cc28d8809281a43449548f5d02da04b44468899293a024c32a80e50c16526c27e90d52ce6551c7fd549d82da00540c8967b1ff6434c27a949ca553146cb0580150222009400e818701260394954949b09ea434ca5fc6250ca94aa60908fb50132007428d8025030e024c038817502ee3fec86196732cea03f495490d51cf2182c31290d3093652fa37ac6f51eb9055601580330b2a13a406e820302a912be29d84f30dba12bc26490d0acbb3b8401985e12d02435c2f5965d21a1582e026960b1eb95a062f0815320b63b84019851b2d0243642f6940d21a15a0628d96811eba061cace56818a3600540888031028a05b4b4087f7101e430c1ac812b1126225448383b1076a0dc4b3092f525e65994a34967321a613dc86a568182da146c01d81112cfe3fec077968102560d6499390c2ad03013428d80150066223444988992486195cb3d90d309ea13dc86890d50aba131ab3fc1910cad512628d9510861317ac454856921a10bfe3fb83cc85130bfc3b4830882a73b841448f5d02a63feca24818300661784a2690d10bd6435cacbc8092cd5512677082891eba565cb0581531ff6060ca2480150222009400e9651293643440728093237e146486990d5295603ccb3ec5431be659c60ed90d8ab2f05dcacb90c2ac1700c40198051009e59f4869908f02ba143c38784eca3af0144a4d4153806200ccb388ee105123d740ba9449002a04440158025003a) (ReplayFast.packedGroup 6 0x144c86e90d321a2126c09b81d703a6587c86c8df310f2152449286f5096d0dae27984bd21aa054408e8f5d009a0054019817306d6434c28490d1007e475c305861521b617142d88868a3af04747ae8173124f04440a485e3913616c693b961e86d7054408e8f5d02e612f486a811106d621d4b0f44bd82a2062408e8f5d004a00749fe810b2cb2435c04990d102e613cc28c850b21ba434c30b849b097a24840a985e703ae436225ec151023a3d7408880310ea6226426d814b05ff0dc49b2415382a200c425c86dd0dc2416c09b826882a300540888025003a3b840a990dd0b6212f486b850705fe178c0a88183124e435408596590126434428585eb23ae434a493c2ff02a2060c25e90d71dc2249c2f590d12856014402590d31cf2142407e9602a8573b8417f81211f6a054425e90d7124e178c0a990dd0a0e16c401d8015006621a493b942b0116040c4548df328cb14ecb1f542b9dc200ac17f81211f6a054425e90d7124e17ac86885e921b216c40a990dd0a0e00542f1803b10ba4a040c18025003a024c0ed85091be6434c04c95d913db52e473c492785fe05440c185e302a6437425e90d70a0e16c477080150222009400e949b025a014402580070016224c8698e7910f6249c07e80930a124344ac7967d096905462f182ff02a6437425e90d70b623b847fd815121aa27b4b3c90d093db0444ac6803b002a00aca15808b0a12434c0aa87bb13d950ae2f490d902423ed401988a9061214ec6f9809917f7555405a415185fe04840f38ee105fe178c0a990dd097a435c28385b1002a04440158025003a041c5fd90d10bd6526c028804b21a639e428585950126054406e4bfb9dc2005408880330a221584454949b00a2012ca99963d21a5178e17f84bd21ae3b840198bfb0bd617a486890d90bc63fec07b80ef21aa37cc28883088bc7060cb2c81db0bc5252e07b80e901de435473c894b1be52fee0a990dd097a435c28385b11dc20444096889712ce1ffc31f494b842a550239cc5e10bd617a486890d90a120944184855d0bc759b46f945c98a16165427443758c4e171217fc15321ba12f486b85070b623b8400a811100663d7402682ff21a217aca4d83750c16185430b90db21a617162e2850b21aa03dc07980ed1ff637cc73c85a30406501a1bac5070ffe595a17fcf5d02a6437425e90d70a0e16c477081110e72178c7fd942b0a0e172439c804d06ea0bfa2e4c739009a00ec00a81110a22435407b885d2486491444c889312c611740a5812b0c7a0e7c1a887f72ab6430a1bac5e921b2141c01d8015006622a4184853b0aba37cc86a80ef294251ac921875310f2252c4b180b50b9218f4008872309b50bfe2f490d90bc2141c39c804d00760054088803321a6142412883090aba37cc86a80ef06ea528492190c3248a2264449896308ba052c095863d06e20d4417f4739809a00ec00a81110066182c30a861721b6434c28484e90b8a15dc2c8886d293643544a588a90a76170a2f1c15321ba12f486b85070b623b84088802517f6434c28485e31be6076cae590d9031e17a486188052cad178e5fd90d30a123d74026815321ba12f486b85070b623b8401d8015022200cc1ba90c3031e580c07280fd10d2526c73c92772b8d0dd686985090a0e00ec00a8111006635a46b388052cae17842f188a909961b741ba85e921aa0dfe2ae90d886eb013407994a110d622644c0814b0e6a1ce41ba837d06fe1e64afb4bfb9eba01340a990dd097a435c28385b11dc20054088803317f6519444d8899111e04b42f490d903b637cca5090d50a2215744544bfb9dc2054c86e85b1097a435c7ae804d0a0e00ec00a803106e24d945fd8df329ea39e4ae490d50afa03b426e95d5926e01d2ae4d6812cb153d6018815321ba0dc49b28f5d097a435c28385b11dc20444a7a908f25ea57541c091b7219e0f2c1008351280e04ac2bb888d0ea61372a7ac37129e92fee0188371050a0dc47ae804d02a6437425e90d70a0e16c4770803b002a044484792f52baa0e048db9659079643541a880f317f54d9637e870326c9571e45480970a7602d29bbc7ff0c791bd636e86e104d2416a2e2c4e90b22566486a80ed1cf112f60a990dd0dea435428284bd1ff603dc2e290d30a1a16c4770803b002a00ccae484e90aee582c7ae8121030e3ed4b0195c71cf2012c9bb93eaac1700ec00a80f72ae1572607b86252ae23d72ae3c0fb1ff603dc770803b002a55c47ae812103cd55c60269515a486472645a822a8deb1714869802b28963b8425e8ffb0b8a434c019850d0b62054c86e803b002a0444012801d1cf2012c07486f50126061c0c98f5d21864724325864709d215dca2f90d10a02491442e92431132224c0a3839f0255517e263853b0ac2502c6f951c99ff639e4074804b1dc2064c86181871eba005408891c90bc2526c28095c8a39300cc286803b002a0444326860b2a8e226c44f888f248604ac280835921a2545482d46f58dea3d740838df3012e03a4019850d022247242bb84e90c16551c44d9277016a14ec2e751c9819e517c44285e1113a469c30589b28deb021c37a45c58b62054c86e8ee100760054088805109f655c486a85170b8a3d7409081871f6a580c072810128d6526c73c88850bc24fac2c295e121b517160158ee1097a3fecab890d50a2e))) (q (ReplayFast.packedGroup 6 0xa9497a41238246435c0b9813b026a3fec002808901220444015814b1dc2047c0eb81d31f6a43646f980990292503c44d889f0cbe49dc44390db2c4e174429d87491cf2080c06e414b8246435c0b9813b0222053c096888d1132052a0a7c005012200cc2f585e911520dfc868414b8246435c0b98111029104c6b2583b48247051400280150222053c8618171024611740a592f5055643744008131076a23fc44c8148826300140a2814f02964bd4152905b026a3fec2f18e792c86024404690c302e204441a883591dc2047c09c81d71f6a195c86c940f0292197c3e895ab113e436c44381308297048c22e814f218605c4002808d01220054088814b1142226c483888f07661fdc32b85e10272597a2f1c123026a3fec0028089005608e406d4123829e430c0b881351ff604ec0a28005011a02240488111047e0694b238fb50292226c44f9277110e178c493820321b646dc6f98099281e197c86c81d7024546de09a8ffb028a074c09149279f6a39e4112809d0d8a57ec29d87491be6076c2b0813121b11d2607380b48bc708041028e7921b60274a07865f21b2076c6f980e7016a033c29d964c829f04d47fd813b000a023404480910222053c86791b903ee08041028e790bc605240b68ee1101a04e432b45e3800a02247da809d21b6044444d889f114e221c0cf865f21b2076c6f980e72c72033a0a7c0050552423c157905b04860adc86e813b012200540198381029e2284468827b2946531c37e90d32a9239e20a7c111029d04ee09a8ffb000a044486a813b02da05c40b98ee12186435c154908f0bc61d2449391b70702053a493c80d026e0f323a4c13b02da3b8409a8ffb0bc604441b8814e827704ec7708135124e3fea39ec2e90ee10dae00b825a82770014044813b06d603cc07696628deb15ecb0d436b827601341b589b28b63224c095436b9136227c447803b002a054492190d1000a024408880330a0a13dc86e90d305620adc275905b21861cf41ac96350bc204ba09dc03b009a001400a811100660dac462813b13660544921889b21a2141444790dd05560ac415b908f20b6430c121835904ba04bc36e85e12c6904ee09a8ffb01e637ccb2080ed1cf203cc6f98577026a3fec08881491146246409d820321b659c425ec65f0d5d04ee00280890056036a09ac04d002a00cc0b781351f6a047c770803b0276435407b936524860dae44f89b2827704d47da811f1dc20444aa3813b02a751d4002413b82de044444d888f025a178444c88af113e24cc01d804d000a02340488015006615dc09d8e7901d2517c92190d109fe140486b90dd10121d2209dc16f0b2a434c09d90d109ea12f209dc005012200cc26385611be603bc115413582de0444aa3889b113e223c499813b1cf2054c86a813500da16c42bb85990b2a12f486d90d321a2135c1b58011284a43622d8c005011200ac06f44bd8b32584c86d436b800a0244019855d2b0a131c77085e12bc9054e08880f72c11054601f84fd248504ee074813582225822002c36b1ff6054400290d7031a054c09d8e79023a3d7408881350c16518209ac0e92c1100160a9836b1ff604ec73c8151023a3d7408f8fb5000a04d486942ff8aee13a209ac0e902de0444019822b2c1222bc305928109d215dc9f5400586d63fec09d8e7901d2001486a8151023a3d740b7804d002a0444adb84f9113e490cac3803921a237cc083813482a70dac7fd813b1cf203a400290d502a204747ae816f009a0054088850b0a2e144486990d721a256dcac3889e8277001486a8151020204d486882ff21ae13fc09d8df3097a226c49185b121a6126caa2851903c2437486c85e702a516c62859544897b054400290d502020bfc86b811d1eba0dac7fd816f022200cc0a495b70c16185486990db0a16566209dc151023a3d741b58ffb02de03bc09d822a85ff009400e818d0a2e024a09dc13521a200fc0a8811d1eba0dac7fd816f009a005445988b510da561c27990d7031a580a09ac00521aa054428881352c0500161b58ffb02a204747ae8015022200cc07b93650b6237cc25e803f21a2001407d813b21ae5824305949c8277009400e818d2c55001625e800502764374019815126ca0dac7fd80f7023a3d740b7811f1f6a04440188e790dea434c9fe857d110a246c44e84d905fe051a37ac4bd007e43440a880330a121bd409c84c68deb12f401f90d10a1204440a8811d1eba0dac7fd803326ca03dc0b7853b11721bd4b04542b8a1a024a25ec01502a204747ae836b1ff600cc9b284bca7fb0274aec413b806605449b2836b1ff603dc08e8f5d02de013400a81110276217444c93fd0292434c30595b721ae063428d88090ca904ee0a88031006600fc01e90d120b65134379813b04d14ff62878111002a054408f8fb5023a3d741b58ffb00664d942d88df301ee05bc0128031250222640a3814906e2182cb3284e925ea15dc8ef93eb01f639e29b2c4f326c916c601c84bd81ee05bcab8436b82a200940198189097a43541b596032b9637cc2d893658a0a13f428191d7a1ba4344a0690d68b63047c7da8099007216c237ac5770c1613a22d8c11f1f6a04747ae80fd1cf20394026801503ae587cb1490d910f221d432f886d2502436c0b995d921ae52b4869436b897a43540a8803109e60dac86b851b0a1a) (q (ReplayFast.packedGroup 6 0x50a209ace431ea60c345f2413189fa126c2bd9610824705b4a2340d5ab82133a02dc185071a058200bd243002b258c31e4005802a435c00b860b0b8a001200ac0170c1604d40918f5d023a3b8401d81211f6a001404880150066035402d814f115217a486a853b21b20c246f980f32c7e21e443f886d129e01442e182ff21a5035627c815521a5016e00b813502463d7408e8ee1000a023404480150222016c86980510c22436c096949b112a252c4838ffb2caa07fc1b8823f08ba0eec86183b329621ffc1ac90dd0562416a02dc05b000a04d40918f5d023a3b8400a8111025a526c44b804f12ce423c31f82a90556430c40290dc80b700140918f5d011200ac02d90d501ee03b44f68ffa80b700cc0028091002e182c27481231eba0dd486d860d0c26165473c805b01aa0a941bf40d5802e00cc0918f5d06ea436c309860d00b643740748ffb02423ed404e80050122182c274857709da04d408e8ee1011a0054088905b02620aa414090c302ce20141ac81fd025e433c44688952502241c06a9463086a0ed2098c005012200cc00b860b06fd016e01981231eba04847da809d00b6001404880170c1613b437e84e90aee04d408e8ee1007600540888d691ace0aac15882b7211e416c861824306b204bc3a4888d1126434494088c910a6231406a827b093a564c18a831106e61b8ca744017826a048c7ae811d1dc20014088801721a6055413990dd05620adc098905b2186435c1ac85e3025e225c4b388030c75178e002827321ba0aac847804f002e434c09890d702aa04d40918f5d023a3b8401d81211f6a024400a80330e724b5c45488691be614ec257d2772c7d09ce00b90d302aa04d40918f5d023a3b8401d81211f6a00140488015022200cc13990d7095e43442f182af054a430c8478805009e595c39c88a90bd221a429d90d924ee596a2f1c4af21a209cc86b801721a6055409a81231eba0474770803b02423ed40028091002a00cc82d85e30e7222a42f4853b21b215a46f9963f10f2224443695b5009e430c154908e8bc709cc86b801721a6055409a81231eba047477081112b3d12be0918f5d04e6435c08e8ee10bd6005c8698155026a0444b2b82730ffe435a139c71b002e434c0918f5d023a3b84002808d012200cc65c86252186195427484ed0f5e1c543a287d10faa0a94868905b0dc20d6460d415582463d74002808d0122055486e85070a02435c86886250bf6193a0aac03302463d749b290d500da04d408e8ee102423ed40028089002a044401582ab05620adc847905b21860d6409890d7029e04bc449887b118a2e04ac982d1095e58fc27f8df321a2054e2b080c68263048c7ae8005011a024440494be802f00140488033002e13e427a84fb23ad005e0918f5d023a3b840028155211e0aa486182a520b60d6415590dd026a04847da8091002a00ccada888d1126225c3a988c512ce04c486d815309ba135c00b849b04ba434436e871f0996178431d85fb21ad054e0288005011200ac2bb85851cf209cc06e413182463d7408e8ee1026a00140aa908f054a416c15490c302423ed4ada80890056054c0918f5d023a3b8401d801500a204d4449924312963fec0ff8895120e23144468753000a055484782a921860a9482d835905564374046808909ba135c00b825d0e3e04c20aac051000a022401581551cf2036c139c13502463d7408e8ee1007600540ad81fb1ff654547fd813502463d7408e8ee102423ed4002808d012203dc86a964721ae053c31b92a12bc905560918f5d02423ed404e815504e603a47fd81ff03fa436c86785850626178c06a8017298509ce0918f5d02423ed404e8051026a0474770803b002a21b444293eb2bb61614867821721b505560918f5d000a0224015827302a715dc0aa815321a909ce0918f5d02423ed404e8051026a0474770803b000a02340448091002a04442f180170486135c82d892f126a1d4c48d82af111e241c42e8885218603a40768ffb21aa04b42f0814f21ae08fc32b845d0fee0ecc13980d48bc7014409a81231eba0474770803b02423ed400280150bc6137426b87030936437486882b1056e416c86183590e92490c44995b48e9304d40918f5d023a3b840028089002a044401580ed01ce43546f98561018e04ac168943e8bc7048c7ae81211f6a02740288135023a3b8401d8005012200540888033125e1d4c447885510ba126c07680e721a243546f98561098e1784096413582463d7408e8ee102423ed4002808d01120244015807100d205e40bb90d721860aa465c82b7211e434c86e8703101a1954305815b0c46436c06d8e79013a161406794c109b9048e002808d0122048c305813502e205cc86189d721ad171604680912c8d1686a9f8734826b048c30580050122023409a964721ad0dfe27495e909d904d6091860b000a024401986170c2a434c86d84e90b4213b409a82a9056e1c520a5c5490277025c3a44135a186048c30a90db0c2e434c01980050122182c274859121aa140c00a804d0b8a04d47da811f1dc200ec921889f11260514088814725ea0de415282ab219e416c1b790dd04220d644028b1b296a1d1486841358246185486d861721a600cc00280910c1613a42c890d50a06566473c85770b8a01340a2801502224fac442889d10da051c01e905b055e) (ReplayFast.packedGroup 6 0x195c0498eb10fee203c15a8f691eba0d64a1b453989f63e1427c8f7f00e201cc2798f3903e206340a1865706a21fdc4078f6908ea0ed21b6c0af1ef613ec3778f8481bb224405d40af89e612847fd80af0bc2131c2b0855d1b763e0406e8f2b0a723ac42f48f7f0e8a195c0c881f081bb3fec27984a1015e1784263855d0ac2065c0f784f300da3fec25080af0bc2131c2b08dbb013214ec05a8875250246dc8f7836d1e8a03747bf85071f0a1c3c7a982430b6e224616882d725423d7206ec18d0e8a195a057cffb094201b427980af1e5603747c285071efe57cc7c195351b760264448853b0aba3e0432f80b510fe25e43474891815e3cac2798ffb01ba3e142838f7f2a6a36ec04c807100da09448eb85fd236e3ac44428891286516362fe81ea81bb3fec279858d01ba36ec083964881bb13cc2c691ef0e1e3d4c37e908f048200b42508ffb293e1c2c1b68f4501ba26c43b8853b058a4a847ae82d7285e390c08080de8b1b423c01684f309423feca4f870b015e3cac1b68f4500da15dc2ca858d1c861dc404e82c527d64a844418f5d24ee054c6dd89b10a7656ca0a9c10702a5423e27984a11ff6527c38580af1e560164023807100da423c6dd81070ac2028c12880370ba6044409c85770b2a3ac4a288e42a11f13cc2508ffb293e1c2c0578f2b06da3d14023806d00e6026406e8771136214ec84780b51d6221e443a88cd250246dc99f91ef0dfa1c3c7a9824304f254ac7ae82d71be60c2c2db8e431eee17f408095810c5546de2bb8595019e390a4d8c0af1e5602647fd836d1e8a0164023807100da26c42bb85951c86033c44288832502224493b88af28663ac4059822b05ae3ce47ae8189219f0ad48d849b18b9e3fea06ecffb0aa616342e740afa19e36ec06e8eb10a7246da056c0af015a1dc2390c7dd04a114e627984a11ff60db429c8f7f0a0e3e14a4f870b023e3d1402c80470aa61dc4056803704820b149508f5d05ae181c2dbc4a106da50e47a24539823e17f40c695190fbe050a06ed0cf1b7614e47c285071efe49c47fd836d1e8a0164023807100da13cc2db8f390322176429d80dd10f22244096813300260d647b489b1238e3d747a982d72bda1c84a178e43014e58b206ec13b016a390c04a859503ea03722dbd0cf1b7614e47c285071efe3fec038806d2b1a08ac00688b124ee02d429d85b723ae165472152719ff60db47a2807100da043408581011eba3ce472182d7012e555a29cd0cf024a14e46dd8ffb06da3d142508059008e13cc3859271293e1dc4056803704820b148db855d25423d7416b887d06b23da48dc82b72492063c0f852a1821a253e15a83408cef042c2ec45399ff6128427985530b1a02bc128933f23ae14e433b894ea4e313cc2508ffb0e16433c6dd8047006246dc29d908f24cf154c2af87708e171c2c2c984eaa11f0164038908f112621ec09d8e4302021654a1651b7894213ccb3a8250a1a357b47ae50cf9ff6128402c804700e201b427980a1020e158406384c9038e07043c68eb11e72174c2c9858d0ee20b14ac68111006d3fee25084f31efa140c7bf8505281a3e126f9c06d00e613cc186809d04f2034437e857709d535a61a28f5c8c870b5c43e436d8942190c7be85030a0a3dfc1b68f848c8713cc32186f92a311bdeb078e428c8735a427984a10dee433c6dd80470bc2190c6f9858d098a3fec7c285071efe17f48db8eb09ff70ac47fd87469ad3128427995df24ce35a26f9d0cf09e64cfc8688df323ae18aa868c4f323de190c25086f70aa63fec7c2850721a13fee2508059008e0ac438587710492594401b464389e6128437b90cf005a3fec99f91ef24e20b24182810d055a58043218f7f0c56141c6f98f850aa61c2c3b846f78abe1bdc264527189e64cfc938862b24ce1314a3a8266a4e337cc26287e104d53fee04a90cf1b7601b42bb85951c86033c4428ffb2815499e25090cf1b76011c2798251099217842fe86f71d6246dc8ebc2510bfa17d427985d12373042c0f851b780b201c403685770b2616542c687711c86092404b944f211d433e25084f3219e46dc7be85612ce946de25090cf0a0643462fd8f7ea19f13cc263944d0ac23e142828f7c9ff714ec12884a109e6577c7c285071efe17f475884c90dee178402c804700e222447fd85930b1a1dc4124908fa86604b47958111015a00da7fdc53b04a2128427995df1f0a141c7bf85f50bfa1744085810703e13ed64589277115e4a04481806d012e02cc60d80cc9be713cc25095f32bbe35a67bf85071f0916de04b807100da14ec11588af116222cc94092771206033c05985770b6e3df46b480cd18363d726b4c4f3197304342e84c1b85a201c4039830f061a3ddc7a982d706463d14123950f054a0a141a8837107160eb47b44b1b894256124f6c1010ba1275e022855d02163de428084f51f0a58347bd494f8c124d9c316494b830649c21c4c34f0712499c1ee47058ec21d6c4a289970b0e1eec382492781fe2742454c0e911662214118843901a52286045948a8e931e7c18c4739889e1052371c7cf0c771f6c61245e3908234ca2e2c4432745127695a86e88623110c188437f8eea53421bac0fd261d0dce35c867a862b0edc1ca4311877e0e52184c25720b50bfe26a871f139909ce35d867a82ab1b0441a414f8226))))) (q (q (q (ReplayFast.packedGroup 6 0x35a21b4c26700523de427a8f7b00b214047c284fd1efa01c403685b1008a0ac432188b10c9646fc8d8810b1eba3ce4114845d08e23da41b4955c8c9700a47bc84ff1efe01c4036819303223da406e8f388c87178429c8dbb00e201b493b888f0c8604b416894408c8700a47bc85011f0a16c42f08071111e04cc1a886f129bd16c62f0826700523de42808f8509e63d142d8808d0fba1d322d8c26700523de427f8f7f09ea3dec2808f8509fa3df427986550b623d742dbd52b09ce47ca2d8c5391b7600a47bc84ff1efe14047c2807100da0b5caf6943510fa1b741ac94671ed114e613380af1e5600a47bc84ff1efe13d47bd85011f0a13f47be807100da13cc02081070a72195c8df85e105620adc7a28f69038e3ac42c6888f116207041158f388b1b0d64099453980523de427e8f7d020e13cc2eb80291ef213f47be80af1e56073c7c084ff1efe063475885ed03223ce427a8f7b00e201b42bb85951c8608acac688af001a2202133c26700523de427e8f7d09e61bdc0578f2b0a72073c6dd80291ef214047c284ff1efe203c27e8f7d04ce54ac0e28f391ed23d74239807100da08cc7da88b28a7300a47bc85011f0a13fc7bf880f1ed213f47be82672a563d74239807100da13cc7c094871b76152c2eb810b02023ce472184ad8276068c119426780523de42808f8509fe3dfc0578f2b101e3da427a8f7b09fa3df4038806d0aee165472182671e7211d411888af2502033c00680971b76073c7c081c71d620c062f6958c84cf02bc7958267038a3e02133c0291ef213f47be84f51ef602bc79585951c8615dc03681c11b7604d62a5940a815f00a47bc84ff1efe13d47bd85011f0a13f47be84f3032e02bc7588043031a099c8df82ab056a3d748e08f83095a0c043a085d725de075c2ca8f810cfe197c09a430189e600a47bc84fd1efa13d47bd84ff1efe02bc758818d04ce47047c196052aca182c7c0865f0a7215dc180888b12321aba29cc4f300523de427e8f7d04ce175a256cf3909e600a47bc84fd1efa14047c284f51ef613fc7bf80af1d62063413391c1008646fc15a8f5d056e3da42388197092e175c2ca821d1669099e0578eb1032e00a47bc84ff1efe13d47bd84fd1efa042c08382670c42469c2fc81ec84cf00a47bc84fd1efa042c79c8101020e04347ae80af1d62065c27f8f7f0a023e14279821d04ce3e04ab28477101e125c59a42678d0a07b2057c0af022a00a47bc84fd1efa01c4036810d0216041c0808f5d1e7236ec7219677116249b2057c0291ef214047c284fd1efa01c403680af1e72099c446888f250222c4180952b24da3d72180c0291ef213d47bd84fd1efa01b42ca91b7013a390a133c0af1e7200a47bc84fd1efa13ccaf285ed1f02099ca448dba84cf00a47bc811500e213d47bd84fd1efa01b42798099095a220c13340af80523de427f8f7f09ea3dec27e8f7d09e606441808f810a72390c2ca80af0ba2224c4eb858d1e8914e60148f7909fe3dfc0c884f51ef601642808f8509fa3df403684f3013a14e40499449008a36ec7a2858d111a224c940887b236e02d429d85d08b1b04540148f7909fe3dfc2808f8500e213cc09695b50bc250f47b44539822a00a47bc84f51ef614047c2807105620adc15582b51e8a3da47a98f5d06b2090c2d8809d00ce017c467888710b212646f9430180523de408a84f51ef613f47be807100da13cc2f6812d111a224c94080af1c860274133d1b70bad02be43d80291ef213d47bd84fd1efa01b427985950ba214ecb1f94551b7500a60578f7b09ee3df4180810b00e2099c2f080291e5613e47bf85fd1d620454096889310f601b427995370bb251946dd436da66e1d0a180c02904ce02bc7bd84f91efe17d42c6426789e602bc7bd84fb1f0a13e47bf82671e720644ace426780e2099c1808dbb06da3d7423b91e486db02bc7bd84f71efa0434180822709e600a42ec855d03d90c060578f7b09ee3df4279953484cf02bc7bd84f71efa099ca9b8dba84cf099c458927700523cac0578f7b09ee3df403684f301325852133c8b3120622c493b88af250200a479580af1ef613dc7be806d021a041c0808f5d1b76390cab48c1b2b05037623a823281ab1d943b68300805302bc7bd84fb1f0a13dc7be84f91efe01c403980290bc217f475880d51e8a037415b82ab056a3da47a98f5d06b2090c3218dbb0142054c16894211701037601485e1015e3dec27c8f7f0bfa3ac406a8f4501ba1b7426280af1ef613dc7be807100da13cca9b948d21a236ea06ec0290bc202bc7bd84f91efe17f475880d51e8a13ec7c284f71efa01c403980dd0fee192c4078f6906b204cc44a8907076a1174239846308ea3d747bb8f39021a07dc11f40dd89e602bc7bd84fb0e9a3e1206ac0af1ef613ec7c282b1288613e47bf84fb10123e12014c0af1ef613ec7c284f71efa13e47bf806d09e60354af386f3056251349fd8dbb005200cc01a853b0aba099c16880dd017621e4481853881bb0644085924881ab02bc7bd84f71efa13e47bf84f301ba133c06a8f810fae0db494540d581aa19d49b1862f0c9d0db62ec91a70d6e173a06ecf45015e3dec27b8f7d09e614ec2b0855d06da132c01480331b7602bc7bd84fb1f0a13dc7be84f91efe011c038806d00e613cc06e8879120614e40c8810b037e) (q (ReplayFast.packedGroup 6 0x57de3c686faabe7033caf8d28304552fee04c80ef17f557be22f847120614f669ec8146aa2704540ba9512abdb00ec01f85f2abd71e2c37d49478d6a25ec4a355998dae5662af3c6d70fe253a242dc8d110b5577e3fa89c0a60b4c1437455dd8ef214842ee86d50966572c90389a712aa065c49c95d98be64f0cae9c1250162079aae7c819069e4b243fa91a8ab9712cc36a85210d0e1de495a893d134a48043da854eab93118480255c7932e271aa70d4e1278526ae4ab89aaa59f1e1c1fa825709664b3c4c586e8ab831e8c4d353c38d0e4f0aadbc15f043d56d616083f505ba4b5496755b38ec20f828f9c4b323e55676343959cab5b132c2b654ad91ae52b2814c46708e240a2ad5c08d0e99539625994e523e5567e25991f3260a17caacec7750bba148425994d923e6065c4c6893f12ae15442f980b1024a07ba758ceb12a3d56663f889c0a4330c5c90c8706ab1b1b5c3f294aaab13231c42d55458bba1e7c16188190ef2547c90387c50f925512ac3c7ad0e29561615d89a4aa8b20644b68973138249543af83e2aa83144c263551f8d0e547a88cd5452a824462903c6870a42481aac0c7670ede0c1a668c7790eea3342ab9c5270ae155c601981bc87ef2cc41fb8af0aabf1a1ca7a53ad8fd24eb2aabc105018d481e903951eaaab1e1c4d2554985660cf2aa2d1190bd217b488b55419de2179c77a441388264d421e9c089010e0f4aa81d50307dd424613a90909a8f1ca46a34f0d8bda3c32a9fc0b12959548e36b87f304ea18e2a7ac4b329ea547e2ee951eaa434ad449e9300aa3f148433754d98d0e5362a8cc91d130d53d6a7386e8a9db1d943b5856aa9d7144c26554d98eea1ca42ee84b30a421b94a73866ea9ab1cec38a52f183e2041497844a38946131a2d0c5050b4153460c681428613100418454c790c248ac1548286a98b0d24a5554bf8ed61a0a998c76d0ede4cc2a5ace830b0a43ca88cd1231dee17ac88c54b18bba19baa56c77b05bd52ae40b85dd137d1c264cb870891f70b0c1a78275070a0c5c47288faa947035c2d5549f823a058aa4ed4972a4e19f2a4bc5350cf5525629580c528a31e4c2b952db84ea4b6ca28549185861e94a45c8192abd52161fa8257289e552c967547187ea1dd4a318867289d51ae2008323057a4bb2a33d3b70eda3de2929c27524a6519638f92dca8c7095c16094eca8071e4ca85940306095186413945f8eca20caa2ac327057a53ac16f544987f65122a28c71d25b9513e1a583fb29b11b9e488890f256a23c4373880106b951261a582c107ba244448788db11e2095c976835d063e0e7424754478dae57daa22c10729090c060ba8300a88705d4b3b544189ea57baa1fc2972b5950f60c595eaa87305d4ac654378a16175a8c5c7e7231526a63bc89a88a73140c29c44b58a0e12d21b4c4f906d104d60738134a86b03bcb17542f82365822359c09d0d6550b6a918c74a85305e4a905425856e51c2a10c51b2921505e28885d0a413023c90451e9807647a23a8c2a50ea13dee1a78f7a912b13e444a458d82ee16324a5c0551295504e0bb95b4a7fb03b49fe541181e256caa06c0ed2bb9502e28095d2a7f705ccadb53ed81da573a9f4c2912ae54ef607f9588a77705d4096538381ce502a9b3c2b729294d9614d94c4a67f1454a0b53259086504a97fc84b27754bde41e938290e71b6443942458db60912438c6db10e1127e36c849e937b03e44de4347820a0d1a37bc50f0ded16de15885b6a5df1464a4f470b8a1e1c2a96bc2b128894a860c89604a4e30adcb3452618a2a577a92fc2ab2cc9497628995f097030a445c051f38eea53528f7c18b292d0ee61dc8392938f1e8c4e3441988324c928ecc0e72821475e07693eca38303e49f44bab8eee2eaa4d9c16d1365267e40c899ea36f03fca1651b18a1254628c6c4552a494346284933ea11f142c9774ffb848e4bfa7dac50923dd3dfe02291d89ef70b0421e83dc9ef311441f44f5da44206b41f74f5399ea1dd467887770fae33e27a2c1792b3d06ce062852b0d0215cc3b881af0366130492f4f398852209a11ac237046a024a795c52b0d2e19fa758d25d07c1390e363926a9be70acc9304347855a0bbc1a34dbb855a099231cc9bf11ee0e1231ac63500e218e26b4c50301f2217260dc5170ca5275e103932c9363547c31b48958c2215ec26b48918122023c142803102c9222e121825a91030244045834490fb03fc06f942d25ed1bde38784ea8ddf04042cc864b841e4c3a321c51527f516de37982688b6304540bc93bc8a7316042e144b5854605fc43643698c2218f2005c03f124a21b400584b484cf03fc99640d1a31a170a057c76d0ede16ca014c0af1e5600a47bc84f51ef6016427f8f7f0a023e1427e8f7d00da13cc13385391b7616c41b48eb10086072c0c68f810caa152c2db8f5d0c86024c2eb82ab0aee16547a98e43061a025c09d941501a1190e0148f790b620da475885391b7602bc79581cb1f02152c27e8f7d00e201b408581011e72390caaa813a8b6314e46dd826700523de427f8f7f09fa3df4038806d09e6195c04381911e7216c48f288af11624a0493b86430ba214ec09d80b51c86025406f464380523de427a8f7b09fa3df403685770b2a52ac72145b180523de427f8f7f04ce13cc32b81911e72021c046845d08ee) (ReplayFast.packedGroup 6 0x25bc36b961285ff32dc66182ff1989577668195dd19795aa65f48bcd24362f7ab53cd21198e486c68349cd9a2a344c66e8d0109aa1c8c2ed863313995a9641987b12b9620d2b51cc7d18ea31e46378c6b0bba4934a7391f2ab971a9440c8b5f0bba2db457f82c3168e2da45a0924d2b9625bab4dd18b074a32b4b4e969b19421a64b4fc6c128f95a6e1d2918b2d3a329cb4f923b18ca2f1c161918d192e1e7440c85dd0a465a8464f87e70fb6303c1a5969b29d15a8622a9676ad3f1dd4a33569d874a2cd2b4dc6d528cf1f5c651518ba316519ca6dc5e31a75519e1d2918b1956112c419883524b634cc3cb87b10d4a34b43918ce728ce5a0468585db0c66536aa33d18b074a32acb4d8c81081e519ab4dd18b074a32ac22588330f62496c6968d330e4620d4b4d8d190bba205c69687e50dae339c6138b7106961b1c4df8d0b1326271ab4dd18b074a32ac22583b7083a124411c8b70ad33211c9bd568f8f56147c4d3518ba316211cb47937aac7758ec24851ab9b1246aab47d67b16d9462e8c588470fee4df442383a50896329ab09c5232c25462e42387f72d1e5a649be925b231a462c68a5699ad1e20ec5b99697906620d4b48c7b10d995a3e42387f72d1e59dc9be568f908e2db293dd27b0299527e34b94fea3ff130425347f9a3fe1aec3fc81ab02be527aae0c6d72b8159fe20f9682ac8f103cb235675883a0edc24856738d522d6ab38c1b52cdb103c9e75653aca618aaa81c7291a3d0dce2958372a9e7176c31987e71afa2702a4ac6972929462e6718d071a52148c35384d5231552463ba89a4a77b0a9c9de54858a461b5ca485401854e0d029b7c9930e0d35ce6658ce70b7234ca6aecd7318251fe60af86bb0c550e963fc83a52ce21e442148d5ca59f4b3ca795301835635c220ac4152cd24b3e0d590d78ed6435a6b9cc230b72305220ac4572d010ea62988d72874b0e94a4283a9082a106c21388430fae320c5d48ccd18524b3c6934d738d7e19fa6b8c6bb0cf9105699283a987520e9420d967087530e941f987f908ba1fdc2f09301082a0f341d4842b28021934a818b8b180e31cc61985db0c661f9c6b98d7126de095c3eb8c78aa074c0420a87f908ba0e942158699280259b4b3981ab2a0559ce33e87f8acdb1fe43608b2f0ff21b04a81caeb0fee1784326845d074a10ac1d483cd290a1f5ca8185db0c6635c4b3995cf18024b3c6275503989210bcb36540188561a641e949718dae1e8c4b853cb8cf607443414415ad1e0e961d2940124821fe21d2d325074a5a24a008415220b21245b850d78d721a0a1e9c3730ed659a21d2d3252cea1fdc2f095030c9a4f2c22e884917e2315c6858323074a18cc86b83d32209540ea0087f9036a1ae4a8153cba8021fe49e59241836a1a64920567590922e9a9e5d4010ff24c940da93caace7310465e85db2b9d527e10f850d2cfd5006426967118fa1f5c42694851746331c69092cf0fb6308a980c7f92cf621345b64d5d8d32209a60fc181293d1fe6421884d1a6a2134b4887f908ba1fdcb3996712cea205c2ee85210d0e5a64a3387d72d2e0f341d482c70f2210644138197236a547c0e2824f12de25b495a893d11e24c0460f8c4f28024eb42378d5cad3359c420d87f8ad2f177440b94670fae314c6118d2127822e8c3f486d508024dbab4ac24f29e9489636b87a504ea4892ac2c93d256a1b543bf958526015a4e4208ba2a72b1b543bf951927295a46a42884d198d5a3e2139670acdf05bc5fd47f9ace259bc3ed88190fae521442696751846331c6908bed0bba0d2c36a92951222243c95a89c10ff24802b46c841184549963559264a477106c91d566390324654b315531aa622d6a5becb7d23222fa2b45c223043e029c06f5689ad12309c2008ba6ad13100c2028b84ad0f2dcc5af86ab168d1ce60d48738a64b117499288491a7502de04b80e7016d5a16a2b821cad0703140f6433d854e0cf2b2ec6c12cb95a0635c8834acfb1af48f1567b88aa0552b3cc6a5269959de3638834a90b5214424884d1a6648d463e566f909a31f2a42c8492ce659bc3c786a1104e1f5c214884d1746308c5f68d2108625212b3ac84d1a2959ce3ed9671909259be4268d32acdb30646819485173959a635c8830accb11544195663ac5a26fab30c6c12cbf06ac79543d387a65522b2ec4551071596e199832b16f956de36395b6a7b3044c0b693d8acaf11544305655832208fa7bcc2c71ef156aeb35851b2b5553763f494dcaca31eb4389564d8a26133a550c85502da2a82b1ec5210d0e177436a877f096658f445d564b8d9249aab23c1a907d510562298414ac8712cc98391f2aa9f114c8c743a98752553ab20c45502be1b1c1115327aab64c9a80ecdd12042151c80e563d92a617bab1dc18b028558e649e854eac6f1b5c3d18523134910560d4841499831a343448cc0ac1f0d3cb0756358f5e1c4ab17c8132b33176cacc562d8ebe1f241ee562b8a6219fab07c5db2c1d58a64298874ac4f1a9c9695623ab924322b0fc6e1096d4e5e3449396a9631a24a58561d8a0a21b22e1c5050b850c6e027804b0635586e062833eabb312ccaec56158a3e2692b09c7ab1349583e3fa89d2919f233c45a560b80ae016438c560984ee233c44f560581220a1aae4d5c921bd25264a485c28e0f1e6439187e50e0d))) (q (ReplayFast.packedGroup 6 0xd249ca49cb979a2fb4a6c8be891f30e1c8b08639082221048d186991a2923de3ed8638900f1e145d1470790822db231cc5e32d3234ea2f1c83b0bc518ce02380410ae50e1e38382ff22c218e41c38c59100e31342ee88f7189218cc6298423298a51843eb8c410d0a590c62748f7acee2c8a403c70705fe458431c838718b21f8e21187e28e0f18e43eb89cf069e1fa41c387f70bc223dc9a2864d11f2349c6908d0324b618cc3a18d1f2a9a56348b189931396201c38348f9a68a23dc2ee89cf069e1fa41c388190c72458436a94ab123a264c4e589871322496c47c94c588461a84a3048f98fee1d0c2f0864d0fd223e439491f3197a33143198707100e458a4c8c5dd069e20643f486d5123a261c2118990a68b0e1c9a28d272cee2da29a2c8f70bba273c1a788190fd21b5448e89870cb20e1c31c91610846264436194612cee20d434286a12b95264669a91f32d45201e1bb880691ef0e1c31c9161084623dc9a28d1b1a22496ca308d130d4232fc8f98987132251945f25345a2c218e421189cf069e0e1c40c869928c2349c5b98239260234342ed934491ef108c69a8d150fc71a64a30438785fe536c42086390fae273c3f194c51a2a2db42ee843d069e206431c91611a421b54a5589c111ee279448787db18460e8c1c38145087a08e45f687a9133e20b40cb86a5043d531617f94c529b7210462954c58c721f5c4208d21139e10f431c91610d32108c41387910fb65a4ca248c22a7a309448ab48f99a42331c98d8d28870b09d448788f9070934062ee85db1a01273e31c916105fe30cc3f4912d1052496c63d8c7d0e464f446398633177e4b743ed89972762273c1d18806a7a3496c63d86d710525a0463a8bbf25ba1f6c4c994c5276146ae6198441177d44b69e88c829b131a1498046398c723624b38422f90b222d4116c22d00d208ba6c4c2ff2b3e10ec5f8843b108e2fb24adc43b17e51c26384895a9897055cb354639ace218e46c48c4b29b53626b4c8c4bac7a206417f925b2d0236248968c571a5a342c62585db137e5a72896c7f70bc25a04326925b1b1220648b0954b0fd2211c6948d070bb618cc48e898723562e8c20f912d07fa2084611915f0d2e331c3ef931b1a4146ae40c82c107fe46aaaa5c2ff2a955a6e161968eac7b0bfc1a78c5705fe0d3caa54639ace258f4b4d8c770c723464b5294da8eaf1d5c41656a5a4b634b4ac6969d932634cc39192dd17e118e6423883b1a6a1fa48b0925b1a2a177434489d307e634a436b8b6d047212441ce863904ea2fb26c4c7f70bc2193436b8d890c663412b4dd63d069e59c6640884718f958f617f959f98ae552e4238c52a2c30e943fc91612a96106c9b4559d883606a41f65161874a45843fcc7f91959555640c82c126df147caaa5161874a0bfc61d8c65069e4584352926b194a567464f9681178e328465382752b1a4dbaacec3a522c21a949358ca50dae0bfc61d834f10321fa42ed891f132e56728b0c3a505fe30ecb4e959f194245843608e43178e3294653843b04ea1c8c8b490af05560a2aacfc3a505fe30ec1a7925b194a56344c9959d994e2f1c13a8706a2c30e943fb85e10c9a327c1d282ff187618cc59a86c122c210ec5e3554b874a53be6558847194d4f464208c7ca763301c9cf8c28a5f31dd419393af258b4b14976520786960d828c5c31f073a12525bec8411a4d2a9e4208cac8e6359f464b43ab86960b0412b83e12a960d8217fc2ff10820eac17f881523162a9c39892410daa1b7497c86a12762481c259877f16fa31f2903cc6b24762d025bed4ef27a2171415d81972a3e481c4b787a9256a2df29d8c6a10daa20543ed8c07182653bc9e8877f0576065c5da87a9240d4be68c583ab0e62108c63e8443234549063eb8d20954f0eac8c583a5154e3454b388c7c954f328463289cd883649021d5c2ff10820eaa34ac44910c10eae34a89cd0bba462c398842305fe1f8c40a83a52b3a1a14350959f25f2348436a8aab154e331c61183ab0a420d2c5d1891f0f224ec4ac255d38efe148436a88150f520b0cb1e89a70ffe261c900559f8fb6462aacec695139a17748c5873108460bfc1d287d71a422aac55387db18460eac5d186e78f22209a1d5c3fb07551a5617f884123161a6434a84230fae34843ed8c230696209c3b387730f221a045d193c1032e0b041fd86e707c14be63eb918a939b0bfc47ac8411a2923b61a583fb289e095c37347f99082329a398c2ff10821a561d28ca687570d2c16087e3102a1b543c08257123e1f3495a88db11ea49549d792ed05c20d741ee87310e5e03c41d5843f11d90bfe8c587f70bc25a6c21182ff139a112411c8d3525f21a640d587f90fae1a540f58d0d1a4e333409285db0c6647cc259898d12ae17c29a2c7e70c661b5439489bf13964d1440352f985fe346c8c5969b139a08e469a842325f21a143508ccd29b253963eb8d26a9b31de429085dd29b2567ca7281972ba54be617f918b2d3634d421187d71a4e4be4ace8ccca5f3462cb4d842325f15a8e9198cccabbb108c3ed87d71852349c3c08257246a468c666868529e9486e2ea8986939b2dcc17fd18b2d36108c225939f106620d492d87d728c21e5c3d886a50d0a1a6435096a310325a9411c9677139a1774b5396a90586577431982ff24361de44738d1f19be) (q (ReplayFast.packedGroup 6 0x5b5469c522d97de10ec62a922d16dd5b5621f8beeada7112c41a56d19e0217b489a56cd8d8e4d32917c6c7245d49a6027926899e333c417f96cc8e5f12c439786e4ad9b5b343f08cf4a9cb1094a7256cf8e3e271ab66d6cd0fb61f8467c56cd908e33c2b4dc8192d355b2e2b581e50add18763f3861cad930bfc67d433d81fe0cf21bac1f506e930c621f844118612c1e21f8b06ad8f178c623558585c203c416e52b182fa03dc9584c4b8d8a312a139c52b0d2e09ca86cd0d91d1a0c3485247a78a421e9c932958512dd4f7635684e7269e4f740ae8532ad8b0b0cb0956c3a5263392b60c68919ed5afe9698689262d5af60d59356aceb177425986870be5538625994e12791480e46289048e130514137861f8e12187a8d4c815069e46a49014cf199e21f5497b9674a6d311249b456bb864e1d22b5cd67d1a2d33c667887d516dd5ade38e89c8ad6b1c744e356758fb61f5469b56278d1a4804957882299e333c43ea87db2bb334dcae3cd31109632a2678c7d50fb634dc3ea87e12cea5ad467b87d51a2e34c4226952519e21f54a6e925b19ca342469596270e3a571c4b744e58bba576206cc7af050616bc2d480d909c95ad63ea8d38aceb1f54a5f8d38acbb0d0424a54bf889a0552678c7d50fbe348c17f87e10fbe33c2916d65d0d8252fa625d3b3245a312c3565369847259d2205c44708164da2b59c5172a512f5e3ce879f17ad3506391871d1a81539e47394e727915ac634b86b6ad5f112cb4b56ad8242029c0de55778a3255dab55c69926195aa636491e2a80b06aca0256a7889a20d2b52c45510695a8e1a489bead3b1134361569984960e5ab49c5f50ae95a3e3638830ad1b0a9ca41c24b050949a61489268913b22744669482ad07025c066567181de5452992d3251a6e20fc69c543f848650fab34c45d2789591e90084b329c1464e8c992dcac872164455819c898b1e4c163841713420314262825f1eba15ca2f2c1190bca50e28b0d381080e095c8b089da90df177c353924c80075314001886eac7b1a9c9c3549b8226526ab0fc521134944b6148912cac2b1404b0f453981da14e2271c7ed09c54d6e34b935aabbb1114b234cd18eee33429d7c781275d4d9e0299366aba746fc04980530b554b2e3c093af04ae4b2aae5c7c72915567eb078afa870b0d3c1c292cca40b0b0c90292ccab1b4dfc45d5247822a02640ba819f248e479279cc7911e7156263de8d66aab3108c919554d87f62ecaaa5c44d24b54cee99d8550a59f1134967535d81164d72a79c09d281d53be2268e42a9cb031414454dd889a59da966c34f25994f5e08993d6a9b70b0c1ee54d98d324c02264c4a109914eae8ca896b275553160b99558a8cf00f4ac49592a7574eac3385453847206ac0f553b1848e16da9cac7832c294c6636a877f26314c6e3b58572a63320643d482c3134948d68b0890ea45b1b1491645e3a46a178a920d319105948d642087d90e0e33d28f9c69326011d6692a89eb1226218c2ef86a9105a1d6433851a3907633e2896c24328a60972356c4e70c5d138e3d386ad10590bc6271862885c70b8c1788770a1af219c16f4d11a3d6125a680c11f29a1337636b945925b923b64cb92dc8ff3116c248415b834a056c10f43a5817e14b42b843878302059217fc3a505fe1c1c61d83870ff231642268b228ff30bfca6d87078e0e0e941c388ed0ff2114c59a47f98e0e0e943fc4b7da1ae59a2476c8ed07e6337438383a518ca0d3c1c3842d0852109c5ca8c0f0746513c48788f106ba095ca3348ed8e0e0e9466e87d719461b545be8c65069e20643f49233191a23b465085dd138224744b6898711ce4c6c352934d194923b638383a519ba1f5c6519233191a1dfc6328387085a1a6441387910fb62e544768c0e99bb0e9438394ee96fb1c1c1c382ff08b1272e161935091eb17544dc4707870e23d422389cb0e0e53941c388f5088e1c1c4e591a31a3634d491a8ccd0bba205c1eb86d523e6261ca6e87db27611c1e47a8387088a1c1a4e5c8f5070e111c31c4991907a345247ac7e9070e4e5421187d7246644b41a788f5132211345b68b690bba206436a891d130e47cc5a0499191ea44b49ca842324661f5c5be868519ba08e44e589911a4e2104690499193222104ae98cc699bb1c1c5b948f5a25a0d3c40c9395084648cc3eb87e911ea49046888cbf1a2a2f9436a877f23e60b0c4c3891d2d1e33746805241a72a44b41a788f5070e113421187d70d324d1441387db0eca1d9c3b996690d02065c57587f70bc2193440c8387085a0b041f1890f162a23b41fd94f31a0523d6896939508462df434c88f51a352df61c3842d104e1f6c3b9879116fa4904476969317514906b468c2896fb1f5c5be9240a25b0e1c8968d61889a2cba117c6d90db608bc6b05395870e18e4226939516e133769498cdca72b211c1c38639089a2db29a8c3dd24a349444115345883e1a6437351638ece1a028b0c8f106b9104634b9682870f0bfc8b083870822458c62b939f29b631628d1c6992685458eaa58411870e45842078410939f1d94a3d85730a22175a47bc2b323bd10461c39369070e458431c841126a223dc5d49161070e18e420883eb032e06d4aee8d1a91f3021c1a048f7902a45841c3863908221fa447b88f90bba21049a887d7246a308c69093c1198e) (ReplayFast.packedGroup 6 0x1a1479c466dad522dba335c22f1a6e100463f82c10cd632a43ed8c2506960fec336881b19ca1f2448783dd21622dba40dc66b1952206c68494dd16dd27363ec8cf6903708bc69b863b10c621bc342930c8f93100463f88190f624a4c68485df13821fd4419844b18a919ae2008c7f045e34dc335875d0a4633943ec929319ee34242ee95cf214119ae3358b6f080231fc16088191a621dec33689a512224b2462a8455231a5a9492d967719ca1a9469594f91a1119b61178d370daa5b52335cd310cc31e7c5f7422f845e571a328c81b264908be5b7822f19e2107cb6f844d0ca108be2008c7f10322e941ff96df0cc231541a7866b045e33dc2ee931513b62dbc9bf866d1a5508be335840118fe198462a834f174a5b7c9198cc90f0a0ffc160869d045e49441f0422f8cd6100463f866118aa0d3c5d28d312dbe1e141ff82c108ba2ac4557819903362dbc11c844d045e19b469587c90a46199c67286c9216245923e4c799080231fc40c89a512225b62336c44d0c76218ca779525246a3422335c66118aa2e9469896df0f0a100463f82c10cd619943318b6f089a463c2008c7f069e206436b87992b1919ae2008c7f0cc231541a78ba51a625b7c3c283ff058219ac8f1934d19ca34aca428bee8cd7100463f834f0c76218c352866b19ca1b245b7466b8a461e74ae586708cc32e94b6f8785080231fc1ff82c10c76218c225866b2d821f84612834b0cda0f844888661106a20cc35287b12dc219c2336cba50cd65b043f08c25080231fc1a596df089634c43c282c1103219943318b6f231a33943ce96d30d8e342492d95e71a5519aeb6f844b080231fc1ff82c10c76218c335819716de08e48c68ce510de56dc684466b8c76218c2008c7f0cda0f843e5866f0cd6148c35296da8cdb273433647c58f8e1f143e489d2a46b21bc6725233880231fc91a83f9246632a291acb6f0d161e0c2008c7f10464b744ea92351a125a74a778bef19ca34ac36b969aa46b177c91a52dd8d161e0c2008c7f19520fe441189d50baa4b743e585df1a121b1c41a8bef085a536a96ec783080231fc65483f90d16208c4ea85d50a4218ec43186690d4a20d45f78455259a315291ac63b10c6100463f886f19ca42c48c693f118a948ce5b7868b0c76218c8958ce510de5374684512b889a5492625cd890d76597c6648783104627542ea96950356100463f922d274a2fba45ec9dd256a4eba371c3ff1ef518ee2008c7f0c7634dc37183fd2d291e9e92d82868ebf1e7c96e82750f7a0c5a371cbef2892244c2008c7f29b610fc9a2463ba25634e4a248d31131a100463f88190c760aec3af876105822e943c887d908523ce467b92330fae1a1434c8cc91a46345ca9087a72402177448f8ce50e3a1fb46958b6f1896342231dd12b1a725124489840118fe1b8c654843307ba0fd431d46e39a6244ac69c879b131a100463f88192ab21f643eb8cc919ee348c3bc86d5279222f42908d170d321b9c3718257174944ae698840118fe206491a95590fae332469187790daa44ac5f782c30f3e22f291ac9131952100463f87db246944ae290851f225551262008c7f06965a529a2d6d71a7148d6612929517dd484e1618beea2631a2c411512bad723392858c42d2a49428662a918d16dd1d0e21d92cd04ea4b0c18b46518ca21004b6b8c7e8ca330942008c7f0ca2428469b94610fae496c6988d230e8634ac38e9449226242c45d291ed0f2241fc1ad88331e261db4a3650a18ca2100463f8c2507fa4284698925b1a561e645f782c3274a24444728317063e1ef43e0848f226244ac15485190e9519462008c7f17de0b0c6988c251032496c69586d7106a20cc3d88ce50ca234dc9d287771222584ca964651a4b634ac1378651174a2fbc13a8c55106a1a946988c250fb21f5c691874307361c748fa91311e260d6c9a292131a2d41961a593a507fa48d2328cc25080231fca27891107f635d416088191a621dec4198bef0f2e1ec467295552c2633245b796611a2d104e15b83d08803104ca7a83eb081e1002165c2cb07e1104e200844516dd1006aec8bef16de53d4200845307d510065b794f50ca23154a59840108262e9465483232dce30941e6839f21865b746dd87d720ca095c69156e799521f6c992440188262e942008ca8abb3106caec56e59a7232a44228d30adc71f6c69b440188025a52b70c52319c95a566788c249bd309d46f454f583522dba9d1c8451951484e3ec923319ee539c66451b58f46484a8c7d25b1a5527363528834883306a49e644138826348c20c87d71a6d1066b6f93a32b8d104e20b9695231e32a49928791082633243bf882708321f643428197236a33dc12794f51399463e5b78445231d27364e68d16adbf34e441e8d30ad2b5a549d1c44727455b6eae18ce4ad2b104c664877f2b8e34dc4e687910fb2209c20c8d1719ee1a148da81972d29104e36e80c508260b1ca01950d24665b6ab6ed3251951104e20987db2db734dc69892f7109634e42238ca88dcf1084373466197de19843d58ce525265ae42ef8d088cc32fbc16187c7103226943308d172cf62dbab6cc3dd2daf4e345b786c919ca1b0468b8523085a59dc68486a524b634ac40c8bef1a620b0ca7c87770eea34dcb6ac7d71a4553e63d184d50dae22ec1e78995128253e44e3522da45a)))) (q (q (ReplayFast.packedGroup 6 0xdf4324496792ce09629e0c48324b125864b089b2a77f090c036806b11a2231c4c0827b2b260e8c39a538580d201b49c253ab8426036a9c2d38502914e8e24d84d6a71b58240a35385913e24cc26b537f822a50e29a7c4f724854d1627d9242a66f03fcae85313915e08aa257c4af10d14c360d180baa5f30adc92452df88e2491296eccf5108e33e2967d5f12b054a7e08d94c4a52b0adc8ef5265907a315a19ac29305b20c3419a526382da4f5a928c2051065016e0fe805aa47705b4a4d488991a2222291ac65f0c36503a919c3ff104548b62ed85f2a457060c9df521da82a02ca5a7c68b169d2d9e343868d16cd486e9428258a42703bca1747e9a7ee34b2397c5172ac918de0b7822a8b1b49dcab342598c6e0bfc31e4119813e52e208bc8050281004e04c80f101650026459890311622304447817700760a6c1ac858d02560ed41d680090026046408b87e910da096412e891d0f02261c397520381ea49b25dbc115176d46d607b822aa35f013c14b8868a34707fc0b34bb782ea04aa21bc437176d1c7e38f8140a31f0d3c8b2c2c126a1458e0668c8ba502554a617cb871916553461748fb8fe61e9421d88faa1f7023c04883caa16342c46564d3f86662ea2684cd3f1a1230b2634c20127c930fe634843b187d42c697f8d3aa14323741704e43a75e486ca274c09a4ee4e6a5c3cb87080e0ffc6044ded8efa589a69cd29f1a7534de155828699ef042467b4d31864e2ffa695c03d05364912691c34b07fa0d7268bc34b12392e061d892031701342612b8bae99ef07f411f4ce586960b0412b92ed25aa0d72664c35706b241d2654d35d2be931feb64814098970af497c4bab81de2dfe0ba82288c7318e469c4a5d8c720502165d23d05950b3617f91a285970f5416682ca942f0bfc64e48d78a2e498a430c2ff02810f5691d83d4907f235c47043d587aa113c43083bf0dfa20fc4228d328dfb329c41e8caa87ab0f5439c923b1a750f5639c83d50df9219e01a828309d51ce622796768dfb113c43083bf19590f5622788612cee057ca6781bb1852346c20187d10fa620346938cfb0c561df435286c52d7e33a2166c1a9010201fc020801f0042011402380852456113c43082a90376057c30583eb07e20a1c16683f30ed21db43b782c71c86121caa4841b0e7207741ea85730fa61f4494588670bae1bf437b8a1714c2315487f90f520c21eec9e046fd8fee01fcaa486fd0e261c6c4078a1718962dfc5d58c5514ba296cb138a6498ab0c8c1998a209897010c02390fb21de3ba4a1490e6942f281450b88451421219e36284e729924d3a166c07f0036219c62542cba456113c43082a925be057c39c81a92ab655741f882cb046a0b34625c0df043518ee298863a984b1eb4b054bef808a58325d2c50d2a3a189401984e896df37b470a8e0707162ac61548284825f04bc009825c8597057c362844f05961ab4a634a879a0e1aa468a4a85950e2a1401b4aafa626033a4e6c8490281266604b95f291fb15242c0938290cf1b1410f486586fa09ea3e4c11d27091e4602c942a88031eac1a7842f0fea09d420089931332465443288fd259a487490b46338ede1da431947738412566a3add1371e0617ac8a44759a52a219ca3547438d3a07c2335c7a50e85198615983408ca3571426d463b8f6216ca272c6a90bbe1d649d583e313ca1d6c416441586964d42200c7f1236905060a08b6e845f1fac4164141845e3094b7196df0282345c0d5840118fe1b04b3d967d269a31546728bef1a560d3c3d587f304ea139468492cf082913960a08d17080231fc40c84d5288e176c33e869319ed08be0a08d17080231fc1178ca907ea139469c86c12cf64e349a68c5517de34ac1cf83858fe60e12272c1411a2e06ac2008c7f105210cc3288d370d32536479c83a91a122e943308ce4845f050468b81ab045e34dc2728cf70d2619f436096de89cb050468b81ab045e34dc31d84e48cc3513c8cb84e28c77050468b840118fe0ff46258d09069606ac342922d235e583c69c967b18a913960a08d17080231fc1fe8c4b1a120d2c0d593570cfa332491686c10d1a46bc69c422f8d32458cb5541419a622dbc3b98cf70cd608bc69b863b12ae24fc431879118aa05045d2877b0846556411c87d71992348c343951f032e13920a0c6611a12057c3b98cf70cd6050469c822f1a6e18ec43186e70d0a499434a8ce50d8a594a3c8c40118fe484c0a08d390fde100463f834f0f361dcc67b85dd0cd608bc69b88192ab21f5c6648d230a421de43c4c6d529d11dce11787d91a6d19ae0a096e48cc334c40a08d392746050469c86a9045e34dc31d88630cc2332447389cc8cc308bcaac8d36828308bc69b840118fe206433587730f221e243c78ba51a4634c466482c10daa14840a08ce50f9234242ef8b6f231a198462a881b91761f6e1a795de8f935b0c0a0c66b0eca0504684968f16dd05063358773045e34dc3c48d230daa1e3c6648521080231fc40c8791174a0b04698879d1176260c3b2863b10c621bc35386850d0e26a467b84d109aa34ac38993370e36145428d93af0c120504612466d8daa5242335c66b174a08bc69b87db184a19b467287c91a122dbc2008c7f29ba59dc3638ca917de1154698934d07ea0b0c3d5832b18aa1d0c69547c9845e34dc31d886310de) (q (ReplayFast.packedGroup 6 0xf3c41182c314ae10341a28a711cfa0cac5674a03941e28e441a88310896280a51cca0f0102020c1e58479106927ce55c807f010a0a0429d85d3141e0f5400f8021010628e4549934d050e13ac4f996a514c22b2c5608a3e94c3283c4258a9129ba2982501c76514052a4e4f9807f010a0a0429d85d3141e0f543638ab515230214010828109d2283c040807f0106211c4258a6102822a4422687d124b62a7c551874709aa1c748be4a39957201fc04282810a76174c5078a3307aa2b3c4fc8a390d4a1b1c3608a9315364e1c1fe954f149d28e64fc8a0f0502007c0108083010a5a949a68285147213ac5628ac184ea42dc2c290ba957316e45544aab8082011c74b854b1b352a563b7856e85030a0454a8ab89433212c50c4a95ad5227ca544c847028129e64268ad494d70d647ed4a51889620ca501c07f00820114041876d14050f563ec87cf07a928ee161866a945f21340a04a23943229945178a05189629a23b1c76322160d6c77c4a1380fe011404182d1064e095c1a09062941f0a0455c4a0da2da3a5c74c857b1d29281e3dd963894070d1418149ef8f020d0a140caa9050221044e8c7cf0281270e2a490e4934b0d6c1ac8e008be318c42f8476386aa3c1a2a0c045008e57aa29fc07f008201140418793058e0c0ca85840d068914f620387830daa095c2a091910a7a4e044ee88db0a7e269229ec53d0a9642843b14541880e1e0c4c3898f1306269c46e89db05c215049c0453f8a7e0b824a4c40f241921f635596be90cf10fc9d248398692167a3f5c4b30d1a1bb23a5c7d1157d1c4621e83ff231d1bb69c092af23210a061408ab48dd7013491d45a58fde46a22cfc6d51381157e2a3813a89933f741ad900a894b07448cc444f9fce41421f6c5d70ae90f660bd8ef487ab2184544438b8efa1e1450643898f0a45921b5c09701ce4874b4143438daa269c46a92ec863b0114023878b06390cf69d783fb25890c7637d87d10e950c56259919085fb0efc24a4281907a2aa2071c13b0afa252206cc49b00ea510449b85e12876135a02fc6e106d65852024c04f00963e5c7ac8e4b0092017c6df80d905021e2c7bf80e31e9a3e9416c8f6505ae284c507831d0dc23e6c2af8f9085b303fca0042818096392c7cb82811f360b56080940e85030a047d2831d15550a0614080d900be36fc024804b1c96013c7ac82ab0dd61bb47c88f4d0a8e281c16b8f6501fe0d02140c0d900be36fc0278f591f2e3dfc0718f4d1f4a0c745608a790dc20a042648f9081b3017c6df8049009e3d647cb87930f1a038c7d280d90a160a047cd831d14f10366024878d0f26012c7258f9709923e4406c8f9b020252a206ccf97009e3d64024878d01c63e943c9805f1b7e0c742a38a7880bf01240258e4b009e3d647cb94570b2a3e6c02f879305f61e347a680e31f4a0c7406c8ac081c70aac287870f0e8d017e16a8f831f2e012c72594570b2a3e6c07d956b0aee01243b4804f1eb24fe429d805f1e7e08040fa82391f163cc41f6833d07b23d940718a0280bf017402f88b885ab3e5c0258e4b28ae16547cd85770092017402f82fd27f2076429d88b91e7d0a0628585091f36151c7c840e38092012c725804f1eb20b4416a82d91e9a36fc7bf878b27f103663708f910153142426440498096392c02481011f3603ec6df80ff1eca02240278f591f2e02a4142828b1ff6092c3878f4d06063e9416b831d142502a60258e4b009203f479f81011f3603fc7b280890116013c7ac8f9701520e2c7b9847101b256fc43382870e1e47747d280ab063a29ac22480e281b3012c725804901fa3cfc07f8f65009e3d64054838b1ee611c40808f9b01123e5c12582870e1e3e9418e8a2314d61124221844b26a6294456984e713861fb454a40a981523e2c0258e4b009204047cd80890116013c7ac8f972b7e219c143870f23ba49ac7d280ab094a0c7451180e309d22b4c21f82cb14a102a60258e4b009203f479f80ff1eca3e2c23281011f3603ec6df8089009e3d647cb876d0ede092c41c82870e1e3e9418e8a2314d62b4c21f831514a24744509950f05ae3d32024c04b1c96013c7ac8f97009202a42ca85a50b3e56fc7cd89d1049621f41ea870f09ce3e941408285063a0d0c51189ef152a036404987ed138629442278395036e063c10f43439f2e012c725804f1eb202a42ca8f9b07aa1c3c7d2831d0b4a2744adf824b05020a148c68ad2863b1c443df8f6485033e5c0278f5907aa1c3c7d2804b1c9602a427395bf057616944e885951f360a9c14082a91eca3dcc3df8a23152a28ec3fa831d15a60d0cae18a51085a1134100838914d611a479f431d8096013c22087a9063a47dc41643d59f2e013c7ac804b1c9602a4adf824b10fa16944e885951f360a1c146808d054e0aa4155918d1eca3dcc7d287bf14462b1c56987eb1002270c0a08a5110220f5497d487d8122138414340a981be00bc01680a901564774b0284ea8e23012c725804f1eb23e5c07f82a7068250549de91d5009e3d640258e4b1f2e5054388887d0b2a1eec7cd5415809e3d640258e4b054e03fc1a08f970f261eec7cd940f8a1652a29ded5bf277a1c4443e53f7a6ca4fc6a0d9412847705bc11d53e58bfe47d2783c3591e0d33763f98cdca7af1dfca71516da7ae45cc2be916ca7af16142c0916a8c93) (ReplayFast.packedGroup 6 0x1b54b514acf8f5a0a1a1a3c2ef2a1e0edc1a34acb8036145c92b4ac782e2051a131c0910ac2575c13184ce958b140c9584a6f8f3e29ba50bc051142d1f3614c87cc8477046c11d405f853a017a388c7850e2114f6409853c881b0d2c206463781de18da561c2ff25b910561fe841489cb1fb42724ac1807a49a255fc2ff2d8d2ae640b96c494d3013c5344a5b8f02296a1eac5b907a90cf6160833c956b0fec6724aab8f0a48ca554c48319ed2a8e07e8c68953f1dfcb234a9b8efe53821c2c43b07090eae1fd83aa95271dfcaaf412b82da04aa509c18f14252a4627a93a2950b03fc9d54a8181d2560a31dc6bd0c7529ee3cd8bd694f3039cb414049809a012253bc1f52a0929d667892d694e3062c0c6881094df1deca2a4a698486519a4e7c76b139d299e3b4933094cb1e6496d4a618fe6494a52dc3f528c5295e4099394949f205cb094a49abde5722521c03f288128fe00d851b056a49d251cd5f1281904ae089812a803b151c0058879016a001c008801c946b33c4ad84a1781ee4d3a202c16d0226186c26b956087ef10141fb8b38880b285c1fc840515bd285e59483ff15c1210e4218a16946720f455b4a2990820502511d0430afa3982510c439186128769a388e69433090c9fb4a158c464dc2509c48b24b1284693f8258941f21845a8460599e218148fa45a7a3b6169c4934a0b803655da3e6c2d72822003c12d43e38bba1fbc3cd843d29561f34a7489e524aa20b433383e2940b1d14a8d44af807212ba501c0e926fd27fe07492ce93f305dc077800923c9135e4438933019e004426b49f382ee0d641d649cd893613d425c46f1855e1bc43a649cb807203cc4354971855e0d9ca7e91ee91db13f401f80f702f621a242fc03901ce21723a5c18d0e7333c40a146338bfa063428985d3901a195a2c4c499098d0f061e083928a834564748857d22b503760bd80dc8a7f03bcb1f44eb89fa14148b743ed807600e46d043d58a3e1e742c343a5861e0c34856438b9d0239d41858e9086871dec15e832705b90c761fd82c1067a4b2c22f8e4285b705cc0b89122850306148dd408582e60522041c5b918dd02060ea81c9043501fe8098e570afa4042023c01b00aa4ab2022c0ed0afa034a021c689262e52c2020c02f0a5a0e94a9c857280430b0486b92cc803f006c9788492803b00fc2a384fd2665006e67883d5003e0084041808514660a0450782db07da010c38d801b14522b3c53d8a710a8201045618a150e3a1d645658a572ca2561c27482850e7227fa00dc3ed05b6006c52d884b14ed006e1f68041003628444258a0480370fb42c48a33080e0104021871b0a820e2c409807f01060fb41a28a0f07aa007c022801b064e0074532871d04ae299c82d87ad2b0e20cc215845105090076409804100861c6c2a0838b1466101c425801b857a010c38d854107da283c00d82811466007400f8021150a29a455f87ab18aa0d0c2918a9b2cc227e2021c3ed05b628cc1ea808100862b3c53b8a6900822844963874b1399010e040804307da0b6c51983d5010602140238a7114b60104502840714460c7439d884714dd011e040804301060b6c51983d5010a212c53d8041142a4b1c561831d0e7629e2020c07f01060fb41a282810082011402380850f260c0c3b785d70add02061f683d50ba5010e275842d00fe020c1f6834505b628cc1ea8041008a217c0218a7114b61ddc2a08a651426281429f8793060618cc521404390be13ac03f808307da0d145078a3307aa0204021804506563bb483183591096433496083ca90bf13ac216807f01060fb41a282db14660f540208045159e29dc5348541157e1df49638a110a7e1e4c1818a4f0c6718cc1a58685081913ae1f683d509d6174e514858994322882275c01f0106283c92d828709d601fc1f6834505b6006c14080df008201142e9878706560c9c52d858914091e1e74190e1062642622e9c07f01060fb41a282db141e28cc020804514ee29a455f92c7142216264198793256d13ae022804728be1bea1f6c3ed05b629d21f6c4eb141e0a041f644eb943a0b6c53a807f010a0a042eb8a3309d60d245078447085a2aa41ea8041008e15b43428ab514661ddc2068a488a9b0ff49d28a3b12221ef447644eb941e112c51a43ed80fe0104023808507da20ca206c3fd13950b6e16d828115010b6e50e840d14160b6c03f8083081a0d0404282810a76174c507801b01be28cc0108047057a4d342758a0d0a9a162442f89f321ee16148764589808201146cd8e6905ae39f22a6c7870a3e28cc1ea85b90a862b3c5628813080e25c441142db95721a9403f8083081a0d043d5851f010a0a0429d85d314660114023858910be282c15e89f31ada417c6b5936f13ba439416d807f010a0a0429d85d3146635b450783d50a9a152c87a8343104627fc56186c10fba1a8a4f9ca0f008a0c3c193832305ae27e4534844d20f1217e0218041003e01146d88de31bf20d64187830d16dd162603f8083081a0d043d5851f010a0a0429d85d30036037c51983d50086010402280471d2e366c7348e37155639f42c4854d05ae0d6c4a09393142910363d5851f00fe0214140853b0ba6006c06f8a3307aa010c0208045008e020c55c89f31aa23a5c6cd8e691c6e353c555854d06b60d647448e8514061a942c4894110be))) (q (ReplayFast.packedGroup 6 0x32346528c9f1352325a9c2ca6310962ada9bcc7d9145f2a245178caaa6df32343458ca082a7041c0a9536397e20c9c5d350b1a162211437e5353892e064411e8092a2df05dcaff83b4978b16e464b4b93a2de2f325c8c0eb1cb90c8e1918b910b722e4a191c327064616e45e2534f8ac249829a3c0590a12024a9a2c185071e05929a0c2d7017539160258e44a6771c74577533181d603c46c95315acb64c52997c30f06d54b5628092d4a63f322c0674153ac02054a98bc05126894c565ca8327178d4c1e28086eaa5e304840b252df820e1762099d64f026538a63e08e28a5bb05044238c568c7328a431c52db8f823c825e5d57f17954b5e0bb94af02654ac69588878a31f463c61452d5809a00ec375885d0bc22264327860b13654b3e32a86570c161784ac852cb8a761784128509f99e24f92300c6f90c02133a84cc2ef2aad423684c908d05420a4c84f508da132423414b90cca1330a54151829f21314b1e12391eaa58b405c14a8ff4881311a41ab8408a583155c06352b7a8f22732695c17b1a554ac6151961ca5530a6c95452af8ac63e92956c61727f6524c26e52a789364e12947d379006d49fe4308cf4a3170d2c1fd833d23164b2a799c7bd1e6539463de8e50801f0c3400744058b0a1012929cc97188a494c1cf8c14a4a733846378bd3070a31127c6c20127bd39a673488d71d113a5e2c29252941b43948b58a0d1f1a3a5c8b980eb080949469288830803b13f400e527d8bda1baa93ac8852c4949ae23684712205418e1619062897f12fc01b526981d23a2292bc3c3092131562ef931f10dd19860828660921b3154486418f831e042c50551fb8d124e5c8fd93148037014c00d525381ce1012920c49b12362494a3984d8a4771444a46523389ee5842174c2e9245b092413252238236140c94f82ff192148860bc817d02fe3afa0acc02b02b2036a90ec57d27fa530426c412f82ee0d64097520d80b2143c94a5207820e1444b2451f782fa49f27bfc10100a6064c505487f89ea126c2be93ed09b224dc43f470d848e1c3402b85150de63dfc1718c552bf1477607b854923b718dc45788b1113249dca119546a3ab044caa3510f8322193a47cc08d11f141ee83d910f06b23c3a382c70529f12e7e58a8b2f15d6390c5b44b9d973a2e7a8e8cbdf0d522f928ddc34b237536c6a518db0a39f140c31f518d81fe024a88fd18d16e5421637994de9e3f3794842911f06b23c7c2a48f22a23f449c2a4911ea10b42142a490889bcb36cc70483591bc9471e07e80ff092946fe02a8057073146ee1a48c32a367015c155809299bb0d2466e49ab8bb626ac91643e3869e0f8a8d5c66d13d146a610886cea3431e6c9204b9d8d522e728c7cc1d0d5230628c6d67316bd45be5f685b917a5262e9cc898b232145b6045809106813f4e63e8083810631aa7dfcfbf0f821ef47e94fbf9f721eec7df51658f7a43da891c20703cd43865b98b23087a2cba6f0c03f007a00e46f0495ba1c2320c4ad8c58a1c346ac21f843d1771435e38e8e429deb1c6c77a4cdb99b64a3a815d0330dc240aa806c5f52c993b0e8068fe106b23b0a869c0df0439433e048808d0c9d3c4e7898359222542eea2b821a8a6b14d429b8036a16f114441a50ad853e4b7a18ec34b0639428638e93ae836f06dc1f54fe78f9e3f9a831c79f134d402e259930727913f9e9cf87d918fd3f7620f81e69f4b023c9b14f9b887610322cfc34b0b3d3e5e3548d189f2316443654f738c8205021b1c36304c93d76089957a9eb315842634f4d807203c49214edb82e613e430b8258992305cc31e92a7010926a636b84d513512f3e08d819e86470c8c199832717850c8e6488323179d227601d817501ea2172007c293113a2214066800d001e4e3274cc18d0bfa50c2725c62303fe307a6f1c2052781316e08d86150291034e2c080d29567039caf88a78949b10fc9ea47a1877e1ab611c8449092116ce3f78c5a845f1e8411743538daa0d6c1a995190dd114ceb3c86a52d4a2daa141d1a12c49028e05180c682bb4ecc91482ab0506139c3d7960b1bc618a4356815d030e14cc00d85b2948b205cb0f4a3186fa08ea504c039007a00fc01d8edb1b4615a476b47cb94be0fcc207841d083e2acc5048a311c964e044ed88f10f963a6452287dd14992ace2118ab2953b00fc518919115390f2e15783ca8f9700f401d87ca9c971df472591f89cf31a2473c93412629387601f8e1d226d3cc601c803f0d0e14843bc933b1cf13c5e22393a69e0f204c2ee932f25a53bd61ce88109d3300f401d83fd240d387601c803f007638740ef8f169cf31774af64e7586c24b5417047cb92a623c4af687cb06c1392e9578df3807a00fc3744a81861e2a024a1c37d27b1235e9f4835b118a224c09545878fe213543d186a70a46177c4a185868037006c46b4235803608d23c8c01b0f21378e00d93dc898b006c2624db18036574a6b6c01b2939252e00d894a9ad7006c7ae4d51803637ca0d9c01b0365353e00d952699ef006c8674ce58036488a634c01b24e914ce00d853298ab006c9104c4b8036471a618c01b239d2f5e00d91be806f006c01b40938036024a5b7c01b2365270e5b789c321ea151c87349c38a96270a5b7cdfb1bf2150c6fa4b29a1aa434c2be8e7881b313d406c4ae185164dac155881095ab) (q (ReplayFast.packedGroup 6 0x149ca284467a0aa119a7c9c43b18753a5e6d590f71dce39f46fc90ed1d2e3d8266fc7d523da0e5a661ccdf0b72330a236d029221611b48664eafa4d6119a3b3c76726e5386e229822289df3abc70d42f98a1a13ba173c2e705f13e169e288810ca93c4e3c985709dbb0b04a454c85849209aa5c6d6032c0206f24ddcedd22b90c264dd8f13190a2e341848c669e2726ec1fa83fb172d3b8682d90c306b23b8276ed12106f23e723b1c76320da3b7239ecf1320fd0bee17d873c9eeb3ee473e809d274e43d47dc90ed1ec2431c87b817724693dae9589306981b2e4c1958c0c91eb1ddc3ba8cae8dcb1b9447a8986826b439487a90ed1cfa43dc6fc858502693b060ba92449d7f140427d916a9b47368c800474dac461efc3a64ebba96a4402264c4c91d763afc1aa8ec09de72dfc8f395e49a8f351c7798eff06b241c27a7c35922393cfe0f482f303d53b665f38ec894d73af45358ff89cbb412472e85852081351e779835706aa3b626a0c35925ad34f677390c706b2417a5fbcd411a8e34f25f3d01306b23f925f0d36f1d912f565ea8be117ee161c5f34f3782f648fa779d0691de60d6c8814e7180a2013c0258e709b5f00b47b54c8f807600fc01c8dae98c7323c6314eaba2fa13d48ba4e4580a2391271ec0e52c42366a718c6211142470a70dcf371d5605c475f4b2580a201347c9474d88ca11c4889436d8a361d341b6808d16493686147828b21191bae3758da09b47435482f902b218d32667a3816f02f63d6c3df8f749927386c6fa400b8a96002a647c0f52729318e9ca80f901e2374a630c03b007a00e46d14c39805e55c2191c32b064514be2d5850d0a5d30de7188ff8981b30dc2dc8c391932326c606854d18c530de5e18c93186e3184605854d191d2c9e79d8f3f1c792c9628692be963f053c7a041338266053c7c2835b1e9d13ae27b84ea96133ecc14d82a321150cf65848b27163e2b74592871d0679399e07a80e91cce3a0c3708e7a9edf3dbc8868f8706fa42aa7b7cff31ede0ddc7ab4ff386f20e0484d4f8f9f1e3e8c3708f4a94d340dc72e8f3b20263ea4810904b1fca41047f9809d02360d54370849b14d1419e1bc823a9ea32d047a88b5e9edb55b436494569ed700c40de4f518d162dc27a3c16f02f63dba7a1c09d263d395e8b688f90ca9054607b804d02de05448e44ccf9eaa395c7a3929902f63d447a18f751ed63db47b887030dc2150c6674f47807e00f47a34e5782de4a6401f803d1cae419aa24d0050f7e4142a20c29502a14f4e3ee91ec9c7f013471f536f9fe6404c7d48a191fc9415682a910308da431a999cfa71caa4014359900688cf40048098467204114be3d885af0b5614bc276529981ee08ac45988b510da285c2754f55809a3d528ebc0f523ad49a607b926897232e448eb4eaf82ea3aba93dc16f24f608a28b7cf3b029e3b2288ac1932c0d2e4607c8b9091af3cec76490211fca235c7f9400b801644548b75221812e47948b188b1064e54f270dce210f7e386a8b7c03f10da21e42a595fd00224cca837c04d000e02d46dc4fdfa6de32aa718cdcd1ffa3cd480490051c62395401c81710a023f7a6d5d06f1b55445643c94a6a1c7438c87584f521e5438e28084fb21c541de07285d9272941be27e850521d541ae14d835922dd4156234847121a940a6814846921b93f067b79121222a41a4703911d1f8201340b78501053a03bc2a584ae97030a6c8a390bd06aa2e02815c46906aa26ec6084fe1836200da5c0c37d17013f7e436809710f257f2615c70318553d56028804f1ea938fe027804b1c7d3ece835829d2251395e83790551f6611a45184e31809a48826e7d02b1fc1372e02b82a7012536de9e98dca899313241ab83591fbd36866db8ecd07da38c47558da11d7e4a647684db781da03dc71842ed85da0cfa375c5b51b2636dc091889310f641dc37590151b9e052c72b5077a0a239940a58dd89b6f16d46c98db71c7941b6836835720ed503eb1293eb1b854ac6035940f256150ee5448bf0a443012c71e5057853a0a5c82b43d9a4420f62a18ca8916e11c8e39181408b4f20d441987650b4d503604b940c9e6f05dc0ba816d1e6d50ae7208e831cee399c73d850128d150a627e84b8a60f3b9c87c90e5218e4c1c7b05415a82a3b9a8c6c053231936ae87c850121c936a67578da91b5e367c6da8dab054600fc280804d08d24912983c2a3260d506e0848344a82b431c7b08943212950463e99378a81f039c0798e7ca8031eec7b346eb8a0a0a8c37552b1a562369a9fbce7d0f763a0a9f4cdff0f7637e2958cd971bfe37e46dc80ed25614f762e085bf196d4e569ca80ef01ee37e29cacdcd01e640026cdd3951caa039c6e64d939b364f7407980ed1b254f766e980e71cb9366e07780f701d2366a347c65f0d1d4c5e87c931721d94f6659a884b16e14ac628286ea9b4b0df46d24db7809600ec6db8f411e7a3cdc0a5817725614a660a58505009a05c41519298a7ab3ba47738da71d7a38cc775854928694ef676487bb1da13cfe6db8f3d11fa3cfa757c17b02de3aba9d5c05301f6024a9d3ceb71dd23b9c71986b31dd5475e8eb91c11cf91c8e3919502a74740043dd9008826705d4099539f9dda1eec77353979dd638cc2c28ee482a714440a9539581de03a46cb539390962cd29c6c8131096) (ReplayFast.packedGroup 6 0x40464068490a01f2eb40518e7d1f83203424b4bad9c52469cb1990cf1cfa443c11c9339169e3eec1458bad0906122c9ba86bd20963dbc5914bad9cfa38a48879339219e08e45a78fbb0516146c27991a703221e44b22963301461f3c9e6845d1dce3efc32c86bd01c2412c5d6874c9f770efc2258394975b3eec06381db03a60c0c7e087bd01d62eb47ce917525b60a4c93e4fc1a1aa43949cf88210bda2d627ddc09d01ce0cd47b090f921aa43b484a811b0e0650245bb83ff18f50cd63de8bad066a451a5a7d5af26e200c41df844b169d2f165e28c8c8ce707ac0f386a305ee19cc3b84e7d8f9e39f49ec4f858a261f442674e7d9c525aa436085cf219e469c1a28f85031a39f4327487f8e8221fa7c2ce290d825aa42e790cf234e0d1477380a30e8207aa7adc7c12a264e7a773d10f1cfb1f3c28d836b8d460daa714c5f71c512ca66ae87c10f722e4c041840d19560fd45948ce6966f124c24881051aa10e2e1c58b369c53028c71485ff03d5395e2a18cca9c53504411c87d31bf31f64a184c938f76315c7d1916706f244a2606d07121e92dee3e09400818f4fa43de8e288147028c06385ff0c992d9e3de8f9c969f1e9c1c94b4380fa01e432a4b3f9512332c2dc8ce6818f028c0638b3d8bee1932599c44d145d031e05180c716663cfc72b4b3389123e12063c0a3018e1932274c4e9208d031e3ec80c6964b145c7d28654871721344258b7a818f031c051943086c711f4b2a40c799e2178405196a90b9e22848108b3d03d23db4592845d089a107c92d84950436031c17c942103260f44a528047005a3efc7b383710a260d8c8eb93e71de62ccc1c54b3d814608e45174b39a73e2cce3de92da964b028c51747959686212c59940a38146078c3ca818d0fa6433c8d3864f15e70bf44404795814606343ca851725f522460b7817b1eb51e563e980a31122307c0c68e99219e469c327879109e6146c3e7830303aa077c94586bd20962c946788f670f2a324c631818d02861f44406803104d2326423b8fc1053e4912501c71b173d270e3e089c29123028c0c696a90d82173c3e9864f0a36078c43fc7cf06d74a2c181c30306d51e564e18fb91bf259bc7b046998b9e0cac59c44e98f824012191ce7d1dce3ee487285ed140502960528b59169e2cf2102d1c110fe3ba47b190051f76203ca8995a321920dc41be8359212e3fec83040a596ce2cfc5b386891685028e3e980a52cfa1d043e787d3234e0814052967d2d2e1ec4448847d083e07a405187d10f290c0e3e0887e814b1f4c8d390cf0606029217ec41f068102963e98205014a077436685cf234e079434c832301c24f6417e86cd0cb2433c9ec845d15e630344048fbf0e9a0274406874d08ba318c24a84ef0896458c27487bd061a0a2c85e4c0d9bf23b9c9238fb895e720247b34323840a412a17ed37108960bf2052c7d3040a1b3419191a7181a07a420f80c7014a1a023c3c5cf0f0e2bac1938af2981b1f3c448c20527b11d3673e87bd1d450c8e8d3965508fa20cc3b58680840b1f4c86791a7040a0c0e1a0841f0689081610287d30d820c0c7b6874103d10c0e10287d32d521b043528303089a11542298741085a202486784e90f9e173c945836b172621fc606842506450c0eb54883324b6086c3b681870c9e146c18187418f9e1a8a1c5c5cf273e05d41c590ed20be4254a1f90f887171d045c943038436173c3e7928b06d62e4c1c5889107e24ae41c780830e9a0b0c9c68caa840b1f4c887820509122202102c7d3221e49443e886c10f9e4a2c351851b234e433c0c88791040a080cb2296a90b9e08e40ec830306d62e4c191887f8f7643fa1b5d0f50f7a460a181c76d0eca173c1688303159e21fc1b54f4fa1063d3c78e4fef88f60cfa69ec097263d2ce64e18af59096332a579caf315ee2bd457d8b0310320b0428f94f88f0f34f4a0a47418f761e1a1d2c74101250e2e1d2838b1672437a7b3d1bd2745299e81088a10f22299c1f44e77a3a601d44358937120e0ed47f790192022502c8074df19be24e0c73b45a98ada52642938513239612842d44eed9dda3d9c86e8f5d219941fe773803b262d41c67cc911d21723a84007c171001d3abe7408dfb21ce58c487e4da3841257323b1c7631d5e368a834cee920d23d8a836c0a1018d2a5622b9699059d1da63b48a948ec710ac6a38c0e861310ac18487bf0ec5416633a86a286130c247704f95889613a27bec04d1f293bfea8681b7251d2ce61899096966f2ce459b4387823a0e1a59cc84716713a26770835b06ae4162202ce89228a44ec7be84051dfd41a68648943212d416e6468cab0d1a327282ac07d00f2193a825cb410b722d1a1b5d0b921ea0dac1868ea0801f0df400750419eba36f243fccc317260e2c1d287871bf643bc873871d10fd297e52f85bd192d40de0f881ef047f06440fc823e9c8b01347224ebfa5323afca8a44a38a26128a7aad08d1eaa21b2649c03f0072324a705c4f70a0a43ca702d4971871376e0c392f089d34ce4b28958709d200d4142474d8e9a40da567c247159d297e52f924497eb1cac3928bf4941b17b4506405f9c0a376c02f8e0a949357d42b7436b9c4a0dac750474d94921d3488e5037a892411a815c5bd168d40a60c983d0a0430244a474ff3856a46327f2d30d23c90e961d2838a9f67)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64c1ca8eed05161c947aa4481889e028caf1820f0d92084492d82f91c8a20cc3b683071b2651ec2ba85130bea193c867816b03264f143e783951ece33c43e8828b03520744846923704da1d8c52f846f25e5113e0518481039e1e3c3e7845d0146120405095e3041e1b24108925b05f2391436083070fa6415486791a71f0a21fc9458fbb039a41b432490990516124459b82d127ce0f0c279844f11ae22fc8c1444fa7ba330c6ae8f8f089e05bc922872d04aa422a3c7c4810d821f4c867920b10fd120636083070fa6433c8d3887f0f9e0d141a086a308cf107c0f84335997e32dc662858719790c1e05181c1060e07143e996450ad90c1e05181910382578c183842d038a378c18180c703861f4c86791a70c9e5914773823f26721af40da845d089612047c6828b0fa20d8c3a68097066a4e7c7b585ed21c90d8e5c980831386330c3e082c3188229946624307814607e4b4b86bd10661db43b2925b0f9e0644af186310fa6433c8d3864f047e1f440e181c11f760a2c1b18a1322da0c1c127904b1ede310462b8c471892313c34685db20150d8e406848e86334a64a8a8ebf1d550c265748b13165a2d8486b8b6285d715b43c787d70ae214a426540a381462ccc32690cf234e0c2428b95e12bea470c327910f2d5259f43d885270b3205ac0c9818d2d2e0d8c05895370f9e4f64b5794f70ed2125c175841d288a202415d9483245a1f44b28849707e65abc22e842d08ce1e643bd8e6927ce423472290e3163a0b7c92288d51cce03a446f831916011da61a082e52889119e5728af115ce2b7c56e94cb2c1d0d8e59991a7061257d4b54967d2d2e145c327818d02d616640518577221e14ec0f3836308ba3f7423d8e3d1cd2119c236cdcd27063952233c229115e22c49409277281e393429f8d9686c72ccc32691a7061257d43e796a927b10c26599864d101a2ccc3268467234e433c1b180a3018a0d0418486051eda2d3c22e8769092a125c41781df083a13bc23685770b5a20245c88f671f7e1f443a2822904da22bc45a928127d639a4a15446d81460c242364b9595fe2dc45b58b2f0a9a2c5258eca6b1da51da630291a7219e0644b2281db0f2253b42d6919d0d991816295936c85d71e4c175877086c72ccc32684670612469c86780a326ae1b34b4b85270c0a20341b1460589060d043c98fdd1d3215ba1b1c0a306122ccc233864d219e2d3c22e853b06c639b424b81e309de20246318f671f7e031c11481a30a7d0d8e599864d0612028c9ab96970d9a149c23396af279a433c5a787cf234e443cb2283632672146c3b4856d0ade48dc14581d70f1633c41368e69273e0cf474492f5163a2b6c1ff8b0a895f1f3c9ec446da6ae1b32233cb330c9a1f3c9ec83099666193405184af0612203422691a7219e031411c965c86132ccc326880d01462ccc32687cf095e03148d390cf068a3db464c8605085a114c184818d03be193c99c851b1ece33c43e88b9508da1eec2334309818a19344048308995f33c46064309a34e433c1a28b910c9a3efc7b38cf10fa210ac18446058c9a469c8678345172220cc10d87650ed6061c327851b0a261f3c3e88fbf1ece5b2ca768cf10c0a0fac184c26d0ec60c247ad4c99ac8a49440ed94ec895f2ccc32691a7219e41540518caf095e113441985751d32144c7ee8b6f2cb912be599864d101a028c59986c91cfa115410c8217234e433c1a28caf18c614ec739818d0c9e1e4427993390a3639141458fbf211a031c7b38c99095d39ce0518b330d9239cc3508e851cfa114c65781e719e210aa769cf351ff23fb44a18ebc9d0b028c59986c91ce6433c8d38345195e39f410b84551da6079c742842525c93b4e3c98e9903c61d9c2b74eb39f72425480090c714623d82742c4ef219e469c1a2864d0a7620247df80c717f63d9a73eccaf0c9a469c41985750a26193c0c3821b01be00bc3e884ca9ce732bc736c56d1d3207a2657d6450aea4942599c7d3166637e21aace891dbe0d5476947998f321e7c5814c11996232bc86b8c109cd3516c57f4e3d9c7a391e07a933096671f643e98b331c8d303660681ea9c8f33c4051869d0fa654ec81087d91c8e17f4a76856d2cca077c0e99029092228ba723c69d1c6e144ca3b865503d2061c7b6821a9c6f53b441949cfad26273a714d68925e52e566328ca519462e5486b8c0e981b07a4062842a975b1d9498d4b91a3ae2e425c0d0f5181a03ac7504a699cda15f484940a39c52028c326464985de57da051c0a31cfa1f3c71490cf234e2eb4807834114d2146c407864f09220634417864894d338a40518e7d175a417c80790cf169e170435e8a6916133e5492d4a69814639f471490cf175a403c82f8b4f0b821af48d380e11f0a0d043e8904b05a258cc3e7845d0fee0be47dd8e4516460a2c808882f08fe33c4324818d0286193c01884f304d229a47a38b09199e03a492290571f3a44845c09086999f391c742837d1ce52c2601f803d210122fe82b88bf02de49140748e371cd239ca45fcf871eae3acc7238f49062605d407488be8ce70a54853464983ce0b9433945c1a34e433c1a096330f9e11743fb96970d464a2cb57847f03d607b40c68e9905de193c3c887d12672146c1458cf102862d0408885c1223a460c7cc86492171170658487bb0b82333c828505f889a) (ReplayFast.packedGroup 6 0x28345ec44eb8fa613ac28d910e89d7017c8f195fb0f9e115c3e988310ed6071433d836a88af115c02f88310ed61a0c3e787d30d4607a2264c5cf06d5115e02f88310ed61f4c341883508ae042424183e7a19e0d12052c0a507be0f9c8bd91810b0a3a8222bc05f23c61016afd8ee687cf16e43ca43df96762bdc5878b2b169a1de4206436da002431c23a8eb285d31f0475e4133a276101427a91328107020c5c9813307be2f14488884b11ca265c62b875f1a590a1e3dc828705d216e44258ce686ab145c2b642fb9d32469cafa856c814739a457f8b9f067a13ac15e8b6914ca2daa02fc05f0146047c0c682fb0e710c1e72c8dd101c6407a17dc5ff00bd0ba67ef8cab18ca2f1c2068c0e850f2bd47ef8cab18ca2f0c2068c0a8267020c1618b9280bf017c099864c847f0d54770413380be0bec051823f039e017c32687d92862017c051821103f254ec32681331c6e1f6402f80a3047e144c32a819305d104ce02f864d0bc2028c108925b204254ec0fc823f2bc607343ec8cf10fba0a1c41982e92052550c1b8839b08ba2b3c5448bf7060e0db40a7813301ee3e721b6cf251e42395c78c4307963e4ef2174c307145d0a1e5a18513166e28ba11fc0a3047e083c053805f1142036a134d3790c9908fe02f823f05f6193211fc05f047e115c17480a32bc60db41f38517254238c432688a1204219540f88e452ca21f6467895f502d6064c3d886bd10660f946d7828704d231842fd8fb308560d0422e8e3d09e1115e34e864c87cf08fc2b6805f0bf619321b6c05f0fba1932174c23f0a76017c05195e30d9208440fc953b24b6364c32688a1204250842f089cf0fb21f74b32869d0e8633c481484ef151228bc17492dd17ee11744dd8229192622c44ba8690866b2d9c7b042e98dd60ba211fc05f0c9a1f6411f42fb8fba0db211fc05f2862017c32687d90d8208fc63b805f0146084436486a50c622a246408b3f24b62f54161833519ce34b44d48d0a85d340bc7b3916f1e7612141bc901285cb41443dd9046847f028c0da82fb00be408436687b1276e08fc6789028847f028c02f8b2505f61b3411f8f1700be1934172869f145d0b96051805f164a0bec366823f03e2106c517423f9142064411f81c3088e299a145c7d129d502b623b8daa80bf203405182e500be070428b94870f62073408380ad092e1da43e990ce815b028c02f82e5039a02b41b788090146145ca4386bd03825aa43d88833039a10b496f87cf0b2259443e887d3288a193c15d83e7278a031471488f505164e4c6088c648517532c5c18b89082a2e5a056c517290e1ec428b8cf10fa6511486782e880bf028c17286ef0a2e1fdcaf187d3219e469c887864f2c6657d48e1816b032614ec29385772d521ec435e845708ba53dcb57828b255e07442ae80ad0ee2125c6788809037a5a341a082e302220b4402f8b15099203a40778d91134a365202fcc8f1c8a1d3411488b1116649dc44788c11246240c05d805f1b524aa4abd8ddc8e9b3f642648e768517028c17287d3234e57d435e96a90f62115ca7b8c392d5e117428b864f032620ccaf186ef238639140b5910f219e07c420f847b083a38f43e8880904da53acb288c61051613c233ad0e3248a30da278d08d1cd22c74871924488af0b943e991a72bea1ec441986bd2d5258cc29385170c9e064c86780a32bc60d1433a845709e24abc0e880ad0ee21f4454a8cdf051113c63e78c3909e233c43e8842b29d63eca33ac83307ca0f9c27892af0ee10c5e3cf82bd0f8626dc4da919511be0f7c18b8c7b04ea30ca324cbf117ca1a2c5e644f1a37240da275d33b15d912b624a81c3091d113e08682b506890c1e0e6849085cb202417242fd883e23e217dc1a901450bde0418b9308623e4a172c0a3095a073c22782e50c920bf43e991a7219e4154256830701460bdc0e6935b06823f0217bc605105e3db405186cd0b5a07349a5880d0a1a0d049a942e58c920bf4225882f0fa6469c8679055095a028c0508f8520da0b9435e8679035e2c2417c82fb0516129c01b82c504990b9625687d3234e028c83682d1039a3e1432487cf20b20bf42258447105e3db4050845d089e0c1caf181bd06d64a2c018847f21320bdc1728d1109de1dc4ac38e3f09e213ac6a388d722e23a848bd9083217213d40748ac089d713ac3dd90512252422c07b8d2a895b192422e844f060e028caf187d3219e469c9968d930f321af433a867916120be47dd8e4505161e1c29d8f13068220347b380c7211a13bc01c8a5f095a1d3252fd02b24891e1e32487d3219e1e6435e8b090146578c7dd828b089e19d418387cf0d4a0bf42238cf10fa2203466881f1083e11ec136904b0f0d0bf63e98649219e469c183880d09220bf424a49c396a22dc43468b408f33113c32480a30fa6469c99690cf0f9e0c1c36696970f62111c3e8880d187253ac3cc86050ada16b42b781d10f221e4c45fc8f9092d1e6682c836b0f1f11ec0f84661a62a4e7c7448e29181d192622784ae89031a645c9444f860e028c1088833089e120432481cd018a124433084928c9351ec2ba85130bea41548d38b6f03a21242240c44f0d92028c108925b05f220cc10786c1060e578c24087cf039e073406294ed067e144c5c88f6706064c549cf803b02ea08ac45888b3111e1f4c867864f0fd2)) (q (ReplayFast.packedGroup 6 0x89479f40a58146081406a818700be4d3441a91e31062515c21694cd1b4615ac17c874d0eca1db43b5802b0cfe209c1f7955719e21f4c79f848303fa0292102c0d5030e017c10285870cc24a8460d87d9106a368c678838b01aa061c02f85870cc2306c102883519e2368c3ec92a1089a114c6064661840a017c2c380d5030e20c42f2d35929d9161e10283df81aa061c02f883523c620c4a6680330fa21f4ca7583df29d90e2e9b890b708963032102c205164a081406a81870146017c9a682250c9a50842f08b391ece20d48f19457299a2e440889438844b0354051805f044a4dc441a844b106207643b28827071508960fe8834840b035402f883523c620c46d1876b0f9e19fc40487d30991035605180d5044a081408280c5068217dc867456b85e63fba112c22500be20c43b580a301aa073c3e785f706df1a0c35140d5844a081402f91e32d66035209acb171622161c58740d581aa028c10281050fa6433c062834081ab017c0518205026a03548f18835095e412c23f847b03d6028484c8d4706de2c52102c205044b0354112452f8ec62bda194cae715de2b8c2c38ae8844b37e432642058146017c8f18225026a028c06a8205039a3f042574205826a017c8f180a328ae2e44418876b269a0be441a842d01aa20a429787cf088e112c10281e5092e50947b38b391f7e544c1948af716962d34595854d16410ca6297845d026a017c8f180a328ae2e449a6882901aa20d417c88310ed6111c225820503ca125ca128b391ece3efc77985e102ea00ec9b581931c8a193c5918aff09e64914194827114d24252102c7cf03d619fc23c841f083a31dc5c88aff1cd22c549d38f75266608143dd8b6b1646179466e452f81aa12ba134c5650b9d04d602f81350d3209a495080a300be14bc0ed94770a2653b4418452f80be4d3406a82692542028c0e081db0c9a50843ec867d1ea20c0a134c0a300be478c41882250eca1dac13481db0ad61f4cb22426980be20c43b580a323c608940e081db0cfe1f4c773413581aa028c081965481ab028c02f80d5026a1984226852f2c3609a2330d5c328ae088a297c05f0a5e5a9467883cc84d304d42978269089a1252297c0d500be028c41a844d2c36017c05191e3044a2024051813500be478ca2b821d039e04d402f80a323c6515c10e8831106a113406a94ed0f9e144c3e990cf0c9e064c67887d129d600d406281cd04ca198209ac0a303b604d402f80a301aa478c64c82258a2e521a09ac0a30382035402f80a30ed24d344148225089a1f4c95094210a5e0be4062833f06062ce47df93150d664fdc8768f6121ee027437540d5814604d406a87950f1d035605180d5026b5aa4a2b40d580be028c3c38795234e08740e6906d03563ce4326805f0446113470d813500be20c4b5280d51ff64d348f182f9089a10b4867928b2c660dac28d880f0e8e2e043ef8b288f2b028c0ed87870c9a017c051823902061e1c41a91e3106207dcafd876b0cfe433c1a28ee68f1f017c05181cf04391e1e3e9805f106a11349bc47698402570ca2b476395fa2c0c2c38afa8d33120c41a40a381461a64326475fa0a639942c290448d331f6434c80a328611d3628b8cb88e733ccc79446b38f761f048fe86b31d051bae0b692348d33028c34c864c8d9b43ac3e091748d33017c8f186988a5f4a84100852e8d33017cb5280a30d32113436686eb00be5a94051821f0442061c0b2802b1142037a375cddb11425a2a366c2390d311af67df8c631ece4dfc59c4699a6f2028e67880a28cab06ac43f41338af648ca056c231116622d44818a17076a4312051c7d300be20c48f188350146032c2408133015a111c226847b03ce07c434b8c39051502b6099805f0fa6478c41880a30902144c05644eb8326193a099c05f02664d3441a844d0896111c3e7842d172a2c8a11fc55d03e104ce02f88310eda1d94099830501461f3c8f187d30902144c06590cf0c9e064c714823f0fa209b211fcc0f262a08fa099c05f23c620c43e980a3090204cc8d391e301be00bc14544818ed61d941ef856e8267017c8f187d307be04ca22bce471b350f7e8d395f48267017c41a87d307be028c418947b03a204ca1efc187299a0c1e019828a8267017c8f180a310621f4c065821d095d032e3b58765234e591452440a380be20d441887650eda115c051869909d6368c35e847f09de4cdc8f186550b9e364c22e934d085a0be43e987cf088e112c23d892d09021a141ef8307045222c44479277219e469c8258b23068204cc66782d110122bfc06580b31b52410470343079d8e397403f83070b722c3235ec0a30fa604d234cc05f106a028c33dc7d3089a04d2183d0351b264074183465580be20d422b80a30fa620c43b6876509d61e3c09a44eb8212120c1a2833f038651ba09ac881015b4f1432740a388ae017c41880ad026a4d3441a842d088e112c22681d10eda1d9418287d1014504d602f883508ae4d348f182f9015a113498e844709d61f4c702954103e2107c8f185cf209639a409a40ad90121f3c275805f08ae1f4c418876d0eca02b40e883050caa017c8f187d103a2433c2e786a304da06d4825880d0ec519568f181ab099112063e8900c815b13ac22b805f106a368c3e9934d23c60be48d385cf1f0a57447b3830320b6120434c80ad1672) (q (ReplayFast.packedGroup 6 0x20bc264928b03d208e411b91b321621b1cb3b81fd095a2e043e08eae905f0bac1fb808328f607a49288363847242c2175c3f701061f5c175856d03d206443e795ab0cae143411c8f3908360c2436396772d4a4d3498a842d03fa0d8c74b43f7810620bc0f492930472145c0c883f70cad20be05281e88e9b3d3c3a6478f95162adc3448a988e9b3c749318f988e971e3c817446d8436188c110408381061f642364083810607d410684952cee11b4335c7cf061111b604181f5041a12541f2d6772161084632081c3945e537431c408381061f6404186410386537451741c38106043e3208638810707340e194dd0f0e070c363967704120f940fb842d07a65aa49a696a529ba065c1f986450c8e1f3c10885cf09924a2c08791b301062e02108c6c7106259dc10484ad1759070e0d581c30422119e2118308862f050455f8c7e861305044218c7e842318e40e1c1c3039a1f3c10890b085074a34655421184221b142bb86470c8a07240cb860b0f9e4ae424a842d07ca082414183170b510a0e945828309de117422b830908da119c33584e6850739847668f3d1baa0a0c4d9466b845222bc32a897b107a1abc67c8bf12a8a3202273cccb107a3332236c4571bf63a0469e9004862f16d43e785f90b9a024c3e7845d07e6119c18b8655087320f49b14317851e14ec27784570aee1fdc305846d0e9a10e41148799299622c43bd82bd24ee41bc31784e70fd20c5c392866b148e4912256c7450c5d084610883f78f9e42c2108c21103e6082424a4211838612b432386450392182c24a8211039a1f3c08785f901260fdc29d880906d50fde277845d07ee1f04233874b237a2c9c76482b117ce498a3a5c7c1172208a43a588b1064e49dca6580bb1c490fde5c8874d27aa0fdc11488af1162226493b89b31ec236e40a58e40895b2024256474b8caa20f45f844ad8f9e072425690b10fa233c42e787cf0a7657d408580e528ea1914a4386470c16117424a8467041209b431787450e9620bc32a883d25cd20be277882f23c230da417c229115e22c445a889924ee50ac09d8db923aa369a3a5c4ef06121d2c413d4cb064e1e6634c8bd8895b084425690b08f2b0404afa478f9e1636146c38e15221a27e483c4787828221844268c9c8ed31b142d5476396fe08a40bd8ef68e9b37ec7b18e811dd204ec93789b28e97432c7b291011dd643a415192d48dd7226c44f9277110e02dc1938a788d6702745e7467b8cf616f4a8a469997ca1a245f845a9a8f616a2341ce9b09f63a5219ecebd067a3ffcadd8ffc8cff3ce4062928a8cf7382c45c4661a1fa1ef48c4465597520c9c5f945f994662af22f2d1fd22ca46122e0cb71107a2dca175c7d70a260bacb264587909a2a9a2a4c5050e6914d607480f51d0114be6d9813b1c7112065ce8ba88873115c79b8df086df0dbc8c08e2b0a8e45da1fbc3f7200d101611888b3116a21b4202804b1d4510164368a1700963a7a1fbd0011b9a401447e8e5487df10e42198bbc87cf340c9fa8d2687bf3eb480b8ecf1fd228647fa438b999a32fc3548cbc86df0dbc70f85431c4d0dbe2a4854b22e50cf675e81151f4d0ca687890cb1f7a43f477590e902ee56f218cc17b02de3dc2184c4571d4e43f47159127209e05ec9104305835206d436742fb81d203bc6cc405f855a017a134d50f2575089629a8680840b3a449c18e16826b00ec48540d598ea1a2c64040cb8eea1dec5d0405f99e209b2002c05f23c60014102864c8147145c4f640058146032c0f0805f106a028c0c680d5000a032c9a688310bfe071c112844708961f3c18f876b085a18c433f8cf10fa2534401994eb04d20314a7685b518ee0c2419e852f065204d415e877b06920bec9128a650a462d2217dcc7b16ee0bec1fd935085f72d543448b7684d3017c0518005019620c406a81d3106a063460f85ff038e08943b5867f0ad61702112c8810c9d032e02f80a310621dac06585f903961f3c112836e8197001406a805f106a028c13480cb08f617fc0f6811f0e9509a641a818d27810016051800503be074c7e080cb81aa12ba002c0d500be20c43b687650146032c0f1830503ae3f04051805f0bf2078c0e588310f9e1db498a8cf129a200141f783f68197028c06a818d019609a408f81c90bfe050c25782f98786125a134c0a3040a0bec134428d99e21f44a688033099509a602f8831014608143b5867f0f9e13240c682688197028c0df805f10621dac33f820501961012102c5ff0145035602f80d50cf620d206ac0a300be20c406a8225040909a628d864e844b07842fc8e990901081605180d50396017c41885f90f9e1dac1b740d58146017cb52838701aa515c0e981c70439035602f88310146035474c8bac81ab173c02f883101462024a3d87cf01aa17fc32a40d5a8f61dac33f85ff0991029608595f48147017c8f180a5167a035402f88350f9e028c9b8844b27b1028e02f80a3106a1f4c2268205020a0f9a102c05f01aa028ca2b934d05f2061c1028835299a00c4b52828d1ce2203440480a5006649741348b3917223d9c846803b02ea0c62102c0a303b6029602f80d50146029441a8da3040a15ac0f540a5814a081405182250906586a112c05f044a4a8406a80a5030e179441b422587be0296051820501aa061c02f80a5106a53346d1802b2aae) (ReplayFast.packedGroup 6 0x3c49a043c5902e58da1b9c17d239d034e07680d286db05f462d436b8096217a1b2c29b13e50d8e1489418867b2a249be4329840e5ab2191c80f22290c6e2888f5886130a4444543078a5247fa180c1831551000e0b9800283671e340d940e381e6038a175c0ef13310b7e3b78d6a8423346c41e8d1883b30764949821084db22cc06e4265907a33e20ecc7cf0012173c0ec83730b8108de9328c5883b3173c05294750c8a521c3ca81d90c8200241088237106220d45d6844b095a0c1c9444237901a188c31081d908ba19043228009092a112c223841d083e08dc13288090fa20a34b288da11cd209b2132c1d9083e107431186211c8a115c22e8641001207a42778c391b5e099414287d110122824a7584f0846f076432087cf0c46125420f841d0896188422e8645104e08dc40487d1051a59446d0826d84da378444842378c8207643e780090c461254223841f104e107422586211c8a115c22e81e909de30e46d78265050a31843e8880929d6423433a421180121f3c2e0420d96e22d7c3448b5083bf34ec666868d19f5076600484ae815f39bc7498e911d1e1c0c3f4400983be0b7c0ef80af00120d942ff9326815f0024057820d090e2a8c0ec9677061107661068009090e02bc0fa8d7103b2064c0ef966b0cae4c9c28b8513084e15b41b5420d841a19041b1420d841a53741088a2918fd0846004820d08f2537422e80af00a6182c322880f16de0efc3e780fb0202031c1818b391ece2eac457889913664c04207841f03d21e64a658207064e256c7af420d801208346789326841b02bc00481930c161914407930104220c0c10681cd275619fc7df83c50f9e10ac1eb88370bca197c0d08ca1115a211448c86b0841b3d9c59c817506064c0463180c703d206a41069677045622c493b8237084e42c211bc7cf251610ac29d82d12735084605782110f2902be00480af0c8208dc2438cf1079a0bacb52830885d71b1c1844237815e19040048cf1046e0b7e21181c2846f19041e69641061102be0048193015e121c0ec82372cd6195cab193270a2e144c3b48427260215b42644237801202bc0ec8487101e08dc18193010f9e4a2ca3d8842846f002424380a504231f3c05640af801202bc0ef81cd08da11e49938427038502be0578009032607a40ef966b0cae558c04885130ada1da40d584c9084e108caa141df901a0022057c0090326145c2e940ada52642c2004c0090c82070c3ec80098422077c00483010385002610881d90011020e5f8883d17e5002632283010422020c6b880092cee5374b548453290e0ae4657928a8013191c32283010422020c6b8860b07e64bac05780ad019203ec9d587d12162117424a842d0432084ca2b857705be13a418191b3056208dc20f800885bf02c433f94cb0196228419382bd05be20fc3a440ad815e02b415cc809060502b604180af05d611b419e845d085a0c046b892eb0c8e191410880b107e64a2c3c7867f083a030c04994cb0fa21dec4508327057a0b7c46a88df0e9202b47b38d5b2002537c5378a6b0af23052056cd7129960bac53d828f114211b4216877b064e0af416f88d511be26b41378749063623644c187d1251614ec5c887f70c162a74056821d0c4a0ae4a7594ed06520c8c38c85810cb90ae601a826b10120ae2056c22d116a188431184ef06da19ec50b80ad29be4174772835921890cf618090b0815f0c043228211290e1b14057859521621254109862e801303d43b188af001225ec21c86b4815f191410894870d8a15dc96f85670a7654dc0838647060202c40418d710c160fcc236821d00aa189404987d1015e0a3c8e690b108ba1114062841d0cc20cf470e858708cd0cf6a6588a1064e0cf47fc81771d79198621683f30cba14d43b188af12f6202433086b5107a309c6408d251a5a435c5d340099b1e449c79180092111197697594cb0fd21b5c450822d064e29bc45783290cba25ec357458780a2012c74e44679d9a405473090052076410c0bb80eb01b10c0610881df0fae084404184670d8e4d34b5494570f9e56ac65481d906063efc59c8f6717225a1408a81570cae1c8c28983010d99119e3e78466846f4324774906106b241a2108c2370bfe0842184c5871ee508461088237031a1bac0418d710612565c1b54843ad1e42c2417c0511ef90c2611b842723ea108c0c687cf0cae143431786c706111bae1088237031a15b428985fd051a195a108c2370106145c10886772c66173c08086c5213e0872108c237105e084411b81d51086107424a91f50dd61e542ca82190c5d1bae11b860b010635c44178517031a195c421841d29a2044401881d523ea4ae420f845d043a1b143109475050a099440486ea91431a645ee883d17b51bae0c6865703aa14ec846828d1bc222443de88271f463aa48288e2d0dd6551a448ce4508ae438c61b88912489210e11b887f10861e542ca86c50c5d21fe67891f49087020c11b882f03aa087441bc6c7216120be28b87d9031a0fde3e78656846f08dc32081c30fb208da1b1c7d903850bae36285ab0c4a087211bc0831ae20fdc11b86c5252616a417581e9032259ac233836a85d708dc949808303d21f3c1b1423785d608dc04181e9040208e41f242eb846e020c3e781e908460804b3b8308846f0bac0e182eb07ee020c6b886450c8e)))) (q (q (ReplayFast.packedGroup 6 0x2428b9529252611ec24480d907db0fb422bc6c50b810fb610f85172a520f3694985c081b3002428b948d0d3a103c20e81e30aba54a4949847b091212140868055030e189467b8acb0cae372c9d987d1055a0e4c06c8335846e0b9c4ad902d1fe23b0c6e78c2a85cf40647fb8377206503660048517291a54a429d8485091211eca44855d03c6103c312818700aa33dc0868dcb0d3a195c565828f07260cd415693b3252611742bb83cd010608dc173833301b203bc4ad8dc51bbe380c6d6835923d1036664780d907d90cce4ad833281b303641159245095a22c21f6c3ed248a05d40bd8ef087db014402790b285cf1c94173843b18f50f363128517291214ec2bc858701de256c70c4335a52611b42e0433382ea05ec77742e78a0213ec8a940b7ad961a8a004c00903ba02da169c4f712c1076627b921c816f00240e8800903ca00242fb80b705a600244128a2e816f076405b82d32cd6146c0c3816b0012559430582e706662df419a42e78a760b9a0ecc2d303b10cd641286388667108c351432faafe30fc5e540bf813a02fa193c49b09ea136a174cc65178e329451d8c3a85cf318c173822b116249dc26287c1066a3ca429f8db885cf318c1738f3b1f5213a476442e78f820ba479a8fa709923732169c809016d031e3a984da816f031c17385cf2526002416980b70d3e18e2173c0090d3a0b4e06380b703b3002428b935d0bb232a494986a10c71031e05b800903ca078c0e881dd02820bfc35e40b78012077432386410c8a002430581d90c4618940638f67065e078c7b394890a76158c2aa855d0fa2474c16980b71b9a40248038fff1ffa39542c284d6816f15343de9045207e39943af8a91125e246c93b8885016e0c9c8ec42d39ece1e5400d859b0aee0b4c8048fff1ffa163c24d8a91125e248cb0a8fdb19e20b9c64242d3851e0fb42a680f10f7a3b44822903f15220364497817724ee40641e682af1fd5031e3208009018e0b4c197c5cf0f9e1292169c53b0c8a0024063948903b2189431181e3065e0ccc1698dff01de161c75d93831d050b4e00481e303b2188c3128645018e522429d832f06661574871860b08ee115c16981751b4e3b8c9cb8e3309af490493a42d380a2323c1698df51bfa365c24d858509ae13c44bf8231108a1ad2169c22b115e22c43a99277124604ec1698e7a88ef18948718c8f0c46191c3058795003615dc147858908ee05d40bd880d1dbd16266fa8dfd248222cc4be86b5108a08b223bc0512ce10cce6fb8ee502ea2fec0e88fb6865f157429d86452912189431186470c1603d43de85790b0e0cbc03881751b6a3c6471d8f2709361614a619624865f1ef423b80f5191e0cbc7178e211b3a13d42c284d725650cbe02887bd08ee16242f284f5065e38ec2c28f26865f2eac199832f116117968bc85851d3516263de80f50b122a4406c892f065f0cbc60445899e320bac74d45878aba14ec32294890c8e1e5400d8577051e161c0ba817b101a3be22c3cc8f01b2161c71040d980a203622c3cbfb03a23f2a2bccf1b1c4605d45fd81d11f9d129625286a2866703d4199449991622eaa169c49b28e6136a063c00903c6076431186250c82191430581e50bca2ce40ba8631018e318c11588af116a1d4c2bc853b05a6126487c90f30a8e1bd42c486cc89331eec83f90ed00e61c9c26d84990936550487242d3967205d4631822b116249dc45788a5116a1a143de87b70f8245f40e880511b1a1de463180c7167205d401d8fbf0d7a026408a8013033e0cbc16985dd148a490c4aa84f50bdd15e65fd81d11f7d0cce199924489e3140445888b3124621b439684b6866b05bc11588af0ba622644d98da686670ccc4f141d98012074400481e30c8a182c0ec83351ece52242788dcd1f4e3af44d9889b113e49dc44389330af2039422b90772bea15742bb85951ffa2a447ff4579ac7e14ecb1985cf020215dc9f58e5489e313c43de8fae89e3153407884f08a9b1ef46ec44f18f7a376476889b31136227c93b88872c7e559c29d83272c6629e40808e64866b3d043de8f3483b3191400483352912182c0ec80e501de03d422b95f50bb215346e185770b2a157408d8df7254e37d20ecc00903c6191419a94890c160764278853b0b0d13c62bc91db09e117fe11585d3915e22c444c9277284605222c3d6330b9e0404362821c866b002419a81e518c50cd619a860b285e3efa0ecc60b03b215e2278c73909e22fea2bcc54d0af250bc6e145798af21ef46e4457982de046caa38899115e49b22a6cdb90f7a37020ecc6450012182c2a6816f03b2484c75b92a3136507660b7860b0af211dc910858703b239422c3c57902de488472881010bb21a842e0457982de046caa3889b113249dc4579569066608a22a6c64100121ce42788bfb0a76173c8cc874089e305d475687bd1d690cd65bd833489d3374c264c9b324de58fa262c8af1162226493b84c50a7e3cb44d98eb8898b371c6de84af8236551a256c04f000e49dc05a8dea890f4aac2d542b9864e2e3a0ecd2930f29002615c842303b20024a1844679586050215cc1d9145e07643ec878683b31f3c0ec864100120ae410683d30b8110e6074822a803b03cc00e40bf81ee28e2020c0bf0081038e27b80e2885710ec2a642eb82ea0baa213c69d09890f660ba83d8879b) (q (ReplayFast.packedGroup 6 0x5a94b3b96cd17da314c2168d2905864b3413a834f0fe61d3c2c140cb81960202087cf7b087a2452071d3b90df902063e780810012038665980d9a5fe329a065c3d303a22df2040c08129ba02de0048b6c815f465c52640ab980610fca6d925513d608bc2d98a4c8103103c20f87cf0c82002404080ab18fa33d46998ba3198e1a343888c5316da02b611c92b88103103c20f841d0f9e190400483f3015631f46118cf51a662e8c1a580812d623454344802f805e0e22040c00917461e143208cf507e6338c43e80811a2902ae0048d3481171f3c69d408184e62db2017c43f17d900260178423001210a419f407f815e15c2017c07f015a00bc03f8641145d00be017807f27b100be040807f01b2022c00480ff00a6182c9e282ed11020cfc06f8dcb1aa20bd42128417005e00ac0d380ab2a82534490f80b725163cfc0fd82010e9a0e646ae82f720f5022e040807f01b20024045930125160f94980833f082e109417982d105da4f1421690b10d8e4d3422a892d26420a1c88e8ea11c4a42e4841809701ce090c059887924ee230c458936501ba3c740ea90468117002419f841703ba0744351846d0d764f2c10e876b02be5a3c22c408180fe03640048081278a03fc440833f01be195c17a87d1005e14b4a7596ca810301fc06c80090102022a057c5292b59022e858968f2cee15aca3d408180fe036400481dd03a211b40f281e3063e0fcc51790b10c8e5b34b47845308aa1b1c2ba82ed067e24b47da82d1084a4c8404082e9109611d45f88d2d18ae23ec640408197c20f7c92985810af6396a03fc07f25260364040810f083e0024242847b238e103c20e92930912022c9fc84a50d6e4a2c2e082d92526182c362815b22da23e41a094d11fe60ab40f4820707321d343dd895b22cd022e94985c12d62107c00482d92452121423d91c70192103c20e929309121174362815b22da23e41a094d11fe6195c15687d10d2a032c29d831f07e6020c11b895b011616a405881cd015e532c3f480212d6e31e2057c42105c9022e0e881e50e961eec8198e191f920ccc5fd4081801201fc06c848908f60f34362848680ff01fc004847b0912121406c841d083e103c04093f9015e471c22e863909ce081432286410c8e16e48c680e101be0ab434a802b12b653443a5408180fe002423d80d90c16022c311808101c65a040e186412861070e20f840f083a11ec24484850d464a2c0e181c91b5e36ec825874c8387117482590471f32456c750911d1fa20de4074823a81c71704040c08b0c42188c207841f083a002423d8489090a182ca6e846d038606ac0408205039a0744320928b05cd022e004847b106a08142e0800908f620d431c8641081e1224955846d0356088c0e8928b02be256c2a0407f801211ec244848501b201fc05791b7238e18e432286471b9633c406f808b014e0fc2057d4dd0b4d022e8e380c908ba0c7c31c86410c8e3fcc8c687d101c2515c06f8083055a1a54017802b046e256ca7594d10e9615d43dd871513921cf4610407f80fe02440458af3001101fe004847b066a20cc06c807f0ed61d940e681d10ae101fe00480af066a107420f847b10661dac3b280d92d960fdcb4094dd1052188431186a50a7611743059431162a190410687cb168e0a343fb8489083e121422e83f309de01fc08281e506821d34404828f0f7640ac2df840505c901fe6c984ef07da01fc7638ed906b236dc7f180e31ca50fde37c927287db08a445b84c5135e1ee44278b5f2d7e2d4219ac5c1081e107c20e80af0c42188c004847b0912121406c8081043609cc0e681d128f60c7c3058639040a190404182e729961dec15e82110a461a54041863925d608dc4ad92250fd2202438942e78c72364c2778e4508ba15044ad837104d231843a685bd144649ec9228f4b05363dc2102cce9107a339a057c00908f620d40578204851714ac9e542058012122423d8334815f002406c80af08f620d42e040af801211ec41a949f030e0154312840f083e107429d8489090a11740af8221039a07440e4810f040a024c6e58717056a0ab40574205906a043c2b682050ae214a4145935c840b51ec2b68835293e14ec3c59273021e022441a862526ba53ac01a8285266a2024057c95b046e1d2c05787bb05ce45a4a1a8e1881b3002406c83ed278a145c10243ed81b2002428b80ad2a5103660048517291a556406c80090a2e54a423d92930912115c3178595066b088c2e040d98a2e061c06c82058fb20fda06cc0d9066a002428b948d0c4653fc0c380550c4a073423d8485081e0ca456587170a2e04346e58cf72a524a4c2bb948d0a7618e404186410726256c11b80af040a4e0c6f487e8866b074406cc0090a2e036419a87cf0dce1f6423b4335866a002423d84890a2e54a494983ec866b00240c3805515960ab4312871719ee145c0868dcb01b254a4949847b09121214a468423083a103c25684c9252607a42b395370df618e41e08334895b103c20e84230012061c02a851719ca0364a94929308f61224242845d07e612b4264c10f23e912b60c3805503d22b2c1568517291a159c058810d1b9654a4949831f0c72020c320839312b617048cc846d0192163c15d874908422384a5694ca88433c3c7e3907b23d103660048517291a0364210869b0f9e11de47c865681b3) (ReplayFast.packedGroup 6 0xbc36580212516031408781df050e34ea0efc3170366256c97581df098a12220efc7990f520b0c68c8d0b1a66315c3f68827069e29344ec84e513d209bc13a86651a5a19b43d794d51a49043e0878d3b098a33ea010c1ed0162467c0ef828d021e320c69d8d35175231643bb802117e5043e146810f107a31f46838d1518a62e8c2ef87ed069e10f416096630b4a27943ab410f974e342c6408d3318ae1fb43cd810e83bf031469c895b0c921ea4100814103c608442738237107a14843f7882d13d21f44261402f803e12fc1ec81ed0d4a0bd435f841b09ae077c01740218caa00820efc4d1077900be26b81eb070e07b48ce81df27f200bc10d44d783d607b420881df19e20e1c85d802f885a0f5441e802f19e90f566858ce709c627a44a289e5102a173c6858cf919ce34cc6658c57184e1fb42ed96a307aa16e46c586171aad1346340919d099314dcaab44c39902332c5f893191a4912fe1ec841b05ea1e840d344a783da031469c928b03c62104243c7d302810f7e22481ed03d6515c67891f504350f6600f9594849333342f18c40836731d4640868918e1007e678841b003e06cc17a81f1023e050c0c588be836733c400f81f1023e0c140cb82f503661b2c8d482492c750bde6408c271a760d2c21f8486849307c409f824919ca0b142618fb2858b34e406a83ed0c92078c1a5843f094d092614482c5091a093c69c80d507da19241ce834b087e419424341b3803e07c408f830505ea06ac20d814303162dc40d3824926b652541ef84a9036620841cb8491085a29c438d881d05ee20f40418c830dca349a17bcc7d17da1b9469040ab82fa0b22050cc8307fa30a200fc1970d4a0bd418281c701420f6436786cb2352115c107801f0fc21f549b48316803f12fc17a801f034e4a2c1468799094a131412080ab0f5e0bda262c6890633084468a40ab990234ec3d080aa85ef149c17b85ac803f12fc14682f50bc2182400f80c309860c644ad901b1eee3bec934961686330c641ca44bf818a34e494580d50c921f8421f81e307da0d2c253c83d090f34642728d0a87db309c60e868b18250f660d583cd96e62dc441e8b6c872f309c614883d18450a361cb828d080e4a721cbcc27180e0ffc5c242f78fa246c2146cba707f6320213bc3c3062d0926252868d09ce331a120d6d10bce17a477e4091818a1f4426784cd0122569205bc861016e31c41ff8b9a834f050443081a683ab2cbc5b883fd1629028617a80a10d9646a4199928b094a21841f684908143041c37781c701420bd40d586d307be16441999537051a129c1e692c10492092c6788e7103aa129422e88610bce17a41f68e351dae3c54762911901d213e469541d58496092429d86d30b221bbc0ea90231d1644f48398f01226a428c07481750bda0a4452141d584924f9c12582410da616442bb83df0dde0c1422e82e3185e0bfc430848705ee0fb41ec84ad08b60dc43e893db072e56e447c952f04ee0752256cf0d22a9129e0d58333018a270a252ccfb0913099467a44879d9617b481c42e399f231c41fe8c1680bf0b8c02f4477880a11da236c3bf14b91016202846c88ef3eac8268f3d05da410c81d811b1522524c04244599fae461c7d0845922fd11b629a8229115e4a0444c846d263e4fac0068fd51f9a4fec797446d9c9e3a947248e9d08b3046c9fd445784161b3a214c185077e4bc2212ce1127063a32210c16f0451106e3e98a5c880b05f40b78f9e87ef413c71582c981de3f92162c7930ece48dc2b982c9058a12fa1f6c5cd0b962dba1f2c49705e90f060868341054e0f021efc5970da50cde4088a5c851b06ac6b6828d0da509de13b80f501d239fa13bd00301d6397a0ead08d1ce20f9487183df03aa09dc46488ff11d20ecc19b8bf522490f968f88075222e449488d909d126e502a1efd0b50a0242fa146c5311ada0a346a743cd820e41b20ead0e3061a07521dec2f914b90d561df8810866b45b4a464333aa6e071c3044319877a0eec04942f785ee0c64585840715bd0c661fe83ff15b50bde5838b3085eb03843ec866a85e71f3c43042ed9e7a410c30b904c85d320642cf42e789a2187216dc31905b63cf2172c2a125490b36aca867c851b1644253428ba78a4c82070d0b101c10a1e68d86890fc233ea139cf971a7508eea168c82845f08ec1178c6504870ff4607423b9902309c1fa8caa845f0fe42018c06840b3c44888835920f9080641d80cb819634ea0f2c445043d078e6998d150d16331a06ac0d518d507766998849194d0756341850109ea3a7a0e1cf0f2062585c7c441a7859a33ea071c18d0a2617f432b40d98a260d52065c5e318ad02de4308cf880131f3c004408194762a92004c009016d00be3468cc68013036404080090d76032c63e8d89005e329c5f6843119e231f46998c2305164e3c206402f805e34ca06cc0d90836038a0adc19723f5038e06c800901c6069c69a40e3881e038a06cc00916da0024320815b0d8a1b1c3e78d3519c6345467a83f31a66036443e841f100d06ee02980590b55056e004864119ea02043e78d1518fa0fcc6998689005e056c06c402f883a4e741f9847b083e20d45d1802f1a69032e0dd84171fdd02060658081034f00249178b6c819700243208cf518fa02041f9815b019634520adc5dd16da4a4c67188190d8e))) (q (ReplayFast.packedGroup 6 0x32c1068b7316e220ec243402981960bd40148041018a07c409e81bd19b60104062853b00521f8416880cb00220bd422e80910366070c8a590270156384a0e1c2f50fc200440488799018a07c409e81bd0fbe208416192eb1a1634ec68c8d3319ce349421f87a90a4646ac27141bd8f260314ab985cb0b9a3394049826129c9010601487e10082032c0cb801105ea4a2c048838b035e4a1c11d81bd1a3634d45f9954526d2256a0dec83d150d06be6768cfb0d5233ba048c35108ba413c8c3817d045a069c45987f70786240c89383af076a0dc414a829b21823fec84440298082069416880cb032e004417a845d083600a429d80c503e2050c0b5809101aa06bc81282c91c2106be3cc82f7094a1a240a3c9911a3502461fb8091204e0b24709409185c61a6441082f68053106c02080cb00220bd422e928b00520bfc04880d5229240940be822d11664a141b4913f04a206bc89b91f509fe3e0430a825881ab463c11d814703850246430928b034a0b440cb845d037a413c8c381c303be03542e780912301077e0be91770bd63c8c0a181c71f4a38ac1b782c881ab09448bf86171f420ca410484290b5648ec24640298082032c0cb801105ea117406a81bd0716077c8a4902502fa08b4459928514ba1fdc31a863f25360dcc30a9137228600a491d8209085212320efc64905ee1a2c18c41bd858a453206ac1c301aa08ec8c7814787fa09ca06ac45d01aa413c8c3817d045a22cc9428a5d0fee18fc94d850709f245dc8c4917f01521cec8d640d581aa0fb41fe82f70c91010667880cb223e004420d81a7028e03143c981f1023e06f43e88040828f4a2c0ea914c819706ac67880110196077c0a341af84821d6a0a3c41b051a525c252914d2296051c2f48f05035e050c047949f098d032e67880110196077e8cd80868387342c63983fd1831032e20d801114ba35b43e89497019613340ea8147a27212948a685e72295032e06294952b5207c2048cfd31aba0ff46b94087aa622dca008c0110f9e1f64010c14118fe210493f401fa5064faa008c01f05ea004436786cb004202440f58387010e070caee895a810f008404881eb070e021c00886cb0aee1b3c00f82f508ba086c222814701960a348cf827681974524812817d0195051e17a80110d9e024401081eb070e086c22281ed010e1b2c2bb801f08ba0b6c1f2810501960a348cf8317129e2042065d0251d1a03a40a340918042021c00886cb0aee1b3c00f82f508ba0c148d48457041e256c897915f20623e24748828d02fa08b4074835111624c7c44780970256385c0e38f0e810f004436586cf003e1a9417a845d0042021c0f581ed234a0e1c062895b0122070c3ea80ca8387166410c85a322b63f1c8af8f8922b2185c91140cb85ea004436586a5003e008422e86cf010e46940f680c512b6024406081eb070e15dc10d80cb08fe0b6c40885450fa604e4126902524d2051a09ccd191a1633e469d8d331996315c3fa91a08197004436782f508ba007c3658021010e07ac1c386a5234a07b4062895b012203042bb80cb02720f941ce8b6f241a13841818d2918fa34d46998c5317da0a1c1c241479f863a347a19024827304e42029047209a3cf4176922281971b2c2bb95371f2211da048c141062e0924065919f1076343468d80a1270d021e36585770d9e0c148d48457041e256c8af90311f123a440be822d01d24c7c457800d012e226470b93fb038e03148ac81c31e1e17842f593d080430bd400886cf08da1ab417a4011803e0bd422e8659268600840f581ed0122077c1c380870d7e33c41468fc3229240947c0817d045a046c45788b11132229449193fb028e0684359819f227e0d3c746801121a208649fc9137225e14ec27f843d06f212dc69d8ba922c230a20efc1ed05ea0b342248681092614ac264409199e2021c01081eb012210440f682f52686007c52e87d30d7e0e1c35282f512b6515c10d822503be0f241e3847f028600c412682851f8645248128e8d21b205f44ff41df8d4a0e1c4ad822528ae173c17a845d092e0bbc34083b7011e1674417824d22924094883914324d2077c83a43b7870e11740a1803123d60edc7e190251f02441c9348a3121490ede4ad824d850e0282112c3d51a7504e67278fab1f9a3f442be8404812300840f681eb05ea021c35f86810892515c1ef876f0926086c09c822505de09349a286ac810f0b34010c2f52686007c0d58087012200843f0831707861fe2010d0e1051a0082048c08703560bd49a1801f08ba0dc4678828d2292409452e87f7077e1f4c88384a501220efc0d781f1117e050a048c17d038e55b47818e8d0076012c07482331166240c1d784b50bd633248a79085226d021e0d586d30aee19e417a9343003e0244043853b018a4d2c3778cf103aa1092048c41b062e1f5417a93430356007c870845b03aa44ba043ccf105ea106c0d586d30aee06bc9a1801f08ba069c1df809103e2307c0a182db010e3e949968d9303aa40947468d3d1c210a1e41e881f18fa308c108c40d17d9024617a841b034e0efc00f8211038e069c8a484a5220e3c0c1cb85eb1992024489b421183560bd49a181d483bf140c695402f83da4fe40f584490d02086c29b91f52aae0edc246402188b644ba00fc2f5003e4d0caee86ce803f007c0f686a5097e) (q (ReplayFast.packedGroup 6 0x27c2040cc25063e11040408a1e8883112c51b443f822617b409644378922125c21692d0878b0bcc132c1af18e2008467d826516a2114c0d4935484cb33e421b81af18e209940d48b5084cb06bc6388021279a33ea010c829004106be0d78cf1182d06ce3d5832e835f06bc010c02119e906be67a81b3035e099467941af836606bc3e78cf917b210fc9d289111ea60b0c2158c4714a21ec466c83c519de59ec5a8443f835e2f643cf82c30f9e33e41fe834b085a496c41a883316a233cc35287b10d821b1c66c8cef19da077e3f881de835f06bc5a84265a4b611345a841b399ea32740d9884b19f106ce64e87cf03660502010ccfb0042099221bcc9d109633d20d7c141035e2b0a211c1972cfd06be3c3814105fe0504226954b2256537421194610fc633cc66c8ced0d0a06bc67743db87b619c21fcc3f925a65afc4b9875524aa493a219c3bf0472107c248432f90324812130c7a30dae148c40c878505823b7413094e913aa198c55541df89aa1b5c40c85df0a4626fca2394e91282077c3a7410f8dae1fc408789c683c70cbc61a81e2885f222453c4429ac961b0c27641e383c610a41974411885e1042214cbbb085e2f0209ec349027a3372212c41d24ad106e2ed824888230fe4b07440582424854994920887ff040498743e988fe12141f443f78dae0b0c8c943ef85864c2a1f6c49b09b50f9e4a385c6802b261400a41b9aa1a06e21f2c7f104810f7e0be8a1087b31fc430f43d581ee08ca1dec4f9255904be14d812e87771eb461040c7818e21721dcc10d0a2e35421dbc51729110e261ff838882cf189c0b343b580fa01dc2ec43af87de2f442188c6c85b705043c382da874b13dc26c93490b8d0e2e59a910502810e16285838486f3112c1dd837886df060c1b743858aca54ca1bcc7a707350dcea188b6c86df058c0b3803111d506e677f81b9006d0da62b0825081ab28bc06a435f8bf22ab2199c62917ae2042194c593286d0c666d28d9e85730ae45e04317801218aa182c58527d50c0e151867285ef1c3c69b42ed97a62f943558bf285c7062c2094003809a000a16dc2ff19e90b1608082c4859b057c2248222858b1654a1b42878c8e191404941e58e7e0e920f1c1e303c909de281863c84e7095c3c082e084c30b0440c95c0844b0894721424d806a13b2124c7f51071090626a8704844b10b48c5421d909a2ec206ec8af01b9086611192f10441079651084372afd078e219957e83bf0c4c2c541dd90320d2c9f941d5930a1cd20e1c5db05d106f63f883b90e12533a0d9c84d19e906be2ef87e70d4e13549268c5512de265c3ff89c6834f2a2463e40d181da03449f541a58e524eba010c7cf004104f677a952282730e142398a3a821f176ca2c40d583ba0502057c43f015e26e2065c83d18f9030e3538ce2817b44447c5837d215d003e075800e816f329c6838ce318fa314c5f684011a5102ae230906681232ac468840878a2a46ca024c023004e0314167855680831ddc9c7402f821a1512016d09905de00b46dd402986f22b1a008c0110f9e00843ec801180220bd4014802f2686447c0d4923d03d60e1c0f2402f8052004417a934325d601049e781eb03da0e1c0f28b7116e62d6c5af8aff16461fb42ef87a9088220b44f389e512d64a445a080c519e22c5401783491b022702020c02903520f32017cb7115d6101c58a402999e20bd40088029005e021c0f58041012204940f6845d0cfa4bac11d9287231e0d2c0558049229240946bf8fc3045a22bc45b8899135e0db47c08213225e10fc68686130c1a247447789d506be208c3bb880310a1012611d80ab05864a1c8c7834b016202dc24087851cea095c1f387dd009102de94380c51a7220f40f14091805200440178cf10121021e88f962b010d024633e80d48083088410e8449070d00be014801105ea11740f581ed012201048a6914b204e05f405b8351233e04f405e822d1166240c017928b0186069c3fb83c322120ed4147829f012645b486d402f83da07ac00882f52c563cacb42802f070d02f61068f2b138502de0088041204e452c0be914d00523f1404881ed03d60bd422e80b7045a22cc942867d14ba02f48fa821f0892043a05ec7f7229617848e7929b228a54dc89c40b782fa360460f8f8302362dcc5ad8b2f15d608b430782c1115e1694aa840a187fe2baa020c09100820a32048c029002219f404880a1094e4532048c2f5002200a433e81ed018a467c9458090814300a40f680c1017a07ac00882f503aa02dc17a845d00520044065904f03d6075411688b3250a22bc44c918702fa19f40f680c1018a15dc52e87f7034a17848fa821d043e116421684490b2a04e48c080a1107a2b120d2d1cf0c7e51748c040cb802200a433e84a6816f434c1c3844901be0882055d1d117e5012626281ae80831f843ea80b6805333c401480cb032e0a34020823b231e12041a582c107c249544f08a5d009234ec68d93810fa61a2467d4049950e20f443b404180520a3400882f508ba45348a590270082069411688b301564a1414684a5034e179c2f491391e0a050c8fa81c7031601247c18e1322123b6c01c80ef096a450499f915081570bd422e8029051a0044813822d11664a142f08011204e452c0be8a5d0fee4a6c1b99139228a0ccc30381f0808300a41468011229a) (ReplayFast.packedGroup 6 0xbce1798a59080a1f3c52a42f380aa10141798a2b15ae10ec2188a411f7629ca179c7cf0fb20bcc54744058fee0fde1c587d9156d0f6602c805700a60f621f4c68d04c9086e0298055047211140d4821a87b339bc854857d21550f3643087d904c90e2e430826486e7202c209435783da34040f843418d265a7a0efc2c303bd0cde3e7822e841b1774290933c835f03d48564145866e0f341b98145035e2dac57f8b7106822cbc5b68777041a33c458a420d84ca2dc41a593a5081a243c106962f16b5051657f81af16d61e941b98a0f079a09945b88341165e10b421d843116462cd45b683bf106620d43bb87b10d4a2d1c1ca8393028a09bc3ea8b1507fa5afc5af86b916b6176c26a83d8835f0f343d693a1079a1eb41b98341165e2bfc5b88819106633c458a83fd274a243c92a89e106ae112c0d74357941e09945b88b230fa22da48fc820d08362d6a1a2c7a507ed0d0622c826505e60d141a08b6c868b103c0d7434186822dcc5b893d904ca111c419840b106a496c1f587b1241e2c543528b6b036a2d1c59183490dae1fcc7838b5e868320f45b843378fb211ca194c12126bd0c6608e943c860f4adc096430186ce543a16fd4c327d50b26a4984ae858f22a435a428b832643ec327426786fa097e0b793ee849b143c17b870f049906c604c9234835b05f42839514832b1d14314401f81d2007c21c413f8a3246ca05fc175017d02ee9e3814a814f029ca25407f8b22434201bc2c7082e0314a83923913420ab401b94b32a1a06a40ca922700fe1a7405d89490676111c24186d103e204fc3e4809301b218ac00840bb80fe1a740ca8417058e268491c82ad018a06b408692670176182409f8881012506b6062807f0d3a15b4163841724722684156860728361d0a05dc69d01b22b2c0c68c690e8501fe01b82c7082e52cc0d48793032a1dc428e92272a1a48e40cb89a104be541c06281ad00fe0c040f886a101761b44223828a817700dc20b94b3035206540629227035a543491c807f060207c43508831079901fe20b8037032a489c16394b303521e4c3b881ad2a1a48e4062807f0aaa54ac0f88a130906534c79c8811071501fe20b8037032a489c16394b303521e4c0d6950d1342097c91c80c5017607c403f8483011e496205dc0bb0f26105c01b94b3035248e413382c71342091c71f9507032a489c3b881ad032e543412f80c50a760b4435081c50ab2364c0d884ef0592111c36896872092375c81e92c509fa278a164c51d051506c63c98417006e52cc0d49239058e06543b886a12a0e14740cb89a104be0fa414540bb882e00dc0ca9227035a031411381f10d4206c405d428b84ca2cd45b88b1516be2da43be8403008506c691c82c7082e0fa40708f79051502ee20b9507006e065491382c7296606a43c98771035a089c27780c503e2156491c82670aaa364c4d082471c7e543412f853b05a20f5c5078cdf03621b4430284470c160b2411588b105be49dc48b8469081202ec18c8c3a85bf22c445a9277017638346f394411c1d0b261648f690bfe3802164c46f166906c61138d931062089c2779687045622c493b888f017614bc6df8e091eba384a0d6c417296606a491c82c71342097c06281ad0396050c0c595a929a215b4a9581b0832b1dac20b8037296606a491c82672a1a0b1c4d0824704be00d415680c5032a4d2c2ba869d289a569ca7582c7068a0fa40d8c811141d065691c8417058e2684156810d068a0fa422384832ab20654a9595f5066d065691c810d082e0b1c4d082ad018a1e4c8e685cb0b2e024c0ca8fb303e204fc2654195882e0b1c4d09239055a04341a29559129206a4a8380c50a760b440e581952462101452e4195821a024c0b5845d032a0b2488f864714b900de91c8417018a1e4c0d682c728060b7c486842708ae4d8419d81b1006e13042b78329060d0b261648e131bde36fc6d98e0906ae250a164c3410592398a0d6c1ad26c1115e0628417058e500c4d09239055a1e4c16f93c5068a050c084950903ce13047f04427858e105c0628427280511063469388886f1fcc23b43d3987611546564341aaea54a429d8577270506be9ec8b6c814310b4226843708ae0d3c23683410f9e02843ea87d1035e08341e98b70841b110410643d38eee2c547cd8afe835f2d5c5bc8b0516322dd416183fd0efa4d44342868907a62d92050c44d16da0d0423f800510221f54216844d086e115c23680a1035e1f3ca958b71090208349ad89c289031ddc58a8487081a2be20d7c7cf252659f410684810faa06bc5b884878eee2c541fe840d2b3d1206b3e87cf041a4a4c5ab8b7916ba583c1fe87d516310d06226834088ef1e9413a921881431134050834188da283a050c0a108da11fc2268447085a11dc86791a7068111de40887d50fa2280a050c46d089a0284239c7cf141d0286236843708ae0d3c226842d01421ae41068b7107122baa050c457086e113418f934d08e602845b843738fa60dca239caff14762daa236c44d08b31f4c3ec837288af11342258b2288831a141e94437888e3582040c447149611fc23d844d0896120c0408a37184a11040a08437108e27ea21bc457086e28ac51387070fb2286a22bcac9159a1c1c3ec8a8c886f0b0c13a87a5086e238c4ca8a0113fa1f5ca3289f688831f3c50083fd19e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4c2ee82f5083e08e40f381250be60d8425486e1049e560414480830ade0c7c3cf85b50f8502cead9804281371dd441189db11e2277446d92b50696095c16082bf22c20e240d28a5b2b0a0d84395872d06f604d200bccfb002e009610d8d3a802f0b8400b802518521774343809b2a3e065c9b04017802e320a04dc4b312de25b443192b512a6277c9e485f306b64e22012c34d19a5005e0ce8c290cb20b3c36f801713aa009465d821b19ae33041fe8822804b005c4ea89511272067416786e11852095436f803d06960b841688521070633ec2ee8687278659d41da85ef0a9e03cc1ad8507004a21a493b95670166026c758402584362b6200bccfb1852067417082cf199a14844b486e104a61b7c01e834b05a21b5440b85dd0d0e239ca8f891d0332066c10d80170c32184c43980250bde25544a9893d13b64f0c1c180f32ace2b64b144017843630a40ce82e1059e33344b4951f033606641a586d5102e177448e88e70d0e148437082530dbe00f41688017004a17bc282895512a624f44ed93c3070603ccab38ad910f2246c42b88730af61bfc26e4017985206741a582cf0dbe1b84666896911ce1b5440b85dd123a086c34385210ff6005c2a7893d13ba0bca00bc19d0a0e30a41678255007a005c1da895313b60bce1c18d3a802f18f44ae897b0d6a16ec00b42cf85e60b0c5e8835d05e61d843aa8c2906960b84168819d059e33ea188c8592add0b3e36a88170bba12cc3438a9327922a6ca73891d0622263430987fb127e255c2a783b501e60b3c13b42f385e6177413242f398520d2c36a881706ba0bcc48e435d9852261c1ae93c919f50e0e34583fd27110d7665d83150436335a18ac34b07fa4b62179cc2906960b840ce86590baa0c5465d821b19ae0ff43be8cc107ba208c17989db06f623c46914315833a1b5440b85210efe269c67d84b30d0e4f2454d94e7201626342838613127e153c07987b50afe0f9a179c42d06960f5c32c8cbb1886086c66b877d19820ff44118b4513b623c41ae87fd19aa0ebc2198c9484fb09f443842e1833a30a436a881705e633ec2ee831514fe29f45cc8c6d0f02095c1a583fb05820e6c1e692ed2b0a0b84150824506be02d4094887906c20eac46688f311de066495a85d5123a1ba4a2784ab10ae21c41c1830b04f90f361fd834b04ae1e042ee88d911b6260c47882e913ba1ba41b0835d0bda1ff49c08cd50f9e335a122c2c107f60d2c12b87810bba21b442e887911920ee409383cd05c2236446a898311e20ba42ea835d07c2513c3fe819b06f604d43ac827d0dd20914255885284fb1c0413e43cd86be02d21dcc2c107f60d2c12b8781075639d40cd80b487371cac669435f87f60264292839a862b33ec6148ba907720f32179cc290dba196466683151fce103c1af86a31752095c1e68cff080e0bca1e6c7eb1a750bce83a826b05e652ca18ac31504c90bce0cb82f2862b32b45d48c290fd60c544c788dd28d62ffc1dcc7cf18fd0d3610d84e6833b33340ce8c290daa205c2908cfb0bba3cc42598687153e28749009309130e26344b489572a3e59d404c812707721844309849f123a0d2c1a68abb2c850ee60ce8cfb05fe177450e8687261214849eb8503240226344ab83b50b7218f44ae897b0d69005e55d8016833b33ec0ce8ccc857f22f49c0419d8bba30a436a88170a4212cc343877f153e2874900930927ae261c4c6850312d2255ca8f9675076a02640938abb057e258c45582590c26345c0ce42bf81e600e44a6887b0b8e02cc2bf857b134e127c15f8858876b177434384b32cea05e42f7439b8bba0b041a583ab07c2244448992b510c646442f6866e86bf1a1c132415d8d4a057488f4311a60a17ba179c2651a4e2a4c66642cf8b1a257a0a6c16f2546053211ec3112752060c95e83bf08861714207823d091e45b46e54037830e06ea011c023006d06e601181b8850f008c1dc418f8046063a0f2c02303c909d601182868483008c47b40118046004211ac0231dfd083601192f88377008c565409380465442040c023147d01f60118a0a80f7008c94a4079804608d203bc0231aa101660118cf680af008c9244055804631a2029c02323bd01260498023804620a402b40278dae090448f402380461f6455b8aad0fa62a22011c023071500963bf820c804701541da8023157a1f3c02a807900ee0164012805300f601f42eb96a90f624a4c31d9697009253dc3ea8027171a050c0f4847d03dd01269c28aac804f0154a7b804880472af402a807700fa1f3c0dd86590d4615542b285630bae309403d807d0f624a4cb5488330ee241543e88747102233c497082f304ea008c01394f701020a2416742f388f209d69c289fa8377016402981bb0c762a620ddc05500ee01f42e886971531015602a805784360d7a02ac1bb05e6015c556805515120fda02acc2500aa3eec5528a1f028a28dc226827507b10de611c814485e72ab49c2821b8f9e0f3202bc05700aa10b41798a1f06f2086c1cd8a3c843710d4536821b13f50de6179842d10661db44fa821b2b3a4e12179c2f3080a0de44238a2486f310141798847085a009c02a8a53087610c451e8a6d06f246fa202c055080a05045298a25087610c451e8fbb14d9101650f82f3149610c421d8a8900aa298c7dd8a3683772a0c0a286c90375) (q (ReplayFast.packedGroup 6 0x1b6c36b86d51ade04e43ee816b1aca0e4c13d88cb111e248caf289cd1ab235e43128da282d70dc41c891ed1aea358c2308d4082730a54151829b026f35946c18135946a358a094ccf10166357c2f0909f1aa6061c1b886db0db21b5c36a838d071e35d46b280e104f6232c466888f12462214af293bb09723564006806d040e576c6a640e180b61b6436a828f00e60a4c14b84b91ace360c49181bb064622c46bd845d07a902ce2f080b312560382059c5e1213e354c44b81291ab202cc09081f3296e35e4915860b0db21b5c03784f50ca104a602d943281c301bc059c5fb1aed026ea198d5880f31b6436b860b0c4a35e427d84da80e30a4c14b8d670102360a037c6d90daa12e425d942909e614ec33b8d7a80d304a4327405b8db61b5c037805b1abe05d40be817b02de354c6be8d6f1aaa01a41b8838f27ca3594a0e813480d3016c6af816f1aaa05d46a9811d02f635bc0be8d7d00e21b6436b86d5070e0c64a8e860b0bc217f46bc96671aed016e03c805b00c635540b681bf1aa5018e0f9832880b701e403480710db2356402d8d6f02fe05dc0b88d7d1aa6355472587c9070e36040fd860b0c4a35346bc805d8b0a0b7a02dccf11ab2016c6a9816d1aaa05e46be811500c6017403786db0db204dc6a5810301c2266c4648853013a35340fd809b01663592070c07924e2360c038806f0dae1b54070413780f2356402d8d5302f235f49388d83022a018c02e807100de1b6c36c86d70daa026442a899d01c31cd439987f7027240a202dc07900d2018c02e816b0db61b640eb81d31afe352c04c80e100b635540b9811b1afa214c43a95fd0c6635da02dc1d31a961f2408e805b03f608e46ba8d4d26420f2c6b38d6305ae4cba070c06900de04dc09a88c310f2038209cc2b32b1104d636d86d5026901e6034806f0db61b5c1b880791afa05e40b9817f1aa635546b781bf023a0e3c6ac8d6504f6232c93b80e0826b0d441b3813881c3075c0e98d7f1a960264afe8d770c0e50f203cc07901c235540b68d5300d2018c02e86db0db21b540eb81bf03a635fc6ac8d4b02360264429885910ea22acafe80b5033e35dc34586870bfa2d643eb8b5280f303846aa81711ade05b46a9837100c6017436d86d9026a35941548079037e074c28985171ab2352c6bb8d7b02360264b14958e826b05b46a9806300ba01bc36d86d90dae09ec46588cd110a04d46a681f51ab2046c42a8199813205760e98d4a826b05b46a9813502b702740acc1bf1ab104e612e8d62826b01a4031805d0db61b64aed88551aea046c0fb8d5881c30dc4034806f0db61b5c07081f303fa07ec6ac8d751a9a027409a8d6504f62224aed413581c207ec6a681ff1b02057c1c78d6f02ee354c9f281d703a61f846bf8d4b221e23f4094c5171af503861b8806300ba01bc36d86d90dae04a46a680e10222048408e8d591aa602740bb88551ade232c1c7827b1ac903861b8807100de1b6c36c86d729f652dc3058d7919e2136c49a88d104f60382094c07100de1b6436b80fd02b253eca5b860b1af233c426d893511a202cc070cd65071e35bc9f281771aa502ce36d86d704f60dc406d802b2511026e1c794bd1561022eb6681391a51010e0d191b4804717a40914017804604d400b87cf01c1005e5d481350f9e010c00b8d311a91005e04d80430332103c5d48c29080e026c021819902ba4e044ee88db256a276c67d86ed09620afc150871b1cf204d412b87f70bba005c29d881702b641d404581c503ae076c7d8966d1daa37740598129013203c405a8879126221b439b83431459022e11e808a82b7101c2ee86dd102e47b495e80b302b634ba0ccc2b91911056e32c91ed04d657a4a5995dd2d0e056a045c2bf063e125c1ce916106921ef462f404382ba30a45d48781013633ec2ee88170cb2022c20382bf27021c6c4ee89db13aa236c4b492ed05761d8415e80430cd22efc5fe81970e3a492c5fc8bbb04922f8c9d982ec8117022c09a415d826a1f3c67d86891a75008e04d80170046320a09ac3c5264a0f1431c83c51852026c67d85dd002e1b5440b8659191235240a08cb517fa008c3be8689175e0afc15e93810e361c7c4ee89db1a8a293c4ac93ad19d6317c9d9923d2c6a343c0ae82e6816742849c58c5e813730a40cc80b319f6177436e86d5102e0d2c04d8baf1a122b4c3c083fb05820f146a4868910460afc376916107120c544ee89db09620a8c48e88db11e21ff41bd9585026a0d8204dc34b01660f5c67d85dd002e14ec36a8817078a30bc69d8ba915761a240cd809b1239066e16082570eea0d2c4c388d511de4b646f993af2b0a0d8456c872b0e5a04a41224199816633ec00b81991a7e30a400b8cfb016606640cd819d17661f3c10e419d802e33ec059819928e2118c55a419983361b7429d8c2d175e34246a48ad315a21e040cc95b513a1066618e875905820fd41a585dd0daa205c1968331033a262c9cc84b1095623cc477824511b6175448e812904e64b241f083b906be066443c88cd04fa215a0cec331065a0c743c0845f074e513c1228911096212720cdc3d70dba1df43448b871046277446d884b185a2ebc684834b058245841c4845f05b902ce10d8d3b185234d467d877d06960ff4344882313aa1754059819713b623c44a989dd1312005c5b980c50436) (ReplayFast.packedGroup 6 0x746af848b050100766be82b3008e13cc6bd800b0db61b6436b86d501ee026c6a983870c16007426d835106ce24bc6b188c1053a097204dcd7b01ee0acc02384f30db21b5c04d8d4b02a635342be87bb0749054eab680b39afa35ec07b82151b0218441ef409b824a35ec11380b1013635348918227030a002c90a81e6813715f4175400d85660614005800d1aca33c4990847f1aea0a149b5925b2a1a256a034ccf1003b47d42f091f6801b04146a580ff1a9a04246af81850016016c04d8d7508fe33c4990400b80b6002c6b2800d030a0e346ba801d1aee01a414782970526360c6b38057021203fc0828d5f1a9a352c04dc313156501a604d8d53007600746bb800d030a002c6b2804f00d235f41b8805b0db61b6436b827b11a62324468893701660abc0a98d6702be35ec28194a110d6352c07280f701da4d1c6af8d4d1af207eca03857709b1057e288810d008d054e00680b3055e0dc436d86d70016359413d88c9115e026c6a9803b003a35dc1c68d75009e01a46be805b1ad235ec288894b008e357c08384651756352a059c3710db61b5c0058d6504f6232c460801d1aee00340c280691afa1b546b1830905a202cc28185071af6360c02c82b71ace054c16b8d4a825f230493b86d506d209446a5853b0f9902ce1b886db0dae002c6b2827b0daa003404d88d3134623446a9803b003a35dc0c2804f00d235f402d886b01ca08346c187ff0e69026e00e8d77001a002c6b283710db61b5c36a811d0c0e47d48f783511ac60a44a0f401d801a0e346ba8185001635940348d7d06e21b6c36c86d70daa13fc04d8d53023a007414882970526358c6c18d6723de178425c8929124223443a9827f062635347f9850f1af2136c308860b1b0208540b1409b80d235f427f800d071a35d40058d6506e2016c36d86d70bd60384494892b11a2225c13d827f05260c4c6b38d4d01fe275c04d400d801635940348d7d06e21b6c36b8d6f052a09ec46589230166354c0068d77017313fc070400d9ade002c6b2829506e21b6c36b827b119623040598d53024e358c67880691afa234c4d181391b06223c93b805b0a2a421437985b705a200d426592610bc214ec062812d1a96003405c41278db61b541ac825c816735bc0058d65052a00746bb8cf10c0e47d200ec3710db61b5c0058d6504f6232c49188c9009e01a46be805b0db21b5401f84ff10ba12e42f38d7f03ae07846af80ef1a95002e0348d7d0db21b541c78d6f0166178409386071aee13fc25c8929130204e46c18a3500d235f41c78d6f0166178436a86d9024e181c6bb84ff097224a44c081391b06248c4588181072235d402d8d630536002c6af8461003a0394114401d85562f5c09f8d791af60144476400b80b6075c0e98d7f1a96002c00e80e5027e35ea093c0b3072235d41c78d6f00d235f41b8805b1aa633c40978901133a049c6bb81391b060aac28a93b11ac60d641b289c508c2359c6af81830212012209cc6d70daa201415185070e69049e034838f016633c46a985e11ade35f436c86d509fe12e4494892b118e225c093412f9aa617846b786d5111e2304093c12f27a6358a059c3911aea0e3c6b780691afa0dc402d86d70daa02cc6c188050546141c39a899d13462604491890907660ec4230845f06a2357c6b391f5030604241538d5300920d646b1875105de352c0708d770a1214446bc8d7b00a2272a070c6d90daa17ac25c40b381c20e446ba838f1ade0dc436d86d519e228d48fa8d631aa60d6412e88c11202118c1b2406980d202cc6b280e1871e04e46b740b380d20a5414882971ade358c6c1880d0a361bc2034c15f024e357c1b886db0dae03846b2827b119222bc059818700b646d4034416b8a2e193a0afc12706e21b6c36b80e11aca09ec4698937213e1b64305862302be18946c08d790dea137c6bd85770b0a3534a0383ff03cd049e1b886db0dae03846b2827b11a624dc36c81270c16188c0af86251b0235e437a84df1af615dc2c293031a99049e1b886db0dae03846b2827b1196013c84f8d5300761b649158d59022a215404a809d29763532070c0b306e20e3c1c88d6f1aea03846af812708c6016c36b86d50c9a443c3fb880909e60ecc6c181d51209049e0708d5f072235d41c78d6f0166427c6a9803b06e2016c36d86d90dae182c0af86251af201440b58d7709ea136c49789350ea6248c483885d00de03942f68d7f2caa11740e281db075a35646a58127013221520b5c1870a2605b46b3845f02d6565c6c1416d854e01520b5c03b030e01e4094893501ca241c0248365054a358a094c6251af2014402d807909f65752070c3911aea427c1c78cf11ade02cc6a9818706e211840b7816b1aee144c0948b7f115e22cc3a9890306ca358c03c80e0825311840c381290ca505ae0c3816f071e35bc1c88d7508c202cc84f8d5300760dc40b68f3702d61fdc028951b1af105ae0b7805b02d649142808d8282df03dc07a8d7b1ace0a9c0dd416da13e354c01d805b02be18946bc805109ea491407780e91a9655b46a6416b8a3646cc32980e502531fdc79b40b38bf602ca070d3b11b0502ce0598d5f0bc2427c6a9818706e21b6c36b86d51aee33c40b5838f02523594070827b1196223c49193bb139a0444a5b8d7882d735dc67880b31abe178484f8d5306e2))) (q (ReplayFast.packedGroup 6 0x346b3800b0db61b6436b806303fa07fc0fd8d591aea36046a681d9061e012c04e8d7901a654744418111023a215401d8d52800300346b3800b0a2200046be801b1abe252c031828f1ab202340fe81fb1aea353418780eb013a0334442891b118623340238d6505520a941558d6f1ac6360c0938079070e354a046c0630a224a243e480330bf60c6c263855d03dd006e0008d7d0016089c00d959b25121f2401985fb0636079a00dc0011afa006c01bcd530bfa21fa00dc0371af201440068d6701ea00046be81870016016c01d822b115e1d4c464808d0bc257846c0801b02ca4bc408c80331ab20c6c04c8d4a8037061c36c86d70c1601e426d84df1b0601cc2c280471a9a3594155801a811b016c11588b1111e22bc3a9818700161b6436b94392bca04446ac81652bc6081c3058d811a9a161426f4037800235f40c38511262100ae07a805109f242b2000c511005600dc000814480bf1b6436b84f9018d00de01d80391aa6352c0c08107009100060008d830a0e00346b382a1005600dc6af80f50a22026c6bc84a100be055c02481011a9a012c0d6405f80b617246a6804b2a29000601b8d5f001a359c005805f0002359402b8d79011a026c14c8134811b00f40468d63006a33c42db409b80a203d4005805b0db21b5c921885d116a1d4c26d860b0c220e1c6c08d53042e35d42328b7e811b00f401c8d63269e352a02bc4a10e164bbc02b40018526000202fc00d1ace00dc6af80f50016016c03984f91af2128438592ef00ae359402388c92625015e92f870f0496423c3b840478db61b5c02b402b801a359c01b8d5f01ea016c36d86d701120234147802b008e360c15b813f1ade35942388231115e232402bc27906160c346ba82131a99011e14780f500b6141c0008d65055235bc238813912624a5a000c0f500b61b6c36b80011a9a084c6ba830b08ca09e446782308003013c36d86d7061a09e446488cd10ba221400080cc80570a3c0468089006e357c288800d1ace002c36d86d9242a05843e48d59005604446a98047007635bc1068c4b1b063594283804f01b622746a68055813a214a01bc511001a359c005805b0db61b640c1894b00c6042c1478d59006e4d7c3e4802b0222354c01d80471ade08346258d831aca141c02780db1a9a03ac04e8c04808f354c015828f0dae1b540238d83056204fc6b18d6506b244b418680db1a99011e6a98d590a2204e44ce888f118216c40938d7f1ac6157430040378016018c6ac828f030600346b386db0dae07f40fd8d751a9a03ac1879583110a233449882791aca0aa40438d6f0272360a006c00b0db61b5c0068511021a017c6b780371abe060c4a580591b960a3c1568d831aca358c0238d7d0272266c4ce88c9118209ec09383771aa635d40fe87c8808f252c1568d630016011c9b88387254207f48878d530fee35d42f0846320d500de006805f1ade002c02b83871aa6026c6be80371bb60a3c1568d5900aa358a04dc00d00be002c02b822701360e1ca9b81f0813718c46b7855d005e360c408811680af003402f8d6f0a22011c02b8d7c808f04340c3803700b2372c14782ad1b0635940238d6280bf0acc0af4057801a144400e860b00ae023c2838d8300b2055c02f408f80b6096202fcd53001a016c03984f91af2128438592ef00be358c09388c1116210e44938d4c80bf128438586f324c2154c02f40578c620034288801d0c16016c4b2895d250a231c4c08753116604e46c1805900ae01b4b34823280af354c113800d0db21b5c04d84db00d603bc6bc81271a9612849a78d62803b182c086805b0302090402c80491b9635bc6c1828f055a35946b180471afa00564028507002a04e2006c00d1ade007402b808f0c16357c6bd8d7d0a0603dc04dcd7d1abe016c12c928504d9023e00e8d5f1af603dc005805b0db61b641c38d530076023c6a6804b013e04440908d59013a026a04fc08f1a9a012c00583871aa600ec00e8d5f1af6015c6be850301ee00346b7805b24f2016c25a886d1b060a6c14a8d630e1a3592047c1531a96002c1c38d53003a357c6bd80571afa140c07b800d1ade027c5428d7502c605940b4808f016635e425090d1085206e44ad416388c200ec005803123d6359402782951d81054e0058387003a35ec05881531a9a058c91881e682c70e1c89141539abe002c1c38d5305d615dc2be90d11af1046636d86d902ca044404dc8532625015e00e8d5f001a35bc6bd800b00b61b6c36c81870a26026c6c182b51fe6015c6a681050096352c01c8097023205941c381111012354c18885e10ca5046636c860b0c4618946c08d79281a530437a409b830e03dc005805b0db61b6415185050136358c1568049231a04146a68d4b009600e4a5080970252214c088816481370a8c005803d0252376c1c38d591aa601569f88126803b00346b7800b0dae1b5400e8d7d0a26020402a816d1b060c0c1568d651ac6011c9b8838703fa07ec6a98d751a9a0d64189912c808f00f436b86d500f204a49df8934803b04240c1800d1ade35ec02d8503003a372c0248d65051e0ad4156804f1b06358c09c803d1346260403a89cb01da352c08c8d4c803b140c0c1800b0db21b5c28a85091b0635e409c899b0ea6136c44a860b23463602006c00b030a0acc006820d008e4d1c6c185131af2) (q (ReplayFast.packedGroup 6 0x248c4af88b100b600740e581c71afe352c2a580ef04661a44424929a806f22640008d55009a1b6c36c84af02360db430b88531b0235e404a809d013235346a585a301f6037a00ec921007e00046aa804d0db61b642f38d7f0396356408d8853013207846a5400d924200fc006801d1afa17ac0058d52803b24a4468801f124a21e44958921007e00046aa804d00b61b6c36c801d1af600dc072810901fa040c03a8d671a9a352c038829f05324fb404b8d651ade358c16888530602044c6a94037803a35ec0c8892911a2007c4908753007e00046aa86d90dae00ac6bc813109b236042bb857d000e4f7c6a6402b925624a40008d55009a016c36b86d50a1a1e44147807501da03e46a68d671fe6372c03b82ad1b0635946b793bf1ac500760c8892911a2007c00685e112421d4c4c080011aaa1b5c36a810b0a2e012432b910f051e1fdc3058735064e360c6bc818f2366007200fc0011aaa1b5c27f84fd0a0213d46be8d7b1b0635e40c8810b027e063c00ecbef003335946b783631ac5003649588970002355400681231aa50036490803f001700046aa804d0db61b640e981bf1a96356404c811b10a5001e0008d55009a1b6c36c81f9040635646a6811b00a9000602d86d90daa002c0008d770032354c08e83870c1600346bc951d1afa13fc00395170971001e00c8d53023a002c0068d792a3a35f400380011aee179c00dc1d71afd0036003800b0032354c3e481fb1a9a0e1c305800d1b02018c6ac80011aee1b6427a805d01ce057200cc00b000e018c6ac8183000235dc01f86db0db2045400d81fb1a9a012c04e885310aa248444180b91afa01bc2f08019221e05ac2868d7b27fa35e200cc0011aee1b6401f800b000e018c6ac8115003607ec6a6804b0db602744298921017235f400c89370dae182c31283271af1006e005800700c6356408a80011aee016c36b93e10c16006c49783271af218946be85eb290202e200dc00b000e018c6ac8115000235dc01f86db0db2248c05c8d7d0c4a01bc6bc85ed00a235fc42a809903b6352a006c007030600046bb800b0dae07fc0b387c927c228546bc8d530c1635f427c83ed2b8a0382003c1450016006c6ac820b1b0200346a98387003a182c0038d78801b051400d8d59040e35340008d77001a35f427f8d5f00b6038449188b10871006e0008d77001a35f427f8d5f0036354c2f580e128f2579200dc0011aee00346be84ff0016016c36b83870c16006c00ec00b070e357c00f80f501ee359c6bd850b0039007e00583870c1600046bb800d1afa13fc0348d5e803709646bc895d0ea60fb2006c1451abe00046bb803f0016016c0c3800d25e2356400d8d81042a353402580e9013a046200dc187001600349788d591abe0e1c6a98165022200c40198145000235dc01f805b003635e45d2850d0aee007c6a682130b92035c6ba81b7085235ec02481e309fa03dc1479515009e02446b2401b80b61b6436b86d509ea0c1c2f0816b1af646d42bd957d115d00360a28d5f000235dc36c86d70daa182c31186251b0235e427a83ed125e246c491888512fa12dc29d80071ab200346a682131aea006c41586b4803735e42bb857b014635ea006c0e90609001e0008d7709ea1b5c1f6891b12fa05146af805b040e08246a68d750b0a0b1a000c00b000e1f240008d7b001a359c36b86d50056060c9af801b130a231401b8d83054214143df8732806f00c46a980451ade33c414f81270b6e358a00dc007001600ac9af80310306006c6ac87c91aa6224c01b8d83008a35bc67885b72826358a022ccf106e500de4b18007001600ac9f0860b0f92354c01d800d1ace00046bd80f900b60a840948d7d0ffe09da015c00d1ace016c6af802b116a480a015c007000235ec00586d9126600ac9b88a150c1618946c086f51af100ae499800b000e1f246a98d5f007600046bd800d1ace016c36c86d71afa140c01b8d790056136c6b7860b29e100de0008d7b1afa140c4a6801b0016001c3e4800d1ace00dc30590d10aee26f201bcd7d1aa6356408a95a11e8a35fc2f082510ad2079a00dc00b000e1f246a9803b001a359c0008d7b01f2016c031932b2b3648c46af8d6f1afa182c14f8503011e25944b188c71302285c9218127027235e40278d631b063594123925e800f00346b380011af603e4005805b000e018c10382090416357c6a68d751b020c3c2328c8b01a5001e0068d67000235ec07c805b1ab2001c6c081ff042a085c6af8d4d1aea11946458a80800f35640008d7b000e35f4281801b1af200dc0fd8d4d0b02034429d8721015100de6ac801b1af200046bd80071afa140c0068d6701f2002c02d8d5f006e084c6a680bf0b0202746a980cf070e2214305921a806f12842848d7b0a06359c07c805b1aea08d4232823111664a1412c860b21a210a44ad401b800235ec0038d7d0a06016c36c88950c221d4c4ae8258800f006c6ac8007006d006e0008d7b001a359c00586d92bc604843b98ddb040e3604a8e8d750c1635346bc830f0dea530402240078076006c6af8513030e00346b380011af603e402d811500f2001c04e80991a9a352c10993ab1aea0a3c2329245287213dc2f0804680f3045400d8d5f007600346b380011af603e402d86db0db246d4a1c88af0bc2214c0288047940a35e200dc0011af6) (ReplayFast.packedGroup 6 0x6c13282ff02820f7c0068d770002355430b87451af1006e0a282270c6200346bb80011aaa178430191f70c16185c0088d790d924342009c0f70a0600046aa8d810c2a0f7a006c6d90daa003400d8d7d09fe02e425b8d530056006c6be86d50db2003427f84b90bce35fc05c8d530002355436b81cb1ab2046c00e80131af100769fd94930089004e00e800d003635f405c8d530db21b5427f84b70a7612e42f38d7f03ae357c0008d550396356408d803f009a016c36d82d50a160e146a685d11a960bec04e810d10aa214c6b3888310d221d4009832114f10076006801b1afa02e46a986d90daa13fc25b853b0972179c6bf81d71abe00046aa81cb1ab2046c36b8577077a35e416a85911a9a360430a93fe8037003436c86d5003a35ec28b802f1abe006c25b853b0ced006e00e8d7b0a2e00bc6af819102160124147801b1aa6140427a801f1b0635e4465818f17de2304027cd6f024e358a017c01b1aa600746bd8517007e00046aa804d00b61b540178d6f03260a1c9678d670fee203c07a8d830f7a1404172402f8036354c00680011aaa1b6436a802f1afe17b425c89cd029e56442808d7906e20df43058d83238a3592017c01d1af6003436c86d500aa352c017853b096e14046c1804f08ba11c42278d66809f1b6436a800d00aa352c017853b096e13d46bc801d1af6006c6a980011aaa044c5d588b128860b146a6402f81de00746bd80011aaa006c6a98113007e013c28084f51b0635e401782d51ace353423894430931015600e83b71af5013e0008d55009a016c856804f1ace0a8c0178d82809f00046aa804d08ea3b0200ec01b1aa6003436c86d509fa50a425b85ed0a8e35fc6a5801d1ade076c6af80f70db21b5400684fd096e151c6a594290bda35fc0008d55039e3564a8995a307420542014c0011aaa03dc305942e803b1b6436a800d09fa12dc2a38d4b0036354ca1485ed1afe00740ed8d5e803b064c36c86d5001a50a42f0801d2646360a00ec0f70db21b5400684fd096e151c6a5801b1aa650a42f68d7f0bc200fc0008d55009a016c36b801d0fee1684147829705420a746b28d671ac60d1ca6b401d81ee064c0008d55009a016c0e78d59003a223c5db8351005222bc459889910da097c147837107a100a65bf845d264d007602688b1113621a45bf825f051e11749f1401b801a00fc36c86d5003a360c28084b70036357c0148d6f005600046aa804d00b61b5c36a82871ace0a8407a80751346012e3de87328053006c6af86d90daa003400e8d830a0212dc0c6803f0002355436b82a300aa359c0148d7b0a2e04340dd8dcb055a35946b1880106c61cd44d188d280371b5436c800d003a360c28084b703a6352c2a5801a803b0634006803f0db21b5428d801d096e14ec0258d7b00b2359c0278d6f00aa19dc6af405580023554026805b035d01460e58d58809f012c6bd86d90daa003400e84b7031a203c03e872f020e35fc2a58d4a80971b5436c800d003a00a425b402b9af600a62a385431a9607846bf401d831a1b6c36a807300da13f427a8d7b1af201646b3800f1abe007c08588cb17de23046b1825b05ae0572007c51b001e35347bf81011ade00dc46480dc801f063402c8d670a3600046aa801d00f646cc6b7800f1ac9007636d86d7020e352c00e8d65061a10bc13c401d820e352c04b870f009615dc0679425250203746b7400d92522484491892b11a24a044588897001a357c00e84f300e601b427f84fd0a0213d46be8d7b1b0635e40148d670056354c01b8101020e35346a58a792c4a0c342bb8d6500971bdc01a82f68057226401540378002355436d86d7031a01ec8d98d6f10ca3592015c0011aaa55e40958b7f06e20d441cf92711add00a600e84f51af214046c184fd1af613fc6be84f31256225c49092810002355402d8059031a354c21f8d7f2a56522416285771a9658946a6401d801a357c49088990002355400e8d7d0052354c0c6802b01ea03dc0b780371ace35ec6b28d59050e099c6b7402b8052354c01f892b001a357c00e8d7d124622c40008d55009a016c03a828f0056359c14f82a1053235bc6c18d63101e0d9caa1845d084100ae0008d55009a016c495803f00ea0a3c00e8d7d0052354c0c6800d1abe248444c875312461b6436b81bb1af600ac6a680ff231a1e4428d8d791b0604c426c91af053a36042bb8d651ac6192c7fd8d5906e2097a015c01d1afa00a46a9818d124a21e44908753007e00b46bc802b020a157c6a5402d8db21b5c0274029807e24ac0068d5f003a35f449188b1124222643a980011aaa013402d86db0db21b5c0898853005a01d401480471a9a359c04b8d4b020a012c6b7828700ee35ec2868d79009f15f426c404b80023554abc837105360a546b192c71ac900b60068d5f1256225c49488c70002355402d806b01ea03bc07b8d671a9635ec143812b087e35bc1a88d7f024e15940168d62805300046aa89b30c1655e41b88897009a016c03a80471ace00a46ba93371ab22edcaf28b7f06a20e842f0845d051635ba014c0ff00023554abc8371022600a41c08d6f1aca30c47fd8d83053a358a023c29305420a6409b401d801a357c49588970002355400e8d53022617ac9dd40458c2e0c9a01bc0ef038e352a00ec03f124200346af80371ab200346af892512ee)))) (q (q (ReplayFast.packedGroup 6 0x35dc6b780151b06513401a8a74802b004c02d80148053062c8f7811f2cb207b200fc00d1aee001c288801f05320a6c6b38d6f021a090200fc01300b6007c6c18507002a35bc014896326ed00a6001800d1aee001c28880011aaa013402d92431e9a03941208d66803f000c003800d1aee00046aa804d0db61b6436b801f1ade00a46af810b031206fc0438d591aca046c04c885b06c500a60098003000e00346bb80011aaa013402d80ef00be05346bc837106fa015c6b2401f803a004c001800d1aee001c28880011aaa013402d818b031e01ec02c8d5f01ca359c02f822b1af204bc458401d8026001c0068d770002355402d86db0dae1b542f0801f1a9600a46af80ef003a47dc0a6822b1af201cc2838371115e22c445985d30942360c02b88c911824a1429d92611aca18d46b183630fee09746b7835105c500a600f8d4b02b2004c00180011aaa013436d86d90236026442a889b0109007e2f08013000235540e38d59003e074c6af40138c16004a00fd42f00da4a7a00ec4f91362006a009c007001a35dc000801f1aa9000e003800d1aee00046aa803b007a00e4032806700c2354c6b18d4b002635f400e85e10006182c00fc6150c2e360403f8d78803b00346bb80070076354c01e8d630072352c0098d7d020e158428880011aaa0da413184cf0c8635e4029862d1b06185c6b787d1100a2a5a009c1070a2206342fe82630091001e0068d770002355402d86d70daa35ec0098d7d0a26001c6af80f7003a00ec01c80651aa6352c0c685fd038e3564a1791b50c1622cc32989310fee15244048d82803b35ec0038d5f01ee004c6be800d1aee00046aa805b0db2007c6c0801d1aa6044ca1c822b0bc222bc45888b50ea62264460894d0266551c6bc860b005100766bd80071abe00ac6a5801d001a35dc0098d7d000235540e58d7f23ba00b63058e98803f007c00e820f028900ae6bd80071abe00740068d77003e004c6be81c71aa600046aa811301ee016c8da9439115e22c445a85e1113223044a695470c1600ac6bc80298942434412885770a7622e42e180731b065134a13804e803f00746a6801f1aa600046aa8113000e357c6a68d7b01ee00346bb80131afa016c8da9439115e17843a988992a8e182c0148d790e8a1932014c4f70059007e0038d5f1af6016c0e381cb1a9635fc021814a803b001c6af80011aaa35646bd80f7002635f40068d77003e02646a5801d111e229c0148685285e182c74c81ea805735ec0038d5f00b646d445787530db21b5c27b805d09b100a60038d5f000235546bd80f7001a35dc0098d7d0a261d743e38d7f0bea15a40f082511aa635e4af2802b0bde00a430d895112d2175433484eb034235bc055962c803f00046aa811b009a1b6c36c8855003b22c40038d5f1af6016c8da4007801a35dc0098d7d0a2635ec0008d55009a016c36d86d9032200746ac811b000e352c01c80f301322154429888d10ea00fc6a680fd00920a3c00f88691aa613dcb1f9433259635e201fc0011aaa046c01f401f8db21b6c0008d55003a356408d80071a9600e4026809910aa232c6bd80f3001a35dc0098d7d0a26016c044828f10d200dc2828d82800f001c0e98d52800f00346bb81db1afe00046aa801d1ab2046c026805b0db61b6401d80450bc204b4188888d112e025404e89791a9a007c0038d810c361a3c6bc853b0fba02a2003c103000e036a022c00d1aee004c6be81db1afe007402284a32c9a1f5c340928a808b00ec0068d77002635f40ed8d7f0a26024c1478103003a35640c88d7b00023554026805b0dae1b542ad804500aa018c8878657233a18843fb87cf0fd24d2c0f2871729961a646c18d67064a1682031c0011aaa016c6c0865f136653cc4518d4d123212f402ec57728ad01560068d770a260152022c00d1aee144c02a801f800256446aa401d803a004c6be800d1aee01142fa8d7f0bc200046aa81bf1aa6044c6bd805b0176007a022c00d1aee004c6be8513008a0156305910e808b00046aa800d1aee06fc6a98113007635ec02686db0db226cc44d8855038a00ac6bc91b104a21e2c0e08d4b2ae6025c1ba8d4c80571b6436b82d2803f29dc6a6401d8382352a009c0131abe35ec00f8d530002355400e811b02b100766bd80131abe007c6a9802b1a9a007402281bf0332356200ec0011aaa185400e8d80808b00046aa804d0db61b64042889b008a2152015cd7b0026357c00f8d53005600fc022c03902b900fe076800d1aee00046aa804d00b61b6c36c8855005e226c2bb857d029235e430590d08057007c0ad8d52803f00346bb80011aaa013401d81130056360400f860b0c2e00746bc8d4d21a203b42bb802f012e02746a581c11ab100be36d86d9155d007e0008d550a06007a015c0011aaa044c281800d1aee1b6436b8615298a26cc64889610bc2227c6bc8251129a14ec29c8d4d10061ffc6b793671b05004e6bd85030002355407b80131aa600ac6c08615005d00ae0068d77000235540158d4b005e185c6bc803f0bc217a412885691afd00fe00096171aa900be0008d55003f26cc00f88a2805700046aa81130076013402d86db0db208ac457889910a626cc04b801d1a99007e02d8966803b00346bb80011aaa182c30b958b1af1004e0098d7a80371b6436b861709b5004e07b85030026) (q (ReplayFast.packedGroup 6 0x20d417e8013090a11ec1f98145081e107c20e8003017200ac16c839302ca0e1c0188dbb007a02148dd800d06f20c7c03a8ba9004a34d44ad82c1289e0e24488868511b654fc0f44075887a02cc03a883d013e2e8a03ac05300d6501403a409f907a0e24543868528f9000e0098145083a107c20782fd090a11ec1bc822305b20e6410f81ab032e02148dd800d016a001c00180bd00fa027c11d400386f2088c16c8002816b341c68a8d3518fa10f4272403d990600a60658054802711ec1bc803d002605140ab821e802702d41bc847b007a00a407f8485005a51fc009403d807a051405cc207005500f618b802c80570de423d8029039a048405d8485083e103c20e81d10356072401e802b19b645b447c92f1005a4bec47c916d06aa0f041c982b5049a36c2015c02b017209a401640b986f202e2015c37908ba0214015853b066a3c7a05dc47b106900ae0158de525c604ec0d1822c807b082c0ab8379040e0b3401e847b106a00b201ec47b001200f205cc8f90431006e00d8140816b002401640b3840a0212055c02119f9011603d80448153343441e8052812f112c1df80970929029e22a8144814b2ea469382251905028e201884b19e2308a01bc6d5006d027e1608219003203241f996bb25864b3204ec3bf0031026e3d2809987fa0d2c0ef4097877e0d541ca839305560dba04ac4352121024e228883501260b2c0a2409388a24ed441981a9036a5a42048cc6510960152035c06b0049023e68a80c31a0d02360038ba28087069c021408987860062043c7d304c900f6a6e87d50fa606540a1826512b600f2005c21b0015003e10d800e800f086c003400d84360032042c21b072d020e10d82828103086c06a407f843608ba00dc21b003501f610d808280f7086c11b40798436416a03bc21b216101d610d8f9680e7086c3f4407184361bf2037c21b18ed01b610d92ea80d7086c974406984363492033c21b1879019610d8bc880c7086c6994061843632aa02fc21b1a31017610d8cfe80b7086c6134059843632c202bc21b1a59015610d8c8080a7086c68540518436319a027c21b1995013610d8ce68097086c5f840478436326a022c21b18b9010e10d8c86807f086c5d3403d807a00fc8ab85e91e1100fe2f585e71e1d00f6256915e8077086c14640398ec20f6a01bc5db003d00d610d8c5680671c740874027804e0502017c2c1005d009e678821b08ce1f740138033043618e420c9430804f00cc10d88471a4a1dd46138639190220641a580352da6294435287b10f5a339c69687e5006e52fca6e8d191a16148c2ef8026806f086ca1840358066086c4238d25184e32041a5863925ba0e8ca1d843b14c234b492d844d286100ce51787d905b500be36a877b13de22ec3de8983275d00b610d8a5c80573a1c71c83591cd500a6110814480471b541a588190bb6247418a401f90321f6a00ec81920c5006e414820080330de42484015902e0f8a009c2750665003e6a180171a39003611b8c52801734bc41e8d2c800f2ea441e8ba680070e644ad4001800235540058d530226003c6be8013010a226c0068d77000e144436b80030aee0ef46bc80192a6a352a001c6d90db600046aa800b1aa6044c001804d10aa223c0078d7d001a35dc0038511240e352c01180971afe35342ae89ec801f002c003801b003a00546a6800f001a35dc11f80a28037007400a8d4d003635e40078d4b001a35dc00380011aaa016cafd8375260615746ac82031afe06c46c0401d800e00546a6801b1af200046aa800b1aa61b6436b85770b32360430d84df126e228c4d940158db21b6c0008d550016354c0898003009a003c6a5809710aa226c4418853003635e4003805b002a26ccabc8a7909a60dc41b582711aca3fec6b180470536359c1438d6e802b00046aa800b1aa6044c001804d001e00546a5401b801e352c0008d550016354c0898003001a35dc02686db0db2128400c96190c16006c6a680971541006e00e800d1aee12840078d4b000e0064b0c860b0202505c29d801a803b003c6a58007003203bc0528d5e8037002c6a980011aaa016c4d985d3113618dc93b8d5f2c7e0dd46ac4019800235540058d530226000c003804d0aee16546a6801581ce025c017400f800e0034a9b8d76801700346bb80070a2200542fe800b1a96158418d84cf00661f7ca68400b801e01b40068d77002a17f400180011aaa00646c184fb1af2094429d801b10ea49dc00588b10c6e357a00dc007016a04ec04c8d4d014e356200cc015001a35dc40480e2801f006c00a8003001a35dc003851100023554026805b0db21b5c00e8753119200646b380f110d6260400f8d83006e042c6af800f1af200b426d401f80361b5c36a804a803300540c6800d1aee001c28880011aaa1b5c143810d0376372c1568018803b006c00a8003001a35dc0008d55009a016c36b86d51336217407780f11abe359c04080e31b061fdc39a401b801a35dc00a85fd031a001c14781bb1ace0a7c15082991ade360c6b186f312e10056003800d1aee00046aa8d7d002600746a580151afe2c6c6bc84f90036075c49b8d5f114612bc028401d803a004c003800d1aee00046aa836903a6071c6bc8d5f1ab213e4164801a802b1a1400e8007001a35dc058801f1ac600541578028802b007400f8d63001a) (ReplayFast.packedGroup 6 0x30a45d486ed1a4d00860028026803f1e0c898401b803600660138006801f20641a24007800e003c0a2400180020062007c02d001e018ca6e833d0fa602aa003c0070289004e20e80210025001e0158d07001e099432c87dd1a42007cb54808f006231f420c8453000d00c601596a919c6148c36a800f04ca00c403180390102329c00280a308aa314c0d98bec807300acb548ce30a46018c36a85df001e09940188813006611340a0925b0fce34a43d196cf132625ac1e78039137d007e00782650fba348468380631a6a4bdc17a8239008231f400f8c5308920efc004401f9a6a1fb401586a90daa177c00f89e7149a2fb2020d5dd05e900ae0a28d15005601040a0806306824dea020c00f010d00b6016802a806f1f4c19e403180c61df43ee8d20805b1f4c040402b801e0992000c001092d008600082f8801f00ac018802d17da00ac0108c7d001e17841c5806318a610ec01b86b91a0e583c1fe9390806f31f45f68c5308760d3c161814500c65984b538041194e028c9a84031805a59ec0a2402d8056008401686a500625a940a2403197da31f462981450d4a018cb5496a7011e329c051808a805b00ac0108c7d001e17841c58063005a341c0188c530822329c0a28033889a0012018c02b028a17841c58455000900b668a802b0bc20e2c002929319c600b40538c52805b008463e802b00c60fe40a2844d194d00ae17a8d35004231f4007806319e2308c1fe834b0056314c388843d0fde2e8c4e985dd1a2a00b45f6845b081a5af4020402d8bba345420f802118fa018c1fe800f225e1a5c02082108057008463e8cf118460d2c00785e10716018c1df802b083e2e8c1c4842d06f20022015c5e107161e840a2402180420bd4014d5dd028900862f0838b003700142298144802b59840a24013883a0222007c0630d1234543468cc70d0a46740d5814480171fb40e14007800a0202000ccf1014211fc216831f028a111422480010036001c19c833b008a00c400587d300420172005c03d05861784014801304ea204438d87d1086e018c00581e502ae18ac35d800f00d2017c36a8775002900a603187d100d21e7c2ed87f5010a00f4161881906921b54532877515aa00dc0ee94e9001623844f2890f0a3a1d2490b83ef019209bc0cb802b0fea182c1618015149a01ac02f86a50f5e57a42d783a90d2e1512003c0a1028a11142248001063e0214022803d007600c401692cd0586244446d8007007d006e00d80248003051422280a1010a00041fe803c800302840428145005a1124222847b0002010c41e80290062003496682c30fde169492a80af13c21a943e88d2123f21a1432d8032808711ec000842d014205142228449010a00b45f98c83274a495469a8c5913c21ddc3cf8823065e1a1428e87d11a4e010c68d87d3002d010e0d58680806751f468a403180fa2fb2015cc8307fa0092009c0a91a0d00260048018800b00c4049804324b600cc0158d0717be3414002884b193e1f5460c842b00263122019c0310126010c41987b124b62f4c6718ce1000a212c64b87d5182a10ac6228013813a004c04b402b8062024c1eb804310661ec441a86a524b6025404c87770faa00cc1dd8beb07fa0514a5f80130056344c3fa8f9b259a177c039890f05d21f7468f403381321f54049881901362ed41a587d304ca00cc3e88be88137010c04a80990faa00c43bb809310320f5c41987b1106a1a9492d82c329f2148c0a294bf002600ac2158c1c8133051492d8d2917da0254018809310661e5c41a86a5297e08e468a8099084a308a04ac03101260f5c02188330f621e5c41a86a524b602545f68d29016e13540a281551a2a177c04c81bd1845025640c86a50eee212c5e38ca5058653e4291809f194100c6049881907ae010c41987b124b60254025805300c60184026805700621f5402d807f069626e4488890f132e5664b5a82650fba01a204ac043012a5a5c009804b006a024c021809524b6018c00287d5103210ec029805f00ae016c2ef813c8027027400980ac812b027c41a4093906a027c04d80432d2e02cc021925b00c60154030805700960014aa7832b01262b8419f8095006902ce02196970136106402a40a5813a0efc00183790929026e41a809b013f1b040a240978006025a04dc04310661ec43b688350d4a496cb4b809b03520fc204dc813177e31ec6398c7d18de31d404887770a4608e41f294f912de0af443792912a022e2c342842318d501d65e3884b0095010e41a86c7028900c6018804b08620152018c84b17da10c463e400980061252003d2ed0fa201a2001c031005a10742078043000631f420f8ba300620c7c1f98085000e1f4469040078582018c97688d50baa219c5f64003881e00c42428379107a015400187d50012021440887d10e3601a420f8225000d000e207803100060fcc20e8085107a015435280530fda02bc03e4043828a00c41bc831f07e6009469a840f1026320c20f8ba9083a0b04614834b0fa2349c05292ed0f66235446d89ef0a7a17544ee8ccd07c22aacb5e86651a3500c60098144805731446268035180231246228bb9013630ca009d4dd083e11ec92d8485002623e48b6921125f9004e20780030d82107c895847b24b60fcc20e80270282010c6948ce300c62e8c68a8c230fca0d2c130400388f6))) (q (ReplayFast.packedGroup 5 0x743e982650036002c3b08775083e00c436a80a9010a1e842ed801f00f601f420a87f50056077200dc4a909665254027400b800a005400e87d3083e002c34b800f818a006c1bc80108017013c1328005003a00c440c80210daa02a404285db069600bc01287ed0016247c49d92b5001d00be3ba83fd23f237b450389dc8057001400e80311032008436a802500a6016c3f685db06960d4c4d5401d802a00c40a296bd009e4c0434281ab243e14748f98265004212cc1c58cf1000e00ac20f877f0d7608e436a804507920f1c406862b23ea079c05880c10aa2012449d893905e2260c00e837f17d500ae00280210dba00ac3cd8033107a0f5c01d8819004200bc01f4033800a0212018c031005300a400a4031800a00f2010c0190fa2001c0028d27107a01a40108006805b175418a4005800e021c00240218fa2009a00fc04312b5006e06c910f06ad00560028006801f1de425992010f76153a002c14500ee006c048801f0036003cb30806f2d5201cc00a8027000a013402f845500961e742ee8523006a0cac161802108d60cdc47d87df00ae01a4b6686d50eea206c029402180960b0c96689110fa219b4034401f9096005603b80211942005400f4021808200b464b80390a461e740188033105201843bb81450fba328c36a8bc7065e0f4c01040398066018432c80310eee020c13288232d7e27744ea85d5178e2ae496686d70a6630ea018c06119e200e2016c0310289007e019801f2d52051200fc03319e201840208039005a013c0a28c97003e58f44ea8c9f0baa5a845e392cd18750106019801b18c900b60168ca0806701c4656402d80ee1cc40358079009e01841328077004e001400d842d012200cc22087c5005a2772019c077003633c403f402d809e01dc00d809100c21e7452b82c3178d003e0a2800f08aa0082007c00f005a01540298035028a5aa43608341009a0e2c019804b00c210049a68056805b017c0078053006a0514016808100e900b60278055069e1fd42ef852100de1de43cf82c3004e1f443c48068801f003cb508144801f05140258055001e0cac016803511f65b3402b400f8082003c0334041a9ba0512016c1450082018c007c02d2d52013c3bc844d00a2011c28f968f089a01941618819085a1eb402c92250f7a003a031c0412cee113422a806680830e7402081452cae00d2020c39f0081013e031804e810f02040a24063800e212c003814500c63234040c033004d018e0318ccc80e70994035c7d3004d018e027805d907a001a022c41f0001010e207842d07d606a40a2404199e2016a01cc0a3048500c6b548076805b001400c402b804a) (q (ReplayFast.packedGroup 3 0x2c01a814506f2112400a8009077e0062005c005006e0992001c01104c900060028001001a00140108003001e095c00e8031002209940058d0d00a600b4371400b800a004413280210006003c12b80310582002c1eb835100761b543fa85db0046169401240118fa60062007c00500160232001ccf1006500060038027002a000400180ad028900060078015077e0002007c3790029002e6788007004e001400a841f003a00c440c80210daa1f4c132801b00161a14007802500a6016c2ed87ed069605141bc891d28a600444a881250be1003e0028015003a1f4c0058685083e0fa4007804e801705140028021002a) (ReplayFast.packedGroup 2 0x5000200a401e4001800a0004001814700bd000e001800500120d3c000806d00421b542ee800b0fde247c4e0890f13ce003402587a9058629344cf86670cda001a006c05d0017001400a81450472008443085e10026005a004c005001a00540a28449001202944304009802a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41164 : (runProg 6 (evenMask 217) (s41164,get4 s41164 0) p41164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6665 := (m.poolC false [39, 51] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h87 h112 h120 h122
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s41164 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3070 64),Z7428,(R u1 Z4 1)⟩,⟨Z739,(R Z4116 u15 15),Z739,Z739⟩,⟨Z1511,(R (R Z5320 u48 48) u112 112),Z1511,Z1511⟩,⟨(R u122 Z2179 122),Z6829,(R u122 Z2179 122),(R u122 Z2179 122)⟩⟩,⟨⟨(R u68 Z165 68),Z3382,Z7540,(R u68 Z165 68)⟩,⟨Z952,(R (R Z4526 u48 48) u112 112),Z952,Z952⟩,⟨Z1638,(R (R Z5570 u48 48) u112 112),Z1638,Z1638⟩,⟨(R (R Z2346 u105 105) u125 125),Z6978,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩⟩,⟨⟨(R u68 Z367 68),Z3582,Z7685,(R u68 Z367 68)⟩,⟨Z1124,(R (R Z4931 u15 15) u87 87),Z1124,Z1124⟩,⟨(R u4 Z1834 4),(R (R Z5789 u48 48) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2622,Z7132,Z2622,Z2622⟩⟩,⟨⟨(R u68 Z574 68),Z3756,Z7837,(R u68 Z574 68)⟩,⟨Z1358,Z5074,Z1358,Z1358⟩,⟨Z1986,Z6557,Z1986,Z1986⟩,⟨(R u53 Z2760 53),Z7253,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u64 Z3174 64),Z7447,(R u65 Z23 65)⟩,⟨Z755,(R (R Z4238 u87 87) u120 120),Z755,Z755⟩,⟨Z1541,(R (R Z5398 u48 48) u112 112),Z1541,Z1541⟩,⟨Z2220,Z6861,Z2220,Z2220⟩⟩,⟨⟨(R u65 Z206 65),Z3428,Z7588,(R u65 Z206 65)⟩,⟨(R u4 Z989 4),(R (R Z4652 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1689 65),(R (R Z5625 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u78 Z2394 78),Z7023,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u65 Z424 65),Z3632,Z7721,(R u65 Z424 65)⟩,⟨Z1183,(R Z4955 u15 15),Z1183,Z1183⟩,⟨(R u53 Z1879 53),(R (R (R Z5839 u48 48) u112 112) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2669,Z7161,Z2669,Z2669⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3797,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1396,(R (R Z5172 u48 48) u112 112),Z1396,Z1396⟩,⟨Z2020,Z6733,Z2020,Z2020⟩,⟨(R u53 Z2817 53),Z7287,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u64 Z3269 64),Z7468,(R u68 (R u65 Z62 65) 68)⟩,⟨Z811,Z4364,Z811,Z811⟩,⟨Z1571,(R (R Z5447 u48 48) u112 112),Z1571,Z1571⟩,⟨Z2271,Z6905,Z2271,Z2271⟩⟩,⟨⟨(R u78 Z268 78),Z3489,Z7627,(R u78 Z268 78)⟩,⟨(R u53 Z1032 53),(R Z4679 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1744,Z5686,Z1744,Z1744⟩,⟨Z2443,Z7072,Z2443,Z2443⟩⟩,⟨⟨(R u78 Z485 78),Z3682,Z7751,(R u78 Z485 78)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R (R Z4995 u15 15) u48 48) u112 112),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z1933,Z5860,Z1933,Z1933⟩,⟨Z2701,Z7200,Z2701,Z2701⟩⟩,⟨⟨(R u78 Z680 78),Z3837,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1429,(R Z5234 u87 87),Z1429,Z1429⟩,⟨Z2046,Z6762,Z2046,Z2046⟩,⟨(R u64 Z2879 64),Z7347,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3335,Z7508,(R u4 Z148 4)⟩,⟨Z901,(R (R Z4442 u48 48) u112 112),Z901,Z901⟩,⟨Z1612,Z5509,Z1612,Z1612⟩,⟨Z2300,Z6942,Z2300,Z2300⟩⟩,⟨⟨(R Z332 u87 87),Z3538,Z7658,(R Z332 u87 87)⟩,⟨Z1101,(R Z4908 u15 15),Z1101,Z1101⟩,⟨Z1797,(R (R Z5733 u48 48) u112 112),Z1797,Z1797⟩,⟨Z2576,Z7108,Z2576,Z2576⟩⟩,⟨⟨Z540,Z3727,Z7788,Z540⟩,⟨(R Z1313 u58 58),(R Z5030 u15 15),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z1963,Z6333,Z1963,Z1963⟩,⟨(R u53 Z2735 53),Z7232,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z696 78),Z3879,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1472,(R Z5283 u87 87),Z1472,Z1472⟩,⟨Z2136,Z6798,Z2136,Z2136⟩,⟨(R u122 (R u121 Z2982 121) 122),Z7402,(R u122 (R u121 Z2982 121) 122),(R u122 (R u121 Z2982 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u122 Z3092 122),Z7432,(R u1 Z9 1)⟩,⟨Z743,(R (R Z4161 u48 48) u112 112),Z743,Z743⟩,⟨(R Z1521 u14 14),Z5339,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R Z2184 u105 105),Z6836,(R Z2184 u105 105),(R Z2184 u105 105)⟩⟩,⟨⟨(R u68 Z169 68),Z3388,Z7561,(R u68 Z169 68)⟩,⟨Z967,(R (R Z4562 u48 48) u112 112),Z967,Z967⟩,⟨Z1646,(R Z5583 u120 120),Z1646,Z1646⟩,⟨Z2354,Z6995,Z2354,Z2354⟩⟩,⟨⟨(R u68 Z377 68),Z3587,Z7694,(R u68 Z377 68)⟩,⟨Z1128,(R Z4937 u15 15),Z1128,Z1128⟩,⟨(R u68 Z1848 68),(R (R Z5799 u48 48) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2639,Z7137,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z583 68),Z3778,Z7849,(R u68 Z583 68)⟩,⟨Z1367,Z5102,Z1367,Z1367⟩,⟨Z2001,Z6581,Z2001,Z2001⟩,⟨(R u117 Z2784 117),Z7261,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3211,Z7451,(R u65 Z27 65)⟩,⟨(R (R Z779 u14 14) u15 15),(R Z4246 u87 87),(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨(R u78 Z1546 78),(R (R Z5402 u48 48) u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2236 u105 105) u123 123),Z6872,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩⟩,⟨⟨(R u65 Z213 65),Z3445,Z7598,(R u65 Z213 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z4658 u48 48) u112 112) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1712,(R (R Z5635 u48 48) u112 112),Z1712,Z1712⟩,⟨Z2413,Z7032,Z2413,Z2413⟩⟩,⟨⟨Z456,Z3639,Z7728,Z456⟩,⟨Z1189,(R Z4966 u15 15),Z1189,Z1189⟩,⟨(R u117 Z1903 117),(R (R (R Z5843 u48 48) u112 112) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2677,Z7176,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z628 78),Z3803,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1407,(R (R Z5177 u48 48) u112 112),Z1407,Z1407⟩,⟨Z2024,Z6737,Z2024,Z2024⟩,⟨(R u53 Z2821 53),Z7301,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3277 64),Z7476,Z88⟩,⟨(R u65 Z843 65),(R (R Z4394 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1585,(R (R Z5474 u48 48) u112 112),Z1585,Z1585⟩,⟨Z2282,Z6913,Z2282,Z2282⟩⟩,⟨⟨Z281,Z3498,Z7639,Z281⟩,⟨(R u117 Z1059 117),Z4700,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1761,(R (R Z5690 u48 48) u112 112),Z1761,Z1761⟩,⟨Z2447,Z7076,Z2447,Z2447⟩⟩,⟨⟨(R Z515 u15 15),Z3690,Z7759,(R Z515 u15 15)⟩,⟨(R u57 Z1239 57),(R Z5006 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1939,(R Z5871 u120 120),Z1939,Z1939⟩,⟨Z2716,Z7209,Z2716,Z2716⟩⟩,⟨⟨(R u78 Z684 78),Z3854,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1439,(R Z5245 u87 87),Z1439,Z1439⟩,⟨(R Z2056 u48 48),Z6777,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2927 57),Z7368,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3351,Z7516,(R u4 Z152 4)⟩,⟨Z914,(R Z4454 u120 120),Z914,Z914⟩,⟨Z1618,Z5520,Z1618,Z1618⟩,⟨Z2316,Z6953,Z2316,Z2316⟩⟩,⟨⟨(R u4 Z339 4),Z3545,Z7664,(R u4 Z339 4)⟩,⟨Z1108,(R Z4913 u15 15),Z1108,Z1108⟩,⟨Z1813,(R (R Z5737 u48 48) u112 112),Z1813,Z1813⟩,⟨(R Z2585 u58 58),Z7114,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨Z545,Z3733,Z7794,Z545⟩,⟨(R u122 Z1329 122),(R (R (R Z5036 u15 15) u48 48) u112 112),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z1968,Z6455,Z1968,Z1968⟩,⟨(R u117 Z2741 117),Z7238,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z700 78),Z3884,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R (R Z5292 u48 48) u87 87) u112 112),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2149,Z6809,Z2149,Z2149⟩,⟨(R u57 Z3003 57),Z7408,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3103 u123 123) u128 128),Z7437,(R u1 Z14 1)⟩,⟨Z747,(R Z4174 u120 120),Z747,Z747⟩,⟨Z1530,Z5350,Z1530,Z1530⟩,⟨Z2194,Z6844,Z2194,Z2194⟩⟩,⟨⟨(R u68 Z173 68),Z3415,Z7569,(R u68 Z173 68)⟩,⟨(R u4 Z973 4),(R (R Z4594 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1655 u128 128),(R Z5594 u120 120),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2374 u14 14) u48 48),Z7005,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩⟩,⟨⟨Z387,Z3594,Z7702,Z387⟩,⟨Z1141,(R Z4943 u15 15),Z1141,Z1141⟩,⟨(R u68 Z1857 68),(R (R Z5817 u48 48) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2658,Z7142,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z590 68),Z3784,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1384,Z5115,Z1384,Z1384⟩,⟨Z2008,Z6713,Z2008,Z2008⟩,⟨(R u117 Z2788 117),Z7269,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3258 u123 123) u125 125) u128 128),Z7457,(R u65 Z31 65)⟩,⟨(R (R Z783 u15 15) u48 48),(R (R Z4285 u48 48) u112 112),(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨Z1555,Z5418,Z1555,Z1555⟩,⟨Z2242,Z6886,Z2242,Z2242⟩⟩,⟨⟨Z228,Z3470,Z7603,Z228⟩,⟨(R u68 Z1012 68),(R (R Z4663 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1726,Z5645,Z1726,Z1726⟩,⟨(R (R Z2424 u15 15) u48 48),Z7043,(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩⟩,⟨⟨(R Z465 u14 14),Z3645,Z7739,(R Z465 u14 14)⟩,⟨Z1196,(R Z4977 u15 15),Z1196,Z1196⟩,⟨(R u117 Z1911 117),(R (R (R Z5847 u48 48) u112 112) u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2681,Z7185,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z633 78),Z3809,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1418,Z5191,Z1418,Z1418⟩,⟨Z2028,Z6742,Z2028,Z2028⟩,⟨(R u117 Z2846 117),Z7310,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u64 (R Z3289 u48 48) 64),Z7484,(R u4 (R u1 Z92 1) 4)⟩,⟨Z869,(R Z4407 u120 120),Z869,Z869⟩,⟨Z1592,(R (R Z5489 u48 48) u112 112),Z1592,Z1592⟩,⟨(R Z2291 u112 112),Z6930,(R Z2291 u112 112),(R Z2291 u112 112)⟩⟩,⟨⟨Z304,Z3505,Z7644,Z304⟩,⟨Z1076,(R Z4717 u120 120),Z1076,Z1076⟩,⟨Z1765,Z5696,Z1765,Z1765⟩,⟨(R Z2451 u112 112),Z7080,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨Z520,Z3707,Z7766,Z520⟩,⟨Z1288,(R (R (R Z5014 u15 15) u48 48) u112 112),Z1288,Z1288⟩,⟨Z1949,Z6079,Z1949,Z1949⟩,⟨(R u53 Z2723 53),Z7216,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u78 Z688 78),Z3866,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1444,(R Z5257 u87 87),Z1444,Z1444⟩,⟨(R Z2078 u112 112),Z6783,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u122 (R u121 Z2974 121) 122),Z7384,(R u122 (R u121 Z2974 121) 122),(R u122 (R u121 Z2974 121) 122)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3357,Z7525,(R u4 Z156 4)⟩,⟨Z922,Z4462,Z922,Z922⟩,⟨Z1623,(R (R Z5544 u48 48) u112 112),Z1623,Z1623⟩,⟨Z2321,Z6964,Z2321,Z2321⟩⟩,⟨⟨(R u4 Z346 4),Z3566,Z7670,(R u4 Z346 4)⟩,⟨Z1115,(R Z4919 u15 15),Z1115,Z1115⟩,⟨Z1817,(R (R Z5768 u48 48) u112 112),Z1817,Z1817⟩,⟨(R u122 Z2601 122),Z7120,(R u122 Z2601 122),(R u122 Z2601 122)⟩⟩,⟨⟨(R u4 Z554 4),Z3739,Z7804,(R u4 Z554 4)⟩,⟨Z1341,(R (R (R Z5040 u15 15) u48 48) u112 112),Z1341,Z1341⟩,⟨Z1974,Z6513,Z1974,Z1974⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7244,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4060 u15 15),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R (R Z5296 u48 48) u87 87) u112 112),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R Z2160 u58 58),Z6818,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3013 57),Z7414,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 (R u53 Z3123 53) 57),Z7442,(R u1 Z18 1)⟩,⟨Z751,(R Z4202 u87 87),Z751,Z751⟩,⟨Z1535,(R (R Z5383 u48 48) u112 112),Z1535,Z1535⟩,⟨Z2206,Z6854,Z2206,Z2206⟩⟩,⟨⟨(R u1 Z180 1),Z3422,Z7576,(R u1 Z180 1)⟩,⟨(R u4 Z982 4),(R (R Z4624 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1659,Z5603,Z1659,Z1659⟩,⟨(R u78 Z2384 78),Z7013,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u1 Z396 1),Z3613,Z7708,(R u1 Z396 1)⟩,⟨Z1153,(R (R Z4948 u15 15) u120 120),Z1153,Z1153⟩,⟨(R u68 Z1863 68),(R (R Z5821 u48 48) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7150,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩⟩,⟨⟨Z618,Z3792,Z618,Z618⟩,⟨(R Z1392 u123 123),Z5137,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2012,Z6721,Z2012,Z2012⟩,⟨(R u53 Z2807 53),Z7279,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z3263 u123 123) u125 125),Z7463,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u78 Z787 78),(R Z4354 u120 120),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1562,Z5432,Z1562,Z1562⟩,⟨(R Z2265 u48 48),Z6898,(R Z2265 u48 48),(R Z2265 u48 48)⟩⟩,⟨⟨(R Z253 u14 14),Z3475,Z7619,(R Z253 u14 14)⟩,⟨Z1018,(R (R Z4670 u48 48) u112 112),Z1018,Z1018⟩,⟨Z1736,(R (R Z5665 u48 48) u112 112),Z1736,Z1736⟩,⟨Z2439,Z7062,Z2439,Z2439⟩⟩,⟨⟨(R u78 Z473 78),Z3671,Z7745,(R u78 Z473 78)⟩,⟨Z1219,(R Z4989 u15 15),Z1219,Z1219⟩,⟨Z1919,(R (R Z5851 u48 48) u112 112),Z1919,Z1919⟩,⟨Z2692,Z7192,Z2692,Z2692⟩⟩,⟨⟨Z639,Z3829,Z639,Z639⟩,⟨Z1424,(R (R (R Z5215 u48 48) u87 87) u112 112),Z1424,Z1424⟩,⟨Z2033,Z6752,Z2033,Z2033⟩,⟨(R u64 Z2873 64),Z7337,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3323,Z7501,(R u68 (R u65 Z118 65) 68)⟩,⟨Z885,Z4416,Z885,Z885⟩,⟨(R Z1601 u87 87),(R (R Z5493 u48 48) u112 112),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2295,Z6936,Z2295,Z2295⟩⟩,⟨⟨Z322,Z3530,Z7648,Z322⟩,⟨Z1090,Z4731,Z1090,Z1090⟩,⟨Z1788,(R (R Z5710 u48 48) u112 112),Z1788,Z1788⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7089,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z531,Z3719,Z7778,Z531⟩,⟨Z1302,(R Z5019 u15 15),Z1302,Z1302⟩,⟨Z1955,Z6253,Z1955,Z1955⟩,⟨(R u53 Z2728 53),Z7224,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z692 78),Z3875,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1450,(R (R (R Z5270 u48 48) u87 87) u112 112),Z1450,Z1450⟩,⟨(R (R Z2082 u112 112) u120 120),Z6791,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u122 (R u121 Z2978 121) 122),Z7398,(R u122 (R u121 Z2978 121) 122),(R u122 (R u121 Z2978 121) 122)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3375,Z7533,(R u68 Z161 68)⟩,⟨Z940,(R Z4499 u120 120),Z940,Z940⟩,⟨Z1633,(R (R Z5566 u48 48) u112 112),Z1633,Z1633⟩,⟨Z2336,Z6972,Z2336,Z2336⟩⟩,⟨⟨(R u4 Z353 4),Z3575,Z7676,(R u4 Z353 4)⟩,⟨Z1120,(R (R Z4927 u15 15) u87 87),Z1120,Z1120⟩,⟨(R u4 Z1827 4),(R (R Z5772 u48 48) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u122 Z2606 122),Z7126,(R u122 Z2606 122),(R u122 Z2606 122)⟩⟩,⟨⟨(R u4 Z561 4),Z3749,Z7815,(R u4 Z561 4)⟩,⟨Z1347,(R (R Z5052 u15 15) u120 120),Z1347,Z1347⟩,⟨Z1981,Z6541,Z1981,Z1981⟩,⟨(R u53 Z2756 53),Z7249,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z735,(R (R Z4106 u15 15) u120 120),Z735,Z735⟩,⟨Z1504,(R Z5306 u87 87),Z1504,Z1504⟩,⟨Z2175,Z6823,Z2175,Z2175⟩,⟨(R u64 Z3057 64),Z7423,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3071 64),Z7429,(R u1 Z5 1)⟩,⟨Z740,Z4135,Z740,Z740⟩,⟨Z1513,Z5325,Z1513,Z1513⟩,⟨Z2180,Z6830,Z2180,Z2180⟩⟩,⟨⟨(R u68 Z166 68),Z3384,Z7553,(R u68 Z166 68)⟩,⟨Z958,(R (R Z4528 u48 48) u112 112),Z958,Z958⟩,⟨Z1640,(R (R Z5571 u48 48) u112 112),Z1640,Z1640⟩,⟨(R (R Z2347 u105 105) u125 125),Z6980,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩⟩,⟨⟨(R u68 Z371 68),Z3583,Z7691,(R u68 Z371 68)⟩,⟨Z1125,(R (R Z4932 u15 15) u87 87),Z1125,Z1125⟩,⟨(R u4 Z1836 4),(R (R Z5796 u48 48) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2623,Z7133,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z577 68),Z3757,Z7838,(R u68 Z577 68)⟩,⟨Z1359,Z5075,Z1359,Z1359⟩,⟨Z1990,Z6561,Z1990,Z1990⟩,⟨(R u53 Z2761 53),Z7254,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3183 u58 58),Z7448,(R u65 Z24 65)⟩,⟨Z756,(R (R Z4239 u87 87) u120 120),Z756,Z756⟩,⟨(R u78 Z1542 78),(R (R (R Z5399 u48 48) u112 112) u120 120),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2222,Z6867,Z2222,Z2222⟩⟩,⟨⟨(R u65 Z207 65),Z3430,Z7592,(R u65 Z207 65)⟩,⟨(R u4 Z990 4),(R (R Z4654 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1692 65),(R (R Z5632 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2395 u112 112),Z7025,(R Z2395 u112 112),(R Z2395 u112 112)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3633,Z7723,(R (R Z436 u89 89) u105 105)⟩,⟨Z1184,(R (R (R Z4959 u15 15) u48 48) u112 112),Z1184,Z1184⟩,⟨(R u53 Z1885 53),(R (R Z5840 u48 48) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2671,Z7167,Z2671,Z2671⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3799,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1398,(R (R (R Z5174 u48 48) u112 112) u120 120),Z1398,Z1398⟩,⟨Z2021,Z6734,Z2021,Z2021⟩,⟨(R u53 Z2818 53),Z7288,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u64 Z3271 64),Z7470,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u1 Z814 1),Z4370,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1580,Z5453,Z1580,Z1580⟩,⟨Z2272,Z6907,Z2272,Z2272⟩⟩,⟨⟨(R u78 Z269 78),Z3491,Z7633,(R u78 Z269 78)⟩,⟨(R u53 Z1038 53),Z4686,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1749,(R (R Z5687 u48 48) u112 112),Z1749,Z1749⟩,⟨Z2444,Z7073,Z2444,Z2444⟩⟩,⟨⟨Z490,Z3683,Z7755,Z490⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5000 u15 15),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z1935,Z5862,Z1935,Z1935⟩,⟨(R Z2713 u120 120),Z7204,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u78 Z681 78),Z3839,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1433,(R Z5235 u87 87),Z1433,Z1433⟩,⟨(R Z2052 u48 48),Z6767,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2882,Z7358,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3337,Z7510,(R u4 Z149 4)⟩,⟨Z903,(R (R Z4444 u48 48) u112 112),Z903,Z903⟩,⟨(R u64 Z1613 64),Z5510,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2302,Z6943,Z2302,Z2302⟩⟩,⟨⟨(R Z333 u87 87),Z3539,Z7660,(R Z333 u87 87)⟩,⟨Z1103,(R Z4910 u15 15),Z1103,Z1103⟩,⟨Z1799,(R (R (R Z5734 u48 48) u112 112) u120 120),Z1799,Z1799⟩,⟨Z2579,Z7110,Z2579,Z2579⟩⟩,⟨⟨Z541,Z3729,Z7789,Z541⟩,⟨Z1325,(R Z5031 u15 15),Z1325,Z1325⟩,⟨Z1964,Z6361,Z1964,Z1964⟩,⟨(R u53 Z2736 53),Z7234,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z697 78),Z3881,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1473,(R Z5284 u87 87),Z1473,Z1473⟩,⟨Z2140,Z6800,Z2140,Z2140⟩,⟨(R u57 Z3000 57),Z7404,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u122 Z3093 122),Z7434,(R u1 Z11 1)⟩,⟨Z744,(R (R Z4162 u48 48) u112 112),Z744,Z744⟩,⟨Z1527,Z5340,Z1527,Z1527⟩,⟨Z2189,Z6837,Z2189,Z2189⟩⟩,⟨⟨(R u68 Z170 68),Z3390,Z7562,(R u68 Z170 68)⟩,⟨(R Z968 u87 87),(R (R Z4564 u48 48) u112 112),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1649,Z5586,Z1649,Z1649⟩,⟨Z2356,Z6996,Z2356,Z2356⟩⟩,⟨⟨(R u68 Z378 68),Z3589,Z7695,(R u68 Z378 68)⟩,⟨Z1134,(R Z4938 u15 15),Z1134,Z1134⟩,⟨(R u68 Z1851 68),(R (R Z5800 u48 48) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2645,Z7139,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z586 68),Z3780,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1372,(R (R Z5108 u48 48) u112 112),Z1372,Z1372⟩,⟨Z2003,Z6653,Z2003,Z2003⟩,⟨(R u117 Z2785 117),Z7262,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 Z3221 64),Z7453,(R u65 Z28 65)⟩,⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4248 u87 87),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1548,Z5403,Z1548,Z1548⟩,⟨(R (R Z2238 u105 105) u123 123),Z6878,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩⟩,⟨⟨(R u65 Z214 65),Z3446,Z7599,(R u65 Z214 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z4659 u48 48) u112 112) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1720,(R (R Z5636 u48 48) u112 112),Z1720,Z1720⟩,⟨Z2415,Z7038,Z2415,Z2415⟩⟩,⟨⟨(R Z461 u14 14),Z3641,Z7735,(R Z461 u14 14)⟩,⟨Z1191,(R Z4968 u15 15),Z1191,Z1191⟩,⟨(R u117 Z1905 117),(R (R Z5844 u48 48) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2678,Z7178,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z629 78),Z3805,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1410,(R Z5179 u120 120),Z1410,Z1410⟩,⟨Z2025,Z6738,Z2025,Z2025⟩,⟨(R u53 Z2822 53),Z7303,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u64 Z3279 64),Z7477,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u65 Z849 65),(R (R Z4396 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1586,Z5479,Z1586,Z1586⟩,⟨Z2284,Z6914,Z2284,Z2284⟩⟩,⟨⟨Z297,Z3500,Z7640,Z297⟩,⟨(R u117 Z1067 117),Z4702,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1762,(R (R Z5691 u48 48) u112 112),Z1762,Z1762⟩,⟨(R Z2448 u112 112),Z7077,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨Z517,Z3691,Z7760,Z517⟩,⟨(R u57 Z1242 57),(R Z5007 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1942,Z5989,Z1942,Z1942⟩,⟨(R Z2717 u120 120),Z7211,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u78 Z685 78),Z3859,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1441,(R Z5246 u87 87),Z1441,Z1441⟩,⟨Z2057,Z6779,Z2057,Z2057⟩,⟨(R u57 Z2928 57),Z7375,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3352,Z7518,(R u4 Z153 4)⟩,⟨Z915,(R Z4455 u120 120),Z915,Z915⟩,⟨(R u64 Z1619 64),(R (R Z5525 u48 48) u112 112),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2318,Z6956,Z2318,Z2318⟩⟩,⟨⟨(R u4 Z340 4),Z3546,Z7665,(R u4 Z340 4)⟩,⟨Z1110,(R (R (R Z4914 u15 15) u48 48) u112 112),Z1110,Z1110⟩,⟨Z1814,(R Z5749 u120 120),Z1814,Z1814⟩,⟨Z2598,Z7115,Z2598,Z2598⟩⟩,⟨⟨Z546,Z3735,Z7797,Z546⟩,⟨(R u122 Z1330 122),(R (R (R Z5037 u15 15) u48 48) u112 112),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z1971,Z6469,Z1971,Z1971⟩,⟨(R u117 Z2744 117),Z7240,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z701 78),Z3886,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R (R Z5293 u48 48) u87 87) u112 112),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2151,Z6811,Z2151,Z2151⟩,⟨(R u57 Z3010 57),Z7409,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u53 Z3110 53) 57),Z7438,(R u1 Z15 1)⟩,⟨Z748,(R Z4175 u120 120),Z748,Z748⟩,⟨Z1531,(R (R Z5356 u48 48) u112 112),Z1531,Z1531⟩,⟨Z2195,Z6845,Z2195,Z2195⟩⟩,⟨⟨(R u68 Z174 68),Z3417,Z7571,(R u68 Z174 68)⟩,⟨(R u4 Z976 4),(R Z4606 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1656 u128 128),Z5596,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u78 Z2381 78),Z7007,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R u1 Z389 1),Z3595,Z7703,(R u1 Z389 1)⟩,⟨Z1146,(R Z4944 u15 15),Z1146,Z1146⟩,⟨(R u68 Z1859 68),(R (R Z5818 u48 48) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2660 u113 113) u123 123),Z7143,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩⟩,⟨⟨(R u68 Z592 68),Z3786,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1389 u89 89) u123 123),Z5116,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨Z2009,Z6716,Z2009,Z2009⟩,⟨(R u117 Z2789 117),Z7272,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3259 u123 123) u125 125) u128 128),Z7459,(R u65 Z32 65)⟩,⟨(R (R Z784 u14 14) u48 48),(R (R Z4286 u48 48) u112 112),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1557,(R (R Z5424 u48 48) u112 112),Z1557,Z1557⟩,⟨Z2245,Z6889,Z2245,Z2245⟩⟩,⟨⟨(R Z249 u14 14),Z3471,Z7605,(R Z249 u14 14)⟩,⟨(R u68 Z1013 68),(R (R Z4665 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1729,(R Z5648 u120 120),Z1729,Z1729⟩,⟨(R (R Z2425 u15 15) u48 48),Z7047,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩⟩,⟨⟨(R Z466 u14 14),Z3647,Z7742,(R Z466 u14 14)⟩,⟨Z1197,(R Z4979 u15 15),Z1197,Z1197⟩,⟨(R u117 Z1913 117),(R (R (R Z5848 u48 48) u112 112) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2689,Z7186,Z2689,Z2689⟩⟩,⟨⟨(R u78 Z634 78),Z3823,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1419,Z5192,Z1419,Z1419⟩,⟨Z2029,Z6745,Z2029,Z2029⟩,⟨(R u64 Z2864 64),Z7312,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3317,Z7486,(R u68 (R u65 Z115 65) 68)⟩,⟨Z873,(R Z4408 u120 120),Z873,Z873⟩,⟨Z1595,(R (R (R Z5490 u48 48) u112 112) u120 120),Z1595,Z1595⟩,⟨Z2292,Z6932,Z2292,Z2292⟩⟩,⟨⟨(R Z306 u15 15),Z3506,Z7645,(R Z306 u15 15)⟩,⟨Z1079,(R Z4719 u120 120),Z1079,Z1079⟩,⟨Z1770,(R Z5704 u120 120),Z1770,Z1770⟩,⟨(R Z2452 u112 112),Z7083,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨Z522,Z3710,Z7769,Z522⟩,⟨Z1294,(R Z5015 u15 15),Z1294,Z1294⟩,⟨Z1951,Z6129,Z1951,Z1951⟩,⟨(R u53 Z2724 53),Z7217,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z689 78),Z3868,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1445,(R (R (R Z5261 u48 48) u87 87) u112 112),Z1445,Z1445⟩,⟨(R Z2079 u120 120),Z6787,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u122 (R u121 Z2975 121) 122),Z7386,(R u122 (R u121 Z2975 121) 122),(R u122 (R u121 Z2975 121) 122)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3359,Z7526,(R u4 Z157 4)⟩,⟨Z928,Z4464,Z928,Z928⟩,⟨(R u64 Z1624 64),(R (R Z5552 u48 48) u112 112),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2323,Z6965,Z2323,Z2323⟩⟩,⟨⟨(R u4 Z347 4),Z3568,Z7671,(R u4 Z347 4)⟩,⟨Z1116,(R (R Z4923 u15 15) u87 87),Z1116,Z1116⟩,⟨Z1818,(R (R Z5769 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2602,Z7122,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z555 4),Z3741,Z7805,(R u4 Z555 4)⟩,⟨Z1343,(R (R (R Z5041 u15 15) u48 48) u112 112),Z1343,Z1343⟩,⟨Z1975,Z6515,Z1975,Z1975⟩,⟨Z2753,Z7245,Z2753,Z2753⟩⟩,⟨⟨Z732,(R (R (R Z4094 u15 15) u48 48) u112 112),Z732,Z732⟩,⟨Z1500,(R (R (R Z5297 u48 48) u87 87) u112 112),Z1500,Z1500⟩,⟨(R Z2161 u58 58),Z6819,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 Z3014 57),Z7417,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3158,Z7444,(R u65 Z20 65)⟩,⟨Z752,(R Z4216 u87 87),Z752,Z752⟩,⟨(R u78 Z1536 78),Z5384,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2207,Z6857,Z2207,Z2207⟩⟩,⟨⟨(R u1 Z181 1),Z3424,Z7582,(R u1 Z181 1)⟩,⟨(R u4 Z984 4),(R Z4634 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u1 Z1663 1),Z5606,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2391,Z7014,Z2391,Z2391⟩⟩,⟨⟨(R u1 Z398 1),Z3620,Z7713,(R u1 Z398 1)⟩,⟨Z1154,(R Z4949 u15 15),Z1154,Z1154⟩,⟨(R u68 Z1864 68),(R (R Z5822 u48 48) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2666,Z7156,Z2666,Z2666⟩⟩,⟨⟨Z619,Z3793,Z619,Z619⟩,⟨(R (R Z1393 u89 89) u123 123),(R (R Z5150 u48 48) u112 112),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2013,Z6725,Z2013,Z2013⟩,⟨(R u53 Z2808 53),Z7280,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u64 Z3265 64),Z7464,(R u4 (R u1 Z37 1) 4)⟩,⟨Z792,(R Z4355 u120 120),Z792,Z792⟩,⟨Z1564,(R (R Z5436 u48 48) u112 112),Z1564,Z1564⟩,⟨Z2266,Z6899,Z2266,Z2266⟩⟩,⟨⟨(R Z254 u14 14),Z3477,Z7620,(R Z254 u14 14)⟩,⟨Z1023,(R (R Z4671 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1737,Z5671,Z1737,Z1737⟩,⟨Z2440,Z7068,Z2440,Z2440⟩⟩,⟨⟨Z476,Z3674,Z7748,Z476⟩,⟨Z1222,(R Z4991 u15 15),Z1222,Z1222⟩,⟨Z1924,(R (R Z5852 u48 48) u112 112),Z1924,Z1924⟩,⟨Z2694,Z7196,Z2694,Z2694⟩⟩,⟨⟨Z641,Z3830,Z641,Z641⟩,⟨Z1425,(R Z5221 u87 87),Z1425,Z1425⟩,⟨Z2034,Z6754,Z2034,Z2034⟩,⟨(R u64 Z2876 64),Z7339,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3325,Z7502,(R u4 Z144 4)⟩,⟨Z887,Z4422,Z887,Z887⟩,⟨(R Z1605 u87 87),Z5501,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2296,Z6939,Z2296,Z2296⟩⟩,⟨⟨(R Z328 u87 87),Z3531,Z7649,(R Z328 u87 87)⟩,⟨Z1093,(R Z4905 u15 15),Z1093,Z1093⟩,⟨Z1789,(R (R Z5718 u48 48) u112 112),Z1789,Z1789⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7091,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z532,Z3721,Z7783,Z532⟩,⟨Z1305,(R (R (R Z5022 u15 15) u48 48) u112 112),Z1305,Z1305⟩,⟨Z1957,Z6301,Z1957,Z1957⟩,⟨(R u53 Z2729 53),Z7227,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z693 78),Z3876,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1464,(R Z5275 u87 87),Z1464,Z1464⟩,⟨(R u57 Z2086 57),Z6795,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u122 (R u121 Z2979 121) 122),Z7399,(R u122 (R u121 Z2979 121) 122),(R u122 (R u121 Z2979 121) 122)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3376,Z7535,(R u68 Z162 68)⟩,⟨Z941,Z4506,Z941,Z941⟩,⟨Z1634,(R (R Z5567 u48 48) u112 112),Z1634,Z1634⟩,⟨(R (R Z2342 u105 105) u125 125),Z6974,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩⟩,⟨⟨(R u68 Z361 68),Z3577,Z7678,(R u68 Z361 68)⟩,⟨Z1121,(R (R Z4928 u15 15) u87 87),Z1121,Z1121⟩,⟨(R u4 Z1828 4),(R (R Z5773 u48 48) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2609 u113 113),Z7128,(R Z2609 u113 113),(R Z2609 u113 113)⟩⟩,⟨⟨(R u4 Z563 4),Z3750,Z7819,(R u4 Z563 4)⟩,⟨Z1348,(R Z5054 u15 15),Z1348,Z1348⟩,⟨Z1982,Z6545,Z1982,Z1982⟩,⟨(R u53 Z2757 53),Z7250,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z736,(R (R Z4108 u15 15) u120 120),Z736,Z736⟩,⟨Z1505,(R (R Z5308 u87 87) u120 120),Z1505,Z1505⟩,⟨(R u122 Z2176 122),Z6825,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3060,Z7424,Z3060,Z3060⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3072,Z7430,(R u1 Z7 1)⟩,⟨Z741,Z4138,Z741,Z741⟩,⟨Z1515,Z5327,Z1515,Z1515⟩,⟨(R u122 Z2181 122),Z6831,(R u122 Z2181 122),(R u122 Z2181 122)⟩⟩,⟨⟨(R u68 Z167 68),Z3385,Z7554,(R u68 Z167 68)⟩,⟨(R Z964 u87 87),(R Z4538 u120 120),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1643,Z5575,Z1643,Z1643⟩,⟨Z2348,Z6986,Z2348,Z2348⟩⟩,⟨⟨(R u68 Z372 68),Z3585,Z7692,(R u68 Z372 68)⟩,⟨Z1126,(R (R (R Z4933 u15 15) u87 87) u120 120),Z1126,Z1126⟩,⟨(R u4 Z1837 4),(R (R Z5797 u48 48) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2634,Z7134,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z580 68),Z3763,Z7840,(R u68 Z580 68)⟩,⟨Z1363,(R (R Z5081 u48 48) u112 112),Z1363,Z1363⟩,⟨Z1995,Z6577,Z1995,Z1995⟩,⟨(R u53 Z2762 53),Z7255,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u122 Z3203 122),Z7449,(R u65 Z25 65)⟩,⟨Z757,(R (R Z4240 u87 87) u120 120),Z757,Z757⟩,⟨(R u78 Z1543 78),(R (R Z5400 u48 48) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2224,Z6870,Z2224,Z2224⟩⟩,⟨⟨(R u65 Z208 65),Z3441,Z7593,(R u65 Z208 65)⟩,⟨(R u68 Z999 68),(R (R Z4656 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1698 65),(R (R Z5633 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2401,Z7027,Z2401,Z2401⟩⟩,⟨⟨Z440,Z3635,Z7725,Z440⟩,⟨Z1185,(R Z4960 u15 15),Z1185,Z1185⟩,⟨(R u53 Z1891 53),(R (R Z5841 u48 48) u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2672,Z7168,Z2672,Z2672⟩⟩,⟨⟨(R u78 Z626 78),Z3800,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1401,(R (R Z5175 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2022,Z6735,Z2022,Z2022⟩,⟨(R u53 Z2819 53),Z7290,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u64 Z3273 64),Z7472,(R u68 (R u65 Z64 65) 68)⟩,⟨Z833,Z4381,Z833,Z833⟩,⟨Z1582,(R (R Z5457 u48 48) u112 112),Z1582,Z1582⟩,⟨Z2276,Z6910,Z2276,Z2276⟩⟩,⟨⟨(R u78 Z274 78),Z3493,Z7636,(R u78 Z274 78)⟩,⟨(R u117 Z1056 117),(R Z4694 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1755,(R (R Z5688 u48 48) u112 112),Z1755,Z1755⟩,⟨Z2445,Z7074,Z2445,Z2445⟩⟩,⟨⟨Z493,Z3684,Z7756,Z493⟩,⟨(R (R Z1233 u87 87) u120 120),(R Z5001 u15 15),(R (R Z1233 u87 87) u120 120),(R (R Z1233 u87 87) u120 120)⟩,⟨Z1936,(R Z5865 u120 120),Z1936,Z1936⟩,⟨(R Z2714 u120 120),Z7205,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u78 Z682 78),Z3840,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1435,(R Z5236 u87 87),Z1435,Z1435⟩,⟨Z2053,Z6770,Z2053,Z2053⟩,⟨(R u57 Z2920 57),Z7359,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3339,Z7512,(R u4 Z150 4)⟩,⟨Z911,Z4446,Z911,Z911⟩,⟨Z1614,(R (R Z5514 u48 48) u112 112),Z1614,Z1614⟩,⟨Z2304,Z6944,Z2304,Z2304⟩⟩,⟨⟨Z334,Z3540,Z7661,Z334⟩,⟨Z1105,(R Z4911 u15 15),Z1105,Z1105⟩,⟨Z1803,(R (R Z5735 u48 48) u112 112),Z1803,Z1803⟩,⟨(R Z2581 u58 58),Z7111,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨Z543,Z3730,Z7791,Z543⟩,⟨Z1326,(R (R Z5032 u15 15) u120 120),Z1326,Z1326⟩,⟨Z1965,Z6409,Z1965,Z1965⟩,⟨(R u117 Z2737 117),Z7235,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z698 78),Z3882,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1476,(R (R (R Z5285 u48 48) u87 87) u112 112),Z1476,Z1476⟩,⟨Z2143,Z6803,Z2143,Z2143⟩,⟨(R u57 Z3001 57),Z7405,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u122 Z3094 122),Z7435,(R u1 Z12 1)⟩,⟨Z745,Z4166,Z745,Z745⟩,⟨Z1528,Z5341,Z1528,Z1528⟩,⟨Z2190,Z6840,Z2190,Z2190⟩⟩,⟨⟨(R u68 Z171 68),Z3412,Z7567,(R u68 Z171 68)⟩,⟨(R Z969 u87 87),Z4572,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1653,(R (R Z5591 u48 48) u112 112),Z1653,Z1653⟩,⟨Z2365,Z6997,Z2365,Z2365⟩⟩,⟨⟨(R u68 Z379 68),Z3591,Z7699,(R u68 Z379 68)⟩,⟨Z1135,(R Z4940 u15 15),Z1135,Z1135⟩,⟨(R u68 Z1853 68),(R (R Z5801 u48 48) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2646,Z7140,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z587 68),Z3782,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1373,Z5113,Z1373,Z1373⟩,⟨Z2004,Z6665,Z2004,Z2004⟩,⟨(R u117 Z2786 117),Z7266,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3237,Z7454,(R u65 Z29 65)⟩,⟨(R (R (R Z781 u14 14) u15 15) u48 48),(R Z4251 u87 87),(R (R (R Z781 u14 14) u15 15) u48 48),(R (R (R Z781 u14 14) u15 15) u48 48)⟩,⟨Z1553,(R Z5414 u120 120),Z1553,Z1553⟩,⟨(R (R Z2239 u105 105) u123 123),Z6879,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩⟩,⟨⟨(R u65 Z218 65),Z3449,Z7601,(R u65 Z218 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z4660 u48 48) u112 112) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1723,(R (R Z5637 u48 48) u112 112),Z1723,Z1723⟩,⟨Z2418,Z7041,Z2418,Z2418⟩⟩,⟨⟨(R Z462 u14 14),Z3642,Z7736,(R Z462 u14 14)⟩,⟨Z1193,(R Z4971 u15 15),Z1193,Z1193⟩,⟨(R u117 Z1907 117),(R (R Z5845 u48 48) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2679,Z7182,Z2679,Z2679⟩⟩,⟨⟨(R u78 Z631 78),Z3806,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1415,(R Z5188 u120 120),Z1415,Z1415⟩,⟨Z2026,Z6739,Z2026,Z2026⟩,⟨(R u117 Z2843 117),Z7304,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u64 Z3282 64),Z7479,(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z859 u89 89) u113 113),Z4397,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1589,(R (R Z5481 u48 48) u112 112),Z1589,Z1589⟩,⟨(R Z2289 u112 112),Z6920,(R Z2289 u112 112),(R Z2289 u112 112)⟩⟩,⟨⟨(R Z302 u15 15),Z3501,Z7641,(R Z302 u15 15)⟩,⟨(R u117 Z1069 117),Z4704,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1763,(R (R Z5692 u48 48) u112 112),Z1763,Z1763⟩,⟨(R Z2449 u112 112),Z7078,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R Z518 u15 15),Z3692,Z7763,(R Z518 u15 15)⟩,⟨(R u57 Z1244 57),(R Z5010 u15 15),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1943,Z6061,Z1943,Z1943⟩,⟨(R Z2718 u120 120),Z7212,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u78 Z686 78),Z3861,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1442,(R (R (R Z5251 u48 48) u87 87) u112 112),Z1442,Z1442⟩,⟨Z2060,Z6781,Z2060,Z2060⟩,⟨(R (R u57 Z2929 57) u58 58),Z7379,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3353,Z7520,(R u4 Z154 4)⟩,⟨Z916,(R Z4456 u120 120),Z916,Z916⟩,⟨Z1620,Z5531,Z1620,Z1620⟩,⟨Z2319,Z6959,Z2319,Z2319⟩⟩,⟨⟨(R u4 Z341 4),Z3550,Z7667,(R u4 Z341 4)⟩,⟨Z1113,(R Z4915 u15 15),Z1113,Z1113⟩,⟨Z1815,(R (R Z5754 u48 48) u112 112),Z1815,Z1815⟩,⟨Z2599,Z7116,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z548 4),Z3737,Z7800,(R u4 Z548 4)⟩,⟨(R u122 Z1334 122),(R (R (R (R Z5038 u15 15) u48 48) u112 112) u120 120),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z1972,Z6471,Z1972,Z1972⟩,⟨(R u117 Z2745 117),Z7241,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z702 78),Z3891,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1497 u125 125),(R (R (R (R Z5294 u48 48) u87 87) u112 112) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2154,Z6812,Z2154,Z2154⟩,⟨(R u57 Z3011 57),Z7411,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 (R u53 Z3116 53) 57),Z7440,(R u1 Z16 1)⟩,⟨Z749,Z4182,Z749,Z749⟩,⟨(R u78 Z1532 78),(R (R Z5366 u48 48) u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2196,Z6850,Z2196,Z2196⟩⟩,⟨⟨Z175,Z3418,Z7572,Z175⟩,⟨(R u4 Z978 4),(R Z4607 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1657 u128 128),Z5597,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2382,Z7009,Z2382,Z2382⟩⟩,⟨⟨(R u1 Z392 1),Z3596,Z7706,(R u1 Z392 1)⟩,⟨Z1148,(R (R (R Z4945 u15 15) u48 48) u112 112),Z1148,Z1148⟩,⟨(R u68 Z1860 68),(R (R (R Z5819 u48 48) u112 112) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2661 u113 113) u123 123),Z7145,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩⟩,⟨⟨Z595,Z3787,Z595,Z595⟩,⟨(R (R Z1390 u89 89) u123 123),(R (R Z5120 u48 48) u112 112),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z2010,Z6717,Z2010,Z2010⟩,⟨(R Z2805 u120 120),Z7274,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3260 u123 123) u125 125) u128 128),Z7461,(R u65 Z33 65)⟩,⟨(R u78 Z785 78),(R (R Z4342 u48 48) u112 112),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1558,Z5430,Z1558,Z1558⟩,⟨(R Z2263 u48 48),Z6893,(R Z2263 u48 48),(R Z2263 u48 48)⟩⟩,⟨⟨(R Z250 u14 14),Z3472,Z7607,(R Z250 u14 14)⟩,⟨(R u68 Z1015 68),(R (R Z4666 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1734,(R Z5649 u120 120),Z1734,Z1734⟩,⟨(R (R Z2426 u15 15) u48 48),Z7051,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩⟩,⟨⟨(R u78 Z467 78),Z3649,Z7743,(R u78 Z467 78)⟩,⟨Z1203,(R (R (R Z4984 u15 15) u48 48) u112 112),Z1203,Z1203⟩,⟨(R u117 Z1914 117),(R (R (R Z5849 u48 48) u112 112) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2690,Z7190,Z2690,Z2690⟩⟩,⟨⟨(R u78 Z635 78),Z3826,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1420,(R (R (R Z5201 u48 48) u87 87) u112 112),Z1420,Z1420⟩,⟨Z2030,Z6746,Z2030,Z2030⟩,⟨Z2865,Z7333,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3319,Z7493,(R u68 (R u65 Z116 65) 68)⟩,⟨Z879,Z4412,Z879,Z879⟩,⟨Z1598,(R (R Z5491 u48 48) u112 112),Z1598,Z1598⟩,⟨(R Z2293 u112 112),Z6934,(R Z2293 u112 112),(R Z2293 u112 112)⟩⟩,⟨⟨(R Z307 u15 15),Z3527,Z7646,(R Z307 u15 15)⟩,⟨Z1087,Z4722,Z1087,Z1087⟩,⟨Z1782,Z5706,Z1782,Z1782⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7085,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z523,Z3712,Z7771,Z523⟩,⟨Z1299,(R Z5016 u15 15),Z1299,Z1299⟩,⟨Z1952,Z6193,Z1952,Z1952⟩,⟨(R u53 Z2725 53),Z7220,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z690 78),Z3873,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1446,(R Z5266 u87 87),Z1446,Z1446⟩,⟨(R (R Z2080 u112 112) u120 120),Z6789,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u122 (R u121 Z2976 121) 122),Z7388,(R u122 (R u121 Z2976 121) 122),(R u122 (R u121 Z2976 121) 122)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3372,Z7527,(R u4 Z158 4)⟩,⟨Z935,(R (R Z4486 u48 48) u112 112),Z935,Z935⟩,⟨(R u64 Z1625 64),(R (R Z5559 u48 48) u112 112),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2325,Z6967,Z2325,Z2325⟩⟩,⟨⟨(R u4 Z351 4),Z3570,Z7674,(R u4 Z351 4)⟩,⟨Z1117,(R (R Z4925 u15 15) u87 87),Z1117,Z1117⟩,⟨(R u4 Z1822 4),(R (R (R Z5770 u48 48) u112 112) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u122 Z2604 122),Z7123,(R u122 Z2604 122),(R u122 Z2604 122)⟩⟩,⟨⟨(R u4 Z557 4),Z3743,Z7806,(R u4 Z557 4)⟩,⟨Z1344,(R (R Z5043 u15 15) u120 120),Z1344,Z1344⟩,⟨Z1976,Z6533,Z1976,Z1976⟩,⟨(R u53 Z2754 53),Z7246,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z733,(R (R (R Z4096 u15 15) u48 48) u112 112),Z733,Z733⟩,⟨Z1501,(R Z5298 u87 87),Z1501,Z1501⟩,⟨Z2173,Z6821,Z2173,Z2173⟩,⟨(R u57 Z3015 57),Z7420,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3172 64),Z7445,(R u65 Z21 65)⟩,⟨Z753,(R (R (R Z4226 u48 48) u87 87) u112 112),Z753,Z753⟩,⟨(R u78 Z1538 78),(R (R Z5390 u48 48) u112 112),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2210,Z6859,Z2210,Z2210⟩⟩,⟨⟨(R u1 Z186 1),Z3425,Z7583,(R u1 Z186 1)⟩,⟨(R u4 Z986 4),(R (R Z4649 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u1 Z1666 1),(R (R Z5610 u48 48) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u78 Z2392 78),Z7018,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨(R u65 Z415 65),Z3621,Z7719,(R u65 Z415 65)⟩,⟨Z1155,(R Z4950 u15 15),Z1155,Z1155⟩,⟨Z1871,Z5837,Z1871,Z1871⟩,⟨Z2667,Z7159,Z2667,Z2667⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3794,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1394,(R (R Z5158 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2014,Z6729,Z2014,Z2014⟩,⟨(R u53 Z2809 53),Z7281,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u64 Z3266 64),Z7465,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u78 Z798 78),(R Z4356 u120 120),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1566,Z5441,Z1566,Z1566⟩,⟨(R Z2267 u48 48),Z6902,(R Z2267 u48 48),(R Z2267 u48 48)⟩⟩,⟨⟨(R u78 Z262 78),Z3481,Z7621,(R u78 Z262 78)⟩,⟨(R u53 Z1027 53),(R (R Z4672 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1738,(R (R Z5673 u48 48) u112 112),Z1738,Z1738⟩,⟨Z2441,Z7070,Z2441,Z2441⟩⟩,⟨⟨(R u78 Z478 78),Z3675,Z7749,(R u78 Z478 78)⟩,⟨(R Z1229 u87 87),(R Z4992 u15 15),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z1929,Z5855,Z1929,Z1929⟩,⟨Z2696,Z7198,Z2696,Z2696⟩⟩,⟨⟨Z651,Z3833,Z651,Z651⟩,⟨Z1426,(R Z5223 u87 87),Z1426,Z1426⟩,⟨Z2036,Z6758,Z2036,Z2036⟩,⟨(R u64 Z2877 64),Z7340,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3327,Z7505,(R u4 Z145 4)⟩,⟨Z888,Z4430,Z888,Z888⟩,⟨Z1606,(R Z5504 u120 120),Z1606,Z1606⟩,⟨Z2297,Z6940,Z2297,Z2297⟩⟩,⟨⟨Z329,Z3534,Z7650,Z329⟩,⟨Z1098,(R Z4906 u15 15),Z1098,Z1098⟩,⟨Z1790,(R (R Z5725 u48 48) u112 112),Z1790,Z1790⟩,⟨Z2560,Z7093,Z2560,Z2560⟩⟩,⟨⟨Z535,Z3725,Z7785,Z535⟩,⟨(R Z1310 u58 58),(R (R Z5025 u15 15) u120 120),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z1961,Z6305,Z1961,Z1961⟩,⟨(R u53 Z2731 53),Z7228,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z694 78),Z3877,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1469,(R Z5276 u87 87),Z1469,Z1469⟩,⟨(R u57 Z2089 57),Z6796,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u122 (R u121 Z2980 121) 122),Z7400,(R u122 (R u121 Z2980 121) 122),(R u122 (R u121 Z2980 121) 122)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3378,Z7536,(R u68 Z163 68)⟩,⟨Z942,Z4509,Z942,Z942⟩,⟨Z1635,(R (R (R Z5568 u48 48) u112 112) u120 120),Z1635,Z1635⟩,⟨(R (R Z2344 u105 105) u125 125),Z6976,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩⟩,⟨⟨(R u68 Z365 68),Z3579,Z7682,(R u68 Z365 68)⟩,⟨Z1122,(R (R Z4929 u15 15) u87 87),Z1122,Z1122⟩,⟨(R u4 Z1831 4),(R Z5785 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2613,Z7129,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z564 4),Z3753,Z7821,(R u4 Z564 4)⟩,⟨Z1349,(R (R (R Z5066 u48 48) u87 87) u112 112),Z1349,Z1349⟩,⟨Z1984,Z6549,Z1984,Z1984⟩,⟨(R u53 Z2758 53),Z7251,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z737,(R Z4112 u15 15),Z737,Z737⟩,⟨Z1507,(R (R Z5309 u87 87) u120 120),Z1507,Z1507⟩,⟨Z2177,Z6826,Z2177,Z2177⟩,⟨Z3061,Z7426,Z3061,Z3061⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3076 u58 58),Z7431,(R u1 Z8 1)⟩,⟨Z742,Z4143,Z742,Z742⟩,⟨Z1518,(R (R Z5333 u48 48) u112 112),Z1518,Z1518⟩,⟨(R u122 Z2182 122),Z6833,(R u122 Z2182 122),(R u122 Z2182 122)⟩⟩,⟨⟨(R u68 Z168 68),Z3386,Z7555,(R u68 Z168 68)⟩,⟨(R Z966 u87 87),(R Z4540 u120 120),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1644,(R Z5582 u120 120),Z1644,Z1644⟩,⟨Z2353,Z6989,Z2353,Z2353⟩⟩,⟨⟨(R u68 Z373 68),Z3586,Z7693,(R u68 Z373 68)⟩,⟨Z1127,(R (R Z4935 u15 15) u87 87),Z1127,Z1127⟩,⟨(R u4 Z1838 4),(R (R (R Z5798 u48 48) u112 112) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2635,Z7135,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z581 68),Z3775,Z7843,(R u68 Z581 68)⟩,⟨Z1364,Z5087,Z1364,Z1364⟩,⟨Z1998,Z6579,Z1998,Z1998⟩,⟨(R u53 Z2763 53),Z7259,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3208 u125 125) u128 128),Z7450,(R u65 Z26 65)⟩,⟨Z758,(R Z4244 u87 87),Z758,Z758⟩,⟨(R u78 Z1545 78),(R (R Z5401 u48 48) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2233,Z6871,Z2233,Z2233⟩⟩,⟨⟨(R u65 Z212 65),Z3443,Z7595,(R u65 Z212 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z4657 u48 48) u112 112) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R (R Z5634 u48 48) u112 112) u120 120),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2412,Z7031,Z2412,Z2412⟩⟩,⟨⟨Z450,Z3637,Z7727,Z450⟩,⟨Z1186,(R Z4961 u15 15),Z1186,Z1186⟩,⟨(R u117 Z1900 117),(R (R Z5842 u48 48) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2673,Z7170,Z2673,Z2673⟩⟩,⟨⟨(R u78 Z627 78),Z3801,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1406,(R (R Z5176 u48 48) u112 112),Z1406,Z1406⟩,⟨Z2023,Z6736,Z2023,Z2023⟩,⟨(R u53 Z2820 53),Z7295,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u64 Z3275 64),Z7475,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z840 65),(R (R Z4393 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1583,(R (R Z5466 u48 48) u112 112),Z1583,Z1583⟩,⟨Z2278,Z6911,Z2278,Z2278⟩⟩,⟨⟨Z277,Z3495,Z7637,Z277⟩,⟨(R u117 Z1058 117),(R Z4695 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1760,(R (R (R Z5689 u48 48) u112 112) u120 120),Z1760,Z1760⟩,⟨Z2446,Z7075,Z2446,Z2446⟩⟩,⟨⟨(R Z514 u15 15),Z3689,Z7757,(R Z514 u15 15)⟩,⟨(R Z1234 u120 120),(R (R (R Z5005 u15 15) u48 48) u112 112),(R Z1234 u120 120),(R Z1234 u120 120)⟩,⟨Z1937,Z5866,Z1937,Z1937⟩,⟨(R Z2715 u120 120),Z7207,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u78 Z683 78),Z3841,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1438,(R (R (R Z5240 u48 48) u87 87) u112 112),Z1438,Z1438⟩,⟨(R Z2055 u48 48),Z6773,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2926 57),Z7366,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3341,Z7514,(R u4 Z151 4)⟩,⟨Z913,Z4450,Z913,Z913⟩,⟨Z1617,Z5519,Z1617,Z1617⟩,⟨Z2310,Z6947,Z2310,Z2310⟩⟩,⟨⟨(R u4 Z335 4),Z3543,Z7663,(R u4 Z335 4)⟩,⟨Z1107,(R Z4912 u15 15),Z1107,Z1107⟩,⟨Z1808,(R (R Z5736 u48 48) u112 112),Z1808,Z1808⟩,⟨(R Z2582 u58 58),Z7112,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨Z544,Z3732,Z7792,Z544⟩,⟨Z1328,(R Z5034 u15 15),Z1328,Z1328⟩,⟨Z1966,Z6453,Z1966,Z1966⟩,⟨(R u117 Z2740 117),Z7236,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z699 78),Z3883,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1487,(R Z5290 u87 87),Z1487,Z1487⟩,⟨Z2147,Z6808,Z2147,Z2147⟩,⟨(R u57 Z3002 57),Z7407,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3098,Z7436,(R u1 Z13 1)⟩,⟨Z746,Z4167,Z746,Z746⟩,⟨(R u78 Z1529 78),(R (R Z5345 u48 48) u112 112),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2193,Z6842,Z2193,Z2193⟩⟩,⟨⟨(R u68 Z172 68),Z3413,Z7568,(R u68 Z172 68)⟩,⟨Z970,Z4580,Z970,Z970⟩,⟨(R Z1654 u128 128),Z5593,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2370 u14 14) u48 48),Z7002,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨Z384,Z3593,Z7701,Z384⟩,⟨Z1137,(R Z4941 u15 15),Z1137,Z1137⟩,⟨(R u68 Z1854 68),(R Z5813 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2649,Z7141,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z589 68),Z3783,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1375,Z5114,Z1375,Z1375⟩,⟨Z2007,Z6689,Z2007,Z2007⟩,⟨(R u117 Z2787 117),Z7268,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3257,Z7455,(R u65 Z30 65)⟩,⟨(R (R (R Z782 u14 14) u15 15) u48 48),Z4262,(R (R (R Z782 u14 14) u15 15) u48 48),(R (R (R Z782 u14 14) u15 15) u48 48)⟩,⟨Z1554,Z5417,Z1554,Z1554⟩,⟨(R (R Z2241 u105 105) u123 123),Z6881,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩⟩,⟨⟨(R u65 Z219 65),Z3469,Z7602,(R u65 Z219 65)⟩,⟨(R u68 Z1010 68),(R (R Z4661 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1724,Z5641,Z1724,Z1724⟩,⟨(R (R Z2423 u15 15) u48 48),Z7042,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩⟩,⟨⟨Z464,Z3644,Z7737,Z464⟩,⟨Z1195,(R (R (R Z4972 u15 15) u48 48) u112 112),Z1195,Z1195⟩,⟨(R u117 Z1909 117),(R (R Z5846 u48 48) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2680,Z7184,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z632 78),Z3808,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1417,(R Z5189 u120 120),Z1417,Z1417⟩,⟨Z2027,Z6740,Z2027,Z2027⟩,⟨(R u117 Z2844 117),Z7305,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u64 (R Z3287 u48 48) 64),Z7483,(R u4 (R u1 Z91 1) 4)⟩,⟨Z864,(R Z4406 u120 120),Z864,Z864⟩,⟨Z1591,(R (R Z5488 u48 48) u112 112),Z1591,Z1591⟩,⟨(R Z2290 u112 112),Z6928,(R Z2290 u112 112),(R Z2290 u112 112)⟩⟩,⟨⟨(R Z303 u15 15),Z3503,Z7643,(R Z303 u15 15)⟩,⟨(R Z1070 u87 87),(R Z4714 u120 120),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1764,Z5693,Z1764,Z1764⟩,⟨(R Z2450 u112 112),Z7079,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R Z519 u15 15),Z3696,Z7764,(R Z519 u15 15)⟩,⟨(R u57 Z1248 57),(R Z5013 u15 15),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1945,Z6077,Z1945,Z1945⟩,⟨(R u53 Z2722 53),Z7213,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z687 78),Z3862,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1443,(R (R Z5254 u87 87) u120 120),Z1443,Z1443⟩,⟨(R (R Z2077 u112 112) u120 120),Z6782,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u122 (R u121 Z2973 121) 122),Z7381,(R u122 (R u121 Z2973 121) 122),(R u122 (R u121 Z2973 121) 122)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3355,Z7523,(R u4 Z155 4)⟩,⟨Z917,Z4458,Z917,Z917⟩,⟨(R u64 Z1622 64),(R (R Z5535 u48 48) u112 112),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2320,Z6962,Z2320,Z2320⟩⟩,⟨⟨(R u4 Z345 4),Z3563,Z7669,(R u4 Z345 4)⟩,⟨Z1114,(R Z4916 u15 15),Z1114,Z1114⟩,⟨Z1816,(R (R Z5761 u48 48) u112 112),Z1816,Z1816⟩,⟨(R u122 Z2600 122),Z7119,(R u122 Z2600 122),(R u122 Z2600 122)⟩⟩,⟨⟨(R u4 Z551 4),Z3738,Z7801,(R u4 Z551 4)⟩,⟨(R Z1335 u89 89),(R (R (R Z5039 u15 15) u48 48) u112 112),(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z1973,Z6493,Z1973,Z1973⟩,⟨(R u117 Z2751 117),Z7242,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z703 78),(R Z3959 u120 120),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R (R Z5295 u48 48) u87 87) u112 112),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R Z2157 u58 58),Z6815,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u57 Z3012 57),Z7412,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 (R u53 Z3122 53) 57),Z7441,(R u1 Z17 1)⟩,⟨Z750,Z4186,Z750,Z750⟩,⟨(R u78 Z1534 78),(R (R Z5375 u48 48) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2198,Z6852,Z2198,Z2198⟩⟩,⟨⟨(R u1 Z176 1),Z3420,Z7574,(R u1 Z176 1)⟩,⟨(R u4 Z980 4),Z4609,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1658 u128 128),(R (R Z5601 u48 48) u112 112),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u78 Z2383 78),Z7010,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u1 Z395 1),Z3599,Z7707,(R u1 Z395 1)⟩,⟨Z1151,(R Z4947 u15 15),Z1151,Z1151⟩,⟨(R u68 Z1862 68),(R (R Z5820 u48 48) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2663 u113 113) u123 123),Z7148,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩⟩,⟨⟨Z599,Z3789,Z599,Z599⟩,⟨(R (R Z1391 u89 89) u123 123),Z5125,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨Z2011,Z6719,Z2011,Z2011⟩,⟨Z2806,Z7275,Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3261 u125 125) u128 128),Z7462,(R u65 Z34 65)⟩,⟨(R u78 Z786 78),(R (R Z4344 u48 48) u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1560,Z5431,Z1560,Z1560⟩,⟨(R Z2264 u48 48),Z6895,(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨Z251,Z3473,Z7612,Z251⟩,⟨(R u68 Z1016 68),(R (R Z4668 u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1735,(R (R Z5656 u48 48) u112 112),Z1735,Z1735⟩,⟨Z2438,Z7056,Z2438,Z2438⟩⟩,⟨⟨(R u78 Z472 78),Z3651,Z7744,(R u78 Z472 78)⟩,⟨Z1207,(R Z4988 u15 15),Z1207,Z1207⟩,⟨(R u117 Z1917 117),(R (R Z5850 u48 48) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2691,Z7191,Z2691,Z2691⟩⟩,⟨⟨Z637,Z3827,Z637,Z637⟩,⟨Z1421,(R Z5208 u87 87),Z1421,Z1421⟩,⟨Z2031,Z6749,Z2031,Z2031⟩,⟨(R u64 Z2868 64),Z7336,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3321,Z7495,(R u68 (R u65 Z117 65) 68)⟩,⟨Z882,Z4414,Z882,Z882⟩,⟨(R Z1600 u87 87),(R (R Z5492 u48 48) u112 112),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R Z2294 u112 112),Z6935,(R Z2294 u112 112),(R Z2294 u112 112)⟩⟩,⟨⟨Z316,Z3528,Z7647,Z316⟩,⟨Z1088,Z4724,Z1088,Z1088⟩,⟨Z1787,Z5707,Z1787,Z1787⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7087,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z526,Z3713,Z7772,Z526⟩,⟨Z1300,(R (R Z5017 u15 15) u120 120),Z1300,Z1300⟩,⟨Z1954,Z6209,Z1954,Z1954⟩,⟨(R u53 Z2726 53),Z7221,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z691 78),Z3874,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1447,(R Z5267 u87 87),Z1447,Z1447⟩,⟨(R (R Z2081 u112 112) u120 120),Z6790,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u122 (R u121 Z2977 121) 122),Z7392,(R u122 (R u121 Z2977 121) 122),(R u122 (R u121 Z2977 121) 122)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3373,Z7529,(R u68 Z160 68)⟩,⟨Z938,(R Z4498 u120 120),Z938,Z938⟩,⟨(R u64 Z1626 64),Z5564,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2330,Z6971,Z2330,Z2330⟩⟩,⟨⟨(R u4 Z352 4),Z3574,Z7675,(R u4 Z352 4)⟩,⟨Z1118,(R (R Z4926 u15 15) u87 87),Z1118,Z1118⟩,⟨(R u4 Z1825 4),(R (R Z5771 u48 48) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2605,Z7124,Z2605,Z2605⟩⟩,⟨⟨(R u4 Z560 4),Z3745,Z7812,(R u4 Z560 4)⟩,⟨Z1346,(R Z5049 u15 15),Z1346,Z1346⟩,⟨Z1977,Z6537,Z1977,Z1977⟩,⟨(R u53 Z2755 53),Z7248,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z734,(R Z4100 u15 15),Z734,Z734⟩,⟨Z1502,(R Z5305 u87 87),Z1502,Z1502⟩,⟨(R u122 Z2174 122),Z6822,(R u122 Z2174 122),(R u122 Z2174 122)⟩,⟨Z3052,Z7421,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3173 64),Z7446,(R u65 Z22 65)⟩,⟨Z754,(R (R (R Z4228 u48 48) u87 87) u112 112),Z754,Z754⟩,⟨(R u78 Z1540 78),(R (R Z5397 u48 48) u112 112),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2215,Z6860,Z2215,Z2215⟩⟩,⟨⟨(R u65 Z202 65),Z3427,Z7586,(R u65 Z202 65)⟩,⟨(R u4 Z987 4),(R (R Z4650 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1680,(R (R Z5618 u48 48) u112 112),Z1680,Z1680⟩,⟨(R u78 Z2393 78),Z7020,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R u65 Z418 65),Z3629,Z7720,(R u65 Z418 65)⟩,⟨Z1182,(R Z4952 u15 15),Z1182,Z1182⟩,⟨(R u53 Z1874 53),(R (R Z5838 u48 48) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2668,Z7160,Z2668,Z2668⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3795,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1395,(R (R Z5165 u48 48) u112 112),Z1395,Z1395⟩,⟨Z2016,Z6731,Z2016,Z2016⟩,⟨(R u53 Z2810 53),Z7283,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u64 Z3268 64),Z7466,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z809 u112 112),Z4362,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1568,Z5442,Z1568,Z1568⟩,⟨(R Z2268 u48 48),Z6904,(R Z2268 u48 48),(R Z2268 u48 48)⟩⟩,⟨⟨(R u78 Z263 78),Z3488,Z7625,(R u78 Z263 78)⟩,⟨(R u53 Z1030 53),(R Z4678 u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1743,(R (R Z5680 u48 48) u112 112),Z1743,Z1743⟩,⟨Z2442,Z7071,Z2442,Z2442⟩⟩,⟨⟨(R u78 Z479 78),Z3677,Z7750,(R u78 Z479 78)⟩,⟨(R (R Z1230 u87 87) u120 120),(R Z4994 u15 15),(R (R Z1230 u87 87) u120 120),(R (R Z1230 u87 87) u120 120)⟩,⟨Z1931,(R Z5859 u120 120),Z1931,Z1931⟩,⟨Z2700,Z7199,Z2700,Z2700⟩⟩,⟨⟨(R u78 Z679 78),Z3835,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1427,(R (R (R Z5228 u48 48) u87 87) u112 112),Z1427,Z1427⟩,⟨Z2040,Z6761,Z2040,Z2040⟩,⟨Z2878,Z7341,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3331,Z7506,(R u4 Z147 4)⟩,⟨Z897,(R (R Z4441 u48 48) u112 112),Z897,Z897⟩,⟨Z1611,(R Z5505 u120 120),Z1611,Z1611⟩,⟨Z2299,Z6941,Z2299,Z2299⟩⟩,⟨⟨(R Z330 u87 87),Z3536,Z7656,(R Z330 u87 87)⟩,⟨Z1100,(R Z4907 u15 15),Z1100,Z1100⟩,⟨Z1791,(R (R Z5732 u48 48) u112 112),Z1791,Z1791⟩,⟨Z2573,Z7107,Z2573,Z2573⟩⟩,⟨⟨Z538,Z3726,Z7787,Z538⟩,⟨(R Z1311 u58 58),(R (R (R Z5029 u15 15) u48 48) u112 112),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z1962,Z6309,Z1962,Z1962⟩,⟨(R u53 Z2732 53),Z7229,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z695 78),Z3878,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1471,(R (R (R Z5278 u48 48) u87 87) u112 112),Z1471,Z1471⟩,⟨(R u57 Z2095 57),Z6797,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u122 (R u121 Z2981 121) 122),Z7401,(R u122 (R u121 Z2981 121) 122),(R u122 (R u121 Z2981 121) 122)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3380,Z7537,(R u68 Z164 68)⟩,⟨Z943,Z4511,Z943,Z943⟩,⟨Z1637,(R (R Z5569 u48 48) u112 112),Z1637,Z1637⟩,⟨(R Z2345 u125 125),Z6977,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u68 Z366 68),Z3581,Z7683,(R u68 Z366 68)⟩,⟨Z1123,(R (R (R (R Z4930 u15 15) u48 48) u87 87) u112 112),Z1123,Z1123⟩,⟨(R u4 Z1833 4),Z5788,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2621,Z7131,Z2621,Z2621⟩⟩,⟨⟨(R u4 Z566 4),Z3754,Z7827,(R u4 Z566 4)⟩,⟨Z1351,(R Z5071 u87 87),Z1351,Z1351⟩,⟨Z1985,Z6553,Z1985,Z1985⟩,⟨(R u53 Z2759 53),Z7252,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z738,(R Z4114 u15 15),Z738,Z738⟩,⟨Z1509,(R Z5312 u87 87),Z1509,Z1509⟩,⟨(R u122 Z2178 122),Z6827,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u64 Z3069 64),Z7427,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41164 ok41164)
