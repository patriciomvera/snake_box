import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s29484 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 28505350228) (lf 3589) (lf 3589)) (node (lf 31451858058) (lf 14595410405448) (lf 31451858058) (lf 31451858058)) (node (lf 30253882057) (lf 14042147085356) (lf 30253882057) (lf 30253882057)) (node (lf 65399539) (lf 17620555857982) (lf 65399539) (lf 65399539))) (node (node (lf 7048439728771716) (lf 26216529960) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 48588453) (lf 7048852026711064) (lf 48588453) (lf 48588453)) (node (lf 59093717) (lf 8739491558756398) (lf 59093717) (lf 59093717)) (node (lf 6885977045520137278) (lf 6485626654315540) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 77335) (lf 33328787520) (lf 77335) (lf 77335)) (node (lf 17062723119) (lf 11566093717534) (lf 17062723119) (lf 17062723119)) (node (lf 51779) (lf 17069842143290) (lf 51779) (lf 51779)) (node (lf 208167) (lf 6909216464862250) (lf 208167) (lf 208167))) (node (node (lf 10280713976038404) (lf 21244172318) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 5912387943877871624) (lf 8739901728136222) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 65918635) (lf 8953900354302028) (lf 65918635) (lf 65918635)) (lf 215387))) (node (node (node (lf 9705989) (lf 13423691717656) (lf 9705989) (lf 9705989)) (node (lf 14911036943) (lf 28491970644) (lf 14911036943) (lf 14911036943)) (node (lf 109141) (lf 27669332012) (lf 109141) (lf 109141)) (node (lf 66973427) (lf 6697143594672136) (lf 66973427) (lf 66973427))) (node (node (lf 23526186635) (lf 33337176108) (lf 23526186635) (lf 23526186635)) (node (lf 5588619561984091174) (lf 8949357889481752) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 63051) (lf 15417615610934) (lf 63051) (lf 63051)) (node (lf 17346916961) (lf 6697147352768548) (lf 17346916961) (lf 17346916961))) (node (node (lf 6564361) (lf 14183643782220) (lf 6564361) (lf 6564361)) (node (lf 25683385502) (lf 15414394378270) (lf 25683385502) (lf 25683385502)) (node (lf 30724709) (lf 15420031537216) (lf 30724709) (lf 30724709)) (node (lf 214327) (lf 6909217270168624) (lf 214327) (lf 214327))) (node (node (lf 31052354215) (lf 15415749165096) (lf 31052354215) (lf 31052354215)) (node (lf 54368971) (lf 14178781255720) (lf 54368971) (lf 54368971)) (node (lf 17074789935) (lf 17488066181240) (lf 17074789935) (lf 17074789935)) (lf 199017))) (node (node (node (lf 39654023) (lf 17068642594840) (lf 39654023) (lf 39654023)) (node (lf 25681548967) (lf 7258858749180952) (lf 25681548967) (lf 25681548967)) (node (lf 61017) (lf 27412961324) (lf 61017) (lf 61017)) (node (lf 6777925769845846072) (lf 11702186289164) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 7259959083474566) (lf 24470388790) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 16257413687) (lf 20433633304) (lf 16257413687) (lf 16257413687)) (node (lf 8811378329097370) (lf 13768355516470) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 222127) (lf 6485629070234662) (lf 222127) (lf 222127))) (node (node (lf 81563) (lf 17482447125582) (lf 81563) (lf 81563)) (node (lf 100933) (lf 7471615056047134) (lf 100933) (lf 100933)) (node (lf 27577895) (lf 17070915889216) (lf 27577895) (lf 27577895)) (node (lf 200005) (lf 9020693807138878) (lf 200005) (lf 200005))) (node (node (lf 14107824679) (lf 23391663150) (lf 14107824679) (lf 14107824679)) (node (lf 16245767640260) (lf 14591099696168) (lf 16245767640260) (lf 16245767640260)) (node (lf 67493609) (lf 15349182394404) (lf 67493609) (lf 67493609)) (lf 217465))) (node (node (node (lf 27015844487) (lf 14182426123294) (lf 27015844487) (lf 27015844487)) (node (lf 8737020457) (lf 8948395816800280) (lf 8737020457) (lf 8737020457)) (node (lf 114327) (lf 8738254608165934) (lf 114327) (lf 114327)) (node (lf 32298555) (lf 13080607613964) (lf 32298555) (lf 32298555))) (node (node (lf 11415071237) (lf 33337176122) (lf 11415071237) (lf 11415071237)) (node (lf 65368729) (lf 8739900922829848) (lf 65368729) (lf 65368729)) (node (lf 65119) (lf 26862452794) (lf 65119) (lf 65119)) (node (lf 220441) (lf 9019865952186406) (lf 220441) (lf 220441))) (node (node (lf 17055257) (lf 34142485628) (lf 17055257) (lf 17055257)) (node (lf 19172871) (lf 14589757521950) (lf 19172871) (lf 19172871)) (node (lf 61197993) (lf 15420038889544) (lf 61197993) (lf 61197993)) (lf 216399)) (node (node (lf 23800924809) (lf 17479212530742) (lf 23800924809) (lf 23800924809)) (node (lf 8389164252630158) (lf 14041354377256) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 17624191836336) (lf 16795916888106) (lf 17624191836336) (lf 17624191836336)) (lf 217471)))) (node (node (node (node (lf 71301) (lf 33323806787) (lf 71301) (lf 71301)) (node (lf 6051088909) (lf 17481628449864) (lf 6051088909) (lf 6051088909)) (node (lf 30253882001) (lf 17065815596076) (lf 30253882001) (lf 30253882001)) (node (lf 65399509) (lf 6696318960945160) (lf 65399509) (lf 65399509))) (node (node (lf 44899979) (lf 15419379335208) (lf 44899979) (lf 44899979)) (node (lf 94885) (lf 8737701899557912) (lf 94885) (lf 94885)) (node (lf 59093705) (lf 8739766436665390) (lf 59093705) (lf 59093705)) (node (lf 9024756340350174) (lf 9020275853130772) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 14429703) (lf 32540224) (lf 14429703) (lf 14429703)) (node (lf 17062196791) (lf 7470652983365662) (lf 17062196791) (lf 17062196791)) (node (lf 120549) (lf 15421642156090) (lf 120549) (lf 120549)) (node (lf 210223) (lf 8317003675764778) (lf 210223) (lf 210223))) (node (node (lf 15690632610948) (lf 21244182558) (lf 15690632610948) (lf 15690632610948)) (node (lf 8177645701663940) (lf 8951420279105566) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16805844525) (lf 15420844195918) (lf 16805844525) (lf 16805844525)) (lf 211297))) (node (node (node (lf 39129733) (lf 26212332568) (lf 39129733) (lf 39129733)) (node (lf 14914706983) (lf 17484849675360) (lf 14914706983) (lf 14914706983)) (node (lf 6128138514200037396) (lf 32538668) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 8953906156129462) (lf 6908799584595976) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 27821153927) (lf 23396646958) (lf 27821153927) (lf 27821153927)) (node (lf 33201943223) (lf 14176633779224) (lf 33201943223) (lf 33201943223)) (node (lf 114397) (lf 13768341880886) (lf 114397) (lf 114397)) (node (lf 67501817) (lf 6697284791723044) (lf 67501817) (lf 67501817))) (node (node (lf 5047131659050690568) (lf 14595960645708) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 17071673) (lf 6415534129699870) (lf 17071673) (lf 17071673)) (node (lf 30722629) (lf 14183613110336) (lf 30722629) (lf 30722629)) (node (lf 215355) (lf 9020691928090672) (lf 215355) (lf 215355))) (node (node (lf 8104935923207842) (lf 24465402924) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 10891859525) (lf 22581106728) (lf 10891859525) (lf 10891859525)) (node (lf 66969319) (lf 28364526604) (lf 66969319) (lf 66969319)) (lf 212331))) (node (node (node (lf 43855495) (lf 17480959458328) (lf 43855495) (lf 43855495)) (node (lf 25681546895) (lf 10878110940184) (lf 25681546895) (lf 25681546895)) (node (lf 36375) (lf 15421642156076) (lf 36375) (lf 36375)) (node (lf 34559341241) (lf 13078728558604) (lf 34559341241) (lf 34559341241))) (node (node (lf 28097979017) (lf 14182432414774) (lf 28097979017) (lf 28097979017)) (node (lf 8739115545) (lf 7472851201331224) (lf 8739115545) (lf 8739115545)) (node (lf 32817757) (lf 8739767510407222) (lf 32817757) (lf 32817757)) (node (lf 206089) (lf 8315216432485414) (lf 206089) (lf 206089))) (node (node (lf 41760395) (lf 17072537792608) (lf 41760395) (lf 41760395)) (node (lf 28642218693) (lf 8949358694788126) (lf 28642218693) (lf 28642218693)) (node (lf 61197991) (lf 30097326144) (lf 61197991) (lf 61197991)) (node (lf 213321) (lf 9023992342046782) (lf 213321) (lf 213321))) (node (node (lf 7661177353) (lf 15416554471470) (lf 7661177353) (lf 7661177353)) (node (lf 14919441991) (lf 14041341788200) (lf 14919441991) (lf 14919441991)) (node (lf 67493553) (lf 14523476500522) (lf 67493553) (lf 67493553)) (lf 201607))) (node (node (node (lf 22720877189) (lf 15419376713758) (lf 22720877189) (lf 22720877189)) (node (lf 46489233) (lf 20417894424) (lf 46489233) (lf 46489233)) (node (lf 8670640303869078) (lf 17065815602222) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 17346914925) (lf 16243326221324) (lf 17346914925) (lf 17346914925))) (node (node (lf 40184467) (lf 26886312000) (lf 40184467) (lf 40184467)) (node (lf 11056284949046314) (lf 8740313239693336) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 130783) (lf 30089969722) (lf 130783) (lf 130783)) (node (lf 218399) (lf 9021515219640358) (lf 218399) (lf 218399))) (node (node (lf 38671498264) (lf 12527383637016) (lf 38671498264) (lf 38671498264)) (node (lf 54365831) (lf 17475986554910) (lf 54365831) (lf 54365831)) (node (lf 33481411273) (lf 17481623730248) (lf 33481411273) (lf 33481411273)) (lf 212309)) (node (node (lf 8175442375036068) (lf 30102569018) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 13040393805) (lf 14178793331752) (lf 13040393805) (lf 13040393805)) (node (lf 8813030826419378) (lf 15349185540144) (lf 8813030826419378) (lf 8813030826419378)) (lf 26212376600)))) (node (node (node (node (lf 83591) (lf 34142494846) (lf 83591) (lf 83591)) (node (lf 14642600485) (lf 27418228812) (lf 14642600485) (lf 14642600485)) (node (lf 54891153) (lf 15417615608876) (lf 54891153) (lf 54891153)) (node (lf 33354359) (lf 9018624975064072) (lf 33354359) (lf 33354359))) (node (node (lf 13904191757451) (lf 42762284) (lf 13904191757451) (lf 13904191757451)) (node (lf 125605) (lf 12527362665496) (lf 125605) (lf 125605)) (node (lf 56988313) (lf 8741140826210350) (lf 56988313) (lf 56988313)) (node (lf 8989227831901374) (lf 8174203796737060) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 48050839) (lf 14045667956808) (lf 48050839) (lf 48050839)) (node (lf 8470158879) (lf 8948396622106654) (lf 8470158879) (lf 8470158879)) (node (lf 124647) (lf 30097326138) (lf 124647) (lf 124647)) (node (lf 219439) (lf 6697286402335792) (lf 219439) (lf 219439))) (node (node (lf 13838868007) (lf 15414406987806) (lf 13838868007) (lf 13838868007)) (node (lf 8177645701663880) (lf 17063669198878) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62248653) (lf 15421649502292) (lf 62248653) (lf 62248653)) (lf 218465))) (node (node (node (lf 51726981) (lf 14044985595928) (lf 51726981) (lf 51726981)) (node (lf 5444222897855681550) (lf 5921852599843864) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 32939281045) (lf 14595394670636) (lf 32939281045) (lf 32939281045)) (node (lf 17345866297) (lf 9019861925654536) (lf 17345866297) (lf 17345866297))) (node (node (lf 23529856651) (lf 14594747181102) (lf 23529856651) (lf 23529856651)) (node (lf 8668436978558118) (lf 20433630232) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 113307) (lf 15417615614006) (lf 113307) (lf 113307)) (node (lf 34560667872) (lf 8316178236731428) (lf 34560667872) (lf 34560667872))) (node (node (lf 14868143221908) (lf 27423209548) (lf 14868143221908) (lf 14868143221908)) (node (lf 33849905) (lf 7471065300229150) (lf 33849905) (lf 33849905)) (node (lf 61196997) (lf 27412961344) (lf 61196997) (lf 61196997)) (node (lf 209815) (lf 8316593237949496) (lf 209815) (lf 209815))) (node (node (lf 86569) (lf 27418204204) (lf 86569) (lf 86569)) (node (lf 14651005453) (lf 8737704047041576) (lf 14651005453) (lf 14651005453)) (node (lf 66969263) (lf 31733897228) (lf 66969263) (lf 66969263)) (lf 218023))) (node (node (node (lf 9808654857) (lf 26213898270) (lf 9808654857) (lf 9808654857)) (node (lf 8386960926004390) (lf 6415121007530008) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 114393) (lf 30097326124) (lf 114393) (lf 114393)) (node (lf 9024343486083256) (lf 12667215434764) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 14317311564936) (lf 42762298) (lf 14317311564936) (lf 14317311564936)) (node (lf 48590505) (lf 8950594840072216) (lf 48590505) (lf 48590505)) (node (lf 59095765) (lf 8739904949361718) (lf 59095765) (lf 59095765)) (node (lf 198933) (lf 7330466323521574) (lf 198933) (lf 198933))) (node (node (lf 81439) (lf 30097326147) (lf 81439) (lf 81439)) (node (lf 8036632798268098) (lf 14589757518878) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 8671741968485542) (lf 34124396608) (lf 8671741968485542) (lf 8671741968485542)) (lf 203083)) (node (node (lf 14107824649) (lf 24465404982) (lf 14107824649) (lf 14107824649)) (node (lf 6020121941324106766) (lf 17065010298920) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 67492561) (lf 15349183967274) (lf 67492561) (lf 67492561)) (lf 215421))) (node (node (node (lf 27017945737) (lf 26213939230) (lf 27017945737) (lf 27017945737)) (node (lf 7933290003) (lf 14588952205336) (lf 7933290003) (lf 7933290003)) (node (lf 31765077) (lf 14042147094574) (lf 31765077) (lf 31765077)) (node (lf 13378874296031324) (lf 6203875992292366) (lf 13378874296031324) (lf 13378874296031324))) (node (node (lf 78485) (lf 27691621440) (lf 78485) (lf 78485)) (node (lf 8740697655) (lf 15413596438552) (lf 8740697655) (lf 8740697655)) (node (lf 6345578553394901072) (lf 14183076237370) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 198949) (lf 8315629286219818) (lf 198949) (lf 198949))) (node (node (lf 22051) (lf 14039212136472) (lf 22051) (lf 22051)) (node (lf 14114132551) (lf 8739489411272734) (lf 14114132551) (lf 14114132551)) (node (lf 61182633) (lf 7895895282591820) (lf 61182633) (lf 61182633)) (lf 221525)) (node (node (lf 8175442375035016) (lf 26881331264) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 54894285) (lf 15415743922216) (lf 54894285) (lf 54894285)) (node (lf 16807945813) (lf 17622162800688) (lf 16807945813) (lf 16807945813)) (lf 26220240950)))) (node (node (node (node (lf 6836920372497540) (lf 13422886408216) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 89647) (lf 17070116892750) (lf 89647) (lf 89647)) (node (lf 109267) (lf 30089966636) (lf 109267) (lf 109267)) (node (lf 31247927) (lf 8174474916549640) (lf 31247927) (lf 31247927))) (node (node (lf 10611334663) (lf 30107549740) (lf 10611334663) (lf 10611334663)) (node (lf 7664854567) (lf 7471614250740760) (lf 7664854567) (lf 7664854567)) (node (lf 47699) (lf 17478134069294) (lf 47699) (lf 47699)) (node (lf 17347443265) (lf 6696735035905060) (lf 17347443265) (lf 17347443265))) (node (node (lf 48053911) (lf 15420057501768) (lf 48053911) (lf 48053911)) (node (lf 25683648159) (lf 21223200798) (lf 25683648159) (lf 25683648159)) (node (lf 120483) (lf 34124396602) (lf 120483) (lf 120483)) (node (lf 207155) (lf 8175442357940272) (lf 207155) (lf 207155))) (node (node (lf 5299825683971458054) (lf 22586349608) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 28088907) (lf 22563805224) (lf 28088907) (lf 28088907)) (node (lf 17074804271) (lf 17483234342996) (lf 17074804271) (lf 17074804271)) (lf 200035))) (node (node (node (lf 10231303) (lf 14594741413912) (lf 10231303) (lf 10231303)) (node (lf 25682075303) (lf 10878093638680) (lf 25682075303) (lf 25682075303)) (node (lf 8599858840176788) (lf 17481623703596) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 6777925770117435448) (lf 8176261622958088) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 27829026447) (lf 23396677678) (lf 27829026447) (lf 27829026447)) (node (lf 8668436843023510) (lf 14176633782296) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 108187) (lf 7191380249055286) (lf 108187) (lf 108187)) (node (lf 203659) (lf 8386959298296868) (lf 203659) (lf 203659))) (node (node (lf 79387) (lf 14596229081166) (lf 79387) (lf 79387)) (node (lf 38467) (lf 12528166399006) (lf 38467) (lf 38467)) (node (lf 64342725) (lf 17070110579776) (lf 64342725) (lf 64342725)) (node (lf 217409) (lf 9020693001832504) (lf 217409) (lf 217409))) (node (node (lf 14103629349) (lf 33323806764) (lf 14103629349) (lf 14103629349)) (node (lf 5984022775292528652) (lf 8738253802859560) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62773993) (lf 14522669618212) (lf 62773993) (lf 62773993)) (lf 211321))) (node (node (node (lf 9293627408781830) (lf 21918941214) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 90673) (lf 7470652178059288) (lf 90673) (lf 90673)) (node (lf 108231) (lf 34124396588) (lf 108231) (lf 108231)) (node (lf 128635) (lf 12668020744204) (lf 128635) (lf 128635))) (node (node (lf 13383187) (lf 27700010042) (lf 13383187) (lf 13383187)) (node (lf 33468804777) (lf 8739763483875352) (lf 33468804777) (lf 33468804777)) (node (lf 113365) (lf 8741141899952182) (lf 113365) (lf 113365)) (node (lf 213273) (lf 6697697377021990) (lf 213273) (lf 213273))) (node (node (lf 15281266963606) (lf 33328789624) (lf 15281266963606) (lf 15281266963606)) (node (lf 8036632797480068) (lf 17475986551838) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 12674634408839208) (lf 7473269960645704) (lf 12674634408839208) (lf 12674634408839208)) (lf 218445)) (node (node (lf 31317118629) (lf 14592994486326) (lf 31317118629) (lf 31317118629)) (node (lf 28105870991) (lf 8739490753450024) (lf 28105870991) (lf 28105870991)) (node (lf 67490481) (lf 15971283161130) (lf 67490481) (lf 67490481)) (lf 210303))) (node (node (node (lf 7047339141565572) (lf 26216519720) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 48064147) (lf 17475181238296) (lf 48064147) (lf 48064147)) (node (lf 25473561) (lf 17065815605294) (lf 25473561) (lf 25473561)) (node (lf 6886012574028586078) (lf 6908800389902350) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 55915157) (lf 30089969699) (lf 55915157) (lf 55915157)) (node (lf 8740695599) (lf 17475181279256) (lf 8740695599) (lf 8740695599)) (node (lf 17622443342040) (lf 26876088378) (lf 17622443342040) (lf 17622443342040)) (node (lf 207141) (lf 6908804147998762) (lf 207141) (lf 207141))) (node (node (lf 87715) (lf 17062869135384) (lf 87715) (lf 87715)) (node (lf 5912387943877872708) (lf 7895339352758302) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 28628555) (lf 8741144852742220) (lf 28628555) (lf 28628555)) (lf 217431)) (node (node (lf 7931188747) (lf 30102569024) (lf 7931188747) (lf 7931188747)) (node (lf 28105872017) (lf 17477328762920) (lf 28105872017) (lf 28105872017)) (node (lf 16807938645) (lf 17620554285112) (lf 16807938645) (lf 16807938645)) (lf 26894737480))))) (node (node (node (node (node (lf 9735) (lf 30107574368) (lf 9735) (lf 9735)) (node (lf 6588487205) (lf 15420044132424) (lf 6588487205) (lf 6588487205)) (node (lf 54893257) (lf 14179586563116) (lf 54893257) (lf 54893257)) (node (lf 64349909) (lf 17622166470718) (lf 64349909) (lf 64349909))) (node (node (lf 71179) (lf 15415736553507) (lf 71179) (lf 71179)) (node (lf 91813) (lf 7189589516114968) (lf 91813) (lf 91813)) (node (lf 56994505) (lf 13767281774638) (lf 56994505) (lf 56994505)) (node (lf 34560931575) (lf 6696732888421396) (lf 34560931575) (lf 34560931575))) (node (node (lf 8139287) (lf 33337176128) (lf 8139287) (lf 8139287)) (node (lf 17062723103) (lf 11566095290398) (lf 17062723103) (lf 17062723103)) (node (lf 58983) (lf 17482160576570) (lf 58983) (lf 58983)) (node (lf 214313) (lf 7331428933073962) (lf 214313) (lf 214313))) (node (node (lf 10280714512909316) (lf 11978433125406) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 27030030985) (lf 14177451154462) (lf 27030030985) (lf 27030030985)) (node (lf 61707947) (lf 17482160601164) (lf 61707947) (lf 61707947)) (lf 218459))) (node (node (node (lf 9710085) (lf 12528862129176) (lf 9710085) (lf 9710085)) (node (lf 6319525391) (lf 17483239062612) (lf 6319525391) (lf 6319525391)) (node (lf 15726848581) (lf 28476211244) (lf 15726848581) (lf 15726848581)) (node (lf 64874167) (lf 8315624722817032) (lf 64874167) (lf 64874167))) (node (node (lf 27821153931) (lf 42793004) (lf 27821153931) (lf 27821153931)) (node (lf 5588619561984091158) (lf 20417901592) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 38427) (lf 17066889344054) (lf 38427) (lf 38427)) (node (lf 17346916929) (lf 8174890991509540) (lf 17346916929) (lf 17346916929))) (node (node (lf 14955029) (lf 14595931543587) (lf 14955029) (lf 14955029)) (node (lf 34141465774) (lf 17063668111390) (lf 34141465774) (lf 34141465774)) (node (lf 27576869) (lf 17069305270336) (lf 27576869) (lf 27576869)) (node (lf 219447) (lf 8316592164207664) (lf 219447) (lf 219447))) (node (node (lf 31048683143) (lf 17065016619048) (lf 31048683143) (lf 31048683143)) (node (lf 53843595) (lf 14591099689000) (lf 53843595) (lf 53843595)) (node (lf 12885122300288046) (lf 28364553770) (lf 12885122300288046) (lf 12885122300288046)) (lf 201065))) (node (node (node (lf 43848327) (lf 21917399064) (lf 43848327) (lf 43848327)) (node (lf 23533014671) (lf 7469964983286808) (lf 23533014671) (lf 23533014671)) (node (lf 45591) (lf 15420836846636) (lf 45591) (lf 45591)) (node (lf 34559355609) (lf 11704333781004) (lf 34559355609) (lf 34559355609))) (node (node (lf 23794622089) (lf 26220199990) (lf 23794622089) (lf 23794622089)) (node (lf 7664849433) (lf 17475181248536) (lf 7664849433) (lf 7664849433)) (node (lf 113245) (lf 7262023871666230) (lf 113245) (lf 113245)) (node (lf 210183) (lf 6696735304340518) (lf 210183) (lf 210183))) (node (node (lf 79507) (lf 15421659725908) (lf 79507) (lf 79507)) (node (lf 11428729413) (lf 7893827524258846) (lf 11428729413) (lf 11428729413)) (node (lf 29150759) (lf 28486707264) (lf 29150759) (lf 29150759)) (node (lf 206149) (lf 9021518440865854) (lf 206149) (lf 206149))) (node (node (lf 7663276581) (lf 23391666222) (lf 7663276581) (lf 7663276581)) (node (lf 16247379040970) (lf 15415736562728) (lf 16247379040970) (lf 16247379040970)) (node (lf 62771921) (lf 16247770109988) (lf 62771921) (lf 62771921)) (lf 219513))) (node (node (node (lf 22722974343) (lf 14590448019486) (lf 22722974343) (lf 22722974343)) (node (lf 20899323729960) (lf 11977602127896) (lf 20899323729960) (lf 20899323729960)) (node (lf 126663) (lf 23370691630) (lf 126663) (lf 126663)) (node (lf 66975475) (lf 13081412923404) (lf 66975475) (lf 66975475))) (node (node (lf 18969802318852) (lf 51181626) (lf 18969802318852) (lf 18969802318852)) (node (lf 33468797593) (lf 14176645848088) (lf 33468797593) (lf 33468797593)) (node (lf 48671) (lf 27400372282) (lf 48671) (lf 48671)) (node (lf 210207) (lf 6909215927991334) (lf 210207) (lf 210207))) (node (node (lf 25443865) (lf 10878116183064) (lf 25443865) (lf 25443865)) (node (lf 5876288089845695494) (lf 15414394388510) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 33481412297) (lf 8952250549977160) (lf 33481412297) (lf 33481412297)) (lf 218447)) (node (node (lf 31319216805) (lf 37781562) (lf 31319216805) (lf 31319216805)) (node (lf 8389164117101710) (lf 8950871865464872) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17624190787760) (lf 17620550615082) (lf 17624190787760) (lf 17624190787760)) (lf 219519)))) (node (node (node (node (lf 83589) (lf 33337188472) (lf 83589) (lf 83589)) (node (lf 14641550885) (lf 14595947276364) (lf 14641550885) (lf 14641550885)) (node (lf 54893201) (lf 23386414124) (lf 54893201) (lf 54893201)) (node (lf 64342741) (lf 9018487536109576) (lf 64342741) (lf 64342741))) (node (node (lf 53288587) (lf 17065021599784) (lf 53288587) (lf 53288587)) (node (lf 94869) (lf 11977622576152) (lf 94869) (lf 94869)) (node (lf 65389273) (lf 14042159683630) (lf 65389273) (lf 65389273)) (node (lf 9024756340341950) (lf 7331838297147412) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 40185491) (lf 51181632) (lf 40185491) (lf 40185491)) (node (lf 8471207455) (lf 7892865451577374) (lf 8471207455) (lf 8471207455)) (node (lf 117443) (lf 17070915889210) (lf 117443) (lf 117443)) (node (lf 213295) (lf 9020691122784298) (lf 213295) (lf 213295))) (node (node (lf 85543) (lf 13765139533854) (lf 85543) (lf 85543)) (node (lf 7614145052117128) (lf 8741138678726686) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 14657821229) (lf 8952251355283534) (lf 14657821229) (lf 14657821229)) (lf 213345))) (node (node (node (lf 43324037) (lf 21917368344) (lf 43324037) (lf 43324037)) (node (lf 14910508559) (lf 33323808888) (lf 14910508559) (lf 14910508559)) (node (lf 6128983214411523092) (lf 34124365868) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 127609) (lf 7331012052807688) (lf 127609) (lf 127609))) (node (node (lf 23529857679) (lf 26218102830) (lf 23529857679) (lf 23529857679)) (node (lf 25683650215) (lf 14588952212504) (lf 25683650215) (lf 25683650215)) (node (lf 113363) (lf 14043220836406) (lf 113363) (lf 113363)) (node (lf 34560930529) (lf 6697697108586532) (lf 34560930529) (lf 34560930529))) (node (node (lf 20574972553) (lf 15420585984076) (lf 20574972553) (lf 20574972553)) (node (lf 33849919) (lf 11978410581022) (lf 33849919) (lf 33849919)) (node (lf 30722597) (lf 14595931543616) (lf 30722597) (lf 30722597)) (node (lf 217403) (lf 9023440707180592) (lf 217403) (lf 217403))) (node (node (lf 8104385361822854) (lf 37778476) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 14649955909) (lf 17477328721960) (lf 14649955909) (lf 14649955909)) (node (lf 62770895) (lf 29975139340) (lf 62770895) (lf 62770895)) (lf 199021))) (node (node (node (lf 52252295) (lf 11566791020574) (lf 52252295) (lf 52252295)) (node (lf 32128196263) (lf 8947708622027800) (lf 32128196263) (lf 32128196263)) (node (lf 60951) (lf 28486707244) (lf 60951) (lf 60951)) (node (lf 33481405113) (lf 16239836547084) (lf 33481405113) (lf 33481405113))) (node (node (lf 23660403848) (lf 15417633194038) (lf 23660403848) (lf 23660403848)) (node (lf 16257413673) (lf 7895063669542936) (lf 16257413673) (lf 16257413673)) (node (lf 24422989) (lf 14043233425462) (lf 24422989) (lf 24422989)) (node (lf 199949) (lf 9018903879504934) (lf 199949) (lf 199949))) (node (node (lf 79509) (lf 17072546181216) (lf 79509) (lf 79509)) (node (lf 28641168005) (lf 21223207966) (lf 28641168005) (lf 28641168005)) (node (lf 62770855) (lf 17484844941376) (lf 62770855) (lf 62770855)) (node (lf 214345) (lf 8599306777960516) (lf 214345) (lf 214345))) (node (node (lf 14107824677) (lf 17065821925422) (lf 14107824677) (lf 14107824677)) (node (lf 14919441935) (lf 14178781265960) (lf 14919441935) (lf 14919441935)) (node (lf 62759601) (lf 15348110221354) (lf 62759601) (lf 62759601)) (lf 211325))) (node (node (node (lf 27015844485) (lf 17064349200414) (lf 27015844485) (lf 27015844485)) (node (lf 46486161) (lf 13764315338776) (lf 46486161) (lf 46486161)) (node (lf 111193) (lf 23386420270) (lf 111193) (lf 111193)) (node (lf 6849983639570143324) (lf 16380765699084) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 76435) (lf 26894700608) (lf 76435) (lf 76435)) (node (lf 11056284949046298) (lf 14588962711576) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 114335) (lf 33317486650) (lf 114335) (lf 114335)) (node (lf 198945) (lf 6486041923969066) (lf 198945) (lf 198945))) (node (node (lf 38679904286) (lf 20438873112) (lf 38679904286) (lf 38679904286)) (node (lf 102985) (lf 7261745772531742) (lf 102985) (lf 102985)) (node (lf 33481411241) (lf 7473270497516620) (lf 33481411241) (lf 33481411241)) (lf 214357)) (node (node (lf 8174891678910600) (lf 33323806778) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 13040393801) (lf 7895890450753576) (lf 13040393801) (lf 13040393801)) (node (lf 125557) (lf 15349990849584) (lf 125557) (lf 125557)) (lf 26213949470)))) (node (node (node (node (lf 99975) (lf 11222520970264) (lf 99975) (lf 99975)) (node (lf 14642600461) (lf 17482165320780) (lf 14642600461) (lf 14642600461)) (node (lf 59089553) (lf 17066889341996) (lf 59089553) (lf 59089553)) (node (lf 31780407) (lf 6204150064894984) (lf 31780407) (lf 31780407))) (node (node (lf 18422728758276) (lf 17596460) (lf 18422728758276) (lf 18422728758276)) (node (lf 125589) (lf 7049401782529048) (lf 125589) (lf 125589)) (node (lf 65385113) (lf 15416549228590) (lf 65385113) (lf 65385113)) (node (lf 131713) (lf 9018628733160484) (lf 131713) (lf 131713))) (node (node (lf 41758355) (lf 14183106911304) (lf 41758355) (lf 41758355)) (node (lf 17062194735) (lf 11978407434270) (lf 17062194735) (lf 17062194735)) (node (lf 118467) (lf 17484844941370) (lf 118467) (lf 118467)) (node (lf 220463) (lf 6697698719199280) (lf 220463) (lf 220463))) (node (node (lf 5298136284355380230) (lf 17063674441758) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8177645701662856) (lf 8953894180286494) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62245581) (lf 8952252160589908) (lf 62245581) (lf 62245581)) (lf 220075))) (node (node (node (lf 13491068014725) (lf 14176633783832) (lf 13491068014725) (lf 13491068014725)) (node (lf 5444222897855679502) (lf 10878089968664) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 8600134121530564) (lf 15420031537196) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 16271069753) (lf 7331424369671176) (lf 16271069753) (lf 16271069753))) (node (node (lf 27824823947) (lf 15416559452206) (lf 27824823947) (lf 27824823947)) (node (lf 8668436978558102) (lf 17475181245464) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 114331) (lf 17066889347126) (lf 114331) (lf 114331)) (node (lf 197891) (lf 9019865683750948) (lf 197891) (lf 197891))) (node (node (lf 7612489329617032) (lf 27431598156) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 11267803901882416) (lf 7893277768440862) (lf 11267803901882416) (lf 11267803901882416)) (node (lf 61196965) (lf 17482160576576) (lf 61196965) (lf 61196965)) (node (lf 211265) (lf 8386961982651448) (lf 211265) (lf 211265))) (node (node (lf 6587436581) (lf 27686640684) (lf 6587436581) (lf 6587436581)) (node (lf 12502469133) (lf 11979770059816) (lf 12502469133) (lf 12502469133)) (node (lf 62758575) (lf 34418262028) (lf 62758575) (lf 62758575)) (lf 199029))) (node (node (node (lf 9291426234108932) (lf 13423693290526) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 8385998717799566) (lf 11565289984024) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 111303) (lf 17484844941356) (lf 111303) (lf 111303)) (node (lf 8777846451450040) (lf 13079533868044) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 27963499144) (lf 51150906) (lf 27963499144) (lf 27963499144)) (node (lf 48590489) (lf 7262019845134360) (lf 48590489) (lf 48590489)) (node (lf 59095757) (lf 14180672379958) (lf 59095757) (lf 59095757)) (node (lf 202005) (lf 8174891259944998) (lf 202005) (lf 202005))) (node (node (lf 5155429569463331854) (lf 30115952736) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 7473132551373956) (lf 15414394385438) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 119401) (lf 7473132521691208) (lf 119401) (lf 119401)) (lf 211277)) (node (node (lf 5334235587691431944) (lf 24465408054) (lf 5334235587691431944) (lf 5334235587691431944)) (node (lf 6020685853485732878) (lf 22581116968) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 67492529) (lf 14525355555882) (lf 67492529) (lf 67492529)) (lf 217469))) (node (node (node (lf 27022140041) (lf 17476666063902) (lf 27022140041) (lf 27022140041)) (node (lf 15450533427) (lf 15413589071896) (lf 15450533427) (lf 15450533427)) (node (lf 23374361) (lf 14179586572334) (lf 23374361) (lf 23374361)) (node (lf 13378667733375068) (lf 6204150870201358) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 55915157) (lf 27700010048) (lf 55915157) (lf 55915157)) (node (lf 8740697647) (lf 8952244107526168) (lf 8740697647) (lf 8740697647)) (node (lf 34553049809) (lf 14595394670650) (lf 34553049809) (lf 34553049809)) (node (lf 199973) (lf 8385998030921770) (lf 199973) (lf 199973))) (node (node (lf 26147) (lf 14176651090968) (lf 26147) (lf 26147)) (node (lf 14112034313) (lf 13765134290974) (lf 14112034313) (lf 14112034313)) (node (lf 33481396905) (lf 8740320219015244) (lf 33481396905) (lf 33481396905)) (lf 210263)) (node (node (lf 87595) (lf 27418204224) (lf 87595) (lf 87595)) (node (lf 28105874065) (lf 8952246255009832) (lf 28105874065) (lf 28105874065)) (node (lf 16808995429) (lf 13081418431544) (lf 16808995429) (lf 16808995429)) (lf 51191866)))) (node (node (node (node (lf 3412485) (lf 21917358104) (lf 3412485) (lf 3412485)) (node (lf 8468586023) (lf 27686664270) (lf 8468586023) (lf 8468586023)) (node (lf 108227) (lf 32535596) (lf 108227) (lf 108227)) (node (lf 66974455) (lf 8385581150655496) (lf 66974455) (lf 66974455))) (node (node (lf 10615537167) (lf 30089971244) (lf 10615537167) (lf 10615537167)) (node (lf 8470687271) (lf 7893826718952472) (lf 8470687271) (lf 8470687271)) (node (lf 47691) (lf 24444433462) (lf 47691) (lf 47691)) (node (lf 17347441249) (lf 8315216164049956) (lf 17347441249) (lf 17347441249))) (node (node (lf 48049799) (lf 17069324955720) (lf 48049799) (lf 48049799)) (node (lf 34275684015) (lf 13765120645150) (lf 34275684015) (lf 34275684015)) (node (lf 124611) (lf 14045636759616) (lf 124611) (lf 124611)) (node (lf 208179) (lf 8316179847344176) (lf 208179) (lf 208179))) (node (node (lf 24607806119) (lf 12529531120680) (lf 24607806119) (lf 24607806119)) (node (lf 20223499) (lf 22565378088) (lf 20223499) (lf 20223499)) (node (lf 14926257711) (lf 17072527568992) (lf 14926257711) (lf 14926257711)) (lf 202083))) (node (node (node (lf 18632199) (lf 15415080173592) (lf 18632199) (lf 18632199)) (node (lf 23802498703) (lf 10878095211544) (lf 23802498703) (lf 23802498703)) (node (lf 8600133718083732) (lf 14183613110316) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 6777925770117427256) (lf 9020686559381512) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 6132957785691270) (lf 26218133550) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 94777) (lf 14588952215576) (lf 94777) (lf 94777)) (node (lf 128715) (lf 7261748993757238) (lf 128715) (lf 128715)) (node (lf 206083) (lf 9020278000614436) (lf 206083) (lf 206083))) (node (node (lf 15482395) (lf 15420862808142) (lf 15482395) (lf 15482395)) (node (lf 101059) (lf 12528167971870) (lf 101059) (lf 101059)) (node (lf 64342693) (lf 27681397824) (lf 64342693) (lf 64342693)) (node (lf 219457) (lf 7331843934292030) (lf 219457) (lf 219457))) (node (node (lf 7663276583) (lf 37812268) (lf 7663276583) (lf 7663276583)) (node (lf 31864494789) (lf 12529525877800) (lf 31864494789) (lf 31864494789)) (node (lf 67493613) (lf 15347303339044) (lf 67493613) (lf 67493613)) (lf 213369))) (node (node (node (lf 9293627408781828) (lf 26213908510) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 6589012521) (lf 7892864646271000) (lf 6589012521) (lf 6589012521)) (node (lf 126675) (lf 12530313882670) (lf 126675) (lf 126675)) (node (lf 33356411) (lf 13080339177484) (lf 33356411) (lf 33356411))) (node (node (lf 7400970914441363) (lf 28505319482) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 33468804761) (lf 14039206893592) (lf 33468804761) (lf 33468804761)) (node (lf 113357) (lf 15417622970422) (lf 113357) (lf 113357)) (node (lf 214297) (lf 6908803611127846) (lf 214297) (lf 214297))) (node (node (lf 15281266963598) (lf 33337178232) (lf 15281266963598) (lf 15281266963598)) (node (lf 101959) (lf 13765120655390) (lf 101959) (lf 101959)) (node (lf 12673603213496360) (lf 7895482428857416) (lf 12673603213496360) (lf 12673603213496360)) (lf 210255)) (node (node (lf 23800925833) (lf 15417628213302) (lf 23800925833) (lf 23800925833)) (node (lf 8389164252632262) (lf 7473128226723880) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 67478193) (lf 16246161070122) (lf 67478193) (lf 67478193)) (lf 211867))) (node (node (node (lf 7048438653193348) (lf 22565376035) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 63794867) (lf 6415533324393496) (lf 63794867) (lf 63794867)) (node (lf 31765065) (lf 23386423342) (lf 31765065) (lf 31765065)) (node (lf 6886012574028577854) (lf 8386956345506830) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 76421) (lf 30107549760) (lf 76421) (lf 76421)) (node (lf 8740695583) (lf 11566090047518) (lf 8740695583) (lf 8740695583)) (node (lf 17622443342032) (lf 17481623703610) (lf 17622443342032) (lf 17622443342032)) (node (lf 208165) (lf 8175441552633898) (lf 208165) (lf 208165))) (node (node (lf 91811) (lf 20438906904) (lf 91811) (lf 91811)) (node (lf 5911824443228325896) (lf 8739764289181726) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 6525512327493358634) (lf 15420575760460) (lf 6525512327493358634) (lf 6525512327493358634)) (lf 218455)) (node (node (lf 23398794378) (lf 33323806784) (lf 23398794378) (lf 23398794378)) (node (lf 59089615) (lf 23369112620) (lf 59089615) (lf 59089615)) (node (lf 13097123769017444) (lf 17622164897848) (lf 13097123769017444) (lf 13097123769017444)) (lf 27431608396))))) (node (node (node (node (node (lf 4650039322884967428) (lf 30115962976) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 6588487181) (lf 17069311586376) (lf 6588487181) (lf 6588487181)) (node (lf 28105347729) (lf 14591904996396) (lf 28105347729) (lf 28105347729)) (node (lf 33484557013) (lf 5991532002289672) (lf 33484557013) (lf 33484557013))) (node (node (lf 3938827) (lf 15415754145832) (lf 3938827) (lf 3938827)) (node (lf 91797) (lf 7471064494922776) (lf 91797) (lf 91797)) (node (lf 65385173) (lf 7473129032030254) (lf 65385173) (lf 65385173)) (node (lf 34560925375) (lf 9018901463585812) (lf 34560925375) (lf 34560925375))) (node (node (lf 14430743) (lf 32538659) (lf 14430743) (lf 14430743)) (node (lf 8471211567) (lf 7048440515153950) (lf 8471211567) (lf 8471211567)) (node (lf 6381115388755739682) (lf 15420836846650) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 216361) (lf 8316591358901290) (lf 216361) (lf 216361))) (node (node (lf 44386949) (lf 12528188943390) (lf 44386949) (lf 44386949)) (node (lf 28104297097) (lf 7895889108576286) (lf 28104297097) (lf 28104297097)) (node (lf 8812479994762410) (lf 7895895551027278) (lf 8812479994762410) (lf 8812479994762410)) (lf 221531))) (node (node (node (lf 18098693) (lf 13424765463576) (lf 18098693) (lf 18098693)) (node (lf 14910510607) (lf 17072532811872) (lf 14910510607) (lf 14910510607)) (node (lf 15725791765) (lf 30089969708) (lf 15725791765) (lf 15725791765)) (node (lf 66973415) (lf 8597099701624840) (lf 66973415) (lf 66973415))) (node (node (lf 21378702983) (lf 51181612) (lf 21378702983) (lf 21378702983)) (node (lf 5588619561984085014) (lf 13764315345944) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 63003) (lf 24460162102) (lf 63003) (lf 63003)) (node (lf 17346904641) (lf 8315628480913444) (lf 17346904641) (lf 17346904641))) (node (node (lf 7656974857) (lf 14595952257100) (lf 7656974857) (lf 7656974857)) (node (lf 34141465758) (lf 21238929438) (lf 34141465758) (lf 34141465758)) (node (lf 30726757) (lf 26876088384) (lf 30726757) (lf 30726757)) (node (lf 210235) (lf 9020279611227184) (lf 210235) (lf 210235))) (node (node (lf 31052353159) (lf 22586390568) (lf 31052353159) (lf 31052353159)) (node (lf 54367883) (lf 15415736555560) (lf 54367883) (lf 54367883)) (node (lf 66969323) (lf 14522662278152) (lf 66969323) (lf 66969323)) (lf 207209))) (node (node (node (lf 43851399) (lf 26212366360) (lf 43851399) (lf 43851399)) (node (lf 25681548943) (lf 7892177451498520) (lf 25681548943) (lf 25681548943)) (node (lf 61011) (lf 17070110579756) (lf 61011) (lf 61011)) (node (lf 33484559065) (lf 12116652214284) (lf 33484559065) (lf 33484559065))) (node (node (lf 28089589385) (lf 13770115551286) (lf 28089589385) (lf 28089589385)) (node (lf 16255315497) (lf 7191376222523416) (lf 16255315497) (lf 16255315497)) (node (lf 25475669) (lf 7473130105772086) (lf 25475669) (lf 25475669)) (node (lf 198921) (lf 6907841538446374) (lf 198921) (lf 198921))) (node (node (lf 79499) (lf 15421668114516) (lf 79499) (lf 79499)) (node (lf 5840189336398889988) (lf 8738252460682270) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 31247911) (lf 17483234322496) (lf 31247911) (lf 31247911)) (node (lf 206151) (lf 8390123883911230) (lf 206151) (lf 206151))) (node (node (lf 6587435529) (lf 14042164926510) (lf 6587435529) (lf 6587435529)) (node (lf 16247378252996) (lf 22581113896) (lf 16247378252996) (lf 16247378252996)) (node (lf 62771889) (lf 17622159654948) (lf 62771889) (lf 62771889)) (lf 221561))) (node (node (node (lf 27017941639) (lf 14594742986782) (lf 27017941639) (lf 27017941639)) (node (lf 23802499729) (lf 12527360038936) (lf 23802499729) (lf 23802499729)) (node (lf 102039) (lf 14591905002542) (lf 102039) (lf 102039)) (node (lf 66975467) (lf 13493731356684) (lf 66975467) (lf 66975467))) (node (node (lf 18977856170500) (lf 34134096954) (lf 18977856170500) (lf 18977856170500)) (node (lf 17067308306584) (lf 8951007156935704) (lf 17067308306584) (lf 17067308306584)) (node (lf 115423) (lf 27669332026) (lf 115423) (lf 115423)) (node (lf 213279) (lf 9020278269049894) (lf 213279) (lf 213279))) (node (node (lf 25461279) (lf 20438865944) (lf 25461279) (lf 25461279)) (node (lf 54366919) (lf 17063668121630) (lf 54366919) (lf 54366919)) (node (lf 65393381) (lf 17069306343496) (lf 65393381) (lf 65393381)) (lf 221519)) (node (node (lf 31317117577) (lf 27418204218) (lf 31317117577) (lf 31317117577)) (node (lf 107089) (lf 7895478133890088) (lf 107089) (lf 107089)) (node (lf 17623922352304) (lf 17622161227818) (lf 17623922352304) (lf 17623922352304)) (lf 221567)))) (node (node (node (node (lf 99973) (lf 42803324) (lf 99973) (lf 99973)) (node (lf 14641550861) (lf 15420581003340) (lf 14641550861) (lf 14641550861)) (node (lf 59089609) (lf 17478134029356) (lf 59089609) (lf 59089609)) (node (lf 17075377129684) (lf 5992768952880136) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 44906123) (lf 17068646789160) (lf 44906123) (lf 44906123)) (node (lf 125625) (lf 8948808133663768) (lf 125625) (lf 125625)) (node (lf 59093657) (lf 7895478939196462) (lf 59093657) (lf 59093657)) (node (lf 9024756338244798) (lf 6203878945082404) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 41759383) (lf 34134096960) (lf 41759383) (lf 41759383)) (node (lf 17062196783) (lf 8737290388000798) (lf 17062196783) (lf 17062196783)) (node (lf 117411) (lf 17483234322490) (lf 117411) (lf 117411)) (node (lf 215343) (lf 9023165023965226) (lf 215343) (lf 215343))) (node (node (lf 7394316839) (lf 14040017442846) (lf 7394316839) (lf 7394316839)) (node (lf 8177095005538440) (lf 15414401744926) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16805829165) (lf 17070111649870) (lf 16805829165) (lf 16805829165)) (lf 215393))) (node (node (node (lf 51712645) (lf 26212335640) (lf 51712645) (lf 51712645)) (node (lf 5442533085787212814) (lf 17488070900856) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 6128982939130169364) (lf 14045636759596) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 16271600185) (lf 8175436989231112) (lf 16271600185) (lf 16271600185))) (node (node (lf 27824824975) (lf 13770113454126) (lf 27824824975) (lf 27824824975)) (node (lf 25683644055) (lf 15413589079064) (lf 25683644055) (lf 25683644055)) (node (lf 113355) (lf 14180660314166) (lf 113355) (lf 113355)) (node (lf 67501793) (lf 6908803342692388) (lf 67501793) (lf 67501793))) (node (node (lf 12664958429320) (lf 15420594372684) (lf 12664958429320) (lf 12664958429320)) (node (lf 17068593) (lf 11978412153886) (lf 17068593) (lf 17068593)) (node (lf 26511909) (lf 15420568410176) (lf 26511909) (lf 26511909)) (node (lf 219451) (lf 9020279879662642) (lf 219451) (lf 219451))) (node (node (lf 8104935117636742) (lf 37781548) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 10354461197) (lf 11979754331176) (lf 10354461197) (lf 10354461197)) (node (lf 62770863) (lf 29976715276) (lf 62770863) (lf 62770863)) (lf 205711))) (node (node (node (lf 6977933276680327) (lf 13422887981086) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 32123997839) (lf 11565284741144) (lf 32123997839) (lf 32123997839)) (node (lf 6165082517612825622) (lf 17483234322476) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 9024343486091480) (lf 17614231324684) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 27955371144) (lf 15419383005238) (lf 27955371144) (lf 27955371144)) (node (lf 16257413657) (lf 8739488605966360) (lf 16257413657) (lf 16257413657)) (node (lf 32815701) (lf 8950873744513078) (lf 32815701) (lf 32815701)) (node (lf 203021) (lf 6486041387098150) (lf 203021) (lf 203021))) (node (node (lf 113301) (lf 30097326115) (lf 113301) (lf 113301)) (node (lf 30791801541) (lf 13765120652318) (lf 30791801541) (lf 30791801541)) (node (lf 64868007) (lf 33318563904) (lf 64868007) (lf 64868007)) (node (lf 216393) (lf 9023994757965904) (lf 216393) (lf 216393))) (node (node (lf 7663276553) (lf 23391696942) (lf 7663276553) (lf 7663276553)) (node (lf 14918915599) (lf 14591099699240) (lf 14918915599) (lf 14918915599)) (node (lf 67492585) (lf 14523744937002) (lf 67492585) (lf 67492585)) (lf 212349))) (node (node (node (lf 22722974341) (lf 17068644167710) (lf 22722974341) (lf 22722974341)) (node (lf 23802237072) (lf 14039194294296) (lf 23802237072) (lf 23802237072)) (node (lf 25473621) (lf 17478134035502) (lf 25473621) (lf 25473621)) (node (lf 13378874296035436) (lf 17617720998924) (lf 13378874296035436) (lf 13378874296035436))) (node (node (lf 55913107) (lf 27423184960) (lf 55913107) (lf 55913107)) (node (lf 11056284949042202) (lf 8951419473799192) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 115297) (lf 32538682) (lf 115297) (lf 115297)) (node (lf 203041) (lf 6697148158074922) (lf 203041) (lf 203041))) (node (node (lf 18979) (lf 20438876184) (lf 18979) (lf 18979)) (node (lf 14112034373) (lf 7472852006637598) (lf 14112034373) (lf 14112034373)) (node (lf 65393353) (lf 14183625169996) (lf 65393353) (lf 65393353)) (lf 217429)) (node (node (lf 8175441434724488) (lf 37812282) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 13040392777) (lf 8740315387177000) (lf 13040392777) (lf 13040392777)) (node (lf 16808995443) (lf 15971284734000) (lf 16808995443) (lf 16808995443)) (lf 26218143790)))) (node (node (node (node (lf 99979) (lf 13421544225816) (lf 99979) (lf 99979)) (node (lf 14641547789) (lf 14596215711822) (lf 14641547789) (lf 14641547789)) (node (lf 108115) (lf 24460160044) (lf 108115) (lf 108115)) (node (lf 31254071) (lf 6485625043702792) (lf 31254071) (lf 31254071))) (node (node (lf 73231) (lf 51150892) (lf 73231) (lf 73231)) (node (lf 16792295131284) (lf 7190139271932952) (lf 16792295131284) (lf 16792295131284)) (node (lf 8741146621743256) (lf 8952247060316206) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 17347443321) (lf 6204153822991396) (lf 17347443321) (lf 17347443321))) (node (node (lf 48049811) (lf 14595423774792) (lf 48049811) (lf 48049811)) (node (lf 17062194719) (lf 12528165345310) (lf 17062194719) (lf 17062194719)) (node (lf 118435) (lf 33318563898) (lf 118435) (lf 118435)) (node (lf 201009) (lf 6908804953305136) (lf 201009) (lf 201009))) (node (node (lf 5299825684777029154) (lf 21244213278) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 104011) (lf 17475986585630) (lf 104011) (lf 104011)) (node (lf 31871060172) (lf 17070916956244) (lf 31871060172) (lf 31871060172)) (lf 221537))) (node (node (node (lf 3936775) (lf 14182424550424) (lf 3936775) (lf 3936775)) (node (lf 25682075307) (lf 6132958833949720) (lf 25682075307) (lf 25682075307)) (node (lf 7755433910044820) (lf 17069305270316) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 16271061561) (lf 8175849306094600) (lf 16271061561) (lf 16271061561))) (node (node (lf 23529856647) (lf 15419380908078) (lf 23529856647) (lf 23529856647)) (node (lf 8668024526163094) (lf 13764315349016) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 108235) (lf 24460165174) (lf 108235) (lf 108235)) (node (lf 199555) (lf 8175853064191012) (lf 199555) (lf 199555))) (node (node (lf 14868143221896) (lf 17482170301516) (lf 14868143221896) (lf 14868143221896)) (node (lf 35395) (lf 8737702704864286) (lf 35395) (lf 35395)) (node (lf 64346853) (lf 14596199980096) (lf 64346853) (lf 64346853)) (node (lf 213313) (lf 9020280684969016) (lf 213313) (lf 213313))) (node (node (lf 7661178405) (lf 28491950124) (lf 7661178405) (lf 7661178405)) (node (lf 14649952781) (lf 12529510149160) (lf 14649952781) (lf 14649952781)) (node (lf 34288279215) (lf 14522663851022) (lf 34288279215) (lf 34288279215)) (lf 205173))) (node (node (node (lf 9293627404848132) (lf 21918938142) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 8386960926004366) (lf 7048439709847576) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 126681) (lf 33318563884) (lf 126681) (lf 126681)) (node (lf 9024343482937528) (lf 16240641856524) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 13380115) (lf 26894700602) (lf 13380115) (lf 13380115)) (node (lf 65368759) (lf 7473126079240216) (lf 65368759) (lf 65368759)) (node (lf 115421) (lf 7895892329801782) (lf 115421) (lf 115421)) (node (lf 205077) (lf 8385997494050854) (lf 205077) (lf 205077))) (node (node (lf 25677344399) (lf 17484854656096) (lf 25677344399) (lf 25677344399)) (node (lf 8036082504795268) (lf 17063668118558) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 16267923017) (lf 14045649344584) (lf 16267923017) (lf 16267923017)) (lf 212301)) (node (node (lf 23800925861) (lf 13768360759350) (lf 23800925861) (lf 23800925861)) (node (lf 6020685853485730830) (lf 17477328732200) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62235313) (lf 14526160865322) (lf 62235313) (lf 62235313)) (lf 219517))) (node (node (node (lf 27022144137) (lf 17480961031198) (lf 27022144137) (lf 27022144137)) (node (lf 10774259678340642) (lf 17062862805016) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 25473609) (lf 14591905005614) (lf 25473609) (lf 25473609)) (node (lf 13378874294458460) (lf 6697144399978510) (lf 13378874294458460) (lf 13378874294458460))) (node (node (lf 40184453) (lf 28496930880) (lf 40184453) (lf 40184453)) (node (lf 8740697631) (lf 17062863892504) (lf 8740697631) (lf 8740697631)) (node (lf 9022690991124688) (lf 15420031537210) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 202021) (lf 9019316733239338) (lf 202021) (lf 202021))) (node (node (lf 84643) (lf 14588967954456) (lf 84643) (lf 84643)) (node (lf 14112033289) (lf 8950595645378590) (lf 14112033289) (lf 14112033289)) (node (lf 8741766846058664) (lf 14595942033484) (lf 8741766846058664) (lf 8741766846058664)) (lf 213335)) (node (node (lf 7931189803) (lf 27686640704) (lf 7931189803) (lf 7931189803)) (node (lf 30253883081) (lf 17065011376168) (lf 30253883081) (lf 30253883081)) (node (lf 16808995413) (lf 15349992946744) (lf 16808995413) (lf 16808995413)) (lf 42803264)))) (node (node (node (node (lf 5509637) (lf 26212325400) (lf 5509637) (lf 5509637)) (node (lf 6589009423) (lf 15421654745172) (lf 6589009423) (lf 6589009423)) (node (lf 124627) (lf 26862452780) (lf 124627) (lf 124627)) (node (lf 65400551) (lf 9018899852973064) (lf 65400551) (lf 65400551))) (node (node (lf 9505146761122822) (lf 30115938348) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 7395364375) (lf 8738251655375896) (lf 7395364375) (lf 7395364375)) (node (lf 63069) (lf 14043220833334) (lf 63069) (lf 63069)) (node (lf 17347441217) (lf 9018903611069476) (lf 17347441217) (lf 17347441217))) (node (node (lf 78361) (lf 26894727240) (lf 78361) (lf 78361)) (node (lf 34275683999) (lf 14039999600670) (lf 34275683999) (lf 34275683999)) (node (lf 8530729332999330) (lf 14183076237376) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 210231) (lf 8597654826151984) (lf 210231) (lf 210231))) (node (node (lf 31050257063) (lf 22586359848) (lf 31050257063) (lf 31050257063)) (node (lf 28089931) (lf 13766462822440) (lf 28089931) (lf 28089931)) (node (lf 17074802223) (lf 8953903038656608) (lf 17074802223) (lf 17074802223)) (lf 207203))) (node (node (node (lf 4722237929827078151) (lf 15419375140888) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 32124526247) (lf 7047752515075096) (lf 32124526247) (lf 32124526247)) (node (lf 48729) (lf 15420568410156) (lf 48729) (lf 48729)) (node (lf 6777679273082794040) (lf 8599298724896776) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 7259957204161670) (lf 17480965225518) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8739122729) (lf 15413589082136) (lf 8739122729) (lf 8739122729)) (node (lf 104091) (lf 7895067696074806) (lf 104091) (lf 104091)) (node (lf 209815) (lf 9023439096567844) (lf 209815) (lf 209815))) (node (node (lf 15480339) (lf 17070130262094) (lf 15480339) (lf 15480339)) (node (lf 102083) (lf 7049402587835422) (lf 102083) (lf 102083)) (node (lf 60132005) (lf 17482429013056) (lf 60132005) (lf 60132005)) (node (lf 220481) (lf 8176268870715454) (lf 220481) (lf 220481))) (node (node (lf 14105727527) (lf 34129116204) (lf 14105727527) (lf 14105727527)) (node (lf 8318658068976836) (lf 22565385256) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 62773969) (lf 14523474927652) (lf 62773969) (lf 62773969)) (lf 214393))) (node (node (node (lf 20573393543) (lf 13770109259806) (lf 20573393543) (lf 20573393543)) (node (lf 8737021485) (lf 8737289582694424) (lf 8737021485) (lf 8737021485)) (node (lf 108183) (lf 12530315455534) (lf 108183) (lf 108183)) (node (lf 32831035) (lf 16241447165964) (lf 32831035) (lf 32831035))) (node (node (lf 76309) (lf 30107549754) (lf 76309) (lf 76309)) (node (lf 48583321) (lf 8950869717981208) (lf 48583321) (lf 48583321)) (node (lf 49759) (lf 8952248134058038) (lf 49759) (lf 49759)) (node (lf 217369) (lf 7331016079339558) (lf 217369) (lf 217369))) (node (node (lf 15281266961550) (lf 17488084270200) (lf 15281266961550) (lf 15281266961550)) (node (lf 20746823) (lf 14039999610910) (lf 20746823) (lf 20746823)) (node (lf 6489412817325690920) (lf 7895894745720904) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 213327)) (node (node (lf 31319216807) (lf 17066895667254) (lf 31319216807) (lf 31319216807)) (node (lf 7825252091006094) (lf 7895340694935592) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 17624191848624) (lf 16247771682858) (lf 17624191848624) (lf 17624191848624)) (lf 213375))) (node (node (node (lf 7048439726935172) (lf 22591340584) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 16654588003474) (lf 11977605274648) (lf 16654588003474) (lf 16654588003474)) (node (lf 23368217) (lf 17478134038574) (lf 23368217) (lf 23368217)) (node (lf 6886012574026480702) (lf 5992633124538388) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 55913093) (lf 30089971264) (lf 55913093) (lf 55913093)) (node (lf 17062723127) (lf 6133646834028574) (lf 17062723127) (lf 17062723127)) (node (lf 17622443339984) (lf 14595931543610) (lf 17622443339984) (lf 17622443339984)) (node (lf 197927) (lf 8316179042037802) (lf 197927) (lf 197927))) (node (node (lf 84517) (lf 17475185998872) (lf 84517) (lf 84517)) (node (lf 5912387942937561096) (lf 8950870523287582) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 62248619) (lf 8952251086848076) (lf 62248619) (lf 62248619)) (lf 210267)) (node (node (lf 31452649122) (lf 37812288) (lf 31452649122) (lf 31452649122)) (node (lf 30253883025) (lf 23370685484) (lf 30253883025) (lf 30253883025)) (node (lf 13096848487663700) (lf 16243326232126) (lf 13096848487663700) (lf 13096848487663700)) (lf 27700043854))))) (node (node (node (node (node (lf 69253) (lf 33323806755) (lf 69253) (lf 69253)) (node (lf 14642600491) (lf 26881357896) (lf 14642600491) (lf 14642600491)) (node (lf 59089613) (lf 15416541862956) (lf 59089613) (lf 59089613)) (node (lf 65399525) (lf 7328538151626760) (lf 65399525) (lf 65399525))) (node (node (lf 19682827) (lf 15415736567336) (lf 19682827) (lf 19682827)) (node (lf 125619) (lf 7893276963134488) (lf 125619) (lf 125619)) (node (lf 56994457) (lf 7895341500241966) (lf 56994457) (lf 56994457)) (node (lf 34291441343) (lf 6697145205284884) (lf 34291441343) (lf 34291441343))) (node (node (lf 14433815) (lf 42793024) (lf 14433815) (lf 14433815)) (node (lf 8471211551) (lf 7189178004557854) (lf 8471211551) (lf 8471211551)) (node (lf 118501) (lf 17070110579770) (lf 118501) (lf 118501)) (node (lf 216365) (lf 9020278805920810) (lf 216365) (lf 216365))) (node (node (lf 60117669) (lf 21244179486) (lf 60117669) (lf 60117669)) (node (lf 31325522569) (lf 14589768017950) (lf 31325522569) (lf 31325522569)) (node (lf 121453) (lf 8741145121177678) (lf 121453) (lf 121453)) (lf 207763))) (node (node (node (lf 18106885) (lf 21917365272) (lf 18106885) (lf 18106885)) (node (lf 8468057615) (lf 30102583392) (lf 8468057615) (lf 8468057615)) (node (lf 6128983214411523140) (lf 33317486636) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66973367) (lf 9019312169836552) (lf 66973367) (lf 66973367))) (node (node (lf 23526186631) (lf 26218099758) (lf 23526186631) (lf 23526186631)) (node (lf 25684176563) (lf 14039194301464) (lf 25684176563) (lf 25684176563)) (node (lf 6237280849675981850) (lf 17479207777334) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17345856065) (lf 9019315927932964) (lf 17345856065) (lf 17345856065))) (node (node (lf 14955017) (lf 14595931543619) (lf 14955017) (lf 14955017)) (node (lf 34141461662) (lf 17475986544670) (lf 34141461662) (lf 34141461662)) (node (lf 28625445) (lf 17481623703616) (lf 28625445) (lf 28625445)) (node (lf 212283) (lf 7331842055243824) (lf 212283) (lf 212283))) (node (node (lf 6415535501558918) (lf 23391657004) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 105037) (lf 17065010288680) (lf 105037) (lf 105037)) (node (lf 62772911) (lf 29973563404) (lf 62772911) (lf 62772911)) (lf 209257))) (node (node (node (lf 52240007) (lf 17476664491032) (lf 52240007) (lf 52240007)) (node (lf 32123999887) (lf 8736602387921944) (lf 32123999887) (lf 32123999887)) (node (lf 60999) (lf 27681397804) (lf 60999) (lf 60999)) (node (lf 33484559033) (lf 12666410125324) (lf 33484559033) (lf 33484559033))) (node (node (lf 28097979023) (lf 14044993460278) (lf 28097979023) (lf 28097979023)) (node (lf 16255315481) (lf 7261744967225368) (lf 16255315481) (lf 16255315481)) (node (lf 25475661) (lf 7895342573983798) (lf 25475661) (lf 25475661)) (node (lf 200969) (lf 7330054006658086) (lf 200969) (lf 200969))) (node (node (lf 41760403) (lf 28505339988) (lf 41760403) (lf 41760403)) (node (lf 5840189336935760900) (lf 12528183700510) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 27037223) (lf 17072526508096) (lf 27037223) (lf 27037223)) (node (lf 211273) (lf 9023442586228798) (lf 211273) (lf 211273))) (node (node (lf 14105727525) (lf 14591920744494) (lf 14105727525) (lf 14105727525)) (node (lf 16247379040964) (lf 13766462832680) (lf 16247379040964) (lf 16247379040964)) (node (lf 67493585) (lf 14522670142502) (lf 67493585) (lf 67493585)) (lf 199555))) (node (node (node (lf 20573393541) (lf 15415081746462) (lf 20573393541) (lf 20573393541)) (node (lf 46489257) (lf 20416321560) (lf 46489257) (lf 46489257)) (node (lf 126615) (lf 15416541869102) (lf 126615) (lf 126615)) (node (lf 34157225194) (lf 16242520911884) (lf 34157225194) (lf 34157225194))) (node (node (lf 40184467) (lf 34142485562) (lf 40184467) (lf 40184467)) (node (lf 11052161375425562) (lf 7895888303269912) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 114383) (lf 28476211258) (lf 114383) (lf 114383)) (node (lf 215327) (lf 8317827772620838) (lf 215327) (lf 215327))) (node (node (lf 25461273) (lf 11977627819032) (lf 25461273) (lf 25461273)) (node (lf 60661447) (lf 21238939678) (lf 60661447) (lf 60661447)) (node (lf 61196969) (lf 8953899817431112) (lf 61196969) (lf 61196969)) (lf 211285)) (node (node (lf 31319216777) (lf 28491950138) (lf 31319216777) (lf 31319216777)) (node (lf 10892384841) (lf 8739903070313512) (lf 10892384841) (lf 10892384841)) (node (lf 30729779) (lf 14524551819312) (lf 30729779) (lf 30729779)) (lf 21917409304)))) (node (node (node (node (lf 71303) (lf 51191932) (lf 71303) (lf 71303)) (node (lf 6588484109) (lf 17069848457292) (lf 6588484109) (lf 6588484109)) (node (lf 30253879953) (lf 24444431404) (lf 30253879953) (lf 30253879953)) (node (lf 126583) (lf 6485350165793800) (lf 126583) (lf 126583))) (node (node (lf 53302923) (lf 16799779) (lf 53302923) (lf 53302923)) (node (lf 84629) (lf 12527361092632) (lf 84629) (lf 84629)) (node (lf 65385161) (lf 7895891256059950) (lf 65385161) (lf 65385161)) (node (lf 9024755801373886) (lf 6485353923890212) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 40185479) (lf 34142485568) (lf 40185479) (lf 40185479)) (node (lf 17062196767) (lf 11566111019038) (lf 17062196767) (lf 17062196767)) (node (lf 120551) (lf 17072526508090) (lf 120551) (lf 120551)) (node (lf 216367) (lf 9023577340828714) (lf 216367) (lf 216367))) (node (node (lf 7394315783) (lf 14589773260830) (lf 7394315783) (lf 7394315783)) (node (lf 8177644761352328) (lf 8952244912832542) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 12814616116631596) (lf 8741145926484052) (lf 12814616116631596) (lf 12814616116631596)) (lf 217441))) (node (node (node (lf 51718789) (lf 13770107686936) (lf 51718789) (lf 51718789)) (node (lf 5444222897855681574) (lf 34129116284) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 32940337861) (lf 14183076237356) (lf 32940337861) (lf 32940337861)) (node (lf 17345866345) (lf 8386543223336968) (lf 17345866345) (lf 17345866345))) (node (node (lf 27829019279) (lf 14044991363118) (lf 27829019279) (lf 27829019279)) (node (lf 6697699689188502) (lf 17062862812184) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 128733) (lf 14592978747446) (lf 128733) (lf 128733)) (node (lf 67498721) (lf 8175440747327524) (lf 67498721) (lf 67498721))) (node (node (lf 14863981684872) (lf 17069861826636) (lf 14863981684872) (lf 14863981684872)) (node (lf 33849913) (lf 7189590321421342) (lf 33849913) (lf 33849913)) (node (lf 62247653) (lf 17069842143296) (lf 62247653) (lf 62247653)) (node (lf 220475) (lf 7331430812122168) (lf 220475) (lf 220475))) (node (node (lf 8104935922943110) (lf 26881331244) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 10891856397) (lf 7893279110618152) (lf 10891856397) (lf 10891856397)) (node (lf 66969295) (lf 29978816524) (lf 66969295) (lf 66969295)) (lf 209263))) (node (node (node (lf 70153) (lf 21918930974) (lf 70153) (lf 70153)) (node (lf 32128196239) (lf 6133646028722200) (lf 32128196239) (lf 32128196239)) (node (lf 111315) (lf 17072526508076) (lf 111315) (lf 111315)) (node (lf 9024343486091448) (lf 12117457523724) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 27963499150) (lf 26220230710) (lf 27963499150) (lf 27963499150)) (node (lf 16255308313) (lf 13764328984600) (lf 16255308313) (lf 16255308313)) (node (lf 32815693) (lf 7895480012938294) (lf 32815693) (lf 32815693)) (node (lf 208143) (lf 6697147621204006) (lf 208143) (lf 208143))) (node (node (lf 57750676) (lf 30107564128) (lf 57750676) (lf 57750676)) (node (lf 28642216581) (lf 14039999607838) (lf 28642216581) (lf 28642216581)) (node (lf 60657319) (lf 17488066179136) (lf 60657319) (lf 60657319)) (lf 218441)) (node (node (lf 14107828777) (lf 17478138788910) (lf 14107828777) (lf 14107828777)) (node (lf 6020685853485732934) (lf 15415736565800) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62247601) (lf 14524550246442) (lf 62247601) (lf 62247601)) (lf 213919))) (node (node (node (lf 22722978441) (lf 21918971934) (lf 22722978441) (lf 22722978441)) (node (lf 91699) (lf 14176633772056) (lf 91699) (lf 91699)) (node (lf 23374409) (lf 13767268139054) (lf 23374409) (lf 23374409)) (node (lf 13378874296035420) (lf 17623895037964) (lf 13378874296035420) (lf 13378874296035420))) (node (node (lf 40184453) (lf 27431573568) (lf 40184453) (lf 40184453)) (node (lf 97855) (lf 8741137873420312) (lf 97855) (lf 97855)) (node (lf 33866321) (lf 34124365882) (lf 33866321) (lf 33866321)) (node (lf 206113) (lf 7330466860392490) (lf 206113) (lf 206113))) (node (node (lf 20003) (lf 13764334227480) (lf 20003) (lf 20003)) (node (lf 9816541705) (lf 7895064474849310) (lf 9816541705) (lf 9816541705)) (node (lf 65393321) (lf 8951014136257612) (lf 65393321) (lf 65393321)) (lf 218453)) (node (node (lf 8175442375036040) (lf 34129116218) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 30253883085) (lf 8741140020903976) (lf 30253883085) (lf 30253883085)) (node (lf 16271074901) (lf 16247773255728) (lf 16271074901) (lf 16271074901)) (lf 24470429750)))) (node (node (node (node (lf 99987) (lf 11566789447704) (lf 99987) (lf 99987)) (node (lf 10562739784406028) (lf 15420849438798) (lf 10562739784406028) (lf 10562739784406028)) (node (lf 43603) (lf 16806956) (lf 43603) (lf 43603)) (node (lf 33353271) (lf 6696731277808648) (lf 33353271) (lf 33353271))) (node (node (lf 10611334667) (lf 30089959459) (lf 10611334667) (lf 10611334667)) (node (lf 93751) (lf 7260508016634904) (lf 93751) (lf 93751)) (node (lf 48733) (lf 17065816682542) (lf 48733) (lf 48733)) (node (lf 17347443297) (lf 6485628801799204) (lf 17347443297) (lf 17347443297))) (node (node (lf 41758343) (lf 15420049113160) (lf 41758343) (lf 41758343)) (node (lf 17062190623) (lf 21221627934) (lf 17062190623) (lf 17062190623)) (node (lf 120515) (lf 17488066179130) (lf 120515) (lf 120515)) (node (lf 197939) (lf 7331017421516848) (lf 197939) (lf 197939))) (node (node (lf 5299825134215644166) (lf 17475991305246) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 20748875) (lf 12529507522600) (lf 20748875) (lf 20748875)) (node (lf 122479) (lf 8953901428043860) (lf 122479) (lf 122479)) (lf 197987))) (node (node (node (lf 10228231) (lf 14590446446616) (lf 10228231) (lf 10228231)) (node (lf 23802500751) (lf 6414433812757528) (lf 23802500751) (lf 23802500751)) (node (lf 8600134121530516) (lf 26876088364) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 6777925770117435480) (lf 9020274242518024) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 27824823943) (lf 17068648362030) (lf 27824823943) (lf 27824823943)) (node (lf 8668436978551958) (lf 14039194304536) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 128723) (lf 17479207780406) (lf 128723) (lf 128723)) (node (lf 201987) (lf 8316590553594916) (lf 201987) (lf 201987))) (node (node (lf 14868143220872) (lf 17482178690124) (lf 14868143220872) (lf 14868143220872)) (node (lf 36419) (lf 11978427882526) (lf 36419) (lf 36419)) (node (lf 62245573) (lf 15420836846656) (lf 62245573) (lf 62245573)) (node (lf 215361) (lf 7331843128985656) (lf 215361) (lf 215361))) (node (node (lf 5513169417) (lf 30102569004) (lf 5513169417) (lf 5513169417)) (node (lf 5984586550283113540) (lf 7893828866436136) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 8953285932850350) (lf 14522665423892) (lf 8953285932850350) (lf 8953285932850350)) (lf 203659))) (node (node (node (lf 4758337233296296964) (lf 26213905438) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8386960926002318) (lf 7189177199251480) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 111255) (lf 17488066179116) (lf 111255) (lf 111255)) (node (lf 9024343214502072) (lf 17615036634124) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 13381139) (lf 27431573562) (lf 13381139) (lf 13381139)) (node (lf 24878338713) (lf 7895338547451928) (lf 24878338713) (lf 24878338713)) (node (lf 58043085) (lf 8740317266225206) (lf 58043085) (lf 58043085)) (node (lf 211225) (lf 9019316196368422) (lf 211225) (lf 211225))) (node (node (lf 15277104901262) (lf 17484863044704) (lf 15277104901262) (lf 15277104901262)) (node (lf 8036632260609156) (lf 21238936606) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 16267907625) (lf 8950876160432200) (lf 16267907625) (lf 16267907625)) (lf 216397)) (node (node (lf 22726658697) (lf 14043238668342) (lf 22726658697) (lf 22726658697)) (node (lf 6020685853350202382) (lf 7895065817026600) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 67490513) (lf 14527771484202) (lf 67490513) (lf 67490513)) (lf 221565))) (node (node (node (lf 5921439234722948) (lf 22591330344) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 10774259140674578) (lf 20433623064) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 31769177) (lf 15416541872174) (lf 31769177) (lf 31769177)) (node (lf 130687) (lf 6697694155796494) (lf 130687) (lf 130687))) (node (node (lf 28628560517) (lf 28505319488) (lf 28628560517) (lf 28628560517)) (node (lf 17062723131) (lf 8953893374980120) (lf 17062723131) (lf 17062723131)) (node (lf 15491736383696) (lf 17069305270330) (lf 15491736383696) (lf 15491736383696)) (node (lf 204069) (lf 6697697913892906) (lf 204069) (lf 204069))) (node (node (lf 85667) (lf 15413601681432) (lf 85667) (lf 85667)) (node (lf 14114132489) (lf 7473126884546590) (lf 14114132489) (lf 14114132489)) (node (lf 29153899) (lf 8951426453121100) (lf 29153899) (lf 29153899)) (lf 214359)) (node (node (lf 14376786475) (lf 28491950144) (lf 14376786475) (lf 14376786475)) (node (lf 54894281) (lf 8953895522463784) (lf 54894281) (lf 54894281)) (node (lf 16271067733) (lf 16247775352888) (lf 16271067733) (lf 16271067733)) (lf 51191872)))) (node (node (node (node (lf 9703941) (lf 11979106311192) (lf 9703941) (lf 9703941)) (node (lf 14911036967) (lf 17070922199124) (lf 14911036967) (lf 14911036967)) (node (lf 108179) (lf 27400372268) (lf 108179) (lf 108179)) (node (lf 65400503) (lf 6486037360566280) (lf 65400503) (lf 65400503))) (node (node (lf 21378702987) (lf 33328787500) (lf 21378702987) (lf 21378702987)) (node (lf 5586648824694721558) (lf 12527378394136) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 42571) (lf 14592978744374) (lf 42571) (lf 42571)) (node (lf 17347428929) (lf 6486041118662692) (lf 17347428929) (lf 17347428929))) (node (node (lf 7656975893) (lf 17481641819208) (lf 7656975893) (lf 7656975893)) (node (lf 34275679903) (lf 14589757511710) (lf 34275679903) (lf 34275679903)) (node (lf 117349) (lf 14595394670656) (lf 117349) (lf 117349)) (node (lf 213303) (lf 9019867294363696) (lf 213303) (lf 213303))) (node (node (lf 24606232199) (lf 14591115438120) (lf 24606232199) (lf 24606232199)) (node (lf 5948486421909898250) (lf 14041341777960) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 14925209135) (lf 17484844955744) (lf 14925209135) (lf 14925209135)) (lf 209251))) (node (node (node (lf 37556871) (lf 17064347627544) (lf 37556871) (lf 37556871)) (node (lf 25682075279) (lf 7188490004479000) (lf 25682075279) (lf 25682075279)) (node (lf 45639) (lf 17069842143276) (lf 45639) (lf 45639)) (node (lf 6777925770114281528) (lf 8600947992350728) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 7259959083474570) (lf 26220196918) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 8739122713) (lf 17062862815256) (lf 8739122713) (lf 8739122713)) (node (lf 128667) (lf 8739492632498230) (lf 128667) (lf 128667)) (node (lf 220075) (lf 6204154091426854) (lf 220075) (lf 220075))) (node (node (lf 15480331) (lf 27700033614) (lf 15480331) (lf 15480331)) (node (lf 104131) (lf 7260508821941278) (lf 104131) (lf 104131)) (node (lf 27577927) (lf 15421642156096) (lf 27577927) (lf 27577927)) (node (lf 222127) (lf 8317006360119358) (lf 222127) (lf 222127))) (node (node (lf 7661178377) (lf 12530336427054) (lf 7661178377) (lf 7661178377)) (node (lf 15146256012484) (lf 14041341785128) (lf 15146256012484) (lf 15146256012484)) (node (lf 62773937) (lf 15348108648484) (lf 62773937) (lf 62773937)) (lf 215971))) (node (node (node (lf 22720877191) (lf 14044987168798) (lf 22720877191) (lf 22720877191)) (node (lf 8737021481) (lf 11565305712664) (lf 8737021481) (lf 8737021481)) (node (lf 126687) (lf 7893829671742510) (lf 126687) (lf 126687)) (node (lf 33355323) (lf 17615841943564) (lf 33355323) (lf 33355323))) (node (node (lf 11415071251) (lf 30115938362) (lf 11415071251) (lf 11415071251)) (node (lf 65368745) (lf 7895475986406424) (lf 65368745) (lf 65368745)) (node (lf 48719) (lf 17066890424374) (lf 48719) (lf 48719)) (node (lf 218393) (lf 8175441015762982) (lf 218393) (lf 218393))) (node (node (lf 7824008685366414) (lf 34134097020) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 27038279) (lf 14177439088670) (lf 27038279) (lf 27038279)) (node (lf 65393383) (lf 8741144315871304) (lf 65393383) (lf 65393383)) (lf 215375)) (node (node (lf 31317118601) (lf 24465438774) (lf 31317118601) (lf 31317118601)) (node (lf 8389164252632206) (lf 8739765631359016) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 16386971771056) (lf 16383600024618) (lf 16386971771056) (lf 16386971771056)) (lf 215423))) (node (node (node (lf 7048439728771718) (lf 22566174760) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 94899) (lf 11977606847512) (lf 94899) (lf 94899)) (node (lf 31765017) (lf 7895066622332974) (lf 31765017) (lf 31765017)) (node (lf 6886012573489609790) (lf 6204151675507732) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 109205) (lf 30115938368) (lf 109205) (lf 109205)) (node (lf 8740691487) (lf 6415121812836382) (lf 8740691487) (lf 8740691487)) (node (lf 52837) (lf 15420568410170) (lf 52837) (lf 52837)) (node (lf 200999) (lf 9019866489057322) (lf 200999) (lf 200999))) (node (node (lf 10276865685341188) (lf 11566116261918) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 5912387943877872648) (lf 7895476791712798) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62772907) (lf 17069843214412) (lf 62772907) (lf 62772907)) (lf 212315)) (node (node (lf 16103756350602) (lf 34129116224) (lf 16103756350602) (lf 16103756350602)) (node (lf 54894225) (lf 13767268129836) (lf 54894225) (lf 54894225)) (node (lf 13097123365570644) (lf 17617721009726) (lf 13097123365570644) (lf 13097123365570644)) (lf 28496961620))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x76acc9a7f79f4d221c88622085491a4c8321a44a9f20c8a9d767c8ae2338ca1738dd7e738844a76a5c437109d9e0db9d41389ce7e38960170c685497acc7ee7ac60033f08e1f3d88e1d7cfc5a67cf5faf31d85631588f997e0df6e39a5ec74cc8c755d5c1d607d80315d4c8ca23185655d3c83226c81fe80645633e78f75157c55e23385615d2c1e6088974724382615d0c82e2fa88555cdc91a57dc222169a001526c9622549fad3c8c0e27b1498726195f63c8949a0b097353c8cf2280557337b2829d4ccdebe3dd4f232618f2257d50f303380ba00c50ef32e8ed53c8c2ca5cd49873c89f825d389d60a082320ac9736177863a5cc97562708c2234e8cbe33d8fb23ed8f72261974a43b949a23f859a4cc8c762099f325d4974543bc9865d289aa2758f2208c90ee43c891a27b93325cfc9d60a082ae7ba813e0629f7a09749872758f2208c82820ac85de18e97562709f825d38c225cd8d3a5cc8cbe33d8fb23ed8f120ab90ee43c82ce52693327ba813e0569f7a5d0829e7e0974e23b898626d89e21f4973d811cc227ce5eff20c9efd810c5461758e3f38fa03f3e78e4d80ec82e1a1884d7e2ccb67e260373ed8e3980cdfaa096602f02e9ec980acc7633da0277e48f713b9cfb63b98899808cc423128a393cdc8323cd601b243886d27ac9ca206891227a4e7b39f8e793c8d7363c895f60b082ca526a0174cc974a5cbc91a27289aa20989ed3c8e0163c8974a5cb93315cecfc23b0cf623b0572f26a89d67e0974e5cb8c267bb973a23d88267cc89ee5d188ae246882e7b4949a056820a5d089be1ae889a3b98fb63dc97527aa4f230a089d6805972e7e0974e5cd858230990ee43c89ba23b82ce52693320869eea7b4813e0569742806890e24897465ce898a1f589e23c88f263e18c765d4cbea5d4601f2058785806df7a098825e033803220f84fe06d60177e0974e5cd8d26353974a27289aa27d88264cc601320989f5803c0e207882597f1c8327f1600b0588031801c92632888ce800c1e20985f7727289167dd5fff1ff87c17c5c8327c55ffb269881227b4e433df8e41076c1da00c5edf24989ca26a9edd7d0df423ec5ff739986657fcc9d60869ed27a89fef05586457fac7427f9cb5e1ed5fe33328cc628e5fdf20e8cc62f45fdb05687b97f5c83226b886d219c83221b46931a488657f4c9b61f99fcf1d0877d7f2cf263c85fc7079886d040c9d218f8b6234740ff03f800e0405f4f2b29f4d7f0cc023038a397efcc023039fb57eeccba3375fb72d28b5228e5fb324982617ebc2320ac5fab02e80ce7b25fa72499f497bac22e7ba5fa30a4813e0ab5f9f2478ada32a5f9b7d58ed17e5cf127e4cfb63ec5f8f2708c2e17e8cf57e2c9c230b862a33d5f8730b85fa7ce5f8343b90f25cd9ee25d282ce0b2949a57d93327dfc92608689d67ba9ed204f9f7a17082617dec1de07380317b8c9ca26a9ee17ddc9aa27c5f731b287217dbcf9e3e64ed73b58cde3df8fa17dac7027d9ced27d8cf9e3a45f5f3df8ed57cec9c232d8d327ce8cf67d6cf9a7d5cf9e3ee5f5308682617addeb63e65f4f30d89d22af8a3a3328b4a3445f4b0888261374cf263745f473c88f263e15f433ed8e657cfc22231385657cecd327cdccb63375f3327284457cbcc363049f2b2428ca17c9c2920ac5f2324189b221a4a9f26b869221a4a9b2a78a9a2345f1f3138d1532bc2ee2a78cad7c6ca3228780860d54dbf3c98dbd0c0c2da0c04e2b38a8de5114c5362a1845129aca6a2ca4c6326d877d2fdcc622fd43bb11d8a920ee8f3d7c5c9a221b5f1330f891e2b98ca5114c2da0da84520ca5f0f0449f0d3a1cf0e3a15f0f11b83fd0c1c2da0c15f0b042812538bc9062344caf0258359327cc9e22a8cad365cf923654d67359800913ac2de14c84e9294c66a294884a1a34dc33e38e2d360cd823704d0b34286451acc6761ac4f6b02588d13d5cf5a3da4f3f022835538acf9238a4dfb3e38df92c7cf562c74d7b2828d7a3cf5f0719d806229e86a935ac6760188a7a1ab478f37e8d6a3d08ab11e0c78e25687817c0c7461e15eff2418f3726c886d37ac2ea0188a7a0c44b073db8de9047cb06047840135ccd723cd8a09111c9a224089ed0b8c2e201c84460cb4dc73ed8dc5060c97a1df417f05f801e06054a3165858216694a17bec58a16795217bdc8a2227828a04789817bccf7a3df8e6d3a6cf623a65eef272891220789ed7bac14a7b45ee72729ee32459edf35789f17b6c5160a75ed727287de1d087b97b4c2820ab5eb32739eb11c9c29200c471b1c988a61c65ecf24882657b2c2860a280317b1c92209a5ec33c59ebf3e78ed17aec2920485eb73e78f151dcc72e1dc4ec70ba82ee0f64d7f35f8ec57acc6ca1f05eaf16d892609a426f3748f263f1425b09b88ae0965eab23f858e31d5ea74fd944a7a7c2ca4c9492f24b96ca6a382c655f492f7a797160b095dd21ec82e21e892e2155ea30a082b17a7c2ce0b2948d715dc0e0919c55) (ReplayFast.packedGroup 6 0x20689ed111c8fe16789aa2729eee209983a1118aae61198522fa899a3208f763e78f99060c182845454f016877d0add4d2261984a15386fe0b196324d682b62778db6607858638e4db78438db538ec98638e983a02889d67ba91226078fb222b9ed205597fa0d3831a76e818a7074fb36148d26448912a34b985630da0d90add4d261282c658c89d64d688f226e89860ad8586091981e21b8c3e843823261498466159ea27b4899232d882e177863205697fa6108b4233e8fb23ed8ece3c488562788bd61f5983a3b4c91e2b68ca50adc9d67ba828253489860ad9fda7e7983a0288ed17f6c9d67ba898644888ce30f8c3a7b4981e0d68156770831a5fe42b7275984a23c89ba3549852615899232d82b66078c3e08c9ea27b485de18c815a5fe98422d08cfa3ec8fb63c48f9627887d660e9e9b247a0f10adcd52615985232d984a264828223c89ba08282b63ed8dae3c48f962789e9a60e80a21f6a11d7a6cd52615828261288f22b69fda7a6809e0949fbf06e829d7a6c91e1f2984a61489921c888c683c4ed371880fa014805a83fa1168179e713a5c28208c86320afc9d60af4e3b349891e2b68caa30d8db76158d2e6144c931778c8f2759ea121bc90a26c883207f886d1bfc54e612912244a985232486fe3498d2e6158c3636d8c8e7d384fe7f74db730d88531468c991bfd84a15394d20b196324d69fbe611885260e86fe1f6983e224c9b684946ff26194d215d985226482827ef984602888f226e89e23c48f1a3ed8f7e3a58db68488ed238e8aa632387021bf9e9a224884a09461231ff8816610983e1ae86861bd611f60f82527fac1ba8455fbf26ca125214d84a534935a0b196323248ada20888523b49fda8494ed30a08c92614899253488f226e89862788f123c68fb63df8db638e85aa0a089d615d94d2261912244a981e082825206ea11e2578ed26158cb60ad4ed330d8c9a7ef8d1138ed85215d8d526158cb60ad85aa60742b73ec8e3a275820a30b8cf680685de0ad97f9214c82e53482c658c82824d6985226488f226e809e0909fea1c698421a088523b48f9e3c589e21f4983e145a11726d829d7fac6ca1fc87210adc1560ad486f304886d324d852534898622888a6247983a028a11634b98567fa891e60e890a6118c9222b88aa22888f226e82c658c935a0a082ae04a815a610a122849c51684761231ae895e26d8d1260f8b2e1a187aa81c86f5847c2820a75feb1f287da1f5983e7fa9841845d4d2247983a32488ae22885aa26180a2448981e0b196324d682820ab9eea055815a5fe834e610831a1f59dd20629c21814c2c658c5fcf2b68c996fcc9d60ad454f61294d2261912244a984e1679bf21729852814983a2ab9fce0b1984658c935a20c81fe275828208c9ea27ba9fa283f854e06d8031814c59e814a11680acd4223c89ba0b1963227582327a8a10e177982e6158cba308a029846e02631d61172fa9846841c83284160532419846228a051843c9d28455bf326194d2613859e6129bf222888ae843983a24a80a26148d420b196324d682827a89eea83f80fa8468d62718611b261912218e863e607834e5fe831a707610f2288986534984e167984a241984684398516fcc986534984e167984a6fc98523588992274a11e611883284182c68469631847c9d2814c59e843549b18e94996fcd84e61489861678d426fc899281482c658ca10e611a1068429856846e0ee846a0c17f6c95a26d9fda60f87d2610610f2fa82c658c8d4226488f284398563e68f9e3dd8c76846cc26607a11708c863a7a84f9b3e6a11383b8cdd843cbea842c99232d8c22830610726c8bd607f886d840c20a15260ff26c81fa0a75fcf262882e23c89ba3508bea3208f763de8f9e3df8ed23c6884e27886821a187ca1f5983e61089b67f36053274a0526fd60fb233826183dc9ce1b288d183ccd2632d8cde2b68bd63295fa32759fa1200c9ca20060ef32e982d83acfaa3accf263ac60e73b78fa9838c6f67d8df623aa60df30d85c2836cca232a8c027d360d704f814a00c4803269880227b60d320880e209788ca1c860c323b8d4283060cf1628c2631d60cb1588cdd831c9a61f78779830dfae33760bf3dd8c6d82ec5a65d260b737a852982cdef219960af39e866582adf4219960a71f98779828cf7e3a5609f08680e2097609b1f39879825cc2232f85ee824cc7e3dca08f3ed89c23ec8cf57d5ccbe270861230b8cf5393df56393608b1708c9d804c9ca80460872748b5e3448d1a2318c4e190815e7ff5fdb27586ca1fc9fd9820c58a81fcc2631f5f1f275863a7c7607b2758b5e0568d122319ffd81dc72e1f488ee26e8aae1a186ba1bc87a281cceb63a3606f1d0878581ac82e21449f327289f1819c6ba1bf606330d8ca1817d83e1a1984535dc00a3c38d75816c0e220881a1815cc1e30988d2088981d814cd366155fe71b29fe5813c8ca0974edf3c98edd023c08e05e4eb73ed8eb5812c0a2718601b189a015)) (q (ReplayFast.packedGroup 6 0x3ab8ed9002d4d261282c658c800a0419ffa6134efb1ea973a33e410700294d261288f213c82b661488167be983e61289921ff98421cb81052b9cefa5fe41072b78822135983a1a186ba81a8ece3b69ebe3ad8eae3c5879e1db89e22cb8b0e3498bb9002d4d261282c658c828270784f20ad9126448911e44a81ba091a11660f9e6e61181be07098522b980d2039818a1a9983a5fe868608c8226607803260b810632e800a16f984e2fa8f7b3098f25002c36273c9cca7c28d9a2c1800a0bf807275683ae76d4ae7534984a13c82c658c81ba79b98466148282845983e26388f22b9984e3de8d427af8f162784ae761294d20b196320a081ba8459c1e13c912244a88222b9890a83fa0292b9c4f2208983a0ad84d660f94d20908246611868616f8ae6714601b3bb8fc57d8c6f2745df621db5c7b26a9731703c22600c50ef3088e2b32d8cf5210c8ae5fe44f30ad94d238a84f27cc9846239a01a0939f4e210984d3d6ce8a3ef8d01210df3261189aa7bb89f660e8d2621081f61499c0e02f985260b8bea26690ee3d65c0f71e8bea6144843448912a70380be0349eca21044f3534984a74598460b19ffe58c41b713c81b580ac9b27b2886a219a1167f7ca721aa5d17534984a23ca01a7f7a01a61294d223c8e2a15d82b6613a02a0b1963226298523e480e660e9d1625789b660f868681a8eda7af8e9a3c586f627886ba3498d2e610a07a6155d170a08f9203480e6210983a6149c1e2628f5a7af9f5e3c58fa22788d262b784d683b8c9e2f28bd62c38ce53d6d12244aa06a1a0868660f81d63d6877d210d83a210a11660f86a61a19d1580ad4d20938e29806ce2a09194d138ad4d238a9f4e613a02a38a94d27cc98462399f4e61381ba26a9eee60ea0866149f326118bea266a01a827d33221360871a08686060983d80ae02a614605f1d087b580adf3261188e62fa899a2159ebe3dd89aa806c9f63498c763088d5a6155f4f2458f9f26a89ed38ad4d26128f9e6138e2a7d396327fedffa6119fff07f9e6d7fec8f27f74e2b3e7984e534984a23c81ba0b1963279b984626298523508bea278a02a3c6981e3c08f6d131ce2a1315fe71ae872e1e85fdf614898a3508bea2789ec22155f4f0b194d13e7cf9e7bec86e6115e6f0a09c5726c829d3edc22606d4f9f612985226494d20b1963270782823e788f20ad912244a8fb63e480d2039983a135819e056813e61080321ae9c5660f868681a9f661bd5c570a081d68454fb721082b653481ba845983e16f9c5603480e660e86a61a19e6d3e7c09e0ad8f9313581a53bec12a1e84d7735d8ef93e3ccbe33d4f7f0cd84ad3ded84a262984e6148bea213868620898393dbcd422fa9ea93d8c72e1e74ae70ad85be0c383e22b98f5f29886a10c3c30e0c286b13d6c74600c4f53014805a21a4f4f08a80313cec76e1e78eb63a94f33354a0d93cbc9268374f27264a0c13c3e07a8214f0b248a0d13c1cc2e8064e7f3549f4d273c7ee7f9468b2739ffd13bc5967be43270b783250b9c2e613b432f0b7832d0cac2de0ca466b19a86891a3c66a1a3485b20b88591e8c9be1e8485720b8855213c82e21349e326e89e133dc9c233d42a727182a533ec9c233e4cf32708cf1340c9c234047af26f87ad1eac9be1ea479f26f879d1e9c9be1e942ff0b682fd397ce7e3974eef3c98eed361cf263614e9f3c98e9d002cf6e0024da73db8da53bdcf923bd4e833e48e81379cf923794eaf3d88ead383cf623834e0b3d88e093a2cf7e3a24e073df8e053c0cf7e3de4af73e78af53a8cf9e3a84eab3e78ea93bacfb63ba407b3ed8079392cfb63924e133ed8e11398ce623d74eff3988f4d1b1cf0e1b14ddf3c38ddd364cf0e3644dab3d68da9282cf8e2824d673e38d652bdcf522bd4a0b3cb8a093becf3a2824ef73cc8a09253cf0a2534ef33c0894d3bbcf062534eeb3be894d3a8cefe253489b3bc88993a2ceee2264d873bd889935bceea226473f3a8873d1b1ce8a1b1407b3618079002cd6e0025fdb2a083330b783311a4c90626b86917e9c2827c9c21a0ac4cff2708cfd7aacc267aa5f232729ff97c4c9228275f0f2759f257bac5b67e95ed320c9f21294c04a2945eaf0bc9f0d7a8c5b27c44f3f0bb8f3d707c9d67ba57fb2759ed11a8c6761a846af19d86ad2f4c83a2f441b720f81b50c4c2ea0c4435b0bb83590d7c2ee0d743f70bc83f527dc9ca27d49ef27289ed0d5c2ee0d543530bb83510d3c2ee0d3487720c887521ac83221a487320c88711a9c6761a946ab19d86a91eec9ce1ee49fb27289f90fec2f20fe44030bc84010ffc2f20ff47bf27387bd1edc9ce1ed47c327387c11f1c9ce1f14d232748d21344c9d23444d1b2748d1913ec2f613e4d1f0889ead0aec9d60ae42af27582ad0acc9d60ac4d172748d15200c9d2347444724488010eec2ee0ee411f0bc811d0adc2b61118fb3349935a3e6c9aa8044e3b26a89e936dcd267dd444753489867b8984e11193591bfc9aa2728912) (ReplayFast.packedGroup 6 0x1238cca3484b072c18d993d6cb1a338471b2b888221c64ee33b8862e18696713b8d65218798b5360cd82184862a5954d83188860a18996b11b9c8ee87246db20b86da3b38ee27af8ee63608f7609486e631e487b04a82a5216c15e06846df1ae8f591b6c82e21e885a1b7825236b8d823b98f8a1b646df1b786ea3b98f7231e5f977e589e1872c8e223f95cd871c8da23988de56561c357488f26c7608f82389e186fcc2230993c186ec68681a61b78399f3579fcb1a1a19e7d86cc99a2679ae5846ccb68468cf586bdfca27861ab31d9f477d189e1869cc2230999b9868c7f627d60f32388bea266a0f17b4c80e27d47ef1b287ee1c846971a581fa7b446b31ac8711867cb62200608f8238f11866cbea31d61932478ada1c4511f00480f135cc8de447473f35c873d85fc1721f1616f32f861a33d61130c583dd7e2cb66615c7e21ef46b301686b1614c67e26046db1b68c79613c84e1a0877d611cb5e1ed4ad72b58c9d610c8ce0af583f7f88d113ecc3360f447030e29e3d002c7023ec8009448c91a58c47732b78c9d002c00a1dc81e6448512b0a481660ab512361087721c0800a448912a268891a21a886629c983e1aa8f5285b825960fc9a2246886621a869660f584344a912200287021dc89a2246886621a869e60fc91a71e821e14682611dcc00a1c0891a1dc963326a89f11dcc00a1dc96321c089aa60bc282078829d607cf9633547736079851041c9961dc8106213581f611a19260f800a1c0891a26a89ee60787f66105333213933231b4d6f7db8d6d607c72e271899620b800a1c0973685f981e7e29856355984e2faa11260b8f96865ccba3ba5f8b2718cb68069f89864c00a1c0a18f246a18b269880e27b4f873618f85861c20e7e2a18330b8e8a3ef617f09d982d85dca721a8616b175a02b3978fad1c0c00a1c0912244aa02a24381e626ca16a16e825a036973184ec5ba096602b0028702243912244a81e626ca13a85d825a0988f5280aa17b08780f585dc702002a17324381e685b602b079890e02ea02985bc9b2146886584ec702002890e07989b221a8696448912a84e870200289b224381e6448912a097821e5cc616b031a167087825d858c09e0966133038825984bc72e3ba6057845881680bc97a1e1584b29c86ad1c0c702349984a002912244a98523508d2e6138f2e6155fab1ae8f6160ec9262b785c632a470384c870105ac6ae29b8785058c16205a80314d6caae8204703815983a612984626288da614870260f87da1a189e23c48f167e49ebe859884d1c0d852815983a612984626288da1c087d64d698427ea984e2fa98527f48682213a0e68445fab002912244aa12e7f4a116016a02d1c0d852815983a612984626288da00289e23c48f1a7e48f02828a1667ea984e858825a4d6a05660e984a61188da00280de2618aae1c05fab7ea9359859c00a448912a2fa984e2499eea17082626078f3208698567e296312c7ca0a2c7616300285763208c762ab8c2626185ae607615f3548c3632a4f3330d8f311c0c00a448912a02780ce02e87027b28686845983d856c0de0965f7b0869fa27079f79855cc363445fab002912244aa1328459faa84b615322988ca099614f30b8e29852ca7a1ac614708697f9815c00a612a05603893593c7cec23c761430868269815c00a6119852078a0562089359815c00a248825e232898a23687222b6984e3508bea0028922096825e15d88ba23088ca815871631d8682827613f078a12d84ec0ca5cc61372a98c6d5cfc21a5cf6133078800984bc5c2096612b02183d1848c8c61f1611f18e82b183fc0f2014829d7dac6862659f6a81a60f37b18855002c00a4d660ef07f829d837c24631d60db07f8869834e0e633560c37af9fbe81a6087270820a30b8d863f18cf1305c9b207f85a2219886a30586aa7c18f520f8607f3c6a0a21c0607b23382b1814c232313863a1595ffb313863a3485f6704a82bd7c2c07e03c4c473ef820a3a24bd32318ca913dcc4613d8bd17bbc94233c5d5b3088cb63a28d863ef8fa23e19d597b0ccb63088cf108adf6621341b708a81b5534ccbe3088d3633d4ef7163a07d2ccc6ba1e844f32cc82b72ac8ef63d141db01686a5002dec260f81da00287ca7cc984626582b653498521359f326119f4e6138bea23989aa3e69eee3498d5a60e84f26155efb26a9eed3d3c2363d35ec3076800a1f282b62699f321119f2227d984660e88d62458d2661384d63569852615899a2fa84f313c8c2232d8ece7af9f5e7e48f763e89d5b33c8c6e3358b2e2a98b0e2ef44f32fa899a215884e06ea085076c00a1f282b6534984a13581da60f87da1f4983a61080e613c81a1076c2b6612800a1f2912244a9d5a60e87d661084d606980be03481d976dccb63355d5b0ad84d600287ca73cc0e60695ccb7b0884d076c74226d9fd27b28786067829e2c9814607686ad714c9b65cc44f3056a051002c4f22098009449d73a1e7511f1a1a06a1db8107))) (q (q (ReplayFast.packedGroup 6 0x7ce630324487ea27b62ff26786867b162eb26aa2e98bec99e2fa86867eea2f7839884d8bcc8a627b62ef0578b6a1f062eb24081fe21962e708c863232341a320881a18b8c7fa27b88a622b87ba25e82ad86ec99686e569317885ee5a462574b182ca4bb40bf132814e02f819531ec58a31e6217308a215123c1121235f6b2379f693cbcd523cb61c317ea2553b8c6e68704d833b88cee3604ef723f8ef5807c9b680762df34ea2dd8b2c9d28b25b832629b81218ca7221845d332d85d1095c09209561d723fa1d5847c23284749cf27489cd252c90225262df32f85ee312cc2233d4c433128c427f89fb63464e2f20c8e2d7b1cbea7b1884d8b6c7d61ae879d7ebcc227eb9f353cec72e3ce62d719da0db26ca0d98b4c72e12562cf8b38d4a35092058b3d21635392b58b2c83619e892630d88d1876c28287662c723c88e64a262c32898a168348ae98afc67619f89b68aec8161df61af86b8fa98adc8da2668bea3508ed62154ceb2678ce98acc1e27ba62af3ee9f6e3355bf726c9bf58aacfba7db9f35831c67619fa0c58a9c61e43b629f19da26724089a2836625b19d9bf5893ccce26062472fa9b75888d5f646661930f083111b6cc2616386d9834c8226fb5bcb19d867a248871d490cc4e6f2522749087d21f69225490d2421f592216fdc90e8885bef19d867a03889221c55beb1ff9be14aedbea3538d3e4ae5beb4818d364875be319f867a6115bdf006802603e882203b5bd719d867a8645bd3249883619e8c3e6f2c2222345bbb0b190b56e8c23215b5b8b477868647b474b051874a1ee5b87354a1556e0c8da2785b77266a0d2215494b2688869218c8621ab45d334c9f8d173c5d225285cd336ccda24e8ce94d9d36604d934d2d6cb5a2d38a396d9c64e0cd85696d8d7a25e68bea5e9517345c917628e5b5f6228b4262b5b5b6a496ce0b195816d5d8b22d0988d6d3c6ae1df4b0b2c28a392c1c2c252d49530bc840228b8031228c2ce51946570b0964111ac9662549eda11a86566d68966254a29e0a746571959bea1979c05195c6521959bf511adb5a6f488a22c19b4e11aa2656d3db4e6d584166d85b4f104842a6ee4b072289b5a6f489d2275a24e193850611a9b4e6dd841a6e148a36d69bd2899846a2e99b5e22889662549b8a22fc51e0a748a322f88a2197a2462c19b816d7db661979b5e1049ba16d9dbca1049b656d6db5a6f4c96627289d6254829e0789b7e51982ce5905b7f0b082ca5395b5b25989527b69b7e6d7865a6d65b7f6df9bd26fb86621079bf68a99b816dfc9d2275865a1949bd66f89bde1939b7e1925be3196865e6f88966254a25a149829d8a9c5228965bef6f484266fb625b22f89d227288a23588b9a3295b976288d3e62c5b7f22f88c2109842a1069b7e6e5850689643cb29983ca01583118a4c3be8a4624f22f89d223089d689361fb0118ab287e83018a8cdf236480a58a7c52622f89d227288a23588bb23294b071488ca10c1cb060c162872a48359891c9d2272a2468a18d4a34c9b398a6d6c21a196b5894e2525b4629718799358a4ca928a3c0860d6628b14185658a1c9d2272a2868919b4234f9b358a1c9d22729aa26a48d366a64a972a583518a0c08a0d3627f3528d3264a627b63b8d2e63e6277021834d89cc08689bca920d5626b01a80a5899c9d2275864d898c8ea68f625f18185fa17b96712c1cb06049625b1208569895c62a1849695894c60e677624f193864a11c8569892c06e0cc624727489ca34ea2433538d466cf623f02180317abc24e0295d6b16982693ecc5a23ec5c6b5e797961f497913cfca963cf42ff01082fd704c92632a454315083960e49c69150dd6a0e89c1114fc542225853d2d5cafa7ab477b2469f21156cb4233e44971ae87d61e842572338d123458a96125855a0d74083020825688746cf2d586ce1ed469b26b87421f88b261a6877943bcd2a43b470f1c38a6201686ad88ec8ea1f589e188dc8ea26489e131ecc262ab8c7921fcfc23f18ec27f2879e21f89e107bc90e03381ee09762330799c5588bcbce13a622b0168a621c386a9889c31a1899db1888c1e621a621f01480f9802c3ea7615d7b7539c9a1099d797d1df4631f4aff2bf83f979bc9a224089f13e3cc223e34f4b26389e129fccba3c946c7059803119bc66e29f86c63d28ab507ee1f279b8c8e0a09bf207e822e802621b2088ae21c8621734a8cb631da02633c4a9f2418a9d449cb421ae872e4498d01835e1f28356213709824273f60d7835872787c82ba6fc822e1c9620f8088801882c1420538031881c28a0a1a20303480be00c61ff20281a5068c0e606861fb3bf8df587dc42274c471b039871987cc28e08982b187bc8220694fb70a38fb587acc761588ce9879cd923d261e31cb87a5877c9763465c0f08b9c0d876c1566fc61cb269a1c9875c8e223d95913e1cf8631f5ed32699ed1207c91220789f9874ce9a22661cf2c38ce1872c81227d4d9b18283ea783448f0fd8402) (ReplayFast.packedGroup 6 0x3658d8d06fc2c206f58db313863634852133138636867520b18185fe6364c17057a37106fcc16676921248293fa7be9a4a9159a8606fa43e6a841bf1a1899620b827608188fe2718c2206f61a3356a1a18c0cbea80e62a73138d11305c8fe26a8c168a9a302091a43e002a44e2c6a2466a299ce187a43a7d68c498a9cc1623f89aa8a9a43e8c0d3c64fb8bea002882e2678b1a90e981e3ea872e3b793ea213a3021a193e18a9cc16913a2a64f193fe91693ed8a9cc1623f9efa8cca2a6002633367399de8fe99c18a9e43a3e58faa7e48ede8cc8bea8a99a898ccc99e7eb9a8a80e9a4d305c74e917859e1639f3279b890226aa332915933a4e98bb62eb8c15917e2ea2f59e6e26788fe356a4567eb93fd916c7561878fba31264572099f31913ccb632e99dd90fcd5a3e663b3309858231d4ed706e81fe573a3d22fa8ed50b8e43e0b8955a90b957a53995e209d8cba8e6a43a5438f963eb8dc680d8e4a39e85da17583e6137a3b254d8c26160820e15286660a9831612c812a2d884a58ecc6368ec8576165a44e15763b318d866612c84c22d8a3b252d643f0b894e60b8955a55e95e68b78fba7db95e290ec99e8e963f318185f666e5bfb17aa4390b8c2c20b84e032fa8cdd0fbd75e12e89850b8c2e26a4a45a6748cba1639962091800a9158b1a3eea24669f81fe0fb8be718da3f10fbe43e43b9a950b8da926fe99626748c2626791fa47c820623f827632e860e0028b1a8e9a1ea3e58fa22f58bea2f98bda371a0363928f0269f82a615285da3bd81fe2a083ee7bf8d7a6908e022ab82e16feda926fea4596ffcb623485bfb0029a9267493f29158fba3728cba09d899e08189c62c6a3a63e58faa392a4620a98c4a176812a6a583e618da45e3bb9bfe6fe8b762e984a9918da926748cba09d899e27185de910a45e3bb882e90d81fe8fc645f1ca872e69b815e8f1645b674827690998ee002a39b32e899e8e6645732e899e7db8f5a00264532c684ba8de601b32fa01a8b7644f0cd94b5912c7fe057819d911cec23b6644390f99d21819a2590fc5ea1879a9590ec5f665063c72d7a3c58fccb628fc643769f85ea68464330b0955990bd57a17a9559909e42617f85ea633642790999d190adb7e002642718598ed2c1cb065e7641f2898a36314a369893ca3628b867e89363b726797e68ed89851d5c9c609d8cba1d561ef038a1ed852c9c64f6a41e50d4063018a1497c1c6a61a89f060168a620f864231a19555907c27632f872e8068c49906d3ce90694013bcce8a3bc641b2aba41506fccbe1878c4a3ee8fbe7af81bd905cc2232f861e824485b1fc8859904c1fe7bf46d31b488d1903c34e0d480922a6494b2409f167f78949902c70a3d486a9901cafa100640323897418ffc8aa22b85650cfc8ae22a856a8b0833d8abccb68ab63fb308a2fd8fdcc4e200581f32ea19660762af8ab90ed8fccc4e8d48d21865c9c686563ef23888f66ae63eb2679c7a31d8b1a3dd875662463e71cb87d22d0887e33f63e32be83f98f7dfca8f563db571a3d71f48f498f4c6e65d095cd71edc7a31d63cf26c95098f2e3ca187862e63363cb689861664a63c71ff87bd1cddefe1cd63ab0faa3a9260c9b226063c32d9815e1ef63bf67a8aae5e163bb2ab89961a1a09d8edccb643b8b1a8ab433f0cf8031809e02643b487726c887584ae12a0f863b30cd84a18ebc7523b7884d8e6e3a60faa3998eace4a17663a732e8f5984ae12a03c63a30a181b58e7c7da4ea639b80a85d9837cbea83797418e5c61e3e35db72fa8b1a76d63937de9f118e3c15a5fe638b24895f58e1c6ca1d247577db9ebe26788e22fa884e1d5a32d732c7da1a19cca2784bdf2c68cd91d5c75633547377c188751cccbd65d346c30fa85d906fe06a07081be8cb8e8a21387321cd86c21af8bee2f78d758e0c1e68d68f52097594f17d85ea653625f89796925ac637f2f58bea8ba95318dec6667e08cd97dcc9121fa9f718ddc8fe1668c7d71ec5623354acf0bc9c792b0cac22b39fe18dcc7f62d989ee22987c18dbcc26308996d8c6c1e28c6636b19e8836234430f0c383e11d8dcda7a187627a3609f238a09d8d9d1320b2909d8d8d0960b291098d7d70e0b29b2111ec47a11c8d218d6dbf62439fde8c5635722788ba09860fb22aa0f98d4c95e25f829d8b0c2f60bb85692e3c4d20678b8e12a5d0f743884a790604f229a04d6f2c0e28b09bc95a4c5ea5a4634f0789bf626c890e8c58a721aa8f528d2c51a09663475db84c26086343513a33f0b293298ced31e8cdc2ca50e633320689ed8cbc82e2658ea108ac8f626786862fa80b708a86f102cc0b200080b575ac22275a4c7331c8882320632b7e4a2dd827e09e320619709da19507bdbf68c581ee7f7632708880de16b8269891c8e2891632316ea1598c7d0de4388031032c21e032825d8c6c0ea84e63170798f358c4c5ee8c1630f30886067ce630b181a30533ac99e23b89e23c59f6e2fa8ce98c1cc222658bea)) (q (ReplayFast.packedGroup 6 0x88c890e0799bf60a282861a7803243ca165856c6ba20b8f85852e0b231c600f2669fb9800c1e60975f9b26987de8bca05d7e0c9927dcc8ee86a58db2d898d97c5cd5a7b45be72678ce2250876d2f2c8222f24edb2098d5a27e42e30b886fa3b6891a079874e6fd89aa27b9f1629ca40a8d24edb3b695d60b886fa26a891a27b88264fb55d70b886fa1d395d61bfa34d575c2e21be89aa24689ee20982e21be912224689aa27b8eda5cd9f7257585824ec55d70a88d5a1fd864a4ec85f65119442500942a4f3899e23d872e575a41a6f985ba4cf5ec76fda35a079805a0964edb0b886fa24689aa27b8eda7b197368db88261fd9f8218a93c6271827632f8cf63ee87568cb872e69d5f8320993fd18ac62a8a54c839118c817b1c2e21be891a26a89ee2099ec61be82e226a891a27b8606265882e1fda30a8525ec73b686fa0b897365cb9ec616093c17b1ceda1be82e25cd9f7223893c23099ec65175f731bf86f97b3c6863205ec78bf94113b6c2e21be8e2f3569121320c8e2265884d1d8c68666a470716585825db46fb1be93f2513899e1c1943a2fa8eda4d08e2e0b8a38a32047071be944e26782e232089224fc87626fd81e68c58bd63b693421c18e2f4ed85f608393d230985967ee8f963e88fae80d8f0239e854a31c837a1994707274822231385a638b87067b34edb0b8a31a3204a6f29b86a1320c6fa50193f20b8944e3b693421658aae320943a2faa3b9320d40623d890e8c58bd67b18c813b6c6fa513940623d8eda50ea2fa4f44edb1be940623d93f20b8874e26c890e079a3168d68bd63d48eda4ed8c261608c767b1cf767dba0024f44edb08885ae09940cb24881e61a580ca6fd86767a347eb13086651bec2e21fa86fa3b685768034edb0b881e20b89f9a038892209782227e088e28c88eda5f899b668898a2130a37239b8f028208aa63c24edb2fa899623882e224880e209782228139bfa3b68c267b1868220887153b6e3466088b1a8de46fb1fa82e27dc86fa15d85963b681e28564edb8fb97d65eb97e28be97851bec2e2078a3ee0b88eda8c18bea8c89ac25f8868662884c21be8e6e688a37317a86651becaae3c0a0a28208c7e66d888e16986f98c1c2e27e0db228c898925f584c2684a43690e9e7b7e086653b6e3ee0b88eda79e6163309a1e93b6c2e28c8a1626b08eda688616385899ea61997ae17a8b1a130a379858c9961a1a2fa8efa09d79ee3ee6c89aba8c898925f58b1a2ab8cda1588c813b6c9968be868679e97e11fac2e22719a92078a3225e787ea248a13257d85766588c26146a3166749a7e09d8cba2388bea8fa47eb078899e1d39a428d3a3ee2ab9a7e2fa868621387ea8278eda22385763a686fb85886f98c0c4c282a601b13093417c1c5ae8565e8f7b2a2311d8cc5635882e27c19e8e806a3021d8944e514a30a50e476307889220a888223c295f68fca1ee1348b9e19387618c0dac26b1a30a6ae601b0b88c563589f067a3890e8c59f722f59f9a5139452267a30d7e6c90e8c581e6146a1317a3c2a26a493f26a59a4224881e257d8f0a658800a87b862a2c684d22e7864e7a35f070b886d67c19f727e69a2223d82e22679a26308860643b8cb63ee8fbe7af9f6e3c08f5a806a30250e601b078a3226248bea8064f5b2678f59806cc76165a3b57e6c2e207885ea7e6a2de3f28e7a806944e8c898a25f8a0c31308596199601b8b78fba7db899e8c4a3a662460032679fb97e6c8f66cfa2fa6c95f731d3a34d7c1c6d61d39a924fc9a962678c22078a34e8c89a7e5e78bea1a18aae1fa5e7b2aba09d4cce00211847eb23893310b8c7ea0b855d72718276806520b265a0c11fac1be04187ea4bd4eaf2d987bd1fac7ea04181be7be959e7dc89aa27182a21d3a43e3e6882657ca45627b860657588a620b89961a1956209d8eae80685761658c661ca872e52f95c61358c161ed9f061938b8279e4eaf265882e90f95f218189aa27182768b7a01a3f2872e39e95c6305951653b8d9712e86651fac10606f9efa56788f67dca43e57ca45657589961a1884e3b381337e4a2de55841071bf810504bc60643b41271ae9f61041c99e7dc81be48287ea8759f9a4ba92de4b986862fa872e1ae87ce041884e08a8ece3b68aae3ad8e9a3ab87a21bd876e04b813200d8b1a0498d960295f9b90fa45a17aa3fa8aba3062c694e11fac7ea8dc520b2679f7206f89aa868a372875920a4ba92fa4b786862fa860643b9f9a213645f8bd8cd9482c9aa305a1a206f9209916d5568c295658abe1d68ab63fb875899e32e8ce23e59f928b7a2af568a2fa576520b875920a2c694d6533a2fa538520b267a3fa55595664828bea8ab63fb267827617a8cba3388f967e4a2de53ca39a54663732679f7206fa4564be860643b8fba7dba2ea2f59fba4b55f7306f92da76dc1be7be956a23d9582267a43e561a45655d86862fa884e7d78fa276d80091facd5a79b46b31fa86ca24486b27dc633329b8a5e1c44d97) (ReplayFast.packedGroup 6 0x498c2c66904ed70418a2326786fa0b185d755a87da2788f167db800a90e9545041c2ca0b080be04185d64bd891a26a82e227b880e50845d704180be0b289c626a82e27be85d6078891a1de97368c889ee5f092626aa8b0666587fa1658aae23d9aea309820e8569ad9175c1060b282e202f82c2422908656d9562204827617a94ee0e281d607d85d657c8cbe8b78fba80f85da0fa9516134887b06781a6050807e00c45d790f810504bc4de0c58569041c0be0b082ca0a8a342575929e4a995e26bd81e2859a3228459a228d798a25f8828a0a185ea238859613090f2199825a8138e6e1698f0266d935a8209ac22a98922202872102fc12e02f82ca26a82e2041891a86397364f289ed041c2ca0b8812e02f81060b092e28baa29686a92e90bec8e2866412f0418cee02fa45604b8fca39e8fc63748fbe3c08fba7afa03e32d860630882c20b282a27be972e87582fa06e887a204a1ca8afa2f255594e209d85d6176864a61383e60fa820e54282a604a8b8d175d72e0b0955609d88125389f2207d81d6288857616594b217585da13584de0fa819e0cf81425424a237be89aa204a1d656481ba31fa0f22ab955653894b209d85da8dc85a210284061479c8d21ec2e28c195aa26688550bec2ca02f972e041a4560b082fa0e2defa26aa456204a1ca845897a807877e2c98ba61ab805a06942fb0b8a30686a95a902fc10604b8fca39e82c20b282a202fa25640290060b8941a4f4936e031934216584c28dc40bf315810633b8d6204b8fba7db9ebe18182c20b282a228880be0be8ed68c8a1168af8706192828a0a1887a79a9f3e144a16643c9d768e2838a71b4a2306e81e207f95ce266a3d10bec2ca0b88c560418cee358812e3f28e7a18180be16982227c1825a83e80ce02ea2c20bea1168af9ec90bed87a83097b902fc2ca0b8812e3f28e7a3eea03e32d86060b0907641e95ae6dfa116288a43209c866617685960fa94b654384ca02f9cbe7b284120c29d4d041c1065cc891a0be82ca26a82e227b972e86293cb4eb93ca6fe9416852c8e22668bea8ec85627ee5bfb0789bf65d3a34e1c2a3494d6c8f64d65abb176812a0c583e6129573304182fa0b282a207882e26ae93b64029006506858217d936e0319342130866639b8f025cca33a2388e055ccd74e2a78bd650188f683340c726d81e216e825a07a80c65cc5abb04181e20be82ca0a8a3223b5a1168af828a0a1a2fe21ec2ca1c1a11609c9bfa0a8a14a1998e666ae8dc624880e2202825e066820221e5abb8fb8e6a39b9f6e3c0a38a6ae899a2fa9fba83399416aee3ee66a935a6ae614b5d3a1662a78bd68d8922e1658aae85262ff12c9f3e43c88160695f3f8d884c28d94ed7078a3220b897ba663925661e859617d84c21998e6e3c08b066b888e22faa0cd2c1c0ca8d341070be8b060b081068fc8b0626a82c23b588127c89f32235a43e576a2fe559584f26a951e8df984e54c4ed72c182c290f95b92c1c2c20b292ee54d82e2309858217d95ae5568cba3b59b7e288866639b8f022c195962a786e65738e072faa3b12c1d07a41d88f631f8aae8db4a2341e9076130a36d0bee3fa5cd82ca8fea0ba0a882fa8ce94522668bea4f4936e09d85ea32e9fba3e58e4a7cf85da0fa93910bec2ca0b8a3fa08885a6078a0fa8b0825a2c180ce02e82fa4ab9c526be42fb169825a02e80ce7c182ca0b8822283ea2c2027a0ba315a3468d6859609d85ea32e86663998e6e3928e067cf85d6137856a0c583560e98a0e28882fa30685298fee3fa0b08106900a3f38fc92f98bacbd62faa2ea4ba6403900a3f9564d54a8bf95918c1cbd62faa2ea8c163fb2c182c20b295e64bb907641e82e290b955a56b827632e8ed68d49b7e636950e0fa85da80f8e6a19985968dbe20652d4ed707f8ed626695cd2c1cb065cd8b0616982ca8fe81ea0789f060969006031a36d8fecb060b2a3fa902d7e613098a58fec2ca078a34613084be2f9980d2c1c2c22c1a3fa2c1a4030b0a43e915810626a9efa576a1d656e8bea204984e55963fb4be81068fcdf164b84b070b082ca579a3f22c185a26df84ba54386362f98336142855d8fcc4c26df63eb00f83018f1d4425038686508577716585825dd416b05a877d8efc4ba4e663b78f189763c341eb03681ea09663ab2049f317cfc6366369f3e32c84de175638b5e197d6266a37b2fa9fb98dbc2e24029c52506635b46f9c5267f63471698222313a2c22f9a35a909a3462fa899a5e1827632e9fba3e5a3aa261635b169825a45a975e0b880da0319c52643634782e97d68c894396d9db6615958b717f98b5881c816881630f205819d8c2c5d613785291f9c7421f98785827c6822a9a09d7d2c5a67d2630757595a9881c4d6845a20606962ff2fa984d022c08a05d4c831a18c827ea62fb8688b5e1fd895a25787b62318d117eac7ce7ea62f3266a40187fc0e287f62972039f3186ac99a8c3584f266882e7ee8f963eaa1963b7872a6136167)))) (q (q (q (ReplayFast.packedGroup 6 0xb89a610e2c1be04180c25609a92243920e48589b2859a316032a3826988bd66929ec6088898e1f685761a69969030c4461d586fa2388bea266844606f8106030a43e561838a06ea1b65d046fb11186fa1d5c77a03046fb11181be04195768ea80c1111c1be04180c2111972e55b46cf1ae87ce1bd46971d281463ab86ce2318356193856d111c0c227682e10a1c20e188a01506fc1060b181be6a482868728d5a06f81060b19a920a19f222409a8620b844669288a623f82066a899da30889c609d861e32f8c4a3ef8fc63a28dd21ae82a669d812a7b5428704181be0b19a9208e9db669841bf03081be7c5844620988fe0818106271a44e1be882e2668bea1d58c220a18cf633c862e1878b2e63199c27e684d21a54757266882e7c5810691399de0e281ba5d08f6a89146fb7c888a67c588267cc9a8a6738c2209d861e33d8fc637482a604a9ed60679a6a134813663a428726688fe1d541bf04182c603088267cc86fa26688fe08e828632ea43e06f8c221878cf61d5cfba3ef9ebe3c0a0dd1bec2e269546db3458d122d886411a5dd5a1ae99c906fc1be699428776d99c5030c1060a186fa0309a5a47d91fe8599a7e2388bea26681e2845897a1a546d326da116096869e25e80ce2869b4d1a7e03284545d71f59ad50a1c5d603081060a8899223b81e2845a2be25e82862fa869726d8816807877e2c3868291742871a581e284582860a2897a00291ea43c825a169995e6738816807819a0698b561348ba663a86423664697078a3225d3a0ba8598bd646091a243e8c261628a7d175c0c204185d626488ee078a3221a78bea1a591da47799c65e48cba3378faa3e89fca3c089e283387ca65585a657da3a284c825a2299a3643c87d61d29a511a5cbea078800a26488ee2c69cca1a58cea67087ca24880e284ca04e1c5872215da09d1a7c1e2002a32226488ee6739a565e6a3a63ea8fa27f28f0227887da68f8f0a2488aa67d2a082657469b3099f71175d74e2f581e62c1a34e82e91a284c918232e85763de454f26d897a1539ec90d2dfca88e430f0398ae21c684d60c340c31a7834a04180c2415905a551957a55b8cba1a681fe17584ee4f2469b55b957a23b954632e86d1175c9b6264905a41581fe2a7a1168d4956a25e97323388faa7f2a23688e87ca55c87861a686ce2c88a3a30184f5030c69e0d281061be88ee267954609d869655d80c254884ee00285d618394a68e9a39a0398faa53f9fca13289e221687d255c469723b899e20b8bea1d58f166e0800a2c6a3a6607a3ae3ea40c3551905a41588ee267883207fa3a200285d68e99efe1a589063ea8fa22f59fca3c089e21f287d255c86ca1d28f4e00ca0f60308c1e84d87ed1a7c34a21781061a782c66749a7e32e899a2fa8cde3ea8ede091a2f11a7c59e04181fe0b19a5a47d91fe564434b1b6834a041880a551957a55b8cba23b869e1b4d576613956a2fa899223ba2b633781ba3ea8a227f287ca88d469f55b89b6264905a415883207f8f3621a8a9e8458bd61a7956a259828a7b28cde3c98faa3078c267f2952288e8f4e1b49571202c6da0d281061be88ee267880a55d95d62fa9cca55a480b5518cba1be88ee26781fe3cd8bd600285d62c6a3a671e8f96842888a561a1961ca872e27395711b6c34a041885e24a82c649888fe08189c620299d2696996269f9a4232e8bea1b681ba3b5526324a810607f8f362f599d2658800a09d8cba1839eaa3dc8f76148851a3929f6e1768cda105841a723492b04182c624a92615cccb0e807526323f99d26969a7e32e882e2668bea3b581ba8bc9b763dacece2c3a1961caa01d3b5cbea2668816288492b0b188fe041883207f89b28b58f3621a9a5a47d8a9e845869e49889660a29eca3d3851a1438c4e3da8569202c2c669699d26589a7e2028cba309899a2faa0f206e8a210d2ced6315834a24a88d60419732613d54655e956e55d8cba264880a2fa8a2206ea2b5288c9b6288a1155ccced6315834a24a88d604195d71be899e551957620b8bea1d58f763c58c766e08c221f4800a56195722c689ce1ca981d3b5cc560d2892a23581062178ed606e82c669699d269f89b62028cba20b899a2faa2f26dd8ece2c3a1961ca87853b5c2c669699d269f89b6845880a32e899a2fa8a2325e877e33786828bd485f0b186f90d2c10624188d60d28ed62888c56415905a551956e548827632e8c26083885d288c20623589060d28ed60418c560b19a5a47d91fe674996209d8cba309885f183a04213781fe845897a26c8816881877e172885e82d45d726785d50d2c1fe24188d6041834a288926255a9056416954655b95869058aae4f2e2065295263041926207f81064f2a2be0b191f66749a969058aae564e2065e7434b07f890623581063b5959255ba1168afa3524158349564c1fe04193ca845a2be8d482c647d834b25e89b222a88a6205a01e1df8b262c8869e21784f628e9eca7ed834a3448b9a2a853cb0b19a59) (ReplayFast.packedGroup 6 0x3b0931e24c92ea086a0b65fe87ca20387f604a86fe505942a7f9940124cd3b217887e250f85828538fca39e866612c80be4c78fbe3c08fba7db8fc62708c26098820a23f8ef62a9936a12ea43a4e394161bfa18a203940222b8c8e5fe849e05c8bbe50a8b0e1ae911a24c8d851f8dee2098e07e50e899235293b21788cba8ce82ce4ba821a7e981e2098a0925fe88a6235892250f9402160a0de4e38646842866639d9fca278a23a1f6942a1f89415842c4ba4da60df18f8172511942a1f59c6d81fd43a15d93b20b392ea17085ba4cfa33a35285e27e9a0de19984be4e3a07e18f9445837c21a5fe812a7e985e23998e127e49f56511863e4e384be0c6845a0fa9369830ccba85a8cdd82dc91a3e7609f086a0930789fb31709fb181fd43a8ce82ce4ba821a5fe9fa64ec85fa34f899232d8cee50f8d6223b858271b86fa1f28aa6191a04f11f849e2f147a71e98f11810c232323603344882c24ba58436108d2171ecb2628e494b2688f522524caf08c82b1288c61a2884b0b1f48f4a71e8f11200cc36200483b20d883a25a896e2c24a6329886ad27ec91a27e409332b835a02488d1805e2ce7f5d1fe4a98d464a55f837e09fd66488d4663b5fd73528d4263c5f8364b992635398f57bbcd427e05ec73539f3d600cd4602f57ef007801203b57cf2f382e55efca5601183015ecca460c0573b14c9eed586c36a0c0534725f82bd446cd326144b074d1911a5f78b0652e97a27be97b20b0961a1fe97ce60097be1f3872e1ae89aa3e6882635697ea34989ee5fb88ae32d97fa323812a05585de1e8973a5d8580344697de2c194ba5e882c258687fa5f39efa5ec86ba70782822049f22872a11622b8d2688797fa32381a604a815617797627c58ba65fa97ee8078b4232d872a1eb973b5ce8559446cb0652e82ce5e84b0744697de2c1961a0b297a12c1d34644697de5e88b0660097cd446d72e4d151177af9ec50a3c28e0ab4b0744691160b394ba0a08b06086a3927de97da5fe97b2845898a236812a1f597be1cb86868b48eba3ad8eaa7af8f121db884e88e8cd25fa58037f593461fe97de0b3a0151fec7fa600601785194b97f5c15a4d14b072c19116446a1664d15fc7098a17a0964b074458b0507bc90e032a16607b5f8b4b282c24c041c706a81c57dac00a0b3936d7d1e2564b65f3f23b9f450fbc3ee12f84c26035eef37e8dc28928a060b95ed73ea9fca6e0411304483f57b1dfbe6b45e9b09d820e18382a576dc07e03c801205e43d714483d575ac90e7f14f7327582823dc47a73ad9f921e94c7723f859a31d4ca32498ca1757dd3e757837a7475d5b0a09bf12c0cb020fe5c7b26f898e84b5c6f30b8d3e823580734e80c10a1cc2616282851e9c7aa1e9888e7bb5803056a2e225689621ee97ff23282ad38eccfe5ce87ad320c21a0ae4c434d398022099f3260298162fa9c6e6068d5a3b689f638e88a622a895a25797fe3108d126018b2e3205c6f7cc980a00298168c497f56fec8267d35b772458d5627c583b30d8d5260e5b4f17b97f56d0c0860ed83556ccc91635596312b4c22230f85b68b04ac72b48ac67f8594f6538d3e3529b31653da8634b9a8962dd94e34b8d4a693584f6138d4a62d41bf06fa25d31ec8f631e4ae32368ae16b6c8ee8fb5ad3237a1b9449c7ce4495aab270a185694e1222004bd32298bd129cc70e01686ae29c8ca5653da4a34f9ad162dda9a34f9b41615cb626e1585332d8ce1613da9e34b9a99611c5863c1581f7a69f9d5d0c90a7f547f318b8559041c7f204155d7168830d564e28612b53cb1fca385498c5a20f851db18599353e1c62e43b4f7b2f799c53dcc8366144f6b3488b763454f472d78e813b5c9927cd4eaf166951d2b8c98a21347132b887113a0c7426154cf71d09f8933cce823d14ceb075a3a1123c48e12847e31d087e26114c431ff98451b2c6ca1a74c073c7a23911ec63611e856d259c9663ee41eb16e81e909bc26e0a94b57263a3e529fc12a2cb868a69b4a2332f86f9286cebe82886cd271cc42345496780f85d924ac7da637486b2f5a3b1218c5821669535217c686573485b1f2819d202c05e21847ef17d98b51becc22824469b2eb819d1a5e422553438b06581a604a87ca1e841bf181994d068c4d606841071b2a2ed030c106030869665a838a6a188e220b81be560869a69286fa5e98757078a3211becc2608389c64d6858a2ab8f723e1a0361ad86ba0a19a7663d869f0578b661a2469b06f810603095821a5996a309838a6a188e2078a31a84c8f0a5e985762a9a08287b8f72134a0360a198f51a5c0c2041838a06f95820a8869a246a3265e99a861de9a62088920e48588263b689ee256869e6928aae1699d6a7d2809e03380ba06e81d200c9f6a1a587ce69d469f0389d691a6c1be04180c2560838a6a19a921a69a4a26288e2483921607885a68c8869e09697a6698809e2ab87da1a1a07e278469b038892275a438b06f810603095820e289da1de8447)) (q (ReplayFast.packedGroup 6 0xe9c97e0ac407b023893a249800a01e825353b8d4a539407b7f9898624e9f8a349808e6e5800a12f890a2478c9623588ae22985766168d4a608986662485f208280a226682c27da96420a097fa056983204aa282621807a3888dbe3a7825206ea116603987901ec6ba26f80a2082831a44b913644e913230d84661168b2e2cf8b360fca1562a89fe228f807a09481ba8d4407b20b831a36b8db236ea03601e8ee67af8e0a14f8c2a0e984e235d804e011a0697e2cc427fe981576dc2ca592493b0239b96349893a0028d4a02385c273ac2ce53b493b44c913a73a851a24e5ceb44e91322d28b527f084fe3b25c4301786a56e5cd265f19f7602357c75f180096b7c2ca59353670b3800917fc97e81e408f0239b95140c3528a0834e289800e1c9408f0239fe63499122172408f0029ade349a032023863a7c591227e2408f7f98986349a03248489da31084be313a3f63458b5e257808e80985fe804817e136936673a408f3138d1625789ea25fa3f62d7898648489da31084be08ca0120af84da0239db63cf85721409c42179935580ce03234c8d3a62a603362b8d4662c60275918d465925fe77f98db68095fe78098d267f9800a3518f9a4dd5fe77f9a02716fa02662798a23518009809c5be7fe999a0025ffb35280097f9d3727c5cd263e65f0f26a89f57adcb4653a5b970029adf6669aaf3528d46627599b6288d4e62a585b0b398a15f1db963528d32629573b5ce87d6826573b61987d261654270b394f1398c2ca5914d9f19594e52d1c2c2591413b2a1879604e8b463988d9d49ac1aa5ce432f2a0832d2aec05686440af2aea1e602b45c703785c5079db0635181e66bb98025be9eb649a97c66be526b7ad81e66bb98025be821a5fe899a2fa8d4649b926a509a3920569aae6b7a23a3c59f6e6665eb760096fa0a095ba0b39afa26a9fbe0799aee2fa8d468bc9f5e3e8999b8039a05079c1e66be9f322099425079d8025be82ce56e890e079a1727d457c724681e27d497c66be82ce0b295ba5be94267e9a14605585a619157c76c19a0615d9eb66c088e22faa00e7db8f768ec8c7266685a25f18aae1bf9aad7adc5c256e82c25be89aa849408b11d8089700dc026b45e4f847897e7fe4e970558e95171c926171438b1ae872e0e24efb2d08ef91e9c7a66e05dab2508931171c5c609a4ecb30d9da924ecc3635487e2326449734d88ee1f58eca1258eb63b08f123f089e224e8c493b2c8ee308894224da08d0e9c31a0e94e273898ec9755d7fa275802600aa41e8b9817974acbea308a119700cece3ad9fa9694e1de69457433049741511d4463995b4f24985c2099581b32e882e2fa8eee3eaa00d604c6ba04a8eba1e8580f1a186cd595cd3e1808b55594c68679354477e485593cdc1fe3cd544326ca0ed50fc91e83d416726387d2059543b26d82827de829d50ac61a2d08cbe340541724787211e3dd5676c836678942f70bd82ee157432f1e3832d500c63e05c8d2225d897e1f188ca0af53ef2668bea811421708581d27ec53cf8b2921d1dcc5be1dc45f717d85ea65153b37afa2f14e3d3be60093094dac63e7e9534f4c482e24f9533f078a1391fbc7ee4cf967217996514cfc5e217c9655490c9d2490531f0a090b642c9ec94bac68669147ef17a87ed0c1c10a10a8a4e0c150031069d293ffca568fa4ef7631965a18398b9393c2220868641310d80e31089a639394c68629ed27c59ee62408d26002981a604980a605859a30882fa6d3a025310cc427b89811393c91a26a89ee209934d33ccb022bf8d112e1cb8a1f846eb2e187e119ac03a29086ea212866a33c8ab9347c22215940bf02f93ed1ece0ea33946c718681ce393a16d098c8ea1f6a43a7ad8f49077dc029039dc9073ccba1b041672d0872e21f855902fd44202f93ce098943a1ec94462648d4a0b2931e08c8ef64e386024008ffe0b392ea5fe816650fa2de3f18fca7f28e7a33a81e216995f6096a10a248807e1999402165a23a4cf942a07a86c5059d44202f93ce098943a1ec94462648d4a0b2931e08c97fa0b392ea3bd938e1808cb64008ffe30f85b67ba8d1e07781ce01f8032059942a1568fba3f19f6e7f2981e88e94013bdc0be8ce87b202f943a5108d4a8b98ef52b9df1e25fa11d1ecc7b24c7944202f828284782624f3493322387ad1ece33602fc0be34987b280c931d02fd44202f893251140bf4f387b24c78cee02f8ae650f89160b095f64ba4ae71ec98024c7493351087b24c79b32600943d1ecdee250f87b25108d4624c8ae63bdc0be4f34ae71bf940226a8d5a7c5a1a258c89f6505942a22b87ca1ae872e2b949337b8943e5108d461ec93b23ae8ec27db8fc217494467c594164f3a43a4da47b37b8943e08c82828b98c8e847938e17794464f3a2de34e8fca39e97364ba859a8428665023c91a08c89ca313863a847949a3209f0e25c89ee23487b2023409702583551f8ce7e3319b8502fd3b21f8943e09885e2511a14e3f080be) (ReplayFast.packedGroup 6 0x3be89d636d92c24229bd24679f563f19fca46486766e09bf64a34efb3528db63be908a41ac21a8b24efb34f89d636d90926f4821a7e997fa19181564084db70b38efa36d906a21b928941acefa36d906a4a9527f08c802a009a2e649ec17a5fe506b3be8a2e2898c6241a8db60a08d2619d802a0098d324ab8c3604083fe843916a0d7900a8af925a479927648c51e71cb86ba1f386862868b2e6e1895e4458eba1e8844a1159d89286c6862399c027ea8242286471f19d867a2478ada6f59f9e1c785be6f7519331887d61f29bd648e506b3be8d263fe8d4a0b09f764344ffb0b090e13becefa0b082ce3f59bfa4344efb28d906a28b8cce3dc89aa4648c6241a8a3628b8ffa3338f7226c89aa8b189b632e85ee0b3928a496882e49e919a08c94d624792321ae87ce47997fa04a8ef949ec9be46c86ba48c900a49dc8226f54ffb41a8a2e28d82c24388cce3dc89aa3fe52731e882327d951e70b3916a8b9919946cc20a8609f55464c2ce4ab506b0b0906a0b39b32434506b41a9b320b39191430cc364305193843919941adb3215f85e241a82ce402913a30da2be496a43a3eb8e7a19984ba45a90c3354810141adb323fec2ce4a94c633fe928249d8c626cc9279318cffa4a092765928c6241a91e619d859a49c90c246c927e8439192309a26653b4ffb3fe927d49ccc6241a82c24794ffb49d964a318906a479937649c97c63e58fa27e48f021749746464927a30f89163fe57c74dd9272266964a7cd8bea49e9ee249d537719da26649d4ffb4dd8ff949dcc6241a927647957471668c220be56532428c3e8da564b318906a479964a49dc2ce49d564b47989aa592928234e9ee649e564b4799b3249e8d4649f4ffb0b090c1318cc6249da0b62098ff953bd2723ddc2fa2fa8f767dba00d318d27e318927a19d9bf649c91e62fa98024309fa617794ee4fb928153bd1e660090c284391b24648cba30985823c94c634798c624a0a2ca08694ed318d27e24991e6318919230f937653b4c6332d86766fd927226288da479867e17e9c6e1f28ffa318936553bc2ca4304e0b304890e38254d730f937727582328da53671f29bee489535f03581a5452d14a1078412776514b72d84067294aef7239ca21059ccd1cfd92a1799a251bbc6ee6139b391bbe2426a88d426a5413b2bb813902cc6ee02c46bf1ae86be1cf514772c9c8e1019ca144ddc420a7512f1ae86861cb86ce81c87a13a3c6ba87486cd35ec1f25d1489b26f838b1ae882e1a18ee62268e8e3b08389253c72e25342df0b78a8635e4b570e19dad171c21a17146271898b553a7cfc23b09fa938ec57e16094e933dc17233d4dbb0da9e3136cc68679445b330f8ade16c8ca9288cdba53b8a224d998a1288cdb262a8dae23d86d63a7982a44b964a60d823236e94ee01e82828b9a10e26a8c8e5fe800a60598b2177812a1668c228b793762888fc28e38aae3b0988e6d589861ae9faa38e882613598821ca9f32845816a01481a544bcdba44b94ed3a7cdba53b8e9e592912f0b08009449cd5a8be4e9f36e94ee0828e9e6288db262a8c264dd8db262a8dae23d87fa62389be1ae9ffe625882e3618fc60028db262aa43e62ca2de60d4e9f36e936653b4dbb36e9375382c1f221c4dbb36e800911ecc4e11e9b41320c63e0558c8136fc1f25d04dbb452914603298965cb98a20b2964a086a392851a38e50e87567df986e04a988e620898681d98a9032c0ca859a34d36cdbfa4dd4daf1bf8dae82d88264d74daf1bf8dae90f935d36bc6fe535800a01e98720b096364d789aa6fe882661a9f3227b986e16688fe61888ae3249d2935dc63e8764c972388bea8584c8b7ff94e10e2c6ce02783891bacc2e189912501ec07a3498f9a1ba4c3b18ea3f51bac00a1ba9372351937528fdc4207682591e0c2ee0ba83d11bacdb601e40b723786861f386ba02d446f11b81110efc3be89c45ff30e8abe32a4253082984501ec07a5f1408f1a19e2901ec252023800a66685fe3498c3601e9f9e61b91464528c9e32886ea1f88ade2e194ee2d78b622618592623981612f878117fc08e002999a01e914645285fe3228f311e0c7d678b45ff0238252002999a3498c3601e9c1273a453f0b394e9094d8a2023c08e7fe807a34985fe3278ade261807a34985fe818891e3278c367ca853e0948c4244e91321f88b5e1ba8b8a2dc98861e084be0024783539986626180a26248a3e1c3878261e973a5944a3f7128cd2711493b30d891e2b18ca917fc5fe3498b5285585268d4438f76f838e76645ff44e91323498c0e7f8a1562d29fc114fc08e7fe84e344e91323cb44671f59db9094dffa094807a349913244e8b620238c361f89c11094dffa09483f390a9641094cd262d8863e04085fe346408f6ab800901ecd260239b9630d807a094800a04083f235296421709b7d0fccc360409db6628425336d808d01ec08e6e59b32023807a16d800a094985a023807a16d800a0948d266e58d4a2b98655))) (q (q (ReplayFast.packedGroup 6 0x3338f7260090be43aa312432481f26a8a3628b8cce3dca29e203a0b6207908a420980240a481f40582c243890ea20790c91e8ded226a89ca0d78c6226f883630687a227d9016351a29e89382c2432827242f89961cb9819306d1223f449f73fe87a326a835e318927e58c89f622b87ca5fe812a40588fa1ae89be30687a224f872e49b918e34e91b1306cec23f0a2de40849fb90f8826272883627e89aa3e6a0b68938d267cc828230690820b090d9306c0c243290e28c490e927ec9ca20d89aa3e6a2be8938d2649780c20a090bd23de2be418481f17b93ed1bcc35e48d822a1d38ff2209a43e8af9f3248f922248ea31248a422b1d3835e318881e08a923648c88ee1bc90ba23d923e8b78fc67f2a3d6488a2be3fc48f70d7923619d923a26482ce843905e3fc918a6fda2be309858248a93662fa9f711bcc0c23fc422b08a86f2318881e23aa3d63c48eb68b4812a1d3835e23d8c1a27ea14636dc2ce4204c1b23aa3d63c48eb68b4812a3c59f6e2638c1a5fea14622ba2d636d8cba3378bea0b3907136dc2ce4224c1b23aa3d63c48eb68b4812a26382ce0b2902a3069cca2fa90e1306c6766fda14603090c923dc22a1bc8c62207835e23aa3d63c59f6e263901e32e8cde4058bd640786762fa86c202f46f3318822a207835e1bc8ff6318835e207822a1bc88f600a802605e874e0b388767568fd20a08e4e0ab48f7318835e1d3881e08a86f223d82ce21d936a3f448f728b89b628d8cce3dc88770b28fd51bcc7d61bca2be49946f332e899288d8f167db8cde8af8bd619d925e2fa92521b0c1fe21d422b08a919d0e2c5e61b0422b0d78c62207874e402929623d838a44485962ab80c243486f27ea8b2e08aa0964ab422b4a591122ab87ce23d86ba08a9e4e4a2919a4d68f823a6a06602780a241e890e086a0011bcd2962ab87ce23d86ba3af8ec23c0a0a23f0a08281986f28b7919a02886864ab949a41ea25a4a24aeb7bc935908acaae08a92a50e2c4d64a580c2434838a7db92a632e8f5a44e438b0a087ce1cb929623d86ba26f8eba3ee9faa1e8a2de2cb812a4ab9e4e0ab919a22b82028b58c260e29289112c7ce1cb86ba7ea844a1e849fb0b290d9207c35e1d3881e3539fd5207e2ce4a5474f1d38fed1c5c0ee1c5474f1d3835e30691fe36d8d5a440920619d801a2898a1600989fa207a1ca79b905a4758aea03e9b8a2ab80a271c4db70d7920630691fe36d8a2e28d919136dd0b67c580c1306c35e4818c623db92ba36d91e64778c1936dc7d236d51df26391de0a09375306d2064878c2232f92ba23ba08e184861a3064f6f0d7874e31892063db90b68b380c13dbd2264759bca41691d6481a2ce3db91ee241c9068b54f6f8afa10e47791861f48f6d489d10248187d6485a2ce88d8f1a3c0935a8439185112c456110844a75f4c1b4618e9645549fb20989f91d3cfee0d78c6219d871a475922647f8db6209920619d8a36285874e1f392167cc91ee6e28c1a2fa9e95489e2be47786761c691d6485a2ce09880093dbdb823c68f023db9215479c0c242d4d573379f6e82f471319d867a244881a1c4471f18e9f1e08c934513ecd5248443ff2369cc90d7d22613e8fee487a2be1c784fa47f8d564169bba13e8c6249d91d630d8d564168a2e00a8a26009a10e0a08d5204091560ff835e477867621b91e647b5227355871e13e8c6232f91fe4168fee23c924242d92724618c2e18490b647f8cee00680264c793764779276489898e4a3a08d4ddc9d620d89b6893528f34b92154a0cc8e7fb97f949cc9d608c94d6594891e47b91d63a591562d0a2be28691dd490cd5613e905a1c782c647f514b4529d4274c840a7244d5735584fa3fb4d571c784fa3558c613b3c31a8024d574858d5636de2be4774d571cb91fe1f486766fd91ee3558d2e4f3821a83490b633491d5355c6766fd91ee236882e32e8b0a09da09e42d471f13e9bfa3fb44fb13e8db61c79bfa3f4471f7b784fb355871e13e8db6318867620d867a41e892649c872e4a092ae490919a4a9900a8348d5260e923244487ce15e928e3349bf64a24cd3267882e1a188de8658ea63b3876e334884d4a3c6766fd928a1a185c279c52831cb892609d89be19d8cbe6fd928a8cb8fba4a985d2888527313e919f496a2be4024d5713e8db6827907a24589d620d89aa0a09632355a24d464ccce26a8f711c7c4fa4348db67b7902913ecc621c7919213e82ca43844fb2648d4a249867628d802e0b28fd66fd90ca467927257d84f9467cfaa7f2a23a6e0919e42e52730068a167ee8bd617081e21d5831214a51931c78db63bec2ca40a471f36d8c623be919241a908a264906a30d867628b802a21b907249c8f123ad8d52040871e41083fe4178fd28af90627eaa2d21a1844a785527388e9b82417919f1f29bd5464cefa36d8c6228b8a364648cba2648cce827909217b82823dc89b226d907241888da1f4872e059a3d671ba08e4108f12412888e18c8eb649c5193) (ReplayFast.packedGroup 6 0x6b800606c83320c98a862a384320728a8a6ef88463618e5a1768cba2fd8d0a6f141cb1a3875a1d98bfe2fe8cba3168c6a3bc405f091884a072405b37c8d926d4805a37d8efe0da883201782e66d2870e1c29bb26128a826f08c662ac42e7010836a01b9ead017db52010836a0b9805b016805e6d29b6e01b836d0b9cdf63bf8df2364896a20c89560b99bb22a08ab61b5816a1a942e720c870e2989b4a1b5806e02a403f00f836a0ca40030da800237f8de60b9832b2938a466ed9bb26d482fe1078b9e6e442e70008dfe379803f58680426d440036e985360da88320b98dc237880027f683326ec89fe586804e00f9baa1c39b49000c36a20c800201b961a5ec9b4a2969bb21c39ba90b9dba614d88b615d88ba0c5856e0da82e60caa24a10d844e6d29b926da818619493a50b9dba614d88b615d88ba0c5856e0da8a061149b9a0b984ea0018326179861625c88ba0ac9675114ca826ec9ba61149bbe14d836a142850e6db9bc22dc97be6ed8df23a18a520c984362e29b91294c83201b9b4a1c39baa6d4876a294436f0db803e092a2a25864d3734d841e109840a74d4d373419c961019ca9341c40e1089c85079c1e66994983165858257f46ef20c898105dcc561bb402b009802a05d46ef1bb8c6e34d8d2a6a44cff237a03933cdaca3529abd335c9b605a4c6f1bb8d3e34e8d326cd41e70799b012dad45634c945928bdaf63519a59289c6428a9864d04eda4a1a19a8501cc072115810a04e49f745189f674f840a74b49f7107841277546b300b86b21ff8fd91acc9f628b8a362898a1645c8b6a45e86b245a915634f802e19e867e1ed8b2e32d8c6e45b9bd6456a2363c49f9233e85ee4534c6f26488ee7e58c1927dcfda1ac916a00b867e19e87ba05690a619d82c627d9fd21f6915d207cbea7b346b300b867a19f87f61ed8b2e449917a2859f4e7cc916e45d91623088d2a32d8c1a2388bea2668fba3ef9ebe7db8f022138cd631b8b0e2a98a6a1ac881d333c7ee3bd4307010830532cc5c28014c6300da26902dc99602d494b2408949314cc4e33c43ff26383fd306cd2a7b04b6b6f8802d2bedbea00b4a6b831802d269c83689349072658d7121fcd2e3b547a3039a21918ac60618a449b1268f3d1dfc18601947177889d521079cc10e3c15604443730e3837275783760e09d450e3c7160e383860e59da51c5dd1e746839e74843730d9837236e46f32be8a69100ca1200484010a4c1120fd82926fc44975c2971a2fa971505ed6ce5b08bea5b2417318f8b6a05c9a525008d0661041032468ed900bc02e34981021bc80c21df402f00b817a04091be46991221e8417b00b91a60b281031bc817a00b905204091be241828226a8f7232c91a6166849684791c68a7917e35191b6309899a154cbea83282f9125c9060a0802e04091be26a8836275a24d05ec906040802e46f8e2e26a8a261bc8c5608689d6246a36a28d8c5227b828208689d6246a36a00a80260ac82ae18c855205e818a850410300b91a621f802e24191a626986f223b8c6219d821a0a09bf67e997fa46d85de04a898a04091aa88e84963c691ce3c0a11e4718e0645f410324186f2315892204086f2315927e1c549fb2d0860233f49a71bc802e35391a5241c02e42b48f718093ed1e8c2c241446f31e888f64029ee21bc48f71e886f200b9bfa46f47a31bc88f61e8802e47391a641a887f0b390511e8cc621e8877e23d890600b8c1a21f8b4245381560b3a146414487f27e87d2263872e21f89a633f965617e914e3a5917d306c02e46949fb34f91a527dd0428349159269c7d2263888222389e23c78f61241c02e46b48f700b90ae0b291a5207d15e1a191591e8e2be1dfc02e3f9474f1d38d3e35292c11d3d21634b921d1c6c67619f8812269877d1bcc02e470437b0c684b675f435f2d09e1d0d6c2ce3f44103038933e6f2402f040802e1d38c620d6835e0de927e21d437b83488ee35382ce0b288f640aa3d68438f128ca90910d7c35a040802e1d3835e0de907a1c6a2be49682c243489d60a0a10e1bc92ad1c6c35e00b837a402435f1e8802d0d6c10200b874e0d7835a1c687a31bfa0d2402471700a8026275821a7e997fa1c5a41d1c6c37a4668862309900a8af925a7f592a6267822a241928908ac22a8de46f34a9883633ba31289389b24a2437b7be86f10d6c10200b874e0d78c621e8835a0b390490d6c5e21608c2623b8d4e19d8a2600982ce3f4871a20888f60d685ca40c898e1f4a3d67cf9dba3ca837a82b47a300b874e0d7802a009892283488760a0821a7e982ae755871718f81791c4cbea35546f319d801a19e802624487122068715158c21a3c8422b15882f9040c35e1d381024a5802e36da0d240541030d7802e7be901500bc74e0d7822a1bc89fa00b810238b8fd20b08fd5040cd5a00a802658c88aa22b810249e402f0d787a2349a29e207901626a8a3628b8cce3dc89da006802e00a802627d92660b8a31d27dc9aa28d8a2e)) (q (ReplayFast.packedGroup 4 0x6ea9bc2329884a31997da0e09b8e8d5804100fc0021449b71000c0026e7851600f404f2e78b8a20e404320d883e0bb808600c897225a80ee0618121001c17631b984e6a340030019b52010804e6d283920009bb25ec8df2364803e6ec9b4a15d88b622e889e1499bc23298c660179b6a09a824e02c92f20639bad000c04e6d283926d4804200180026e383ba6da806a042805a017c24e318405b0b68d8a3638de60c08ffe2809bc2359850e1499b9a06a9b6d013c0060009b8e0bb857625c896e25a883620c883e22d88ba02183b601383966ec8a920ee870e8a483560489baa11e847200c9ba60af8566014850e6db9bc22128b9e6ea9b5225a88322559bb61e2876a67e9aee18796ed013c0060009b8e0ed80860bb897225a883620f803e149805200c804e0ee8121013dbc215d88b62279bb23298c662c1403f25c89560a740076e483861969b5210784c60bf40030da883200f8df236480022968a562919baa6f09bb21c39b526d2804201b80aa02986d6092880a6db40036d4836a000803e3788dfa3708df20169baa0138dee36a8f563a180066f0850e6e685266db82460714007177831615d9b4620a88b622e805e6db850a15a9b9a14c97ce2f3a22e) (ReplayFast.packedGroup 3 0x35a87226d487761099bb500ddb4a0009b7215d851e6db824a22788ba099803a6e4839a20c9b5200d83b252c85226f0884a37a9ba900ddb8e01b803600e9b920e6824a0298d8a00e9b920e680026dc850649a9b9900ec0026dc85220009b726f0851e0009b7200e803f1449b9d00ec03e6d29b6e00e80026dc883222e889e15d824a09980420d883aa0f19b8e6ec806e2a08a42319866a6ea8d6a1b580ad010c03e6d2824a0009b720ba883237a9baa21294b20df83a26e39bb22998a92013403f0009b721479b6e00f9b9e0009b7201583c220c88b62278aba0f28dea29d9bb2))))) (q (ReplayFast.packedGroup 2 0x6db884a02f97da0378246574403f20c80026dc8d6a00d8a7a6ec805622d88ba2278312148851214183ae0399bc23299b9e6e6856a6e38c6614c93b900dc0026dc803e00d9bb26d280026dc85761479b6e092889e22e826600e9b9220c88b222d85226f08ca631995d22129baa53a8062) (ReplayFast.packedGroup 1 0xc0026dc80360f280026dc85120009b7200d85226f0803e6ea9bb200e9b9220c88b62279b9e329839e319851e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,34156429441),(2,32812),(10,13423693340815),(11,105667),(24,28507736741),(28,3912966606691853),(30,66092),(32,13766483585673),(34,6239131256561290),(35,1811101766850277830704),(36,2273100658525699920039),(37,15832234676391),(45,4088545417140809),(47,55648340),(48,19495186975),(49,14113575355545),(50,14663329329809),(63,13766483845257),(64,34284581521),(65,17551302418065),(68,45700751),(71,104107),(73,261619953289292993272517188),(75,8668024518764071),(76,7445303353021858328),(78,7472847441398336),(88,3500961729889246852),(89,1182883748497923013679),(90,3970641080187719812),(92,17551295594138),(94,8740314044203038),(95,14179607584911),(96,15146256009364),(104,27022140046),(109,24602290323),(111,17479216169535),(113,18973426985476),(115,5660923447027194394),(118,14595962014345),(119,620020380679398411611438118),(121,17488086629452),(122,44380805),(123,7507624616864913),(126,7507628380734623),(133,65352339),(138,1182847685961387898424),(148,10915890115400217),(149,17626477186711),(150,24736245896),(152,2310247731867973165),(155,13479879285156878),(161,10915477798539807),(163,21380015758),(164,25547069087),(169,10066995192540174),(171,21381065870),(172,25543128214),(173,567737355584182770225186),(174,25543126158),(175,13078081645710),(183,7335878853892539431),(184,8812358572575),(189,25549696675),(190,6777926045398510136),(193,14639439373),(195,7473132682171025),(203,2165429058339360262),(207,1026546182058183462818948),(210,15102904762408521),(211,12530342776454),(212,15829952975015),(213,15828877659782),(214,13420736856641),(215,2365476658436493827626),(220,8175442374248489),(222,1626381770624710497321),(226,5660818100069358106),(227,22992986767),(233,33738538646),(239,31318429321),(242,61164169),(245,8175511094512776),(251,7893279110627889),(252,15414409084972),(253,45700746),(254,61430955),(255,4511584128113225),(256,60118661),(273,3679449433042354207),(274,3083782787208475611695),(281,1921781880273716408358),(282,114241),(283,46487183),(291,2356399798392226401423),(293,4475466719465619486),(294,32122162831),(312,8989156137287724),(315,12527377609257),(316,157509066561419256674819788834),(317,33618519735),(318,34290888367),(320,3429151252303135903),(335,8736185770082860),(336,4186036773160776233),(339,3754221039612924550),(340,1182847721355409926712),(342,6886012574018337839),(343,13081444705446),(344,13837352645265),(364,17625662975657),(369,17133874262673),(371,21586252686378),(372,26267918565943),(373,1959073022195156686921),(381,8738247345995295),(383,17625666924728),(393,1182883607760434654767),(394,24460951071),(405,7892169927186457),(411,1895035650505986054),(418,16383070511758),(420,32805067465),(421,3826240551092778008),(422,17692224463502),(423,27835063953),(424,15696548434117),(425,14595962014340),(426,15695473642116),(427,15696547383940),(428,51207214),(431,276136581428261460399113226),(432,64072388),(433,1182883855491456064026),(434,27835850385),(435,5911824375046506504),(436,1003063855753955754977425),(438,9024756340321438),(439,157513921144741622433232223254),(441,15421656855129),(442,2292126543291641391),(443,17209721459866),(444,32945576107),(446,1182883750150548782136),(447,115401),(448,2364504092013674908169),(449,4041640382981767737),(451,31328406153),(452,605618033333971494940757),(453,3429010651689280557),(454,30252828305),(455,17626459618958),(457,6838846670838916),(460,55915125),(461,8600133716494996),(463,4583550494881907263),(466,14321486209675),(467,34142487137),(469,44380817),(472,2069860798902623832630),(476,34425137321),(478,30252806801),(479,3537061031614684805),(480,15967660888739),(483,1755761540207100850217),(487,11759150178276422),(488,14870436729489),(489,1182883326286264049166),(490,11759150178274318),(491,11759150042745870),(492,11725002245199964),(493,16383207118022),(494,14321487285390),(495,16383207117966),(496,16383207115918),(497,16383071587470),(504,8989158037357730),(505,16247378778769),(506,5769115597763795497),(507,12530340102719),(508,6886012574018330143),(510,30253334161),(512,17626476960958),(519,11971292707461705),(528,56966798),(531,11970670340647492),(532,9024343482937529),(533,11970670340647444),(534,23660403793),(535,2069859743371461167640),(536,4041639283470139961),(537,16797136956052),(538,6782042823083459127),(539,127701),(540,16796599290004),(541,13421542163009),(542,1921962381473810555524),(543,26130479638625),(545,10913279717174822),(548,53834399),(550,832476018731502141739542),(552,5569589186680862),(559,57756314),(573,4477021452534319),(577,1948551218563944980),(586,3609008459320950830),(587,17072536498296),(588,11759772680098830),(590,2365785761470313230498),(594,7931148401453193),(595,3986697790203614763546),(596,11770662554756),(601,13484006623171610),(608,3284542377171382814),(609,44062760),(617,17484601198234),(625,4620675243831819426),(627,34279888073),(632,12393708111573072),(634,34418833609),(635,30256771280),(636,34418833624),(637,6486041952284717),(638,6886012573481468463),(642,7011619336587609122),(646,3876132708717081),(648,63532),(649,9024411117903006),(651,7895335467008076),(655,7473132551368857),(666,31734471363),(667,16315023724741),(668,2301058793629967282313),(671,2069607296535067394063),(677,16448428265639),(678,8142874722520726),(679,28642218644),(688,8989294794986146),(689,4602520039787431074),(691,7929838288571524),(692,33468270233),(693,9024343213699241),(696,23380216818244),(697,34426678943),(698,11302995793047081),(699,4257883677039548940),(701,7516304245514867754),(702,66946705),(703,62741675),(704,65887403),(705,33330098216),(706,1182792796278001277466),(711,539357039721086848620578),(716,11757088458445326),(721,8736598078543897),(725,2364359624982012382245),(726,8531072653024930),(730,8953892302024769),(737,8989157356036770),(739,9055463860150926),(754,9023448242544785),(756,17625667178168),(759,13378874294442541),(761,34273582740),(769,11795573786058313),(773,15491464519313),(774,26267918594670),(782,17626474049183),(784,23379074092),(785,3534680502528812543513),(786,13449243308651070),(788,17626459626667),(796,13238136269230136),(797,6777925770117415449),(798,13237654550507049),(800,17546996429457),(802,10946819938328),(803,49888918),(804,41757759),(805,1182847685274193129527),(807,17625670340792),(808,9024343486066841),(811,25549422234),(812,34425137305),(819,12530340101678),(820,610339731838715503605279),(821,7473408101683332),(822,26130613856364),(826,93843),(828,4475465890940358721),(829,27836898975),(830,13449243308645438),(831,11970670339856969),(832,13449173917031486),(833,5992627891886604),(836,17626477227246),(837,17626477227198),(838,17626477223102),(839,8668436978558105),(840,17557085609150),(845,16240656540205),(853,605618033333973108701272),(857,7009925527627107332),(859,6867644059482622998),(861,34271477393),(862,28636689046),(863,219983),(864,12530340134463),(865,7732335187937758230),(869,5769115597763796525),(870,2364611967298905595437),(871,7892177451516460),(873,203541),(874,204565),(875,59019308),(876,2364720264799690461744),(879,33476156057),(880,199475),(881,211743),(884,219935),(887,207649),(896,6849983639571445845),(898,33476151449),(899,217901),(900,211759),(903,217903),(905,171823),(906,13449243309435966),(910,8736178377616940),(911,161591),(912,215863),(914,211771),(919,222011),(920,8736598086943276),(926,222017),(927,8989158574228642),(928,31998188174),(930,7588219999861902358),(931,285751209015147019488996360),(933,24607800977),(935,26334344288841),(936,7516303143849202714),(938,213837),(939,3283976877079294518),(940,219981),(941,211791),(944,217935),(945,15967659050632),(946,2365785690759984932002),(947,898820597567143389452841),(948,17144231334584),(951,219989),(952,8741145934869076),(953,7444104811786046486),(954,7444245549811274778),(955,7732475925962986522),(956,295536007888346133676176406),(958,6871830661202456),(960,215929),(961,5588935808879710742),(962,15969936550033),(963,17626477207185),(968,13837351070865),(969,2256100638004920888),(971,17556937720985),(972,8989155074338978),(973,64073941),(974,1016519721563463126084),(977,34279889550),(978,12393708110520397),(979,6838365632402564),(980,15147331818117),(982,13378874296015405),(983,16040145817797),(986,17557085608638),(989,2310249386641487416),(990,3508560823505897157677),(991,4294124475286114958),(993,13449174320438815),(995,13449243308358715),(996,27961664136),(998,67224209),(999,59093200),(1004,8175373657133732),(1005,23932512403),(1024,1626381703966952278029),(1072,34290884255),(1083,26267918594622),(1084,3500503712831706249),(1093,14687022137776713),(1094,13378805572876353),(1095,7047339142091398),(1096,67224217),(1097,66962127),(1098,27824827531),(1099,813190783305485917192),(1101,7755157821557402),(1106,6697148184820781),(1132,605635974511324186832409),(1142,6407962236575263),(1154,7519755334946429508),(1156,34426678959),(1176,8175373655558280),(1181,33473005201),(1184,17479216475281),(1210,4474615962535234112),(1228,6903389177123722254),(1231,44380808),(1235,3680506339540648000),(1238,13238136257932841),(1239,14320675136133),(1242,34271477401),(1251,6414432756597302),(1260,28672830777876),(1266,27835835019),(1275,4477021452534334),(1285,8776879538801800),(1289,8947292807922220),(1290,13449173369910831),(1294,7226149641728657),(1295,8777841881485974),(1296,109210),(1297,5787134264939936815),(1320,6415121025106489),(1332,13449173777284155),(1380,1126075697758953405488262),(1397,7473132681908881),(1405,56716953),(1420,67224280),(1444,8949358678801979),(1483,59060881),(1484,27567661677),(1485,59076249),(1486,7895344985972268),(1487,3898476965178192529),(1488,33476156052),(1490,28636704409),(1491,64072345),(1492,13700725567154),(1493,13353360888966),(1501,6415117267010105),(1519,20081801185813),(1523,21043877537298),(1531,11565311006345),(1534,41757838),(1535,26751087758),(1536,16808968735),(1537,9981401530911),(1539,5911824787632853512),(1540,14646536432292937),(1543,3509375628426553915996),(1547,57753241),(1550,34290881177),(1551,2365785584796439774370),(1556,13378874565253212),(1557,34291184303),(1581,17481624502856),(1590,34291150511),(1619,17483235115604),(1706,1182883853432964804127),(1710,760330964411205084807705615),(1716,23376050819604),(1718,15421669438041),(1719,8947705124782636),(1740,66974433),(1747,17131724417160),(1750,15414409099328),(1751,4584397118033911340),(1752,8740315386380328),(1753,2347174525918509350038),(1757,34290909916),(1760,24206461151824),(1761,34291184366),(1768,8668436978551967),(1780,17140997254809),(1785,3510866666514041313860),(1788,25543128206),(1789,55937177),(1790,65389201),(1791,17557085584559),(1795,6836922120737924),(1796,9024343482921113),(1799,41755271),(1812,7226149638835332),(1813,55915668),(1818,4042487288117362728),(1819,600867545352616945155127),(1822,4367839246761165986),(1848,2198339071678865235494),(1852,14320675148433),(1859,1811209857576033614896),(1861,5930543354754667588),(1878,49888910),(1882,32806906521),(1886,4620001646913542692),(1895,17625670316183),(1898,11760048774094350),(1939,34288004767),(1947,67224277),(1950,13414050599301168),(1951,1116289698016074628627501),(1955,7507624616856708),(1958,19661703626254),(1959,8736601314214465),(1960,17143951617705),(1961,17072536494200),(1962,13238136269205017),(1964,31998186126),(1965,8736602387939884),(1966,13904193068171),(1969,1118157381336402264632),(1970,13353362459780),(1971,11971017158466121),(1972,67224269),(1973,26199325977168),(1974,57766554),(1976,127713),(1978,33468265108),(1979,2256065247200976952),(1981,17209454057099),(1982,59085457),(1983,32805065364),(1984,16247379040907),(1985,12598387222673),(1986,7047339143139972),(1987,67224272),(1988,13833995626641),(1990,16172475043465),(1992,30255717009),(1993,25543128217),(1995,17626476948152),(1996,59091664),(1997,13378874565257308),(1998,2292234781706977854),(2000,196417),(2001,15414409109528),(2002,29039080084),(2004,14868144796308),(2005,26268053304887),(2006,196477),(2007,215893),(2008,261619953289292855430646852),(2010,30102542361),(2011,213885),(2013,67236577),(2014,6836922121267857),(2015,8774262013637265),(2016,17072540680750),(2017,4477020783280695),(2019,13449243308622391),(2020,211839),(2022,32002907853),(2023,17625670849208),(2024,21380014731),(2025,49888921),(2026,22967089928777),(2027,1182883855705276723256),(2028,33460399252),(2029,8988677133927586),(2030,13378874294450235),(2031,57750549),(2033,1995857725152438591620),(2034,220001),(2035,9024343486083273),(2039,16863704746628),(2040,8989294401258658),(2042,53818389),(2044,17479216476817),(2045,14504766134054960),(2047,109215),(2050,1755508979623324834342),(2051,13378874294446651),(2053,33344816769),(2054,4041146149141504557),(2055,31729226897),(2056,8989020060222626),(2058,195387),(2059,16247379040923),(2061,211767),(2063,213819),(2064,49901215),(2066,2364502684641076990489),(2067,9023170140790415),(2068,17548210693279),(2069,16247378225297),(2070,13836277326478),(2071,16383207119558),(2075,16247379041997),(2077,1117778409225667760654),(2078,33201667738),(2081,605636479688952568639001),(2082,17625670340761),(2083,605636479971047367548990),(2084,65352342),(2087,65355417),(2088,215881),(2089,4259152862596663441),(2090,13484419343478832),(2092,13273313110945840),(2093,59089049),(2094,55930521),(2096,1182847508248787706906),(2099,6777925769841634857),(2101,6838846670840452),(2102,56732356),(2104,6001896435775735816),(2105,195413),(2107,57780890),(2108,2310249386641485844),(2110,33200091796),(2111,3970215149742133894),(2112,5588619561984085017),(2113,56732277),(2115,66940575),(2116,8175442375020583),(2117,53818516),(2122,1097437019286539520254084),(2123,3811453721503374023194),(2124,13837351069841),(2127,65352328),(2128,14868144796296),(2129,41759374),(2130,2310249382207059511),(2131,13449243309407287),(2132,13699912116360),(2133,17626477228782),(2135,17556947710136),(2137,7508384828437137),(2139,13449243307570735),(2141,16864779538629),(2143,8388132652801695),(2146,59093197),(2149,7444350964144305695),(2151,17626476149935),(2153,8952248132759136),(2155,13414054902149200),(2156,8740320220344413),(2157,12006684053792860),(2159,17479212528247),(2160,21239725623),(2161,15420046226005),(2163,13386365122442332),(2165,14595412521561),(2166,25547325073),(2168,11759150178277902),(2170,605618015213882967109688),(2171,27023979153),(2172,49888915),(2173,1755508912484799240746),(2174,2165429203026070037),(2175,14114516710033),(2176,3500750621911618697),(2177,7226150582036625),(2178,3500961728144154244),(2179,2365785303046307806370),(2180,3176525669672703001),(2181,2292234987870138424),(2183,7048439730082438),(2185,1755761185668823014953),(2186,31326309001),(2188,55915673),(2190,12393708111568457),(2191,3500680253165605508),(2196,8947705116130871),(2197,7892177464099352),(2200,7472843820673088),(2203,16035036089990),(2205,12530342776457),(2206,4583550495292162094),(2207,4583550495292162606),(2208,12530342776463),(2210,8668436978551446),(2211,15829951401609),(2212,31320526473),(2213,59091661),(2214,3826100226458157086),(2217,17626477223095),(2218,13484427681523804),(2219,314950300403562600971713672728),(2220,65367705),(2221,4406446553082388),(2222,15145852569745),(2223,53839505),(2224,16929735394966),(2230,11759152459977801),(2231,26267917517371),(2233,48062111),(2235,8986336368877201),(2236,23381431069204),(2240,6904022703861160489),(2242,1485076898827810803054106),(2243,27560845966),(2244,2292234983700726331),(2246,52777625),(2248,22722979985),(2249,14868013200017),(2252,8354461990884038),(2254,7895889121159233),(2255,10877037232705),(2259,28641955993),(2260,128660),(2261,28368253588),(2269,6777925770114269721),(2270,6849983639429622331),(2275,27824827537),(2276,7085412153373329),(2277,13449243308357151),(2278,1182846133996286138906),(2279,3609293166261606966),(2282,30254930577),(2284,6777925769841639991),(2285,17626465903246),(2286,1182775450175730380841),(2287,6131993008169517),(2288,14321487273617),(2289,7473132537444421),(2290,8952247052434975),(2291,7787723843722264),(2293,12393708110519885),(2294,1664175759310414525012504),(2295,15102904761359949),(2296,62217387),(2303,14937676148402),(2305,62215818),(2306,4583550082565046833),(2307,4006810749039628455),(2308,64072393),(2318,13378874284209709),(2320,17484837060127),(2322,27829296785),(2323,34124133952),(2324,605617923695820287270445),(2325,59091601)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29484,get4 s29484 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29484 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38c0e22b6a15220e493f24f994e34c9b21271c50e025497388a8ca525bc8ea5674743180874125acb423a78559259cc3e16a8ca524fd94e6c9493764599960c697c1234d90e663831a5ee48b715f85925db48b3689992a0fa98a5227c8de1f3912d07ac15608681e9215cf96214c9be84b484b180860659a484717b86065aa483f28f8db120ec0e2208941520dc5fa17b994120ac53619fa17e00b480b15ea2251fbc57a09247df4de84ba4e747c766e97e60c699291eec60217b98cd1eac6022d089fa76a85591e7d5f235295e51ddcade2e095911dacc3e3474097025856909ac21e02e82691d9d69a1a1969d0a3c1967ae80d28809c0e0a3475b1f7a05d025c8d22a680951d0c5ee635473b18c8cad0ebe1b6215409b08885a6313a2c218e868e0ae83ae056802e02647272d79eb11c8c12a116470312e84c25d846971a5994617c98d11b5d39612e93711a9d66a17996a91a8ce4a173469717985e2630457313f85711a3cc4e18e9ba10e9c8aa22b83a516bc9d22b49bd23cb402b19f802913dc5aa3548c9e2af8aca39f9fe213d43a70e98d1503cc0220bb80160ba8ec60f484d603c45577f8a1550cfce1e39c41eb25882ad074c91e326416f2589f25052d12a05b8031037cb2e1a2409b8c988a67c185ae03782227e881ea074a0d60cf8032155814a02645b71ffa3c112ac15e04784a909bc27632f861e09b40ab02a89c50efcb02855426724985b632982660ef856d11ccc2e11c45d780a81cd171c3660dc44cb2c89c790e7c8ce22b85be2b78ca5040da560e79aee040868e6ba410369586a25bb839e6bb81026b88d3e6628c2e6ba89920b395aa02f9fa6177821a0e79aee67e8cbe0409ae2494924a1a9a3928e385d6823439f0e796ee1a89a550e7c39e56a821a69584ca6b981026b89fa618e998a30985826ba899207880be8c89f128e397b66a99ad62ab87d67b144cb69581026b8a10e662925249282ce56a80be086a14624985c64daa3927de973e8e397b68a0990a6a9825e6b5831a12f87d60619da10e7c1026b882ce69541030408d5a1b5410369586966ba9aee1a3998a1748fbe3c086d634986fe6a9935a5ed81025bb9aea0e780be642882613286e7055819d1b5cf9a02f41030409a551a9d25249288ea23c9aa68e495a9175c5d66a946a304082ca6b8410304086977b89ae5040c6966bb80be0b0810256a469734e80c202f468f1a3839e642468f02f8e965bb82ca6009ae26fe9ae50e7c39e5bb98020b29ae67b89ae10e7c0be0e78b2e2d0839a6b5439f0e7868e6b8439f494924a0e795aa246973e82d439f1fe9ad67be9aa61ae86a23f08ec234c8cb623e86961f2839d1a8cd3232d85d233e998a177a0410e7e0b63e7839e56a89161669ae51a3cd3232d925249289920b395aa086868e8e4a38e33e9aa66b5834a3f1439f3e788ae324839d1a5c79e1ea893e04aa0865fe8232662439f34c8cb633e8fca39e866612c8fc23b08fba7db9efa6a987fa6b586ba26a924649389ee067891604a81566b987ae642a2161be8bda24d873a12e8aaa0e791191a3c5ee67e4333246833119ad94e69f44eb5ea8d2e5e744132d783990b9c2e677e8aee1049d610e6c15a1ff87be1a2897a5ff438719f84e90ddc95a25881210d9c3760e1a2920e69e3e0d99dc10e6c36a2d543777599d4e0e68376705a29274943930e19d66753839a70543870e49c620e19c4d0e4c3921c0465319e867e1ed802d188c99633f45f71a59549154d73a62198761f6985d13ac67a13a802d14dcb6600b8b59131c4c68f29666186971d13ac7fe1ee44c78f296a5058c1621c944230fa861a77643c70f18421128dcfe0919dd5122c48a090824670a448b702824e740432b34d832911ece1e116411b0fd811204682ad11cccbe0fa861a259a16d114cc3e767856d101c4061079cad113dd4e77a841272f432b0ca843710d842a4004437722841672744237509e461059dd9102dc9a753840a74e44030fa861a74143c70ee9d6e1019e090eec40e87d43b312c9d7a108841e73743af793849a0ae43ab0a09c1e7e883a35d5829d0e7ca4a2c7426f1ed87ba2cb812a09b8d010e0c5d27d68f590dfc742829436f17e9c6d0ccc21a097432b34d9d4a778841272e43272668cb634c859a0c4cc22154430317d968a17896a90bfc7ee33382fe18286225a542ff47696750b6c2da0bf9d321069c910bfc42a1059ca50b6dcd275b8412782417705d94a20b6403700d8e3a60942e72bb841a10a9d2d0b6c59215e95390afc91e30d8d527f3424b12f8665072c21a7ec41af7d181ae0b381b30b0932106bd3f20b1931105dc17652994a252e417705d976a16397a105dc57e5289771042df9e247885102ccee21b988da23995dd02bc2ee0bc84a102accc63329fb688340a72b4919500ac67a00b8afa00a8b5e1f1406f23b88da6ca406b43c825d017ce4a399405b08c81560af404f1f7a06d010c6a610086a100fc48a044403b1c281d900dc59a38e94c9) (ReplayFast.packedGroup 6 0x41f83a913cd45a1508dba11f88f651589aa27b88d67cc84da0d887aa11f9396404900e4dc80be26693d611b824609383ea0eb9c3670c8be22fc8b3a13c47ab11f812a51585de12c866639a9f6e3999f923ad8cb64e593721ea8f5a50c9f9a50748f782d92f1212c56a14183d9150e0b623d8db61359efa3e788aa22b854257b82c25c9454312c884a1508b060b0964659a96e2028864e11b96aa1fcc3ea70b47e70b09721150c84a54495ea52394ba53a87e6199857605d864e8a285411f9ccb63998e6a7e49f6e1fc8f5a57087e656c48f71348db504cc9aa2eda0b62fd8ba612c8d5a3498de223d828236e9f321778de6135813e0a783f606e851e145813237c8df616686660b98e6a4ec989937dd4c253c85960b94df32888df257c413304c93ee43b8fca39e8666165859a52c4133288813237cc59a0b9413352f859604c4de782d9f3236e84b2379945e37ac5de4be80be166866639a9f6e19e93dd379e0b67cc8dba17784b236c413319981323994db302f93ee4bd859a1998e667e4a2de4f648f72ed8d5a23d84d636c48f73788bb682d8bb23568d2637984da7be9f32030971223d972a52596ea2fa859636480a271f851a7164de782d84b230884da7be8f9e6019f3223588f61658d9231f8f8a39e8666180946a59b83265984de32ed8bf6356847e1348db236ec9aa32388ae27b4db382d9f3236c4d8b4ca82c24bd4bf72ed8b923568d5e3498d8a13584ce36e8bf536fc99a3804bf74fd884282d89da4fe93fe2fd92d9210c9aa21089ed2fdd3864c482e20818f8618b93e63f18e823748bf60a982764f14dbb26a8bb682d8d8a1358d5a3578db9362cbb63568d5e36289aa82d819a36edf3227b88ae5fe8db236dd2f20b0932536cca5202f82c21f0d32e0c993291efc7be1f04d8b2ed8d263578d5a06681171bf9f32045463b2ab8d8a167956911dc63a11d48f703095fa587962223d9611364c0c22ab947a5ba96e60c996d91efc7be229895a27b4d8f5af96d22d096592d2cb4a4b147132668711362da3e6939a466928c1b2668bea2389fad18ed7a25d697aa0308b4258187fa5e544775e997a25ea979a6d88c1a266a2a9045d33a4fd93fa4ff80be4f88c2232d88de2668639022c47605f808a04587b5332ccca32b4cf32838d89332ccca33c4d8b2878b292b0d2ea33f4a5f2b78a5e2c88ac20014d1734587da1f49a3924ad8e224a98ed35cd57a163996135acd1e06541d330d81d134dc01e4474d1769087ce69b4d134e1939235293992b0e0222b08d11258c96280b4cff6989a5a3509a5d1f9c9b61f94cf334d8cfd24fccf23538d466b044eb34584ea3528d325f9466b24f866934ecb023444d1b2c08d1934dd8b634d8d326b14d175f897f234f97a5325cc9689f992634f9931332cd161a1893d28bca2e6bc4b6b3328b6a3518d3a5174d3762d9ac134adb1a69c8d4a6c34d1f007801203e4d1733f868619a4d0b30f85aa7e74d0770397f9332d3fe33293f9333cf4e15a4caf3338cad332cd2a4fd4343324979e32497a635097a10ceccca7f8a20e0d0833a1904aa322988aa2a8983d33fd8b66904ccf3339afa34c9af5333cd4a34f9b0532bda626998d2e6964c9b32b8c99324cc925f78d4a5fa4caf32b9456353944d32bcd463529449326d3fa4fd8d424fc4c9789e98f5324cd4635397e131bd96263b831a5e74c6b806936d319d3ee02f489b23788991d8c76265e4c636969a7e1a19a41316c82273c4c0b2c39851301c8220398f912fec962257863e81e8d1520dc83668985e266e4bf74c4938604d93e9217d5ae21795952f6c8523e5a4392d6d40602893411d9c7665a84b5755b82e255f4b4b4bc82e24b84a036878a026484b330b08a526cc92f12c7c99e6144aef1879545181c61e18199d92b4d70a0b095cd1cdc52214787351c4cc2232d87112b2d9d603096952afda9a03096cd2aec0c251d4ab38a696b90c4d6ca0c4960616296750c4ccb65b083125b24aab67399d62fa99d92a7e0e62074a9b4ce80a24f84a93186896918ecbea2ab8d5510ac42a795457308c863a31385712a3cc261608c7d2a2e2de7d08249057c12a057883a5bf4a873c093592a0c02e056838529ec5e217c98cd29dc4ba4e44a672fa868d26bc4fe3ed44bf26b9d690c7d39212f9341084c31e084443f10fa1e1295c79a56f4213084854928ec5823ab424b16582491a3c58282ca3b105ac74605a457315c868d20ad30e19e932908ac99a08a443710d8426341467b2668a5518cc67a20a405b18c80591afcb522d28b5e00b8a3919cc6721af41df70181dd08acd4608a4a632668c95296cd523b247bb8afa2051cfc7ba1cf4a57351a379140c2ee1404a534bd98024b14a4f75a851a35e4a37160859a51b46932a785261a447431d099321799a31285c8167c04a07301883b1cb883901ac21a7e8806920aca1628d8829280c3ea62749ff17b96a525cc5c22498c1207c8dbe382825a83e897127ec90a3028aca326483b1f38b31)) (q (ReplayFast.packedGroup 6 0x5988dff075a20937ec62e33b88263e788d622b88aa7cc8d260309efa37d89aa28896ae524970e5b9a2de32f85ee166882e3f286fa39e8aa6364866658784b212e966e30597061ae8dea5a385a23ec8d8b1419b6518bcdf6349862e3624df733b8d3537cc9aa01980271bf80230a08022009a0fd34dc28226a806627289a61bf89a260b8021268c28226a89ca26988263e788aa22b894b4a083aa0a785168b040230a0a0fe34d800e008807e341481b1658c191cde2967cc89a21cd89020198f522068bb62eb894a03f851684a46732fc8be220b88de19c9aa9060c99a8bc884e06e86820604dbb756818a36e4943306824604c49072679ad22419f5e2508fa23384deb27091b113bc23a13b85866594abb5519f565484a932ae957d121ccbe2a4448312084867564de7187861a59645431509a9d378da9e03096d1311da5e03096b92d5d34e4fd462b18aa25265b46071819aa10f5d3fe0f59311181c6065b3462b18a8b552fdd5461879475058e1f20584b5787096752cecc268404b1f145850a1594aef07d829d2b3d55e600947129acc2608a944202f49ef08ca2c205282ad279ceaa7db9be5210c23219145fb17485fa15fa0a91fec1fa02f46530b096f5167e2e6545447b1fe96d1022c80e29a8b761944067019847a35789e611e806635789ee5b286fe6919a9a349808a1679a5e210812a00299d690e8f963ad883a69c815a4fd49ef3578066356847a6a79a9a0228d261679a5e2129a827cc89e720993f5212c99e32d89aa20b800a675861e09da43a8e68f9663c885269c8c164fd459f20381a64fd447b0198d5a349847a6a889da212854269986fe0a09a4e279859e6a249e72079f5e3e8a44e36f484b6a8880e1fe96d20a09f326a28bea26699de7ee8faa3b79fea8bc47fb03093fd111c4465b3447b022847a1fe47f30308abe5ad96c25ae8cb61fc47fb349806621289e60a086fe00287fa27b4a5390e81011fed3e24f98b1a2c78faa3b7881e1fe49ef01993f9279c80e36e9f3223ec5de05f48f70fa9c25212c06634989da4d380664c4880e0198d267cc817e0f5c61e4f1432b2bb83d9019cd5a35780660ca808a11e94590cac3d60198d5e34986fe0caa0b620388261fda0b61f287e732d940a50c941e4dc872e2678f5a2c68faa3ac876e1a086866fd80bd0cac08a11e83290f7d59a570951225a95b10cac3de1bf83d60198d5e4bc832a20387f60a0941e50294321f987fb16780bd1f9c6ba23e828226a882e44584923ae93ba7eaa2e62d093950cac84236e89aa0a080660228d5e4dc803e0ca44932708c2e31185d10cac29e14785160ca89f62e685920f88b050f7c0660228d5e11e8db50f5c066357808a0f5882651543d706994550ccc7e657a4067019833201982821bf808a3568d5e34983d60f78492079859e212859a1fe88261f7c7de02f93de810a1be08a47fb212859a1fe8db9212e2ae55944932039f3236e849216687fb06987df02f8dea4f787de08aa2e686f44937cc828226a9566576867a3ea8ede7efa2f10f7c3d6019828202283de203882616784920c980bd167c9aa83b449302f92d68c492e10f7df3236e85de4fb81a602f43d70198d5a0f592be4b0945e209846d0f5c08a11e80660a086fe26a808a34983d620389e630892f650393da508a2de3ee8fbe4458f0202fa10631d43d72889f322108dba875825f17792f64f68db21668cbe13084ba1be934a4e68aa612483d60f740671bf808a356859e82d891a07895f620387f62e8825e096864a06fa34e00b821e14480660f18a22600963e4fb964d019c0420198acd167c08a11e859d1fcca9e36f47ab32d863a17ba2de4fb8fba58f81021c4df6e3d6459f356808a16798024cb8d26022862e167463b51c83265a8462f3089802294930e0c9a2de02f8fbe2408f363c08bd631d459f362847b20981a511dc2e250842e7267810104cc8e22fa899a0eb408b3568d5e3498b922ed8bf604c808a82d9202194957e0b993f611bc9aa0ea88ae3e742e76a796ca4fd84d613497a263c800a18b86fe6918aca11b864e02887f1022c1322fd8bb62ec8ba63568d5e349a0b626a808a0a08dba7cc85de11f83da11e84d604f829e00283f6145851e0b9859e11d447b7cc8dba26a89ee22a82aa11f812a12c84da4ff800a1778646168884a0c5847a43b8cb63ee8fc27db8e1e36f98ea67383ea116447b63d99da3e383ea11e8fc105fd3fa05f80bd0f6d586560957605fccb6045d0ee7d68dbd022cbb682d81323568d5e349808a1359efa3e78abe7cc80c223596065b496c218e8711022c9aa2ed8bf62ec8b92045817e27b84da229808a1ed897a7b6829e14783d9150d6d20b89a6513ccb5651d41172ed81323568d5e34984ce04543332468332145a14104ccbf62e48bb61948bb22e98d5a3578d26276a0b626a813215086fe0a08dba27b847e0aa88aa13c84d61fe813e0a783f614785161ea88f605da2c20ea48f70b98986310986a6d780a271747ab) (ReplayFast.packedGroup 6 0x12f81790f5c24673f43a718581cd0cdd506366952904ccc4e0cd848e3df40730dc910900ec5120b640270098f9a26a80260f5813279b9b7600e8dae288800a4dc80be01c935500ec02626a83d604c9b7600e83a64fd8b1a0099f0e1f29e6e26a89ea04c912602f93e24f193ea2fa868611b43a744883da26a89f223588ae7c387ca6dd9e6e27a91260e980be4c9940a50c86860a097fa1cb920a60443a726a89f22359e6e27a8d4602f8bea2f78faa3e88ede3c0881e8ec93162b993a900ed3fa0098132448803a2cc932900ec02626a89f222b81326dd9e6e27a803a0a083a604691360a7851651591228f192f64f6939a16683ea77c446f32e872e09744475519572060957506fc68626581bd0f7cafe34643a718f8bfa0e989f10f5c13200e80267c383d620991224f983db0a88b310f5c0267c38826009813200e94224f989aa27c88d622b9b7679b81024c68ae6323863e177833b4d8941e4eb938a2fa8d460cac4ba1a342e73098f750ace1763d78c9d0a5c72e1ae87ce3b98ea61db40631969e49010ca6e01880420b641330099f7604c425f26787b21db41d771981da79d41bf1ae8f39060c72e1f38cd104cc1320098f9a009803a060912236d93f5060c9aa4489f0e58c87ca24089120608f9a0a091365078b6a4bc937202f80225028b1a1a189060909c75060cf9a515413304c802679b80263e68026448803a27681be2da81822d241330099e6e075802627289aa58c828226988aa22b894a58c88ae32385de44880be06f8b6a4fb81324be41d707580260978f9a2da425f00989aa58c8a2222b88d62448c8e5fe8f9a51785de4fe802236c84b209741d7009912106fd3f64ff8b6a06f83d679b817d06fd6320a088ae24088fa0ac418302f82c21f0932504cc59a1f74067503940a4fb9411013c33a2a8403b7b48027019803a0138132009972e6fe8d2627684f255f8dba1778d5a349a4560f641333568d5e04c417743ba14e659416b6a19a4a69d889e6984133013803a34989da34d8b55014c1be5ae404f009803a26a8d26013877a7c8871a41588ae24583aa2a4404f00e80263498d5e356880e34da0b655f947656187360ca4027356804e0099efa060803a34989da35788267cc8132311854201482e22129a8104cc9a2009405315087f25b2404f0099efa060803a26a80663499f228ea88121c688a622a88ae2358916003804e014850a05a81320309a9e6919a8269c882e1ae81d61459aaa05d996504cc9aa06080267c888a601389168ea9efa00e8d26268a44e04c96d108fc99a0b941bf05e96c218896b5009c23a1cd8d5a060803a019823a0098d5e34981be4fd894202f413327096ca5ad96c25af88fe30881323068dbe20b86ba08f8d6d06fc47a6a7418300e8d262768d5e3569a9a0608d36111418300e8d5e4839216349880e060846e2af418300e93f905de2c288f8ccd003e1161fd897a0038cd501cca9e19e403b3568d5e01c8176246a18a079806618ba0b600e8ba220986fe34d9736517864a0609b2e6009711060c1be06098ae79f9acd060d8024cb41770a588263e788d67cc9efa05d8d5a357807226a8d2634d83de5c497265ac96ea2fa867a3ea8ede0609ece07942970198296009c9aa00943df03082c257b433362b9802593429705d8d5a35780724cb980236d4177356807257c82c25ca89a237c408b30b820a22640733498476357808a37d882682d8cee0cc8cb63e79efa26a806621182962e48ba606184d613487be347864e0fd83de172817689d9e667319e5e76c9cee01c9e610f7c84622b88aa2c7829e25883de2d182da14485068ff42970228df635784762098f9e2298d2682d8cee0cc89aa01989ca1ea864a18e8c16013874a0fd884633b819e01f8b760148296075851e2698032452913d18eccee37d87aa192808a35784762098d2682d83327cc9efa26a806600b884632d809e067812a254863a1949f8d254c19e01f87f6254805288781d644f8d9305aa201254c19e01f87f601481d6147816a25491491eac08a37d8d5e11d88263e788ae22a88a6349a0b633b83327cc9efa26a80661ea8c16013864e2c78b772118cb60a7897a2dd87b51eac8ae22a87a92ddcb2e33e86533ee9f6e19447ab00b884632d8cee067812a01f87aa1fd829e86c82722dd8f96194deb63d6865256c4b7732d89c23719f9238a889622282a63ba97021cb96f51fde11625e854e1f9c01633547ab887850a1459b651d6ccbe176470b14883ca329430773d9cd675c83067a2447711da0b61f2808a3498d5e1bf880e1fd87e6515463b66b999265f889e668447737c8475013c04e2dd875911dc08a3578db5022c08a82d882611d462f82d891a26a80665d39bf63d4870a2039fdd11dc08a2468df633b8d265cd86fe06fa18a8d38c6627684764ca408b349862e0309efa37d8c2233b80662099f3237e87aa18e808a8b785ee3ef8fca4fb8f0239e963e43194868dd859a364866658484b212e80d21eea30e))) (q (q (ReplayFast.packedGroup 6 0x1859fba09d85d5070cf1a3c08f167db8bea803a3b259c41bb5a5a43a7ee83da5ae410701780b600981060868c8e078936a84385de06e81ee07087567c483ee1c19ada05099422999a11070c02607093d107bc9b229341c302f8cba00988e22fa899a3808fa23c0a3b24ed41bb08681e200991f647f846e65881721d59f1250e81ee5e79a426969a7e162a3b905cc0264fc410701780b600981e206e810660096a659985e605c8756585824a3998e6a3929f6e073a43a09ca1165bc4173009817106ec02601780b6041980243490ce5a981ba1d5961616584c204c96861788c26199822a39a970a7dba16690e96f106ec02602d81730418137600932104cc1e22f9410700996c600980c24fc405f02d81360178282041899223b8132843817228e82ce53e951e12e85f21a386662f58bea39d95567f281fe7bf89e2845954a1f6954d05cc05e02d8136041813284382820b3817207094420a081ba542907241b85e612e866639a9f6e0488a5106eccba2faa2b63dd81ba309a11653d952a179a451070c2ce32e8282160865a53d83ea070944254c41c323b89922faa2b638081ba3ea8fa68459fca3b78e0e54a89e22b88b1a1d7842d05cc2ce84382824b4858229a4133041805e0a0813602d8d7618f817200ba10e04c815f0b392d504cc2ce3f392d21608c263dd87f9041c05e0a0813602d8026041a10e04c955a633994223f84ba29e868e2fa94426844133009a10e218828204c9442050c02605085e612e866639a9f6e90e867a4a181024a28121050c02664782e662f4133009a10e218828229a93b5041c05e0098d764f4805e18f8136009a10e218828205c802e35d90064ed81fa309822a02f405f04d80b6049813204181426008cba0b3946a17984ba054805e51f826290ea39a51e8fae09c8e7a09286665188a3671595d5017c5e6409a1161ee827251881ce0178249054c1ba07fa2b6521410704c813604980b605098022be88ee0b39026053947e098a43a51e8faa0419fca8f59481053c4d226d82d5050c2ce2b3413304d80b6009813260096a6522966632e859a17984ba0fa86663998e6a3929f6e176a43a19e82725bc970a07fa11504cc12604d80b6009980243490ce5a9948a1668b6213481325a185e2309822a5c281fe05096f284588168c381a6053854d050c1fe26c8c2623f80265a98cba2c6a43a267a1ea3e58bd680d8e4a3ad9efe0508b3a5b7831605784a504cc0266368132257897e58584c20a781fe14585261259e3904dc0b604d82060a181520a0a10e070a2be84581ba07f847a32ea2b647a812111ed54664d99ce309858e83c41c30818152843813623b80b610481c2672954664d99c68f587d2309858e2c68f167bb89e62f5847a2aa41c323b899200984be2c6a43a3ea8fa27f28f02278a3d63459572656858e2989eaa0709a6912fc28255b9956309858e3dd944204043a32bf811a2338d39054c286081813626480b62b28cba054a2be20580c242c965a0e8a1168d482722588b0e2c98b22338a0223e58e4a07385de3da43a306e81fe8ad96c1054c8ee03090b242d96ba098a43a5ad8faa7f2a3d65af89ce4f28726256897a05483a10f2caee00c4287081813602d8d762b2828626da2be03090b213482d7205a30e069814e153829e07d8dfd0a1cd7623b80c25ae826290e96b63ea810609fdfca8f596bd081c13602d81264f1820626d828284392da4e98c261638f7683b80bd081d3c632ea10e4b693a64f98c261638b1a0988a623c993e202f81c32f5a411050c3e607f8f368d4829e22a827234885de176413702d8026674814203081365b1414300999d202d81ae04dc282843996235c8c263dd848d04cc63604c412700981ad02dc0263498d46350a01647d84be049875611b834204d98ee05096c60a0841250ea39288c9a6e6969a4269f8aae02d4143009846e07899d232e827618581ce3948e4a3908f960a184766589a5a57d85a682e881624886d104dc0266748cba35d921213496c66588276183820e04d82a604aa30e8169a5a8d383ca69f4137009846e3728dce7db8f0211d8c7a696a1fe69041270098d4235199d247d91f247e957a04996c60b582828438d761048dd66588d7263b9a6e0489a5a123899e1828c2632e882e2fa84763e58faa80d88523b7821209f827a8bc81c235941230a089b684583aa07d9c0e04f8a161d1a3e204841273518d42009957a6748d2609d820604998ee18581ce3968dd20a9812a04da3b669b41273518d42009957a23f99d232e91f634992122d884d26588d720509a5a2c6899e0f29a7e13c8f9611d8bd60498f361ff88a68bb44f31838276371a0363929e9a6ae8b39049da6e1cb81fe2f58c5e1b09efe1a09a4234581250f2c99e09d8cba009882e2fa84763e5a196214872a16d9a6d050c4d22d88d2648488168c38bc22f181a6050a4060f28a5e17289f512fc026326448f5109a7d11ec6821b044772c6899e339446f2f58bea5d39a7d0f6cbd6) (ReplayFast.packedGroup 6 0x12e866639a9f6e90e81226bc433f0178106843804a35d86967078026349a0163529f820e884124a499b25778a0212e8d2a048857e6bc8b1a0cf84d60629dd61f380e7145893e039a2110cfd9b25f78303172834e0cf4257017804a095428f0099449095c02651282ce4bc405f041804a0099a8e48092066758302095821a8e4943a851a38e6919a5e04a9a722c6805e0984257041804a0c08d7648192020099a8e55f88f2095828e3ea9fca104812269ca3d6697428f6759206480a43a0489a5d095c0260129a8e55f81068439966675830235d98f218283ea70792064808d260e884120489a7233f87d22c68342135818a0958c5a017c02633f872e6a387d26758cba2649a4620e8eba3aa9f6e1db805e33942571358282481920204a84420689a460a381be256a0ee6a0418b1359dda7779de22de9de60959ce60aa818a0ea829a884425704a84565fe828e738897609543430d085ca0d384ee0cfc31a760430301293f505ec17a2c1420705e8341041c04a009810626482063529e9e0b2892e5aa87562c184c20c0966a1a983ea0ce968a0c6857a1998e6639a8e76384a0367db9fca117845a221a43a278879604a96f63d197010cec1e243690d657d85a6248825a5b880ba033826271496f50c0c20601281067a7802624b87562c184c20b296aa43690d635281320c0968a15e866639a9f6e90e814e5bd4207041899201280265b299d609d8cba081892e7a981e20ce98f2185a39a0739a5e39288168458f9687389610ced206480814e1349a5e87b8262691420701299d65b28276041899226e8026349892e2779ea607887560d0820663c83ea18581ce12d8e4a3978f960ce9a5e205a1168d4828a25883f67819dde2df8a250ced9d632e84762f5974e8d49a823c3882e2539a71081d206480814e1348cfe87b9a468d382066a09a72334872a16d4207691a34e0609a81041c04a0099a8e68792964a4971632e85ea09d810624b9ea61d597de130820666c857a1998e6639a8e4a7db838a90e99220539af1081c1e24a4929604c85a6648825a8e680ba0339c526bc4107009804a6a39a1e5c585ea4a492963498662197892e7a987560d0810666c820628099220cac6420bec31a0f780aa7618a0e0d4420700982050b9cf0e25d85b5081d2964a4814e6bc84d20788d266879a8e87ba35224fa34e3c39b1e0608d29041c1e24a4929633a92121698a02031cc520969dd602e80ce06190f27b283760a740b70cf8459017c6822b08bd61b09a81014c82e2668ea1012c0b6017810623b80520868c8e07b81e20a0936a84385de01287567c4a38e84580c608181020b9993e63297826798aea09242e7098a43a6ac82878f78fa9081c8ee2fa82060a18bde0ff8faa8f799e10a1d93a5df84c21a342072fa88ee264867a3ea8fa27f28f02278a3b208182628f59975081d9721f59985031c0c62fa8aaa0a19a3d031c99200980c67ee8f79031c8ee3ea8fa27f28f022789c6a345a0ce655404b014805e0868c8e177a10e4da81ee04188ee02d804a02f8bea03193a20ca9381031cbea23b899219e8faa3e88fae7f28f0239e89e28ec8fe24df8fde09293368c680c68e78339012c04a08141fb845810105ee2821368379012d3c607882824daa10e05e8faa3b7a2f223b89922fa884e0129fca2788fa23c08f96392821a32385de0a081e284582a208e802607e892a0fa85ce0718da637682d107ec1e22489f5215d82fa30993a505ecbea2649fba3368b1a84599c5014c10623b899201780b60788052600817a1d581fa07082d632e82e63d68ce23378b0e2f5974e04089b681542e71d589820788fa23eb8f0239e82e65d38bd6146a3b231ca13257f8aae59e42e75a0961217887e90b5d0ae42a80ca5a841c3600898223b89922fa81c227887ca0b58fa23c0a3b231c95fe2a98aae3c296790b5e00e2f78cda5a78b0e258a11507ec05e05e87560149802078810602d95f63138cea08885a682ea2c2229892209680ba033813207e96a243296da7148287098810107ec0ce02e980223b89922fa81fa3ea8ede2138afa714876623b89923ea9fca27887ca3eb8e7a03380ba60090f2714874a0a182628f596d50a1d65e58385e609241fb8038bde42b9c525a7417b0149802041805e02d802605e930e4e38cba1608c263dd8f2606ec7328ce417b0149802041805e02d802657d8c4e08885a682e81328b0892221da33a4c393064c5882a17982623eb931a39e824a03192fd014c10623b899201780b607e8756030960606e8faa3e89fca3b78f0227887ca01496768338bd65d38179014d0b607895f6169a0ba248825a003805107ec10601780b607e80eb03a820707880be3fa8fee26c890e5d381ee146821e0968f527a340eb4c48bea20b81e223b899226e93c64e98fea3fb8cba7ee8276309820e3c98d563ea8eee36185761629fca3b7825a4ce89e221380ea03186e21d49a3507ec10601780b682e81324c481fa2fa80bd07ec9924e193c6)) (q (ReplayFast.packedGroup 6 0x8a8c89041df12145856101ac21a24381f235e89ae01a4087315805e04180862884107315805e05a863e00981060559fa6063df6a539416b04c863e315805e0b381060559fa64b24133315805e002410718f9bf20ae897e2339bfd021c04a021809a039899223b810605a962e05e9fba3e88f028ec813258a417b2f58bea5d3963d05ac04a02682ca0394107012809a039980222840e760080c70099641026c04a002408701e804b009804a0179a9a6cd92b24ad9a2a021809a35d9c1e843992e66f83ea03980c61d5821a50e97ea0d3a38e0469afe0c6837a6c687d27658bb676340c700980c66cd40e7017804a68a80860268d7664b83ea84399be70792b64ac80266cd8d2610483a20489b1a6bf87d2039875685197ea0d3831a0638379039da9a031c2ce57a409b017804a0099b366a682ca5c84087017804a515405f012805e05e80e604180c623b8d4e07887560308086086809a8519fa60a09f128e3977604a85de8458206199816a39b994a5e28a8667c420713084ba5d9416b5dd8d4e23b86663998e6e39d8e123ad8f027f2816a08183ea116831a24da3d65f442075d9935a641416b66099a620e9995021d6ae587966e17983ea165824a3998e6e3928f0217384de021968e2a3935a2a98f0a5b940875878c4e08885a615a8f220969f1a021a26e5b983fa2ab9df5031c106039817a017804a009929e4a999261d584ba68897e217983ea031821a026a14650ea3928e399b604a9af66b09b120c6845a3898839031c7565f885966499a2217992a64a7971a0308d2603186420be99b5031c1e233a85a60314107039817a017804a320810635380c21d596ae04c9776587968e13085e21998e6e3c084d24d6a1ee5b9410732080264a792a65c680c204c8d2666d84d20538c260839af687b9ac28d39b2222682e66c440e7017804a05a80e604184ba0b39515041c04a01780e604181a30b39561041c04a017817a05a80e6068a10e35388ee0b39086422951654f85e6160866639d9fca04884128f695b5039c16a05e805e0128026578929e4a9929a4a8992623f859a12e9a2217982c25c6a10e66d8c2608280e6199868e3998e6a39ba0363c08b3a1518a8e0c683221398a425f8812210484d66bd9b120418a0a3d08f662ad889a2ff41071cb83ea3308b362c58af5039c04a00995e2017817a166816a64984ba68885e60b0971a84399b60828c2670783ea4a9929e34984120e881226c49af608184d604180e677587ce6c8851a1459efe24f420766d99260c097e1039c0261359dd622680e505ac17a017804a05a8d76068cd4e030818b0b3949105ac17a017804a35d816905ec05e012818a068a3be05e89ba23b8d4e8cf821a8519fa684381ee04a85de4f6939a4ef80be0fa8582309868e20b86662fb8e6639b8e76384a0363928f027f2845a11882121738c7e6e0831a14e8e8a1b8879219b41a3062936a05e804a8cf805d062c04a4bd817a0b3805d05ec04a009944d05ac02657880b30b09719017c04a0099a92483921602c8282017816a078821a851a32250ea39288ca38e04a97a66989a4a6a1a07669d416b01299da02c805e35d98f60faa10e65a860a30980266a488ee485920e2749582163820a05e84120489a7669887d21cba3d63c4a0363ad8b3a0c5831a5e984d6068818a05a843d068c4d60a0811e0e38b0206886ee692889a6a1418b1129dde2089a4905ec04a02c805e843996a560820a6768d7663d83ea3099c1e0a09216483802634984120e8812269d834269884d63019a4a22694426a1416b163812a10e84420688b3a6928e4635fa2d9041cd760e884d6775818a144843502dc09e04aa11605a40b301299da485920e5b3805e2af8d2602c81e28c897a602d98f60fa8616041832a65a410707892164838cea57d85a682e8c52248825a02780ba03390f27b29c528d4829e3c3837604a816902dd2164838132134814e65a9a6287b8c260839a4a8d39a8622682e669d40b30099b59017d3fa012c0260128106017828202c81e2086a14607b812a02d9a1e6858d4a4f59f12845a38e67b9a0268387da2c6883a1a189e63ae40b704180b27e985de851812a4da821a04681e28438282017804a009817a70787567c4a1168e3834e08182561c08b060cf83ea0d8857a0c680b6199436365f8262664433f6448262640425766c8a0264897de6af9af26c3831a0de8b1a1f39d962e98bb677342073529f82324893e28b8d2a66c8a020c6837a1f3818f0639d8d05ec10602c936a086811a85181e28438282017804a00982060a393ba4e583ea05ea31a5028262845941d081d36a1b5821a046a146078a10e3529f8266c8a02081836216e933e1979dd674083b60f383c27609df674b8322291a1f902cc05e012802602c9a1e0b3955d02cc106843805e01280260958d760cf835226482ce420907e104812257095b22c6a43a1f4872e3ea9fca3ac8f4a1db88d602c868283643531a580264a5929266c95de648857e) (ReplayFast.packedGroup 6 0x352a09e21b84ba13086b240f92ce527812216f830e541826254043a782781da43082ce0e98d4a264886e40d94e2531903a53292ca236841204894de536a3d63c58f2a7db8e7a7ee8bd601787ee26141db35485aa81481da143805d0e9c5e217994f5084cade08441cb1708c3635481ca1498ca1049c09a00d804a01e8126288899239893720e8e14604a821a44f91428e3943a041988a61f8a0661a4127026804a00d853d026c1260e885ae02643a3049800a0128c368278d521b6837f078a3510d8c0160068f2d07cc9261708ca614881f20dc88ba9034343236a2610bec926147870a09641f3170892632985261489b4e89d8371049c036009812607c9a8e47d91fe35484f63008c0e14982f907cc12631381f226e800a01285aa21b8d5213e9f9e076802a0958bd63008c0e0d0958241594a6551957651d94fe55a899232e8f3239f86be20b88da09d824a0fa84b6185a2a62a88e523958e5a392895e0c59f5e3878eee3e5884e188845a117879a339868255b92da55c8b0e0df4343049800a01281f235481da13e802a095852613e802a0958c0e3008d520b190b20bec6be8d4a2a5095cd5216a8c4e13d9d9e8b041db15c8c3a126871d049c1f2009809a30d81266589a9207696c621b800a674860e4fc8d520ae86da25d825619098ee31b83220d08801095da423549a7e266882e09d8cba2d882e6134832a69b9a5a0608bd9074cac624e851a07441db00981266748026049957a07c979e0268c3635482560ae90c269098ee02881da03f800a0c884da0d841db009979e69080a24308c6e63b91fe47d9c1e048800a0c8834e31883ea70681bf0769d89049c09a30d81f2009886e002812656081be51d8d520ae86da25d83a20be81ad0e8cd52548954651d860e529800a19094fe0c888020ddc31a0d0c3ea2a59d850bed56a35495462d882e6134832a55b844609841bf026812607c958230d8d520ae90c255a83224b6800a55194fe0fa94a612d95220c690564169c1e10481220d3957255b9d7e1f58b1a0dd41270268c3607c886e06f8d521b68cc625f897625782ba0be81262be83a219088022d48b5e0d0881680787e613243a33548b620b984d20ca83430d082c65ad434323c80a20d087da0b196c25af8ab21ae86f64828e910d0c2c65ae432b2be8d522058bc633580161f842fb0b1960506fc00a0268c3607c8d520ae90c20c881be5e9996a6769a4a63d80a20c683ea4fe9c1e104834e69d837a70687d60649d8d06fc09a07c90c230d8d520ae88f2002886e26481be673977a46891a667080a24f1841204899ca0ca99c506fc99202681f24308c3635482ba23c886e26e803606f82fa657995202893a64619182264800a104812265699560cac7d60d042fb00d81f226e809a21b88f23548c360ae90c20c8899206f82fa00280260ca8a9a03f84da344836312d88f50cac58600280262be9c1e104834e0ca836268d98de2c68d160c683ea0de83777648baa763436326488f202883620c683ea0de9c1a06489de763436363a892a63998e20d0c6ba1cb86860cfcb1a838876d0cac282048881684591d245491e2145831a11941bf32e979a5da978e08281be4ce43233548afe0ef41bf20b975a43e90f643f91020028026104812271a97965e486ba1cb86862c69f62097829606f8a422f88c322cd82b50bec09a07c90c230d8d520ae800a0be97a665a99da63d93fa0e89c1e0c0c34e0ca42fb00282fa5da9182461993665498ba028826212d995604880fe1369c4d0bec00a0be977a67098c6028831a12d93c670784120d399ca7089dae1f5819277442fb0be83220be85860029c1e0c0834e0e8832a6388262637432b0c683ea76543230028a9a4e180fe13684b671343030a08afa707812284591d2145a21e81242fb002910243e978e098979204893390aecada04242573548c36304890a27e9f2e0af851613f974221c86761aa8016296424b09d83a5081c20655142131688c4e35487727e780f285784fa3008c0e00a821108ac02624b42131af804e85542070b1969507cc00a0128c3616f805e3008c0e1498ade3549f9e04cc0f2031c6be021e3526e1405f354877100dc9d20098c56017808600d813201e80c607c820631385a60888c4228883ee261983216585e61998e6a7db867a624883224389c65d3420707c80c6315805e04c807a00d808600987063108a2260883ee2618a7a30986660c6983208a8e6639b989280d8f025d3888621a41f30318c56017803600987564db40c7315805e04c803600981f253982c284380c507cc13200980362188c5601794e62889822309983208a82c26249ffe03140370218c56017800a01e8a22600899200d81f258b96264c0817a17987567ee89863eb8e7a09241f301ea10e08681ee05a93524d5a14a02f416b08681ee7e985de8518282078899201e88ee0098756041a116056898615489e23c58f2a7db8e7a09297f619e980900dc2ce6008c5651994ce84380365328c26)))) (q (q (q (ReplayFast.packedGroup 6 0xb7c4621168b4241982dd0cad4d215695c10b9cc8e1779c1e53f903e54493ee8f383a50afc2be16a823230fa2c233a82e50c8c1f684542e732385de5fe812a0468d2e32e92da4b383aa0fa80020b992e60c0cb424cc85590b9cfd25fe828205281f684592e2098943e4b742bf16a823230fa2c221b89d633a8a827078c8e8e381220e985de25582ba0c3891e2718ed10aecd2e32e89920ef82ba15681663f1834a56242bb569826256342b7208935d0a5c61218694f5097c39a54b42572d984aa16d41db00999d1072c02655641bf083882e09d88de1ae8e8a3bc8dce1e69e9905bc21a82e8a4e191816d04cc18677a40c70b382ca52440b35fe884275640ab4bd82ce4fe409b1f2a08d021c2227e985de00a805f02f93ee4f5404b319937100adfa22a090f1005c04a00581da00a40170098086005804a4a792a63cb95e202c809900ac026021801666d804a4a792a63cb95e2354886e6c89a222888c36430832264983ea00a97e20ae831a6b080a25139c1e048834e6bd9c1a1a181bd00ac01600980860268a2268899260fa84ba01283224a792a63cb95e215f83ce51340170128086026802600591ba46f8f2e556802a009886e68491be46e8f2e55688e6354801a30d90c201797860ae99ea02893d2266802646f91ba104812268282be67f405f00991be46e8d5216f805e2b780aa3cc8c02149850e22b86be3ed9b861558aa225783460e993d100dc02600ac2c25a9401b0099831005c04a021809a0098d5221b801600d80c604c802a0c8801a16b8256342948a41d95ce5438bd63008c0e565899a871824a1af8e526e19f5e2578976188884e56b86828ae92ed006c01a3548c3600982fe19088022a581ca1708ca270485222e28b720f141cb52d95363b3950d04cc0360068d5230d8132072892617081e20d89f9e7f141cb009a25504ccd5230da19e177985625d84fa2d8802600d80c6006886e32e837e0b984d252295ce52d82ba54d95be0ca827620b899a130959615e95ae21481827fd40c713894e500dc01a21b8d52009803600a832204c82563008c0e14982c243380c5062c23a0098d9d04cc02619582fe19082c2200968658583765994037009865606c80263548c360ae985625d8b620b984d20ca823e00d82c25c296de5bf83025bc40f31cb804f74586cd00dc2c2585401b3548c3616f983a0178ade0139f9e148801a2be802a133a129005c04a21b8d5230d8086026803600990c207281da0c881320ae801654394e60fa92ee00994b654395360c694e641d907a70781220d3885e56b9d8a2c68a6e764401707681ca3548c360ae802643083ee03c832221b818a22d801613680fe03e83ea2d69c2503ec0264e4401707681ca3548c360ae90c20c88026707834e0978016465916648b910a03e831a0fa80a2706425f07690c2707834e35484122be8c360ae832221b8cba00981220cf83ea09782960ac9d8277c88d20c687610a5c02621b90c20768d5230d82ba1048afa048833e0fa9c1e0d3832214584fe1468a5a22ba3525fe9b8604a8b2e1188e163888e1a80f8d7e39081ce251829665e9ab6082831a24c85490a5c0a20a599aa6678a1a66342970c6837a0619c19097c23e009910644397d65f2976e5eb97ba20b88e628689be1ae872e08286861f38b1a7d88b362cf82960978c2a2fc82b50cfc23e5d7991e63f991a643830323980a20afc6861f386ba1cb833d084d75e64798fe646990e028889d062c0260fb913244e807a62498226198986239857e028936e19984120488e6e621987a828980d04cc132012412725683c903cc5e217998bd02ac5be3038ad5012c08600d8026012989d021c09a0b28085013cd5230d85be2b7804e7e780f1021c09a049808602a90de4388f2e06240ab02a82ca42b90aa3cb81d30b39471013cf2e3548c3616f82120178ade01340ab0b28d5230d80aa07885ae8d486d902ac2ce0af80aa0c084c23528d5230d802640a902606b83c2074832251a83ea77a9e0e2e1864278685aa13d9dfe148839674e41d3409902a0af8d52615814e074947e09894790f0c5de179a19e51a430351890964268f2d02acd5230d85be60e82120178ade40a9026013c6da303a15e02a8d0e01342bf42794664288f2d099c222170876a1438265068d2fe84c9609021c126026a09e0af81a202681260af8a2207690c20c88d5282783020f0951654f83ea12e865e27792f670783ce52f834e0c6837a7639d822e5851602143cf16f84d677543c30b380990e9c2827e883c90c0c2ce545953e0fa84ba77a92f670784d60c094bd0afd0c2827886e35282ce0e99052533904e55592d604888da104954e5548b1a8f587d23c59f6e2798bde17d8bd60af43a70b38d4a07690c20c88d528278c360e983aa04c82ba0ef83ea77a84da7078afa0d39d960f0831a4119526048826254a43c352a902e098812252b43bf1ac903e4b3950204882625414133354a09e30d85be0178ade7e78c02303852604c43ab) (ReplayFast.packedGroup 6 0x98872e001886e332804d00ed08e561879e42492fa05584d2053819e56e882209895a1004c0020058026004864600e80063528c9621b996e0fa860a277829278193fe20888160108cca780403b00580121918002756803a23c82ce486921e4ff81220569a6609e9a7900ec01600486460a48002550908e561909254685f212e83ea36692fa77681222e995ba2c69e09004ccea0a082320008016009811a0ab812a00482ce63e921a48793fe0fa9c1e048815a0e99a6669e829a26c9a8a00e8d2600185aa342848a693809e227403b33a823200580260af8d6204c401308c82820ab8cea0008016009908e561879e42492fa707812205683a656e95ca26ca43a1f49ed65764003005800200e864a0048d2e009812e0b1827d004cd8234b899202682c60b3965a59d9f5611c8fba09c9f6e21f985290e8bd62c396ba0048145026c02606b8d8234b8992090809a3e5887e614a43a2f58b0e05489b6004a01e0b6897a22f409b3929f920929f5651b403b03788f200e82820008d2e32e89920b3812621f985290e8bd62c3809a3fa8fee4e993e630b86127d58cf60c8a08e3f193ea05887ca7f2a23a4f8869205f80be4fd882e2b68dea09786b65fe941608b839e03b409b055a1da134a30e177995630b809a06741273e58faa7e49fca7d589e24e987ca05584d206740df00e82820008d2e32e899200580de21f985290e8bd62c381264b685ee0d692d23f392e21748cf60c88fc64b981627f2a23a4b788061a480be4fb92f22b6825e5fe8d06232839e5fb9415097c47e1278bbd049d282055a1da13488ae8c385de3cd952a0408c2e06788da02640df34b89923e58faa7e49fca7d58aba17b8e2a4b4888205584d221689e100ec00200e80161918d2e00982ce323829203793864e99f563668fba3ef8d627db8e4221f82522f5839e4ce40df0058646756829232382ce23c8d2e32e89920098a82056828618683ea7838d620378fba3ef8fc67db8e427f2887e614a43a2788bd62c3839e0499c6a0949955037c61a7d5855a656403b00080161918d2e32e802632382920378fba7db887e2f5803a4b686464b392d236684ba35884220e784d900ec99234b8cba00080de3ee9f6e6148b0e90e80161918c8e2339d5a0a482960098a8205681260cd82ba358803a607412704882ea0b640df0a59f5633e94f62cb855a09792d1000cd2e009800203782c6049827f23c82ce06b90b242d814e5ae826290e96b63ea86ca09f41270378002005864e04941cf17b8de5004c9b60478b020fd83fa0048a121e1878a7bd88063cd86ad049c99234b82c623c80260b381ae379965a049985290e8b0e5ae881680789620478147845851e0b641270fa90b642c802606b8cea34b8cba2648f963ea8e4a7e49fca07385ce156a16e33e94d2278827213796be3078b2e24b87ca16a85665d482361ed874a04940df00080de04bcd2e264802606b812e1348146614a43a054814e0ba82f210d414704b814634b8f963ea9f927f28e2a220828a0b290260538152098a3d651e86ca520428b34b81467e48e2a222888232e89924159476053827686581522c2872a16d9571054d47e0b2956d051c5ee2fd40df0008d2e32e8016009864e06b824218683ea0378d622a4892e78382ca4fb81520fd94860a29c55037c5aa34b812e09082a222b88ca08d81460378f9621f8bd676789662ec8699037c61a32e8e4a7e4824a1568cfa0379481051c3ea18685aa0bd8cea34b89920449e0e72981463e5887e6148bd610989662ec8421051c61a32e8e4a7e4824a073855a33e948209c8b2e1ff814604987b50a8c2420fa861a16a8c3e34b8cba264856615b84de14183161738e5680f8e4a3878fba3e5855a33e985290e8b2e0a882d20b294823a0947d0b4d5723a0956d0a8c12a04483ba116424353f82ca51a412f3be9059000e2e604b82a208c828234b801600997fa323811a17782ce4e183ea00082d235893f6534817e3ee81fe7db9d0a21fa43a0908bd64f99c3a7bf83227c242d33fa8fee08c8c8e17797fa04a828233a8d2e32e886e30f85aa02f82d24fa814a07da1164f9826250f93e10b4cd2e2648b4215687a63ee87d67db981e4f842a323c823233a8d2e00580263a5a38e0468a820b382be35882860fa813228a8a324788b6e0d7413323ca38e0b382860fa811a5fe9fa270781220e980320a69cae0a89d0a144824274e9c3a10781310a1c28645481210afce9608c811a5fe9fa28e39c1e33a8c3e16aa2c204883a600c829a0a8c8f20b382860fa848a061805627d824673f9cfa1079c810a1d8e2639827b0a1a43904be2e60af827a08c97fa323811a04a85de00580263588d2e26492da4bc92ce12e8c228b783ea36c9dea7ce8fba3f081fe26c84da2f5a03e387886616885ce11688aa04b427b08c82a233a852e34b8cba2648a82323a38e5fe85de04a82e60fa832a3ee8fc280f9f6e38781ce173887e614827a5f38bce2928b1238c8e3637782de12e82d1)) (q (ReplayFast.packedGroup 6 0x2480060048002264a1460e8815605a4093012800200580926b78065012c09a012899201982ca004800202e964658a817a7e140bb0b285ee169974a59193ee58f409b01280660b280024c08012170804a26480660b2800232e809a078886e84f90a2427963e58a80e203380ba2369636714836e1f69639026e2b2004404b01985ee00480020868092026804903ac7ca2a9a04d012c1ee012409b00480167fc8012024806634b80022648e9605a83a1024e09e00440670008009011c16e07a8a4d004c00200280120b288a1004c00200280165098002019800200282ce011800200285ee32e8992005801253294ea4a09f864fb88ae2f58f3653840470008046019c0267da92c9011c00200282ce01140570c29261011c86e000800a17b807a32e899200594e223680124a094ca0809f567e1836e3ef8fca2f587ca3908e7a0e7898615e8f0619994c612c86e5004d03a40d807a08ca2e68e394c604894de05994d9000c0160098012358800600080460158066024806619281e21d58de25a482ca5c980ee070851a5d39711019c21a4a081ee4ff945a02f93c2160a1be3dd405707885a657d825a248805602481e202e80ce04980c20b29a9d015c5a608881e283ea2c257d89220968cea0a080de84581e60989411011c02600480022648046015806602685ee0b2930a4c99f864fb81b9026c016009800603a9ea5019c0560118016009801235880060008cba264a1467e9821a177864607b847e127806602f88da4fb93ba7d5836e0268fb9019c99205d8fba3f19f6e7f298522c38bc21f289e26e088ee6a0405701180160098012001800282e806601585ee0b280be4fb9325015d3121878055019c00207895f6248a0ba011801600980120019fa60a085de845805602f93ee0198262507405705f93f5010c07e13680f60158041011c01600980123588006000812e7fc864a011861e09d82ca030817665992064808fba11c9f6e63ca43a0539a5d011c756078823a264814617b9d1203b857614484fe1469d767969e9201181aa0718da236a8dc237b97ce5efa3027d540ef0969e6a02e898203b857a5a241471d590b642c80ca0c4412f07885a60888cea83e825a84ca2c202e80ce037812e0b280c269192060989c52697412f07885a609680ce02e822283ea2c284ca0ba1d5833a03b812e17ba2de165a30104bd0b671487f1037c22200a404f2b78fb1004c00282780160138012024d32e0b293fd004c04e00081e27ec821e005a09e24995f619285c2096a0fa21b80261d580ce0388a7204980121348186064a2760bf83861b4809235284ea3258cca65b831a77140930b2812e69340130058002078a09e7ec821e01385c209680ce0388126249a0fa21b8a721d588c20be95f6192a356009801232c85fe1438092037874e35284ea486862a65b878e7148716332853277140df0378145004c01600081e28279fb2087804e170825a03380e2049875600481470b297a9004cd260058002078a09e7ec821e01385c209680ce03881261d588c283e82fa24995f61928216004825600b80ae0dc82ca0bb9a4e714812f0989a65004e2760bf8011049d6d243990ea5ba8d4a71482625be404f00085c2078a0fa0be8016827892657d864a01381264c282ca4e9412734b81e2170a0fa24989921849f563eea03e7db887e6148bd62c38cb2329852a13785ce2ec83e60f1404f34b800217081e283e82fa005a09e24995f6192825a21b87560388a72013861e09d82ca04984d206181920e186d204b9e820549e86736875e5e4412f2e98bb20b68ca60f98bd61d6a02a21f41271d58d2e0789fb223085c283e82fa8d5892657d89920498cb217f9e6a2f580de024a0c25da8532772412707885c2038886e0d0825a033875634b9fb208788c283e82fa085892657da09e049825600b80ae04b8ca60dc8c0230390fa14da20a12b4127049976a11c9759013c00207885c2038875634b9fb208788ca83e82fa005a09e24995f6192825a21b80ee04c804e13481860738146054de6a077836a75d41471348d2e26480162e98bb22e48ca61a28bd621f83063ea8d8e7f29f86278967a1f5967d013c1e282785c27ec821e34b875603ba0fa0be892657d81460d9804d051e09e21b81e217080e204c9fb20878d2e1d580ee09680ce230a0fa0be821624995f6049825600b80ae04b837104cc8da23a96d902bcb821dd80ae882412f0338d2e24989920bba2928828ca60678bd61f2a1ae21f4127073a27600440ef09680ce06890964268262714960d004c5c20be81f20048bae044819d037c5c68a38391026c7ca7db8c0a2f0404f704a08a149a0f9010c0428f883b275e842a72f4043113840610240130f18b9a0dc40030058002004804e010403b13385a20058c3e2b78039013c2ce0b196d1010c012000801656182ca525403b3ec839e362401300080160098012264803a23c82ce486921e4ff8156134814e0679a661f288221ff8b1a0659a4e69e809e) (ReplayFast.packedGroup 6 0x13c4d216f8ade1e080164a082820558632089839e1498522065829e0f4a20225684827ae404700d84d20078002005802621b8046192825600b804e34c80660b0968658585fa1308655019d0760538039013c0361348016000801e21b8046192825632d8026002957a69f96c66589a6e239804a690891e2b68822000802647d84d2005864a095802e21b814e01f8d260428bca2f188c68cc8b4e2ca404713480264a0a1da0558202232822617783868c3869e00e80460139132608989261e988630b889a0209865013c02622d8d3232d804e17485fa3ee84c27dba43a5ee404f009976e03b998d011c4d247d9a7e6589a5a69b8c2e2268082690403b32d94e655e953656b8d320e040370078002005802600d803a2b785be21b804601980f601382c234c80265a19666017c4ba17e404f32d802663b96c665882760928c2e11c8e5a80f8d263748fba2f49e9a340942a29f404713585be2b7878200586462a092820e7a0d614880d20f8403b0098016000801e00d864621b803a011808601a804e34c83ee17e82c25a1404f5e796c6658825238f8249011c02600d864602c8292140815a0138046002404f32d802634c83ee22d85fa19998be511999d011d8ee31ba00900ec0265399536543806652d83ea0c682921409d8500dc6121cf9961007c002009805e00799d200d9559007c01e148803a134804e000886e017801e2f58026005809200e804603d800221b805e0078bd60098016024803a1488cea16a8046134802601e92762b68072020c82213482b621e40730bb807101fd1f605380b9011ccb6270802655e948a5738d32803827620b899a3e58eea7ce8dc67e4872a22582a633e85b6295403b0098016000805e024801e148850e1498bd621b85aa30f864e01982f68ff8566157975200e85b21e88d261ee83f2009823e01a9f363e58faa3928ede09296de5c286225bc403b08d85aa30f8026021806a89b835632a8a1e0fe807e2e982d9007c05e21b8002009801e0208046000886e017801e00e8082005802602480e203dc65600240e321b85aa30f8ed2020807b1348cb6009807a91280e234c82c258596f216480ef1309e7a3d640e369f9a5a69096c669b818202ec23e69f9a5a5b19a6e20ba43a09d8855024e44217b96c5020c4d232d802641e9076539957a556948a5738d3209d882e266814e91295ae56f88563d6401f017886e000801600984c6019801e011c036674401f000886e017801600984c601985aa19382f630f8ed233a801e2b784d61dc839e3499b66137850649880d202080468af89b62058d91011c04601a408300983f1011c0260fa85ce3928f9690e9a5a0b096f1007c06a02183ea16a8c3e3b48026011809202083fa0fd8a1e0078d1e0d5819a2ed8451020c3ea77b8246093840270b80822c74093044818677b824e70b4047011807d021c18a002407f0fa9dda12e84b65e7407b8af88168c381a601fa21e003406b00998ee0b09665019ccb62708026539957a556948a573950e0928d3209d882e2668e5a3928eee8e68f961ca95ae5cc9119017ccea21b85aa30f8002005802627582320a09c1e32397fa8b09fa28e3873a177802e04883a600c89560a68056017850e148856a025a26e0d5849a2478c8633ca1761df8bb9017c12a32d8ed2019821201a99d267a9a0a01799fd01ac12a084838e32d8086349807a32b8cca13a8c9e0ac83ea2c6806a2e79e11015cade135a20201540870e3812a08480860fa8092026c06a0618489024d7ae5ee84865f24087621987a25a986501ac3ea12d84a1019ccb655e95be54395ae565805f34c8969012c61e32d899a00440470448d6a0fd40130838c2e20b89c206f86dd000c016000801201196b20b2801600099de011c04a011801200082ca0788cb634b89924c3a3220b59602017881a5aa405f4c382d623690ae42a81e2170a2b2824a13e038967208780ce5a6836e71487da5a7404b0118cb634b8012000899200591a246993c60788aca7ec9eea170897284f821e18a993684c80ce30b99c20d09c52019a08d011c00200480460b281d1011c0120008205004c01200080164f78012005800247291ce01195660419f7e01a99f668b9a1a3508bea0ff943a68140470b38012005800267740130048002011804a086a09e7e981ee177805d012c046004800205740470048002005804a086804682782820789ff206d85a683e825a8b08085012c01232d8d2e00089927ff82ce55588da012a2e605584d2547819e1f2836d012d052413801602c812253e815a55386020599551004c0024f1804a00099d623b8cb634b8992004404b21b8049019c7da671404b32d8d2e000899267388da4f1801300580124a0993630b804a17786460aaa08e1348859012cc2e46991a20a0a0d66fca1da0c8815a63199c618999c9004d1a646882323a5a38e32398c604899ca177816667140030058002012809201980120cc40470868045004c04a00080164de80660058026))) (q (q (ReplayFast.packedGroup 6 0x2089e366b18a6e023403b005802600280024aa92ae053403700280260058002579801a00380238b9801f0b0971d006c00a0058026000800e22c873e0b0971e70780b2044801a16f85aa1f186460d39d85006c00a0058026000800e0b0971e02c81121cf88b200699ba191857e77b401b0028026005800200398a6689992a0b0971e02c813e0449c1e22c92aa4ab823233a83a600c829a015809a5f9400f002800200580266a5400b0098002005800e001801a008800a358801e00e93ee04d80c243490ce0329709007c03a7a992964a4989e1d597de130801e134814e792a1ee6bc864a6afa34e169883e6c7401f687971609d989e1938a026489e0e8e6811e8f8a01e6bc400b008801a00580260038d6200180026a3800a07696c611b809209da3960078fba5d3a03e7db85221d68cda10684167264023006802606b800200380160098006006802232d822a00e90ee3ee9f6e0398f5a00d80c243490ce05396f100dc002006800e0058026001802208a80e600e90ee3f28e7a00d81fe358864e7448026030948a5998246365403b91089fd00dc02600f80924fb8ad1008c02647d91fe6a3800a07696c630882760b886c669693f205398ed006c016009800e0018cb60008282006821a0789fa607b85de00780224fb90ee6248fba7db8f5a07e4023000800e0058026001801a08681ee7e985de0078cb651280367fc401f32d80266a3811669f401b0058026003800632d8002006801e0a38c22012803a26c886220d90ee0118fba3ef8fca7db8f023908e7a3d6866612c8c6a4bb941a4eda3761a48b3a2248aa6008a11100ee2e600e404b00f85ee319403f00981ca0c99a1100ec00200380160098006006801e0a3873e01190ee3f28e7a00992ee009859a29d8665007c07a006c28200580260038006000801a00f8c2200788624a0883630688ae43b8fba3ef9f6e3c0804a07f8f368458bd631d8039012c02668498924a29286050a43a0538101007dc1e0a08cb6009823233a805a8e397fa1cf8a8204a93ee43b8fba7db801e07f89b284583a646e913290e9255007da12624991e6c283ea007403f32d802662792924a59a1e00d99b20d49f560538fba1c49af100dda1e17b989e0a08232016a38e5fe8a026489b0e04a801f12e8301006c2820099a8e076848e3088cb60098dbe3068f9635c9f92016a16e63b40132378011003ccb6000802600785c2003801a00d81e221b81da65091be34c85d23ee9f6e3d699fe4f4802f84c88161b4400f005803e00d864a21b801e0788026000809200385c2824a0fa232802e3498d3219a9f9e65896c669088de0129a6e1a793f100bc1e2170a0fa249a13e1c2886e014802e32d80268ce899a01782764ed9f567e18fba2f5a03e8c2405f009932100bc1e2170a0fa249a13e1c2a092087821621b84d21d5a13209580ce29c802e017806279a405f84c84d283e892600980ae01c8ca6714a20a2f5823e2e39f861bc982266a997a79f998d014ccb6270802600291f265896c669f9f5609d899a3eea03e7db80521d6a43a3389f366078af2043867269040378ac801d003c01e0008016009800e00f8092193803621b817202f899a0179f862f5886e0788926170a09284fa0fa0e78ca6136831e1c39d0d017c0264ed403f827801d003c01e24985c20008016009a09e193803600387560028c42608826a261834e202400f00780160098002827864e00d809224985c2078886e1d5a1327eca0fa8d5a13e09a820223088ca90380ce29c803e30b805e0198816003406719380920198d323328c6e77140677d58fba80f9f6e90e990e09296f1017c67e00b90d21ff826d00fd962029919a62f968634c9c5209da39a66340370888c3e2c78265007c05e00d801e0008016009807e20d80667da843221b8d32315802602f806a4ed882e26688e60a08c2e174857e08285fa7e184923ee8fbe80684c22f58bf27db8e422b785be0e7911a1528c8e0ab840e01d803e0cb9df5017c002007803601f80260199f6a34c80264e4805e4ed407f007807b000817101ac02606c40370078036009a2e606b4037007800200993d2000801e005802605c873e011803606b4047009818d00dc02629d8c3e16a886e00d806603e80be011802640283ea0a0823234c8cea32d811a5fe812a0c0942e27b81f60c8848a50683b63d6856a3e584de1a8404734c83ea08c811a0119dd60a683d500dc2321368066009831e11a85aa4d0859200d940603f80a270f406700992ed011c232239899a0fa811a775824609383ae7098bd67a8802100dc5aa30f8ada2478ed214385220259bda6de83966f3401f0008026007803600681da0728d32011994217e82c213096a60139785011c1da34c801a009994201798cd00dc01e0008016009803613480462b785be1e0886e013864a095802e01a8066009802e134814e0c382c25a1970a5bf96f202296dd01ac02e21b84d216f8ade1e0802655e9a7e5b1996269b88e60129a42053830d) (ReplayFast.packedGroup 5 0x4c0060008a220028016009a09e086a1467e98d6207b800e004a2e601b85de34f93da02f94564ef8cbe26285820db80ea1be40130039fa6177a14604a821a34f81e2191a3be1698cea7d2825a24893da407901a4e6804232f83ea0c080da0529435003c21a0789ff21698cea096a0fa8b080dd001c002005802600396ce0049a9a00180c24fe4013000800e005800a4fe886e6a1898a17086065b399da32f9216078a13200ba2b284f9a4a698864a65a809e00487da04e9a761ff81d5003c0026768cbe0028016009a09e0869fa66a6800617781ee30888ee6a1898a82393fa0868002483921600981068e3943a3459a61002c00a0b3800200280c6002800255885ee32f8a2234f8016003953e7e38fba3f08fca80f8e1e39e801a422908602a84d2055814e06795b61f28822263896e0db401b558951612e83ea19985ce14c872202c400f00280025588a2208c859e17b8cbe34f84ba0fa80aa5fea38e04a8302571400b00080266d68002560800a65a820a30b800e7ff9a8620b958223c920e48589ba02a84d2055814e0679a6220887fe04e81966929a760278e8d003c002676958263d861a28883ea0b196ce32f800a65a920e485801619180aa0a49d5a048815a6989a761ba87d26928822781400b00080266d6a2e6000801600999da485920e56098f632f861a23c82c65b382320029a9a0018c4a02a8fc6048a38e7f29a628f59a75002c86e16a8cea08c828200098f628899da0fa9582483921602a811a0ab9c1e8e39fa20e980320a6848a03580b5000c00e0008026005800a006801e51481e24aa92ae134875605397e69029afa87b9ac68d39b261a1802266e9ff220d857a5c7864a6009e261709b39008c5a67ba8a3e0018d62794401f006800a0058026000800e514873e1d597e600799ba7fc86461f1857a5c798026ce85c284fa27676c401f07892aa7ba82221698cea6ce825a600802a5c7401b002801600980020039a26579801a351859a0b0971e00780228698f767ff9b25008c026008401f002802600580020039a26579801a0b0971e1668d4632e98a64aa92ae64a873e12e866639a9f6e3d69afa0489451006c00a00980160009b3a514800a009801600095e6003886e6c988e626698a600684d200d801e0b0971e05588920679afa1f288221ff81962c69ac66c5809e1a180f1007c00e0058026002800266e857e006803a00780020098016002800e6299afa2c684d221b9b26055804e067a40a)) (q (ReplayFast.packedGroup 3 0x2c00200980160019b3e6a49a2217b8a224a9929e64980b204884ba0fa812a0569af66c48b421cb84623888e1e35f8fc21eb888e1868cbe340942a2cb839a6c440070008016001800a5ca82ca00580060009aa1002c0060008016517801600180026a8800e0b395f1001c00200180128cf8012001800200280161d5801a00782ca134875634f96ae587972232f85ee16588ee87b86fa2ab96e5007cd3e1d082ca5ab961e59b8a8a5c8401b1d581e2170886e8aca09284fa13219288ca006869e0b296ae5c3968e5b981325c18cbe26287d60db401b89d82ca587968e202966d) (ReplayFast.packedGroup 2 0x1309ac26c89b361a185c28ac8a3e1929e41004ca22649944e6a481e26cf9a2232f800e1d5971a5f88276601838a6cd8e527eca2b2390820266d857a3c1400b00980060009a924a9929e0059b3e0b0944e5c6800a05384d28b981566bd99b60678c2e08288221ff9ac26c4889a7ff9b21))))) (q (ReplayFast.packedGroup 1 0x200980160018a2200295e2004944e6cf9a9268885ee4a9929e003875605384d25c697e26bda1ee8d39806) (ReplayFast.packedGroup 0 0x0)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2705:=zl 52 0 [53,54,60,36,20] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2803:=zu 54 0 [52,38,22] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3068:=zu 59 0 [57,43,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3340:=zb 2 0 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3469:=zb 15 0 (by decide)
  have Z3471:=zb 15 2 (by decide)
  have Z3473:=zb 15 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3510:=zb 19 2 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3538:=zb 22 1 (by decide)
  have Z3539:=zb 22 2 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3542:=zb 22 4 (by decide)
  have Z3543:=zb 22 5 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3560:=zb 24 4 (by decide)
  have Z3561:=zb 24 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3594:=zb 28 3 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3649:=zb 34 4 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  intro h8 h16 h70 h78 h90 h94 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u93 := (R u94 (R u90 (R u78 (zu 29 1 [28,25,13] (by decide)) 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 (zu 29 1 [31,25,13] (by decide)) 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 (zu 29 1 [25,21,13] (by decide)) 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 (zu 29 1 [25,13,61] (by decide)) 78) 90) 94)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29484 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zp true [7,41] [32] 0 1 (by decide)) u8 8),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R (R Z1093 u86 86) u93 93),(R (zp true [7,35,41] [] 0 0 (by decide)) u8 8),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2086,(R (zp true [21,22,37] [] 0 0 (by decide)) u86 86),Z2086,Z2086⟩,⟨(R u90 Z2976 90),(zp false [30,63] [40] 1 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z193,(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),Z193,Z193⟩,⟨(R u90 Z1335 90),(zp true [11,22,35] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨bk107.2.1.2.1.2.2,(zp true [22,35,59] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3237,(zp false [9,20,27] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z512,(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),Z512,Z512⟩,⟨Z1581,(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),Z1581,Z1581⟩,⟨bk49.1.1.1.1.2.1,(R (zp true [28,37,59] [] 0 0 (by decide)) u93 93),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,⟨Z3506,(zp false [20,30,33] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨(R Z907 u26 26),(R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u86 86),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1863,(zp true [14,38,59] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.1.2.2.2.2,(zp true [37,59,62] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 44 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [11,22] [32] 0 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1158,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u126 126),Z1158,Z1158⟩,⟨Z2155,(R (R (zp true [21,31,38] [] 0 0 (by decide)) u86 86) u96 96),Z2155,Z2155⟩,⟨bk107.2.2.2.1.1,(zp false [3,23,30] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z329,(R (zp true [21,59] [32] 0 1 (by decide)) u86 86),Z329,Z329⟩,⟨Z1382,(zp true [11,26,62] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk45.1.2.1.2.2.1,(R (zp true [26,28,47] [] 0 0 (by decide)) u93 93),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3276,(zp false [17,23,30] [] 0 0 (by decide)),Z3276,Z3276⟩⟩,⟨⟨(R u16 Z576 16),(zp true [37,38] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1619 u93 93) u96 96),(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),(R (R Z1619 u93 93) u96 96),(R (R Z1619 u93 93) u96 96)⟩,⟨bk49.1.2.2.1.1,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3575,(zp false [23,30,33] [] 0 0 (by decide)),Z3575,Z3575⟩⟩,⟨⟨Z971,(R (zp true [7,19,47] [] 0 0 (by decide)) u8 8),Z971,Z971⟩,⟨bk109.1.1.2.1.1,(R (zp true [19,21,38] [] 0 0 (by decide)) u86 86),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2807,(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),Z2807,Z2807⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [11,59] [32] 0 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1185,(zp true [11,14,38] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨bk43.2.1.1.1.1,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u86 86) u126 126),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3078,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),Z3078,Z3078⟩⟩,⟨⟨Z351,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),Z351,Z351⟩,⟨Z1420,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1420,Z1420⟩,⟨(R u109 Z2328 109),(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,(zp false [18,20,27] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [38,62] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1731,(zp true [14,26,41] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.2.1.1.2.2.2,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3633,(zp false [30,33,63] [] 0 0 (by decide)),Z3633,Z3633⟩⟩,⟨⟨Z998,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u93 93),Z998,Z998⟩,⟨(R Z1992 u70 70),(R (zp true [19,28,41] [] 0 0 (by decide)) u93 93),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u120 Z2871 120),(zp false [17,27] [46] 0 1 (by decide)),(R u120 Z2871 120),(R u120 Z2871 120)⟩,(zb 59 3 (by decide))⟩⟩,⟨⟨⟨Z174,(zp true [14,38] [32] 0 1 (by decide)),Z174,Z174⟩,⟨Z1212,(zp true [11,19,62] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨bk107.2.1.1.1.2.1,(zp true [22,26,59] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [5,24,30] [] 0 0 (by decide)) u70 70),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨Z474,(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),Z474,Z474⟩,⟨(R u90 Z1455 90),(zp true [11,38,59] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp true [28,31,35] [] 0 0 (by decide)) u93 93) u96 96),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3439,(zp false [18,27,63] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨bk43.1.1.2.2.1.1,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨(R u120 Z2661 120),(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(zb 38 3 (by decide))⟩,⟨⟨Z1027,(R (zp true [7,26,62] [] 0 0 (by decide)) u8 8),Z1027,Z1027⟩,⟨Z2047,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z2047,Z2047⟩,⟨(R u120 Z2890 120),(zp false [20,57] [40] 1 0 (by decide)),(R u120 Z2890 120),(R u120 Z2890 120)⟩,(zb 62 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zp true [7,59] [32] 0 0 (by decide)) u8 8),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1101,(R (zp true [7,35,62] [] 0 0 (by decide)) u8 8),Z1101,Z1101⟩,⟨Z2090,(R (zp true [21,22,59] [] 0 0 (by decide)) u86 86),Z2090,Z2090⟩,⟨(R u90 Z2988 90),(zp false [3,17,30] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [19,47] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u94 (R u90 Z1344 90) 94),(zp true [11,22,59] [] 0 0 (by decide)),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨bk107.2.1.2.2.2.1,(zp true [22,37,59] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3258,(zp false [9,30,63] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (zp true [31,61] [32] 0 0 (by decide)) u96 96) u126 126),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1585,(zp true [14,19,41] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.1.1.2.2.1,(R (zp true [28,41,47] [] 0 0 (by decide)) u93 93),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3536,(zp false [20,33,53] [] 0 0 (by decide)),Z3536,Z3536⟩⟩,⟨⟨(R Z932 u86 86),(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u96 96),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1884,(zp true [14,41,62] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2743,(R (zp true [38,47,61] [] 0 0 (by decide)) u126 126),Z2743,Z2743⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1166,(R (zp true [7,47,62] [] 0 0 (by decide)) u8 8),Z1166,Z1166⟩,⟨Z2177,(R (R (R (zp true [21,31,61] [] 0 0 (by decide)) u86 86) u96 96) u126 126),Z2177,Z2177⟩,⟨Z3047,(zp false [3,27,33] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨Z333,(R (zp true [22,31] [16] 1 0 (by decide)) u96 96),Z333,Z333⟩,⟨Z1393,(R (zp true [11,28,38] [] 0 0 (by decide)) u93 93),Z1393,Z1393⟩,⟨bk109.1.2.2.2.2.2,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u120 Z3295 120),(zp false [17,24,30] [] 0 0 (by decide)),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z589,(zp true [37,41] [32] 0 1 (by decide)),Z589,Z589⟩,⟨(R u16 Z1631 16),(zp true [14,22,26] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk49.1.2.2.2.2.2,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3593,(zp false [23,33,63] [] 0 0 (by decide)),Z3593,Z3593⟩⟩,⟨⟨Z984,(R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u86 86),Z984,Z984⟩,⟨Z1944,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u86 86) u126 126),Z1944,Z1944⟩,⟨(R u120 Z2818 120),(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(zb 52 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [11,62] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1191,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z1191,Z1191⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3097,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),Z3097,Z3097⟩⟩,⟨⟨Z398,(zp true [26,38] [32] 0 1 (by decide)),Z398,Z398⟩,⟨Z1430,(zp true [11,35,41] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk45.2.2.1.1.2.2,(zp true [26,37,59] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3357,(zp false [18,20,53] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [47,59] [16] 1 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1768,(zp true [14,26,62] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.2.1.2.1.1,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u126 126),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3653,(zp false [30,57,63] [] 0 0 (by decide)),Z3653,Z3653⟩⟩,⟨⟨Z1003,(R (zp true [7,22,47] [] 0 0 (by decide)) u8 8),Z1003,Z1003⟩,⟨Z2002,(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),Z2002,Z2002⟩,⟨(R u120 Z2875 120),(zp false [20,23] [40] 1 0 (by decide)),(R u120 Z2875 120),(R u120 Z2875 120)⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨Z179,(zp true [14,47] [32] 0 1 (by decide)),Z179,Z179⟩,⟨(R u120 Z1237 120),(R (R (zp true [11,21,31] [] 0 0 (by decide)) u86 86) u96 96),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u107 Z2241 107),(R (zp true [22,28,59] [] 0 0 (by decide)) u93 93),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3169,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),Z3169,Z3169⟩⟩,⟨⟨(R u90 Z488 90),(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1488 u30 30),(zp true [11,41,59] [] 0 0 (by decide)),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u96 96),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3465,(zp false [18,39,63] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R (zp true [7,11,26] [] 0 0 (by decide)) u8 8),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2668,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z2668,Z2668⟩,(zb 41 1 (by decide))⟩,⟨⟨Z1037,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u93 93),Z1037,Z1037⟩,⟨Z2051,(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),Z2051,Z2051⟩,⟨Z2942,(zp false [23,27] [46] 0 1 (by decide)),Z2942,Z2942⟩,(R (zp true [7,11] [32] 0 1 (by decide)) u8 8)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (zp true [7,62] [32] 0 1 (by decide)) u8 8),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1108,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u126 126),Z1108,Z1108⟩,⟨(R u120 Z2094 120),(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨bk43.2.2.2.2.1.2,(zp false [3,18,63] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z244 u70 70),(R (R (zp true [21,31] [16] 1 0 (by decide)) u86 86) u96 96),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u94 (R u90 Z1351 90) 94),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨bk107.2.1.1.2.2.1,(zp true [22,47,59] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3263,(zp false [17,18,51] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [35,37] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1589,(zp true [14,19,62] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.1.2.2.1,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u93 93) u126 126),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3542,(zp false [23,24,30] [] 0 0 (by decide)),Z3542,Z3542⟩⟩,⟨⟨Z954,(R (zp true [7,14,47] [] 0 0 (by decide)) u8 8),Z954,Z954⟩,⟨Z1888,(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),Z1888,Z1888⟩,⟨(R u120 Z2763 120),(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),(R u120 Z2763 120),(R u120 Z2763 120)⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [11,37] [32] 0 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1172,(zp true [11,14,19] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z2201,(R (zp true [21,35,41] [] 0 0 (by decide)) u86 86),Z2201,Z2201⟩,⟨Z3065,(zp false [3,27,63] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨Z340,(zp true [22,41] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1408,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z1408,Z1408⟩,⟨bk109.1.2.2.1.2,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R (R Z3313 u96 96) u126 126),(zp false [17,27,53] [] 0 0 (by decide)),(R (R Z3313 u96 96) u126 126),(R (R Z3313 u96 96) u126 126)⟩⟩,⟨⟨(R Z614 u80 80),(R (zp true [37,61] [16] 1 0 (by decide)) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u16 Z1645 16),(zp true [14,22,41] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3613,(zp false [27,30,53] [] 0 0 (by decide)),Z3613,Z3613⟩⟩,⟨⟨Z989,(R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u86 86),Z989,Z989⟩,⟨Z1959,(zp true [19,22,59] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R u120 Z2822 120),(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),(R u120 Z2822 120),(R u120 Z2822 120)⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨Z161,(R (zp true [14,21] [32] 0 1 (by decide)) u86 86),Z161,Z161⟩,⟨Z1196,(zp true [11,19,26] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u86 86) u126 126),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3101,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),Z3101,Z3101⟩⟩,⟨⟨(R Z404 u80 80),(R (R (zp true [28,31] [16] 1 0 (by decide)) u93 93) u96 96),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u90 Z1441 90),(zp true [11,35,62] [] 0 0 (by decide)),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk109.2.2.1.1.1,(zp true [26,38,59] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3412,(zp false [18,23,39] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨Z724,(R (zp true [47,61] [32] 0 0 (by decide)) u126 126),Z724,Z724⟩,⟨Z1778,(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),Z1778,Z1778⟩,⟨Z2626,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u96 96) u126 126),Z2626,Z2626⟩,(zb 36 2 (by decide))⟩,⟨⟨Z1009,(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u93 93),Z1009,Z1009⟩,⟨Z2018,(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),Z2018,Z2018⟩,⟨(R u120 Z2880 120),(zp false [20,27] [46] 0 1 (by decide)),(R u120 Z2880 120),(R u120 Z2880 120)⟩,(zb 61 2 (by decide))⟩⟩,⟨⟨⟨Z185,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z185,Z185⟩,⟨Z1266,(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),Z1266,Z1266⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [22,31,37] [] 0 0 (by decide)) u96 96),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R Z3182 u30 30),(zp false [6,18,23] [] 0 0 (by decide)),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1573,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),Z1573,Z1573⟩,⟨Z2456,(R (zp true [28,35,38] [] 0 0 (by decide)) u93 93),Z2456,Z2456⟩,⟨Z3488,(zp false [20,23,53] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,11,37] [] 0 0 (by decide)) u8 8),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1843,(zp true [14,35,59] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨(R u120 Z2673 120),(zp true [37,41,47] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩,(zb 41 5 (by decide))⟩,⟨⟨Z1041,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u96 96),Z1041,Z1041⟩,⟨(R u120 Z2078 120),(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2952,(zp false [23,63] [46] 0 1 (by decide)),Z2952,Z2952⟩,(R (zp true [7,26] [32] 0 1 (by decide)) u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(zp true [11,19] [32] 0 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,(R (zp true [7,38,59] [] 0 0 (by decide)) u8 8),Z1148,Z1148⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp true [21,28,47] [] 0 0 (by decide)) u86 86) u93 93),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk43.2.2.1.2.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z318,(R (zp true [21,47] [16] 1 0 (by decide)) u86 86),Z318,Z318⟩,⟨Z1362,(zp true [11,26,41] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk45.1.2.2.2.2.1,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3268,(zp false [17,20,30] [] 0 0 (by decide)),Z3268,Z3268⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [35,47] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1615,(R (R (zp true [14,21,31] [] 0 0 (by decide)) u86 86) u96 96),Z1615,Z1615⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u93 93) u126 126),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3560,(zp false [23,27,51] [] 0 0 (by decide)),Z3560,Z3560⟩⟩,⟨⟨Z960,(R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u86 86),Z960,Z960⟩,⟨bk45.1.1.2.2.2.2,(R (R (zp true [19,21,28] [] 0 0 (by decide)) u86 86) u93 93),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2802,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z2802,Z2802⟩,(zb 48 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [11,41] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1179,(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),Z1179,Z1179⟩,⟨Z2205,(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),Z2205,Z2205⟩,⟨Z3074,(zp false [3,33,51] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨Z346,(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),Z346,Z346⟩,⟨Z1412,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1412,Z1412⟩,⟨bk109.1.2.1.2.2.1,(zp true [26,35,37] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3322,(zp false [17,30,54] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z618,(zp true [38,41] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.2.1.1.1.1,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3617,(zp false [27,33,63] [] 0 0 (by decide)),Z3617,Z3617⟩⟩,⟨⟨Z993,(R (R (zp true [7,21,59] [] 0 0 (by decide)) u8 8) u86 86),Z993,Z993⟩,⟨Z1965,(zp true [19,26,59] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R u120 Z2867 120),(zp false [17,20] [40] 1 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(zb 59 0 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1201,(zp true [11,19,41] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u86 86) u126 126),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3105,(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),Z3105,Z3105⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(R (zp true [28,38] [32] 0 1 (by decide)) u93 93),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1448,(zp true [11,37,59] [] 0 0 (by decide)),Z1448,Z1448⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp true [26,47,59] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3433,(zp false [18,27,30] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [59,61] [16] 1 0 (by decide)) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1782,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1782,Z1782⟩,⟨(R Z2650 u56 56),(zp true [35,38,41] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zb 37 4 (by decide))⟩,⟨⟨Z1019,(R (zp true [7,26,41] [] 0 0 (by decide)) u8 8),Z1019,Z1019⟩,⟨Z2029,(zp true [19,35,59] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨(R u120 Z2884 120),(zp false [20,51] [40] 1 0 (by decide)),(R u120 Z2884 120),(R u120 Z2884 120)⟩,(zb 62 0 (by decide))⟩⟩,⟨⟨⟨Z189,(R (zp true [19,21] [32] 0 1 (by decide)) u86 86),Z189,Z189⟩,⟨(R u90 Z1283 90),(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk43.2.1.2.2.1.2,(R (zp true [22,31,59] [] 0 0 (by decide)) u96 96),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3232,(zp false [6,27,33] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨(R u90 Z501 90),(R (zp true [31,47] [16] 0 0 (by decide)) u96 96),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1577,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1577,Z1577⟩,⟨(R Z2484 u80 80),(R (R (zp true [28,35,61] [] 0 0 (by decide)) u93 93) u126 126),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3495,(zp false [20,27,33] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,11,59] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1858,(zp true [14,37,47] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk49.2.2.1.1.1,(zp true [37,47,59] [] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩,(zb 42 3 (by decide))⟩,⟨⟨Z1056,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u96 96),Z1056,Z1056⟩,⟨Z2082,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z2082,Z2082⟩,⟨Z2963,(zp false [27,63] [40] 1 0 (by decide)),Z2963,Z2963⟩,(R (zp true [7,35] [32] 0 1 (by decide)) u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (zp true [7,47] [16] 1 0 (by decide)) u8 8),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1096,(R (zp true [7,35,47] [] 0 0 (by decide)) u8 8),Z1096,Z1096⟩,⟨(R u120 Z2087 120),(R (zp true [21,22,38] [] 0 0 (by decide)) u86 86),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u90 Z2982 90),(zp false [30,63] [46] 0 1 (by decide)),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z194,(zp true [19,47] [16] 0 0 (by decide)),Z194,Z194⟩,⟨(R u94 (R u90 Z1338 90) 94),(zp true [11,22,37] [] 0 0 (by decide)),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3238,(zp false [9,20,30] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1582,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1582,Z1582⟩,⟨bk49.1.1.2.1.2.2,(R (zp true [28,37,62] [] 0 0 (by decide)) u93 93),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3510,(zp false [20,30,39] [] 0 0 (by decide)),Z3510,Z3510⟩⟩,⟨⟨(R Z908 u26 26),(R (zp true [7,14,22] [] 0 0 (by decide)) u8 8),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1867,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1867,Z1867⟩,⟨bk113.2.1.2.2.2.1,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 44 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [11,26] [16] 1 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1160,(R (zp true [7,41,62] [] 0 0 (by decide)) u8 8),Z1160,Z1160⟩,⟨Z2169,(R (R (zp true [21,31,41] [] 0 0 (by decide)) u86 86) u96 96),Z2169,Z2169⟩,⟨bk107.2.2.1.2.2.2,(zp false [3,23,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z330,(R (R (zp true [21,61] [16] 1 0 (by decide)) u86 86) u126 126),Z330,Z330⟩,⟨Z1383,(R (R (zp true [11,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1383,Z1383⟩,⟨bk45.1.2.1.2.1,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3277,(zp false [17,23,51] [] 0 0 (by decide)),Z3277,Z3277⟩⟩,⟨⟨(R u16 Z577 16),(zp true [37,41] [16] 0 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1620 u93 93) u96 96),(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),(R (R Z1620 u93 93) u96 96),(R (R Z1620 u93 93) u96 96)⟩,⟨bk49.1.2.1.2.1,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3578,(zp false [23,30,53] [] 0 0 (by decide)),Z3578,Z3578⟩⟩,⟨⟨Z972,(R (zp true [7,19,59] [] 0 0 (by decide)) u8 8),Z972,Z972⟩,⟨bk109.1.1.2.1.2,(R (zp true [19,21,41] [] 0 0 (by decide)) u86 86),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2810 u56 56),(zp false [20] [40,46] 1 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1186,(zp true [11,14,41] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [21,38,47] [] 0 0 (by decide)) u86 86),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3090,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z3090,Z3090⟩⟩,⟨⟨Z385,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),Z385,Z385⟩,⟨Z1421,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),Z1421,Z1421⟩,⟨Z2329,(zp true [26,37,38] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3340,(zp false [18,20,30] [] 0 0 (by decide)),Z3340,Z3340⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [41,47] [16] 1 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1742,(zp true [14,26,47] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3639,(zp false [30,39,63] [] 0 0 (by decide)),Z3639,Z3639⟩⟩,⟨⟨Z1000,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u96 96),Z1000,Z1000⟩,⟨(R Z1993 u70 70),(R (zp true [19,28,47] [] 0 0 (by decide)) u93 93),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u120 Z2872 120),(zp false [17,53] [46] 0 1 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩,(zb 59 4 (by decide))⟩⟩,⟨⟨⟨Z175,(zp true [14,41] [16] 1 0 (by decide)),Z175,Z175⟩,⟨(R (R Z1227 u8 8) u56 56),(R (zp true [11,21,22] [] 0 0 (by decide)) u86 86),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u93 93) u96 96),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R (zp true [28,61] [32] 0 1 (by decide)) u93 93) u126 126),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1459,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1459,Z1459⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp true [28,31,37] [] 0 0 (by decide)) u93 93) u96 96),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3460,(zp false [18,30,33] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [7,11,14] [] 0 0 (by decide)) u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1807,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z1807,Z1807⟩,⟨Z2662,(zp true [35,47,62] [] 0 0 (by decide)),Z2662,Z2662⟩,(zb 38 4 (by decide))⟩,⟨⟨Z1028,(R (R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u93 93) u96 96),Z1028,Z1028⟩,⟨Z2048,(zp true [19,37,62] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u120 Z2891 120),(zp false [20,63] [40] 1 0 (by decide)),(R u120 Z2891 120),(R u120 Z2891 120)⟩,(zb 62 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [7,59] [32] 0 1 (by decide)) u8 8),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1102,(R (zp true [7,37,41] [] 0 0 (by decide)) u8 8),Z1102,Z1102⟩,⟨(R u120 Z2091 120),(R (R (zp true [21,22,61] [] 0 0 (by decide)) u86 86) u126 126),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u90 Z2992 90),(zp false [3,17,63] [] 0 0 (by decide)),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [19,59] [16] 1 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u94 (R u90 Z1345 90) 94),(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨bk107.2.1.2.2.2.2,(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3260,(zp false [9,33,39] [] 0 0 (by decide)),Z3260,Z3260⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1586,(zp true [14,19,47] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.1.1.1.2.2,(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3538,(zp false [20,33,63] [] 0 0 (by decide)),Z3538,Z3538⟩⟩,⟨⟨Z936,(R (zp true [7,14,35] [] 0 0 (by decide)) u8 8),Z936,Z936⟩,⟨Z1885,(zp true [14,47,59] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2744,(zp true [38,47,62] [] 0 0 (by decide)),Z2744,Z2744⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1167,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u126 126),Z1167,Z1167⟩,⟨Z2178,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u86 86) u96 96),Z2178,Z2178⟩,⟨Z3052,(zp false [3,27,39] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z334,(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),Z334,Z334⟩,⟨Z1397,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),Z1397,Z1397⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3296,(zp false [17,27,30] [] 0 0 (by decide)),Z3296,Z3296⟩⟩,⟨⟨Z593,(zp true [37,47] [16] 1 0 (by decide)),Z593,Z593⟩,⟨(R u16 Z1635 16),(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk49.1.2.2.2.2.1,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3594,(zp false [23,53,63] [] 0 0 (by decide)),Z3594,Z3594⟩⟩,⟨⟨Z985,(R (R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u86 86) u93 93),Z985,Z985⟩,⟨Z1949,(R (zp true [19,21,62] [] 0 0 (by decide)) u86 86),Z1949,Z1949⟩,⟨(R u120 Z2819 120),(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),(R u120 Z2819 120),(R u120 Z2819 120)⟩,(zb 53 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [14,19] [16] 1 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1192,(zp true [11,14,62] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u86 86) u126 126),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3098,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z3098,Z3098⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(zp true [26,47] [16] 1 0 (by decide)),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1431,(zp true [11,35,47] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk45.2.1.2.2.1,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3373,(zp false [18,20,63] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(zp true [47,59] [32] 0 1 (by decide)),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1772,(R (R (zp true [14,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1772,Z1772⟩,⟨bk113.2.1.1.1.2.2,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3654,(zp false [33,39,57] [] 0 0 (by decide)),Z3654,Z3654⟩⟩,⟨⟨Z1004,(R (zp true [7,22,59] [] 0 0 (by decide)) u8 8),Z1004,Z1004⟩,⟨Z2006,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z2006,Z2006⟩,⟨(R u120 Z2876 120),(zp false [20,23] [46] 0 1 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩,(zb 61 0 (by decide))⟩⟩,⟨⟨⟨Z180,(zp true [14,59] [16] 1 0 (by decide)),Z180,Z180⟩,⟨(R u120 Z1246 120),(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2242,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z2242,Z2242⟩,⟨Z3179,(R (zp false [5,30,54] [] 0 0 (by decide)) u70 70),Z3179,Z3179⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1489 u30 30),(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp true [28,31,59] [] 0 0 (by decide)) u93 93) u96 96),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3469,(zp false [20,23,27] [] 0 0 (by decide)),Z3469,Z3469⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u93 93),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1837,(zp true [14,35,38] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2669,(zp true [37,38,41] [] 0 0 (by decide)),Z2669,Z2669⟩,(zb 41 2 (by decide))⟩,⟨⟨Z1038,(R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u93 93),Z1038,Z1038⟩,⟨Z2054,(zp true [19,41,47] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2946,(zp false [23,30] [46] 0 1 (by decide)),Z2946,Z2946⟩,(R (zp true [7,14] [32] 0 1 (by decide)) u8 8)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [11,14] [16] 1 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1111,(R (zp true [7,37,62] [] 0 0 (by decide)) u8 8),Z1111,Z1111⟩,⟨(R u120 Z2095 120),(R (zp true [21,26,59] [] 0 0 (by decide)) u86 86),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨bk43.2.2.2.1.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R (zp true [21,31] [32] 0 0 (by decide)) u86 86) u96 96),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u94 (R u90 Z1352 90) 94),(zp true [11,26,35] [] 0 0 (by decide)),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨bk107.2.2.1.1.1,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3264,(zp false [17,18,63] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [35,38] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1590,(R (zp true [14,21,22] [] 0 0 (by decide)) u86 86),Z1590,Z1590⟩,⟨bk113.1.1.2.1.2.1,(R (zp true [28,47,62] [] 0 0 (by decide)) u93 93),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3543,(zp false [23,27,30] [] 0 0 (by decide)),Z3543,Z3543⟩⟩,⟨⟨Z957,(R (zp true [7,14,59] [] 0 0 (by decide)) u8 8),Z957,Z957⟩,⟨Z1889,(zp true [14,59,62] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u120 Z2772 120),(zp true [41,47,62] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨(R Z87 u70 70),(zp true [11,38] [32] 0 0 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1173,(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),Z1173,Z1173⟩,⟨Z2202,(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),Z2202,Z2202⟩,⟨Z3067,(zp false [3,30,39] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z341,(zp true [22,47] [16] 1 0 (by decide)),Z341,Z341⟩,⟨Z1409,(R (zp true [11,28,62] [] 0 0 (by decide)) u93 93),Z1409,Z1409⟩,⟨bk109.2.1.1.1.2,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3317,(zp false [17,27,63] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨Z615,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z615,Z615⟩,⟨(R Z1647 u30 30),(zp true [14,22,47] [] 0 0 (by decide)),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨bk113.1.2.1.2.2.1,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3614,(zp false [27,30,54] [] 0 0 (by decide)),Z3614,Z3614⟩⟩,⟨⟨Z990,(R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u86 86),Z990,Z990⟩,⟨Z1961,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1961,Z1961⟩,⟨(R u120 Z2823 120),(R (zp false [5,63] [46] 0 1 (by decide)) u70 70),(R u120 Z2823 120),(R u120 Z2823 120)⟩,(zb 57 0 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(zp true [14,22] [32] 0 1 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1197,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z1197,Z1197⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [21,47,62] [] 0 0 (by decide)) u86 86),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3102,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z3102,Z3102⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R (R (zp true [28,31] [32] 0 1 (by decide)) u93 93) u96 96),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R u90 Z1442 90),(zp true [11,37,38] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk109.2.1.2.2.2.2,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3415,(zp false [18,23,51] [] 0 0 (by decide)),Z3415,Z3415⟩⟩,⟨⟨Z750,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z750,Z750⟩,⟨Z1779,(R (zp true [14,28,47] [] 0 0 (by decide)) u93 93),Z1779,Z1779⟩,⟨Z2628,(zp true [35,37,41] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 37 0 (by decide))⟩,⟨⟨Z1010,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u96 96),Z1010,Z1010⟩,⟨Z2020,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z2020,Z2020⟩,⟨(R u120 Z2881 120),(zp false [20,30] [40] 1 0 (by decide)),(R u120 Z2881 120),(R u120 Z2881 120)⟩,(zb 61 3 (by decide))⟩⟩,⟨⟨⟨Z186,(zp true [14,62] [16] 1 0 (by decide)),Z186,Z186⟩,⟨Z1267,(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),Z1267,Z1267⟩,⟨bk43.2.1.2.1.1,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R Z3183 u30 30),(zp false [6,20,23] [] 0 0 (by decide)),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u78 Z498 78),(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1574,(zp true [11,47,62] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨Z2478,(R (zp true [28,35,41] [] 0 0 (by decide)) u93 93),Z2478,Z2478⟩,⟨Z3489,(zp false [20,23,54] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,11,38] [] 0 0 (by decide)) u8 8),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1847,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1847,Z1847⟩,⟨Z2674,(zp true [37,41,59] [] 0 0 (by decide)),Z2674,Z2674⟩,(zb 42 0 (by decide))⟩,⟨⟨Z1042,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u96 96),Z1042,Z1042⟩,⟨Z2079,(zp true [19,47,62] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨Z2957,(zp false [27,30] [40] 0 0 (by decide)),Z2957,Z2957⟩,(R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u93 93)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.2,(R (zp true [11,21] [16] 1 0 (by decide)) u86 86),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1153,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u126 126),Z1153,Z1153⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (R (zp true [21,28,61] [] 0 0 (by decide)) u86 86) u93 93) u126 126),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.2.2.1.2,(zp false [3,20,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z320,(R (zp true [21,47] [32] 0 0 (by decide)) u86 86),Z320,Z320⟩,⟨Z1365,(zp true [11,26,47] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk45.1.2.2.2.1,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u93 93) u96 96),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3270,(zp false [17,20,53] [] 0 0 (by decide)),Z3270,Z3270⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [35,59] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1616,(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),Z1616,Z1616⟩,⟨bk113.1.2.1.1.2.2,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3561,(zp false [23,27,53] [] 0 0 (by decide)),Z3561,Z3561⟩⟩,⟨⟨Z967,(R (zp true [7,19,26] [] 0 0 (by decide)) u8 8),Z967,Z967⟩,⟨bk45.1.1.2.2.2.1,(R (R (zp true [19,21,31] [] 0 0 (by decide)) u86 86) u96 96),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2803,(R (zp true [47,59,61] [] 0 0 (by decide)) u126 126),Z2803,Z2803⟩,(zb 48 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [11,47] [16] 1 0 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1180,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z1180,Z1180⟩,⟨Z2206,(R (zp true [21,37,38] [] 0 0 (by decide)) u86 86),Z2206,Z2206⟩,⟨Z3075,(zp false [3,33,63] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨Z347,(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),Z347,Z347⟩,⟨Z1413,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1413,Z1413⟩,⟨bk109.1.2.1.2.1,(zp true [26,35,38] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3325,(zp false [17,30,63] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [38,47] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3618,(zp false [30,33,39] [] 0 0 (by decide)),Z3618,Z3618⟩⟩,⟨⟨Z994,(R (R (R (zp true [7,21,61] [] 0 0 (by decide)) u8 8) u86 86) u126 126),Z994,Z994⟩,⟨Z1981,(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),Z1981,Z1981⟩,⟨(R u120 Z2868 120),(zp false [17,20] [46] 0 1 (by decide)),(R u120 Z2868 120),(R u120 Z2868 120)⟩,(zb 59 1 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1202,(zp true [11,19,47] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z455,(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),Z455,Z455⟩,⟨Z1449,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1449,Z1449⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3434,(zp false [18,27,33] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1784,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1784,Z1784⟩,⟨(R Z2651 u56 56),(zp true [35,38,47] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 38 0 (by decide))⟩,⟨⟨Z1021,(R (zp true [7,26,47] [] 0 0 (by decide)) u8 8),Z1021,Z1021⟩,⟨Z2043,(zp true [19,37,41] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u120 Z2886 120),(zp false [20,53] [40] 1 0 (by decide)),(R u120 Z2886 120),(R u120 Z2886 120)⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨Z190,(R (zp true [19,31] [16] 0 0 (by decide)) u96 96),Z190,Z190⟩,⟨(R u90 Z1284 90),(zp true [11,22,26] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u96 96) u126 126),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3234,(zp false [6,30,54] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1578,(R (zp true [14,19,21] [] 0 0 (by decide)) u86 86),Z1578,Z1578⟩,⟨(R Z2485 u80 80),(R (zp true [28,35,62] [] 0 0 (by decide)) u93 93),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3496,(zp false [20,27,51] [] 0 0 (by decide)),Z3496,Z3496⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1859,(zp true [14,37,59] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2705,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z2705,Z2705⟩,(zb 42 4 (by decide))⟩,⟨⟨(R (R Z1089 u86 86) u93 93),(R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u96 96),(R (R Z1089 u86 86) u93 93),(R (R Z1089 u86 86) u93 93)⟩,⟨(R u120 Z2083 120),(R (R (zp true [21,22,28] [] 0 0 (by decide)) u86 86) u93 93),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R Z2968 u26 26),(zp false [27,63] [46] 0 1 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩,(R (zp true [7,37] [32] 0 1 (by decide)) u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (zp true [7,47] [32] 0 1 (by decide)) u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1098,(R (zp true [7,35,59] [] 0 0 (by decide)) u8 8),Z1098,Z1098⟩,⟨Z2088,(R (zp true [21,22,41] [] 0 0 (by decide)) u86 86),Z2088,Z2088⟩,⟨Z2986,(zp false [3,9,20] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [19,47] [16] 1 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u94 (R u90 Z1339 90) 94),(zp true [11,22,41] [] 0 0 (by decide)),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨bk107.2.1.2.2.1.1,(zp true [22,37,41] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3246,(zp false [9,20,63] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [31,61] [16] 0 0 (by decide)) u96 96) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1583,(zp true [14,19,35] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u49 Z2505 49),(R (zp true [28,38,47] [] 0 0 (by decide)) u93 93),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3512,(zp false [20,30,53] [] 0 0 (by decide)),Z3512,Z3512⟩⟩,⟨⟨(R u90 Z923 90),(R (zp true [7,14,26] [] 0 0 (by decide)) u8 8),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1876,(zp true [14,41,47] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2731,(zp true [38,41,47] [] 0 0 (by decide)),Z2731,Z2731⟩,(zb 44 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [11,26] [32] 0 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1164,(R (zp true [7,47,59] [] 0 0 (by decide)) u8 8),Z1164,Z1164⟩,⟨Z2175,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u86 86) u96 96),Z2175,Z2175⟩,⟨bk107.2.2.2.2.2.2,(zp false [3,23,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z331,(R (R (zp true [21,61] [32] 0 1 (by decide)) u86 86) u126 126),Z331,Z331⟩,⟨Z1385,(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),Z1385,Z1385⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u93 93) u126 126),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3280,(zp false [17,23,53] [] 0 0 (by decide)),Z3280,Z3280⟩⟩,⟨⟨Z579,(zp true [37,41] [16] 1 0 (by decide)),Z579,Z579⟩,⟨(R (R Z1621 u93 93) u96 96),(R (R (zp true [14,21,61] [] 0 0 (by decide)) u86 86) u126 126),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨bk49.1.2.2.2.1,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3589,(zp false [23,30,63] [] 0 0 (by decide)),Z3589,Z3589⟩⟩,⟨⟨Z982,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u126 126),Z982,Z982⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [19,21,47] [] 0 0 (by decide)) u86 86),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 Z2815 120),(zp false [3,20] [40] 1 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1188,(zp true [11,14,47] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨bk43.1.2.2.1.2.2,(R (zp true [21,38,59] [] 0 0 (by decide)) u86 86),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z3092,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),Z3092,Z3092⟩⟩,⟨⟨Z386,(zp true [26,35] [32] 0 1 (by decide)),Z386,Z386⟩,⟨Z1422,(zp true [11,35,37] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk45.2.2.1.1.2.1,(zp true [26,37,41] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3351,(zp false [18,20,33] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [41,47] [32] 0 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1755,(zp true [14,26,59] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.2.1.1.2.2.1,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,⟨Z3649,(zp false [30,53,54] [] 0 0 (by decide)),Z3649,Z3649⟩⟩,⟨⟨Z1001,(R (zp true [7,22,37] [] 0 0 (by decide)) u8 8),Z1001,Z1001⟩,⟨(R Z1994 u70 70),(R (R (zp true [19,28,61] [] 0 0 (by decide)) u93 93) u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2873 120),(zp false [17,63] [46] 0 1 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩,(zb 59 5 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [14,41] [32] 0 1 (by decide)),Z176,Z176⟩,⟨Z1233,(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),Z1233,Z1233⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [22,28,41] [] 0 0 (by decide)) u93 93),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (zp true [28,62] [16] 1 0 (by decide)) u93 93),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1464 u96 96),(zp true [11,38,62] [] 0 0 (by decide)),(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (R (zp true [28,31,38] [] 0 0 (by decide)) u93 93) u96 96),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3462,(zp false [18,30,63] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u86 86),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u120 Z2665 120),(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),(R u120 Z2665 120),(R u120 Z2665 120)⟩,(zb 38 5 (by decide))⟩,⟨⟨Z1031,(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u93 93),Z1031,Z1031⟩,⟨Z2049,(zp true [19,38,47] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u120 Z2892 120),(zp false [20,63] [46] 0 1 (by decide)),(R u120 Z2892 120),(R u120 Z2892 120)⟩,(zb 62 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u126 126),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1105,(R (zp true [7,37,47] [] 0 0 (by decide)) u8 8),Z1105,Z1105⟩,⟨(R u120 Z2092 120),(R (zp true [21,22,62] [] 0 0 (by decide)) u86 86),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R Z2993 u126 126),(zp false [3,18,20] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [19,59] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u94 (R u90 Z1346 90) 94),(zp true [11,22,62] [] 0 0 (by decide)),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨bk107.2.1.2.2.1.2,(zp true [22,38,47] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3261,(zp false [17,18,23] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1587,(zp true [14,19,59] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.1.1.1.2.1,(R (zp true [28,41,62] [] 0 0 (by decide)) u93 93),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3539,(zp false [20,51,63] [] 0 0 (by decide)),Z3539,Z3539⟩⟩,⟨⟨Z941,(R (zp true [7,14,37] [] 0 0 (by decide)) u8 8),Z941,Z941⟩,⟨Z1886,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1886,Z1886⟩,⟨Z2754,(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),Z2754,Z2754⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1169,(R (zp true [7,59,62] [] 0 0 (by decide)) u8 8),Z1169,Z1169⟩,⟨Z2179,(R (zp true [21,35,37] [] 0 0 (by decide)) u86 86),Z2179,Z2179⟩,⟨Z3056,(zp false [3,27,51] [] 0 0 (by decide)),Z3056,Z3056⟩⟩,⟨⟨Z335,(zp true [22,35] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1403,(R (zp true [11,28,47] [] 0 0 (by decide)) u93 93),Z1403,Z1403⟩,⟨bk109.1.2.2.2.1,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u120 Z3298 120),(zp false [17,27,33] [] 0 0 (by decide)),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R Z612 u80 80),(zp true [37,47] [32] 0 1 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u16 Z1642 16),(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.1.2.1.1.2.2,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3595,(zp false [24,30,63] [] 0 0 (by decide)),Z3595,Z3595⟩⟩,⟨⟨Z986,(R (R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u86 86) u96 96),Z986,Z986⟩,⟨Z1950,(R (zp true [19,22,31] [] 0 0 (by decide)) u96 96),Z1950,Z1950⟩,⟨(R u120 Z2820 120),(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),(R u120 Z2820 120),(R u120 Z2820 120)⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [14,19] [32] 0 1 (by decide)),Z139,Z139⟩,⟨Z1193,(R (zp true [11,19,21] [] 0 0 (by decide)) u86 86),Z1193,Z1193⟩,⟨(R u43 Z2225 43),(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3099,(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),Z3099,Z3099⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zp true [26,47] [32] 0 1 (by decide)),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1432,(zp true [11,35,59] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk45.2.1.2.2.2.1,(zp true [26,37,62] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3375,(zp false [18,23,27] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨(R u94 (R u78 Z716 78) 94),(R (zp true [47,61] [16] 0 0 (by decide)) u126 126),(R u94 (R u78 Z716 78) 94),(R u94 (R u78 Z716 78) 94)⟩,⟨Z1774,(R (zp true [14,28,35] [] 0 0 (by decide)) u93 93),Z1774,Z1774⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u126 126),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3656,(zp false [39,57,63] [] 0 0 (by decide)),Z3656,Z3656⟩⟩,⟨⟨Z1006,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u126 126),Z1006,Z1006⟩,⟨Z2012,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z2012,Z2012⟩,⟨(R u120 Z2877 120),(zp false [20,24] [40] 1 0 (by decide)),(R u120 Z2877 120),(R u120 Z2877 120)⟩,(zb 61 1 (by decide))⟩⟩,⟨⟨⟨Z181,(zp true [14,59] [32] 0 1 (by decide)),Z181,Z181⟩,⟨(R (R Z1248 u86 86) u96 96),(R (zp true [11,21,37] [] 0 0 (by decide)) u86 86),(R (R Z1248 u86 86) u96 96),(R (R Z1248 u86 86) u96 96)⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R Z3180 u30 30),(R (zp false [5,30,63] [] 0 0 (by decide)) u70 70),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1490 u30 30),(zp true [11,41,62] [] 0 0 (by decide)),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2435,(R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u93 93) u96 96) u126 126),Z2435,Z2435⟩,⟨Z3471,(zp false [20,23,30] [] 0 0 (by decide)),Z3471,Z3471⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u96 96),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1840,(zp true [14,35,41] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨(R u120 Z2671 120),(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),(R u120 Z2671 120),(R u120 Z2671 120)⟩,(zb 41 3 (by decide))⟩,⟨⟨Z1039,(R (R (R (zp true [7,28,61] [] 0 0 (by decide)) u8 8) u93 93) u126 126),Z1039,Z1039⟩,⟨Z2060,(zp true [19,41,59] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2947,(zp false [23,51] [40] 1 0 (by decide)),Z2947,Z2947⟩,(R (zp true [7,22] [32] 0 1 (by decide)) u8 8)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [11,14] [32] 0 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1114,(R (zp true [7,38,41] [] 0 0 (by decide)) u8 8),Z1114,Z1114⟩,⟨Z2102,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u86 86) u126 126),Z2102,Z2102⟩,⟨bk43.2.2.1.2.2.2,(zp false [3,20,27] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z300,(R (R (zp true [21,31] [32] 0 1 (by decide)) u86 86) u96 96),Z300,Z300⟩,⟨(R u90 Z1357 90),(zp true [11,26,37] [] 0 0 (by decide)),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2294,(zp true [22,47,62] [] 0 0 (by decide)),Z2294,Z2294⟩,⟨Z3265,(zp false [17,20,23] [] 0 0 (by decide)),Z3265,Z3265⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [35,41] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1591,(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),Z1591,Z1591⟩,⟨bk113.1.1.2.1.1,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u93 93) u126 126),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3546,(zp false [23,27,33] [] 0 0 (by decide)),Z3546,Z3546⟩⟩,⟨⟨Z958,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u126 126),Z958,Z958⟩,⟨Z1890,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1890,Z1890⟩,⟨(R (R Z2785 u86 86) u126 126),(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,(zb 47 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [11,38] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1176,(zp true [11,14,22] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z2203,(R (zp true [21,35,59] [] 0 0 (by decide)) u86 86),Z2203,Z2203⟩,⟨Z3068,(zp false [3,30,51] [] 0 0 (by decide)),Z3068,Z3068⟩⟩,⟨⟨Z343,(zp true [22,47] [32] 0 1 (by decide)),Z343,Z343⟩,⟨Z1410,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1410,Z1410⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u96 96) u126 126),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3318,(zp false [17,30,51] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R Z616 u80 80),(zp true [37,62] [16] 1 0 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [14,22,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.2.2.1,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3615,(zp false [27,30,63] [] 0 0 (by decide)),Z3615,Z3615⟩⟩,⟨⟨Z991,(R (R (zp true [7,21,41] [] 0 0 (by decide)) u8 8) u86 86),Z991,Z991⟩,⟨Z1962,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),Z1962,Z1962⟩,⟨Z2833,(zp false [6,20] [40] 1 0 (by decide)),Z2833,Z2833⟩,(zb 57 3 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (zp true [14,28] [16] 1 0 (by decide)) u93 93),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1198,(zp true [11,19,35] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨bk107.2.1.1.1.1,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u86 86) u126 126),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3103,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z3103,Z3103⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1443 90),(zp true [11,37,41] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp true [26,41,47] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3417,(zp false [18,23,54] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨Z767,(zp true [47,62] [16] 1 0 (by decide)),Z767,Z767⟩,⟨Z1780,(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),Z1780,Z1780⟩,⟨Z2636,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z2636,Z2636⟩,(zb 37 1 (by decide))⟩,⟨⟨Z1016,(R (zp true [7,26,35] [] 0 0 (by decide)) u8 8),Z1016,Z1016⟩,⟨Z2021,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Z2021,Z2021⟩,⟨(R u120 Z2882 120),(zp false [20,33] [40] 1 0 (by decide)),(R u120 Z2882 120),(R u120 Z2882 120)⟩,(zb 61 4 (by decide))⟩⟩,⟨⟨⟨Z187,(zp true [14,62] [32] 0 1 (by decide)),Z187,Z187⟩,⟨(R Z1276 u26 26),(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R Z3184 u30 30),(zp false [6,23,30] [] 0 0 (by decide)),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R u90 Z499 90),(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1575,(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),Z1575,Z1575⟩,⟨Z2482,(R (zp true [28,35,47] [] 0 0 (by decide)) u93 93),Z2482,Z2482⟩,⟨Z3491,(zp false [20,23,63] [] 0 0 (by decide)),Z3491,Z3491⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,11,41] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1853,(zp true [14,35,62] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2678,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),Z2678,Z2678⟩,(zb 42 1 (by decide))⟩,⟨⟨Z1044,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u96 96),Z1044,Z1044⟩,⟨Z2080,(R (zp true [19,59,61] [] 0 0 (by decide)) u126 126),Z2080,Z2080⟩,⟨Z2958,(zp false [27,30] [46] 0 1 (by decide)),Z2958,Z2958⟩,(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(R (zp true [11,21] [32] 0 1 (by decide)) u86 86),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1154,(R (zp true [7,41,47] [] 0 0 (by decide)) u8 8),Z1154,Z1154⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp true [21,31,35] [] 0 0 (by decide)) u86 86) u96 96),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.1.2.2,(zp false [3,20,63] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z323 u8 8),(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1374,(zp true [11,26,59] [] 0 0 (by decide)),Z1374,Z1374⟩,⟨bk45.2.1.1.1.1,(R (zp true [26,28,37] [] 0 0 (by decide)) u93 93),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3271,(zp false [17,20,63] [] 0 0 (by decide)),Z3271,Z3271⟩⟩,⟨⟨Z565,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),Z565,Z565⟩,⟨Z1617,(R (zp true [14,21,37] [] 0 0 (by decide)) u86 86),Z1617,Z1617⟩,⟨(R u113 Z2521 113),(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3572,(zp false [23,27,57] [] 0 0 (by decide)),Z3572,Z3572⟩⟩,⟨⟨Z969,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u96 96),Z969,Z969⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [19,21,35] [] 0 0 (by decide)) u86 86),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2805,(zp true [47,59,62] [] 0 0 (by decide)),Z2805,Z2805⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨Z113,(zp true [11,47] [32] 0 1 (by decide)),Z113,Z113⟩,⟨Z1181,(zp true [11,14,35] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨bk43.1.2.2.2.2.2,(R (zp true [21,37,47] [] 0 0 (by decide)) u86 86),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3076,(zp false [3,39,57] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨Z349,(zp true [22,62] [32] 0 1 (by decide)),Z349,Z349⟩,⟨Z1418,(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),Z1418,Z1418⟩,⟨bk109.1.2.1.1.2,(zp true [26,35,47] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3328,(zp false [17,53,63] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(zp true [38,59] [32] 0 1 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [14,26,35] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.2.1,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3619,(zp false [30,33,51] [] 0 0 (by decide)),Z3619,Z3619⟩⟩,⟨⟨Z996,(R (R (zp true [7,21,62] [] 0 0 (by decide)) u8 8) u86 86),Z996,Z996⟩,⟨Z1990,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1990,Z1990⟩,⟨(R u120 Z2869 120),(zp false [17,23] [40] 1 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [14,35] [32] 0 1 (by decide)),Z172,Z172⟩,⟨Z1203,(zp true [11,19,59] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨bk107.1.2.2.1.1,(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk45.2.2.2.1.1,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z459,(R (zp true [28,47] [16] 1 0 (by decide)) u93 93),Z459,Z459⟩,⟨(R u90 Z1453 90),(zp true [11,37,62] [] 0 0 (by decide)),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp true [26,47,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3436,(zp false [18,27,39] [] 0 0 (by decide)),Z3436,Z3436⟩⟩,⟨⟨(R Z775 u80 80),(zp true [59,62] [32] 0 1 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2652,(zp true [35,41,47] [] 0 0 (by decide)),Z2652,Z2652⟩,(zb 38 1 (by decide))⟩,⟨⟨Z1022,(R (zp true [7,26,59] [] 0 0 (by decide)) u8 8),Z1022,Z1022⟩,⟨Z2044,(zp true [19,37,47] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R u120 Z2888 120),(zp false [20,53] [46] 0 1 (by decide)),(R u120 Z2888 120),(R u120 Z2888 120)⟩,(zb 62 1 (by decide))⟩⟩,⟨⟨⟨Z191,(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),Z191,Z191⟩,⟨(R Z1306 u93 93),(R (zp true [11,22,28] [] 0 0 (by decide)) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [22,31,62] [] 0 0 (by decide)) u96 96),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3235,(zp false [9,17,20] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [31,47] [32] 0 0 (by decide)) u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1579,(zp true [14,19,22] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R Z2486 u80 80),(R (zp true [28,37,41] [] 0 0 (by decide)) u93 93),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3498,(zp false [20,27,53] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨Z883,(R (zp true [7,11,62] [] 0 0 (by decide)) u8 8),Z883,Z883⟩,⟨Z1861,(zp true [14,37,62] [] 0 0 (by decide)),Z1861,Z1861⟩,⟨bk113.2.2.1.1.1,(zp true [37,47,62] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 44 0 (by decide))⟩,⟨⟨(R (R Z1090 u86 86) u93 93),(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u96 96) u126 126),(R (R Z1090 u86 86) u93 93),(R (R Z1090 u86 86) u93 93)⟩,⟨Z2084,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u86 86) u96 96),Z2084,Z2084⟩,⟨(R Z2970 u26 26),(zp false [30,53] [40] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩,(R (zp true [7,38] [32] 0 1 (by decide)) u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zp true [7,59] [16] 0 0 (by decide)) u8 8),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1099,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u126 126),Z1099,Z1099⟩,⟨(R u120 Z2089 120),(R (zp true [21,22,47] [] 0 0 (by decide)) u86 86),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u90 Z2987 90),(zp false [3,9,39] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨bk1.2.2.1.1.1,(zp true [19,47] [32] 0 0 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R u94 (R u90 Z1340 90) 94),(zp true [11,22,47] [] 0 0 (by decide)),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨bk107.2.1.2.1.1,(zp true [22,37,47] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3252,(zp false [9,23,30] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1584,(zp true [14,19,37] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.1.1.2.1,(R (zp true [28,38,59] [] 0 0 (by decide)) u93 93),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3531,(zp false [20,30,63] [] 0 0 (by decide)),Z3531,Z3531⟩⟩,⟨⟨(R u90 Z924 90),(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u93 93),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1879,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1879,Z1879⟩,⟨Z2734,(zp true [38,47,59] [] 0 0 (by decide)),Z2734,Z2734⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [11,28] [16] 1 0 (by decide)) u93 93),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1165,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u126 126),Z1165,Z1165⟩,⟨Z2176,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u86 86) u96 96),Z2176,Z2176⟩,⟨bk107.2.2.2.2.2.1,(zp false [3,23,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z332,(R (zp true [22,28] [32] 0 1 (by decide)) u93 93),Z332,Z332⟩,⟨Z1387,(R (zp true [11,28,37] [] 0 0 (by decide)) u93 93),Z1387,Z1387⟩,⟨(R u45 Z2312 45),(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3283,(zp false [17,23,63] [] 0 0 (by decide)),Z3283,Z3283⟩⟩,⟨⟨(R u16 Z582 16),(zp true [37,41] [32] 0 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1622 u93 93) u96 96),(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),(R (R Z1622 u93 93) u96 96),(R (R Z1622 u93 93) u96 96)⟩,⟨bk49.1.2.2.1.2.1,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3591,(zp false [23,33,39] [] 0 0 (by decide)),Z3591,Z3591⟩⟩,⟨⟨Z983,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u86 86),Z983,Z983⟩,⟨Z1943,(R (zp true [19,21,59] [] 0 0 (by decide)) u86 86),Z1943,Z1943⟩,⟨(R u120 Z2817 120),(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),(R u120 Z2817 120),(R u120 Z2817 120)⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [11,62] [16] 1 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1190,(zp true [11,14,59] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u86 86) u126 126),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3093,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),Z3093,Z3093⟩⟩,⟨⟨Z389,(zp true [26,37] [32] 0 1 (by decide)),Z389,Z389⟩,⟨Z1423,(zp true [11,35,38] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk45.2.2.1.1.1,(zp true [26,37,47] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3352,(zp false [18,20,39] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1756,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1756,Z1756⟩,⟨bk49.2.1.1.1.1,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3652,(zp false [30,53,63] [] 0 0 (by decide)),Z3652,Z3652⟩⟩,⟨⟨Z1002,(R (zp true [7,22,41] [] 0 0 (by decide)) u8 8),Z1002,Z1002⟩,⟨(R Z1995 u70 70),(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2874 120),(zp false [18,20] [40] 1 0 (by decide)),(R u120 Z2874 120),(R u120 Z2874 120)⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨Z178,(zp true [14,47] [16] 1 0 (by decide)),Z178,Z178⟩,⟨(R u120 Z1234 120),(R (R (zp true [11,21,28] [] 0 0 (by decide)) u86 86) u93 93),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [22,28,47] [] 0 0 (by decide)) u93 93),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R (R Z3153 u93 93) u126 126),(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [28,62] [32] 0 1 (by decide)) u93 93),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1487 u30 30),(zp true [11,41,47] [] 0 0 (by decide)),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp true [28,31,41] [] 0 0 (by decide)) u93 93) u96 96),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3463,(zp false [18,39,53] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [7,11,22] [] 0 0 (by decide)) u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u120 Z2667 120),(zp true [35,59,62] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(zb 41 0 (by decide))⟩,⟨⟨Z1034,(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u93 93),Z1034,Z1034⟩,⟨Z2050,(zp true [19,38,59] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨bk49.2.2.2.1.1,(zp false [23,27] [40] 1 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩,(R (zp true [7,11] [16] 1 0 (by decide)) u8 8)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u126 126),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1107,(R (zp true [7,37,59] [] 0 0 (by decide)) u8 8),Z1107,Z1107⟩,⟨Z2093,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u86 86) u96 96),Z2093,Z2093⟩,⟨Z2999,(zp false [3,18,27] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [21,31] [16] 0 0 (by decide)) u86 86) u96 96),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u94 (R u90 Z1350 90) 94),(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨bk107.2.1.1.2.2.2,(zp true [22,41,47] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3262,(zp false [17,18,27] [] 0 0 (by decide)),Z3262,Z3262⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1588,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1588,Z1588⟩,⟨bk113.1.1.2.1.2.2,(R (zp true [28,47,59] [] 0 0 (by decide)) u93 93),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3540,(zp false [20,54,63] [] 0 0 (by decide)),Z3540,Z3540⟩⟩,⟨⟨Z953,(R (zp true [7,14,41] [] 0 0 (by decide)) u8 8),Z953,Z953⟩,⟨Z1887,(zp true [14,47,62] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R Z2757 u56 56),(zp true [41,47,59] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [11,35] [32] 0 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1170,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u126 126),Z1170,Z1170⟩,⟨Z2195,(R (zp true [21,35,38] [] 0 0 (by decide)) u86 86),Z2195,Z2195⟩,⟨Z3063,(zp false [3,27,54] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨Z336,(zp true [22,37] [32] 0 1 (by decide)),Z336,Z336⟩,⟨Z1407,(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),Z1407,Z1407⟩,⟨bk109.2.1.1.1.1,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u120 Z3307 120),(zp false [17,27,51] [] 0 0 (by decide)),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R Z613 u80 80),(zp true [37,59] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u16 Z1644 16),(zp true [14,22,37] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk113.1.2.2.1.1,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3596,(zp false [27,30,39] [] 0 0 (by decide)),Z3596,Z3596⟩⟩,⟨⟨Z988,(R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u86 86),Z988,Z988⟩,⟨Z1956,(zp true [19,22,47] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u120 Z2821 120),(R (zp false [5,27] [46] 0 1 (by decide)) u70 70),(R u120 Z2821 120),(R u120 Z2821 120)⟩,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨Z141,(R (zp true [14,21] [16] 1 0 (by decide)) u86 86),Z141,Z141⟩,⟨Z1194,(zp true [11,19,22] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [21,47,59] [] 0 0 (by decide)) u86 86),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3100,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),Z3100,Z3100⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1433,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z1433,Z1433⟩,⟨bk45.2.1.2.1.2.1,(zp true [26,38,47] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3390,(zp false [18,23,30] [] 0 0 (by decide)),Z3390,Z3390⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1775,(R (zp true [14,28,37] [] 0 0 (by decide)) u93 93),Z1775,Z1775⟩,⟨bk113.2.1.1.1.2.1,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 35 4 (by decide))⟩,⟨⟨Z1007,(R (zp true [7,22,62] [] 0 0 (by decide)) u8 8),Z1007,Z1007⟩,⟨Z2017,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),Z2017,Z2017⟩,⟨(R u120 Z2879 120),(zp false [20,27] [40] 1 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨Z184,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z184,Z184⟩,⟨Z1254,(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),Z1254,Z1254⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z3181 u30 30),(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1572,(zp true [11,47,59] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u16 Z2455 16),(R (R (zp true [28,31,62] [] 0 0 (by decide)) u93 93) u96 96),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3473,(zp false [20,23,39] [] 0 0 (by decide)),Z3473,Z3473⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,11,35] [] 0 0 (by decide)) u8 8),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1841,(zp true [14,35,47] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨(R u120 Z2672 120),(zp true [37,38,62] [] 0 0 (by decide)),(R u120 Z2672 120),(R u120 Z2672 120)⟩,(zb 41 4 (by decide))⟩,⟨⟨Z1040,(R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u93 93),Z1040,Z1040⟩,⟨Z2077,(zp true [19,47,59] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨Z2949,(zp false [23,53] [46] 0 1 (by decide)),Z2949,Z2949⟩,(R (zp true [7,26] [16] 1 0 (by decide)) u8 8)⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zp true [11,19] [16] 1 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z1119 u30 30),(R (zp true [7,38,47] [] 0 0 (by decide)) u8 8),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (R (zp true [21,28,31] [] 0 0 (by decide)) u86 86) u93 93) u96 96),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk43.2.2.2.2.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z315,(R (zp true [21,47] [16] 0 0 (by decide)) u86 86),Z315,Z315⟩,⟨Z1360,(zp true [11,26,38] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk45.1.2.2.2.2.2,(R (zp true [22,59,61] [] 0 0 (by decide)) u126 126),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3267,(zp false [17,20,27] [] 0 0 (by decide)),Z3267,Z3267⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [35,47] [16] 1 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1592,(R (R (zp true [14,21,28] [] 0 0 (by decide)) u86 86) u93 93),Z1592,Z1592⟩,⟨bk113.1.1.2.2.2.2,(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3553,(zp false [23,27,39] [] 0 0 (by decide)),Z3553,Z3553⟩⟩,⟨⟨Z959,(R (zp true [7,14,62] [] 0 0 (by decide)) u8 8),Z959,Z959⟩,⟨bk45.1.1.2.2.1,(R (zp true [19,21,26] [] 0 0 (by decide)) u86 86),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2787,(zp true [41,59,62] [] 0 0 (by decide)),Z2787,Z2787⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [11,41] [16] 1 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1177,(zp true [11,14,26] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z2204,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u86 86) u126 126),Z2204,Z2204⟩,⟨Z3073,(zp false [3,30,63] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨Z344,(zp true [22,59] [32] 0 1 (by decide)),Z344,Z344⟩,⟨Z1411,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z1411,Z1411⟩,⟨bk109.1.2.2.1.1,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3321,(zp false [17,30,53] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨(R Z617 u80 80),(zp true [37,62] [32] 0 1 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.2.2.2.1,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3616,(zp false [27,33,39] [] 0 0 (by decide)),Z3616,Z3616⟩⟩,⟨⟨Z992,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u86 86),Z992,Z992⟩,⟨Z1964,(zp true [19,26,47] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2839,(zp false [9,20] [40] 1 0 (by decide)),Z2839,Z2839⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z165,(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),Z165,Z165⟩,⟨Z1199,(zp true [11,19,37] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [21,59,62] [] 0 0 (by decide)) u86 86),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3104,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),Z3104,Z3104⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(R (zp true [28,37] [32] 0 1 (by decide)) u93 93),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨Z1447,(zp true [11,37,47] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk109.2.1.2.2.1,(zp true [26,41,59] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3432,(zp false [18,23,63] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨(R Z772 u80 80),(zp true [47,62] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1781,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z1781,Z1781⟩,⟨Z2648,(zp true [35,37,62] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 37 3 (by decide))⟩,⟨⟨Z1018,(R (zp true [7,26,37] [] 0 0 (by decide)) u8 8),Z1018,Z1018⟩,⟨Z2022,(zp true [19,35,47] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨(R u120 Z2883 120),(zp false [20,39] [40] 1 0 (by decide)),(R u120 Z2883 120),(R u120 Z2883 120)⟩,(zb 61 5 (by decide))⟩⟩,⟨⟨⟨Z188,(R (zp true [19,21] [16] 1 0 (by decide)) u86 86),Z188,Z188⟩,⟨(R Z1278 u26 26),(R (R (zp true [11,21,61] [] 0 0 (by decide)) u86 86) u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [22,31,47] [] 0 0 (by decide)) u96 96),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3211,(zp false [6,27,30] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z500,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),Z500,Z500⟩,⟨Z1576,(zp true [11,59,62] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R Z2483 u80 80),(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3493,(zp false [20,27,30] [] 0 0 (by decide)),Z3493,Z3493⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,11,47] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1856,(zp true [14,37,41] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk49.2.2.1.1.2.2,(zp true [37,41,62] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 42 2 (by decide))⟩,⟨⟨Z1051,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u96 96),Z1051,Z1051⟩,⟨(R u120 Z2081 120),(zp true [19,59,62] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2960,(zp false [27,53] [46] 0 1 (by decide)),Z2960,Z2960⟩,(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [11,22] [16] 1 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1155,(R (zp true [7,41,59] [] 0 0 (by decide)) u8 8),Z1155,Z1155⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp true [21,31,37] [] 0 0 (by decide)) u86 86) u96 96),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.1.2.1,(zp false [3,23,27] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z328,(R (zp true [21,59] [16] 1 0 (by decide)) u86 86),Z328,Z328⟩,⟨Z1381,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1381,Z1381⟩,⟨bk45.1.2.2.1.1,(R (zp true [26,28,41] [] 0 0 (by decide)) u93 93),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3274,(zp false [17,23,27] [] 0 0 (by decide)),Z3274,Z3274⟩⟩,⟨⟨Z568,(zp true [35,62] [32] 0 1 (by decide)),Z568,Z568⟩,⟨Z1618,(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),Z1618,Z1618⟩,⟨Z2522,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z2522,Z2522⟩,⟨Z3574,(zp false [23,27,63] [] 0 0 (by decide)),Z3574,Z3574⟩⟩,⟨⟨Z970,(R (zp true [7,19,41] [] 0 0 (by decide)) u8 8),Z970,Z970⟩,⟨Z1913,(R (zp true [19,21,37] [] 0 0 (by decide)) u86 86),Z1913,Z1913⟩,⟨Z2806,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z2806,Z2806⟩,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [11,59] [16] 1 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1182,(zp true [11,14,37] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [21,37,59] [] 0 0 (by decide)) u86 86),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3077,(zp false [3,51,57] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨Z350,(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),Z350,Z350⟩,⟨Z1419,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z1419,Z1419⟩,⟨bk109.2.1.2.1.1,(zp true [26,35,59] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3337,(zp false [18,20,23] [] 0 0 (by decide)),Z3337,Z3337⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [14,26,38] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.2.1.1,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,⟨Z3620,(zp false [30,33,53] [] 0 0 (by decide)),Z3620,Z3620⟩⟩,⟨⟨Z997,(R (zp true [7,22,26] [] 0 0 (by decide)) u8 8),Z997,Z997⟩,⟨(R Z1991 u70 70),(R (zp true [19,28,37] [] 0 0 (by decide)) u93 93),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u120 Z2870 120),(zp false [17,23] [46] 0 1 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨Z173,(zp true [14,37] [32] 0 1 (by decide)),Z173,Z173⟩,⟨Z1206,(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),Z1206,Z1206⟩,⟨bk107.2.1.1.2.1.1,(zp true [22,26,47] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [5,23,63] [] 0 0 (by decide)) u70 70),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z463,(R (zp true [28,47] [32] 0 1 (by decide)) u93 93),Z463,Z463⟩,⟨(R u90 Z1454 90),(zp true [11,38,47] [] 0 0 (by decide)),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3437,(zp false [18,27,51] [] 0 0 (by decide)),Z3437,Z3437⟩⟩,⟨⟨Z776,(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),Z776,Z776⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R u120 Z2659 120),(zp true [35,47,59] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩,(zb 38 2 (by decide))⟩,⟨⟨Z1025,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u126 126),Z1025,Z1025⟩,⟨Z2046,(zp true [19,37,59] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R u120 Z2889 120),(zp false [20,54] [40] 1 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩,(zb 62 2 (by decide))⟩⟩,⟨⟨⟨Z192,(R (zp true [19,31] [32] 0 0 (by decide)) u96 96),Z192,Z192⟩,⟨(R u94 (R u90 Z1334 90) 94),(R (zp true [11,22,31] [] 0 0 (by decide)) u96 96),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨bk43.2.2.1.1.1,(zp true [22,35,47] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3236,(zp false [9,20,23] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1580,(zp true [14,19,26] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [28,37,47] [] 0 0 (by decide)) u93 93),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3500,(zp false [20,27,63] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨(R Z904 u26 26),(R (zp true [7,14,19] [] 0 0 (by decide)) u8 8),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1862,(zp true [14,38,47] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.2.1.2.2.1,(R (zp true [37,59,61] [] 0 0 (by decide)) u126 126),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 44 1 (by decide))⟩,⟨⟨(R Z1091 u86 86),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u96 96),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u120 Z2085 120),(R (zp true [21,22,35] [] 0 0 (by decide)) u86 86),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R Z2971 u26 26),(zp false [30,63] [40] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩,(R (zp true [7,41] [16] 1 0 (by decide)) u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
