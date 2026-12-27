import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s29643 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304291885248) (lf 9002947938064399990804) (lf 57349)) (node (lf 8412490009117514285188) (lf 918813493921284112) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570860061) (lf 105561169854492) (lf 68723570860061) (lf 68723570860061)) (node (lf 104576584825608356753915930) (lf 9298113878533520130106) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 92918464454791) (lf 3350935) (lf 7231916403891613597738) (lf 92918464454791)) (node (lf 24741897609229) (lf 9371864802941729341456) (lf 24741897609229) (lf 24741897609229)) (node (lf 105015642808479) (lf 9371783745845017919518) (lf 105015642808479) (lf 105015642808479)) (node (lf 6778560549) (lf 950362884863918092) (lf 6778560549) (lf 6778560549))) (node (node (lf 7600842271574581174410) (lf 3449251) (lf 9003074060844199149628) (lf 7600842271574581174410)) (node (lf 131403384938639) (lf 1135002771930857496) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035269) (lf 100067101294636) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135037413930401964) (lf 7231970428395444469768) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1677893641) (lf 13087604776) (lf 1677893641) (lf 1677893641)) (node (lf 134702322573461) (lf 918821190502694940) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027448521) (lf 7527136372163099492404) (lf 14027448521) (lf 14027448521)) (node (lf 8523833403) (lf 7231979437793722482700) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1335443) (lf 3440913) (lf 8560054952304818077732) (lf 1335443)) (node (lf 26940786663461) (lf 7379454313390888255504) (lf 26940786663461) (lf 26940786663461)) (node (lf 139100906021037) (lf 1144027563506122780) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389369933) (lf 116561118134336) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624254603) (lf 3391821) (lf 9445579735936314867754) (lf 13624254603)) (node (lf 97318390292621) (lf 102258473926680) (lf 97318390292621) (lf 97318390292621)) (node (lf 12953575601) (lf 113260301500446) (lf 12953575601) (lf 12953575601)) (node (lf 7047274535) (lf 950373881993625642) (lf 7047274535) (lf 7047274535))) (node (node (lf 82209907429028706310520840) (lf 3473791) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 11215908654132547092496) (lf 100063611633688) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15772262603) (lf 918828890037256236) (lf 15772262603) (lf 15772262603)) (node (lf 1144045712696787118) (lf 6936615359831718608908) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 33537050976269) (lf 13087752250) (lf 33537050976269) (lf 33537050976269)) (node (lf 11437512784544503578646) (lf 900814488306286620) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 64327135043605) (lf 954862085102796852) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672658419804) (lf 6936714440123032567822) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 8707908128071660404772) (lf 10000375941)) (node (lf 15637749927) (lf 95667175669776) (lf 15637749927) (lf 15637749927)) (node (lf 35738356211759) (lf 7527028273677414498334) (lf 35738356211759) (lf 35738356211759)) (node (lf 17181671640) (lf 139651399532616) (lf 17181671640) (lf 17181671640))) (node (node (lf 95117487743109) (lf 3359063) (lf 9445579739234849751088) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 954849988058529816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 97926681115943859833552900) (lf 9371729708147047514152) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108474212521) (lf 7231754255613330292744) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10134659219) (lf 1144021517400522768) (lf 10134659219) (lf 10134659219)) (node (lf 32439284441139) (lf 12885426200) (lf 32439284441139) (lf 32439284441139)) (node (lf 130306155323533) (lf 810743598491795502) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727329169461) (lf 6493992581253686394892) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 4362330137) (lf 14227767363) (lf 4362330137) (lf 4362330137)) (node (lf 12215287976) (lf 1144009971319816220) (lf 12215287976) (lf 12215287976)) (node (lf 581655) (lf 9371810780636921724982) (lf 581655) (lf 581655)) (node (lf 9445872513900345000124) (lf 6493992585651732906004) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355835527) (lf 3391797) (lf 7010564480006927826982) (lf 13355835527)) (node (lf 102816082665643) (lf 7084387473004291375120) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115691405495) (lf 7822230222052832739358) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990891) (lf 1135020364117508174) (lf 1990891) (lf 1990891))) (node (node (lf 43433863667727) (lf 3211625) (lf 8707718984583891894322) (lf 43433863667727)) (node (lf 34637770711055) (lf 819749693805658136) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893165191) (lf 112161460944936) (lf 13893165191) (lf 13893165191)) (node (lf 1941613) (lf 8560027915313891016712) (lf 1941613) (lf 1941613))) (node (node (lf 98966046916740) (lf 107213658325020) (lf 98966046916740) (lf 98966046916740)) (node (lf 1482805) (lf 116556286296088) (lf 1482805) (lf 1482805)) (node (lf 131405666967751) (lf 9298113871936450363438) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114783987) (lf 9445498654650347634700) (lf 17114783987) (lf 17114783987))) (node (node (lf 1351717) (lf 837748699420622864) (lf 1351717) (lf 1351717)) (node (lf 138001528610987) (lf 12214255644) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901717) (lf 7527136375461634375738) (lf 8120901717) (lf 8120901717)) (node (lf 1153061709118619886) (lf 9002803822876323872788) (lf 1153061709118619886) (lf 1153061709118619886))))) (node (node (node (node (lf 1106053) (lf 3326211) (lf 9003083046053221351444) (lf 1106053)) (node (lf 30239724216359) (lf 1143993478645252112) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723839311901) (lf 13422362652) (lf 68723839311901) (lf 68723839311901)) (node (lf 1810587) (lf 1135009369001230394) (lf 1810587) (lf 1810587))) (node (node (lf 756683911430455428) (lf 3522881) (lf 9445525692740786323498) (lf 756683911430455428)) (node (lf 59926403964941) (lf 9664659472) (lf 59926403964941) (lf 59926403964941)) (node (lf 9371810785588751548590) (lf 105563719991326) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15638241445) (lf 950362885400789012) (lf 15638241445) (lf 15638241445))) (node (node (lf 1140973581) (lf 3187075) (lf 8707908142365311565886) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 864790088797028376) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035209) (lf 7822257251347178405932) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826438324303) (lf 9002857859474782650376) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3959660571) (lf 94568939716652) (lf 3959660571) (lf 3959660571)) (node (lf 12148056213) (lf 1144001175226662940) (lf 12148056213) (lf 12148056213)) (node (lf 14027432081) (lf 9298023803242437673012) (lf 14027432081) (lf 14027432081)) (node (lf 16980598971) (lf 8707745985290935238668) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 872488965) (lf 3375385) (lf 7010555471708161441828) (lf 872488965)) (node (lf 57727649128487) (lf 9297915697060171284496) (lf 57727649128487) (lf 57727649128487)) (node (lf 139100905971885) (lf 1144030862041055260) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810637) (lf 12885884992) (lf 1810637) (lf 1810637))) (node (node (lf 13624500363) (lf 3359055) (lf 9002866885365735079978) (lf 13624500363)) (node (lf 130303739125901) (lf 116553869918232) (lf 130303739125901) (lf 130303739125901)) (node (lf 17248559293) (lf 9298113863140357341214) (lf 17248559293) (lf 17248559293)) (node (lf 16040911047) (lf 1098994318964588586) (lf 16040911047) (lf 16040911047))) (node (node (lf 97316511015049) (lf 107212047613968) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318524493969) (lf 900822184887795736) (lf 97318524493969) (lf 97318524493969)) (node (lf 44535388872717) (lf 116559775957036) (lf 44535388872717) (lf 44535388872717)) (node (lf 111830139851395719213236274) (lf 6124985642184786214924) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 4228112399) (lf 13087801408) (lf 4228112399) (lf 4228112399)) (node (lf 12282388647) (lf 1144008871808172060) (lf 12282388647) (lf 12282388647)) (node (lf 102762974708232082422267924) (lf 138550545711156) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 114852565098911132447113276) (lf 8707610878401625505806) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 6494019617145101828134) (lf 13221666949)) (node (lf 128104984289445) (lf 7379508356586416799760) (lf 128104984289445) (lf 128104984289445)) (node (lf 69823350956063) (lf 9371702681051725103134) (lf 69823350956063) (lf 69823350956063)) (node (lf 876647) (lf 9298086866831360507980) (lf 876647) (lf 876647))) (node (node (lf 774698310208405636) (lf 3490135) (lf 8707746005082144538672) (lf 774698310208405636)) (node (lf 34637904994347) (lf 1144001175226662936) (lf 34637904994347) (lf 34637904994347)) (node (lf 125908377247941) (lf 9371756729744811786280) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108541313192) (lf 6936615357632695353352) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7748434236364146507923) (lf 107214866432024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 92484965266054652776169490) (lf 954873077803057176) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8117504253868195217548) (lf 9297978763947629002798) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104664330421) (lf 8560027917512914272268) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 4362313745) (lf 16913031292) (lf 4362313745) (lf 4362313745)) (node (lf 34638710399027) (lf 918833285130780700) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777863) (lf 918834387595395126) (lf 1777863) (lf 1777863)) (node (lf 2089087) (lf 6936723450620822208532) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3359031) (lf 9002857875967457067046) (lf 1122313)) (node (lf 129205167055019) (lf 837748703581650960) (lf 129205167055019) (lf 129205167055019)) (node (lf 106115691372719) (lf 9371756724247253647390) (lf 106115691372719) (lf 106115691372719)) (node (lf 1990819) (lf 139652204838996) (lf 1990819) (lf 1990819))) (node (node (lf 87420906365063) (lf 3342701) (lf 8707718990081450033212) (lf 87420906365063)) (node (lf 97318524510351) (lf 954857684640038936) (lf 97318524510351) (lf 97318524510351)) (node (lf 40136939708425) (lf 139649252048936) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429720636300764741676) (lf 6936723444023752441864) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 954862087049461892) (lf 105564055535644) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 29140480991253) (lf 16912449560) (lf 29140480991253) (lf 29140480991253)) (node (lf 1071971074416656582) (lf 1135002771931463726) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1144050111280365750) (lf 8560081960708442816524) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 88255274378863047984037892) (lf 9663873040) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9224227824150619963546) (lf 864793387331960860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901657) (lf 864793391090106426) (lf 8120901657) (lf 8120901657)) (node (lf 1148555360443678910) (lf 7231970434992514236436) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 6936723459416915230756) (lf 1597573)) (node (lf 100616656707719) (lf 86871082516496) (lf 100616656707719) (lf 100616656707719)) (node (lf 68723570745373) (lf 954875276826345500) (lf 68723570745373) (lf 68723570745373)) (node (lf 2056395) (lf 7822320312737077985344) (lf 2056395) (lf 2056395))) (node (node (lf 900812294115631238) (lf 3293509) (lf 8707664936990316838954) (lf 900812294115631238)) (node (lf 33538393350157) (lf 1143993478646005776) (lf 33538393350157) (lf 33538393350157)) (node (lf 35738356260913) (lf 109961766567966) (lf 35738356260913) (lf 35738356260913)) (node (lf 16443547845) (lf 846766895469658148) (lf 16443547845) (lf 16443547845))) (node (node (lf 3288473615) (lf 3416479) (lf 8781713156148537688168) (lf 3288473615)) (node (lf 35737416622121) (lf 12080021528) (lf 35737416622121) (lf 35737416622121)) (node (lf 8560262138234951729288) (lf 105564659515436) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140203773485263) (lf 8707908112678497615880) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12550660251) (lf 12080930868) (lf 12550660251) (lf 12550660251)) (node (lf 134702859460773) (lf 837761893560287260) (lf 134702859460773) (lf 134702859460773)) (node (lf 696403) (lf 109963242962996) (lf 696403) (lf 696403)) (node (lf 16846315707) (lf 8781695091172493295628) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483134469) (lf 3490073) (lf 6936777502612443775012) (lf 2483134469)) (node (lf 57727112224777) (lf 6862963493724590800912) (lf 57727112224777) (lf 57727112224777)) (node (lf 1135012671898730668) (lf 138546787581980) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16980353229) (lf 112163608428616) (lf 16980353229) (lf 16980353229))) (node (node (lf 42333143965709) (lf 3211601) (lf 9445795908718429044778) (lf 42333143965709)) (node (lf 130304007577741) (lf 139646432673816) (lf 130304007577741) (lf 130304007577741)) (node (lf 1614019) (lf 1134993975838441502) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1062952873400885308) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114908697043081) (lf 9663963152) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751766673) (lf 12482723864) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344827939109294114947084) (lf 138550008840236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846315699) (lf 6936642381429482881036) (lf 16846315699) (lf 16846315699))) (node (node (lf 104464276209814) (lf 13423370312) (lf 104464276209814) (lf 104464276209814)) (node (lf 12282290327) (lf 864786790262095900) (lf 12282290327) (lf 12282290327)) (node (lf 9003002018649834406036) (lf 9372080995515052818484) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141304224768189) (lf 7010555459613533536270) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 2617319431) (lf 3211559) (lf 8560054953404329705510) (lf 2617319431)) (node (lf 11879653513) (lf 9297969740255699828752) (lf 11879653513) (lf 11879653513)) (node (lf 34638576082975) (lf 7379472335485979164702) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925349) (lf 139651667968076) (lf 1925349) (lf 1925349))) (node (node (lf 918828891447050372) (lf 3440987) (lf 9003074054247129382960) (lf 918828891447050372)) (node (lf 61026184060967) (lf 837761893560287256) (lf 61026184060967) (lf 61026184060967)) (node (lf 8412634141899923931268) (lf 7600896320263237877800) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16846266603) (lf 6936642379230459625480) (lf 16846266603) (lf 16846266603))) (node (node (lf 46731190542357) (lf 116561319460888) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816485367955) (lf 1144024264971190296) (lf 102816485367955) (lf 102816485367955)) (node (lf 8707854109071898083468) (lf 109962840309806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135041812513849524) (lf 6494019602851450667020) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 303139) (lf 1144052856904466556) (lf 303139) (lf 303139)) (node (lf 94902964506261946789871642) (lf 98964099989532) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023635) (lf 116560447045686) (lf 2023635) (lf 2023635)) (node (lf 115457138711701987074490430) (lf 6936741465019331723284) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 22541666230281) (lf 3522871) (lf 8560226090190170095654) (lf 22541666230281)) (node (lf 8633913990596238000266) (lf 864770301345923088) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 140200686117039) (lf 9297978755151535980574) (lf 140200686117039) (lf 140200686117039)) (node (lf 7315726437) (lf 17046683768) (lf 7315726437) (lf 7315726437))) (node (node (lf 113810124972175) (lf 3359091) (lf 8560172059089269456956) (lf 113810124972175)) (node (lf 131403519221927) (lf 1144008871808172056) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729259970569) (lf 7822230229749414133804) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307900154029) (lf 6494019600652427411464) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1677910023) (lf 286748) (lf 1677910023) (lf 1677910023)) (node (lf 64324987297813) (lf 1144052852273938456) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071970524325265550) (lf 9297978767246163886132) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13872528070710259515496) (lf 6936777489418304241676) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 95119098552453) (lf 711647907975233552) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738222026797) (lf 12482723868) (lf 35738222026797) (lf 35738222026797)) (node (lf 778333) (lf 900822188109135930) (lf 778333) (lf 778333)) (node (lf 70927023808577) (lf 9002857866071852417044) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 6494019616045590200356) (lf 1597575)) (node (lf 8486285992611741450374) (lf 6420223621556246741008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557187757) (lf 1144026463994478620) (lf 106115557187757) (lf 106115557187757)) (node (lf 1810525) (lf 112163071557696) (lf 1810525) (lf 1810525))) (node (node (lf 2885787659) (lf 3408201) (lf 8560136020396645777450) (lf 2885787659)) (node (lf 59927477723173) (lf 94560953008152) (lf 59927477723173) (lf 59927477723173)) (node (lf 11806492703664705601584) (lf 7600977379558972555294) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1892455) (lf 950357389318963242) (lf 1892455) (lf 1892455))) (node (node (lf 3288473613) (lf 3359103) (lf 9445831973799331790956) (lf 3288473613)) (node (lf 35737416605713) (lf 837769590141796376) (lf 35737416605713) (lf 35737416605713)) (node (lf 5302231115) (lf 900814491527741484) (lf 5302231115) (lf 5302231115)) (node (lf 140203773255855) (lf 9445795890026731372552) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 15944730714125) (lf 12215148598) (lf 15944730714125) (lf 15944730714125)) (node (lf 1499191) (lf 1134999473395925020) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 113261777895476) (lf 1728707) (lf 1728707)) (node (lf 70926889558125) (lf 9445795892225754628108) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 9463472261) (lf 3440925) (lf 9445579732637779984420) (lf 9463472261)) (node (lf 11879653543) (lf 9371720687753653223440) (lf 11879653543) (lf 11879653543)) (node (lf 35738356244535) (lf 6641584558137745408030) (lf 35738356244535) (lf 35738356244535)) (node (lf 17248788689) (lf 9298086864632337252424) (lf 17248788689) (lf 17248788689))) (node (node (lf 80999653353768227677749252) (lf 3424597) (lf 8560136023695180660784) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 810734797835190296) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 46734412161093) (lf 6641611585233067819048) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282128667113555558440) (lf 5239505895649074839560) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 936845489248256140) (lf 89619862323216) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 864788446912544912) (lf 900825483422728216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130305886871749) (lf 7379508373079091216430) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727597867109) (lf 8707529812508821061644) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 2080612377) (lf 1144026468625399884) (lf 2080612377) (lf 2080612377)) (node (lf 12282405033) (lf 954858784151683100) (lf 12282405033) (lf 12282405033)) (node (lf 974937) (lf 9297996782744185028662) (lf 974937) (lf 974937)) (node (lf 141304224522429) (lf 8781496933888400261134) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11208302727) (lf 3178801) (lf 7010555472807673069606) (lf 11208302727)) (node (lf 1400875) (lf 100065222246416) (lf 1400875) (lf 1400875)) (node (lf 69823216672815) (lf 6641611579735509680158) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925351) (lf 116562057658446) (lf 1925351) (lf 1925351))) (node (node (lf 43432789811215) (lf 3514795) (lf 7231970451485188653106) (lf 43432789811215)) (node (lf 25841409253391) (lf 1134999473395925016) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302198343) (lf 7822320299542938452008) (lf 5302198343) (lf 5302198343)) (node (lf 16040943819) (lf 6125057697579801018376) (lf 16040943819) (lf 16040943819))) (node (node (lf 83417800140907063963435012) (lf 139646432731160) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8929061901273753084066) (lf 1144026463994478616) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 100949364644900102929465358) (lf 113261375242286) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023543) (lf 7231889365801174908940) (lf 2023543) (lf 2023543))) (node (node (lf 1351843) (lf 774698303697911824) (lf 1351843) (lf 1351843)) (node (lf 105016045559987) (lf 900819985864507420) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023575) (lf 139650191573046) (lf 2023575) (lf 2023575)) (node (lf 141304358985919) (lf 6936768486617095995412) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 79790579942186610048679940) (lf 3522875) (lf 9445804913718660546598) (lf 79790579942186610048679940)) (node (lf 33538393350187) (lf 109960827043856) (lf 33538393350187) (lf 33538393350187)) (node (lf 140200551866551) (lf 7822257243650597011486) (lf 140200551866551) (lf 140200551866551)) (node (lf 7852630117) (lf 950352988990685192) (lf 7852630117) (lf 7852630117))) (node (node (lf 113811198828687) (lf 3252619) (lf 8707908141265799938108) (lf 113811198828687)) (node (lf 96218744414351) (lf 864786790262095896) (lf 96218744414351) (lf 96218744414351)) (node (lf 99135754527527676485877768) (lf 6863008545114027376684) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104127393965) (lf 6936768480020026228744) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671546503) (lf 138551552344092) (lf 10671546503) (lf 10671546503)) (node (lf 12148170917) (lf 810734797835190300) (lf 12148170917) (lf 12148170917)) (node (lf 44535523123217) (lf 102266661453876) (lf 44535523123217) (lf 44535523123217)) (node (lf 13872528070710125199448) (lf 8707709956493916209164) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 125906229502117) (lf 810727101253779472) (lf 125906229502117) (lf 125906229502117)) (node (lf 33539064504349) (lf 918839882200645660) (lf 33539064504349) (lf 33539064504349)) (node (lf 680011) (lf 113262180548666) (lf 680011) (lf 680011)) (node (lf 17249067261) (lf 9445588731040941719572) (lf 17249067261) (lf 17249067261)))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 8781695095570539806740) (lf 90119)) (node (lf 8412526037914533249156) (lf 9663905808) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738221977629) (lf 1135012667535654940) (lf 35738221977629) (lf 35738221977629)) (node (lf 1810643) (lf 12483231802) (lf 1810643) (lf 1810643))) (node (node (lf 92918464454789) (lf 3375425) (lf 8560081977201117233194) (lf 92918464454789)) (node (lf 59926403964965) (lf 113259361976336) (lf 59926403964965) (lf 59926403964965)) (node (lf 140200551833775) (lf 7379562407478526738462) (lf 140200551833775) (lf 140200551833775)) (node (lf 15906709733) (lf 1071933684510777356) (lf 15906709733) (lf 15906709733))) (node (node (lf 7600842271574581174406) (lf 3473785) (lf 9445795918614033694780) (lf 7600842271574581174406)) (node (lf 7010555477762724118670) (lf 1144009971319816216) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912455598217) (lf 819749698234925100) (lf 114912455598217) (lf 114912455598217)) (node (lf 9298226494919463764140) (lf 8560136001704948105224) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10330573011789929414664) (lf 783720904101576748) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12685058213) (lf 10603446300) (lf 12685058213) (lf 12685058213)) (node (lf 14027448465) (lf 7822284277342989189172) (lf 14027448465) (lf 14027448465)) (node (lf 17114833147) (lf 8707718963693170966540) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1597587) (lf 3227925) (lf 8707628904894762926116) (lf 1597587)) (node (lf 22542605918217) (lf 7822176171160722800656) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557138605) (lf 14227767324) (lf 106115557138605) (lf 106115557138605)) (node (lf 6241755165) (lf 954868682172563520) (lf 6241755165) (lf 6241755165))) (node (node (lf 11476787339) (lf 3440973) (lf 7231979454286396899370) (lf 11476787339)) (node (lf 130304007577771) (lf 105557411463192) (lf 130304007577771) (lf 130304007577771)) (node (lf 17248559295) (lf 927828392710619166) (lf 17248559295) (lf 17248559295)) (node (lf 7449927719) (lf 1044951123436044330) (lf 7449927719) (lf 7449927719))) (node (node (lf 79724190736521) (lf 3506559) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751783085) (lf 1135007169977434136) (lf 106114751783085) (lf 106114751783085)) (node (lf 13758980235) (lf 113261241024556) (lf 13758980235) (lf 13758980235)) (node (lf 1144045712428351662) (lf 8707502790911056789516) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 85837127663780156267462668) (lf 918841539252813888) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11437512780695877238806) (lf 954857684640038940) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 102762974726248130400632900) (lf 9298113875234985246772) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 114852675792889672658419772) (lf 8707601871202370748430) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11074117765) (lf 3293473) (lf 8781695104366632828964) (lf 11074117765)) (node (lf 128104447402121) (lf 783705508053106704) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738356211743) (lf 7600815249972386922526) (lf 35738356211743) (lf 35738356211743)) (node (lf 17181671632) (lf 1135017065582624840) (lf 17181671632) (lf 17181671632))) (node (node (lf 112709673787525) (lf 3408215) (lf 8781505959779352690736) (lf 112709673787525)) (node (lf 8707709976289488437388) (lf 10603446296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 117111747322053) (lf 7379508369780556333096) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108541542600) (lf 9002641686692668473352) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10403094675) (lf 10938974232) (lf 10403094675) (lf 10403094675)) (node (lf 63225610018867) (lf 105561169854488) (lf 63225610018867) (lf 63225610018867)) (node (lf 130306960629957) (lf 6863008546213539004462) (lf 130306960629957) (lf 130306960629957)) (node (lf 112434676543674628493180980) (lf 6567779557548658819084) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 4362330129) (lf 14228676692) (lf 4362330129) (lf 4362330129)) (node (lf 12886393000) (lf 819754091852234780) (lf 12886393000) (lf 12886393000)) (node (lf 974871) (lf 109963377180726) (lf 974871) (lf 974871)) (node (lf 9445872513899808129212) (lf 6936714443421567451156) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208417415) (lf 3424565) (lf 9445534697741017825318) (lf 11208417415)) (node (lf 129204361732267) (lf 7379535378184181071888) (lf 129204361732267) (lf 129204361732267)) (node (lf 106115691405487) (lf 98966650126366) (lf 106115691405487) (lf 106115691405487)) (node (lf 1925315) (lf 9372081009808703979598) (lf 1925315) (lf 1925315))) (node (node (lf 81604190059559036492267526) (lf 3309929) (lf 9003074055346641010738) (lf 81604190059559036492267526)) (node (lf 61026049777679) (lf 837764092583575576) (lf 61026049777679) (lf 61026049777679)) (node (lf 8486430125394151096454) (lf 113260972589096) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68726792478797) (lf 8707601867903835865096) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 116558232961156) (lf 107214061027356) (lf 116558232961156) (lf 116558232961156)) (node (lf 33538661834789) (lf 1135023662652096536) (lf 33538661834789) (lf 33538661834789)) (node (lf 131405666967695) (lf 11677925422) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880247) (lf 6936768482219049484300) (lf 16577880247) (lf 16577880247))) (node (node (lf 29140078370853) (lf 864770297587499024) (lf 29140078370853) (lf 29140078370853)) (node (lf 7010609527555859234970) (lf 100063611633692) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973385241) (lf 7600923351756606799930) (lf 5973385241) (lf 5973385241)) (node (lf 1153061709118619838) (lf 9445525680646158417940) (lf 1153061709118619838) (lf 1153061709118619838))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 9445804903823055896596) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 6198817656675055681552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 33538661785629) (lf 109959216431132) (lf 33538661785629) (lf 33538661785629)) (node (lf 1728715) (lf 1144016568390189114) (lf 1728715) (lf 1728715))) (node (node (lf 900799099506311300) (lf 3547567) (lf 6936777505910978658346) (lf 900799099506311300)) (node (lf 33538393350181) (lf 138548129792016) (lf 33538393350181) (lf 33538393350181)) (node (lf 9371810785588483047582) (lf 864777997927317534) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443613413) (lf 936830092729516052) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175854093) (lf 3219847) (lf 9445777905315035807806) (lf 26939175854093)) (node (lf 1450033) (lf 900818886352863256) (lf 1450033) (lf 1450033)) (node (lf 8560262142083443769540) (lf 102266124582956) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69826438291535) (lf 9445579717244617195528) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3959676955) (lf 1144008874291871788) (lf 3959676955) (lf 3959676955)) (node (lf 16443154597) (lf 783718697226534940) (lf 16443154597) (lf 16443154597)) (node (lf 14027399313) (lf 9371810779537410097204) (lf 14027399313) (lf 14027399313)) (node (lf 17114816755) (lf 8781532961585907662860) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 7674638258362913259556) (lf 2483101701)) (node (lf 57727112241161) (lf 9371702673355143708688) (lf 57727112241161) (lf 57727112241161)) (node (lf 864795044787683500) (lf 983068) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 2072797) (lf 138551351017536) (lf 2072797) (lf 2072797))) (node (node (lf 7453250302387237781643) (lf 3408207) (lf 8707908131370195288106) (lf 7453250302387237781643)) (node (lf 103915728511141) (lf 229400) (lf 103915728511141) (lf 103915728511141)) (node (lf 17248559281) (lf 10604183582) (lf 17248559281) (lf 17248559281)) (node (lf 16040911015) (lf 1153037514493132842) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059465) (lf 819744752043212816) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751783057) (lf 918836583665713176) (lf 106114751783057) (lf 106114751783057)) (node (lf 59928551661581) (lf 954857687056285740) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 6272559594774731063308) (lf 16577896691) (lf 16577896691))) (node (node (lf 86441664369572064459407374) (lf 107215269593152) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12282388631) (lf 810743593928343580) (lf 12282388631) (lf 12282388631)) (node (lf 134704470204565) (lf 139650057355316) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792886373586534460) (lf 6936741461720796839950) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 6567806593440074252326) (lf 13221798021)) (node (lf 11342749833) (lf 7527082309176361648144) (lf 11342749833) (lf 11342749833)) (node (lf 34638576148527) (lf 6641602572536254922782) (lf 34638576148527) (lf 34638576148527)) (node (lf 942187) (lf 116561923440716) (lf 942187) (lf 942187))) (node (node (lf 918813498284261508) (lf 3539287) (lf 8560226095687728234544) (lf 918813498284261508)) (node (lf 26941189349391) (lf 783718697226534936) (lf 26941189349391) (lf 26941189349391)) (node (lf 117111747289221) (lf 100066832859176) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108407095464) (lf 6051198663690790535176) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1220629) (lf 105564055535640) (lf 1220629) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 13422362648) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707800064226900869260) (lf 102266258800686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 134705544077493) (lf 8707601870102859120652) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 4362280977) (lf 17047249022) (lf 4362280977) (lf 4362280977)) (node (lf 34638710399019) (lf 927840484519739420) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023641) (lf 9371864823832450269238) (lf 2023641) (lf 2023641)) (node (lf 70927023726655) (lf 8560036929110215540756) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 40133315338247) (lf 3408183) (lf 9445579733737291612198) (lf 40133315338247)) (node (lf 6862972516324592599178) (lf 9297996761853464100880) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 106115691372703) (lf 6863008537417445982238) (lf 106115691372703) (lf 106115691372703)) (node (lf 1597603) (lf 1135023662652391508) (lf 1597603) (lf 1597603))) (node (node (lf 96216999387271) (lf 3162479) (lf 8781505966376422457404) (lf 96216999387271)) (node (lf 131403519221931) (lf 11543085080) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729259986953) (lf 95669054717996) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788191944442740780) (lf 7010510420318724866056) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 116560313360516) (lf 107215269134364) (lf 116560313360516) (lf 116560313360516)) (node (lf 64324987412501) (lf 17046683672) (lf 64324987412501) (lf 64324987412501)) (node (lf 936862535504150670) (lf 1144009971320422446) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 70926621139049) (lf 8707655913298387664908) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 88255274414891845003001860) (lf 79172890460176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9224218816401005428890) (lf 900822184887795740) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777877) (lf 9298023806540972556346) (lf 1777877) (lf 1777877)) (node (lf 2105473) (lf 7674692292762348781588) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 7674593222366639472676) (lf 1138823)) (node (lf 127005338427527) (lf 711647914015047696) (lf 127005338427527) (lf 127005338427527)) (node (lf 95509714830349899919687724) (lf 13690830876) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1663131) (lf 109964048269376) (lf 1663131) (lf 1663131))) (node (node (lf 900812294115631236) (lf 3342661) (lf 9002812842170206535722) (lf 900812294115631236)) (node (lf 59927477755949) (lf 9372080975723843518480) (lf 59927477755949) (lf 59927477755949)) (node (lf 4362592305) (lf 900806794946347038) (lf 4362592305) (lf 4362592305)) (node (lf 16443547813) (lf 950362886474530852) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140957193) (lf 3441021) (lf 9003074085033454960744) (lf 1140957193)) (node (lf 26941189333009) (lf 98964099989528) (lf 26941189333009) (lf 26941189333009)) (node (lf 8560262142083443769480) (lf 7527172396562072010796) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140203773485231) (lf 8781695088973470040072) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12550627475) (lf 13087703092) (lf 12550627475) (lf 12550627475)) (node (lf 134702859460757) (lf 918826688060915740) (lf 134702859460757) (lf 134702859460757)) (node (lf 680003) (lf 9371846808334429126708) (lf 680003) (lf 680003)) (node (lf 16846250171) (lf 9445777877827245113356) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483200005) (lf 3522841) (lf 7010609514903689986084) (lf 2483200005)) (node (lf 57727649128457) (lf 7527046280379342618640) (lf 57727649128457) (lf 57727649128457)) (node (lf 1135011022429913260) (lf 139646433427484) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 778319) (lf 9298077857433082495048) (lf 778319) (lf 778319))) (node (node (lf 42334217707533) (lf 3293521) (lf 7010564485504485965872) (lf 42334217707533)) (node (lf 103915460010125) (lf 756691601501437976) (lf 103915460010125) (lf 103915460010125)) (node (lf 1630403) (lf 1144001175227400222) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 1071960072789844028) (lf 1908841) (lf 1908841))) (node (node (lf 114910844559501) (lf 10939924496) (lf 114910844559501) (lf 114910844559501)) (node (lf 106114751733905) (lf 102262634922008) (lf 106114751733905) (lf 106114751733905)) (node (lf 100344827939107644646129676) (lf 139649520484396) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007157) (lf 7010429357724455305228) (lf 2007157) (lf 2007157))) (node (node (lf 104464276209806) (lf 1135017070347386952) (lf 104464276209806) (lf 104464276209806)) (node (lf 16577388711) (lf 900815587817930780) (lf 16577388711) (lf 16577388711)) (node (lf 9002984002601856041108) (lf 7084387493895012302902) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304224719085) (lf 9445525677347623534606) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 9445498668943998795814) (lf 2617368583)) (node (lf 15637815465) (lf 9371756716550672252944) (lf 15637815465) (lf 15637815465)) (node (lf 69823216705583) (lf 7822194193255813709854) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990885) (lf 1135019264605880396) (lf 1990885) (lf 1990885))) (node (node (lf 918828891648401540) (lf 3490139) (lf 9445795912016963928112) (lf 918828891648401540)) (node (lf 34637904994319) (lf 954855485616750616) (lf 34637904994319) (lf 34637904994319)) (node (lf 8412670170696942895236) (lf 102265856147496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726091) (lf 8559955857719852957704) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801155093) (lf 1335320) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816619585683) (lf 954875276826345496) (lf 102816619585683) (lf 102816619585683)) (node (lf 1695823) (lf 9298059828740921819182) (lf 1695823) (lf 1695823)) (node (lf 1103514964915290292) (lf 6567806579146423091212) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 319523) (lf 79166716444688) (lf 319523) (lf 319523)) (node (lf 94905178124558541550665754) (lf 1135006070465789980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728663) (lf 954863184614424630) (lf 1728663) (lf 1728663)) (node (lf 115457101795695841518534718) (lf 7010528441314304147476) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 40133852274697) (lf 3359035) (lf 8781695105466144456742) (lf 40133852274697)) (node (lf 8633913991695749628042) (lf 9298023783451228373008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 140200686117023) (lf 9371765731446508404766) (lf 140200686117023) (lf 140200686117023)) (node (lf 7852597349) (lf 139654889193596) (lf 7852597349) (lf 7852597349))) (node (node (lf 113811198713999) (lf 3178869) (lf 8707746011679214305340) (lf 113811198713999)) (node (lf 105015240155279) (lf 810743593928343576) (lf 105015240155279) (lf 105015240155279)) (node (lf 57729796874249) (lf 98967589650476) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127590605) (lf 6936741458422261956616) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3691192343) (lf 1335324) (lf 3691192343) (lf 3691192343)) (node (lf 11363716799950764785684) (lf 756691601501437980) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1712209) (lf 9371765743541136310324) (lf 1712209) (lf 1712209)) (node (lf 13872528070710259515480) (lf 7010609501709550452748) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 125905692598437) (lf 756683904920027152) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222026781) (lf 102262634922012) (lf 35738222026781) (lf 35738222026781)) (node (lf 761939) (lf 9371846811632964010042) (lf 761939) (lf 761939)) (node (lf 70926889590849) (lf 9445579723841686962196) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1204363) (lf 3293453) (lf 6567806592340562624548) (lf 1204363)) (node (lf 8486322021408760414342) (lf 6641584550441164013584) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 139101174472891) (lf 13825064988) (lf 139101174472891) (lf 139101174472891)) (node (lf 6241820749) (lf 918839885153534016) (lf 6241820749) (lf 6241820749))) (node (node (lf 9597722763) (lf 3424585) (lf 8707709972986590625834) (lf 9597722763)) (node (lf 59926403915789) (lf 95660598853656) (lf 59926403915789) (lf 59926403915789)) (node (lf 12953575613) (lf 112160789856286) (lf 12953575613) (lf 12953575613)) (node (lf 7449944167) (lf 950362886877184042) (lf 7449944167) (lf 7449944167))) (node (node (lf 5435957261) (lf 3383707) (lf 5435957261) (lf 5435957261)) (node (lf 91880723694654925561987088) (lf 864791188308672536) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7181295691) (lf 9371846803936382615596) (lf 7181295691) (lf 7181295691)) (node (lf 1144045712696983758) (lf 9445831918823750402056) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1946329101) (lf 13087719478) (lf 1946329101) (lf 1946329101)) (node (lf 34638307680295) (lf 1144006672784883740) (lf 34638307680295) (lf 34638307680295)) (node (lf 1990867) (lf 927840487338524724) (lf 1990867) (lf 1990867)) (node (lf 70926889558077) (lf 9445831921022773657612) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 8707718976887310499876) (lf 10000343173)) (node (lf 97318121824393) (lf 6641611572038928285712) (lf 97318121824393) (lf 97318121824393)) (node (lf 35738356244527) (lf 6715371534432717832222) (lf 35738356244527) (lf 35738356244527)) (node (lf 17248755921) (lf 116561655005256) (lf 17248755921) (lf 17248755921))) (node (node (lf 81000834017446539126980612) (lf 3473749) (lf 8707709976285125509168) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 819741997224149016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 55531042054213) (lf 6715398561528040243240) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282196222757367775272) (lf 5460866824533992112136) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 936845489248256136) (lf 107212048367632) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 864788446912512144) (lf 918839882200645656) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 130306155323589) (lf 7527082325669036064814) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727597867093) (lf 9002677717688710758412) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2080612369) (lf 13826023502) (lf 2080612369) (lf 2080612369)) (node (lf 12953510057) (lf 11677319196) (lf 12953510057) (lf 12953510057)) (node (lf 729111) (lf 9371783759039157452854) (lf 729111) (lf 729111)) (node (lf 139104664527037) (lf 8781713106670514438158) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13355786375) (lf 3211569) (lf 7674638259462424887334) (lf 13355786375)) (node (lf 32438747504683) (lf 819734305072136208) (lf 32438747504683) (lf 32438747504683)) (node (lf 69823216672799) (lf 95668115193886) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990887) (lf 13825409102) (lf 1990887) (lf 1990887))) (node (node (lf 43433863553039) (lf 3162467) (lf 8707709977384637136946) (lf 43433863553039)) (node (lf 61026049810471) (lf 1144006672784883736) (lf 61026049810471) (lf 61026049810471)) (node (lf 98531217785703672605851654) (lf 109962437656616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943787) (lf 6272631650169745866760) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840616371454885892) (lf 139646432993304) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8929043885775664726162) (lf 13825064984) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929432590) (lf 9298086850338686091310) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523817079) (lf 8560054939110678544396) (lf 8523817079) (lf 8523817079))) (node (node (lf 1368227) (lf 783705503086870544) (lf 1368227) (lf 1368227)) (node (lf 103916399583387) (lf 918834384642424860) (lf 103916399583387) (lf 103916399583387)) (node (lf 1108004269683425430) (lf 1135007169977974838) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 141304358953199) (lf 7010555462912068419604) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 79791760605864921497911300) (lf 3309885) (lf 9445831935316424818726) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 900799098364952592) (lf 26941055131661) (lf 26941055131661)) (node (lf 105015911243935) (lf 102265185058846) (lf 105015911243935) (lf 105015911243935)) (node (lf 7315693637) (lf 1044909887320645640) (lf 7315693637) (lf 7315693637))) (node (node (lf 6420178585566483398790) (lf 3375481) (lf 8781695117560772362300) (lf 6420178585566483398790)) (node (lf 131403384971431) (lf 900815587817930776) (lf 131403384971431) (lf 131403384971431)) (node (lf 99135754527527676485861384) (lf 7379517379178834346028) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1135037413930598604) (lf 8560081958509419560968) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12282224791) (lf 139651063988252) (lf 12282224791) (lf 12282224791)) (node (lf 12148170901) (lf 819741997224149020) (lf 12148170901) (lf 12148170901)) (node (lf 1513254010252492816) (lf 837768494790950964) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2056315) (lf 8781496932788888633356) (lf 2056315) (lf 2056315))) (node (node (lf 125905692565637) (lf 819734300642738192) (lf 125905692565637) (lf 125905692565637)) (node (lf 68723570860085) (lf 927847081589604380) (lf 68723570860085) (lf 68723570860085)) (node (lf 1007699) (lf 927843785873408058) (lf 1007699) (lf 1007699)) (node (lf 141304359002305) (lf 8560172037099036901396) (lf 141304359002305) (lf 141304359002305)))))) (node (node (node (node (node (lf 155655) (lf 3293443) (lf 9003056024455457079316) (lf 155655)) (node (lf 8412526040113556504708) (lf 79172890492944) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 68723839311925) (lf 1144019866924613660) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810635) (lf 138550948364346) (lf 1810635) (lf 1810635))) (node (node (lf 110510650499205) (lf 3408193) (lf 8707655929791062081578) (lf 110510650499205)) (node (lf 33538124898317) (lf 116557896908816) (lf 33538124898317) (lf 33538124898317)) (node (lf 140200551833759) (lf 7527136360068471586846) (lf 140200551833759) (lf 140200551833759)) (node (lf 16443580645) (lf 950352989393338382) (lf 16443580645) (lf 16443580645))) (node (node (lf 7600842271574514024582) (lf 3506553) (lf 9445804925813288452156) (lf 7600842271574514024582)) (node (lf 8781505959783715651750) (lf 819754091852234776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595131529) (lf 9371765739143089799212) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413527748780) (lf 8707709954294892953608) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1269787) (lf 837764099630121004) (lf 1269787) (lf 1269787)) (node (lf 12685058197) (lf 86869471903772) (lf 12685058197) (lf 12685058197)) (node (lf 14027432137) (lf 105565196386356) (lf 14027432137) (lf 14027432137)) (node (lf 16980599027) (lf 9002866868873060663308) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 9445498667844487168036) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 92368640737296) (lf 57727112241189) (lf 57727112241189)) (node (lf 139101174472885) (lf 116556286296092) (lf 139101174472885) (lf 139101174472885)) (node (lf 8389369885) (lf 9298113881832055013440) (lf 8389369885) (lf 8389369885))) (node (node (lf 13624270987) (lf 3457357) (lf 8560145027595900534826) (lf 13624270987)) (node (lf 95119232770189) (lf 109955994845208) (lf 95119232770189) (lf 95119232770189)) (node (lf 141300197744817) (lf 116558836432926) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040927463) (lf 1062965521945559082) (lf 16040927463) (lf 16040927463))) (node (node (lf 97316511015053) (lf 3539327) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524526737) (lf 1144014369366392856) (lf 97318524526737) (lf 97318524526737)) (node (lf 8634004080183119200394) (lf 927836089292013612) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9372022478413690945710) (lf 9445372553860781031436) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1302559) (lf 954870336271843392) (lf 1302559) (lf 1302559)) (node (lf 11437512784544503480342) (lf 11543085084) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762089264516544363790356) (lf 9371900851529957670964) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 114852675792889672658288700) (lf 6936723447322287325198) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221601413) (lf 3178789) (lf 9003074047650059616292) (lf 13221601413)) (node (lf 11879653541) (lf 6715425569931664982032) (lf 11879653541) (lf 11879653541)) (node (lf 69823350956087) (lf 92369580261406) (lf 69823350956087) (lf 69823350956087)) (node (lf 17181638864) (lf 1144024264971583560) (lf 17181638864) (lf 17181638864))) (node (node (lf 112711552868493) (lf 3424599) (lf 9002866888664269963312) (lf 112711552868493)) (node (lf 1433647) (lf 86869471903768) (lf 1433647) (lf 1433647)) (node (lf 125908377215173) (lf 7822230227550390878248) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108541542568) (lf 9445363544462503018504) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12013707411) (lf 94568939094040) (lf 12013707411) (lf 12013707411)) (node (lf 32439284424723) (lf 1135012667535654936) (lf 32439284424723) (lf 32439284424723)) (node (lf 130305886822541) (lf 7822239238048180518958) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664576181) (lf 6936714439023520940044) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1946361873) (lf 1135023667417153620) (lf 1946361873) (lf 1946361873)) (node (lf 12886376616) (lf 837768490630152220) (lf 12886376616) (lf 12886376616)) (node (lf 103367511432038938879508502) (lf 900819989085880374) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9335178535360133824700) (lf 8707601874500905631764) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13356032135) (lf 3506485) (lf 7010609516003201613862) (lf 13356032135)) (node (lf 102815948431499) (lf 7527109330774125920272) (lf 102815948431499) (lf 102815948431499)) (node (lf 106115691405471) (lf 810734802398773278) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925283) (lf 14228062292) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365067) (lf 3342697) (lf 7231979464182001549372) (lf 87420906365067)) (node (lf 97318524510375) (lf 918828887084204056) (lf 97318524510375) (lf 97318524510375)) (node (lf 1646665) (lf 11275272232) (lf 1646665) (lf 1646665)) (node (lf 68726792429645) (lf 8781388844198808289288) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 116560313360530) (lf 100066497314844) (lf 116560313360530) (lf 116560313360530)) (node (lf 33538661834773) (lf 1144030862041055256) (lf 33538661834773) (lf 33538661834773)) (node (lf 131405532717199) (lf 138550143057966) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114783975) (lf 7010555458514021908492) (lf 17114783975) (lf 17114783975))) (node (node (lf 88253503491431971867082756) (lf 918813493921251344) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9224227824150620029098) (lf 1135007169977434140) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901705) (lf 7822284280641524072506) (lf 8120901705) (lf 8120901705)) (node (lf 1153061709118554302) (lf 6936777493816350752788) (lf 1153061709118554302) (lf 1153061709118554302))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 9445831925420820168724) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 6641539514444890226704) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 68723570810925) (lf 1135017065582231580) (lf 68723570810925) (lf 68723570810925)) (node (lf 2056403) (lf 9372080998813587701818) (lf 2056403) (lf 2056403))) (node (node (lf 7379454313395251101828) (lf 3178821) (lf 7231925411090868355114) (lf 7379454313395251101828)) (node (lf 26941055082509) (lf 139647641436176) (lf 26941055082509) (lf 26941055082509)) (node (lf 9371806279240076607646) (lf 9298023791147809767454) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15906676933) (lf 1098959680724262932) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140973577) (lf 3375485) (lf 9003074061943710777406) (lf 1140973577)) (node (lf 26941189365801) (lf 918833285130780696) (lf 26941189365801) (lf 26941189365801)) (node (lf 7969930299079227113608) (lf 837764096744439852) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826438094895) (lf 8560145008904202862600) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10671579283) (lf 13087653934) (lf 10671579283) (lf 10671579283)) (node (lf 16443154581) (lf 810740295393411100) (lf 16443154581) (lf 16443154581)) (node (lf 941365585509941392) (lf 7527172400960118521908) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114816747) (lf 9445615748240659480588) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 8560081973902582349860) (lf 4630585349)) (node (lf 26940786647049) (lf 6641602564839673528336) (lf 26940786647049) (lf 26940786647049)) (node (lf 9298023808194401697964) (lf 16912449564) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 14832804045) (lf 139650862661696) (lf 14832804045) (lf 14832804045))) (node (node (lf 1155085) (lf 3440975) (lf 9003056036550084984874) (lf 1155085)) (node (lf 97318390243469) (lf 8053293080) (lf 97318390243469) (lf 97318390243469)) (node (lf 1153027620231151792) (lf 138549069316126) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16577781927) (lf 846773492539424816) (lf 16577781927) (lf 16577781927))) (node (node (lf 114910844559503) (lf 878307490117713936) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751766697) (lf 927843783054671896) (lf 106114751766697) (lf 106114751766697)) (node (lf 100344827939109294114947140) (lf 9371900847131911159852) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846332147) (lf 6493920523659648335884) (lf 16846332147) (lf 16846332147))) (node (node (lf 105014032031887) (lf 1135014321366990912) (lf 105014032031887) (lf 105014032031887)) (node (lf 16577388723) (lf 819750793317302300) (lf 16577388723) (lf 16577388723)) (node (lf 9003002018649834406084) (lf 1135006070466347060) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141304224768245) (lf 8707628892800135020558) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 7231862348606289805445) (lf 3326245) (lf 6936741474914936373286) (lf 7231862348606289805445)) (node (lf 15637749925) (lf 98965710602256) (lf 15637749925) (lf 15637749925)) (node (lf 34638576148511) (lf 6715389548831227346974) (lf 34638576148511) (lf 34638576148511)) (node (lf 106994141370981130044981282) (lf 13691191372) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7527046280383705464964) (lf 3359067) (lf 8707908134668730171440) (lf 7527046280383705464964)) (node (lf 61026184060971) (lf 810740295393411096) (lf 61026184060971) (lf 61026184060971)) (node (lf 8412670172896167502018) (lf 9371765736944066543656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449960491) (lf 6272559592575707807752) (lf 7449960491) (lf 7449960491))) (node (node (lf 46731190509587) (lf 107215269134360) (lf 46731190509587) (lf 46731190509587)) (node (lf 92487031319405306755432466) (lf 109959216431128) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8707854109071898132620) (lf 837765196256067630) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135041812513980628) (lf 9445471633052583362572) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1297071879068286992) (lf 138549404860536) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 33539064487979) (lf 954862082686615580) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777815) (lf 113261912113206) (lf 1777815) (lf 1777815)) (node (lf 115457138711704186634747998) (lf 6494019607249497178132) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 40133852209159) (lf 3424567) (lf 8781505954281794551846) (lf 40133852209159)) (node (lf 8633913991695816810658) (lf 9371783738148436525072) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 140200686117047) (lf 100066161770526) (lf 140200686117047) (lf 140200686117047)) (node (lf 8929278100447367282850) (lf 1144030862041350228) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113809185431687) (lf 3285391) (lf 9002866895261339729980) (lf 113809185431687)) (node (lf 105015240155303) (lf 94566053412888) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729796874309) (lf 9371729710346070769708) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127639757) (lf 8560036922513145774088) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1237015) (lf 116559171977244) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 138546787581976) (lf 33538661720085) (lf 33538661720085)) (node (lf 1071971074416656526) (lf 100067638165556) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 70926621122665) (lf 9002803818478277361676) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 88255274414894044026257412) (lf 1134986279256260624) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9224227823600260169882) (lf 918836583665713180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368585) (lf 7822320309438543102010) (lf 14564368585) (lf 14564368585)) (node (lf 70927023841401) (lf 8560136008302017871892) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 8560036937906308562980) (lf 1204359)) (node (lf 6715398561535624495238) (lf 9297870661063897497616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 95509714830349899516968988) (lf 112158239719452) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 2056347) (lf 900825486644019264) (lf 2056347) (lf 2056347))) (node (node (lf 1138699) (lf 3342663) (lf 7010609518202224869418) (lf 1138699)) (node (lf 59926672416781) (lf 86863432089624) (lf 59926672416781) (lf 59926672416781)) (node (lf 70922862583857) (lf 9298059819944828796958) (lf 70922862583857) (lf 70922862583857)) (node (lf 15369543845) (lf 950352991003951142) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175837705) (lf 3506557) (lf 9445795942803289505896) (lf 26939175837705)) (node (lf 35737416622097) (lf 1135006070465789976) (lf 35737416622097) (lf 35737416622097)) (node (lf 8560262142083443753096) (lf 7822320301741961707564) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 140203773452495) (lf 9445777875628221857800) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12550627467) (lf 98966986227764) (lf 12550627467) (lf 12550627467)) (node (lf 134702322458773) (lf 11274616860) (lf 134702322458773) (lf 134702322458773)) (node (lf 942163) (lf 7822338320538517733428) (lf 942163) (lf 942163)) (node (lf 9372081034555501134010) (lf 8781713105571002810380) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 4630683653) (lf 3375389) (lf 8560136017098110894116) (lf 4630683653)) (node (lf 97318121824421) (lf 94567664025616) (lf 97318121824421) (lf 97318121824421)) (node (lf 1135012671898681516) (lf 1144052852273938460) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1040479) (lf 113263120072776) (lf 1040479) (lf 1040479))) (node (node (lf 24740957888517) (lf 3375445) (lf 7010609521500759752752) (lf 24740957888517)) (node (lf 130304812884133) (lf 774706000279355416) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663171) (lf 9372080983420424912926) (lf 1663171) (lf 1663171)) (node (lf 66527500754985) (lf 1098994320172548156) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 114910844559497) (lf 9664225296) (lf 114910844559497) (lf 114910844559497)) (node (lf 864788446912544936) (lf 1135009369000722456) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 130306155323595) (lf 1135001672419835948) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727597867123) (lf 7231790286609372577804) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 104464276177038) (lf 13691805772) (lf 104464276177038) (lf 104464276177038)) (node (lf 9076653868811560468630) (lf 918829986595848220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 102266795671606) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224719037) (lf 8560136005003482988558) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 9597689991) (lf 3326247) (lf 6567833615037838524454) (lf 9597689991)) (node (lf 15637749897) (lf 6863008529720864587792) (lf 15637749897) (lf 15637749897)) (node (lf 69823216705567) (lf 94568603549726) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876163) (lf 1144026463994839116) (lf 1876163) (lf 1876163))) (node (node (lf 1171471) (lf 3539291) (lf 9445804919216218685488) (lf 1171471)) (node (lf 61026184060943) (lf 11274616856) (lf 61026184060943) (lf 61026184060943)) (node (lf 8412670172895966150788) (lf 7379562412976084877352) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906726059) (lf 9002677715489687502856) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190509573) (lf 1597464) (lf 46731190509573) (lf 46731190509573)) (node (lf 133603213631667) (lf 13690830872) (lf 133603213631667) (lf 133603213631667)) (node (lf 100949364644900102929465414) (lf 112161863598126) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298262528114529304756) (lf 6936741460621285212172) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 352291) (lf 711647907975200784) (lf 352291) (lf 352291)) (node (lf 94905178124558541550600218) (lf 1144013269854748700) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 12214796342) (lf 2023623) (lf 2023623)) (node (lf 141304358985975) (lf 8707628896098669903892) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 40134926016521) (lf 3391803) (lf 8781713119864653971494) (lf 40134926016521)) (node (lf 1417261) (lf 9371810759746200797200) (lf 1417261) (lf 1417261)) (node (lf 105015911309487) (lf 7379535385880762466334) (lf 105015911309487) (lf 105015911309487)) (node (lf 7047258181) (lf 1144052852273938552) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911371) (lf 3277173) (lf 9445615774628938547260) (lf 96217938911371)) (node (lf 131404458762415) (lf 819750793317302296) (lf 131404458762415) (lf 131404458762415)) (node (lf 99135754527527676485877828) (lf 810742498980167724) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 139104127590573) (lf 8560054936911655288840) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3691241495) (lf 548892) (lf 3691241495) (lf 3691241495)) (node (lf 11363716799950764670996) (lf 774706000279355420) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 44535523156041) (lf 7379535397975390371892) (lf 44535523156041) (lf 44535523156041)) (node (lf 13872496543863466164312) (lf 7231970430594467725324) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 99517145063557) (lf 774698303697944592) (lf 99517145063557) (lf 99517145063557)) (node (lf 68723839311931) (lf 1135009369000722460) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007709) (lf 112162668904506) (lf 1007709) (lf 1007709)) (node (lf 14167680482238421467200) (lf 8560145015501272629268) (lf 14167680482238421467200) (lf 14167680482238421467200))))) (node (node (node (node (lf 1335435) (lf 3326221) (lf 6936741473815424745508) (lf 1335435)) (node (lf 8486322024707295297670) (lf 6862945479326081286160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 103916399665325) (lf 113257751363612) (lf 103916399665325) (lf 103916399665325)) (node (lf 8389369941) (lf 9298077853035035983936) (lf 8389369941) (lf 8389369941))) (node (node (lf 10403029131) (lf 3457353) (lf 8781496949281563050026) (lf 10403029131)) (node (lf 59927477723149) (lf 98959536390168) (lf 59927477723149) (lf 59927477723149)) (node (lf 106115691421873) (lf 918821193455861790) (lf 106115691421873) (lf 106115691421873)) (node (lf 7986815079) (lf 950363986388828202) (lf 7986815079) (lf 7986815079))) (node (node (lf 3288473609) (lf 3408255) (lf 3288473609) (lf 3288473609)) (node (lf 11215841098488869093392) (lf 954863182198259736) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5302214667) (lf 7600977387255553949740) (lf 5302214667) (lf 5302214667)) (node (lf 1144045712696983726) (lf 6272532573176966791180) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 4093878293) (lf 1135014320695902262) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579116744491030) (lf 810742494416699420) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1728659) (lf 9371873829932193398836) (lf 1728659) (lf 1728659)) (node (lf 70926889492541) (lf 9002677718788222386190) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 9445588739837034741796) (lf 11074084997)) (node (lf 128104984289447) (lf 6862972500923845558288) (lf 128104984289447) (lf 128104984289447)) (node (lf 35738356244511) (lf 7084306415907579953182) (lf 35738356244511) (lf 35738356244511)) (node (lf 140752254075088) (lf 13422755912) (lf 140752254075088) (lf 140752254075088))) (node (node (lf 81000834017453136398098436) (lf 3490133) (lf 8781496952580097933360) (lf 81000834017453136398098436)) (node (lf 8707655931444491223180) (lf 837756396002066456) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 97926681079912863791333380) (lf 7379481348182792060968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757233557544) (lf 6493884492663606050824) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 936845489248239752) (lf 1135014318145765392) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 864788446778294416) (lf 927847081589604376) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 114912724033677) (lf 7822230230848925761582) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727597867061) (lf 9445399575458545303564) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 4362330141) (lf 14227767331) (lf 4362330141) (lf 4362330141)) (node (lf 12953493673) (lf 95665565057052) (lf 12953493673) (lf 12953493673)) (node (lf 974931) (lf 7527136373262611120182) (lf 974931) (lf 974931)) (node (lf 9445872513900345131228) (lf 9445831922122285285390) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134610055) (lf 3244337) (lf 8560081975002093977638) (lf 10134610055)) (node (lf 90068884532267570048622626) (lf 9297978747454954586128) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 69823216607263) (lf 783713204634501150) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892547) (lf 138552290541646) (lf 1892547) (lf 1892547))) (node (node (lf 25840603750411) (lf 3228003) (lf 9002857882564526833714) (lf 25840603750411)) (node (lf 61027123585067) (lf 783720896249823256) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893181639) (lf 900812292504485928) (lf 13893181639) (lf 13893181639)) (node (lf 16846250155) (lf 6493992579054663139336) (lf 16846250155) (lf 16846250155))) (node (node (lf 117110136283283) (lf 139651063988248) (lf 117110136283283) (lf 117110136283283)) (node (lf 8929061900174174208146) (lf 1135020364117164056) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 100949364644899552838074382) (lf 116559910174766) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121147447) (lf 8707628891700623392780) (lf 8121147447) (lf 8121147447))) (node (node (lf 1400995) (lf 810727101253746704) (lf 1400995) (lf 1400995)) (node (lf 138001394393259) (lf 927841584031383580) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777753) (lf 9372080996614564446262) (lf 1777753) (lf 1777753)) (node (lf 141304358953151) (lf 8560081965106489327636) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 79791760605869320014209030) (lf 3326269) (lf 6936768498711723900970) (lf 79791760605869320014209030)) (node (lf 59926672416811) (lf 112159850332176) (lf 59926672416811) (lf 59926672416811)) (node (lf 140200551866543) (lf 837756400163045406) (lf 140200551866543) (lf 140200551866543)) (node (lf 7852564549) (lf 950349690724188172) (lf 7852564549) (lf 7852564549))) (node (node (lf 7600770206283894702214) (lf 3408249) (lf 9003056046445689634876) (lf 7600770206283894702214)) (node (lf 131403384971407) (lf 11677319192) (lf 131403384971407) (lf 131403384971407)) (node (lf 110514274869385) (lf 7527091331768779194412) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135037413930598572) (lf 8707655911099364409352) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 819742003734659206) (lf 878307491057238046) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16443154611) (lf 864777994168942620) (lf 16443154611) (lf 16443154611)) (node (lf 1513254010118275088) (lf 9371783757939645825076) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8523849851) (lf 9002857861673805905932) (lf 8523849851) (lf 8523849851))) (node (node (lf 6641602578041397330052) (lf 837748699420655632) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 33539064438813) (lf 954868679756480540) (lf 33539064438813) (lf 33539064438813)) (node (lf 614427) (lf 116560715481146) (lf 614427) (lf 614427)) (node (lf 17249067201) (lf 9002893894868871446548) (lf 17249067201) (lf 17249067201)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 9445777882225291624468) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1134986279256293392) (lf 1368103) (lf 1368103)) (node (lf 68723839311917) (lf 918844280247222300) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056413) (lf 139650460008506) (lf 2056413) (lf 2056413))) (node (node (lf 110512261177481) (lf 3440961) (lf 9002803834970951778346) (lf 110512261177481)) (node (lf 59927477723179) (lf 954842293893496848) (lf 59927477723179) (lf 59927477723179)) (node (lf 140200551768223) (lf 7600923336363444011038) (lf 140200551768223) (lf 140200551768223)) (node (lf 15638241477) (lf 950352989795991572) (lf 15638241477) (lf 15638241477))) (node (node (lf 1187857) (lf 3539321) (lf 9445831947411052724284) (lf 1187857)) (node (lf 8781505959783715651726) (lf 837768490630152216) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107668971721) (lf 7527109346167288709164) (lf 128107668971721) (lf 128107668971721)) (node (lf 1957999) (lf 8781496930589865377800) (lf 1957999) (lf 1957999))) (node (node (lf 2080612379) (lf 13087637548) (lf 2080612379) (lf 2080612379)) (node (lf 16443220149) (lf 1134993975837704220) (lf 16443220149) (lf 16443220149)) (node (lf 114912724066449) (lf 864790092555223092) (lf 114912724066449) (lf 114912724066449)) (node (lf 16980599019) (lf 9445588726642895208460) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1089541) (lf 3293461) (lf 6936768495413189017636) (lf 1089541)) (node (lf 26940786663433) (lf 756683910288834576) (lf 26940786663433) (lf 26940786663433)) (node (lf 139101174472877) (lf 1135023662652096540) (lf 139101174472877) (lf 139101174472877)) (node (lf 1810645) (lf 9371900858127027437632) (lf 1810645) (lf 1810645))) (node (node (lf 11476885643) (lf 3490125) (lf 8707718980185845383210) (lf 11476885643)) (node (lf 130303739125925) (lf 112155286536216) (lf 130303739125925) (lf 130303739125925)) (node (lf 12953559217) (lf 954849990474891294) (lf 12953559217) (lf 12953559217)) (node (lf 15638257831) (lf 1071972721200316458) (lf 15638257831) (lf 15638257831))) (node (node (lf 114908697059469) (lf 3342721) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751783081) (lf 864793387331960856) (lf 106114751783081) (lf 106114751783081)) (node (lf 1679437) (lf 9371873825534146887724) (lf 1679437) (lf 1679437)) (node (lf 7852679219) (lf 6051198665889813790732) (lf 7852679219) (lf 7852679219))) (node (node (lf 4228112407) (lf 12886237248) (lf 4228112407) (lf 4228112407)) (node (lf 12819292339) (lf 94566053412892) (lf 12819292339) (lf 12819292339)) (node (lf 102762974726248130400632852) (lf 12080578612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 114852675792889672121417788) (lf 7010510423617259749390) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 9445795905419894161444) (lf 11074183301)) (node (lf 97318121808009) (lf 6862999522521609830416) (lf 97318121808009) (lf 97318121808009)) (node (lf 69823350956079) (lf 9297915704756752678942) (lf 69823350956079) (lf 69823350956079)) (node (lf 843877) (lf 9372081006510169096264) (lf 843877) (lf 843877))) (node (node (lf 112711552835717) (lf 3473751) (lf 9445588746434104508464) (lf 112711552835717)) (node (lf 26941189349415) (lf 1134993975837704216) (lf 26941189349415) (lf 26941189349415)) (node (lf 117111478853765) (lf 98967321215016) (lf 117111478853765) (lf 117111478853765)) (node (lf 1049465172316979368) (lf 6493893499862860808200) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013723795) (lf 102265520603160) (lf 12013723795) (lf 12013723795)) (node (lf 63225878470707) (lf 1144019866924613656) (lf 63225878470707) (lf 63225878470707)) (node (lf 8707854109071898132676) (lf 100067235512366) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104664461493) (lf 7010501415318493364236) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 4362313753) (lf 1597560) (lf 4362313753) (lf 4362313753)) (node (lf 1531963) (lf 900818886352863260) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 112162400469046) (lf 1777875) (lf 1777875)) (node (lf 9445872510601273245884) (lf 9445471637450629873684) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 7305658333200028598407) (lf 3522869) (lf 7231970444888118886438) (lf 7305658333200028598407)) (node (lf 129205167038635) (lf 102264245534736) (lf 129205167038635) (lf 129205167038635)) (node (lf 140200686117051) (lf 9297969747952281223198) (lf 140200686117051) (lf 140200686117051)) (node (lf 1990851) (lf 138552693194836) (lf 1990851) (lf 1990851))) (node (node (lf 96216999387275) (lf 3309933) (lf 8560145037491505184828) (lf 96216999387275)) (node (lf 105015240155307) (lf 927836086473162776) (lf 105015240155307) (lf 105015240155307)) (node (lf 57729259987013) (lf 138549740404776) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792233005) (lf 6494001586253917896712) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954862087049461892) (lf 107214597963804) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64325524299827) (lf 983064) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405532684431) (lf 139649654702126) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114783927) (lf 7231916387398939181068) (lf 17114783927) (lf 17114783927))) (node (node (lf 88255274414894044227608610) (lf 954842291477086224) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9224227824150620029082) (lf 1144014369366392860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973286937) (lf 105565599039546) (lf 5973286937) (lf 5973286937)) (node (lf 1153061708850118846) (lf 7010609506107596963860) (lf 1153061708850118846) (lf 1153061708850118846))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 6494001601647080685604) (lf 1335429)) (node (lf 100617059377319) (lf 7084261372214724771856) (lf 100617059377319) (lf 100617059377319)) (node (lf 68723570810909) (lf 1144024264971190300) (lf 68723570810909) (lf 68723570810909)) (node (lf 1728667) (lf 7527172407557188288576) (lf 1728667) (lf 1728667))) (node (node (lf 900812293645844612) (lf 3195205) (lf 8560090984400371990570) (lf 900812293645844612)) (node (lf 59926672416805) (lf 1134986279257047056) (lf 59926672416805) (lf 59926672416805)) (node (lf 1581121) (lf 9371810767442782191646) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 950352990869733412) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175854089) (lf 3391869) (lf 9445831948510564352062) (lf 26939175854089)) (node (lf 35737416622125) (lf 927840484519739416) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560226109437932765320) (lf 9371783753541599313964) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13503584176538450182190) (lf 9445588724443871952904) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10671579275) (lf 1135014320159031342) (lf 10671579275) (lf 10671579275)) (node (lf 103915996881045) (lf 819747494782369820) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 7600959377255090946100) (lf 1728595) (lf 1728595)) (node (lf 17114816699) (lf 8707908114877520871436) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1409392645) (lf 3473689) (lf 8707655926492527198244) (lf 1409392645)) (node (lf 57727649128485) (lf 6715389541134645952528) (lf 57727649128485) (lf 57727649128485)) (node (lf 1135012671898730676) (lf 17046683676) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16980353237) (lf 1135012667536113728) (lf 16980353237) (lf 16980353237))) (node (node (lf 24740957921293) (lf 3457359) (lf 9003074050948594499626) (lf 24740957921293)) (node (lf 130304007577765) (lf 138546786828312) (lf 130304007577765) (lf 130304007577765)) (node (lf 565315) (lf 139648580960286) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 950367286131720252) (lf 15503777959) (lf 15503777959))) (node (node (lf 97316510998665) (lf 918841536031588368) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318390276241) (lf 954865381221548056) (lf 97318390276241) (lf 97318390276241)) (node (lf 100344237589254090412032012) (lf 11543707692) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443662515) (lf 6567707499954620760076) (lf 16443662515) (lf 16443662515))) (node (node (lf 87421510402190) (lf 1144021520621748288) (lf 87421510402190) (lf 87421510402190)) (node (lf 12819292327) (lf 837765192095219740) (lf 12819292327) (lf 12819292327)) (node (lf 8117540287063797563540) (lf 1144013269855305780) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141304224768237) (lf 6936768483318561112078) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1006706695) (lf 3162407) (lf 7010528451209908797478) (lf 1006706695)) (node (lf 128104447385737) (lf 810727105817378832) (lf 128104447385737) (lf 128104447385737)) (node (lf 69823216705591) (lf 6862963501421172195358) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892581) (lf 138552156323916) (lf 1892581) (lf 1892581))) (node (node (lf 918828891648401546) (lf 3391835) (lf 9003056039848619868208) (lf 918828891648401546)) (node (lf 26941189316623) (lf 819747494782369816) (lf 26941189316623) (lf 26941189316623)) (node (lf 7822338331541218279556) (lf 7379535391378320605224) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040960235) (lf 6493920521460625080328) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004497941) (lf 116559171977240) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816619602099) (lf 1135017065582231576) (lf 102816619602099) (lf 102816619602099)) (node (lf 8707854107422429315212) (lf 105564793733166) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135041812513980596) (lf 6936723446222775697420) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1297071878934036496) (lf 138551552344184) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 34638576115755) (lf 12080021532) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728711) (lf 927841586850152502) (lf 1728711) (lf 1728711)) (node (lf 115457138711704186634616894) (lf 6567806583544469602324) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 40133852209157) (lf 3506487) (lf 9445588740936546369574) (lf 40133852209157)) (node (lf 8633859947400709554314) (lf 105562780467216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 106115691307167) (lf 819742001653530654) (lf 106115691307167) (lf 106115691307167)) (node (lf 1876069) (lf 16912449656) (lf 1876069) (lf 1876069))) (node (node (lf 96217938927759) (lf 3482023) (lf 9445588753031174275132) (lf 96217938927759)) (node (lf 97318524477583) (lf 1135001672419213336) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535120437257) (lf 6862999537914772619308) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639725) (lf 8781397851398063046664) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2080579607) (lf 116561319460892) (lf 2080579607) (lf 2080579607)) (node (lf 64325524299813) (lf 139646433427480) (lf 64325524299813) (lf 64325524299813)) (node (lf 1071971074416623758) (lf 819754096281436212) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 113643749955258445950943320) (lf 9445525676248111906828) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 99517413531813) (lf 1143993478645219344) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548349) (lf 954865381221548060) (lf 1548349) (lf 1548349)) (node (lf 1777865) (lf 109963645616186) (lf 1777865) (lf 1777865)) (node (lf 70927023841345) (lf 8707709960891962720276) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 8781397866791225835556) (lf 1335431)) (node (lf 8486322024707362447522) (lf 9371657637358869921808) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 106115557187765) (lf 1135019264605519900) (lf 106115557187765) (lf 106115557187765)) (node (lf 1126020867216195738) (lf 7600977398250670227520) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 1006739467) (lf 3375433) (lf 7231970447087142141994) (lf 1006739467)) (node (lf 33538124849165) (lf 92361661317144) (lf 33538124849165) (lf 33538124849165)) (node (lf 4362575921) (lf 9371846796239801221150) (lf 4362575921) (lf 4362575921)) (node (lf 9003074085041038983332) (lf 950356289807319082) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361882121) (lf 3539325) (lf 9445831971600308535400) (lf 44531361882121)) (node (lf 26941055115281) (lf 1144013269854748696) (lf 26941055115281) (lf 26941055115281)) (node (lf 1663051) (lf 109962706092076) (lf 1663051) (lf 1663051)) (node (lf 140203773452463) (lf 9003074032256896827400) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 837756402512576650) (lf 107214464286772) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9002857884217955877012) (lf 92367030124572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1745107) (lf 112162266251316) (lf 1745107) (lf 1745107)) (node (lf 2072701) (lf 9003074034455920082956) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630814725) (lf 3391773) (lf 8707709969688055742500) (lf 4630814725)) (node (lf 11342766245) (lf 774698308798349328) (lf 11342766245) (lf 11342766245)) (node (lf 1564735) (lf 6420223629252828135454) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 927851482454802504) (lf 778271) (lf 778271))) (node (node (lf 42334217805837) (lf 3391829) (lf 7231970450385677025328) (lf 42334217805837)) (node (lf 130303739076749) (lf 783713199668314136) (lf 130303739076749) (lf 130303739076749)) (node (lf 1613893) (lf 94569274638376) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 1153052355081388115) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 792713258540826760) (lf 13087408144) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 797232803100295312) (lf 1144016568389681176) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912724082829) (lf 1144008871808794668) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528306159669) (lf 8559955859918876213260) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 855771350710796430) (lf 112163273244748) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953510069) (lf 927837185984806940) (lf 12953510069) (lf 12953510069)) (node (lf 778329) (lf 837769594302578742) (lf 778329) (lf 778329)) (node (lf 141304224653501) (lf 8707709957593427836942) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 10134560903) (lf 3195179) (lf 6936768496512700645414) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 7084369458605781860368) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 34638307647519) (lf 774706005379743774) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876131) (lf 9372081008709192351820) (lf 1876131) (lf 1876131))) (node (node (lf 25840603766799) (lf 3318163) (lf 7010609522600271380530) (lf 25840603766799)) (node (lf 34637770743847) (lf 92367030124568) (lf 34637770743847) (lf 34637770743847)) (node (lf 1630279) (lf 105564391079976) (lf 1630279) (lf 1630279)) (node (lf 16846282987) (lf 9445399573259522048008) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801187861) (lf 138551552344088) (lf 46732801187861) (lf 46732801187861)) (node (lf 6863008549520194945170) (lf 1135019264605519896) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100948774286038799349235726) (lf 9298077843139431333934) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135041811574325428) (lf 7010528436916257636364) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 417827) (lf 756683904919994384) (lf 417827) (lf 417827)) (node (lf 94905178115550791936065562) (lf 837769590141796380) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1630359) (lf 138550679928886) (lf 1630359) (lf 1630359)) (node (lf 141304358985967) (lf 9002776801278559600660) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 40134926082057) (lf 3440955) (lf 9003074048749571244070) (lf 40134926082057)) (node (lf 26941055131685) (lf 7822320286348798918672) (lf 26941055131685) (lf 26941055131685)) (node (lf 105015911309471) (lf 7527109338470707314718) (lf 105015911309471) (lf 105015911309471)) (node (lf 7047258149) (lf 116009886015530) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911367) (lf 3309941) (lf 8781587031169715273788) (lf 96217938911367)) (node (lf 131403519221903) (lf 837765192095219736) (lf 131403519221903) (lf 131403519221903)) (node (lf 99135164195684672269221896) (lf 9371756731943835041836) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 130307497500845) (lf 9002776794681489833992) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671546515) (lf 1597468) (lf 10671546515) (lf 10671546515)) (node (lf 12685058227) (lf 783713199668314140) (lf 12685058227) (lf 12685058227)) (node (lf 44535523155985) (lf 7527109350565335220276) (lf 44535523155985) (lf 44535523155985)) (node (lf 13872528070710259417176) (lf 8560136003903971360780) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 99517413499013) (lf 783705503086903312) (lf 99517413499013) (lf 99517413499013)) (node (lf 33539064504365) (lf 1144016568389681180) (lf 33539064504365) (lf 33539064504365)) (node (lf 761883) (lf 9371864826031473524794) (lf 761883) (lf 761883)) (node (lf 1729453183866994752) (lf 9002866873271107174420) (lf 1729453183866994752) (lf 1729453183866994752))))) (node (node (node (node (lf 1597579) (lf 3162383) (lf 7010528450110397169700) (lf 1597579)) (node (lf 1384489) (lf 7084306408210998558736) (lf 1384489) (lf 1384489)) (node (lf 139100906021045) (lf 1135020364117164060) (lf 139100906021045) (lf 139100906021045)) (node (lf 6241820701) (lf 113262583201856) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476770955) (lf 3375437) (lf 9002857878166480322602) (lf 11476770955)) (node (lf 97318390292645) (lf 100059182235672) (lf 97318390292645) (lf 97318390292645)) (node (lf 141300197744829) (lf 9298077834343338311710) (lf 141300197744829) (lf 141300197744829)) (node (lf 7047274567) (lf 950367284923760682) (lf 7047274567) (lf 7047274567))) (node (node (lf 44533509398537) (lf 3441023) (lf 44533509398537) (lf 44533509398537)) (node (lf 11215908654132681342992) (lf 12214255640) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893214411) (lf 112161729380396) (lf 13893214411) (lf 13893214411)) (node (lf 1076488969238724782) (lf 6493893502061884063756) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 4093878285) (lf 864793393975787578) (lf 4093878285) (lf 4093878285)) (node (lf 11437512784544503578662) (lf 837764092583575580) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1744981) (lf 116560312827956) (lf 1744981) (lf 1744981)) (node (lf 68727329366077) (lf 6272631653468280750094) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13221568645) (lf 3473695) (lf 8560226089090658467876) (lf 13221568645)) (node (lf 11342766217) (lf 7379481334988652527632) (lf 11342766217) (lf 11342766217)) (node (lf 69823350956091) (lf 7379454321087469649950) (lf 69823350956091) (lf 69823350956091)) (node (lf 14765719760) (lf 138551887888456) (lf 14765719760) (lf 14765719760))) (node (node (lf 95117487743115) (lf 3539285) (lf 9002857881465015205936) (lf 95117487743115)) (node (lf 8707709976289488486540) (lf 864777994168942616) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 97926681115941660810297348) (lf 95668786282536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608430249) (lf 6936606350433440595976) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3422724115) (lf 1144003925214478352) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 954868679756480536) (lf 1466419) (lf 1466419)) (node (lf 130306960662733) (lf 98967723868206) (lf 130306960662733) (lf 130306960662733)) (node (lf 66528305913909) (lf 6272631652368769122316) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 2080579601) (lf 14228414548) (lf 2080579601) (lf 2080579601)) (node (lf 12886393012) (lf 1135002771930857500) (lf 12886393012) (lf 12886393012)) (node (lf 974919) (lf 105565330604086) (lf 974919) (lf 974919)) (node (lf 9445872513900345131196) (lf 6272631656766815633428) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208351879) (lf 3162419) (lf 9445525690541763067942) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 9371765723749927010320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 96111964126363120197550110) (lf 7084360459103108497438) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892515) (lf 139651802185806) (lf 1892515) (lf 1892515))) (node (node (lf 25840603750407) (lf 3309923) (lf 9445579740334361378866) (lf 25840603750407)) (node (lf 61026049810447) (lf 810742494416699416) (lf 61026049810447) (lf 61026049810447)) (node (lf 13490512007) (lf 7822338313941447966760) (lf 13490512007) (lf 13490512007)) (node (lf 15772246187) (lf 6936714436824497684488) (lf 15772246187) (lf 15772246187))) (node (node (lf 117110136283269) (lf 107212987154460) (lf 117110136283269) (lf 117110136283269)) (node (lf 8929061901273685835922) (lf 14227767320) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405666967755) (lf 954858786567913518) (lf 131405666967755) (lf 131405666967755)) (node (lf 8523800631) (lf 9002776796880513089548) (lf 8523800631) (lf 8523800631))) (node (node (lf 1466531) (lf 819734300642705424) (lf 1466531) (lf 1466531)) (node (lf 105015911211163) (lf 954863182198259740) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 7379562422871689527354) (lf 5973385289) (lf 5973385289)) (node (lf 141304358887615) (lf 8707655917696434176020) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 79791760605869320014209028) (lf 3211583) (lf 7010555475006696325162) (lf 79791760605869320014209028)) (node (lf 33538124898341) (lf 9298077826646756917264) (lf 33538124898341) (lf 33538124898341)) (node (lf 140200551866527) (lf 9297996769550045495326) (lf 140200551866527) (lf 140200551866527)) (node (lf 7852564517) (lf 950352989259120652) (lf 7852564517) (lf 7852564517))) (node (node (lf 7600842263877932630150) (lf 3424633) (lf 9445777904215524180028) (lf 7600842263877932630150)) (node (lf 131404458746023) (lf 95665565057048) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107132035271) (lf 7822239236948668891180) (lf 128107132035271) (lf 128107132035271)) (node (lf 1067481769849749676) (lf 6936777487219280986120) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1677910037) (lf 13087522846) (lf 1677910037) (lf 1677910037)) (node (lf 134702322573477) (lf 900806791724777500) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027448525) (lf 7379562419573154644020) (lf 14027448525) (lf 14027448525)) (node (lf 8389615675) (lf 9445579719443640451084) (lf 8389615675) (lf 8389615675))) (node (node (lf 8412526040113757855906) (lf 864770297587531792) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 68723570860077) (lf 12885426204) (lf 68723570860077) (lf 68723570860077)) (node (lf 1007643) (lf 954865383637680186) (lf 1007643) (lf 1007643)) (node (lf 17249050817) (lf 9445615752638705991700) (lf 17249050817) (lf 17249050817)))))))
set_option maxRecDepth 524288 in
private def p29643 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x71c5755197a32e1262928c4810369493e2f286b70eed226e480889a907b222c41e524d8f7a0e1c21549198eee23ec48d863512321f3a8cdc7810c6a113c3af87ce90eb466c43a48b18f02113c458524b8eba1dda924c485231d491e45488968b4b16442d248219136240441052458d6e345a921c4d909f1201600388d7100949068a4882e9ddf03cc89748bd91b222f2772cf131dca089477748a9923622a291fc03b011148f60e48a34a36f07748db523b88b248c291cc5910bc2055c39f861f0b4d130e2cb84c2a46f1acc3b852358d6e179403a84d90af213e2382c7670e0a16c2919c45904120c4c82c523184120e92912c773110b48944874723a3562212382c78f08f2064491583e90e461c12917c5e90c4a16440a8873b0b4e48b69078772a42f16440a89216a45705ec914c191036d489e28f8616a32311843fe9190a44b244447e483b9076236448a52238efe1cf4910c3fb0f49487e3b3921d8ff647c290dc6070c120f9a90cc591242f1cec2d3521588f24642909c5630201484630491bca41f1af447e520d8e7e1dca905c3a124130f4c903c86b240b244443a52038b2212e42d152018efa46ba434c91b10d147fe38991f6a3fb1dcc47bc8f710d147ee8da88faa3f31364460c91b118217128fbc7610eca19b28fac5ef0c7922264458888a3e72484457c8ef115d47c63c187e2a3df1cf43b9511f8eba447a8f6c6250b221cec3d2819d0b4d47ae3f191e98bb206c28f3c7ff23c122c61a088b0a3cb11fc89051e38ff247863158640a3a3106c8e851df8d1207fa8eec5d923b71194890517f8b2e45fa8ecc6290b1218fa8ebc6150f8147561d0886d920221b2416c9011059474e31591d18f121f028cbd1971231473e23991cd8fc618540d851cb808205848e4c01b01a11b1e34186c6a17b0b7c85e45b18f1e11fc3f445ad8b2e16c2261c4c30b59471e2cb85ac812705141ab40918122002404951c58c561f028e1c7130e2e19b28e0c77f07ea1e928dfc46b237b05ec0d851bb831e03940d74871911621c28dcd19b116d46de36a826ea36b246c48c5195881246528d9c6350ebe11143e751b1832244841f3817702f60d6a8d7c6350ebe116c3e751ad89ba144a8d5c911121d46a648991a10b4d22e645c87a51202244a8d3c34106e513ee27d91a5916e468e4888898a343240445c519f88ee05ec890519d921e466e488891ca33322dc488882a908323644204837922220da8cbc91b110546563f791938efa1e92357c18f036107a601b81e88d5b1abc35685daa3231e3c8c7c7670fc501960ed86af00c9098e131866c90632364418518d813e03228c5c2610869462641988448e1f1f2c38751878daa027c1548270a2bf457c42351858f761a2c3815151814e185a069c09f22a1033e067800b01a50e060ef8380a3071a443a7423d85de1a9c11e9160a30306ec5514381828a0e048a9517f8c4e16c28bdc0a322f545f60ef837d0e5e0d6a448c8d7112145ee174826ea2f31a0c3545177a2b621128bac6590d8945ce020816085e71284179833aa2e3128419d44df89be009225fc4af0b4212fa1b7c1d10cfe0dbc0f3410b812e042c05c516f8d061b12032c065043545b636786fc832706540c9802491ef246c47d485985f2017c13786590439213e0c983e68637213c48488590635217e24783be8a87010c0ec854289ab12c42a284d4898312bc33e85a10981150e1c182048a73150c29c86169067242442f4811902220ca403c74302b6201c47b47c79b22331c35b8da68f7f1efc30387c6a2d71a9c362516980c2176a8b3c4b109a9459603285da91eb23b447a516383b2010c15981fca2c3017c10c515f9216216a8aec215042e004c32c827291d31a4c0ec838b03fd202e40588e8a2b72424427515983b2012c34a82028d531a943624567896601842b386a909c5215e37d86d18da21b4c30b45519216215a172c23503b20b948ac82010c9e19442a851598012002c10c865904dd0d2609f8348a2af12c4025869509a1209e258804b0d2a134a403c807104d455636a86fe8aa30864009826e8a971544302854a9037235c40d51538e5e0d728a8c2e704d5453e0ec804b0d2a08028a6c0430191237636f80a904e1200e40188dd0c991c1605186db04dd1c0631385eb0c7d040e38086510e09040608080130205452e5278a870e822a3a482c36f06e23b4244ec0510d42082a407c0a30daa09ca406c8ff1202221a365c6cb192117064818905101a203c44e883109f217040c1514991de22728a3c5ef0b1618fa365cc450d6e32aa364c6cb0c9e1b228a2c31515f9450e2cb85eb0bb5450611482211dc144fe2bf851f0ad544f604f82a101910bee17d913b8db61c7a89cc6dd04dd14560c780248a1f14542e4850e8daf1b6436b86168d7b244445b46bb8d7a191c35d51379172240441c51358a3214ba899c78904c210841f451318b0213742b7512f89ba16042b5512d8f1e1f92895c5850c5218f2894c7890f891c8e3b3878f0fd20bf41f447218e46196439048b183120fe41e943db87b6029c13843e589de12f42be888f121622c21f1c3e50c2a0f8a893c177031a06da892c6850d85448e37786f50cd944860c881b0a23f0d041d045f182e6054c0c145b78bd21dca050c5910b6e17c42d3409d813a028430b511d828a0d6a88dc1d103d1) (ReplayFast.packedGroup 6 0x4c8e8da919aa643376c73a931b1c114c7e9129222a63b374c736931ba336113c0b9834123ab1d7c8ea53198eba466c227834123ab475448f531796c21fb45b25315966e1fb459953138682113c3af93119162481c1d0530f8aa2216a986c1c5149d4c2e3ae922ea5ff4bfc285416b8efa115448d919d0f9d05960b5800d02c94c2639d8772a50f177c94353078146009242cc0a310b146a63be91a8907f20fc2ad53058f02114c3e75303919216da980c09f04dd4bfe01f9166a5fb12d430b52fb89ce1dd297cc5d9036d1b0602182048d7f1d6c3b944db8d7e1b04336400789b6001a97bc6cf0cd948863bf9220a5eb1e3c1f352f386021c7a134c26907d14bc6004821a8e2b224c42647118e2a1c4433652ef8d1a1342976c75d0ee94bae0ab9266a5d3138c2ed52e782ae3fca942c61b226a4a142d152e58ea24b8e3a0815725c3103c7f852df8ebe230c48f52dd896e153a892c685224a4b6e32d874ea5b31a4426652d787a621e643c89168e5b1cb43a752d581360322969c78f0fd14b4626e8568a59f0bf489d52cd8a322202267c045099d4b2e34884d2a593136447f40f7836e03d607a80f700494b1e35b924aa58b1e2420f87c4a5871b843de523b8ebe48ea960c69522cd4afe36786fea4db1fe493652bd890a06c227dc4b90c3613ec2d252bba45a169a95cc04509a14ade31a81730ebe225449187cca5334a6449052b58aaa47cc3e652b38c3a054c3a085a6a56318442a752af8ece12143f452ad80aa022a955c47f254d4aa600a8160a54f1e3c3f1483f915e20fa952c5c30ee54a8e01f80390a954a8602080c889f317148a484f891cb17ac472529f923a46ac48d529d8bd247b294dc79322f54a664578558a52f1df43ad87cca35f46bc8fd85b6a52b006c0b05293902224928d2d1a50b454a46009808a8acb1b5c2b28524a51f13642ab528d807e133a945c68b0df94a268f98554a50f12e42d2852d250b229445d528390d2447a933c61b0972499c2d252818bd6478a93fc1770049497e3ad923b8efa1f3a8cac1af03221222055c0ab0049460634884d0a2bf483c2d1451f8a3e15a23abc38d0ea31d5c32987508643446c8af8320829305dc0a4515d8dae1c7a402c805119d45063c087ce924f46241a549098ff2242248dc6250efe10043d249118db609c2485c04b0d2a0812484c76723e124063c187e091ff14642aa48f9a38e16b40af84d091e3012426848ef8a6a185a476c687099923ae01d803f0b5d2396313863c91bf14b42aa84af9152227a1f2c4af07c917062f385c091b71d7c91d470f8d361c3a46cc1bf230117c62f185f083d31a040f448d78c4a465244ec1dd22b921660ee885881a70a84069488b844e45021a4c1d706910d36115889c8697075c1a5425f83ae0d32105c1d3041507560ea825e84bb075412e44bd895e12f22d4c5910b51079e0e881e683db07440f645578c66155a2d3c5910b4d168e2c885a28f9f18d43e741ab8c6e06aa3e6c6350f991f4e31a87d28abb18cc2ae455b8c66156a2aac6330aa91566319855883d707440f541e583a2079243cc88b10f1219e445886691972364465489591b22252411c8f91045223e485888e908f242c42348a591de2292461c9011185232648088fe90c7240443148c79222231a450c9111141218648888608e53246c394488192362322439c91b10e5136e44084da91ab220449348d391022392449c881112522ce46b88b29087235c421481391ae204a412c8ed10491936484864c91a32424475481f9212207a394c8f10e51193646d864c919f237c326460191aa1802466c8d10c01232e46986009193233430048c7919e18022e2c8c70b89231646585c4918723142e2489591921712404c8c30b89136e44a84da800f202400343ab8d4208360e9820c828f0df4397814707560d6a261c5ed0c5a130a3e8c6350fa116de3ae85b68127077c04944c1806a13028bdc1dd22f545860ed9160901f0774407515383be454a17dc6ab05f544e60ee9138840b0764102420383b2080a266c4b10999134e25884d287b707741ed41498b3a05220ffc1d903fd08060ec820083fb07640fe421b83b6086a10ec1db043909ae0ee826a8433076c10c421783b6085a10ac1db042916d62cb85b48b5f165c2d745b38b2e16ca292c4b50a49133e25884ce89a312c426844e38966138a139c1dd04e509b60ee826c84e30774138426f83ba09ba1aec1df06b90d7e0ef835e86b7077c1ad435783be0d5a1acc1df06b144760ef911ca45717bc92f447788ee48aa90fc46d243d461e0ee9186847b076c11e48dd83ba2372172c29f05c944ae2f7912aa4fb17bc320527b8a3214b293cc0ef24ef064423d81b2a4eb47ec3b95273890a4842938c6850e9a196c362526f82e60e92936c783249146a63a091a8a4d7181431f48a7922a236445351a98b22189420791a8a4d322f448a51a389b244d427b91a3114146a63d281572351499e8d284f4916f22dc2e189111056060a932c5e90e76485c931d20f0ee9498607280e90049485e2f48625242d497e31485850c7d49763ae8772a4b722143d252598c5215fc2a351ed8eb61fb43be8625081e1cf491287a48edf23f43b7490f8eb61fb43be85e10e761dcc47e8911116e243c8f65257a4a6344292acaeb02a234a2406c80d0931477e0ec91dea4a7)) (q (ReplayFast.packedGroup 6 0x55c9a153a1963a2d945b1845b081e43b20d3c76b034e2d7a9c6d38d200d069e3b59389034e17bc322858b273306ec4f441a7a71235c491c88b50bc216443b583bb034e4d145b5939923da06ec5b489e90c564e7e2c18642a73318dc5a58b1f16b605d48fc41a7a71235c491c88b502ae17842c8876b273218dc9a083bd0f1e119c3f185cb0eb2479c32287511fee2d2c0dd81a713d223042c184d916b54e760ab8f9d03523fda9cdc5e10bca2d229ccc73326524e5e31591d0a72b18ac3a89000a7131dac5554d9d8ffa473a3b5c76b1b3a308a746c783271136761dd83bd268235c43b58d9d0e7e054c7468c2f239e17a45f08b830eba05cc31b80a1181217bc322858b268f06fc5014e8d8bd21d6c74686190c564aec975c7ed18593a363ad86350bd249f45f08c0902e602826cec7eb0ffa1ffc3a88c230e7e054c7468d9d1b6b1d743ad8be69b3b17a495d932d0c362f9460b817324560284606476b9ae21dac6ce87fd0ffe39a494e8e669b3b36d43b58d710776473c6e88e6902e64a7473391e70b9a476c6ce8dfca3d311bc07781b4a39f47a43208e8b8b9617348e7480f8586203c15c4db58ed632860dc8ca48ed735c40a785e926820ef41dd873f247222fc35e881111fa36d43b581b91be61d740b985f125da07146508e8aa40f18ac93e4e8b942235d46484ca18bd213cc0508a110c663a2c2c18ca09be706e46364db5a4721af447e861f0e7e053c3f584a90ffa1ffc2db875125c24d1a3b5cd7124721af447e861f0e7e053c2f49341077a0eec6f9876b257640342db87590eb61d446ec847324391dae39f814f0bd2481c32186410b9617348e791db0ed636d40b981c5014218d43198a8d0b06397a6dad239116a187c2c881c514b237646da85890b0618d40c487811b8e4b346e6476b8ae617a42df875d0eb61dac0e28a5f25d616246e352078e7e053c2f486090c5647a43a88e8d240e02849c9c75d0eb63762903c14f02da05cc9034df39ae21cfc0a79341077a0eec9ca93931be605b40b986090c561d4490353958eb61d746f991e91bb14e4e6b89239117e20442f4814f030601a40e288b50c3e1cfc2c89341077a0eec93192bb1be618ac9c9875109ae3a344604df3a47222fc43388b510e61cfc93e86410b9617348e791db1b864e546f9834107f20dca9cac8b11bdd4e4e359862b23d24e0c9c88e410fda38fa9c8c5ef0b16144a9c1d391151947a6304860708e647a49c153918fda2a2a9c1c4730fc54cae24d87e2a40f476c0d8849b1fe2103c1fc8db891db3ff447690049b3b4cac90388b09b1f18cc8fc4d71a7064d041de8d710ea22f3c58883bd0776363c6b68da91b271d749324d8f82a217842c886b31ada36a43ae81730e76485c74688b5038a02844608a4d1b22135c2c580870bde144a6bac5ef0b1619126b8c3bd1ae22f3a27cc63309b213e26b8cd7123ce17349c183bd07764e446b68b1123ce17342e5862b24fa190c1de9393038a054430f85e10b22364c6d58d9d0b4e16943b693971ae936369ca8a4c9aeb18d46ba8a490312466c3c085890b0624746c68d8f0a32231a6cec1730eba4e6c45a4d9382e61d742b985e10b224e642d288b5117645249cd8d9314a613d42c184d91b394e6e31a88c11b22293426c85831b314e666c89397949a12e49cac5891b2d498e2f092630b4d4e4e8e7938aa723476c9c7d38b16214e360ce90fea71706e463153898f824e1e24d921ca70b16243215383877a367a6b8c3bd1ae2367a9bfc0f9036535c63ff87fd0fd60ef41dd937f17862c146b88d730eb648ba9bfc7ff0ffa1fac1de875d26fe4e044878bcea7030ef46d4537f962e36c49178bd4a23f05d488f537d8a4a185a9bdc341089a0fec86b531d8fd61ff498e483f907e06aa9bcc7411fed447e226911e820b04142c180faa6ef1d7499653758b4e21964328372a6e71b9c3d34ddd8eba1d6c6ee53718b9a190298fc73d263d4dbe227845b18f9421e84390890eda420a9b4d36926e24dbc83e82971ea14dc613b828d05163d529b7c27f05023d8a9b4d369204e3d041429018a6d34da479f829120394db613b828f0516426a9b5c27f050642ea9b4c27b04f23d129b3c14102f94d9632d8752a6c742fc7b68285210d4d8602384eb8d260812050c591014222d445f86bd1182204447e818309d61dd29afc04922cd4d763af8b20a5f718d426c88c510e20e841a08e028eef1f448fd87768143164405085a926ba060c41488111182241c97d535d89d213c446088fb0ee94d6e436891f23354d6630d85a689ff141c27f85daa5274a4c0c15357950a2d7c0df8ca4a6ab1a3c15b8204a6a71d6c3ae8a5ea67b2c4c99e8c64a6a31cfc30d92baa67f4cfc633534f897216929a6d26923254d2e39f8a50a6931cf493ac77d24ea1f3a9a3c5e11ae2377439f875b25754d0e95d93430e7e2c529a2c75b0eba2c929a1c73b257544e61f3913907c54d061de8164a67f06fc528533d837e293a99dc40d0e7a178430e85a7117e4684433891306ea0a3c3d45339a342244c3d4533782de31ba154c2a9236d4cd6231826107d14cce19682c2a66312a4320532f90e22492990cdad26422db2996c5e10e76187495d4865917a2192995c44f223d469e1fd91a6a6531cfc39e8b62a1b33f942d090d8a64f16dc992d1fb23354c766ff931d16c1) (ReplayFast.packedGroup 6 0x27c161500f8eb647ea773c68d0d221efa76ccee7045e08a41198ed89dcf403c11882251dcd403e8078edca1171a4c1c58752a06340c484c903504ee42e2818d03104f20a2c8105031a05a09fc8414f699ed240d47bb828d21713da68188f6905163d22818c297052240b280dc6310de61f0a7b8ccb7248a34ba7a9c03b011d3d0e7a18f7121160a5c7a94f7184fe0a047b84f43a03640c41428f42a7bb06a436553c1a7ba4f047aa82831e894f0614493c0a7bb3de481b828121354f6e9ed8285052e408a9edcf5d04fe3d2a9ecc68f0f7d4f5e0dc8b32a7ab31ec0dc8b30a7a70494099856aa7a3002c00d8162a79f002400a8162a79b007c00880d09a0f28c45cf80b11a0d4f2e9e593cd214e0a147c153cd850e0a747ab53cba1d242541448f72a793005c00c91f6a78f1a3c10053c5844a08a48144c45988a06e456a53c38afe18f25f6c69303fd29965f680b7015e29929dcc73f27712fb64fe80b317d94f0614d901ca77f010c0fe53bd834e0f029ddc9910781487690e85cb23cd4ee691c8157276f22fc4338374a76b0bac9d943db91ba1b6c1ed8616a7671b6c136500f8456403a9d8c24703f939b66328e6d18dd0f460c5911f089a0f4204ec09d264203229d7c73f24c54eb634781fe87a321ac90283d0a757188c05b81a2a753189c2f58640a6bb1f249a2935ca74f2ccc39e8b34a53706441f383e3253606ca8a0c75b22814e9602293a38136032a9d0c0470b694e16023804b0b5d4e0632e86630e3d4c5e32b800f0cd205843a785ac9b33194438f4d97843a1d9435587e883af074c0eb83a293230ef45e783bd077635b40d385eb0c4e19043fe84a30e0215cc1de93811622369c6d58993132206e40e2875d0efa318c5269317228e47642c18d3f1b22365c99d8d98a703069c2f591e7270144762f5862726de1cbc88e9384a72b1a2c3a753898bd6189c9aad1c726aa16b29c2c74f0d2216ba9b7c5ad238e05149aac04902c14d0e303860907d14d0613082baa66f1fb43be91fb8ee647ec3e65317a4c20ccc23780ef23d206cc99b9316a677116494453378b9a1824990c041008a16ba944c70d09b2146494487d2a4c34024930531d9de206047e65261a4c2145680481b5036605e428a5317a01247a40778179036604dc0c7808300494c468fb87e681cf039c0758024a5f7020c0408024a5c3010c9aa527f8efe1e928ffc7e323fe1f9291bc6b911a62132904c4650959226626c926709ea2264450819b226947e6232819107cd13860c881b281db1384076856aa39f19843a95009831a05dc0d84e8d8fd612b2736c34118f91c5638a84bc829306340a44dad83160fec3bf894e9b4311340ba911f031621bc42081aa9b3711940d94d6f82ee476a6afc773110a1eaa69ac6310df21f0a432c73f2472055c1fc834110c922c6458887523352b0601c80ca8ab314642ac4a8782ae3fc24e6c26107c526563c483e68be305cc99b41a7a6820ef41dd81a716ce17c43f584a309521ff43ff8c2b132a36846e9931d1cda39ac0a7840f1fce06e40e28459194e2a1c7468d5e932b1d440a889951ade2b049708dda932b1d444e689950e8239ba4e7c73106b526560a88daf1b5a265c4ca930c932f06e46324995932e3f9c4ca819f1e65265e22784591af63a346a04995932a265c208840119ea366c6bd49cd82a23fc40cf81b9038a3cec6d3840f0816273c4e68cb1151e4c8469a8d9b817e476c06088ed82f249fa2f8c1a71856069c5b385f1038a2a223b5c1c514b517c61dd83bd2682069c5b391cf0bc605443b5861f0b4e22fc40881b910ce22d42c885f11baa06e46558d9d1aea05cc3198e711c7a1d7c8fc45f19aea353490486430c8a4024302862b0b9217343a88d9b0ad603c46328c6f193a17c464984b909e623b26cdcd9b1b9e328c73091db234e37ea904c5831cb5473e0d38e64a0134e54321476b834e1dac7324e8d832235c607781b28ed70ef40d3876b1b4d3536314938495df06e4658476b8e820eec1de81a716ce1dac7374ac19bb61d046b7476b9baa1ccc6d3862b23ce172c7468e7123ce173431591d115821dac21b844f08b206d46a680ef038a29a23b5c75f02e649f432185e30b221dac6f881c514d2160c97d8dfa8ed71d7c3b54ac18ebe05cc9b781b918fa1dae1a09310834f35c41dd876b2712069c5af81570e7e48e445f886716620fe41b98341163d253e1a0844d2412447a0d3d3890ed635c49a083bd0776069c5778b1d1582253c4a8875d23b611940c885cd0bae05e40bb81b323ce1d449948b63081e40248e7819b1efa026c0128039008a3674207862516ca4c5c8f691932736244c28888c9246d473e8ed85cd23ce2d8c99484a90832473c3208ae9262e18a45a986e702064462804cff10952473c98b900c95df069c9c4876b1ae20eec39f861f02ae4d0c57791cf15852bbe1dd876b1ae21cfc9c4861f02ae4d0c0d38aef23ce17348ed8ac295df055c30f85e10e7e0eec9a292bb247222fc41e886726820ef43a893a107de129c24d841906ea3f8457787ed15e24cec14685ff03452bbe7fb8ac716e22c8c57781910f96116413b81b320122c0417e8fd6a7433fc4207840b158e2bbc232832d09594d0e2f087eb0ffa4d1495d41a7a7121dac6b883bd0776069c3f584a309521ff43ff93450ea24ca49d085e10c3e))) (q (q (ReplayFast.packedGroup 6 0x1d1c3a291c290f31dfc3108878a95722bc45d46698cae19a43a754a98086518a96dc64f25b5488696b9220a94f1954333874ea94b511439f8e66a8ff193ca3f54418cba199c3b49440a84b199c33184b52849528e32a865d0d85508632e84b30cc612d4a1054898f02522295dc5e125755286151810295a7015407d49e795a601d44f352c180964b02a4fc4b9165d233646188cc9dcf3b9c26651758ca245d2a4ec3892937011c10154998a121b22a33c04728cd05160a2835ca92f455c80b54958e561d3c3278768a927085410b80630d5946062f5917f23025032a48c5e902de060aa47c0a904e5523636a8270a91707640ee82b8a91346d43e754878ff65172a26c7fd08ce513432052198bc24862a42c2a3268545be341947f22dd520e3478202a9031b5437d547f8cb21beaa3ec5830a4951ee32886610e9d51b6a369394869b0d3422a845b14a951e602a8088a8ef1ff48c7c46d231d33363ae875b199951d632886610e9951ce2f085e916bd51c63869336a8bf51b4a2f546f8e5e5122a36c6530cc21beaa35cf1b03024032a34c6d504d9519e3478204a8cb09941f454638d26080aa30c6e105854d263ad9348a6074c0c489545f8d161d32a2ec7830f85516e1308304a2bf1adc30d84b922bd5166233912ca8af1c1c99b5455a6522c5243cd45307fe096c43c54538efe514a43cc87907a9450622a9140a8a70ffc9b9545188ce4a9aa27c6e7016614c2a26c5cb254d4d7e346935ea89745e444554498d261d3aa23c3e307520c12a22c73b0e7a367a8e7c651239d4fb6238921c8887096c1ea443d888610f46dd51a5a7da469464051f1880a1cf43d251ad8bde16048d650e18dce3812484c4831211436e3fc91f09c4b40bc9b590849b831d743ad8dc09b13362439e873b1b0536266c4873f1c493e8e7db8fa304fe3eb2848d091214e43841e690e8a123436c84d83c92121436e1e783cb21b5510e13886510409510625985990bb550fe60486b7172950b605f80c10049457e2f0915ea76f0bc417687e8a15b433c889827d21594d669db93589edb3db42d08f2ca41b4eb40ff86930f7947f6787910b046240f285fcf391e4e0a3c79650b7a16e42fc2d08fd8a1cb3f9c87285a121d9469621e942c92db178490647798b22186c463407f92da25bc012407da34a13d2000c07d000201fa3b8c7710b721de28afd15f0ef1447e3ae91fd223d50ee8f085cb287550f623d9120a6e306cc0da860926e150ee3c184870fc550e62f785810c7d50de31084b924494d462f4815326a150d60da81b30b9a182431f525182f64942a19d2690b4550c62e4863e86330c641f88498a85f160c31f85c90b9a15ac30981aea69f186c9a7542d887210fc6394d0794ca341a99bc75b266d0f461a083d0929f062c4a740a58c0a029227dc5df09f5499e2ef9266a5db17a497654118daa5042109c1db04254f0e0bb81aea6d709dc9b5533588324cd2925c5e924951ca62ca872891b3070c46c522d8fe248b23d5c77d0f554ec631493c2a73700f49d852bd8bd24e6a959c17b257907a62f192b283a307440f440d383ba034aa06c5eb28194d861ca9360a45b1e0421f87cf8eb61f3a912c73b245a168a2b2c617014b02942b244fd8eb648948c9405b80b613f427148df8a32237aa15c191035d50a63ff93a891731d0445c85a6930f26d43738986a84724748d59192a4b312c425a9258a02f17ac31391c69ddb12d433184b30cba160ca11856a8a8f12c425a86290b12151a043c4b10966197432a85ef0b16142c28680870d893b967768ee5045608c480b5427a4d21e8aa12c7950c2d508e079871d0ad1508638e8570a83f091c10054138c2a1f0a821c3b70ea540564e5870d13193bb678990730446410a76cc955037225da445ced92826222c80a822d1dd950760f093c105324f6a1efc3df0c2d506e41e81a2a83311a425651fba3f60aeaa0bc7890f8550563c48616a8273b6477d902d04464172a08c2a30dfd503e23184aca81b189c2d751b3883a09840fc82b88f571fbc8d947a38f4617d43d5464981461b6c32453258bd24c94925540b8bd21d740b9924b11f621a41d142a9813e0aa4231918689ab011434684d4869b29b42268a5e83a7074c1a6540983ba09c43318024a78f010c9e35407813e09aaa02c68900860802a01c6a7042d097e393825ea7f300f4100424384864fe204cc27b0131344e2958d12a8031aac10d53ff889e2ac2109c65d042600929fec6a704354fee1bb83b48217066c08553f98d4e016410d53f78d56085a9fac05f04294fce3868c1aa7e3016410c53ef80b2085261dcc3b1892115c6664c3b88ba116461d5237a2ee48da9f6c449088a10fc63553eb833602e29f4c0510d454de63558218841b0144106530f8d361ae291bc05305c61a8e351820aa2f71bc433649e393c6283c0dc89fe90ab1ae446988548b871aac8b0439f82ae4de21cec39f0b860e72374c6d5054645ea0eac69b0dd1026604c81d48dd319dc91b86e8a5e71b3c355856325e51ba6018911a83ab1b34166831d261e0752324c2fd04dd191e32386490dd1205603d8893102935c62378d70a74700e409193a2a7cf1b3c37d405780ae3d4a92fc7ed24bd14162828687007e134a9f2c05f1b2d4f8e0bd846b03694f863ae86b70ee94f7e7b19027053642ea8fdc26d04e6) (ReplayFast.packedGroup 6 0x36441f420d805608348bb911aa32b09148ca52998e1a036c94c87cc8b7f23fc2df87ccab431b9c6944ee183c63b82a6ac62929a905a601d8168ab3f1b9c7bc559d8b961902acdc8a70f5121d6229959b10ea4c12221c18907fa110aacdc77f07fe110a899c1912265566692495978c2a4aca899c47b226515962b287e8a7b70ee49ed559584b20af296bc77f25ae1e92910c77f06820fec9105593a20640e414190a087a30fdc1e85591a3ee2402ac7c78908421f0aac6c34f07d9453604f914caaa7189ca98c8eb230154be2299530a7b7554c3b385c3076929de137846304e1288e1f9952e93cf279c511807700e229da4f3c9e7169148de34384d28a03140426644ff89fe1b221d8c5cd0762086a8cac2ab070607fa10dc0650436018c2ed4f4f88c627327a2c221246e07aa245d19509153ca6009800b01193c9e7938f45033606747a782211ec53c9e7948f27033e3f0a794cf29033e3f641108fc89e533cb41108f289e8b066c0ce8f448113004c0058088a7834f049ed829d050e3cfa283c5070d91562e33f8371006607aaac4c67703d547d62c591f4a6ff11bc9bf558788e64872a17c583285d056609f8158ab0b007c00880ccab07005400d80feaafb002cabe5581a83622faabfc143032d2a1e3a08a86aafb028caa3557b814609caa74d483057e07f2787cf0f094e43ba6b9c75b0eba35ca885c20920dd431e48d903d92262324984420383b253a41014f0fa18e41bc11482270442442c787903d2af300f4abbc689040555d6051826aaae716742cb8168998f331c35b8d90aae314ec15f556f8e5e0d62ab6c0c30279526e1ca949aaad719c435084f30d71223e33a81d3097a223c428553f80aa022c00580fea7bf4f7ca9f52f98aca4be2ab4c73b0ee94f960c8878f0b6219241f44d979b2e4f940bc81b6898f17b426346dd8dba09c2ab3c7fd275155961c59462aac7014c167820aa7bf558c9ef828b051a3de29efd5631ed60a5c9ef556385320a6c1478f62aa7f558ca9f8f41053a4f7aa9fc2932a7d558e8178f4b052240daab0c5a106e23652aafc6ad25d155763c1862b0ff21f02aadc75f0749556636e826caaaf050c0b047558b2e166c3aa55558eba48c29ddd3bb077d554e3b387e8a85f03c4a1786050c1215ac2eb81aeaaa31f448f9855c8d9b1164104906c85bb1e3c3f0425d8d9a0b7412e554f805219c4295954d89e212f2a1dc15708163cc236fc6df04dd005e00b801d01f54ef69de83bea34b1fe4a1d443d887a46929f0c5e527c1029630980a4a69f177c9a753c3831a4f0aa47c6df291d02862f380a0813b165c04e531780424c5a944c57525114cee3af933aa34715d48d151b1aa1e46c21f2c02d07c9552e0388cce9bff1d046ff554988fa4b4aaa3c2bf29060ae2a9fc2951e89288e511807319b116ae2d5953eaa8b4d84a3387c4aa87098419282be99bb12d4258854e944f289c0398cdcaa8316742cd835aaa7f4a2c2a748058e162012a9ec6e70a614bf62cc92fcaa770a1484444cb899616baa9cc0910d92222a470c88f11c154de23e91feaa6b1d9c23687e6aa4b549448e5341864a4d02a99c40b275554c63c08918aa5f0ff4688552d82a2169a88fc0ad223d54ae37c80c5085253ea007c00f00420582a94c5ad0b6a17b48ab5527899616d2a92d20507a9548e0238168aa432bf41878aeaaa3f1fe46a649198eb62462a4fd49f16554b0e39992c2aa3b0c941308302a9e30c94a78551b83be076c1da5519864a04da88fc137027a03542b985568893178439f911e887b112421e55178e9245faa8ad1e30b96436aa89c1f70571544611393e8aa1f077c0ee83e2aa1b181c3f1550b907a4eaa362c6870d8913de26c857509ed54268a49242a9fb53f4a658b40aa0f02b40d15505860e017c10d523182ea115c91855038d1a1a2c8e355018306490492154ff8082058aa7ec1b929962ffaa7dc1ef065e0b0aa7cc6590df950ce37084b7286522e630e88b8a9ef015401254f58e76308aa1bc3f517e147062f29436910b22148e052c78bca4b1aa79c16f02ea2c8aa78c261057153be29e84cea9db1624380512f8c0a44baa75c73b238153a632a8024a9571074a5554e78dce3402a72c47d13994c262f09308a9c72a640f78a96a9c30c2c09d433585e20cd2a6fc05f01f5273620e89cc8b4712e42d192c8a9bb4c8406544c7898e23ac990938500994b262ba92c8a28b45144f452198c3a48623b8c6b70ee1152e062854aa9b31d44a6c54db8c3a4702a6cc42f220d535e71886b719c150c6314857f2862147aa6ac57f0c7d534e2c58700a9a3092c8b144c98992405aa3ec09b0279218e2c4947c86e7218c1b951838b5e460c2d654cf96b64b245a552a58b764a92a66c5670bb5532e0de81c1155552ae13093428b4752ac2d154c98972168aa63c4b91bdd168e2f0861b0b4511e63b3847925a5531634684cc8e471c8c24c54c38eba357aa60c621238118f62f785810c7952fe36f8524a97b226c27a52a591924a92a19d4330f455296327871ea2ff17ac8bf5445a94a51146d454bb83de0f0aa5cc1f9057552de07e830289bf12cc26f52ff8bd64c848c051ad81663e6226ec58109ba17bc97f91aca96b1d9c3f040ed8b0603b245cc153117152ce40093a88d871a0c36154b18a321de2a29c62128a552be39d87a4a95b)) (q (ReplayFast.packedGroup 6 0x347294cd22b1a3e348c28c875b0efa170494c936b146a4a5ca69891d1a521af490b5491974a2bac0dc8c548aa7154c9b58d32a89f05449a753af89ee01a42bc53738ebe11649444d1ba6e6346a9d0c8c1116a5322932c6cf294a4afa275d38509d5468e3f58642a3334594aaf407d8bbe12e42ba84d900f9447e0e48d10a0cb0ba4aba4d1982ea3462830c17311b54156456876d297919d60168674989f2b8c0dc8c4e85b3415c7d782d920f93dc625c91a29bab0824225904f079a4192517c209145d34968249057079a4152690c3af27ed34760e28a349a3737545ce46e98f1211940c8841b07d20f9c8ed84e1095a051c3744d198682062c1fd920a9a07085c9fb8765120133f610b93f5042a19740048514945f112c830482b803e008c0cb92fc8b83170488f8cb70fd64ea45d291990c56478493e86430bba15cc5178d031a562bb468c817302a201dc0c1882b0d7a4d3c690857f1ee254046924a2f8fd64664315927d223e3dc43f593a9145e34a267dcd4d146707145424a2f8fd6466431586430ae6447c2e0927d174a32dc5198ae119f6491467e8d4d038a28ba519c7eb0c56190c2b9927d223e32dc5198d17248a2baa519c7eb0c5649f45758d170fd647843158643223e1d742c885730bba32dc0b9807709f228cc6a6939f1a3928ce65b85731a3615fc0e28a32a48b01dc0a884faa33334bc6ec8ba50fd646646ba8d31146a1fb46998d9d03763152903c1572489466688f8f711a5e1704453875d0fd64ea46948ba515d649946984d2d946e07145764d1b8eba2bac691817300ee13e267bd3ad17da1efa2e0d1990fd6481c5d28dd9076e466490f8d2f223e32dc3f585c115e233dc68d85e9029e1adc03b93a91a5a48e445b92448b8337641db91991a5e447c3f5875b0b81491630f93ae8b8332dc3158aeb0bd24ea4321857326e633cc9228d171a5201dc2e0873f0ee94dce0a79372a6f306ec4ec51999a5e4de46888aeb1a621fb46998d9d18aa4e843f58d7527520edc88f8cb71a5206e45d08077173a054c0f491992921507e8cc8182a74306fc51a53799a621fcc697537382a233c2957d3a9277949d63e183870f79447e3f583d91bb334449298ba49baf1c346804dd582a6053c5d143d9a752069a1acc3d906ee0d626e8c1330a7a033a33dc2f126f112fe11586a109e219ec42a81d2806b00d425f425f827e097a6e6c03d283d371e01f92ee93cb29f405b8a028e531ca405780b713c92d4e29585a116a5201e1c884ea8e6f168401a813f0e4e0dac403472993a602cc55343438eba1cdc1a187289b87206c05d4dbf85de537a680cd01269d35b602593a09a8f4acc30a92ae999703bc928457989b2146488f91348ab713642bc855a98db1464a274be18e761d6c93a4b1f8c4a10449b94a598c621be4ac745a582a21692453cb1f17c229640a581511ba2229c0a795171ad929664538a5917c218ac6a38dbf0ffe47d48f393a90c8635346ea8dc30bba37442b985831b8e187c6e6934f0972146426c88b51176499c4549149114a1adc2ab84f7226a332c06a8069015a0ccc09b444388a6110a453cbe1163e071c6df8dd5114e2f846368b1e914f375c4538dd117c22c7c6ec93931be71fb49174d47963e071c5f04d01916a22a49644c6d9b3a37ca453c8a713371fac9d448ffa3e623fa4ccc0ef24c24c84a7348a78c4e17ac6eb8a59163e2f844cc899b1baa229c6808dc7038e06e49d4870129a636fc63687fd0ae6160c6e183311bb24e4c6e684d90efa146495a870d1a8e35c4077846f23d2063428a8179285a539e47581368acb479423f878f0bb215940d94d018bd6476452c48a78bd6296445391d91b8d229e6eb8be11a0210443128a59163e539c05b81c727521c046df85730b061ff46e68dd90a321df4a9e88a70f4d569e0c88616aa5b187ca9644c782be131aaa6c013019529665f08b1f038a2962a6dc6290afe1522a4dc7ff0c854e963178616907720ec0d148cb8efe164439d88cb122a536a36cc7190fc9149636c8524a54b114c38687810fa54a0e29e93a4a3a7158c3904b8f8d26526a5c5cb9117362e2c22e845916e6467c5c746758cea5532882c1910f1e11fc1f447e98fe21d6c3e84777888e1c343f8875b0eed0b6e88290a105b641aa0dbc48701f21fa430886150ae2175c0db4c5380be0be410a4c518eb618d45ba8ab5285217a462985910c3e05448f88c4b076e31340b992bb0e6618ac3ff91d324fa313c628919b123a247c35e882d118616942748182a3e31cfc95d4787884a1d2431787ff11ca405c3df87c10d1a14ec3c386fea3a7107c8e94dff9bfe3822630cca918c117de0ef81dd07d910163bf873d080a0d043ae92a50bee47c498f890d0b764a0a952c75d07a6482c9528876a9f332a46324c6198c2319a654cca919621d046534ca98e7a1cfc6544ebd821a042475e4c618e763182a22c7670bb54d2ea6b8e4ca2970a2480c4ec78c9e53e2717d4752515388e0898d89a2964d2c5424d879b1238bc71187411b0d350e76381131e3d0e6ea228e6f1b4e1d0473242d7879e0b5c1cd8d428abf1b5c2af8524a6971cec9a5536b8e1a348a81bd03726da4dac83e5037a04e40dc13e901cab4b1cec48d92692431568e2a080ce849309248ef46e98dd212ac3df546588ce48720c9c0250326519241fc4d90af2) (ReplayFast.packedGroup 6 0x359c1e389bb0022198c011865d12aa3d944e48dd50ffe3d5c4e181630e36272c0a8875b0372402c574897f0e1a264c1db8473114e113c7fc4f6592ee0f1c25885990046007c3cb8d571386405c31395670e66272ca12891b0eb6065c48691b5254a466c4c688a7038a332c49b4f578c5620aa7a3c0c50df920aeac3882a93731fb44dc498193621adc4c04f0f93861cec4e44ed7a07a53aa73dc73b0edd375625880110046503480b874902c1359e4d48d6192ee071c4aa495d838e25726acd0a1218209f488145578aea146426c92c91ab2155a6adc73b218d25364a6892c9ab30b8c16a82df2091355e0a895a49aa71fac6a6482b8f0620aa6a5d40d26c2405a4b5ce7b09f125364a681c512d51dbe3d291ab0edd352618080fe9a6f50749e04ba7974e40a480f827b1e8d34b68a484f69a4f05cc96f919a92df071c4b74d238f12346a68fc0731d81346e0c892fc997b467c9de4c55a81a0e3480b424f849e55e2628c46f01fd2e9e5d3828d050241fa5d3cf6504ee3d5a5d0c60928252bee3c4921b0f852b2e20d841902052a6633984f10069290e87a8fff03423e3251bc24b2ac928be81e87a0931717bc8f345318c661464440853088e711cc2378a4115fa07145dd4989948607145de49858bbe507c9a7498397662ed425c8bb8928b02dc05989f69223136425c851909ee491c2ab4897912e2b2c0398cbc912f01c403a8afa90131fb49a447058fda497c39d929e88e711bc6b188090e0a11bc23985e9086e128c9d488968b8b18cc2e248979ace154c6ae480988de11cc4888d668b8b15d426c85910c3612e440488c10b8a228444b88af275d244648887eb0c6a1c14235846f285e4ea46ba8d4d128a35246ad8d611aa6355c0b9875f0b22178c30d84d90972202435e85a5177d25163f58d4d1aea4ea4a1786350e0a11ac23791e70c5617743218573114e358c6ac8d5d1aa235540b9875f0b22136425c880911821af444b94c90eda13d2488c46508de352c3c0870508de10dc48887cf123a359435e91e70ffe17bc2f58d4d1aa235746aa944f177524462378d628e0b11bc57e465987164f6410045538fda2f821e6c5e523d90e76436955a81cb03941ce846f19d50e76072839919d60d7e07792791ae247a4195835f0c1e063c2e685d9043619643558271060d0d7e07792791ae20cac1818309031e2442072c3cd196e0e64162894519fa154c4c28d9d041212ac82c84a920120b14072898306be06cc7d3818f059609ac827435f84120b141cc80f12aea413c6ea82cd145e41b41af865b0e09039625482c50b82064427084e701ca44e419f839d10da247c91d8d32930b367422c8d328aa732dc4a28399079a0b1467e82090b8241bc22584591b3a343c27080f11a4e154c3909078928b32dc21b847308ca25144c1c5c115c6343c0b988db10da247c91d84e6928b11cc21b8cb7041217044c18af102e62a6469b83a510d223ec4a24983886e32dc10485c10ebe466c48f886d074a05cc5768cb70b82466c48f88c9128b4b1c68b43cd996e17044a2817313121d745d0898304120f3421b847308ca0e944c5935b13090f365d08983196e07740ed81df0b8228dc4c283cd145d28de51b84a92a1d0f361e684a91ba92e860ee81db01de11bc1958302879b0824225906320a641bc1e6849b20d528de00e81df24f2064423291dd2272129c0ed8cb70b8249e495584652412260c4c583ef082e11647874725833e067479b47058cc21c92273cd3129221c142738ba5285e18ac51b8ba10b962e9c8d287f90f0636743f08d4d24ca49343e14ba7a85e28dc5d085cd1a2e18ac9298d110ffe47a46a6864319d615cc6858d331a46347c3c0933a9743479c92b4b75924222bc9644a379462495a273c705292234c45d284e7247a28c68f385cd23b5276623f951489cf345c91e8d9d0ffe479c54c93a90bba34b427381c50b822b8c578844f0f02246435b8a3689cf17045188a3913b22a1422786350f02466c0b985910c3e246448e8923112a1af427385a495331d7c3ae8d368e0b1c144534a37834e32da382cd310e0a34cc3fc87832492487c62a47059a621c1454c8b75174e071c0dc81c51a2252946658a3696eb2e845ba8a990b82346c68881b918a1346e5ba81c715312e865ba8a9919962e8491e875b0b82479c1db85eb145a2ba45424ba1953207145bad11f15322dd46658ba113ea01cc2e081cb1a221ffc1db93a91a36059476b83bb01212dd688f8ba115322dd40e08d110ffe4ea41db9298a23f139468b4ae9829e187c8f84a9995322ba4688911f13b2332c0de8ab4a23f2a6488f8ae9953217043ff83b727522b7c5768ae926d7055c9b547058e0a2baa91ed23d1a211c1669894bd091e1c1462ad4fd18a952f669887051a220edc6988d110ffe345c9d492998c6a346ca52816f03722e9c5ce8ba30eb64a62a52c5c118a2315a382cceb0b821c1468887ff08d6467c9d483b71a3605947fc8453173e34246868cef26d7187c3ad91f08e0b071c5d2447988ee064423c878f0e0a1924ac68434a5331cfc0504531913e14c293bc0f924ed47262f0873b298545de8bb81d29a3b01048e481629a2f2e9492b8d171a5e2e945759491253250bc68e52999b3a34cc2f791e71a621d6c2e094a5245e34a4380857325324dac67554a58c12451c68e536b9ae2)))) (q (q (q (ReplayFast.packedGroup 6 0x418c74d835903cd0f862cd859707c10d661c384a70b8e0d6421a4363979e05446cf43598f6a4782121cea903ce183c30685c11d5612ac6888243070e0df474d83eb09ce0fd42048b9e8487165c83c875083cf165c74b836303ce3aa41c3903d1d4a0a3c2e08eab0f6a1d420f3ce9703ce0a341478e7f1d4a0d6410f822f044208b47518e951cf2076c353824327e241ac34183af060d0d661b1842d0c06171c998835889271684743442d86c20dc48368e8686b3165c26a8e9f006219fc1b1859b03d62114424883311ea12543cb872720da10b474383c70b42097c6c18e9909260d6474e472786ee0e1474c87df1d0d12562cb84d51d3e12541bb83851d323a1c39385a10e8512562cb84d51d3e166c8368e870b421d0c6d18d830e4e1edc74c8eab06b2125474e49278b2e0d841b881651d0d079e74b84e70cfe0d8c2cb8cf106de079c1bb8385045e08841168e991d0e3a8c74a8e790e4e00cc09f824303da0e644934cf18e821cf469541e78cfe165c0f3884510660dbc67883771d3133c62cb836f070a3a1c3cb85c11d5612a43efc25f078e10c21b7ccf50e7633c21b1c3631d4608bc74d828b0b2e32dc0d384971a210d8e74d828b0b823aac2cd859706c63a541108cb704aa069c73c8d110056124474e87df1d4e0b44a888851108e079488d836f06c219bc3a98ea88fbf1f7c40090798f2e139a1b1ce9b0516183c3068241196e08b473c8243075e0ea474e83e91d3212441b183c91a220edc67746838b36166434192f68063165c01b80311d3e135473f507589ca13c42798e9f29de3a82838c5a11d51043e027810f00f541b60209572a07b1eec81e448b85ea12943ef848aa0d700e42cc859d013653da831c29904fe3a9282dc5c70c2d414e0e08078a09309e47bc4f4b9e9641247a882871ec5412614e828920f93d2e7b59085050a42ea79fcf3f051a0a5413d90229e7f3cfc7a582771eb93cfe13e828f1e7d40fe8ab8b8f238d40f63458754a057193c328871ca02b41ec88b822b1e3503ee00c801f01f5404e12d8f58a017177c9014fff9ce23db63f78e6e8cf71a2c16043e18d0a1d4a1efc3e107bd045e014811700f508ee11d867a9ecf3db47b34ff983224bd27ddc73b2991352604d81270ac6017c6a443b18bb20ec2447c78f2a6d10163f98404821700bc085402d805a223a7d4c09b2af93e9e2f09568938b18744e24715806e1c5240fc621103d20aea32882a8e6f19f439b407d8c3601f22d2c5e30b493e362f595529a43128c1ec42ff85fe348212fc36b04bd0d661d383589e8f049c9414eed8bc654b201ac67d006937763f692969baf508403f4c6d9dda01fa052c60b014928de01e8a3697c30adc9e340a9815252fa36fc0a90dbd274692c807e939711d4a2349c58bc248924ddc5e923dd26ce3f991ee935f186c94349ad8c4e4bfa4d2c7cd0ab747cc2ad4063843a018c8b249a1962e05445ea47158d021c540e8467b80b219ea4ced115208e08c478c4993808e0e240fe498f8092059a244c48908e612322e1c3010b8526065b681c5186125e654481c51855132e31684ca92df25bc4bc902b045240fa4bcc2250442432a4b7d07120b608bc80949638c2e174c0d8496183ba002c00f80a30a2925760e28b9492af2b640e28b98903f15dc6364817902e41d416a8fa8902f0b441678fba81c7042404b80530172038c40f881692a345f48cf9152927b229c1048ce6836f1c640db49018b1250d22d5c62d0b55151e33186550a8d16ce2f085910c6613649d045b18c56190a043c5cb120101fe76c8993134225fc8cf89c712fe01fc2e681911f1a021c2d88d9d08ca16cc4a88957127a07144bc4951939625dc48789c2929b1cec99b45b38962405c7fc8f648b63021c4a8894c810f25444dd89c712fe01fc2ec808724f24e042d89015135249e400880230b66058c9de80190cba0874a5183bd12ba26044b0896712c60824839495da946105c1de89812006067487d4951938e25fc0c88f8d131e123c25883bf18aa25744a889c9121e25da4a8c96f12a1263e247897f00fe17640c88f8d0cc6197423f878f25a606cc38f8dd705fa4f947a383ec8fd31fb44d7407f92fe47944bf81911f1a271ca2085dd0bd601fc8ed9121135a26944d784370aa501fe4e3897f288217ac2f785dd03223e344dd943d224210dc3f48437091e25743f980110046007c00c8be112a2071c03f47e98c66255c4e2899d131e37744d989d10b2205cc38684d91186247c3f445af8eba05cc4604395a38e0e542d74d23a7be32da2d9d1db0b9a467c23284b10046348c7b284171f4e105c25885b3238e0dec90d4ff9882e12c40118fa79f4e0e342d74fa7a2fa486a7b2c4b10022008c0b094a70b65348e3178d2292f71c3422387d092bb26bc4ae897a9e8f0ddc21a48a1914216c246bd2ab114317648f247798e761fcc3ad903d11ad066696488ab1142188c28c8633097234043bc81990a5d151e2a38f471ec93e3625a85990c5650526ebc26108fa1e3c25a86670b32008c30b94ab1bad3d9625884b50b1218a42a44f578b423fba6cdc1911b35375e1ad83ec9327271c6b389bb132625dc4aa8dd713921fb44e58d9d037225fa6ebc95512ee1fac1e38dd50c563d5c4e189cb02a206e44bf91e70c8649f42e689b1038a24dc2c491e9136a375c4c6499392ee) (ReplayFast.packedGroup 6 0x94400181ed06c20da41b687551d323a6c210835c8007000401f884b109a206c469800303b6023474a40038002000c04a404f80563a8c33b80011d2e08bc0f2884d009e234c74a930f047e088a035c129024600d615c83590579001600086030b8e001401a812b0c7d00d6002803104ea00cc0158ea30cee0dc40f6884b1122206c0008e8500d63a5c04b8e9f006a13b47508131021639fa04bc0010062183c30585990b3a00fc0278e9503b60164a1680aa80d70014083803104ea00cc0158ea30cee0dc40f6884b103600040978e7f012e4faa002c03104ea00cc0158ea30cee0dc40f6884d11a621148ad8001000a3a7c0358e95009e094408740b98172082a04ac001006209d42cc859d00aa41ac0128e7f012a02ea027c02b1d461a841128001007e2134469884522b600c40f085971d2e558c7428117009e134a08bc6570d1a41ac15e410f80563a8c3508225011a3a14029956304163a5c05cc2c505c245c474e408d800200fc0158ea300aa0234027c4e5009d01ae000803f00b208fc046850303cd013e33b82250d421ae2002c03104ea00cc0158ea30cee0dc40f6884b11222124412884522b600040f0859b0b2e16742d084c1006a2a142728091043e094411f8e971d2a1a84ab18e85255a00e473f80b102b6001409f83ab1d320e641ad8377057100de1c383e0805700ac00082550c06171c04885090c7d00ae00085970a0a3a7c3408037006209d40f0810700d639fc03c8e8700563a6c15c836d025204d40f68e851d42212c04b85291b8500ae0f08031000201e474385970a0a3a7c340803704aa013c75081350a1204ac01586c71d2e3a141ac86a70d4a3aa474a8ea706e23d12027c00100d601e47438e7f0b2e141474f819b0c16180c2b985290a92013c608838720e101e62cb859d0076058a035c0010c06171c098863e809f00042cb85051d3e0f84ab08ea8805704d409882bc800741ac08d8e7e800339e401581e1022e3a5c11681e51096213440988d3023e013c75186770006043c0008e8504ae01ac6a4930f1d4d01ae018827503c239fc15e92f303aa3a9a001c03103c22e7c10682bc800339e408b8e97023e00ac11681e51096204c40d803104ea078430185c7021e3a1403580791cfe0ae408a933100f6000466a8003038e02e203cc127023a2882035c1171d2e39e4116802b03ca212c409810f1d0a013c08f85cf0b8e162c2c285111e8e00ac74b822d03ca212c409881b006209d40f085971cfe0af408a935f00f600045428e870006054405c404f9d2e013c0358ea71d2e04740e8406b845a00ac0f2884b1026043c742806b1d2a014408e807a80d709042e1404f9d2e01e4027805100d63a1474a81d10482088e2e18ea680f3139474b811d1d2e00ac11681e51096204c03c81d11d4e1a94361803103c20aec15e81810fbe3a1a0e8c02b045a0794423885b108a456c018827502e23a5412086a7063a0b1416a91611d0905c61689510823f00ac11681e5109a234c42588b31026206c422915b006209d473b860b0b1e165c3018ea1023e05c475181d109ca13bc74f8687246e133402285270a9a39fc36180bb0d321a9c35280031d2a3a9c168820a83a3047c015822d03ca211c42d884b102600c413a810f00f63a140288e9504821a9c8b082c5063905c608f822d005619dc279810f0d721aec2bd807b000215f434d869f0d3a17a428c8171118622b42ae41179cf200ac018849503a2087c129823903ca3a8c74a884b109a0144350881311a6088c75084f32ad6045c75282b11cfd088e01581e5109a234c42588130cee00c40f085970b3a088c35c84f1173e3a7c73f82c1022601e40c08e87070a263a111c2b11cfe0834089807a841b165c27284f11d3e14eca6241d19cf2183c2e981d10676083411882231d463a5411e82ed1d0a06bc74e810d03522842106c02b0c1e174c0f288451096456c409820d1d0a06bc027810d1416414c50f41e5806209d488d81e50cfe19dc1b08ea907c23a8a106c2c505ee0bbc75393e91d2907464938e7f020e39e430785d303ce04b42c58589035e3a14027809703a208c43648ea283a300ac01882750b2e0834425911b03a219bc2668e9e841b206c40980b900f206e40e38c3c83cf180c2e3863e8063173c2e381e70d0600c410f820d1cf208c41118ea31d2a1b24353833d0b161b14286420d8062087c34181e7067a07ae30185c7026a18fa018c1e703d600ac01980311cf23a1c1288169196e418c74d41eb8d06090c0f3859703d623d4751820d067a0ce41288239058a39e474a81d310a2211cac48361085a388c73f420d9a56041c0f386830e4e23d47518335048619fc2e98d11196e446c12882390652212c73c8e9519d6204c028820d00f60e6422084f31d3a3a84096848b1d0a0b8c7534d2b83ce249c73f81eb0b8e0a6c75291d9020523d630182530d92451c19e41eb8e4e1a0c0f3879709ce23d473f8927067a094473c825303d63a8a493c6030b8e04cc31f41eb8d06090c33f81e7067a0ce411c8927058a3a548bb81ea973f165c83a48f585360a5c75287b71d3505a62cb859d070a05a219ac6a10d363a54753823906691f7e1c2906c8e4f180c2e38640805b13c4016468383ce125630185c709561902121c2431d52165c30185c70c821ecc7174359870e40f2121cea90486)) (q (ReplayFast.packedGroup 6 0x5c41688227063500ce74d8e7f00023a3c01483891d0e06840028e97052208cc0c094e28063001474b80011d1e32dc11982271d463a5434486a7076e4bc4100402b800a3a5c74d8e7f052200a40008e8f005600240fb803d03ea32dc6888e790466089c2488ea31d2a3a741d793fc8057165c2ce81631d3639fc74381a10c1e180c01480011d1e1834305859706f20e2c74c83eb1d5200ac74f92c1104e00c4281824b0a9a453c37c8bff286e30b2018c59700023a3c74d8e870c1e39fc0d0802906f23a6430683eb07163aa40158e9f2582149c01780051d2e0a441b08e79022a02f440c882303020562015c5a10e6e2fbc1fa8bfc8053183c306859b0b3a00a41f483eb074e0d6a014ce9b000a3a5c2cd859d06ba3a640148e9d09220f2401580311cf200047478043000a3a5c2cb80531d4600fc1198b9f199e069c6ef402b8b3a000474785972a4639fc74d859b0b3a0d7474c80291d3a0f2474381a106ca2f12014c59b0b3a0d7474c8e9b000a3a5c0008e8f00660e6401a8e7f05220ebc74a8029007a011c73c8e87044e06841b28b9d03e22e32014ce7f000a3a5c0008e8f29d2014c1258ea31cf20454014802a806b3a640188e7900023a3c9708ea500860e640028e9700a60ebc7518e95046619c45cf80510d4221541d540338b3616741ae8e991d3600047478597006a166c2ce835d1d3200cc73f803100023a3c021804f00a70934abb404f9cf200047478ea3173e364401fc5970b9e171c28885130a7a4b02018ce9b00023a3c97080311d4a3a6c0008e8f0c1a165c301824b146e000c8ac8ea90f8a3a1c74f879f0b42368a018c0011d1e092c0184033800a000474780ad006639e401e824b29d100ce056859b0b3a0d7474c8e9b000a000474780331d2a00fc11b804f008e551c4c9404f80023a3c11b80051d2e3a6c14880ad1d0e06845ce8b8d2a8e08cc00493fd1d4500fe0008e8f046e00c2019ce9b015a166c2ce835d1d3200047478597006600d61b3908b1d5100ce0028e97044e01a474d80011d1e165c2e785c7006600d40d3803f2582209c48595710a2500fe75180051d2e01a42e785c71d3e144427884971afd00d6751806900023a3c2e785c722b23a7c28884f1198500ce0008e8f0b2e1a24019824d07c2527474f8cc509263aa2019c00500023a3c0ec859b0b32165c96088271216456426d86f1057d00ae0028e97044e01440008e8f0b2e0eac429881300f6139427888271d3d00160008e8f048a0004747802b0556183c306859b0b3a00141bc835d06b60e9c1f4400580023a3c01582af1d4a0aac74d82ad1cfe001473c860d0c16165c3018e9900660e241c58e871d521f140d0879f0e6e3a7c9608827022615342c38a0680670004747802b05563a6c74c80310c1a183c1f582af1d4a0ab473f860b0c06456474f854f0a5635dc01983c91b02128474e40338c06182c8ac854f07e62f22018c0011d1e0d941b38e87171e3aa2015c0011d1e00ac4748001048a3a3a015c0011d1e3aa401582450002264c747402b80023a3c307860d0b2e3a1c122914f1d3e16840158ea30d12501412491951cfe0de474d8e9907d6068439b8bef07fe2e8a015ce8700023a3c122914f1d3e16842e785c7000a1acc2888e791d3e13c42cb8181169100160008e8f007a091c307860d0b2e180cab28ea900063a1c0028dcd2736453c347838306f23a7c75287c51d363a641f585a10f3e1cdc70083fd1a6100160008e8f00063a1c01e82472aca3aa4306860b0b2e180c15682ab055e39fc74d8ea50f8a1e7c0d08c270b423a7c96088270a061532001c03d0b2e16741c481668003000c74380790001000e0158ea30cee000401881e10c1e16642ce85d30066001475480031d0a06bc0278e97006a08bc088803903ca2114426915b11a600fc74a81db047e0164012942d1e52282c27281a9261e3a7417f8ea6809f00040f5860f0ba6000c0d78e85000a3aa400080310c1a16742e8804f1d2a014c16282ed06464edc74e81a900d645f41f6843d191101ae74e800104763a9c0028ea9006600ac7518677006209d4307860d07320ea474c83ed027e0da40f68845106623441a4834b0792192c74d870f070e3aac3da842e80a70164128859b0b2e08649f7833b0c9e410a027c00104a2000c742803300563a8c11286a100a60794422915b017100fe3509562800700fc0028ea9000200c40f0859b0b2e000c128804f070e0d6415e87530cae41aa027c2b9057615049d14003800607840188001000a3aa403594788007000c74f81e1006200040028ea900d6183c306800b007239fc0cd808d009e14ac75283591d360ae41b68251171a0bcc1be8e9d07da3a641e48b90809f00cc0f0803100020014754806b001602340f2884b103600e473f819b04ea013c27280bd02323a5c1288090811b00ac75180010c1e174c10f822f044a3a5c74a82ef1b7e4fbc1d781b0809f000c74f81e1006200040028ea900d600cc0158ea30cee09d42ce84bd0e2a2244117822510963a5c74a81ed1b7e0d841b489511d3100fe0018e9f000a3aa40158ea30002182c2e786030b8e3a8428584ed007e00e473f8549033614a4603403f83c200c4000806b2559000e0f0803100020014754806b006600ac751867704ea166c2cb859d007e4b2c34884e50a06459c7508527009e) (ReplayFast.packedGroup 6 0x10043c5878f0ffa42840ac825b028a045c62c4037880217040fa81b918961ff49d4803683eb170456e8ab508a21ff487741ed80a604563c1811483d717ac9aa41e780a612ac1ec4159a1de056486f41e5a77a0756ab3805283a702b4aca41d1aace05920d0c009255105c63a0939c82d306e40dd89dc82b30f3c8504141838a283208fc1c51425025e2008189068211341e9837310ed014e08780530c2a025c58481b918be02f695993ba812f1e0c3c7810f011a046c20080530f16185430381690282047c0ac87331b0e451c04b901727521c042f594ed009213443ea8583017905a6087808d02361004029878b0f061e3c3038145012d047e3c1878f021e023408d840100a61e2c3038141023e025c3ec8167a75205920a0c399077d047e087808d02361004029878b0f061e3c30a860702b2025c0b2811f2751025e01f8097027f055c0a78b3e823f056c0b2814b0f061e3c217810f011a046c20080530f161e3430387eb006a02b409f85eb23b2451c08f814104e61b7419282c32a061bea0adc00b252905660ac92b31636071452b415993c607140dd8abe8283427c80e874f0d16050209fc259027e0f3c876874f28921a2c819814185825074688413fa1ba1d3ca248f430cf6344208fd449292d046e3c780531bce1e3c0878d9d27a9045e0a78ff2821f043c5554115aace1d42087cbcf021e367408a810f011a30ac5c18607268e1cf43fe9147273e35340d38c231826302460d943f00f90456ab3810f80a60efcacb94fd16f902e60a98bfc811b02e43c1810f00a6300c1dd8115011a1ff49d48b991862303435b8aaf02ca1d4461381530e7e1b24802411581721e0c0298c030c0e1ff493e410f81721e0c029810f1805038e3438685238d02e607180b90ffa54d4087d5672779038e08580e300a61e0c0dc8c8c8217367430a92b3077d038e05c808d00a61e0c5a280e31b3a2b1a071c7830f1e2cd41fc877b0ffa54d4591894f16d902e605c80530f062d14303877b0f061c1c3eb80b91b3a2b1c0dd8643275249f44f685730b12160c5b18b4f16ae06645ae40b980a61e0c3c780b91bd636740dc8c7e81731f5c9d480b8817b193c306860726aa471c00a8141098a4ba205cc7d70c0e02e48fa8165011a0fe40a780530f061e3c3208751012e3a2c95783bb037202ee3648ca90d96401205cc165011a0fe40a787d700a61e0c3c786070c82025c74580ab838a06e450a40978ea210bc04acd871fe102363c18da880f7160c8cc407980b201ae0de804e80a7185442f92b300a60166a658b8280a706f430a885f2566013e0e38ac2807f17ac8c1403799e2441a01ac625031220ec48d403382ca4b9a017c02f0352066c07140319982116c61b402b9c5a38ac3f68e2880531a1c28040278a064a32002c7f11ed9000e39d8c2a800300047478003004e00141c1824e800b00047478027007a000c0028e970c16166c2cb859d0c063a8c0148e9f005639fc51b8ea902d20e0c1258e8729061684752854f0a56337c6ca822906d63a5474c83a906b500ae01580011d1e009ca688002805700047478383000500a60008e8f00061a5401482b30a8500a62cb80011d1e209c01385032582000c30586030a9a0ad41c1890a804f00047478003070639e40028e970c16165c30180290d1200dc12680531d52458c8ef9159293a009c73f8275056a3a7c2a78e87022a3a9429585a116a613046ca8893029e207405e402980023a3c00183831cf2001474b8ea3046600a473f8115005609d415a8ea50ce200c474f84f12a9e14ac44888e711c6191c35c403180023a3c30585970b3a180c9608827009615340b385871d0e27a45268153150900ae751802900023a3c00183831cf2173c2e3890b1d3e1444278803106b2519c754802b1d0d00c674f8e7f000a3a5c30586031d4a153c14a8d12805739e40008e8f00060e0c4858e9f09e2001474b82330b2e168454c8cd91a2a22340d3823722b6384474a830f03a500a60028e971cf208cc0008e8f00060e0c02182b3173e458c8368205100e242c11b8e870cde3aa474f8e9515321a8447086b88007000474780290712000c0148e9b00023a3c307860d0b2e3a1c0158031080e0fd41bc838b07d63aa43cf8ea5056e135468485a11d3d00c601580311d0e000c0148e9b000a3a5c0008e8f0c1e18342cb803303de344414983ff1d4a135474f837907160fac75485a11bc900ce01580011d1e000c0218e9b17c23a943cf95651d5100ae0028e971d36125c0008e8f0052001474b8e9b00663a9414986030c1a0e2c3e28d3103de3aa41bc8e9900563a1a019c0311d0e000c0148e9b00023a3c307860d0b2e0adc5f084d51d3e0de41c5824b049a3a641f58ea91cf23a8c01f87370b4213c45118dec80633a1c24780291d360004747859706f20e2c0d38e991d5200ae0ce80051d2e3a6c00180011d1e2f8475282930f3e19e401483610b2e1cdc20a8e9f10fa4b0440585270dd5000e0148e9b00023a3c307860d0c16165c3018e7f005600c4019800306f20e2c7438e9907d63aa40d080351d3e4b044138503229e153437c8c2b29ea30b201ac5970b421cdc5f7879b07923aac2518e9c806700ac2cb81a6806300ac2cb81a71cf200047478029000a3a5c74d8e7f052200ac01881f9057e045424780331d4645e48b58ea71d2a))) (q (q (ReplayFast.packedGroup 6 0x39cc9d487eb233e49e46cd88a71aca035438684592aa1136eab387010b0615cc9d487eb29da50a4a6984eb09b630b2275d42916d1139632b8669021d136e7398e3f1c9e39743ad87811162136428c88a7256a1c346b28ccb043b06e4656400f801e162426d400f843a0fec3cb83c706c250bc03f84e5001e059404985eb0c4e4ea44538341094612ac804899924c2435c0f593852642112ca3d946d27be47ec67644e5843a0f1c1b084e52ade45fc9de44e5843a0fec453836106823f949de81811f1a3bfa10ec4eb09da381c2728361285e01fc8cf92791ade366c23291db146203a4096812b0b9a13ec313931703d6498496d9125270a0874445825719d113ee8cf8361277913b61b08701197a381a275c3611c82451ca698609237e4ef226dc3610e024ef226ac1dd03be118c1f144d1a81a14f4472435786b60d5caa087312b4d0dbe9b482b9196d04fe678836e817304fc05c8aa285133cc47f782891fa113367859039046243fa262c13b007204e2260c78923a20fae30483ea897b1cac3b4449da7ea4fbc09b4497877a080224acbe1077a4b82249c00900260342248cef904fe3bc2245cfd904ee3f42236d09d05aa3eaa21ec43d21420a447b0443d84f609e47bf442d896612d42b4807e884340dc210842d04f20a4c811442da05e0a1c80c4421a06e4db414c8e24849b0934a02441586a2213a1f0c09f230e0f6636e87c287a7027c138407d97b62f645ee807d17bd0f3e20d94168757027c53b43a78c36402a1cfd49f16510dcea3495590f850dc622e8baa86db18cc28c81890f0222021b5c63329610da69b183691efa09ec84f4369852209e47af43679e960d9c1b4827b20910da61b3909b05223d721b3c293052a09f47aa43658036003406842ed85da3f02167c2cf20990d762cb93a486b3055c91c91372a650486212812116210d262128bce8637055c30f958124710b4e0ab814f165d0ace07a85148243048421282b28243126cac38425094e0b4c31587ff23ce17ac93e93710c8617740b280ef01f215cc4c8809102422f545e88a9d179a2f1c4fc8bcb171a1d6c2c880770d6e0c5c27c817f1d9d048631587ff132210948f386430ae60b4c9b880f901de035493e8121261a1ffc315927d1322024432184250bd605940e28a1b150a292435b815100ee141c769412196262c2c4ee8b0f159a02bc18b8075246a208409042d3894e0c6c20d8427084a561c588862b0ffe479c2f593710c8617340b29575132206c430a920d0692096c1698bd51b4a33240a8830d1f990d2631587ff0c8615cc93e8d4119720cec69e8d3900ee1adc27d8d3b06220d22169c25b08a6407c83f8ba705a6049cad1434b838a294a1a4cbab038a28ea19dcd3d1756054457941e79e7e079a19ac189063b1e0412d84532a4a4c1218dc41b084a35e2188c7ff1a990c0631785b485ff055c0a78b6485e713ac8e341e783ce0bcc14d914a85e73d041418f5085df054458342ed856a09f47e242e38036003406442d3851e09dc85342c98d261b0215bc2831fbd0ad67ea8fcd051e3efa159d38b179d0abe5d28d291a1634cc453844f0e090ab60ad955726f90aae38b87652a9109560dc8c46810f021c8f042518afe190a127c459114d091e6a385c30369091681586a90e4240ac26e42438efa508c3e7424187c6273c1f4423f92ae28a211ecc39159a06e45c6423b83124b5a11cc03728ed08de11b8239156508de11b823913ad08de0df8236806330ec0188cba847308e40df81b913e508e650581c516e508de0dd8a96844f0cb41988ad512ba2892112ca2b038a2e6a111c36113220242106c8010c85082e2fa900e83eb18a432141ed8f1e0fb20f3cf3f205e42141408f6a83cb18743be87ef0eb6075639d925b2611074624e921c832b09bc36f826d032a185a0b8d3ed28ca09b20a2c73f12da483c2d4411b8ba24be208ac3110931043e80b88f122fd02f623f8ff88147028c07f40bb85020a1474940538c62153201fccab03722d9a01bc05303a200dc0298d9d021e1e2c3c18607007e02366508b5e806f014c05e8037021e023408d84010b3e059405d8767277902ee3c1859f0ea2055c3a08d9d0ffa11c431286070fce190493e85cd0bba4ef40d3937501760cfc0b883010769025e3c5878d23864c4201bc1d502ca02f4029811b021e023401b81150372025c58e8dad16c1025e45381570e821dec04b4115837211b43c1875115fa2d7c228839e806f014c01b8d9d158500de02981e508da07540b280bd006e043c3c687830f1e053c6ce8ca90ea23fdc7f08c5b05a60b247ce957b1fad02f608a8615017904569c7810e8217050455c403780a6129c02984a10216014c0f380370662051415781f500a6043c046811b0802181c0f68053021e023408d84010c0e49f4ab381150122059454389e71e12241476f41f58ffa014a0a2c053006e0cc40f3810b028a1ff4029810f011a046c200860703db49f432183c12a6a4cf466386c92426439c7da81a918c5051602980370662079c25581ed00a6043c046811b0802181c93e95670122059454389e7022f3c2478587991e0900de0f3810b00a6043c046811b03da00dc08b8ac30f1e1e34136840115fa096c2289094822f1e3c3c6826d021e06e4029810f011a046c08b87eb18c6053c3c1860724fa4ea40b280ba822f) (ReplayFast.packedGroup 6 0x396004954c811b13945af83dd055e023407287eb032235c46ce8c6d285e119489085d7233e28c47258e67137e39a46ae88a71cca1df493084590bd20c7c48c80850d664e42072c1911ae23674a1787210a0a119489085cd233e366c5188e4b0c8a04b4093920908322b2c0d380e5016e14247ca45059cd2141472c45138b021912286c71928b11426ad08e66855f37f4284808d055e1ffc315927d1c762d7c51983dd1c963674a178e590a3218cc8f385cd23d21c840c480490ffe188c2868e690f02141496488ab115e231c49085bd1d064a9409384ea8a1b0f747258d9d285e39643ff80b70b82109c19884ad086e11cc2358e690f024a249b9875b1ba51426157808d1bfa14245af450b88de03e49b8450983120f7472586231466479c2e68d9d285e47a43908e59009215cc3ff86330a3239a43c085051d6e231c455891d0b7d14163868d5c89b7197c332871e855f023426d82af16bd0c7e4538e591c764dcc6ae42af811a1414733850914663674a178dfd020e1df431a83dd1c96188c2478189080226f44e08e65114e4e4c72c929d264a05cc8cd9327089e14646cf8673123a247c39a92052356231c43683d528a61e9c1d282af0dc61a84198842310063ab442e82c7063d14266ce8e688a0b02346ce83dd1c9611ac90881c5150a50bc66591471cce39a46fe877d1cca39646ae8e3b0eb6140e229928881cb039467f44fb8c22184c1f344f5806e463a1eecb5f18460f743f58cfa89d711cc9b844db9b3a136c73340dba54a1c3406d855a80a7145c02944db9cca1fb473443dd9846136c1ee8ca523b617348ec84e5950a07145af44db984606e45af43dd87ba37f224fc4a920190f761ee8e6518462d7ca3981b9194a127c26d87ff1cce10045198e690f0248ac71d91d9285e173472c91e909b2357439084530e1a3acc87592b708d6229a24fce6518462d7c1ee8e69037232940c4875b07de139424f87ff1cce4a746cf84231a520c746ae83b11465139661184db99f62d7a1eecd9d0ffa35349ab43b181de240211cc3b70471074e37081d286df402407a81b486131d7c18e42ad88de12b211ec445088e351210dc6cf057908662b8807e83cf19b437b94b8818f031ca8941d7869e1e3c9ed417d8a7a0b0a08dc78f00b7064423f92ab023644b2024c62b2935003ea6985eb0c4e53b426d800f097a13aa007d3a90956003a00ac015009240d414e8f4880930a6414d8f76802b3e3c820829721f1003ea69862709b61b2400787010b064ea4ab394ed285217ac2cb80150092002400688eb264204dc0eb84a900b6058408193df19e60ec41db86ad292603bc0be41618586058415c41d78c4e17ac02488eb2642534c26d86c929da50a49d4888b0952016e1b7805b05860586a81948080b7040c6914049802a534ca769429230201241c6866880930124a6994ed23020054007838d2775015e05483de8093534ca769181002a189cab38c6d0e02160ca14859700ae012402d947b03ad016ea6994ed23020e3400a4049a9a653b48c0801509b61d2c02492a9011d012638085832ace193c00a874b29a6136c364800f0bd6165c1d8823c802b00541db804880af11ac9304049a2fe00540ae85eb00ae1c042c195670c4e53b4a69810f0c9e194438d86570ca6471c02484db0d9231b4a1493a90b2e1da410d888b114e33846748ce719c6336c3be9373197e039c2518308802b003c9dd80570bd6189ca7694d3021e540c32986510c9e471c8bf804909b61b2400787010b06559ca14859702c2555c1568015237e1e5402d841926820864445823c80b733cc8e593df07ba079a02bc7010b06559c31394ed29a6043c32785eb0ca6471c8bf804909b6015c047805b228600543b483b726a9136e0078990897b455c1ca41d78e5a0ab2007c4db2ace075c738873d0e02160c72f94d31c8215cc9d487eb09522dac1d98ce90776003c65781b9185d0ece2f286b70ee201dca84890283af189ca6981d71c7a2d9ca768e4d0e02160c72d84db0efa50a41b084e52ace31b49d485eb1856103c01f83b30666128c1dd8999114e4dcc6b143b38c4e53b40eb94d31c7a1c042c18e5b28520d84272956718da4ea42f58ce500ee0d0c25584a3133249843908d6311d61c34783434389524ea20ebc4db29a61c042c184f509b6534c0eb85e50979075e26d94d303ae13648f68c0883af534c2f5862729da4ea43f587012ace31b4a14836109ca136c1d984fb0a321884199875b0e7a1df431a8573091e041c95a87090e1a1c2c40491ed0d7e10dc47d88fd10d246d48d587a10dca0eec45392010686140c0b985af03ae164c46788430399140e57e899915850ece26d94d329da0ecc27dce310bca47b460943b3a9a61c042c184db076613d671a85e523da306a1d9c4db29a60ecc25ecc09253a2d2a1d9c50309b61884a6985eb27521c04a7686270b06559ca14836109d61d6c39e877d09f615cc3f585970bca136492786b7201e240c3b7870d2292103492184f500d212dc80b92db07620cac1988cea8763222c1d89199076612f2281d4d309b6336c2f291ed1729140665981b9186513ee31385eb224a038c08744dba852136c73744eba70a40fca31952889b750a4ab384db1c0a39cc3ad84eb195a30b4276c1b916d113aea7694291c9e1c042c18e5d0a32534c71f84d92ace)) (q (ReplayFast.packedGroup 6 0xc9426440a58c5e06f40528403038e11dc0e4819913d2332c561419993d22b0c93c84de814b100c0e48611014a06cc0e383ed04762b0c3b38409038e11dc3f9873b0c3e17840bd8485285e546c03f92b32b32351c93992610c1e184c38391470ace176c31d83b916622d545ad8b4b0aea06621dcc0c30a9250cc2a6423b8ece10240e384770fe61cec4ee89d513b627840bd8485087608ec19f83b50772091a0d9c1c709be11da052c6110806071c0e483810812071c23b87f30e7617842b88ac30f1e1cec2f0848f08fe0644a17852b0bee01fc45088d723ca06cc8049261014a05e44b18639114e14241859521285a04f404183c28a131fcc284844115f915c64ef89db0882451428445619aea3902284c80d24b9137e59888a70eba1a921f6c1bd07da11dc03087f10eb60264282440380c214121f6c4df07da071c561847700c214142f0861f02ae1cfc201937506c22dac936868487db01841b083ed2779137e23b80610a0a055c39f840306c2059424787511fe20efc21783ed838e0e068cf8ac28133187c0ab91f080c3071c2b8895307020184a8b815f0296189c2f58749238e375423b928116d61fc43ad857d020e50bc8a394ed16b64bbc5a58b5524c215d426c8519258a188c21b84df16622bf41f981890f0248b466592b5123a247c49288a7106e4814464888903460f54963809909310e060e386270702451c2be4381838e15c4588838100c217ac2be870123c215cc3f583ed08ee1d6ca178b5516962d6c26c84df15fa49e4665865b1661137e4bd870d11fd0fb603085eb23c62daa1c0c1c929da0fb20c7d26d077d03fe2f58627238e043c8ab868704ad03de039807515a101ae3b385eb0c4e165c0bd85670bb50186a65804f275201ac2f586270b2e123c0bd80611002159ca22406180d605ec9d4870101ee17ac3138597091e200495984850ece351c284818f031a06d4a8d85db0ac2163403084df01fe131c1c083c487070e0c0fe46a58c3a1ab2305c44d0d49157e305855e8d733184a7c46b38ef211da1afc46f06bd1a8630e86a08aa717842a945938f1e164a043c7f9010d0dfe1bf946e8b4b187c2d24659811a2ff2096c2f7025a484a2bcc5750af10e0e1c186588d5b1fcc76b46a78c3a4722352c77f1a31157e302855e8b5f17a42d7435f99960d7a350c7f329d51a7e0ed8cfc880b178c45c42d582a647c2035c2d500d50dde21c840485ab071c5b4848f275219a440080f710be229c0e384090e02160c03f94d329da4ea43f585730bd611dc2478b3112a6062416a869507850b565a58b5b166210e45aa8afd10f22bac34f8887115a1264a6782d506ed1a7e5a585e50c4e17ac25e88c9258e497456a8733065e45fc47c86512a060e148fd4685914e2cc41a08b108cd307241f6c1c713d105267f6819b1eed03de03593a90c4e165c24780f70aca200207bd3a90e0217aca6a8589100205243c78191233e03dc8f2847f036644740bc80a307d9138e31385eb05860aec04f94dc81ef189c2cb8565233e03da264c9cd083a09841a88669060d11ee96d949509c507b64858d4a8293075c23f81910f1e189c2cb8149244e03dc342415d96662c4c4588b6e812f121c04b41498c4e165c0c8878f0c2e1484291847f0bee346c2f5848311da0094914806122864f243a584c881ef11ec0c886270f1e346c2fb847b0322189c2f585970f1e07b430b84830a4623b407b815d02911a463868b7512f515960c8856482930d440a441eda23a1e3c23e81ed23160f9a241c15f09950e0610784830ece0ed41dc936f0e5e0e048c14567890a05ec8a38d470ace06d21bbc5190d21074e1ea81d30f4d097e85a9059070e0e0c1bb83850412431481490b31fb6097c8c4958a8d3b12cc25a82188d3714ec8814097812e47fa34cd3a915091a560778487065206cc30489988477189411d447984c211e2348c575251d1a16ac1912689c7138c8a146838b2e540c42b46818ad601fa33fc6d10df919ee2ef8575122116fe0ab85be8cf3107433446779dce12e487a46718c664b32336c187031231f2334c0eb01ce50b40fb94f08cc3098420e81f705750cee2cf833a8cbf055c0a88b108cb722c4453464b98ea12e463b4647a25e18f228fc57f0a3d18be0e38b688c23071c5b5460d82ae2682301c36b1239152e2c4854a890312048de4445888e111457a45f5a69a169a2ecc6f722f5174e25c8c928ba318c43c1901b0f861f0437694ad2b2111e6a82945a869f13642ba926683af12143b3817b2a360d3c0eb94e508f111de0e38b6683af05ec0eb8476825304a427045cf84de002c10045bf82a22c4a19dc157067516f624381b7201201fc15941b7890e06dc07c85d9036916a62e585cd2399166e21e90c08b333ebc85e907c8b2711fc0c883ec8b1f0aeca5482be8ab7196c2ad43058e3201fc8e1425984b20c122c3c711020115f60e489e88af72b1c0dd89ec8ae306f4561419996b62d2c5b48b550efe06622aec4b91ee9156e330871e81d3181cace406781d2019a02dc1910f1218ac3fc847f21b6016c89685cb0ba21d949d8915c8a871fe4321452ba3ca17348ec4529811a3882284c48502f61d9c2c292b31a8e06d430786150ace492431d85da8a0b023471081c716bd1396a3e813a87bb46748a0431f88e21b62046c08d18450abe30886132669) (ReplayFast.packedGroup 6 0x2321bfc00f02d105aea7e816b1a622bb4312877d0e7a1e9448a88bd24720234007937882d706ec1bf808d0ea205940ab816b16da4ca491c8ff1116a10648da9141166905ae0ab861f23521d0454381b30b7205ac20c8b3286ff189c2f5800f13d627b4204843708aa117422d89e113b6277c20c832304c20f8c1aa936f06fe4e5415d42ff9b560bfc01a435795222a4cad28a6c85ff53f45b78b7115e206ec4f7800f011a1d440b282ff150e569420c8b3682834ea42824035806a05041ab87970ffe139c213942907690d5e0278d8502820d5c01a436f8c3e164435e88c70b4a145c96e435786de0efc264919f06ad132602783bf0c56467c264942f228e332ca768e2d1c52013c3ad85039bce384c70c8e1f1a9e1e0428144c9809e15321abc5050992332c1ab833a8993013c264845f04bd15360e28a6e8a93013c12f45099c3e1c346a744df8e02043c32888628993013c0e28a748703013c0e28a0e828300d40a083808807247c43688da876b02340b2825d82a23fca0a0c25d076a31946338c690c4a05040468151036505060078140876b09741da8cb1196a117c046800f038a28521dac14f04ba0ed404681650ea21ae420143b584ba003c08f929d038a285a12ec3b504ba36a224fcd73245d12060078445838a29321a5c00f0c4e45fc0f5815b03424f0c628900884bb18941da834b233e071412e808d02a2111423bc1b31b4d11166d795a51af9097623590092422467c00781eb149e28b45298a470e66090c12e845314750d2e1da834b0c4a0714222808d0bc605441cd85f4888b003c526434b9b5e35cc917808d001e0d2a1dac3b5088911d613080a2888b07147398445011a39bc22fc75b15d111160078a8a87af29744588a6a87731df41dc43b5838a0f5c0a783b5011a05943a887410807127c54343d78efa4a74202808d001e2a221dcc77f1c150ed60078a8c870300d41c0804f18be3234647929d19150e0602783bf296614140b28d870ea205447f8919f085d097e0e28a70806b00d43cb825f09cd0dbe0278c8886af013c7148d4f1bce36143ad9305237248e219dc04f1c59097e12f820f0ffe109c19182ad06765064201433b8ffe109c191940e84bf2b0c10787ff084e479c51885dd0bd617bc0468165034e3fcc19d860d02ae16fc5838b0b159a1adca97420f809e2d020aed19f077d00d601a8d3115da2bc456f83cd1a2d00d601a825e822b1adc3b7403582ba083c08a8ac30646332c240818516d6097404681650ea200d430f8b1516da27b40ab932924723f8445f8119283500d658887412352055c7f085e1166627ac08c803484bb494407c807f08d24024908817b064617ac98b81eb06de4b6c8a99321270a4cc415c816105860be42ec8763076904560278b45009e2c9c5848b43022a245445e92390701083e0ae83b90646467c20c8ac715922b1455c875b0efa11d413083e306aa0f1c1cc82c5009e102439e845f07e621fc4868551236a1f34383825d28b6427c10793950b1d05761ab8445064605721d1c7410e7e39d20aec15d08050966301919a82bb057412c83d70c4a1df41d1808d0bc252bc8d4890d160a4c8c58343d7966a2c8c4588b14874711bc804862703d61ccc1f9890d236a229c8cd8b0711622cc212cc46f20122dc45928b37162e2dbc31281890efe0d049a28099022a4c7c046890d0b76179431381eb10d221cc1d18b5125b651ec1eb820728721c6c12c444586ae013ca598d87100253621f9c62523250d5e13083f3055e118c20c934307c60d5c55d8ac90ebe2ae4562911d013202321abcd6f06ad0fce0278b4716361d7c5848b4301320e06a598b3e84bf097c1c0804f088a2c2455c8af3160e2c5c58a91bf08a618240c68b1307e611dc121444587022dac5b4844516cd11de39981eb011911162048afd08a62cc21dcc04f233e322212fc25f0771100e55d8ac9157222c455e43b98772100c0aec15d1641100e2018b1915ea2c14591845308131cf41214403962222c49d38b3515ee116412143f3960e1c1458a43b996e22c0c5928b37162e18940c4844b24421cf40ae425f87720fcc12f8ac4806700cc04643f3a3b635bc5b38b69277a17345b5862726aa1ccc121824f15f90ee61dc83ed809e38a2121c62504850f560278dc11b160264713425f958e2aec5648ab904be2ada1dcc04f168a2c2457c8b1b168e097e312873d08b2508c91d423b861e11046cb825e839305ec242876727f503c603f80f11bad0276067862d0139071e2f086b7097215d444c41bd8b46415496441158c4a488a052c15f0c5a549a027c1bd009d018630f86231c95013e11d804f038e072403080a50c5627a48a38b4a80c311dc0528669038e0ee43e48c6d285e018428285e10b221d6c3f8863507da2c444a98b3116b60fcc0c48781245a10fc26c891d123e248c4928895240a0dac464888902da0f545aa91bb0b12045457e8ccb01de229c0d792c7031a126456a92fb29c104563cb825b022a139ca958ad487731d6c3f8862b0f12467c93c8445032250bc5ad8afd09b21c343488b5523b2173482d942b064b145c06a95508477013c33480a50c56451ca1786110ff21e0c0438d4d0c861c1c2b980610a0a187c052862b08ee071c5a58b5b16aa136425c85a32586237a0d9c5e10e7617d2052c62f014a018435985048333))))) (q (q (q (q (ReplayFast.packedGroup 6 0x274a12fcba504bb304c3738c2c84a7280c5558249837e2e0a0f5ca07170e06fc55741d5a15e438c88682d720ed074e05780b714fd068e1c8838f2a5106860dd8ac4832b06ec563416b8eb61df473d4143809e379c0c4814282cf013c31186251c39050e0278de70286247441b93ab1c31053e31a804f1bce1e040a1818901c624720a1d19b114d038e0a8861f106e541c1b7409d85da0ad413b82b6812b187c90c88bf234220f448981a30bfe52ba028c1890c4a466c227891d106e48148d581d3034500d601a816700a200d4146816b1fe605449d4804f076a360a028c035051a02540b54035802a00d43ff804f1b0900d601a816b051a0054028809c816b148446e8a7709f5014613a862b0ffe01440b2815b028602d40ea94ed239502d60b280b502661c0205ac27502ca07b40ad82751a6e013c1e283bf065209ac8cf81b9191101463ff862b029e013c0288fd9016a141412e82751fde0a3c14a827d1f8650ec7e880430592027c8949442816b09d40f6917f1f861ecc1478fee80a31ffc3158107029e09d402780e30a0a02d4a1d8051016e1ebc3d98ff10e7e386c2c486ed1fd60654485824927363fa42878ed109de38520cace8904ea3f0c14083c51fa20ca40ca40b5829e013c099812f228e3fac76883c50676094c22f8fed09e63852028c2752876068414480b5016e242c124939b05ca3fa47f68ed11f9213c433a805104562052071c27503da50340718dd10e0102760b58015051a027401a41d584ea0d9c9ef95450f121b7204ec14f009e1ffc04e81650a0a0e040ea8fd903d63fbc12ec7b31fe21cfc71441eb84ea0a3c14a827d1f8650ec8a68fd083ab1ffc13a833d067202742828165029e013c0ea87b31fe21cfc12f41d5858a05940a782751fde07544858249046a4e6c7f48fed1f9212fc76841d582ca053c7f785051f860a0c7e882e90a92494422f83d4813b1ffc0a7827503da02740718143070209749ef41438bd6165c31587af0f66540c80b81eb028614e40ea425d8ffe09d404e83bf0ffe09d419c81ed1a6e0ba492840e3a2fe1ecc0d0401581c609740b58015051a0ed401a800f04e10d0e01c9291019109c613a88e503da40e41a1815b25423dfc14d828104e2440c85090170daa4a2a1a1c27503da40e4472940d04e23dfc26880ce84e302bc05b829b0d36292a12ec0e3002a0a340b5804f2752059412e8d8284af11ac25640e382d60a3400a8095829e059c7f94015806a05ac1468801002a003c0b2808d0ea205441cd8ff0802b11140a780e3002a059404a808d0ea22a1c7f883a30e7e07146c481b90d7211ac8cf8ccb1fce37fc2298d68812b025400ac27503da200400783e7029e038c4008257001e09d40f6922b0e020d0c0ad92a1002a09d40f6834a802b09d40ad92a128f6449494585ab002a4f7c69b86df064e06e43654257801e09d40f6862708d605ec8cf90090d5e095c0f58103019e51ec1388d3681c7038c9de409582ca053c02787510129038e0a7827503da0efc00780e307cd06867e18fef05363cc2071c0e3001e09d40f685eb29aa48ac380834302b60684950936708f60d2e80b853b0695038e007827503da038c12b83e78206033c1a5c4ab27bd095e380800f04ea07b42f594d506860d2c0ad92a128f609c49458d3681c717ac7b28627262e44740f6819108ca366c6b791db25360f8c1f381eb02f2258442c872d004a0f0407188eb04ad0d0e2f5940d0a763f0c7f784cb051e0a6c1418fd91e6244f47e8428d82d600d413a804f051a0d0c090842b077e467c0dc8c5e868705ac01a8343051a09d421a808d02a2187c2f18433037211dc8cf86b918ce17d46344477811a05442408da90c3e11da240cdb1093e36ba1a1c03504ea10d4146848102d50a360b58035029e137c2b385b909520d0c046816503720eec24d84a71fc60a34655845f2772078c624428d84ea46fc90881850c2a48347e381e3051a0c6c67243438686137a2dcc56709be05ac0a7803504ea10cc254919f275205943a8900d0b1f06e435c411f8372047a2bed5030cfd159e2b384de8ae3285494e8a128acf0d0c9de44df82d600d41df856704ea10ac8cf804f09be141422f857c89bf09d421a85eb23c215c413a84350c5610ac3c487b503d645fc00d814306ba451ca7684de8afb06e46454571870209d48cf842a8acf09d4215804f233e06e4647438183720e022a8c275024210ca17fc27505fd0dd60f183748367116491d416b96d600d413a820f036605ac31587ff0aa204842b39429161a023405b8f7f019e47d433b8b0a8acf154418881688aa3061c2a89429011a2d541ac8b668aa30c449cc41b382d61ffc31581b316262ae4090875b1462479ca14804924fa2c1c2e68165066a3fcc5798473033647a428581b11efe16342a08ba0836705aca14808d26d62d9a0b5c16b0365145e5b486e716a913269348fba83672c44046861f02ae06ca1e6c74126522db20d9cb6903662d9a0b5c3cd04ea040c0078729019e17ac3138b6916aa1b9c0b543cd96222da45b3922b079a2d2a204ce2b0dce38621bfce130972386217fd3df26d2540c8aa41d58da21bfa04ec5eb0c560b8c04e87ad03d505ae9988f78806b00d40dc803502d61e5c27394fd084e1ffca148033162105ae01a82ff29fa05ac58a8b130c4a1df43ad837f03aa) (ReplayFast.packedGroup 6 0xfbc0eb841d114e34443ae8409245e357c35685048e9712a43cb8801168214ac2a6473589522d043cb824710020af43f5842f0862379c6ab85050e6a068c2a6473589521cc65a08393a9da153215ec4a9191212a4a7e41a3a85e01fc03585970bd6189c47594d30e02068ca988131026a0e4c80b810f1b8e194432b82bd0b7a49843ec80568dd71cec375472f941e013c4f8472d9906013c5bf472b838a2daa394c1c516d11c9e5788d571a1d1c5e0dc8c94867b0cf464e4715838a2dc2387ca09037e2e221c3c0ab070d1bde31a8d268de306e465a457d96de1a345ac457b93022a3a144ca0505122e122b2c1bb1591047608e8a04870f15ec557411d837e2e1208cc1b9142504460888ebd1a85044608e811102323ae20edc0771309053e2cb857c8287076c562406b895201ac5ff87eb00d6050c25483ef051a1fe421794fd02ba32220a1c06b09522ffc2b284a900d6050c715841f1bcd050e3788247070e0e148bf85050aca12a403587eb07de0f1c71587b70f721fe42148b411c5a34440dc81510eb60cd464486131996053c0a146f1895201ac3768a6e8c93192427046ed838a2d02362c1c5164d1596254824700d61fac3cb88010aca0e1c1c2917f0d8a14145a0922f03721d746448145114d1baea1392168d8b01ac2548bfe8acb12a41238797100201ac3f58bff070e0e148bf850516821e5c9178d570eba07144f18a6103ae295a159d00905650bee241858c848f12a433b421b8b1255b2108c1c516cd076e5b78455166501ae0358078839353f45c14145a85e01fc8cf8ccb039205ec2428d470862076c355824704220bec804871f065e07bca16821a80d705143cb848f0dd6013c61586c1028a1e5c24788010fd60fbc03585890a5653b42188bf11846031435086c5027a245c5dd830b111210ec24c406b809e30ac55586c1028a1e5c24788010fd6304c03588a70dda308c2cb86270aca2fc4378930329811bc61c286e28ddb1d743cb804f07de1a943538bf1083a097a035c04f285e306c28c86210c66467c03592b317e2308c0c288ca8dd7057421746e58eba49ba371c7330e7645fc61146dd83962aaa36cc48f0d8f072c16c433d99460cf493d46c581de546223dc70d16b5051624786770fd6051403c85db0d661ed43dc87f9091e0fbc25d804f185e1d6c60985e917e2072c21f922d0f02280c48f8925123250bc8a3886d111250fc60d8c0909324a241858bbb1996229c0b9955b08f6081c07f8c228977107c0ae4145809e123c3f583ef0d661ed43fc86c1028a107c21484e7245653b4a7e92bd170650bc1f2c5db009e30246178c2318362fc431a875b0b22136421f922d123e2494461888902e61264453830f19962eea0a2c589020e149c027922b29da059495e85db179e30246178c230eb61cfc0a981451daa400425d83e48d83013c35fc5db0d77072c50146b3809e30b234dc69b155d1abe30d8f708d5b1ccc1c2917e8d37072c503468d966e2d445788b650d131324a2946878c42392a2fac5e10e7618742fa409582a20252342c45d10111a0630e94ae856b17a45fd82b528e115be0278a090d02281a2b6c56d0add1a060f28a848adb15b42e4926a8cff19fc0388075169919fe53d807713d513f65138ad682d7187439d85e109f900862f0816a803b0074010467b809e302233bce29009e30aa33ac505184519a684b8fd10b42427a09bc0a9026d196e7f685a121f9192e25984b50d01065e7988f750b423df2010c021032d02ee00080bb1d010a0681a8f7705024262158c541056118ee395944889db13b46564599a7ea11b69fb846d0b3114e629c90271df208c485c462f8f0634d2309cbbb009e353a16cca03009e29ba02ec05d05b104260848f21021a3afa308c607256102e605c8b088bb7013c55544ef99ae013c5ca40d389de516406994590bb5086633384b5060a08621c8c8970722276a301c60321f10a0e84a9033050643a2084c10902263b2210bc217042a193c004820085bb1f8416e95588c0740d414190988bef3e841418faa8bb71b743f245d9a7521d422e9ce531c8639ac33d8e6085932e641648bbe8b8b305460c87ed182d0b261048be48153004c005808e80af02a402b82c88b7f30ac61682cf8fda30ba165c27504d90b1e34486a880bb01747d582c71f49017616582ce805703f402e9168800b00ac0028fff0fe639ca2dcd06920ce16847e442d185a2260a2d5cc0318021fb4602405d80ba03f22b3ceb51d5e1684744446d88da0b341658fb88a930a3c87c45398a723b7c11990348a7308bc1168f028a43280c1898bba843312cc10c431594062eec18a8bfe8a270a7c175833689df0bac36d82a126010ac609982b1019d137e34692b8897f02cc609449f83862e0a24dca03181201cc55544818b423fca23dc5df0b890e9e35e83a688ef1b9c353445f8ac64b3a222cbb5176e15d45d9434b86962aa21c7cbb1071e2fa21f3c03928f10f56077848726e10f163048607090e47aa1dac5ef0a250e8e531807714390e4651f807714310e3e12d8d1087032e5c2a98b9886df3064607857518410d2e5568ab10aa62aba19ecc9d0ba6329a194c64b18f10bb625c8bea85cb0a047bf42d78daa523c164d15104e50ade3a09106856b300439d8658851306fc556427184e22df44f881cb152909c646c89ff0382)) (q (ReplayFast.packedGroup 6 0x20661580b1032a01ac1f78081028a123c2128417084630b40d18d75001e057432c873b03ae17143f685c10dce2fdc60781e58efe4ce47dd41d7891e19640e48c1917ee2ea43448c0e8393123c0eb41a3940227c450489f513fa1fb41ee9452828b0724040c06b275206541f2815d0102123c20b86590162065403583ef028a35d4167873b034605ac5fb8c0f24fe49a4a6441a382d630620a2c3ef1412020e3f6816a81030f943cb80b1032a01ac1f785ab0ade35d404081a301062fdc6148145181d020e0f28c2281030fbc05883e50f2e15bca1781950b56020c20e9279233e0202041c79708ed02060408083175102060408aa3056a2ec22b7c56f13fd16ae2d58bf887cb0f942128c2c87cb02c434384310852139c1f2854d8a9a2ffa1f2c2d900d635d495e942f07de0f945ff4687883e10c21cdc195182502c603593a9016108463cb839a83c719c471b40b183c602c410841e3985602c636e8107032a01ac1f781e301621e5c20d8425084e18ac8f3804902ca033c273808d24fa17742b981210166186c19a8aab24720c6c45d85fd031222941cf852e866b048439f83ef02a64d6479d84a703c21eec85f40b1816212ec0e286868163078c34385050dba041c0ca83ef006a105c21180cf01621c5439d874b0e4d02c60ca81070d0e1b741f780350846033c0f180b10a0a01843a7875b032a041c36e83ef006a108c067841700d6139c0e28b35066a06ec56384731f0e113c1db8b228d0f30bc97586dd011a078c3ad86dd07de1a1c0b58bd326a22aba343c61b020e065403583ef0846033c343874f8efa1cec3d28915117a3eec68b874b832a01ac059874a8d0f041c067868709cd078e36e819507de392c0f1874f08361094213828d0b82048405781c506360624595474f83c606543a781c516b11d3e0ca81e31c961d9c3f6874e8ecf06541f7816b0e9f07145ab41e3832a392c36e810700d61d3c3cb8425084e18ac1a484e702ca49f439f8aa71832301c0a986350eb601cc050817302de2f6c5c091bf0c2a0eec5c9920d0122078c765474f832a1d3c60c47638fda393a3aac58d0c851d3e0ca8e4b07de17140b58c168e971b9c7cd8f9928ea461239ac04f185d1a1e12f86868dbb07a4105cb4103d2082a363cde706da387a359c1890ce11ab637381031f311a1e08191ac8b57013c60b8c1518320794725459d8fe610c22a6c7f1185d06560358d4d0329132631980a088ef1fcc2d544318d6638aa1abccab195a1fb465742518bfe1ea20cac62900d609441ab8b67032a0d5c4f4419580d64ea40ca4247806e51dc9de423d8c5251320cac23d032a36741238357087d065611e808d06ae091c1f78431051a13240ca87ed0ac906561f7828d099211dc20d8194899318a403586410b9a476c23bc47709772da43f68b6a88ef0fbc21385c1024202bc18d8189166110c6123823d06ae1094218443f83762b0a218c43116d1090e3f68242886302344878b6a86af08f41238357038a36741d8c1b914210d5e1ab83b115110d5e123823d00d60fbc1ab8425084e0a342e093a9024202349dc81e3038a069c512435786ae091a1d8c1c5048d0e4e72e87ed1cbd0d5e03593a9047a07141f7808d02a24e0c01a841706ae17d454543258dee229a123caab185608f4314806b2256091c3cb841b084a109c1a484e723c24ea42e585cd011a30249c38c1b140606fc039863302a61cfc6178b8317e21d6c06d80a108e605cc0d888a7077618549068b9501221b24a1f8ee0848f08f412382bd940636741244247847a30b403583ef275202342df816b185d036e3ad80da847b1b0411dcb4105b21b04105c1c517fd07a602786dc834716ac15e8c0082bb187434341298bd21874094414589921a82094c15303d222dc16a40e38dce326a041cbe708ee30a2040c04f03ca2f7c5dc823d17461eac187919680f317a43ad82d50e7e082a035c0e3009e12a403c808100d612ec616406b810201e48cf8079010212a41238797100211fc071804f155617a403588a70eba020c5e789b311fa072c35e84e1140607a409587011845020e4538079010212a43cb880108fe1e3c0c883c701c6013c555806b07de10745d281cb140649e4094823b1775020603c80e3009e2aac12385e912ee25cc03580690fd62fc40a28c2d0f621ee43fc8c2f0eb610fc91687810396246448f8a03105a50bc8a38c1b181250fc26c808101060574453817b199646ec5dd80250e1a16740c681af064a185a0aec17326361bdc0c18bcf0b22052ca8b8c22828b038c0278bf100f22aac2548797100210bc218815d114e0514363415d8952091c3cb880100f2038c0278aab0eba1a9461181cb0e02280c2c481a280f301e4071c4a902ba19dc3f583ef1c562ffc3db87b90ff200d4716841f08521d6c6f38d1103121e0418e8613168206e464480e30a0a545c0a583931c324eac41a91b52336229c665854c87270fbc2548bff0fd6057471587f9006a19dc3db87b91c5a10a4688841f1bce06243c0875b063a184c5a081b91912038c1c9850481c71d6c2c8861f02a2038c70c93ab106a20e48da867123421f3470f85a50e0e03e4898837e81c718d4071891d0f9e10dc1d8854c82bb12a40ae8bfe857b30140ebc16b0cb1057615e84a90e6a057425482bd048e1cd43a5879710022d042f486250fd6) (ReplayFast.packedGroup 6 0xb6402c804f0dd9035e01b9249077d0206273873b0b82345c7dd91a11226246c627405981ae0164040800502d7003c123405997fe01ac0028081077e566402c411ba42a0efa06bcc2b02360204002803702d63674a3b80d9031e035c50389fd13f227c46d689fa81b31e5c21384e681af0204002803702d651dc6ce806b031e229c3ae81bd17e22e0c3058da101ae03645df831f183d06f60408bce831f02040b5811b032a01ac20c8b9d09ce170439e810304be176488c416b800a02040b5842f031e09c20b5c00500d605ac4ff94cb11ae1cba0b5c06b000a235c24f8bfe823730ac1cd819504ea033c0408005006e046c6ce947702d610cc2a893ed037a341c059894513e227ec12d83d0837b020403593a902ca18ac93e92bd091e196419a8aaa82d7046c1cd819504ea033c501806b000a5164383819504ea519412f8acb08ce020401b94771b3a02cc7c18b83114e05ac22b850d177505ae0de8c2d183603640b541bd8aee306a08dc2d917fe070c035800504ea02042158195086a18ac08d8b82834b12e42ef84d9037902060eb8081084a53f20d1c4b90c36068a040c06b034a35d49d4839b000a06541f7828d082e108c046825f185a02049cf85830c0e19142e5932a810330ac39d8c0918362fc425c85190aea1dfc04041a583ae0694129428d97fe532c0eb42518c6e30945568c1d1816164430d85e302de12e40a241d7970601ac00281d70c56190c12885830f0610a40438195234a499493a425180d6075c8f085c7083e00143c184290c56021c1ed84250736065413880cf0f2e139c8d28339062a1afc4ff838f01663d420ebc06b073600141288b831aea4ea46ce88d72b322ffc33b8c2d1846075c3ae88a684a32e0c0028d9d0d822ffa108c487078a16a432041e382e61d742d941d78fe6271435282ec82d7207c257855882bb013c64281b91675051628c84d90aea230444f852c8163177c35740818c42566c2964005832a01ac1f78081000a05140588d75001e0234030859102d6057431584250836109c024939f051a17042b98121016e055c0eb84b9269e22ec45f88a5107a44d40f1953283af391471b8df10c6a14640c487812a1618020aec15d000a2d9a0aec16b028a0204058800f011a16440ca806100d600140eb8e6f04223bb40dc88b5195650bc0ae83b91cb61acc70141d782d6065404081450162003c030808d00d635d400283ef082e108c0eb8d2e83c70624336942f1bf5075e05b815103ae12e40e9934f0bfa062445d8e09114a1b9c29941d782a216447218e451be21df40c481b92756324c41a942f03c505ae0ca80051c9902c600280b11511051604083ed000b02040ca806b07de05ac002862b028a106c21380490b824ea493e8573024202340309239117622940eb80b706b217f40c494c70a5d075e04681570e7e48e445f886706ea069c6704145810201ac0a0800503ae05ac040804f032a0cec716861f0b2201ac31591f5009e06545a08e1306fe169445a825103723224a1781450d8d094602783ef083e10a41a48de68173167c02781510171083e0278b3903721cb20ebc0b105b100161078b6b000a02040eb800f011a0db41f7819500d635d4107816b1ca201842b08fbb2342244c45d88a5116a22a425c873b02a209442e0842306621d440b28ffd099e4a3409e85790b060e4a128c6e704a2074a1b6c20f032a020400281d7001e0184046806b1aea05ac72b8e4716e212e40a885a5116a22ec45488a506da1d446d881650e7e06e47fe8cb5094e4a34a1785791cc50db61f78417084638341a4c5c1053706240e9420f810200140eb800f02d6083c14d87ed0eb602340358d751c7e36a490381a70d6e339a14dc7ed001e02340ca806100d635d41f7841708460a6c2e0420f832a1d8a0ebc0b1270605aa002c00502d70fbc040803502d610a43cb84e7083e1094058819500d6075c19d81410c5647d4107804f0692074c0c48de68693013c709433b809e38620ebc42505b1074e25c82ce82d70fbc0408035032a01ac0e9816b03ae105c2118d75001e023419d83490d1a1c9c37386ea8693003c0468d751bee355c2be433b801e02346ba84e71c8e395c70684b903122dc4167c1510b4a0ad689b93aa83af05ac19d808082d7074c1f781d7001e02340b581950102074c0eb806b07de00d4211841709ce003c030808d1aea393c14dc2b5285e0a6c5b442b59c7e2da42c88151269e22d4702836d1cb90a6e0a88717269e06e445f8c7f107a06249d541d783a60fbc040819500d6075c14d806b02810a6e3be81670bea52bc0a88915117a013c59d8fbb1aea2ce20ebc081009e38aa0e9c3ef010200d4058819500d6075c21180cf03a62a4c51c8a81016e1ab20e9c0b100d61a641f7816b016202041f7803503ae108c273819503a6033c03589ed02a20e1479e41d787de020402780b100d629d434c804f02d629ca040c0811855068e26c88de81030204058819500d60fbc0d18797084e18ac8f380490692139c93e93a90bba15cc0468a03273e1cfc6098c0918362aac25c8519250a054c4d7829b26b107263ad82d4834730bc975806b275202041f78c2f039230b20aed3a919790206040819500d64ea4617854d17fe1d6c2ed8c13179e4d446114145a3c217348dd862b0c864ea40c8878920b6218c8e786d30f79))) (q (q (ReplayFast.packedGroup 6 0x9e5e98bd10aa62f52009c3811735000e0518419095e10a425582272752004c001837b279e486c1f1927d289a190c13282a101221b24082825304ce13340cf8ec51e4a0434260401386f20a7c1f14003804e10a425582270146106400193f728060854a2c80090026094c13384cd0736032c89580288007009c21484ab2752023411380a3083200bc129800304cf0d5c0dc82ce800700a4895927d00064d0c26682a1073500a6364938d0d9606ec2604003a75209d493886c9076a49f42f78101268619141508029000500be01384290956089c2578361014610641e38275091e1f243c7944d254e1f941f7862924364d0c2e5876522fa0a84a50864508be44ec32386c9005e0a94153810904ce104c43e88d50fed0a9e36483cd02361052152c6c9140604240f582678f361e74822911304623c5a017c99d099a40543cf839b03d5009e21484ab2752023425784192a1e028c13a822301124fbc569912b076a49f42f78ac100fe181c90d93430c8a0fbc8be837904ce5284a4c80270d2e0a940018357059e06e40df93831409000e017800314860e6c2404003800607aa152d1f7254d07e691586290d92222c1c5837903ee07e48bf84fb07c6134c15382a50a9d10a620c80a3095a1ff411b87eb098210a426fc1c5087d10a6615842909932aac6168bbb085e229a260c8a713d229045458443151912be05183c0805f41ec8068fbd221e00bc7cd44a98ca60d6a21ac9df13de276c22c843511b5129e4ef89ef13b62a1422c8552893f0c8c130841902ee0de404682bb0c3a1b8423644778eb626ea236c75b0efa1fb439d8a2e88b705d422d91d52401110e8308459086b4cbc91d440382ea100c90044339576116455b442fa0c21164436891f24bd10ae22e8bac884b103c00a441f8bd21a120c9c38907160de490d85ac8037007c009800b0036064a10cc0e5280252da0fdc0eb01ce50b40fd94f082ef0c8c10c40a3834e17ac8f381a7133634840d38701001e10944c883bd0776106488e83e304c2099c20f80a308560a22051c419223a0f8c1308267083e13ec2f58f65001e189c19681911b36258c8ed8d6f0f2205e40bb938923a6028c0f893952862138a215c00f085210ac5bd8a9f037e27ea215c1eb0e7a1df455585e9235e202422c8b7688531c3c5584425834e50a4690832d08323a3420c8991077a0eec0d3911d07c60984133841f002a103c007842396d20714545441f8bd63d9431384192a1e0cb43c787fd083e1f9495392db0e3e18ec8fb8627001e4ec4a8184e2883f4dbc4279354883b53740b0441b81f6375a10cc00508c609847a794ab06fa0dec1bc85ad0b6a0aec15c85ed048d064ea87819281e701fc0798218882f1adc6f7426385860afc0fc8262882b0ef436541e7800a079a10cc65504310fbe002841487cf343490b8ae287cb09d406743dd94a6293c4878a5087b711bc1594243948a297452d824314bd0f5e52e8a5b0e0a297a101c03d04050f363928148878b4b84a5487be87731854304920d17da4eb425487c4872f0e5c5288401148d0e5e2078396873706740cf8f3c872f0f5c54942418b961d848c14177aa1e06440bb88ed04ca09021acc1d106b1090e39e824287272dc42078b16871f11642258b36870b52ec1344375800a53ea1b6c60923ad0bb623f82ec86bb013c208835c80bb11b402e435d87fa37aa1accb0115b227b49198b228693082422c905885c30b84548433b96de113c5904335913a1662176c8a10c924412170ca692336296a167c4bb16cd06962ba81a4816b148c05a42ad8b3e0f3214dc78108850a36247859c834715d40d142718fda17d202cc2a100b109b600282ac818f0014063412382460f9a134c005072d091e2a284de841f0014aae41e588361302017c2e1005d03d607c807f01e9077e3c9826883af06241fe831c83a34fd410a8179245106563908b6b15fa2b545ad870d0d99029e31888dd28d209b41359407014e153c328800b06ba134a0b5c91d254904deaba826b280e04da0aec45916310486227845315e903660278b8281a7176c5a040b986be358a052cfdf21921684868409f83be07742c9899e813b4c0c48d40818dce18843d4406b8e661cec052808c80b3027c069400581720164002819500d60574007808d010218ac3c184250836109c9f681d101b2021c9cf926502ca04849d987bd02ae02748e7869326ca1c7a040c00501720574040816a81331d7404c4081817201640028d9d007e075c05c8423082e01640ae819500d600141f7800f011a01846ba8d9d010213b437381e5037231ec14d8c9083cb1cec59881e5169505163ae814483af02e402c80051b3a065464d81b916a9063e25c8e3e82bb02e402c80050283367406bc14101ae2b0a0a0c1bb023706e44f440d7838a284205cc11b00b200140a0819500d6063c9d4850501ae05741df862b23ea083c05c8037009e52d43838d010c86160c64381b91679046e0a0842f000a01ac08d414182820fb402c414180b2050402781c383722d020a0c05900d6050402c804f031e32240358d75000a0f54acc942f00b206541f781c30f2e18ac3c1842923c6021c27385cd24ca46ec3de85250e66416c0c281d7009e2d041bf82ce83af013c59d8dbd1c2e06f470741c3809e38ac5a088a71c3e384c39d81bd82a21d740b984c8831f) (ReplayFast.packedGroup 6 0x9841f18323014612b43f5801b076e272c1d683a90e0e0c0c7d4802b006200ec08e8357267900ee046803b0e1e0d5c0aa4031811a00c401d8aad06ae2c4a01dc5e1129900ae2cb85eb0e02158c015403195620e4c00a401b8006118c1918419095a1fac009826107c60cfc05183c1003600c4280811f170a116c5f1403182ee023420c846304c20f8c19184ad0fd6127c07081bf038a2e22017c30706061aac367806528021c6c89f80e48037028c1e084630646106425687eb04c20f8c19f801b158a2dbc22d8b2080371064231826107c6127c56489ef03762ac2009c00308c61064130832309aa028c6ce878f0ffa0aac18f9191254e1f9400d83c100fe1d84389830503ce08648d940038006476c0bc8d6f08321194a878d9d233e028c1e3802f044e12b43f583c10062003c078942d24c202340fb80130586187c370803b19ce3394666922e80772b6456b846d15b500c6001802f044e367405183c715aa00ec046801319ca08fc113803b011a243c018403ba33e028c23284190782476c2e681910e0231540c980cb02f900c60518d9d044900be00191db02f217346cd84650146467c0e88d9d083200bc255833127521904322808d24364d0c8e9814705420a7c23a858101220f04364837b1dca00c401d808501be1f2c2bd93831aca24f40388eea81bf47f4266839b17ca11645df40859526071461a403b92f202340d5873b28d6061c9c140318d920b3c5b384cd00620e6c55740318e7612ec3649014805f000c8ed81790b9a366c06a8d6f08321194a8780a3233e07446ce84ad0fd60f040178031001e50bc078942d23b249840fb82c322de517c4458069010a00ec2e982691e4e0cfc5f282c9155e50fca054031805e000c8cf80a308ca106425687eb1b3a00c41ac84c1038a30b2018ca930e2a30d2017c003233e028c2328419095a0f043f591db02f217346b7950f03a2366c6ce802f0062003ca1780f1285a476493081f7058645bc445812b010a00ec4b78f27088a0dbc22181ab17c500c60178003233e028c2328419095a0f043f591db02f217346cd81d10322037c018817d03562624221876b17c505f6313817c835702340a684c8806300bc0018d9d00622a440e28c3280631064051800308ca366c8cf81d123b617340bc84ad0782037c01787eb0bae36740d586050c4e18e49a1808d08ea1cec01880e10ad2457c0e2902b181e1aa426e41ab805e1064051800308ca366c8cf81d123b617340bc84ad0782037c3f58d9d032205f404680e1030f071461740e194124d4c917403198324c2c6e5402f8006467c051846503a23674018942f005d00c6018800308ca106425687eb23b605b4051919f03a2367421a810d01c22bfc1a48b2081c300c40018465083212b48ed81790bae366c07086050c4e18e49a1808d08ea1cec2f094570ad1038620c80a3000611946cd919f03a2476c2e681790782037c018819102fa02340708afc82fb064c34184e281c3093c2a940dfa9aa48ac23a953f07c60dec0fc4031800636745b540078eb61fb49964003814610641e3800306620924003800f011a004c0188255011a06e4672890f189100c656c800f00620edc1ab8acc8063003c046803102f9004e5c58012800f001c20c800306620924007808d01be11841db84ad0fd603840c386f115de054430f875b0b1e4aea0c3c08d06ae05540a6899682ab06e463440e18ea230b40b2861d185e03845bc81c9170903860708bd1177a054c3a0845d1fed038630e875b0aa60b541b840df8006003c046800708320cc412480df043a05442f1859101c218d40dc814d0be231bc62e875f20c2110c435886f0fd61af441888951aea16940c184e9192505363ad8df281c306e46398cb31b261d7491786b70fd635d464b40df985a003c04680df01c22dec5bb842f17090386007808d18561df439d87ed0aa646bc21540df98662f045c48be72aaa21a447d8104800f000c007808d08320cc4124834b0c3e001c23083b7095a1fac00a839304ce037458a8b6d055a055c3ad92ba81bb02341ab8af3054a2c4a003c00308320cc4124800f011a07ac0018419066209241a5800f011a164431b8187000e2c045b88b2316da53cc22b955526ba1784437886d1082225448f81ab09ae03540708b5d0b0615b42b587070c0a468c3e840078006106419882490696003c0468007121e2c8457f82cf0805001e0c386370b222dbc581895b12b22c949a2873b0bc2115c918817510d621bc4348871118a1af442088fb243206ac7d393e102aa053407080df01ba1ad4003434b801e2a5454d8ab108ba0d2a152c45d0aa5092623387fd0959000e1528249038a0924152800323220edc0dc8a170ae22832124c2a5000646441db824913f2281450489f1140e107c4fb42a5800646441db8aab04ca0b3c152801486af02340b292e484cb27bc4f689eb04ca0a9e3f68034854b06ec133cab9081e2b1a132c9dd081e27b20f5cac9086602aa0cac9ed094e27aa0becad715b6154c56c410d86262bf2082cdb50b7e4c22065c53b02f900be0ca88a68007028c001843708ce128c9d4808d005e00a40e284a32752023421b81bb01572b245638553158900be1a58013005e07ac0df8b890aa62e12017ca0713f627dc502842f141100a601481b90156285c4878a12805327bc4f6855313d5)) (q (ReplayFast.packedGroup 6 0x2ae0018013022200c40498a67080200143f584a30156046c50880dd13d6296c49c893b05c2113c0b982b3123e42d40fb886d20660884aad40dd802610040028083011a17ac3138c55096227a406e892b0566002c0fb80e78906107206ec44f233605cc99280f1216902ae5488a5f127e25044f7875d245e0274046873322fe057c0dc82b3142d024e3128005012602ac20080350fd64ea413684ad011a10dc06e8553037631bc63286b91cda4c4c0ab85bb26e903760dd8c7318d2219465940ab800a039c9d4826d095a023421b80ab0aa606ec63e40ab83763202049c0050146100401a87eb275212b404687511b1210dc12183dd06824b8c04990dc8147291c5368a69081e0a9a018c0130222000c05183b7020e100401a87eb023a048c0e28401006a1fac002812b086e4ea4046803101ba02aa095c1410fda050c0958afe82832b24581845102570c4c85a41238232099208ec00504ad046608e87ed023104760dc8a16820f001407393a9095a02341ab84371afa154c6bd40e78fd6047400a40a38222004c002821f0006028c07381230802041c21b848927520c4c19a808d20ae07141048b250e0a2c82091c107086e4ea404681c5021b2cdc2a98b3281cf028c0738005043e047c2008107086e12249d48335011a06540a883d70412415c7e48389279e4044116923f1dd1028e00287eb0946028c20084c1114e071408690b502420e3c58140a38946047c05181c51631028e08f81c5043e2bdc59b810d08b2028a08fc9e114aa29b4534842f147904762078d788223050400940f5838a06ec55e40e7843e0f02009c00300261284255832301c216fc61580e12752023410f825301ce0edc07a869f01ca41bc0888bc104122f9a073d3a9000a087c3a88165277a484493e86c9012250fc78a900721fe445c0c080e728a9004e00980e10b7d026e10f802789ea0f02009c09b002609b4083843708e230bc9d4808d0512154c61640138136009c1db821f000614840708107086e12249d48013011a417c1048be317ce04462a982c8820f001425640f597e62a845fa8bf7175e10bc5eb40e19b3a094a04dc0270006128c3fe809b17e230bc61680e1185503c648f8229073903861db8253114e113c8cd8553123e0234464886d0c4e315496384b101c24c9c99286e50dc60e249e240e192862a9426383da81bf11542278b7a81371ff425183b7043e148407080df01d603c45df82c9013503c61db80f117c62ef42218aac81e30edc26440eb8036114c5d640df843e2f9c06f8bc0804f000c075800501e250641368005275212b40468751086e11c401380f517ea30c45f28449170d03d65f883fb056d03c6616800301d61ff45f88c2f18562f3c1fd80050e7a020c04685eb0c4e3d9498b8a03155606fc23b8b8311fa0f6c8d59321270a03b6a3087a281d7001429080eb2182039c61640eb89461ff46168521000a2fc407390b5185e114c5dd40e797e20fec5e740e580362eb42298be681c3087c5d78bd701bf006c05140cb8f3a3c5a051c2090137416444e93f727ea41fc86182df1f6101865f28bd707f62f0a009c89d27ee4fd400990888037006c225845917ed006e5d7844f1781004e86a82df1f65000e00180130662106400d84610055006e00d809b00061e24051841907820df48fc8c451729006e04d87330006004c19881070f1251943cb80a308320f1c13a848f07820d843a4838d06fa0e2c0468f4f00362964374862b228e4e7cac784ad23ce190c36486e10dde10dc2e385dd0ae6015c15c8131111614e4103841310f621f442188d5019601840ce85a7116a22ec35e8869114a23f406f80e10fea0cf40dc8aff16424d7491840e1914e1b949f08b4a81bf4e347e3822f1fc5032e0e681cf019636d4a1f807d0eea23dc37240cb97c63054619875f04a1026e001809b09464e5a04dc00300260cc420c802b8ffe12b2009c0030f12106401583b70136128425583ef14b2004c8be874707c6504457d409b80560edc00180a3083218ac3ff8a3114b247441c6837d07163d3c8f3864324fa141c11182372a7214e410a93f501ca0444501802f833e06743928f2d04663aea015c003083212bc230802b0956004c31594292b1e1bd4151875306aa0f8a015c4af08c21064256801b8ffe000a009c41923a252143df40038832000c23184d5055e098419183e301be000c191841904c2118c1f1801b06f20ae405184d500260edc15d802f01360d4401586cf019603d407c80c728fe1c6a065c0a3046e1064001846304c20f8c19182af09aa032c06fc24918da037c1a883790cf2066415c82bb2a3a50b436786ab01da1c6a06fc41900060c8c124846304c231b41f184d5014612bc4e5835307520c0c7d480eb03f6039ca16954329e24f9c101821a81971064001846304c20f8c19180a30026006c1db835106f20ae415d802f0136048c01585c3289500ae130847928b651fc06382128037006c00984190006118c13083e30646028c1e0919f13960eb41d4870706063ea4015808d019612b2032c2cf00c9032e3f58065010a15ec03c933e810b1bc461a4065955e2db45b8936b1629006e00980030646098420c84d508c6028c00d919f0322366c1e081df1ade4dfc07a8661018e51fc38d8478807736ac1ab8c2e80632c5c1ab8ab08037004c20c800308c6) (ReplayFast.packedGroup 6 0x2340328da7000a0fe41ab801503721fac08e8cb08077035c03083c10472003c0b2808d000a00ec3ff91e70092047428381b9010a318a01dc00f011a05440b280050ea203746d4808d029a00ea06ec3f90e7e3fc206bc061001e02341e0823902ca001403291e70092141c588808587f2055c9dc8fd9045e3fb2032c2cf00ca100401a406198560f0400781651556003c0468239000a018431587ff00560c448f38049228e4e7c7738469075e141ca1f8721010a054c5e740859fba3fec7e582d12005018611c800f011a1d442df80850d9250fc0308bd30e7e054c8024085847216fc007808d1aea451c2518619242201845e981c9010901863bf8bcf07f61012019c6b71c8100c61d388fc805f004c007808d000600bc5f88e030c3e0edc0078003006218ac3ff831123ce01248a3939f0a0e105c0198b3102a206e403087332726498a030c7ff0c564e7c03f91e70092141c2e685cb0b92001419880030f7e0db43e0878518f609b40d7872127ea049c358948b224500ce00287ff1dce18ac2f0861f076e1644ac3820f290e0e34370803302a20182018c3b7000600c4055c0ab082e035c4538d931c09035e59b890f166902ae6ba87eb1662054445393771c0900c61db80031b3a1ff46ba803080c32af458c8b2b073e2ca4596863702ea0512018c417166206e463f8d9318d500be009800f011a0014198800300620f040b28239005e18ac3ff831123ce01248a3811d1dce141c0308033082e4f5c365406185a60bba019cffb073e06e4194402f801e00140178e0906ae35ea017c00f005e0014702808d06ae05346be403180062fc2014d20f27c1004e00981a72852004c0d387011a4226441de83bb006600a4001803100c20fe44cd801481372c8c59087ed164901866dd8b191b724a746db40338026069ca148013034e1c046908991077a00a4001803100660fe44cd803480670e6401793a90fd600540e28396805f037459a40138052004c56a81c5144900a601481a7077600bc4fd942907762a7c5f185e912ca000c5eb8967034e1c0431385eb1a420cb44c883bd000a2f9403080310e7a2f9c6da81bf10121fb44dd8b7b01d623f415991ab03e24c84076402f8052069ca148029034e1c0431385eb1a4226441de83bb000a000c88e8f65262e2fc4017803113360d0498d8c3518660fec39e937b0bd21d742db90d717124c7c47e801b0c4221841598c19234e052c26540318bd6189c98b8f650b2e00146ce87fd006e1f8c3f2824102b655fc30b86d70abe14d48fb853703e64cca017c341000a2ab45578dad07f62a5486b8d9d27fd00a65ca80138062004c014802f013607145b383b7114e1ffc315821f0156113c0dd8ac323ce012493e850704462d2c35b8075006502ae0018b3081372a240098029076e00c401788a713d217a43ad87ff0c56087c0b991e7009250a493e85730a0e02341118a790d6e01dc922896b14fa15fc541402f802600a4018809b038a004c014802f16d5026e0178a8c8063004c01480030062280c5558bf1185601c43ff862b076e087c0df88a71706113c8f3804924fa141c111943f00673c34250847306263bea018c013005230bc017c7ff0c560edc10f921d27da340c10784a124fa0e2ca9c40298052004c213821f000600bc25084ab064618ac8f38049285249f4283808d02ca0244018867f1856380c019930d162500ce1fc81571da100c610f8091006200cc04d80930f8e34fc32f84531fe9024e0ab8092813718346d5809387f24ee476882311fd900ce019875b082e481c6bc4033815629b2018c21f012250fc5558bcf140601c40a98ed2805f004c018802f0ffe087c1e0811d006606ec0e28ac480671ffc10f83c1023a284c0dc89ea805f087c1e080130ffe04740188427000600bc0198169021500ce10f83c107f21ffc315821f285212b493e808d075e4ee40f09538805f1ffc315821f0782479c0249429095a49f4283808d02ca0ebc048953903c20f1401793b91af100c610f83c100261ffc08e82528053004c3fd809a8027087c0018013005212842558323012600cc1db83871b3a1a7c0188a8b038a2dc45918b01059e04848854033a752026c04680051c0a01940e28a8f14a24e0c1fc80328127004c01484ab2752023419184a1000a000c04983b701ae367407380f5038a100416790ef06764d146ad40f5832a2a340a68a8881cf047c0e28b37021a057457b40a3876227a2049c21f002600a404980030956028c2008035275202340028357059e07141ee40a3a752023400280dd06ae05446bd80071af9024e2558026806300c45354029802600a42114031838a2cd2014c11100260014001803100520edc2348093014610047468034814711a400280a30959037698a8425160d028e1db87eb002a103c0e28b06812709940518401006a1fac08e8118805300c400981110052039c049826d038a159420093a9011a020c0d04093805203d45b38013022200c400180930052039c20080f5094610fc5b5808312a6255404680dd056503d60e2801281e3113c85a40e78052000c009803101ce09b407a40e78052004c0e28003002604440188093005203d405584a31666251c4a482b301ba243c04640dd83ee002c00285eb0c4e039a055c1c5166d00a60098111006202ac1368005275212b404684370051)))) (q (q (q (ReplayFast.packedGroup 6 0x31b400c841b0116192c21682fd05ee008c76c897d009e257a011c0050022007c00180150ffe032409f40199ace000c00a812b011601fc00886630046007c32e86550032001431587ff273e28c4321850b02c60324a04857f131a1c7409f86ff066e044411a82db073625da09fc13f0b35005e03f86670cd612cc32a851f227e0c1400b412b92ee04ac315882a8257013c4d4408b811626d43188011003e25dc02789a9000620ac63680c90255051603f862b000a149c00886630cce007c32a8003273e1bfc06687bf21160212045c5270fd601fc2588011003e00644e1862b0c7a26c425c8977009e26a40018015273e033405b89370116347c4aa41439252013c4964141892e081209fc43d2a763dba09ec6fd19b9021600a8663003e00dc9ef808504dd04e61b382bf002904ae03f84b1096a536a08cc1191ab2422414390d2823f037c00a4037858234dc00acba50b8204ac83c8d31002a10946794015a0f200540958ba5009e3444ab3804f1a221ff40028d310b821d4409f91070372103c56f4015a0f204ac5d285c11a6200dc00a8425027a1004625919f19dd00de08f812b174a013c6888037027251dc6264139974a013c6ce8d10823f04ac5d2804f1a220e6483c813d027241e45d2804f1a2204ac1cc813d0282170404c811e82833674625413d9a62170400a84250802050467a412b82562e94697813d0283013c688814115c233e40a187590eb634143fe94508287139c08f85c1245d050608f84e70e7617842e0875d0ee605043ae804f023e345c2f0859109ce34442e088fb11fa46d435e92011bba3eec1f39217156a1c1c57291db286205b46c78ae68283013c08f8d1709ce34440a088fd0d7a3eec1f3921715ca08f457841418eba139c08f873b0bc217043b9413d823e167c27385c124aa569209ccd9d18ad04ae5d2804f076e3442091c005049104863fe8d4c823f047c090800f1bb1048651a8aeb038a2e9208fc11f009e2e8a08fc08d1a2104666ac8279052642c2088d5930222411c1439024822309fc14c90b0821b37a40278bf28217269c0278972820f0a1c7cf410584f203ee79585a11eb103d614882851f9a168484040ed97e20fdc5e740e7a062501c7b440e5a7be501c21040dfa7be463421040d7a29e0e52063c90b05e5021617582e90d39006e072801b17ad0196453931b17e101868a3860501d901560c78e4e80a311ec57e403b8c56012493e858c806306e45884017802e03ec2c3402f8fd61ff400a4013a7062a22001c0130006003c0d34003805e33940178013001e0234002833100062b545ca8151006218ac3ff802b0622451c9cf81b90066367408e8473199a338466d934f116a46d467192a519d100ce6208c3f0d960d3c6214031802600bc0018b9515aa06e4007808d006235d40198ce7029a33a2019cd9d0472311c36580d680631fac6ab8ce6800700bc0018cd2805f004c007808d005e00ec018806502a200cc0c483b7000a0cc4028862b0ffe00ac1888061228e4e7c0dc8e4d114e05cc0ed8c931c8a38dc23987810ebe0dac0b5405180ca178c0a8803303120edc0028331018e015406f8051095a06e472680e71bb639d43af808481cf05440c4861f0b221dfc71e81db269e17c40b988b5285e19c46e74051876e0cc43f584a31cde001402840df9b3a06e465540c782a206241db800f000a0cc46ba914724561fac25187fd0c0a03b406380511bb639d40738e6080a305447388051114d031e7298dc91caa01463bf8401089e01441c48fe680cb2d9c019c189076e16442f080330c561ffc188804900c2451c9cf8573011e06e403280c70d6e4912063c8a70b22178403287ff0c564e7c8a38005066200ac06387811c6a32441b5847310d64182063c62b228e3902032c62b228e0c4471888a700ee0c44315914729ae479c02485070ae617343ff939f000a0cc401580030eba05cc03284f904da3262047c61f16aa2d2c0e38b5a810b16440b9808503b6391c64a8781285e11cc71c906106d621aa042ce33193e01dca1781831c92363c4144033810a05441db833101be03ac0198055114e05cc72781db1c7d01560028589018a04e409e80551ea6023c0fb80c718a63c9a019c14d0066035a075c00f1aea451c91587eb0c0a03b44538d5701d6393a076c58b1dde091496840eb9aae06247398e5d01cf1e0412c40df82a236743fe8d751a9a06e436580d718e2327c64a80dd82e6076a06bcd93114d02161db8085059e4d146ad8b68810b1ff46ba8d4d16d2229c39d8b4b00522d52018cc2b00760edc0178013001e02342c885e1006218ac3ff8049228e4e7c2b9943f155601846da88a702e6302403b807d89f2306a032c437091a122439091bb04120e9443488fb0eea1ccc3df836d0dde06bc13993f520a241cc166905c80c3479c02485070b8e1ffc31583b7000a0cc400193ed0f06083c681948707160b5c4458131057100a60148fba806330b455580310b7e36d4007808d0c3a1cec3bf8105138a23f425b91ab0f421b84030943f0a9630bc2a9932701be50bc03e40619556003c04691470c1230bc2a981ab1ae2037a018c00f011a1ff46ba8d4d287e30b439d88a71826302401892ec807700bc009800f011a0cc41e0823900c200ec032862b0ffe0c440249147023a15cc5b381b90d96324c9228c9c80cb) (ReplayFast.packedGroup 6 0x30b4094861d0e7611b45e790cf0dc20e2c0aa40318052053400781a7011a16440018015061a2eec6158aab28e630241af875b00ee2e0c0b7802f009216fc616861d00420a4c236402f8ae6160c03e4029801e069c04680050006005401491e700920c4401585ef0ae6160c0178055037200c418684731922326c365924480630014014802b001e023418887ff23ce17bc0d386c90092160c017805503720544001801500be00c464d94d714620d7c7ee899301cd00c604681b902a2000c00a80b70172102c1fe8031076e229c0b981db1bde1194648405f9c9a38f472d80b700ee02c202ac08f16cd00ce5b581b9195d00be00280290056003c3ff91e70bde0c440248583034e0234001801515aa05440dc803314620d7c08e8473026e017c6708ce919b64d3c45a887311520a6c2ab8cd0805300a4017800f034e339a017c029005e2da201ec70d034900be0178d75000a003c0468151007a00a40d38054805f003c046803d005e00a400781a7010600140a88055000600540a084a31cde36a41db88a701d606e40558cad24f21a7c1a48d648107000c00a830d1aca0d7c10e40558006040c00a86c9010205548a7899300aa3fea040ce6f0d6e38fa01ec02916d200446a684a3001e069c91580050166020404d80a9010616240028003002a030c26292a3007a4da479382f9236d026e008821b0107498410e408180223534251800f034e48ac3648589000a02cc0018015132605949e7837b1ea60edc10d85390276222c93081b907fa21641f18c7e805f39cc014c00f011a000c00a84110106026c01780dd0e7602043068151076e2c945ac86e70d4e1fac6ba802916a1020639d8003002a486445f91a1107a244c0408e5081bb003c0d3808d000a000c00a8b6f1caa05440dc80b719660d7c6b5830d01733f6468e8f62805f35343f5802f076e058a04dc00f034e33a2040c411275617fc040408380060054208800f034e02340418ce5001e023405c87eb000a000c00a84110106026c1db811d06ae265c589409b8fd635346ba8003002a104404180dd013637246e281b900ee02dc63780b1285e373a06ec7eb1a9a35d400180150822020c5b38e3d1c9a054406e40b9801e069c0a183b700060054208808319ca000c00a84110106229c5b381b9088602e4655416396d6229c739930b1ce105760ae904104fe42aa0aec299050e40820adc0b72695055e20b8e0282ab055481a8549217105560aa828b053243320aad041052640b20a6c21f287e30aa0a3c2791db5051600183aa80bf4fbc02f414380060054208803481cb000c0728014802f0d8400b414186c2102c017413d827a09fc172413da0720a147a640e381c632b2095d0e11be904464f280af097d03ce00291c481c30aec21080148167000c00a866503ba076432b86fd0841018e01880b3179d00c60318b110062318c00180152752367c070862b009228c493e8d791b222f3c1fe818903a607146c640e1800600546d48d9f162203246d58bcf06c610441388da6819300c46318d9d00c500c60188bce8167013c6c28003002a1ffc01784111b51022e3278d98810b001423f91b080ff00440ee930680bf085424e821700be124c2108541027501a614b902080c736140278bce80af30ac2f58483155600445018973057a30bc0df8b8329aa48ac1ed8c1b1812036c5dd401f803e4c9c0708c2e803f30b40b985e90e661cf439d8bcf1846001400f8bff000600541ff800f0dc6280c0a580231826130c24d81831022241c92583bd287d008e29380b30dce040c0678f78803f1cec611873302e617a424786e3202e052c25b81cb003e1c0450181830b0616242c5882f1836304c6968c08803f00445ff94cb1706072c501942f1836001421c875d073225cc034801f08620ddc3528bcf1846165c2f594ed29a6189c38093a9182612f460488010c4201dc5ca869500461ccc371901711f2057c977864f0ca249843ee87d900c6015c07f8133006d008e44285b6803f1e5c31591471812007c61787f9010e083c9d48d4d0e0e1ccc61185a31825007e26c807700da05cc2f4919b26324c9499386f7123e248433984f30b2217e42ca886d115e1d0c2aa86e511e61c348ad86a28033113c0b9875d2336247c43683a1067e4c645e78005124a222499387330732052c134801907862ffc1c2824b002a0fc418c8a03030245fc3718c2d0e6e18ac7809147104d0066993817326322f3c99283bd287e1b8c2f791e71859004600c8010802f102c01a40119ace004400186630caa1c0c9e68017096200146a580848023000c00b8011003e008c00780c88047005c33186550c5a04f200ccdd5002f358400b80191391005e011808b002e26d400c807f0cc6195431489d10afe1bf4001820c802f005c079808b0cce195400c874d0cc6268c37d80030ffa261c88c40f3811603cc4da80178032151c00b8d9d135103ce00c86630caa03cc08880030dfa2742088c9b9136d03ce3f489aa811726a432a80190a4e198c37d80050cce1d3403f8011096a12cc00f8003002a261c880808b04de42bc13c828521a23e5c9e980cc8117195400c85270cc61bec335808b01e631b2045c0030a4e001432a80112b0a0504042402380323c3c4e3401992ee006403f80230afe04ac6368143125e1ffc0a24019837600644bf40238256)) (q (ReplayFast.packedGroup 6 0x2a2428281510eb63fcc18e93d114824a8404d80f5214101160318045037601ac3ff872880d7000c00a83fd015e001c0028f7f019e44ac1a18f0b00d62da40398e3e80d7000c00a83fd000a001c0578f7f019e44ac1a18f0b0c520b8c3c383e10a0a53fc8508ff304b6054457e8ac3169611bc1de83b700ea03ec5674045838a2cc2017c003002a005c0318083000e00bc4f48a6700d6284454491db0b9a000c0c88465000e2a3400a84110f2e023c04686272752053c0018015000a12ac0c98c55023e01149ef406b800e046a017c4df0e561df40038005000600542088797004618940e2895316622d5423283b71b36476c91580d50b9a2d9c9ae8b4b29aa17945ad89a5005e01f41de806b022a2b52041c08309be001c05140838006005400b806301e20edc453818900060054208800712662a3422783092476290448e80832356514c1f98a8900d629f2078c003002a005c03183b7114e062420880f108e60c2439540f18006005400b8063077a001420883b7114e03ec25581c515aa2dac18b80f081f743bc0e2844f16d503d60018015027e04f4193800881d715fc2c28c1b01b63022073d0b70cd209f47ab90f281bb069c05cc27503d902ce04a8119210e1db414390d08163278456880751651026ea4683d8812f19fc27e4095812a026c866409584f20a4c8554071811a025405882910526006e7c48f970b423ce2005c369017242dc0cb827b1fa2168484b4009800623a400180710012000c04b80050016523400d40b1814a0a747b340978166001404b837924361ffc8e840978166025c002800303fe07f41dc8653001a0d6c4ca40098166001400180090f120f8c1f48379077100260018009001601c63ff838280130014004801b8ffe1efa004c003000a264c8a78301011a02cc04b8797002a1a3c9d68be104024fe41bc8009003612ac058401b8602023490e8005000612b41b6801b21ca159c31591e70092001c368927d0b9a141c0d886ff0afe03f4084834d0d9605244f8401b8006005400d80711ebe3cec7c280dd1d8501c60cf82851fae3bdc854909303020f24550401b811a000c00a8071033e0a1407385a11fa63b347e7801b02260f2419589fc81cf428c84683c917e101c604680fb00e23cd47c08ec101bb06740c083cb154101c604680030b423cf47978ebb1e660f2406e8f370eda13c46728b331be201c4287858b14d103763649175019b44ac37f40b3800600144c9914f0f2e005425184a119ee0e0c1c583790016010c18087bf011a02cca4680b186d202c405cc0f5020a3d9a059c00308c646dc0f240b186d242dc0cb90d904f63f4484b819b0e6d02ae848828701560f24847822b209502ae055822b209d02ae88490a5050e439a04dc2872105022609880890199025e1db800500061ffc67b4095a16e065c14a8fef21e61684880408f82a209c2008c01104c5020e00883da80fb004415940618022025a02fc0110d29015600885d080a3004497d403f802223b201ec011111d00ce00892608063004428a402980221c42012c01123ed00860088024800f003c002808d00520cac1998031000e0154010802f02a200f40198e351cbe338c03b86c91cb609c435b8e5d1e0604d4024403380520ccc01f8ce900aa390401e8031001e02341958007004200bc0a880050d9200cc73887970e761adc87e87571fd900fe01e8031001e0234014832b000e008401781510e1a00cc1388d62807b000c00a803107fa1044007808d00520cac0038021005e054402a861f066600cc71a8e5f1cba396c6718df90d6e18ac3ff875b23a21ccc93140338062003c04680290656001c010802f02a2015419980330e1a39046748e731ce21adc188834f1ca100ce6a88d63197e359435b8311069e3552017c05116d5008602a80290656001c39080310666003c0468003002a00bc20886c900662b545b48b671696012435b8133004100ce19986c900060054208800f000a00f402483110ffe3b9c0998033004100f63648ce71c7e020403b8021025e3c4a017c05500520cac003872100620ccc007808d000a1b2487d803d005e3dec099812f21ee3c1c2798e41169638fc71e87ed012900be00283330d9243ec0018015016e00bc9a5403d800a0ccc36490fb0006005402483110266056c7bd4033800600541fe819f269606e47c584b90d9628c46f74021833e3e42003c0290666003c003922b00c1001ea1780310066000c01485830092003c199942f0062023400a8c45007e001c64881b91695001e30f86b7000e2da425d84110041001e0a88007043900c601483330656000c617805500be00c401e8583285e0124364814d0b7e097c0819115094a44245c1845d177500f6018805f00aa30bc01483330656003c04680050006005403e80490ffe1b240a681331776020c6158c09182600f460d40839f2643fc14e808280fb00a4195803100be015461783330006097c081807c810730246098c1b0e1a068a03ec7210d92053488893f31775017e01483331729015601484ab1ae900c6014802f89563532014c029185e00a400781a7172a00a4007808d000600bc6ba914724561ffc30c825f185611b4616402f8052053400781a70d9200c40468591000a000c00a8c2b155651cc604875b00ee015402483110b0600bc6098c1b02fe0d3a02acc2b0b7e) (ReplayFast.packedGroup 6 0x35e13a80d6818f09d406340df84ea037a00ac80f0029000e001801482070dd400a40a784ea029a07ec2751d8d03ee13a82dc81f309d410b40f58c5e005205ac275016903c613a8d1c81db09d42e740eb84ea0d9206dc2750499035613a837281a309d40b840cf84ea264a062c27524c9030613a92be817f09d43c340af84ea38ba056c2752ab1028e13a86de814309d49da409b84ea4e6a04cc275229d024e3778014811f07dc00a408384ea081203fc1ef002901f613a81fe80f309d4100407584ea07f2036c275066d01ae13a826a80cb09d419c405784ea040a029c27501a10116161801480770ae400a403584ea1bf2017c32f0029008e05f8014803f030400a40198df20052008c013002200640e580d28033004c1058011802600443f5801f05b2008c00c85910fd618d40178bff191250bc6ba8d4d1c3e384c1bf8e1909b219dc0d280d30a12169466588b50b5e229a017c7f10ced007e01186770fe2070c5ff401785fe058400a401180260b6400f862b0026451c33b94fd002e00d46448e2d17fe384c008942f0c6a1d6c2f28e1f09b2011433a8591005e184c284803b1bce140c0eb80c500290116a7e8c89285e387c05689a70c56451c00285eb29da1c043a493211c3215cc80b80330c4612dc1238437226a44a444f94891bcd00d61b0862b228e1e5c002804f12e225d46178b8318121d6ca178aab1836136401a85910bf617e42ca867529da1c043a49517182615cc80b810f02be1a4495a92ef0cde2eec38587092252332c3268bf1114e23cc3a19326806b013c604942f183613642f28035177649e4665832517e100d60278c09285e306c26c85e50eb618d422386910eee25ec609943f123e2494a9588c3111200540b9830f114e12648cf83f117e1004633b94fd0c56451c6448e2d17fe384ca1786350eb6179470f84d9002219d42c8861f005e184c28480350077467c45380d302e6116444a89230fa100d631a8de70a0606243c0930503ae162448e8015118e1be4029402fa4f2332c6f388a70dee2d02008d42f134e18ac8a380050bd653b43a49517097a405c087815f25de193c3298033225200dc28182e705fe004400a4017802619dca7e862b228e018c0178c891c5a2ffc709942f0eb600d400b8e1f07f200546f39133233e184c28488a708b21f4404c89210cea22bca7692c91c3100be0278c2f170630243ad942f18362aac017867529da304c3488bbb24f2332c032402fa85e306c3ad86350e7e01e40a980a10e1a05cc5dd8ccb114d007e009843110020b6433b801f00471cd4716401f81a61d6c6ba8d4d0032007c9178bfe803f013c60991c1181100669d48674802700643f5801f0026008c0e2800700060054017841107fa2a2c5338a31076100be00180cf002a0444002802f2852000c00a811114fa0014067802f007602340a88f3126be3dd425c898b14f100ee3158003002a00143df83cf0e66299c0c49429011a054415a8eec805f29f4081959f1515008e00380030026033c00a8111003e1fac00289e916aa4ea404680230c5606ec5618a3124fa2cc45a58ee707fa1572011c9e916d21044011401380260b3ca1487eb0c52190400f850500260b3c2e6802f16b615fc024402f8026001c4f482cf003e000c00a802f07fa00ea017c007002627a400f82cf005e00ee5988a31087d00be00f8003002a001c3f5801313d202bc5b3912b16962dac1678629000a062406d831b15fa018c1db88a70376113c561847304da06c43218f7305622e82009c7eb225618a400f80070006005400281b9038a190432193a9142224c45468935002629e454485dd0afe14145188a8314ce0ff401788a7076e018c0b283bb0a0e28940488092805f1e040c484d902a2187c2c8875b0c6a05cc2d7844f112a233441488b5241602840c189230a3614742d28347068a19f4037806d100a1f4a00fc007140630bc3f58005185616fc00f912b0936094c8f38a31285201245f880eb177611cc275826d05d2069c283943f01223bd478683cb1e05007e0038253000e000c06780150222304c2df862b0fd6123c0028a31285249f401d8bf10a523024773850b09722eec1b990128033001c0178c2f003201ac5558c2d0efa18d45018003002a0014615801f00c6103420284770e7a008c61188fb11fa304c2f58701235648aca6a85730f4a302460d85f3076613645ca85af0776229a00fcc2d0efa280c001801500ea247c451891300ae2fc41db88a7003e06cc4818bbb229249dc1de8c1b172a207c02240758eb630b45018003002a0014464889b003e229c8cf91bf27c62fc40c283ff10ea2eec1dd80f900462e5460d8045982648d40224057985a000c00a83ff28a61a0460980571845007e3ad8c2d12e6000c00a8005003e16dc9848bf10dc6308c23281911b36476c6b7815f0bd6189c0a792d502f201f403f8bbb08b24f2a035c00704a501169158c088033001c0228007185e00640318aab000600545f880ed2636229c12987ff00060014235811d237e4f8c804906506da454c0ac4019955618ac3ff8003091e1e1c2948c2b0bc601145f883b724fa229c24d919b02e6006494940459462094a017c003002a005c017804500d61ca451884de80d7001c5458a3101450116031800700060054002804515162a3453387ff0c561e1c0c483fd13d2))) (q (q (ReplayFast.packedGroup 6 0xf2012d14700f618fa009c0030025006e3ed94cc80071ff4001400d8c561504321400b8812013c12e4009a25a1f8c3678024800f1fe4a2e40038006003400380b9034e00ac25080dd005a0b1c05880070172000c0d3808d047200ac25080dd005a02b4006800901a63674002801b0b0635d419580350116009c07c86db008e0de49e5800b006e03a484881d50102055c39d8ce48037001c05c8003034e033c04682390056128406e802d001a4b04056800901a63674002806d0a261c649e5858d0bde49f430393430fc61754288809b06f200dc8488a65003500de09588a7089a038a01ac0070172000c0d3802d0056128406e800d0012034c6ce80051aea0cac2c1871f01161d94076803501d2145c07181b904b900d600480050056000c25093cb1b3a0374016812d000e02e40d3800d01a64d2c365808103521b9c0688fad050a3eda016c02b09420392015c003000e02e40d380cf001a4b040568009000a01c400180070172069c067800d258202b400480d3000a010c06d8105005a0edc1bc864f0ca2044c6ba84ad08e203e4015805301521392015c113000a000c08a81111aea02242c1812701961c7c046802b269602043738035014a205c65f403582ae08ac1198d248057025407390ac800f00340048005005601140038112805700240018005094203749d481a7005600dc06282eb0b961d94322913b0b0601b2015d3a9034e128400680091b3a000c002805901ae0f946ba81250d920102006c0091b3a0034015802d00ba00d401c405d801a00ac016912b0c5200246ce8003000a128402c80dd2752190432180d7025a069c2838041820e4f74063403980fa0034015802d0012000c00280de806b44ac0018005018600e402080cd09a2069c364809702aa50fc05f86ca805b010c023400da25618a40048003000a00b402281390172209c0d3854f0c2202d4a3b8379001900b631480090006001425080dd27521904a2680a1034e172c01b87e301321842015c1f50afe162489586290012034c6ce8003000a14f401584a100b203749d48641289a04b404581a70b8e172c2e682c505e213fc01680c701ae4f74083402da2564ea40d380910a4e000c00280ad020a033c06583790106279c11b80ab0b7200b411590f0805707d42bf85890ca244ac314800901a636740018005005602e4056804301b6069c03a8091076e5134256811108e2032c0808391012e01740598095046608da015c6510012001407081450959002601580032256002410780fd0c52367400293a91a9a1904a268643034e171c2e58541006a1a3c05187e7095a028403486cb046e02fc0a640a38006128423880a300750026015862900064ea43218541015e18a432085cb2752069ca268d4d0006001486d93ed01aa45c400440d3800a18aca4340cb8196020408b40d180063c8c7908293050e3c7c0628f1c806b00d4084878d0fc10316a28800301421f9c23880fa816304cc1f24083810602c205fc1b9001d020e1d180f72a9501e64a581c512d1012e0278a02809309fc73e402b8006015c01586d501a20042005c0d307c6128400540478006020c1de8078805700ac0018057000a046c0628009807612b46908008801700ec0018d6d0096011c005808c8057000c1f2802b0262012402b402b823a000c02b80bf055200aa05fc11d000a000c24a805701d6046407880bf22e504660018119001d047600180570562012208dc0030ffe015a08cc11d023604640c081471db9047608e811f0302122a08fc49104ee3bca08ecfc303023b7a08dc28b04fe4c7208ccfc104f23efa08bcf111e060a1c77a40e981d243e206bc0d70505041e7d185f70532041c7d1411387ca000a074c0e91eb60a7485540e9850e0a147c740e58c8a190c2e5950c81bb1f9c07487e4818b004c001805701ba4872034c28100d20a140894007800600140038115095a11c407280570c56021c9cf80c481831a2c060406b8b2e189c03540dd81ba021a089c27f1e91037602b80c105ea1a2c107902a8147028c1ef806a818f057430140b9800617ac31380b9077a031a056c00307160374089406b814602b48a8806a81fb03f4361407d8242001a034c0691eb5003603a807d001a12a206bc0d7050e09fc81d40d7a03e0a648534051a3764f0c02840858f1e0212040c08119cd031e06b80c68057001401540b5816a000a08ac123000d03460688002817f02fc001403ba6d200ea02ac00500a901169ef804481a7181c1f5402d805a196a065c11701a6032c78d40d38f361e7c78c40cd81a604540668edc822b0a3c1498ede81a73bf4771828b1e09033614c8ef880cf14fc4774021807e019c01040c986ba03245f483ff1805032620383f117e9003e0078ac3022a2dac6ce80d2801f034c06689e901922da408a8b6b00062aac20880050ffa003c6a68d7516be2d5402b8517169602dc25c8f79099e43ca066c1bb15550326069811516d6021c08a8b6b019200143159487041e1d143a3921f114e05d4a328b310316487421b87fb0006254c38386cf018200a4066831116b62d2c41f89e8819304545b580c90232229c2ed8b41000651949f68b3115fa096c1e88b66823304545b5921f01a504563e48010819b09d4066411384ea23a2088c27507a5022613a8088821f09d4176410984ea45b2082c275277d) (ReplayFast.packedGroup 5 0x50bc00280131776306c005863309b200bc00780030b5d005e00980090086007401b837700c61d7435283f50872013c24c8027062a0016009830b009e000400483c71776308c085830f0b2e17ac31393a90e0253b403f8017000a008c4d6801f026200c401f87dd004a0e3407f4027809e008600982110002308c08585eb00be00ea00ec0130732087c1e1401b8026184a002c1270009001e0da801b036100060099281041e001c34587f90c5649b43c18001285e00b41ea8d4d2a2a478c043809325b2171c2e485cd09b6156c38f91bb0ea61aac2928617031a06b400e8051078500768dd8021003e023c1c6804c8003004c00e87f92502083c003868b24da1e0c00483c714de00cc0308029008a00f40538001004e422a022c7f90c561d52019c01300f100a610780070d1649b40138029010d009e3a293bc803b1fe49d48675041e1fe402087330086013c936800f114e05cc3ae86bb285e353460d85b31825002600489d9006500260198009009e009c00e869a80670114004c013004e01040048a6f006637aca17926d041e1fe408693a91a9a378c6d98733164e14a40f18de08067276400e40098026027c0138033008e004c0048b44808f07140098c030013002402d403380261b145f44027804e00cc025802703d200ce009823a8057004c5ff4027808e1e5c00ec01308fe0074013942f0a5649e48cf802b09c22284019801f259e156ca3f808502060f0a023c0131bce01160278bf08087004c33b40418cf6004c709403b802617ac3808801036e0bec2de400988fa1fe4003820f0d16002200dc60f00350056009843080131e3c0044005800a005200bc005002d00e600280bc804f0014882401d800a543a00cc0051d21003600290ec800700147564001800a00e437980030032010c020800d00760004032804500221e0c0138055003a019a022c0430b610036021800d0071010631880430c86010c01c86f300320104032801102160182021c7f90021000e00180108083001401d854101c10006002800101760a1402440038006001402080e100761504318854280830efca8f8040805b00b4043404180322424032403d8ff2001407a80108033006401cc011000f00143158006806f004c277400b800a096c16283ff078e1e5c01b8057007219dc005867521361cec1659475220100e60028057058a01ac005909a806f19dc01b94ed0ce900de01b843b061e1a843f98722806f003c5ff8d531aad00d6002804f0812032402b8eb102ce379c7158e191c3e06243bf80b70a6219c42b9890d0c8a1fac58f402d800a353431580f30182001a015c005021d009e002847d2a1e)) (q (ReplayFast.packedGroup 4 0x4400a800d0012000400987eb001e000c00391470086006c453862702e61d7433a922f261200ac47d84410d4a21a45f883a1067e00e2009c011001a00246ba8000800b0014004800d801e07040dc802a80130364004400b80260b62004c0131911001e9398005a28e0002001c001090e03bc2c594348003004c0028bff002600040028e2b0026002400180070cee14146ab800e800f004c0018505000a01043f5800f000e1cec0e28a6f2b3250bc45381bd1c3d001e00983ec8007004c31385eb00121004312877f0312001400083c700824ea43f5800d002e001c537942f0016003c33b8e191c3e00d445385e700ee01bc31984d90a3205cc04e875d006e4c7c4668739005e018c00184bd06420062003c007002f004c00693a90fd6189c2f58009000a010400786771c32179c00b88a702e602740e2873314de471c2d6942f096e052c70f84f72482060a00bc5eb001705ec242800a801b004c0028730800f0104039800e800b0004021828d001e001445386d9090a05ec004801700860004a178ccb2b32351c003855b011617ac3a683f5009e19d45dd873b0876003200bc04f000230b2005c0071a8d00160278001185a010c3ae8009009e0ddc3528063003a00dc01080430082005c3ae88830012007401b837700c61a941fa804f0d82) (ReplayFast.packedGroup 0 0x400781c5039600aa000c00b0022000431580048003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29643 : (runProg 6 (evenMask 217) (s29643,get4 s29643 0) p29643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h56 h76 h78 h92 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29643 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3312 u120 120) u124 124),Z7281,(R u1 Z3 1)⟩,⟨Z932,(R Z4760 u78 78),Z932,Z932⟩,⟨Z1529,(R (R Z5154 u78 78) u124 124),Z1529,Z1529⟩,⟨(R u45 Z2312 45),Z5741,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z173,Z3613,Z7571,Z173⟩,⟨Z1101,Z4882,Z1101,Z1101⟩,⟨Z1615,Z5267,Z1615,Z1615⟩,⟨(R u49 Z2532 49),Z6066,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z350,Z3861,Z7792,Z350⟩,⟨Z1193,(R Z4977 u76 76),Z1193,Z1193⟩,⟨Z1875,(R (R Z5450 u56 56) u120 120),Z1875,Z1875⟩,⟨(R Z2784 u120 120),Z6849,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4300 u56 56) u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1343,(R Z5065 u78 78),Z1343,Z1343⟩,⟨(R u112 Z2080 112),Z5609,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R u45 Z3121 45),Z7009,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3394,Z7418,(R u65 Z31 65)⟩,⟨Z990,Z4790,Z990,Z990⟩,⟨Z1554,(R Z5177 u78 78),Z1554,Z1554⟩,⟨(R u45 Z2337 45),(R (R Z5775 u56 56) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3672,Z7604,(R u65 Z227 65)⟩,⟨Z1124,(R (R Z4910 u76 76) u78 78),Z1124,Z1124⟩,⟨(R u92 Z1656 92),(R (R Z5294 u56 56) u120 120),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u49 Z2579 49),Z6426,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z376,Z3884,Z376,Z376⟩,⟨(R Z1227 u56 56),(R (R Z4999 u76 76) u124 124),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u109 Z1924 109),(R Z5485 u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2837 u120 120),Z6892,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z688,(R (R Z4540 u56 56) u120 120),Z688,Z688⟩,⟨(R Z1383 u28 28),(R Z5093 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2175,(R Z5640 u124 124),Z2175,Z2175⟩,⟨Z3179,Z7073,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,Z7479,(R u65 Z66 65)⟩,⟨(R u92 Z1024 92),(R (R Z4822 u56 56) u120 120),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1577,Z5200,Z1577,Z1577⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(R (R Z5813 u56 56) u120 120),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩⟩,⟨⟨Z285,Z3716,Z7659,Z285⟩,⟨Z1146,(R Z4931 u76 76),Z1146,Z1146⟩,⟨Z1756,Z5339,Z1756,Z1756⟩,⟨Z2670,Z6724,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z434 65),Z4048,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1255,(R (R (R Z5017 u56 56) u76 76) u120 120),Z1255,Z1255⟩,⟨Z1985,(R Z5518 u124 124),Z1985,Z1985⟩,⟨Z2965,Z6934,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4679 u56 56) u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R u92 (R Z1463 u76 76) 92) u124 124),(R Z5114 u78 78),(R (R u92 (R Z1463 u76 76) 92) u124 124),(R (R u92 (R Z1463 u76 76) 92) u124 124)⟩,⟨(R u43 Z2223 43),Z5671,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3207,Z7190,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,Z7514,(R u65 Z127 65)⟩,⟨Z1070,Z4849,Z1070,Z1070⟩,⟨Z1599,Z5241,Z1599,Z1599⟩,⟨(R u113 Z2515 113),(R Z5850 u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z320,Z3794,Z7708,Z320⟩,⟨Z1165,(R Z4954 u76 76),Z1165,Z1165⟩,⟨(R u107 Z1828 107),(R (R Z5393 u56 56) u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2734,Z6788,Z2734,Z2734⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4128 u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1307,(R (R Z5044 u76 76) u124 124),Z1307,Z1307⟩,⟨Z2028,Z5575,Z2028,Z2028⟩,⟨(R u107 Z3037 107),Z6970,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z883,(R Z4740 u76 76),Z883,Z883⟩,⟨Z1507,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1507,Z1507⟩,⟨(R u43 Z2245 43),Z5709,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3258 u111 111),Z7236,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3327,Z7290,(R u65 Z19 65)⟩,⟨Z941,(R Z4767 u78 78),Z941,Z941⟩,⟨Z1535,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1535,Z1535⟩,⟨(R u109 Z2317 109),(R Z5750 u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z188 u76 76),Z3619,Z7577,(R Z188 u76 76)⟩,⟨Z1105,(R (R (R Z4898 u56 56) u120 120) u124 124),Z1105,Z1105⟩,⟨Z1620,(R (R Z5273 u56 56) u120 120),Z1620,Z1620⟩,⟨(R u113 Z2552 113),Z6198,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3866,Z7808,(R u16 Z355 16)⟩,⟨Z1199,(R Z4981 u76 76),Z1199,Z1199⟩,⟨Z1882,Z5458,Z1882,Z1882⟩,⟨Z2801,Z6854,Z2801,Z2801⟩⟩,⟨⟨(R u45 Z628 45),(R Z4358 u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u92 Z1347 92),(R Z5072 u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u112 Z2090 112),Z5615,(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨(R u109 Z3141 109),Z7018,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3432,Z7426,(R u1 Z36 1)⟩,⟨Z996,Z4797,Z996,Z996⟩,⟨Z1563,(R Z5182 u78 78),Z1563,Z1563⟩,⟨(R u112 (R u109 Z2357 109) 112),(R (R (R Z5783 u56 56) u120 120) u124 124),(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩⟩,⟨⟨(R u65 Z239 65),Z3680,Z7610,(R u65 Z239 65)⟩,⟨Z1131,(R (R Z4915 u76 76) u78 78),Z1131,Z1131⟩,⟨(R u92 Z1664 92),Z5301,(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨(R u113 Z2613 113),Z6442,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z385,(R Z3980 u78 78),Z385,Z385⟩,⟨Z1233,(R Z5003 u76 76),Z1233,Z1233⟩,⟨Z1956,(R (R Z5495 u56 56) u120 120),Z1956,Z1956⟩,⟨Z2916,Z6903,Z2916,Z2916⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4576 u56 56) u120 120),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u92 Z1388 92),(R Z5101 u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2179,(R (R Z5648 u56 56) u120 120),Z2179,Z2179⟩,⟨Z3183,Z7091,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,Z7489,(R u65 Z70 65)⟩,⟨Z1028,Z4829,Z1028,Z1028⟩,⟨Z1582,Z5207,Z1582,Z1582⟩,⟨(R u49 Z2495 49),Z5821,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3722,Z7669,(R Z294 u78 78)⟩,⟨Z1150,(R Z4936 u76 76),Z1150,Z1150⟩,⟨Z1774,Z5351,Z1774,Z1774⟩,⟨(R (R Z2679 u120 120) u124 124),Z6739,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z455,(R Z4080 u76 76),Z455,Z455⟩,⟨Z1275,(R Z5023 u76 76),Z1275,Z1275⟩,⟨Z1991,Z5530,Z1991,Z1991⟩,⟨Z2991,Z6941,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z791 16),(R (R Z4716 u56 56) u120 120),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1467,(R Z5119 u78 78),Z1467,Z1467⟩,⟨(R u107 Z2228 107),(R Z5684 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3211,Z7206,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3572,Z7537,Z141⟩,⟨Z1083,(R Z4856 u124 124),Z1083,Z1083⟩,⟨Z1603,Z5246,Z1603,Z1603⟩,⟨(R u113 Z2519 113),(R (R Z5859 u56 56) u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z331,Z3817,Z7772,Z331⟩,⟨Z1177,(R Z4960 u76 76),Z1177,Z1177⟩,⟨Z1841,(R (R Z5414 u56 56) u120 120),Z1841,Z1841⟩,⟨(R Z2757 u56 56),Z6797,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4150 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1315,(R (R (R Z5052 u56 56) u76 76) u120 120),Z1315,Z1315⟩,⟨(R Z2043 u111 111),(R Z5584 u124 124),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z3047 u124 124),Z6977,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z906,(R (R (R Z4747 u56 56) u76 76) u120 120),Z906,Z906⟩,⟨Z1516,(R Z5138 u78 78),Z1516,Z1516⟩,⟨(R u43 Z2252 43),(R Z5714 u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3263 u111 111),Z7258,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,Z7402,(R u65 Z23 65)⟩,⟨Z970,(R (R Z4780 u56 56) u120 120),Z970,Z970⟩,⟨Z1539,(R Z5166 u78 78),Z1539,Z1539⟩,⟨(R u109 Z2325 109),Z5755,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z192 u76 76),Z3639,Z7584,(R Z192 u76 76)⟩,⟨Z1109,(R Z4902 u124 124),Z1109,Z1109⟩,⟨Z1627,(R (R Z5281 u56 56) u120 120),Z1627,Z1627⟩,⟨(R u113 Z2556 113),Z6313,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3875,Z7843,(R u16 Z361 16)⟩,⟨Z1206,(R (R (R Z4987 u56 56) u76 76) u120 120),Z1206,Z1206⟩,⟨Z1887,(R (R Z5469 u56 56) u120 120),Z1887,Z1887⟩,⟨Z2827,Z6874,Z2827,Z2827⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4454 u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1351,(R Z5077 u78 78),Z1351,Z1351⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5621 u56 56) u120 120),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u109 Z3150 109),Z7028,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3437,Z7435,(R u1 Z41 1)⟩,⟨Z1005,Z4802,Z1005,Z1005⟩,⟨(R Z1569 u78 78),(R (R Z5190 u78 78) u124 124),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u109 Z2363 109),(R (R Z5792 u56 56) u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z262,Z3690,Z7629,Z262⟩,⟨Z1137,(R (R Z4920 u76 76) u78 78),Z1137,Z1137⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5310 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2626,Z6585,Z2626,Z2626⟩⟩,⟨⟨Z392,(R (R Z4033 u56 56) u120 120),Z392,Z392⟩,⟨Z1241,(R (R (R Z5008 u56 56) u76 76) u120 120),Z1241,Z1241⟩,⟨Z1967,(R (R Z5504 u56 56) u120 120),Z1967,Z1967⟩,⟨(R u113 Z2937 113),Z6908,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z4608 u56 56) u120 120),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u92 Z1394 92),(R Z5105 u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2204,Z5652,Z2204,Z2204⟩,⟨Z3188,Z7110,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,Z7496,(R u1 Z91 1)⟩,⟨(R u92 Z1032 92),Z4836,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1586,Z5213,Z1586,Z1586⟩,⟨(R u113 Z2507 113),(R (R Z5834 u56 56) u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3737,Z7683,(R Z298 u78 78)⟩,⟨Z1155,(R Z4941 u76 76),Z1155,Z1155⟩,⟨Z1780,Z5366,Z1780,Z1780⟩,⟨(R u113 Z2712 113),Z6755,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z472,(R Z4100 u76 76),Z472,Z472⟩,⟨Z1286,(R Z5028 u76 76),Z1286,Z1286⟩,⟨Z1995,(R (R Z5555 u56 56) u120 120),Z1995,Z1995⟩,⟨(R Z2995 u124 124),Z6959,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4732,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1487,(R (R Z5124 u78 78) u124 124),Z1487,Z1487⟩,⟨(R u107 Z2233 107),(R (R Z5694 u56 56) u120 120),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3236,Z7218,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z158,Z3579,Z7552,Z158⟩,⟨Z1093,(R Z4865 u124 124),Z1093,Z1093⟩,⟨Z1607,Z5256,Z1607,Z1607⟩,⟨(R u49 Z2523 49),(R (R (R Z5870 u56 56) u120 120) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z335,Z3833,Z7777,Z335⟩,⟨Z1181,(R Z4965 u76 76),Z1181,Z1181⟩,⟨Z1853,Z5437,Z1853,Z1853⟩,⟨Z2770,Z6806,Z2770,Z2770⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4173 u56 56) u78 78) u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1327,(R Z5056 u76 76),Z1327,Z1327⟩,⟨(R Z2048 u111 111),Z5596,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R Z3074 u28 28),Z6983,(R Z3074 u28 28),(R Z3074 u28 28)⟩⟩,⟨⟨Z921,(R Z4751 u78 78),Z921,Z921⟩,⟨Z1521,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1521,Z1521⟩,⟨(R u45 Z2297 45),(R Z5722 u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3271,Z7263,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,Z7411,(R u65 Z27 65)⟩,⟨Z985,Z4785,Z985,Z985⟩,⟨Z1547,(R Z5171 u78 78),Z1547,Z1547⟩,⟨Z2329,(R (R Z5764 u56 56) u120 120),Z2329,Z2329⟩⟩,⟨⟨(R u1 Z200 1),Z3653,Z7600,(R u1 Z200 1)⟩,⟨Z1113,(R (R Z4906 u76 76) u78 78),Z1113,Z1113⟩,⟨(R Z1647 u28 28),Z5285,(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨Z2575,Z6406,Z2575,Z2575⟩⟩,⟨⟨(R u16 Z367 16),Z3880,Z7851,(R u16 Z367 16)⟩,⟨Z1215,(R Z4991 u76 76),Z1215,Z1215⟩,⟨(R u45 Z1892 45),(R Z5478 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2833,Z6880,Z2833,Z2833⟩⟩,⟨⟨Z676,(R (R Z4498 u56 56) u120 120),Z676,Z676⟩,⟨Z1360,(R Z5086 u78 78),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5634 u56 56) u120 120),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3169,Z7033,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3454,Z7460,(R u65 Z62 65)⟩,⟨(R u92 Z1020 92),Z4812,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1573,Z5195,Z1573,Z1573⟩,⟨(R u112 Z2475 112),Z5800,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z268,Z3710,Z7655,Z268⟩,⟨Z1142,(R Z4924 u76 76),Z1142,Z1142⟩,⟨Z1742,Z5327,Z1742,Z1742⟩,⟨(R Z2651 u56 56),Z6713,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4038 u124 124),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1251 u120 120),(R Z5012 u76 76),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1975,Z5512,Z1975,Z1975⟩,⟨Z2957,Z6913,Z2957,Z2957⟩⟩,⟨⟨(R u16 Z778 16),Z4648,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u92 Z1441 92),(R Z5109 u78 78),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u43 Z2213 43),Z5661,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3200,Z7142,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3545,Z7504,(R u65 Z117 65)⟩,⟨Z1042,(R (R Z4845 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1590,Z5222,Z1590,Z1590⟩,⟨(R u113 Z2511 113),(R (R Z5839 u56 56) u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z309,Z3763,Z7698,Z309⟩,⟨Z1160,(R Z4950 u76 76),Z1160,Z1160⟩,⟨(R u43 Z1789 43),Z5384,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2719 113),Z6779,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z480,(R Z4117 u76 76),Z480,Z480⟩,⟨Z1302,(R Z5035 u76 76),Z1302,Z1302⟩,⟨Z2020,(R (R Z5568 u56 56) u120 120),Z2020,Z2020⟩,⟨Z2999,Z6964,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4736 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1493,(R Z5129 u78 78),Z1493,Z1493⟩,⟨(R u107 Z2240 107),(R (R Z5704 u56 56) u120 120),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3241,Z7229,Z3241,Z3241⟩⟩⟩,⟨⟨⟨Z162,Z3596,Z7565,Z162⟩,⟨Z1097,(R (R Z4872 u56 56) u120 120),Z1097,Z1097⟩,⟨Z1611,Z5262,Z1611,Z1611⟩,⟨(R u49 Z2527 49),Z5978,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z346,Z3854,Z7787,Z346⟩,⟨Z1186,(R Z4969 u76 76),Z1186,Z1186⟩,⟨Z1862,Z5443,Z1862,Z1862⟩,⟨Z2780,Z6820,Z2780,Z2780⟩⟩,⟨⟨(R u107 Z556 107),(R Z4184 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1335 92),(R Z5060 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2056,(R (R Z5604 u56 56) u120 120),Z2056,Z2056⟩,⟨(R Z3078 u28 28),Z7005,(R Z3078 u28 28),(R Z3078 u28 28)⟩⟩,⟨⟨Z927,(R Z4755 u78 78),Z927,Z927⟩,⟨Z1525,(R Z5149 u78 78),Z1525,Z1525⟩,⟨(R u45 Z2306 45),(R (R Z5734 u56 56) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u112 Z3293 112),Z7271,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3322,Z7284,(R u1 Z8 1)⟩,⟨Z933,(R (R (R Z4764 u56 56) u78 78) u120 120),Z933,Z933⟩,⟨Z1531,(R Z5155 u78 78),Z1531,Z1531⟩,⟨(R u109 Z2314 109),(R (R (R Z5747 u56 56) u120 120) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z179,Z3614,Z7573,Z179⟩,⟨Z1102,(R (R Z4885 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1616,Z5268,Z1616,Z1616⟩,⟨(R u113 Z2549 113),Z6089,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z351,Z3862,Z7793,Z351⟩,⟨Z1195,(R Z4978 u76 76),Z1195,Z1195⟩,⟨Z1876,(R Z5451 u124 124),Z1876,Z1876⟩,⟨Z2785,Z6851,Z2785,Z2785⟩⟩,⟨⟨(R Z589 u28 28),Z4314,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1344 92),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u112 Z2084 112),Z5611,(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨(R u109 Z3134 109),Z7012,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3415,Z7419,(R u65 Z32 65)⟩,⟨Z992,Z4793,Z992,Z992⟩,⟨Z1556,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1556,Z1556⟩,⟨(R u45 Z2338 45),(R Z5776 u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3674,Z7605,(R u65 Z232 65)⟩,⟨Z1125,(R (R Z4911 u76 76) u78 78),Z1125,Z1125⟩,⟨(R u92 Z1658 92),(R Z5295 u124 124),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u49 Z2588 49),Z6430,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z380,Z3885,Z380,Z380⟩,⟨Z1229,(R Z5000 u76 76),Z1229,Z1229⟩,⟨(R u109 Z1925 109),(R (R Z5490 u56 56) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2838 u120 120),Z6897,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z696,Z4560,Z696,Z696⟩,⟨(R Z1384 u28 28),(R Z5096 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2176,Z5641,Z2176,Z2176⟩,⟨Z3180,Z7078,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3473,Z7480,(R u65 Z67 65)⟩,⟨Z1025,(R Z4823 u124 124),Z1025,Z1025⟩,⟨Z1578,Z5201,Z1578,Z1578⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(R Z5814 u124 124),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩⟩,⟨⟨Z286,Z3718,Z7664,Z286⟩,⟨Z1147,(R (R (R Z4933 u56 56) u76 76) u120 120),Z1147,Z1147⟩,⟨Z1768,Z5343,Z1768,Z1768⟩,⟨(R (R Z2675 u120 120) u124 124),Z6729,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4050 u76 76) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1258,(R (R Z5018 u76 76) u124 124),Z1258,Z1258⟩,⟨Z1986,Z5521,Z1986,Z1986⟩,⟨Z2971,Z6935,Z2971,Z2971⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4680 u56 56) u120 120),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u124 124),(R Z5115 u78 78),(R (R u92 (R Z1464 u76 76) 92) u124 124),(R (R u92 (R Z1464 u76 76) 92) u124 124)⟩,⟨(R u43 Z2224 43),(R (R Z5676 u56 56) u120 120),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3208,Z7193,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3566,Z7521,(R u65 Z128 65)⟩,⟨Z1072,Z4850,Z1072,Z1072⟩,⟨Z1600,(R (R Z5243 u56 56) u120 120),Z1600,Z1600⟩,⟨(R u113 Z2516 113),Z5852,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z321,Z3799,Z7728,Z321⟩,⟨Z1167,(R Z4955 u76 76),Z1167,Z1167⟩,⟨Z1833,(R (R Z5399 u56 56) u120 120),Z1833,Z1833⟩,⟨Z2742,Z6789,Z2742,Z2742⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4136 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1312,(R Z5045 u76 76),Z1312,Z1312⟩,⟨Z2032,(R (R (R Z5581 u56 56) u120 120) u124 124),Z2032,Z2032⟩,⟨(R u107 Z3041 107),Z6973,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z894,(R Z4741 u76 76),Z894,Z894⟩,⟨Z1513,(R (R Z5135 u78 78) u124 124),Z1513,Z1513⟩,⟨(R u43 Z2246 43),Z5710,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3260 u111 111),Z7237,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3328,Z7291,(R u65 Z20 65)⟩,⟨Z959,Z4768,Z959,Z959⟩,⟨Z1536,(R (R Z5162 u78 78) u124 124),Z1536,Z1536⟩,⟨(R u109 Z2322 109),(R Z5751 u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z189 u76 76),Z3620,Z7579,(R Z189 u76 76)⟩,⟨Z1106,(R (R Z4899 u56 56) u120 120),Z1106,Z1106⟩,⟨Z1623,(R Z5274 u124 124),Z1623,Z1623⟩,⟨(R u113 Z2553 113),Z6211,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z356,Z3868,Z7811,Z356⟩,⟨Z1201,(R Z4982 u76 76),Z1201,Z1201⟩,⟨Z1884,(R (R Z5460 u56 56) u120 120),Z1884,Z1884⟩,⟨Z2804,Z6855,Z2804,Z2804⟩⟩,⟨⟨(R u45 Z634 45),Z4366,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1348 92),(R Z5074 u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u112 Z2093 112),Z5616,(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R u109 Z3143 109),Z7019,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,Z7428,(R u1 Z38 1)⟩,⟨Z999,Z4798,Z999,Z999⟩,⟨(R Z1566 u78 78),(R (R (R (R Z5187 u56 56) u78 78) u120 120) u124 124),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u112 (R u109 Z2358 109) 112),(R (R Z5784 u56 56) u120 120),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩⟩,⟨⟨Z244,Z3682,Z7623,Z244⟩,⟨Z1132,(R (R (R (R Z4917 u56 56) u76 76) u78 78) u120 120),Z1132,Z1132⟩,⟨(R u92 Z1669 92),(R (R (R Z5307 u56 56) u120 120) u124 124),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R u113 Z2614 113),Z6446,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z386,Z4002,Z386,Z386⟩,⟨Z1235,(R Z5004 u76 76),Z1235,Z1235⟩,⟨Z1962,(R Z5496 u124 124),Z1962,Z1962⟩,⟨(R u113 Z2921 113),Z6904,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z750,(R Z4580 u124 124),Z750,Z750⟩,⟨(R u92 Z1389 92),(R Z5102 u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2201,(R (R Z5649 u56 56) u120 120),Z2201,Z2201⟩,⟨Z3184,Z7098,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,Z7490,(R u65 Z71 65)⟩,⟨(R u92 Z1029 92),Z4830,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1583,Z5209,Z1583,Z1583⟩,⟨(R u49 Z2499 49),(R (R Z5824 u56 56) u120 120),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3724,Z7673,(R Z295 u78 78)⟩,⟨Z1151,(R Z4938 u76 76),Z1151,Z1151⟩,⟨Z1775,(R (R Z5359 u56 56) u120 120),Z1775,Z1775⟩,⟨(R (R Z2680 u120 120) u124 124),Z6749,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z459,(R Z4082 u76 76),Z459,Z459⟩,⟨Z1278,(R (R (R Z5025 u56 56) u76 76) u120 120),Z1278,Z1278⟩,⟨Z1992,(R (R Z5538 u56 56) u120 120),Z1992,Z1992⟩,⟨Z2992,Z6942,Z2992,Z2992⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4720 u56 56) u120 120),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1468,(R Z5120 u78 78),Z1468,Z1468⟩,⟨(R u107 Z2229 107),Z5686,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3220,Z7210,Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z148,Z3574,Z7538,Z148⟩,⟨Z1089,Z4857,Z1089,Z1089⟩,⟨Z1604,Z5247,Z1604,Z1604⟩,⟨(R u113 Z2520 113),(R Z5860 u124 124),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z332,Z3818,Z7773,Z332⟩,⟨Z1178,(R (R (R Z4962 u56 56) u76 76) u120 120),Z1178,Z1178⟩,⟨Z1847,(R (R Z5427 u56 56) u120 120),Z1847,Z1847⟩,⟨(R Z2760 u56 56),Z6798,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4152 u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1317,(R (R (R Z5053 u56 56) u76 76) u120 120),Z1317,Z1317⟩,⟨(R Z2044 u111 111),(R Z5585 u124 124),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z3057,Z6978,Z3057,Z3057⟩⟩,⟨⟨Z907,(R (R Z4748 u76 76) u124 124),Z907,Z907⟩,⟨Z1517,(R Z5139 u78 78),Z1517,Z1517⟩,⟨(R u112 (R u107 Z2269 107) 112),Z5715,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3264,Z7259,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,Z7405,(R u65 Z24 65)⟩,⟨Z981,(R Z4781 u124 124),Z981,Z981⟩,⟨Z1541,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1541,Z1541⟩,⟨(R u109 Z2326 109),(R (R Z5757 u56 56) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z193 u76 76),Z3641,Z7586,(R Z193 u76 76)⟩,⟨Z1110,Z4903,Z1110,Z1110⟩,⟨(R u16 Z1633 16),(R Z5282 u124 124),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2557 113),Z6314,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3876,Z7844,(R u16 Z364 16)⟩,⟨Z1207,(R (R Z4988 u76 76) u124 124),Z1207,Z1207⟩,⟨Z1888,Z5473,Z1888,Z1888⟩,⟨Z2828,Z6875,Z2828,Z2828⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4456 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1352,(R Z5080 u78 78),Z1352,Z1352⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5624,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u109 Z3151 109),Z7030,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3439,Z7453,(R u1 Z43 1)⟩,⟨Z1008,Z4805,Z1008,Z1008⟩,⟨(R Z1570 u78 78),(R (R Z5191 u78 78) u124 124),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5794,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z263,Z3694,Z7635,Z263⟩,⟨Z1138,(R Z4921 u76 76),Z1138,Z1138⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5311 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2628,Z6589,Z2628,Z2628⟩⟩,⟨⟨Z395,(R (R Z4034 u56 56) u120 120),Z395,Z395⟩,⟨Z1244,(R (R Z5009 u76 76) u124 124),Z1244,Z1244⟩,⟨Z1968,(R (R Z5505 u56 56) u120 120),Z1968,Z1968⟩,⟨Z2946,Z6909,Z2946,Z2946⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4616,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u92 Z1395 92),(R Z5106 u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2205,Z5653,Z2205,Z2205⟩,⟨Z3195,Z7117,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,Z7500,(R u1 Z100 1)⟩,⟨(R u92 Z1033 92),Z4837,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1587,Z5216,Z1587,Z1587⟩,⟨(R u113 Z2508 113),(R Z5835 u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3739,Z7684,(R Z299 u78 78)⟩,⟨Z1156,(R Z4946 u76 76),Z1156,Z1156⟩,⟨Z1781,(R (R Z5369 u56 56) u120 120),Z1781,Z1781⟩,⟨(R u113 Z2713 113),Z6759,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z475,(R (R (R Z4106 u56 56) u76 76) u120 120),Z475,Z475⟩,⟨Z1292,(R Z5030 u76 76),Z1292,Z1292⟩,⟨Z1996,Z5557,Z1996,Z1996⟩,⟨(R Z2996 u124 124),Z6960,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4733 u76 76) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1489,(R Z5125 u78 78),Z1489,Z1489⟩,⟨(R u107 Z2234 107),(R Z5695 u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3237,Z7219,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z159,Z3589,Z7558,Z159⟩,⟨Z1094,Z4866,Z1094,Z1094⟩,⟨Z1608,Z5257,Z1608,Z1608⟩,⟨(R u49 Z2524 49),(R (R Z5871 u56 56) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z336,Z3842,Z7778,Z336⟩,⟨Z1182,(R Z4966 u76 76),Z1182,Z1182⟩,⟨Z1856,(R (R Z5439 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2777,Z6809,Z2777,Z2777⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1330 u28 28),(R Z5057 u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2049,Z5597,Z2049,Z2049⟩,⟨(R Z3075 u28 28),Z7001,(R Z3075 u28 28),(R Z3075 u28 28)⟩⟩,⟨⟨Z922,(R Z4752 u78 78),Z922,Z922⟩,⟨Z1522,(R (R Z5145 u78 78) u124 124),Z1522,Z1522⟩,⟨(R u45 Z2298 45),Z5724,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3277,Z7264,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3378,Z7412,(R u65 Z28 65)⟩,⟨Z986,Z4786,Z986,Z986⟩,⟨Z1549,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1549,Z1549⟩,⟨(R u45 Z2334 45),(R Z5765 u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3654,Z7601,(R u65 Z221 65)⟩,⟨Z1114,(R (R Z4907 u76 76) u78 78),Z1114,Z1114⟩,⟨(R u92 Z1652 92),(R (R Z5288 u56 56) u120 120),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u49 Z2576 49),Z6414,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3881,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1222,(R Z4992 u76 76),Z1222,Z1222⟩,⟨(R u45 Z1904 45),Z5480,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2834 u120 120),Z6883,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4500 u56 56) u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1371,(R Z5087 u78 78),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5635 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3171,Z7036,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,Z7464,(R u65 Z63 65)⟩,⟨Z1021,Z4813,Z1021,Z1021⟩,⟨Z1574,Z5196,Z1574,Z1574⟩,⟨(R u112 Z2478 112),(R (R Z5803 u56 56) u120 120),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z270,Z3712,Z7656,Z270⟩,⟨Z1143,(R Z4925 u76 76),Z1143,Z1143⟩,⟨Z1745,Z5328,Z1745,Z1745⟩,⟨(R Z2653 u56 56),Z6714,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4040 u124 124),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1252 u120 120),(R Z5013 u76 76),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1981,Z5513,Z1981,Z1981⟩,⟨Z2958,Z6915,Z2958,Z2958⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4660 u56 56) u120 120),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u92 Z1444 92),(R (R (R Z5111 u56 56) u78 78) u120 120),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u43 Z2214 43),Z5662,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3202,Z7167,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3546,Z7506,(R u65 Z118 65)⟩,⟨Z1044,(R Z4846 u124 124),Z1044,Z1044⟩,⟨Z1591,(R (R Z5231 u56 56) u120 120),Z1591,Z1591⟩,⟨(R u113 Z2512 113),(R (R (R Z5847 u56 56) u120 120) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z310,Z3765,Z7701,Z310⟩,⟨Z1161,(R Z4951 u76 76),Z1161,Z1161⟩,⟨Z1807,(R (R Z5386 u56 56) u120 120),Z1807,Z1807⟩,⟨(R u113 Z2720 113),Z6780,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z484,(R Z4119 u76 76),Z484,Z484⟩,⟨Z1304,(R (R (R Z5038 u56 56) u76 76) u120 120),Z1304,Z1304⟩,⟨Z2021,Z5570,Z2021,Z2021⟩,⟨(R u43 Z3005 43),Z6966,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4737 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1500,(R Z5130 u78 78),Z1500,Z1500⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z5705 u124 124),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3242,Z7230,Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z164,Z3603,Z7566,Z164⟩,⟨Z1098,(R Z4873 u124 124),Z1098,Z1098⟩,⟨Z1612,(R (R Z5264 u56 56) u120 120),Z1612,Z1612⟩,⟨(R u49 Z2528 49),Z6009,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z347,Z3858,Z7788,Z347⟩,⟨Z1187,(R Z4970 u76 76),Z1187,Z1187⟩,⟨Z1863,Z5445,Z1863,Z1863⟩,⟨(R Z2781 u120 120),Z6824,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4188 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1336 92),(R Z5061 u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R (R Z2074 u48 48) u56 56),(R Z5605 u124 124),(R (R Z2074 u48 48) u56 56),(R (R Z2074 u48 48) u56 56)⟩,⟨Z3105,Z7006,Z3105,Z3105⟩⟩,⟨⟨Z928,(R Z4756 u78 78),Z928,Z928⟩,⟨Z1526,(R Z5150 u78 78),Z1526,Z1526⟩,⟨(R u45 Z2307 45),(R Z5735 u124 124),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3294,Z7273,Z3294,Z3294⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3325,Z7285,(R u1 Z9 1)⟩,⟨Z934,(R (R Z4765 u78 78) u124 124),Z934,Z934⟩,⟨Z1532,(R Z5156 u78 78),Z1532,Z1532⟩,⟨(R u109 Z2315 109),(R (R Z5748 u56 56) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z180,Z3615,Z7574,Z180⟩,⟨Z1103,(R (R Z4890 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1617,Z5269,Z1617,Z1617⟩,⟨(R u113 Z2550 113),Z6118,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z352,Z3863,Z7795,Z352⟩,⟨Z1196,(R Z4979 u76 76),Z1196,Z1196⟩,⟨Z1879,Z5453,Z1879,Z1879⟩,⟨(R Z2786 u120 120),Z6852,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z618,Z4326,Z618,Z618⟩,⟨(R u92 Z1345 92),(R (R Z5070 u78 78) u124 124),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u112 Z2086 112),(R (R Z5613 u56 56) u120 120),(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨(R u109 Z3137 109),Z7014,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,Z7422,(R u65 Z34 65)⟩,⟨Z993,(R (R Z4795 u56 56) u120 120),Z993,Z993⟩,⟨Z1558,(R (R Z5180 u78 78) u124 124),Z1558,Z1558⟩,⟨(R u45 Z2339 45),Z5777,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3675,Z7607,(R u65 Z233 65)⟩,⟨Z1127,(R (R Z4912 u76 76) u78 78),Z1127,Z1127⟩,⟨Z1660,(R (R Z5299 u56 56) u120 120),Z1660,Z1660⟩,⟨(R u113 Z2602 113),Z6434,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z382,Z3886,Z382,Z382⟩,⟨Z1230,(R Z5001 u76 76),Z1230,Z1230⟩,⟨Z1939,(R Z5491 u124 124),Z1939,Z1939⟩,⟨Z2839,Z6900,Z2839,Z2839⟩⟩,⟨⟨Z724,Z4568,Z724,Z724⟩,⟨(R Z1385 u28 28),(R (R (R Z5098 u56 56) u78 78) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2177,Z5642,Z2177,Z2177⟩,⟨Z3181,Z7086,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,Z7484,(R u65 Z68 65)⟩,⟨(R u92 Z1026 92),Z4826,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1579,(R (R Z5204 u56 56) u120 120),Z1579,Z1579⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R Z5815 u124 124),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨Z289,Z3719,Z7665,Z289⟩,⟨Z1148,(R (R Z4934 u76 76) u124 124),Z1148,Z1148⟩,⟨Z1771,Z5346,Z1771,Z1771⟩,⟨(R (R Z2676 u120 120) u124 124),Z6730,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4062 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1266,(R Z5019 u76 76),Z1266,Z1266⟩,⟨Z1988,Z5526,Z1988,Z1988⟩,⟨Z2979,Z6937,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z788 16),Z4688,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u124 124),(R Z5116 u78 78),(R (R u92 (R Z1465 u76 76) 92) u124 124),(R (R u92 (R Z1465 u76 76) 92) u124 124)⟩,⟨(R u43 Z2225 43),(R Z5677 u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3209,Z7198,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3569,Z7531,(R u65 Z130 65)⟩,⟨Z1076,Z4851,Z1076,Z1076⟩,⟨Z1601,(R Z5244 u124 124),Z1601,Z1601⟩,⟨(R u113 Z2517 113),(R (R (R Z5857 u56 56) u120 120) u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z328,Z3800,Z7769,Z328⟩,⟨Z1175,(R Z4958 u76 76),Z1175,Z1175⟩,⟨Z1837,(R (R (R Z5412 u56 56) u120 120) u124 124),Z1837,Z1837⟩,⟨Z2751,Z6790,Z2751,Z2751⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4142 u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1313,(R Z5046 u76 76),Z1313,Z1313⟩,⟨Z2038,(R (R Z5582 u56 56) u120 120),Z2038,Z2038⟩,⟨(R u107 Z3042 107),Z6974,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z904,(R Z4743 u76 76),Z904,Z904⟩,⟨Z1514,(R Z5136 u78 78),Z1514,Z1514⟩,⟨(R u43 Z2250 43),Z5711,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3261 u111 111),Z7239,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,Z7292,(R u65 Z21 65)⟩,⟨Z960,Z4771,Z960,Z960⟩,⟨Z1537,(R Z5163 u78 78),Z1537,Z1537⟩,⟨(R u109 Z2323 109),Z5752,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z190,Z3632,Z7581,Z190⟩,⟨Z1107,(R (R Z4900 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1624,Z5275,Z1624,Z1624⟩,⟨(R u113 Z2554 113),Z6227,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3873,Z7813,(R u16 Z358 16)⟩,⟨Z1202,(R Z4983 u76 76),Z1202,Z1202⟩,⟨Z1885,(R Z5461 u124 124),Z1885,Z1885⟩,⟨Z2807,Z6858,Z2807,Z2807⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4408 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1349 92),(R Z5075 u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2098 u120 120),Z5617,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u109 Z3145 109),Z7021,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,Z7429,(R u1 Z39 1)⟩,⟨Z1001,Z4800,Z1001,Z1001⟩,⟨Z1567,(R (R (R Z5188 u56 56) u78 78) u120 120),Z1567,Z1567⟩,⟨(R u109 Z2360 109),(R (R Z5785 u56 56) u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z247,Z3683,Z7625,Z247⟩,⟨Z1133,(R (R (R Z4918 u76 76) u78 78) u124 124),Z1133,Z1133⟩,⟨(R Z1675 u80 80),(R (R Z5308 u56 56) u120 120),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2616 113),Z6457,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z389,Z4012,Z389,Z389⟩,⟨Z1238,(R Z5005 u76 76),Z1238,Z1238⟩,⟨Z1964,Z5498,Z1964,Z1964⟩,⟨(R u113 Z2924 113),Z6905,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z764,Z4584,Z764,Z764⟩,⟨(R u92 Z1390 92),(R Z5103 u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2202,(R Z5650 u124 124),Z2202,Z2202⟩,⟨Z3185,Z7103,Z3185,Z3185⟩⟩⟩,⟨⟨⟨Z87,Z3496,Z7492,Z87⟩,⟨(R u92 Z1030 92),(R (R Z4834 u56 56) u120 120),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1584,Z5210,Z1584,Z1584⟩,⟨(R u49 Z2505 49),(R (R (R Z5832 u56 56) u120 120) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z296,Z3733,Z7678,Z296⟩,⟨Z1152,(R Z4939 u76 76),Z1152,Z1152⟩,⟨Z1778,Z5362,Z1778,Z1778⟩,⟨(R u49 Z2694 49),Z6751,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z466,(R Z4084 u76 76),Z466,Z466⟩,⟨Z1279,(R (R Z5026 u76 76) u124 124),Z1279,Z1279⟩,⟨Z1993,(R Z5539 u124 124),Z1993,Z1993⟩,⟨(R Z2993 u124 124),Z6945,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R u16 Z801 16) u48 48),(R Z4722 u124 124),(R (R u16 Z801 16) u48 48),(R (R u16 Z801 16) u48 48)⟩,⟨Z1471,(R Z5121 u78 78),Z1471,Z1471⟩,⟨(R u107 Z2230 107),(R (R Z5689 u56 56) u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3232,Z7215,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z150,Z3575,Z7543,Z150⟩,⟨Z1090,Z4858,Z1090,Z1090⟩,⟨Z1605,(R (R Z5254 u56 56) u120 120),Z1605,Z1605⟩,⟨(R u113 Z2521 113),(R Z5861 u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z333,Z3823,Z7774,Z333⟩,⟨Z1179,(R (R Z4963 u76 76) u124 124),Z1179,Z1179⟩,⟨Z1849,Z5430,Z1849,Z1849⟩,⟨Z2768,Z6801,Z2768,Z2768⟩⟩,⟨⟨Z512,(R Z4166 u78 78),Z512,Z512⟩,⟨Z1324,(R (R Z5054 u76 76) u124 124),Z1324,Z1324⟩,⟨(R Z2046 u111 111),(R (R Z5594 u56 56) u120 120),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z3063,Z6980,Z3063,Z3063⟩⟩,⟨⟨Z908,(R Z4749 u76 76),Z908,Z908⟩,⟨Z1518,(R Z5140 u78 78),Z1518,Z1518⟩,⟨(R u107 Z2270 107),Z5719,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3265,Z7260,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,Z7406,(R u65 Z25 65)⟩,⟨Z983,Z4782,Z983,Z983⟩,⟨Z1545,(R (R Z5169 u78 78) u124 124),Z1545,Z1545⟩,⟨(R u109 Z2327 109),(R Z5758 u124 124),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z194,Z3651,Z7597,Z194⟩,⟨Z1111,(R (R Z4904 u76 76) u78 78),Z1111,Z1111⟩,⟨Z1634,Z5283,Z1634,Z1634⟩,⟨(R u113 Z2558 113),Z6350,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z365,Z3878,Z7845,Z365⟩,⟨Z1209,(R Z4989 u76 76),Z1209,Z1209⟩,⟨Z1889,Z5475,Z1889,Z1889⟩,⟨Z2830,Z6877,Z2830,Z2830⟩⟩,⟨⟨(R u109 Z664 109),(R Z4458 u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1353,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1353,Z1353⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5626,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3153,Z7031,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,Z7456,(R u1 Z44 1)⟩,⟨Z1016,(R (R Z4809 u56 56) u120 120),Z1016,Z1016⟩,⟨(R Z1571 u78 78),(R Z5192 u78 78),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5798 u56 56) u120 120),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z264,Z3707,Z7652,Z264⟩,⟨Z1139,(R Z4922 u76 76),Z1139,Z1139⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5312,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2637,Z6594,Z2637,Z2637⟩⟩,⟨⟨Z398,(R (R Z4035 u56 56) u120 120),Z398,Z398⟩,⟨(R Z1249 u120 120),(R Z5010 u76 76),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1972,(R Z5506 u124 124),Z1972,Z1972⟩,⟨Z2947,Z6910,Z2947,Z2947⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z4636 u56 56) u120 120),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1412,(R Z5107 u78 78),Z1412,Z1412⟩,⟨Z2206,(R (R Z5659 u56 56) u120 120),Z2206,Z2206⟩,⟨Z3197,Z7140,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,Z7501,(R u65 Z115 65)⟩,⟨(R u92 Z1035 92),Z4838,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1588,(R (R Z5218 u56 56) u120 120),Z1588,Z1588⟩,⟨(R u113 Z2509 113),(R Z5836 u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z300,Z3741,Z7686,Z300⟩,⟨Z1158,(R (R (R Z4948 u56 56) u76 76) u120 120),Z1158,Z1158⟩,⟨Z1782,Z5373,Z1782,Z1782⟩,⟨(R u113 Z2714 113),Z6762,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z477,(R (R (R Z4108 u56 56) u76 76) u120 120),Z477,Z477⟩,⟨Z1293,(R (R (R Z5032 u56 56) u76 76) u120 120),Z1293,Z1293⟩,⟨Z2017,(R (R Z5562 u56 56) u120 120),Z2017,Z2017⟩,⟨Z2997,Z6962,Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4734 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1490,(R Z5126 u78 78),Z1490,Z1490⟩,⟨(R u107 Z2238 107),(R (R (R Z5702 u56 56) u120 120) u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3238,Z7223,Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z160,Z3591,Z7561,Z160⟩,⟨Z1095,Z4867,Z1095,Z1095⟩,⟨Z1609,Z5259,Z1609,Z1609⟩,⟨(R u49 Z2525 49),(R Z5872 u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z340,Z3847,Z7781,Z340⟩,⟨Z1183,(R Z4967 u76 76),Z1183,Z1183⟩,⟨Z1858,(R Z5440 u124 124),Z1858,Z1858⟩,⟨Z2778,Z6813,Z2778,Z2778⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4175 u56 56) u78 78) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1333 u28 28),(R Z5058 u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2050,Z5599,Z2050,Z2050⟩,⟨(R Z3076 u28 28),Z7002,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z923,(R Z4753 u78 78),Z923,Z923⟩,⟨Z1523,(R Z5146 u78 78),Z1523,Z1523⟩,⟨(R u45 Z2300 45),(R (R Z5728 u56 56) u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3287 u48 48),Z7267,(R Z3287 u48 48),(R Z3287 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3380,Z7414,(R u65 Z29 65)⟩,⟨Z988,Z4788,Z988,Z988⟩,⟨Z1550,(R (R Z5175 u78 78) u124 124),Z1550,Z1550⟩,⟨(R u45 Z2335 45),Z5766,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3656,Z7602,(R u65 Z225 65)⟩,⟨Z1115,(R (R Z4908 u76 76) u78 78),Z1115,Z1115⟩,⟨Z1653,(R Z5289 u124 124),Z1653,Z1653⟩,⟨(R u49 Z2577 49),Z6418,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3882,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1224 u56 56),(R Z4996 u76 76),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u45 Z1905 45),Z5481,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2835 u120 120),Z6888,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 Z683 16),Z4508,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R Z1381 u28 28),(R Z5089 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5637,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3173,Z7051,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,Z7467,(R u65 Z64 65)⟩,⟨Z1022,Z4815,Z1022,Z1022⟩,⟨Z1575,Z5198,Z1575,Z1575⟩,⟨(R u112 (R Z2482 u111 111) 112),(R (R (R Z5811 u56 56) u120 120) u124 124),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩⟩,⟨⟨Z273,Z3713,Z7657,Z273⟩,⟨Z1144,(R Z4926 u76 76),Z1144,Z1144⟩,⟨Z1754,Z5331,Z1754,Z1754⟩,⟨(R Z2654 u56 56),Z6719,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z405 u80 80),Z4044,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1253 u120 120),(R Z5014 u76 76),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1982,Z5515,Z1982,Z1982⟩,⟨Z2959,Z6916,Z2959,Z2959⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4677 u56 56) u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u92 Z1450 92),(R (R Z5112 u78 78) u124 124),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u43 Z2217 43),Z5664,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3205,Z7172,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3547,Z7507,(R u65 Z125 65)⟩,⟨Z1064,Z4847,Z1064,Z1064⟩,⟨Z1592,(R Z5232 u124 124),Z1592,Z1592⟩,⟨(R u113 Z2513 113),(R (R Z5848 u56 56) u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z314,Z3769,Z7703,Z314⟩,⟨Z1163,(R Z4952 u76 76),Z1163,Z1163⟩,⟨(R u107 Z1815 107),(R Z5387 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2725 113),Z6781,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z495,(R Z4120 u76 76),Z495,Z495⟩,⟨Z1305,(R Z5040 u76 76),Z1305,Z1305⟩,⟨Z2022,(R (R Z5573 u56 56) u120 120),Z2022,Z2022⟩,⟨(R u43 Z3009 43),Z6967,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4738 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1501,(R Z5131 u78 78),Z1501,Z1501⟩,⟨Z2242,Z5707,Z2242,Z2242⟩,⟨Z3244,Z7233,Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z166,Z3604,Z7569,Z166⟩,⟨Z1099,(R (R Z4879 u56 56) u120 120),Z1099,Z1099⟩,⟨Z1613,(R Z5265 u124 124),Z1613,Z1613⟩,⟨(R u49 Z2530 49),Z6042,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z348,Z3859,Z7789,Z348⟩,⟨Z1190,(R (R (R Z4975 u56 56) u76 76) u120 120),Z1190,Z1190⟩,⟨Z1867,Z5446,Z1867,Z1867⟩,⟨(R Z2782 u120 120),Z6825,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z559 u76 76),Z4216,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u92 Z1337 92),(R Z5063 u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R (R Z2075 u48 48) u56 56),Z5607,(R (R Z2075 u48 48) u56 56),(R (R Z2075 u48 48) u56 56)⟩,⟨(R u45 Z3108 45),Z7007,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z930,(R Z4757 u78 78),Z930,Z930⟩,⟨Z1527,(R Z5151 u78 78),Z1527,Z1527⟩,⟨(R u45 Z2310 45),(R (R Z5739 u56 56) u120 120),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u112 Z3300 112),Z7276,(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3326,Z7286,(R u1 Z18 1)⟩,⟨Z936,(R Z4766 u78 78),Z936,Z936⟩,⟨Z1534,(R Z5157 u78 78),Z1534,Z1534⟩,⟨(R u109 Z2316 109),(R (R Z5749 u56 56) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z186,Z3616,Z7576,Z186⟩,⟨Z1104,(R Z4891 u124 124),Z1104,Z1104⟩,⟨Z1618,Z5270,Z1618,Z1618⟩,⟨(R u113 Z2551 113),Z6182,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z353,Z3864,Z7796,Z353⟩,⟨Z1198,(R Z4980 u76 76),Z1198,Z1198⟩,⟨Z1880,Z5456,Z1880,Z1880⟩,⟨Z2787,Z6853,Z2787,Z2787⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4356 u56 56) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 Z1346 92),(R Z5071 u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2088,(R Z5614 u124 124),Z2088,Z2088⟩,⟨(R u109 Z3139 109),Z7015,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z35,Z3418,Z7425,Z35⟩,⟨Z995,(R Z4796 u124 124),Z995,Z995⟩,⟨Z1560,(R Z5181 u78 78),Z1560,Z1560⟩,⟨(R u112 (R u109 Z2356 109) 112),Z5778,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩⟩,⟨⟨(R u65 Z237 65),Z3677,Z7608,(R u65 Z237 65)⟩,⟨Z1128,(R (R Z4913 u76 76) u78 78),Z1128,Z1128⟩,⟨(R u92 Z1662 92),(R Z5300 u124 124),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2605 113),Z6438,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z383,Z3892,Z383,Z383⟩,⟨Z1232,(R Z5002 u76 76),Z1232,Z1232⟩,⟨Z1943,Z5493,Z1943,Z1943⟩,⟨(R u49 Z2902 49),Z6902,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z730 16),(R (R Z4574 u56 56) u120 120),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u92 Z1387 92),(R (R Z5099 u78 78) u124 124),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2178,(R (R (R Z5647 u56 56) u120 120) u124 124),Z2178,Z2178⟩,⟨Z3182,Z7087,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,Z7485,(R u65 Z69 65)⟩,⟨Z1027,Z4827,Z1027,Z1027⟩,⟨Z1581,Z5206,Z1581,Z1581⟩,⟨(R u49 Z2490 49),Z5816,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z292,Z3721,Z7666,Z292⟩,⟨Z1149,(R Z4935 u76 76),Z1149,Z1149⟩,⟨Z1772,(R (R Z5348 u56 56) u120 120),Z1772,Z1772⟩,⟨(R Z2677 u120 120),Z6736,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4078 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1267,(R Z5020 u76 76),Z1267,Z1267⟩,⟨Z1990,(R (R Z5528 u56 56) u120 120),Z1990,Z1990⟩,⟨Z2990,Z6938,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z789 16),(R (R (R Z4712 u56 56) u120 120) u124 124),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1466,(R Z5118 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2226 107),(R (R Z5683 u56 56) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3210,Z7201,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z139,Z3570,Z7532,Z139⟩,⟨Z1077,(R (R Z4855 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1602,Z5245,Z1602,Z1602⟩,⟨(R u113 Z2518 113),(R (R Z5858 u56 56) u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z329,Z3816,Z7771,Z329⟩,⟨Z1176,(R Z4959 u76 76),Z1176,Z1176⟩,⟨Z1840,(R (R Z5413 u56 56) u120 120),Z1840,Z1840⟩,⟨Z2754,Z6794,Z2754,Z2754⟩⟩,⟨⟨(R Z509 u76 76),(R Z4144 u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1314,(R (R (R (R Z5051 u56 56) u76 76) u120 120) u124 124),Z1314,Z1314⟩,⟨Z2041,(R (R Z5583 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u107 Z3044 107),Z6975,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z905,(R Z4745 u76 76),Z905,Z905⟩,⟨Z1515,(R Z5137 u78 78),Z1515,Z1515⟩,⟨(R u43 Z2251 43),(R (R Z5713 u56 56) u120 120),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3262 u111 111),Z7257,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,Z7399,(R u65 Z22 65)⟩,⟨Z967,Z4774,Z967,Z967⟩,⟨Z1538,(R Z5164 u78 78),Z1538,Z1538⟩,⟨(R u109 Z2324 109),Z5753,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z191 u76 76),Z3633,Z7583,(R Z191 u76 76)⟩,⟨Z1108,(R Z4901 u124 124),Z1108,Z1108⟩,⟨Z1625,Z5276,Z1625,Z1625⟩,⟨(R u113 Z2555 113),Z6298,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z359,Z3874,Z7817,Z359⟩,⟨Z1203,(R Z4984 u76 76),Z1203,Z1203⟩,⟨Z1886,Z5463,Z1886,Z1886⟩,⟨(R Z2809 u56 56),Z6862,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u109 Z659 109),Z4416,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1350,(R Z5076 u78 78),Z1350,Z1350⟩,⟨Z2102,Z5618,Z2102,Z2102⟩,⟨(R u109 Z3147 109),Z7027,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3436,Z7430,(R u1 Z40 1)⟩,⟨Z1002,Z4801,Z1002,Z1002⟩,⟨(R Z1568 u78 78),(R (R (R Z5189 u56 56) u78 78) u120 120),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u109 Z2361 109),(R Z5786 u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z261,Z3684,Z7628,Z261⟩,⟨Z1134,(R (R Z4919 u76 76) u78 78),Z1134,Z1134⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5309 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2617 113),Z6574,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z391,Z4020,Z391,Z391⟩,⟨Z1239,(R Z5006 u76 76),Z1239,Z1239⟩,⟨Z1965,(R (R (R Z5503 u56 56) u120 120) u124 124),Z1965,Z1965⟩,⟨(R u113 Z2928 113),Z6906,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4588,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u92 Z1391 92),(R Z5104 u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2203,(R Z5651 u124 124),Z2203,Z2203⟩,⟨Z3186,Z7109,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,Z7493,(R u1 Z89 1)⟩,⟨Z1031,(R Z4835 u124 124),Z1031,Z1031⟩,⟨Z1585,Z5211,Z1585,Z1585⟩,⟨(R u113 Z2506 113),(R (R Z5833 u56 56) u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3735,Z7680,(R Z297 u78 78)⟩,⟨Z1154,(R Z4940 u76 76),Z1154,Z1154⟩,⟨Z1779,Z5364,Z1779,Z1779⟩,⟨(R u113 Z2708 113),Z6752,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z471,(R Z4098 u76 76),Z471,Z471⟩,⟨Z1281,(R Z5027 u76 76),Z1281,Z1281⟩,⟨Z1994,(R (R Z5547 u56 56) u120 120),Z1994,Z1994⟩,⟨(R Z2994 u124 124),Z6950,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R u16 Z803 16) u48 48),(R Z4724 u124 124),(R (R u16 Z803 16) u48 48),(R (R u16 Z803 16) u48 48)⟩,⟨Z1477,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1477,Z1477⟩,⟨(R u107 Z2232 107),(R Z5690 u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3234,Z7216,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z156,Z3578,Z7545,Z156⟩,⟨Z1091,(R (R Z4864 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1606,(R Z5255 u124 124),Z1606,Z1606⟩,⟨Z2522,(R (R (R Z5869 u56 56) u120 120) u124 124),Z2522,Z2522⟩⟩,⟨⟨Z334,Z3830,Z7775,Z334⟩,⟨Z1180,(R Z4964 u76 76),Z1180,Z1180⟩,⟨Z1850,Z5432,Z1850,Z1850⟩,⟨Z2769,Z6803,Z2769,Z2769⟩⟩,⟨⟨(R u43 Z519 43),(R Z4168 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1325,(R (R Z5055 u76 76) u124 124),Z1325,Z1325⟩,⟨(R Z2047 u111 111),(R Z5595 u124 124),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z3073,Z6981,Z3073,Z3073⟩⟩,⟨⟨Z920,(R Z4750 u76 76),Z920,Z920⟩,⟨Z1519,(R Z5142 u78 78),Z1519,Z1519⟩,⟨(R u112 (R u107 Z2273 107) 112),(R (R Z5721 u56 56) u120 120),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3268,Z7261,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,Z7408,(R u65 Z26 65)⟩,⟨Z984,Z4783,Z984,Z984⟩,⟨Z1546,(R Z5170 u78 78),Z1546,Z1546⟩,⟨(R (R u109 Z2328 109) u111 111),Z5761,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R u1 Z195 1),Z3652,Z7598,(R u1 Z195 1)⟩,⟨Z1112,(R (R Z4905 u76 76) u78 78),Z1112,Z1112⟩,⟨(R u16 Z1639 16),Z5284,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2574,Z6402,Z2574,Z2574⟩⟩,⟨⟨Z366,Z3879,Z7848,Z366⟩,⟨Z1213,(R Z4990 u76 76),Z1213,Z1213⟩,⟨Z1890,(R (R Z5477 u56 56) u120 120),Z1890,Z1890⟩,⟨Z2831,Z6879,Z2831,Z2831⟩⟩,⟨⟨(R Z665 u78 78),(R Z4460 u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1358,(R (R Z5085 u78 78) u124 124),Z1358,Z1358⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5628 u56 56) u120 120),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3158,Z7032,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,Z7457,(R u1 Z45 1)⟩,⟨(R u92 Z1017 92),(R Z4810 u124 124),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1572,Z5194,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5799 u124 124),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z267,Z3708,Z7653,Z267⟩,⟨Z1140,(R Z4923 u76 76),Z1140,Z1140⟩,⟨Z1731,(R (R Z5323 u56 56) u120 120),Z1731,Z1731⟩,⟨Z2648,Z6705,Z2648,Z2648⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4036 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1250 u120 120),(R Z5011 u76 76),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1973,(R Z5507 u124 124),Z1973,Z1973⟩,⟨Z2950,Z6912,Z2950,Z2950⟩⟩,⟨⟨(R Z776 u111 111),(R Z4640 u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u92 Z1440 92),(R Z5108 u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u43 Z2211 43),(R Z5660 u124 124),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3199,Z7141,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3519,Z7503,(R u65 Z116 65)⟩,⟨Z1038,Z4839,Z1038,Z1038⟩,⟨Z1589,(R Z5219 u124 124),Z1589,Z1589⟩,⟨(R u113 Z2510 113),Z5837,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z308,Z3756,Z7697,Z308⟩,⟨Z1159,(R (R Z4949 u76 76) u124 124),Z1159,Z1159⟩,⟨Z1784,(R (R Z5378 u56 56) u120 120),Z1784,Z1784⟩,⟨(R u113 Z2718 113),Z6763,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z478,(R Z4116 u76 76),Z478,Z478⟩,⟨Z1301,(R Z5034 u76 76),Z1301,Z1301⟩,⟨Z2018,Z5564,Z2018,Z2018⟩,⟨(R Z2998 u124 124),Z6963,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4735 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1491,(R Z5127 u78 78),Z1491,Z1491⟩,⟨(R u107 Z2239 107),(R (R Z5703 u56 56) u120 120),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3239,Z7225,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z161,Z3593,Z7562,Z161⟩,⟨Z1096,Z4870,Z1096,Z1096⟩,⟨Z1610,Z5260,Z1610,Z1610⟩,⟨(R u49 Z2526 49),Z5903,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z343,Z3848,Z7784,Z343⟩,⟨Z1184,(R Z4968 u76 76),Z1184,Z1184⟩,⟨Z1859,Z5442,Z1859,Z1859⟩,⟨Z2779,Z6816,Z2779,Z2779⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1334 92),(R Z5059 u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2053,Z5600,Z2053,Z2053⟩,⟨(R Z3077 u28 28),Z7004,(R Z3077 u28 28),(R Z3077 u28 28)⟩⟩,⟨⟨Z926,(R Z4754 u78 78),Z926,Z926⟩,⟨Z1524,(R Z5147 u78 78),Z1524,Z1524⟩,⟨(R u45 Z2301 45),Z5731,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3288 u48 48) u56 56),Z7270,(R (R Z3288 u48 48) u56 56),(R (R Z3288 u48 48) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3382,Z7415,(R u65 Z30 65)⟩,⟨Z989,Z4789,Z989,Z989⟩,⟨Z1552,(R Z5176 u78 78),Z1552,Z1552⟩,⟨(R u45 Z2336 45),(R (R Z5770 u56 56) u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3671,Z7603,(R u65 Z226 65)⟩,⟨Z1122,(R (R Z4909 u76 76) u78 78),Z1122,Z1122⟩,⟨Z1655,Z5290,Z1655,Z1655⟩,⟨(R u49 Z2578 49),Z6422,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z372,Z3883,Z372,Z372⟩,⟨(R Z1225 u56 56),(R (R (R Z4998 u56 56) u76 76) u120 120),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u109 Z1918 109),(R (R Z5484 u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2836 u120 120),Z6889,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u16 Z685 16),Z4514,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R Z1382 u28 28),(R Z5091 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2155,(R (R Z5639 u56 56) u120 120),Z2155,Z2155⟩,⟨Z3176,Z7069,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3464,Z7474,(R u65 Z65 65)⟩,⟨(R u92 Z1023 92),Z4817,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1576,Z5199,Z1576,Z1576⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(R (R Z5812 u56 56) u120 120),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨Z276,Z3715,Z7658,Z276⟩,⟨Z1145,(R Z4927 u76 76),Z1145,Z1145⟩,⟨Z1755,(R (R Z5336 u56 56) u120 120),Z1755,Z1755⟩,⟨Z2664,Z6722,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z414 1),Z4046,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1254,(R Z5015 u76 76),Z1254,Z1254⟩,⟨Z1983,(R (R Z5517 u56 56) u120 120),Z1983,Z1983⟩,⟨Z2962,Z6933,Z2962,Z2962⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4678 u56 56) u120 120),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u124 124),(R Z5113 u78 78),(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R u92 (R Z1462 u76 76) 92) u124 124)⟩,⟨(R u43 Z2222 43),(R (R Z5668 u56 56) u120 120),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3206,Z7189,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,Z7511,(R u65 Z126 65)⟩,⟨Z1065,Z4848,Z1065,Z1065⟩,⟨Z1593,Z5237,Z1593,Z1593⟩,⟨(R u113 Z2514 113),(R (R Z5849 u56 56) u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z317,Z3773,Z7704,Z317⟩,⟨Z1164,(R Z4953 u76 76),Z1164,Z1164⟩,⟨(R u107 Z1819 107),Z5391,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2726 113),Z6784,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z505,(R Z4124 u78 78),Z505,Z505⟩,⟨Z1306,(R (R (R Z5043 u56 56) u76 76) u120 120),Z1306,Z1306⟩,⟨Z2025,(R Z5574 u124 124),Z2025,Z2025⟩,⟨(R u43 Z3018 43),Z6969,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4739 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1506,(R Z5132 u78 78),Z1506,Z1506⟩,⟨(R u43 Z2244 43),Z5708,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3246,Z7234,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z167,Z3608,Z7570,Z167⟩,⟨Z1100,Z4881,Z1100,Z1100⟩,⟨Z1614,Z5266,Z1614,Z1614⟩,⟨(R u49 Z2531 49),Z6050,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z349,Z3860,Z7790,Z349⟩,⟨Z1192,(R (R Z4976 u76 76) u124 124),Z1192,Z1192⟩,⟨Z1869,Z5448,Z1869,Z1869⟩,⟨(R Z2783 u120 120),Z6830,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4240 u56 56) u120 120),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1342,(R Z5064 u78 78),Z1342,Z1342⟩,⟨(R u112 Z2077 112),Z5608,(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨(R u45 Z3115 45),Z7008,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z931,(R Z4758 u78 78),Z931,Z931⟩,⟨Z1528,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1528,Z1528⟩,⟨(R u45 Z2311 45),(R Z5740 u124 124),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u112 Z3306 112),Z7277,(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29643 ok29643)
